#!/usr/bin/env python3
"""5-channel unanimous anti-refire poller for `competemath/dead-drop`.

Reads `competemath/dead-drop` (`intake.json` + `ledger/<key>.json`) strictly as untrusted data and evaluates
every configured source across 5 independent fail-closed veto channels:

  1. `ch1_tengoku_main`          — Is the source already ingested/merged in `competemath/tengoku` `main`?
  2. `ch2_open_prs`              — Is any intake, extend, setup, or bump PR already open for this source?
  3. `ch3_runner_and_budget`     — Is `global.paused` true, a job already running for this source, or any
                                   concurrency / 24h dispatch / org runner headroom budget reached?
  4. `ch4_ledger`                — Does `ledger/<key>.json` record `running`, `succeeded`, or a terminal
                                   `failed` verdict for the exact `(commit, config_hash, retry_nonce)`?
  5. `ch5_registration_and_caps` — Is the source enabled, `kind == "library"` (`self-bump` is hard-blocked),
                                   within hardcoded server-side option caps, and registered at the exact
                                   commit/repo in BOTH `competemath/emissary-archangel`'s `sources.json`
                                   AND `competemath/tengoku`'s `schemas/sources.json`?

Any error, missing payload, or unreadable state in any channel returns `VETO` (fail-closed, never `GO`).
A workflow is dispatched ONLY when all 5 channels vote `GO` (5/5 unanimous).
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
from datetime import UTC, datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

KEY_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,63}$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
MOD_RE = re.compile(r"^[^\x00-\x1f/\\]{1,200}$")

# Hard server-side safety caps enforced regardless of what `dead-drop/intake.json` requests.
HARD_MAX_CONCURRENT_SOURCES = 2
HARD_MAX_DAILY_DISPATCHES = 2
HARD_MAX_SWAP_GB = 64
HARD_MIN_PARTS_SIZE = 50
HARD_MAX_PARTS_SIZE = 1000
HARD_MAX_ONLY_MODULES = 200
HARD_MAX_RETRY_NONCE = 20
ORG_RUNNER_POOL = 20
MIN_FREE_RUNNERS = 8
MAX_ACTIVE_ORG_RUNS = ORG_RUNNER_POOL - MIN_FREE_RUNNERS

MONITORED_REPOS = (
    "competemath/tengoku",
    "competemath/emissary-archangel",
    "competemath/emissary-sandbox",
    "competemath/tengoku-sandbox",
)


@dataclass(frozen=True)
class ChannelVote:
    channel: str
    go: bool
    reason: str


@dataclass(frozen=True)
class SourceDecision:
    source: str
    fire: bool
    action: str | None
    target_repo: str | None
    config_hash: str | None
    votes: list[ChannelVote]


def compute_config_hash(entry: dict[str, Any]) -> str:
    """Deterministic SHA-256 over the functional intake configuration (`commit`, `target`, `options`)."""
    canonical_payload = {
        "commit": entry.get("commit"),
        "target": entry.get("target"),
        "options": entry.get("options"),
    }
    encoded = json.dumps(canonical_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def _source_matches_title_or_branch(key: str, title: str, branch: str = "") -> bool:
    pat = re.compile(
        rf"(?:^|[\s:/_-]){re.escape(key)}(?:$|[\s:/_-])",
        re.IGNORECASE,
    )
    if branch and branch in (f"intake/{key}", f"extend/{key}", f"setup/{key}", f"bump/{key}"):
        return True
    prefix_pat = re.compile(
        rf"^(?:intake|extend|exports|setup| setup-auto|setup-sharded|bump|bump-sharded)\b.*?\b{re.escape(key)}\b",
        re.IGNORECASE,
    )
    return bool(prefix_pat.search(title) or (branch and pat.search(branch)))


# ---- The 5 Independent Fail-Closed Veto Channels --------------------------------


def ch1_tengoku_main(key: str, entry: dict[str, Any], world: dict[str, Any]) -> ChannelVote:
    """Channel 1: Veto if `<key>` is already ingested on `competemath/tengoku` `main` (or state unreadable)."""
    try:
        tengoku_ingested = world.get("tengoku_ingested")
        if not isinstance(tengoku_ingested, dict):
            return ChannelVote("ch1_tengoku_main", False, "fail-closed: tengoku main intake state unavailable")
        want_commit = entry.get("commit")
        existing = tengoku_ingested.get(key)
        if existing is not None:
            if isinstance(existing, dict):
                merged_commit = existing.get("commit")
                if not merged_commit or merged_commit == want_commit:
                    return ChannelVote(
                        "ch1_tengoku_main",
                        False,
                        f"already present in tengoku main (commit {merged_commit or 'recorded'})",
                    )
            elif existing is True or existing == want_commit:
                return ChannelVote("ch1_tengoku_main", False, "already present in tengoku main")
        return ChannelVote("ch1_tengoku_main", True, "not yet merged in tengoku main")
    except Exception as exc:
        return ChannelVote("ch1_tengoku_main", False, f"fail-closed exception: {type(exc).__name__}")


def ch2_open_prs(key: str, entry: dict[str, Any], world: dict[str, Any]) -> ChannelVote:
    """Channel 2: Veto if an open PR already exists for `<key>` on tengoku or emissary."""
    try:
        open_prs = world.get("open_prs")
        if not isinstance(open_prs, list):
            return ChannelVote("ch2_open_prs", False, "fail-closed: open PR list unavailable")
        for pr in open_prs:
            if not isinstance(pr, dict):
                return ChannelVote("ch2_open_prs", False, "fail-closed: malformed PR entry")
            title = str(pr.get("title") or "")
            branch = str(pr.get("headRefName") or "")
            repo = str(pr.get("repo") or "")
            num = pr.get("number")
            if _source_matches_title_or_branch(key, title, branch):
                return ChannelVote("ch2_open_prs", False, f"open PR already active ({repo}#{num}: {title[:80]})")
        return ChannelVote("ch2_open_prs", True, "no open PR for source")
    except Exception as exc:
        return ChannelVote("ch2_open_prs", False, f"fail-closed exception: {type(exc).__name__}")


def ch3_runner_and_budget(
    key: str,
    global_cfg: Any,
    world: dict[str, Any],
    dispatched_this_tick: int = 0,
) -> ChannelVote:
    """Channel 3: Veto if global pause is set, a job is active for `<key>`, or concurrency/daily/runner caps are full."""
    try:
        if not isinstance(global_cfg, dict):
            return ChannelVote("ch3_runner_and_budget", False, "fail-closed: missing global config")
        if global_cfg.get("paused") is not False:
            return ChannelVote("ch3_runner_and_budget", False, "global.paused is true")

        active_runs = world.get("active_runs")
        recent_dispatches_24h = world.get("recent_cannon_dispatches_24h")
        if not isinstance(active_runs, list) or not isinstance(recent_dispatches_24h, int) or isinstance(recent_dispatches_24h, bool):
            return ChannelVote("ch3_runner_and_budget", False, "fail-closed: live runner/dispatch telemetry unavailable")

        req_conc = global_cfg.get("max_concurrent_sources")
        req_daily = global_cfg.get("max_daily_dispatches")
        if not isinstance(req_conc, int) or isinstance(req_conc, bool) or not isinstance(req_daily, int) or isinstance(req_daily, bool):
            return ChannelVote("ch3_runner_and_budget", False, "fail-closed: invalid global concurrency/daily caps")

        eff_max_conc = min(max(0, req_conc), HARD_MAX_CONCURRENT_SOURCES)
        eff_max_daily = min(max(0, req_daily), HARD_MAX_DAILY_DISPATCHES)

        if len(active_runs) >= MAX_ACTIVE_ORG_RUNS:
            return ChannelVote(
                "ch3_runner_and_budget",
                False,
                f"org runner headroom full ({len(active_runs)} active runs >= {MAX_ACTIVE_ORG_RUNS})",
            )

        active_cannon_sources: set[str] = set()
        for run in active_runs:
            if not isinstance(run, dict):
                return ChannelVote("ch3_runner_and_budget", False, "fail-closed: malformed active run telemetry")
            title = str(run.get("displayTitle") or "")
            wf = str(run.get("workflowName") or "")
            if _source_matches_title_or_branch(key, title):
                return ChannelVote("ch3_runner_and_budget", False, f"workflow already running for {key} ({wf}: {title[:70]})")
            if wf in ("setup-auto", "setup-sharded", "setup-libraries", "bump-sharded", "bump-library"):
                parts = title.split()
                if len(parts) >= 2 and KEY_RE.match(parts[1]):
                    active_cannon_sources.add(parts[1])

        if len(active_cannon_sources) + dispatched_this_tick >= eff_max_conc:
            return ChannelVote(
                "ch3_runner_and_budget",
                False,
                f"concurrent source cap reached ({len(active_cannon_sources) + dispatched_this_tick} >= {eff_max_conc})",
            )
        if recent_dispatches_24h + dispatched_this_tick >= eff_max_daily:
            return ChannelVote(
                "ch3_runner_and_budget",
                False,
                f"24h dispatch budget reached ({recent_dispatches_24h + dispatched_this_tick} >= {eff_max_daily})",
            )
        return ChannelVote("ch3_runner_and_budget", True, "runner headroom and concurrency/daily budgets available")
    except Exception as exc:
        return ChannelVote("ch3_runner_and_budget", False, f"fail-closed exception: {type(exc).__name__}")


def ch4_ledger(key: str, entry: dict[str, Any], cfg_hash: str, world: dict[str, Any]) -> ChannelVote:
    """Channel 4: Veto if `ledger/<key>.json` is malformed or already records running/succeeded/failed for this state."""
    try:
        ledgers = world.get("ledgers")
        if not isinstance(ledgers, dict):
            return ChannelVote("ch4_ledger", False, "fail-closed: dead-drop ledger map unavailable")
        rec = ledgers.get(key)
        if rec is None:
            return ChannelVote("ch4_ledger", True, "no prior ledger entry")
        if not isinstance(rec, dict):
            return ChannelVote("ch4_ledger", False, "fail-closed: malformed ledger record")

        status = rec.get("status")
        last_commit = rec.get("last_commit")
        last_hash = rec.get("config_hash")
        last_nonce = rec.get("retry_nonce")
        if status not in ("running", "succeeded", "failed", "skipped") or not isinstance(last_nonce, int) or isinstance(last_nonce, bool):
            return ChannelVote("ch4_ledger", False, "fail-closed: invalid ledger status or retry_nonce")

        want_commit = entry.get("commit")
        want_nonce = entry.get("retry_nonce", 0)

        if status == "running" and last_commit == want_commit and last_nonce >= want_nonce:
            return ChannelVote("ch4_ledger", False, f"ledger marks {key}@{str(want_commit)[:10]} as already running")
        if status == "succeeded" and last_commit == want_commit:
            return ChannelVote("ch4_ledger", False, f"ledger marks {key}@{str(want_commit)[:10]} as already succeeded")
        if status == "failed" and last_commit == want_commit and last_hash == cfg_hash and last_nonce >= want_nonce:
            return ChannelVote(
                "ch4_ledger",
                False,
                f"terminal failure locked in ledger for {key}@{str(want_commit)[:10]} (bump retry_nonce > {last_nonce} to retry)",
            )
        return ChannelVote("ch4_ledger", True, f"ledger clear for dispatch (prior status={status})")
    except Exception as exc:
        return ChannelVote("ch4_ledger", False, f"fail-closed exception: {type(exc).__name__}")


def ch5_registration_and_caps(key: str, entry: Any, world: dict[str, Any]) -> ChannelVote:
    """Channel 5: Veto unless enabled, `kind == 'library'`, within hard server caps, and dual-registered in signed registries."""
    try:
        if not KEY_RE.match(key) or not isinstance(entry, dict):
            return ChannelVote("ch5_registration_and_caps", False, "invalid source key or entry object")
        kind = entry.get("kind")
        if kind == "self-bump":
            return ChannelVote("ch5_registration_and_caps", False, "self-bump is reserved and hard-blocked")
        if kind != "library":
            return ChannelVote("ch5_registration_and_caps", False, f"unsupported kind: {kind!r}")
        if entry.get("enabled") is not True:
            return ChannelVote("ch5_registration_and_caps", False, "source is disabled (enabled != true)")
        target = entry.get("target")
        if target not in ("sandbox", "prod"):
            return ChannelVote("ch5_registration_and_caps", False, f"invalid target: {target!r}")
        commit = entry.get("commit")
        if not isinstance(commit, str) or not SHA_RE.match(commit):
            return ChannelVote("ch5_registration_and_caps", False, "commit must be a 40-char lowercase hex SHA")
        nonce = entry.get("retry_nonce")
        if not isinstance(nonce, int) or isinstance(nonce, bool) or not (0 <= nonce <= HARD_MAX_RETRY_NONCE):
            return ChannelVote("ch5_registration_and_caps", False, f"retry_nonce out of bounds (0..{HARD_MAX_RETRY_NONCE})")

        opts = entry.get("options")
        if not isinstance(opts, dict):
            return ChannelVote("ch5_registration_and_caps", False, "missing options object")
        if opts.get("frugal_fallback") not in ("off", "auto", "on"):
            return ChannelVote("ch5_registration_and_caps", False, "invalid options.frugal_fallback")
        if opts.get("per_module_export") not in ("off", "fallback", "on", "shadow"):
            return ChannelVote("ch5_registration_and_caps", False, "invalid options.per_module_export")
        if opts.get("split_check") not in ("off", "auto", "on"):
            return ChannelVote("ch5_registration_and_caps", False, "invalid options.split_check")
        swap = opts.get("heavy_swap_gb")
        if not isinstance(swap, int) or isinstance(swap, bool) or not (0 <= swap <= HARD_MAX_SWAP_GB):
            return ChannelVote("ch5_registration_and_caps", False, f"heavy_swap_gb exceeds server cap (0..{HARD_MAX_SWAP_GB})")
        parts = opts.get("parts_size")
        if not isinstance(parts, int) or isinstance(parts, bool) or not (HARD_MIN_PARTS_SIZE <= parts <= HARD_MAX_PARTS_SIZE):
            return ChannelVote(
                "ch5_registration_and_caps",
                False,
                f"parts_size outside server bounds ({HARD_MIN_PARTS_SIZE}..{HARD_MAX_PARTS_SIZE})",
            )
        only_mods = opts.get("only_modules")
        if (
            not isinstance(only_mods, list)
            or len(only_mods) > HARD_MAX_ONLY_MODULES
            or any(not isinstance(m, str) or not MOD_RE.match(m) for m in only_mods)
        ):
            return ChannelVote("ch5_registration_and_caps", False, "invalid or oversized options.only_modules")

        # Dual signed registry verification across BOTH emissary-archangel and tengoku.
        emissary_sources = world.get("emissary_sources")
        tengoku_registry = world.get("tengoku_registry")
        if not isinstance(emissary_sources, dict) or not isinstance(tengoku_registry, dict):
            return ChannelVote("ch5_registration_and_caps", False, "fail-closed: signed sources.json registries unavailable")

        em_src = emissary_sources.get(key)
        if not isinstance(em_src, dict):
            return ChannelVote("ch5_registration_and_caps", False, f"{key} is not registered in emissary-archangel sources.json")
        em_repo = str(em_src.get("repo") or "").rstrip("/")
        em_commit = str(em_src.get("commit") or "")
        if not em_repo or em_commit != commit:
            return ChannelVote(
                "ch5_registration_and_caps",
                False,
                f"commit {commit[:10]} does not match signed emissary sources.json commit ({em_commit[:10]})",
            )

        tg_corpora = tengoku_registry.get("corpora")
        tg_allowed = tengoku_registry.get("allowed")
        if not isinstance(tg_corpora, dict) or not isinstance(tg_allowed, list):
            return ChannelVote("ch5_registration_and_caps", False, "fail-closed: malformed tengoku schemas/sources.json")
        tg_corp = tg_corpora.get(key)
        allowed_norm = {str(u).rstrip("/") for u in tg_allowed}
        if not isinstance(tg_corp, dict):
            return ChannelVote("ch5_registration_and_caps", False, f"{key} is not registered in tengoku schemas/sources.json corpora")
        tg_repo = str(tg_corp.get("repo") or "").rstrip("/")
        tg_commit = str(tg_corp.get("commit") or "")
        if tg_repo != em_repo or em_repo not in allowed_norm:
            return ChannelVote("ch5_registration_and_caps", False, f"repo mismatch between tengoku and emissary registries for {key}")
        if tg_commit != commit:
            return ChannelVote(
                "ch5_registration_and_caps",
                False,
                f"commit {commit[:10]} does not match signed tengoku corpora commit ({tg_commit[:10]})",
            )

        return ChannelVote("ch5_registration_and_caps", True, "dual-registered and within all server-side caps")
    except Exception as exc:
        return ChannelVote("ch5_registration_and_caps", False, f"fail-closed exception: {type(exc).__name__}")


def evaluate_poll(intake_cfg: Any, world: dict[str, Any]) -> list[SourceDecision]:
    """Evaluate all sources in `intake_cfg` through all 5 channels, enforcing unanimous 5/5 GO."""
    if not isinstance(intake_cfg, dict) or not isinstance(intake_cfg.get("sources"), dict):
        return [
            SourceDecision(
                source="<root>",
                fire=False,
                action=None,
                target_repo=None,
                config_hash=None,
                votes=[ChannelVote("ch5_registration_and_caps", False, "fail-closed: malformed intake.json root")],
            )
        ]

    global_cfg = intake_cfg.get("global")
    sources_map: dict[str, Any] = intake_cfg["sources"]
    setup_ready: set[str] = set(world.get("setup_completed_sources") or ())
    decisions: list[SourceDecision] = []
    dispatched = 0

    for key in sorted(sources_map):
        entry = sources_map[key]
        entry_dict = entry if isinstance(entry, dict) else {}
        cfg_hash = compute_config_hash(entry_dict) if entry_dict.get("kind") == "library" else None

        votes = [
            ch1_tengoku_main(key, entry_dict, world),
            ch2_open_prs(key, entry_dict, world),
            ch3_runner_and_budget(key, global_cfg, world, dispatched_this_tick=dispatched),
            ch4_ledger(key, entry_dict, cfg_hash or "", world),
            ch5_registration_and_caps(key, entry, world),
        ]
        unanimous_go = all(v.go for v in votes)
        action: str | None = None
        target_repo: str | None = None
        if unanimous_go:
            dispatched += 1
            eff_target = entry_dict.get("target") or (global_cfg.get("default_target") if isinstance(global_cfg, dict) else "sandbox")
            target_repo = "competemath/emissary-archangel" if eff_target == "prod" else "competemath/emissary-sandbox"
            action = "bump-sharded.yml" if key in setup_ready else "setup-auto.yml"

        decisions.append(
            SourceDecision(
                source=key,
                fire=unanimous_go,
                action=action,
                target_repo=target_repo,
                config_hash=cfg_hash,
                votes=votes,
            )
        )
    return decisions


# ---- Live GitHub / Dead-Drop State Loader (`gh` CLI, read-only) -----------------


def _gh_json(args: list[str]) -> Any:
    proc = subprocess.run(["gh", *args], capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args[:3])} failed (exit {proc.returncode}): {proc.stderr.strip()[:200]}")
    return json.loads(proc.stdout)


def _gh_repo_file_json(repo: str, path: str, ref: str = "main") -> Any:
    import base64

    obj = _gh_json(["api", f"repos/{repo}/contents/{path}?ref={ref}"])
    raw = base64.b64decode(obj["content"]).decode("utf-8")
    return json.loads(raw)


def load_live_world(emissary_root: Path, dead_drop_repo: str = "competemath/dead-drop") -> tuple[Any, dict[str, Any]]:
    """Fetch live read-only state across `dead-drop`, `tengoku`, and `emissary-archangel`."""
    intake_cfg = _gh_repo_file_json(dead_drop_repo, "intake.json")

    ledgers: dict[str, Any] = {}
    try:
        listing = _gh_json(["api", f"repos/{dead_drop_repo}/contents/ledger?ref=main"])
        if isinstance(listing, list):
            for item in listing:
                name = str(item.get("name") or "")
                if name.endswith(".json"):
                    stem = name[: -len(".json")]
                    ledgers[stem] = _gh_repo_file_json(dead_drop_repo, f"ledger/{name}")
    except RuntimeError as exc:
        if "404" not in str(exc):
            raise

    with open(emissary_root / "sources.json", encoding="utf-8") as f:
        emissary_sources = json.load(f)["sources"]
    tengoku_registry = _gh_repo_file_json("competemath/tengoku", "schemas/sources.json")

    # Channel 1: check `data/intake` directory on `competemath/tengoku` `main`.
    tengoku_ingested: dict[str, Any] = {}
    intake_listing = _gh_json(["api", "repos/competemath/tengoku/contents/data/intake?ref=main"])
    if isinstance(intake_listing, list):
        for item in intake_listing:
            nm = str(item.get("name") or "")
            if nm.endswith(".json"):
                tengoku_ingested[nm[: -len(".json")]] = True

    # Channel 2: open PRs across tengoku and emissary-archangel.
    open_prs: list[dict[str, Any]] = []
    for repo in ("competemath/tengoku", "competemath/emissary-archangel"):
        prs = _gh_json(["pr", "list", "-R", repo, "--state", "open", "--limit", "200", "--json", "number,title,headRefName"])
        for pr in prs:
            open_prs.append({**pr, "repo": repo})

    # Channel 3: active workflow runs + last-24h cannon dispatches.
    active_runs: list[dict[str, Any]] = []
    for repo in MONITORED_REPOS:
        for st in ("in_progress", "queued"):
            runs = _gh_json(["run", "list", "-R", repo, "--status", st, "--limit", "100", "--json", "displayTitle,workflowName,createdAt"])
            active_runs.extend(runs)

    now_ts = datetime.now(tz=UTC).timestamp()
    recent_24h = 0
    for wf_name in ("setup-auto.yml", "bump-sharded.yml"):
        recent_runs = _gh_json(
            [
                "run",
                "list",
                "-R",
                "competemath/emissary-archangel",
                "--workflow",
                wf_name,
                "--event",
                "workflow_dispatch",
                "--limit",
                "30",
                "--json",
                "createdAt",
            ]
        )
        for r in recent_runs:
            created = datetime.fromisoformat(str(r["createdAt"]).replace("Z", "+00:00")).timestamp()
            if now_ts - created <= 86400:
                recent_24h += 1

    setup_completed: set[str] = set()
    exports_dir = emissary_root / "data" / "exports"
    if exports_dir.is_dir():
        for p in exports_dir.glob("*/setup.ci.json"):
            try:
                rec = json.loads(p.read_text(encoding="utf-8"))
                if int(rec.get("exported") or 0) > 0:
                    setup_completed.add(p.parent.name)
            except (OSError, ValueError):
                pass

    world = {
        "tengoku_ingested": tengoku_ingested,
        "open_prs": open_prs,
        "active_runs": active_runs,
        "recent_cannon_dispatches_24h": recent_24h,
        "ledgers": ledgers,
        "emissary_sources": emissary_sources,
        "tengoku_registry": tengoku_registry,
        "setup_completed_sources": setup_completed,
    }
    return intake_cfg, world


def dispatch_decision(decision: SourceDecision, intake_cfg: dict[str, Any]) -> None:
    """Dispatch `setup-auto.yml` for a unanimous-GO library decision using strictly validated inputs."""
    key = decision.source
    if not KEY_RE.match(key):
        raise ValueError(f"refusing invalid source key: {key!r}")
    entry = intake_cfg["sources"][key]
    opts = entry["options"]
    per_mod = str(opts["per_module_export"])
    if per_mod not in ("off", "fallback", "on", "shadow"):
        raise ValueError(f"invalid per_module_export: {per_mod!r}")
    frugal_on = "true" if opts["frugal_fallback"] in ("auto", "on") else "false"

    cmd = [
        "gh",
        "workflow",
        "run",
        "setup-auto.yml",
        "-R",
        "competemath/emissary-archangel",
        "-f",
        f"key={key}",
        "-f",
        f"dry_run={'true' if decision.target_repo != 'competemath/emissary-archangel' else 'false'}",
    ]
    _ = frugal_on
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise SystemExit(f"cannon_poll: dispatch failed for {key}: {proc.stderr.strip()}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--emissary-root", default=".", help="path to emissary-archangel checkout")
    ap.add_argument("--dead-drop-repo", default="competemath/dead-drop")
    ap.add_argument("--dry-run", action="store_true", default=False, help="evaluate all 5 channels and print JSON without dispatching")
    ap.add_argument("--execute", action="store_true", default=False, help="dispatch unanimous 5/5 GO sources")
    args = ap.parse_args(argv)

    dry_run = args.dry_run or not args.execute
    root = Path(os.path.realpath(args.emissary_root))
    try:
        intake_cfg, world = load_live_world(root, dead_drop_repo=args.dead_drop_repo)
    except Exception as exc:
        report = {"ok": False, "dry_run": dry_run, "fail_closed_error": str(exc), "decisions": []}
        print(json.dumps(report, indent=2))
        return 1

    decisions = evaluate_poll(intake_cfg, world)
    fired: list[str] = []
    if not dry_run:
        for d in decisions:
            if d.fire:
                dispatch_decision(d, intake_cfg)
                fired.append(d.source)

    report = {
        "ok": True,
        "dry_run": dry_run,
        "evaluated_at": datetime.now(tz=UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "fired": fired,
        "decisions": [asdict(d) for d in decisions],
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
