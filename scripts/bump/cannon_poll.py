#!/usr/bin/env python3
"""5-channel unanimous anti-refire poller for `competemath/dead-drop`.

Reads `competemath/dead-drop` (`intake.json` + `ledger/<key>.json`) strictly as untrusted data and evaluates
every configured source across 5 independent fail-closed veto channels:

  1. `ch1_tengoku_main`          — Is the source (or every requested `only_modules` target) already ingested
                                   in `competemath/tengoku` `main` (`data/intake/<key>/manifest.jsonl`)?
  2. `ch2_open_prs`              — Is any intake, extend, setup, or bump PR already open for this source?
  3. `ch3_runner_and_budget`     — Is `global.paused` true, a job already running for this source, or any
                                   concurrency / 24h dispatch / org active-job runner headroom budget reached?
  4. `ch4_ledger`                — Does `ledger/<key>.json` record `running`, `succeeded`/`completed`, or a
                                   terminal `failed` verdict for `(commit, config_hash, retry_nonce)`?
  5. `ch5_registration_and_caps` — Is the source enabled, `kind == "library"` (`self-bump` is hard-blocked),
                                   within hardcoded server-side option caps, supported by the selected target
                                   workflow's `workflow_dispatch` inputs, and registered at the exact
                                   commit/repo in BOTH `competemath/emissary-archangel`'s `sources.json`
                                   AND `competemath/tengoku`'s `schemas/sources.json`?

Any error, missing payload, non-list listing, or unreadable state in any channel returns `VETO` (fail-closed).
When `--execute` fires a unanimous 5/5 `GO` decision, it first persists a `status: "running"` lock entry to
`dead-drop/ledger/<key>.json` (failing closed before dispatch if the lock cannot be recorded) and then
dispatches the selected workflow (`setup-auto.yml` or `bump-sharded.yml`) with all validated inputs.
"""

from __future__ import annotations

import argparse
import base64
from dataclasses import asdict, dataclass
from datetime import UTC, datetime, timedelta
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

try:
    from . import plan_inputs as _plan_inputs
except ImportError:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import plan_inputs as _plan_inputs  # type: ignore[no-redef]

KEY_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,127}\Z")
SHA_RE = re.compile(r"^[0-9a-f]{40}\Z")
_PLAIN_MOD_COMPONENT_RE = re.compile(r"[^\W\d][\w'!?]*")
_FORBIDDEN_ONLY_MOD_CHARS = re.compile(r'[\x00-\x1f\s;&|<>()`$"\\*,/]')
BLOB_COMMIT_RE = re.compile(r"/blob/([0-9a-f]{40})/")


def _esc_lean_module_component(part: str) -> str:
    """Format a single Lean module component identically to `plan_inputs.MODULE_NAME` (keeping `'`, `!`, `?` unquoted)."""
    return part if _PLAIN_MOD_COMPONENT_RE.fullmatch(part) else f"«{part}»"


def canonicalize_lean_module_name(mod: str) -> str:
    """Canonicalize redundant guillemets (`«Foo!»` -> `Foo!`) while keeping non-identifier parts (`«1102.4662»`) quoted."""
    parts: list[str] = []
    cur: list[str] = []
    in_quote = False
    for ch in mod:
        if ch == "«" and not in_quote:
            in_quote = True
        elif ch == "»" and in_quote:
            in_quote = False
        elif ch == "." and not in_quote:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return ".".join(_esc_lean_module_component(p) for p in parts)


def is_valid_lean_module_name(mod: Any) -> bool:
    """Validate a Lean module name using the setup/bump pipeline's Unicode-aware grammar (`plan_inputs.MODULE_NAME`)."""
    if not isinstance(mod, str) or not (1 <= len(mod) <= 300):
        return False
    if _FORBIDDEN_ONLY_MOD_CHARS.search(mod):
        return False
    return bool(_plan_inputs.MODULE_NAME.fullmatch(mod))

# Hard server-side safety caps enforced regardless of what `dead-drop/intake.json` requests.
HARD_MAX_CONCURRENT_SOURCES = 1
HARD_MAX_DAILY_DISPATCHES = 2
HARD_MAX_SWAP_GB = 64
HARD_MIN_PARTS_SIZE = 1
HARD_MAX_PARTS_SIZE = 500
HARD_MAX_ONLY_MODULES = 200
HARD_MAX_RETRY_NONCE = 1000
ORG_RUNNER_POOL = 20
MIN_FREE_RUNNERS = 8
MAX_ACTIVE_ORG_JOBS = ORG_RUNNER_POOL - MIN_FREE_RUNNERS

MONITORED_REPOS = (
    "competemath/tengoku",
    "competemath/emissary-archangel",
    "competemath/emissary-sandbox",
    "competemath/tengoku-sandbox",
)

BUMP_ID_RE = re.compile(r"^v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
EVO_BRANCH_RE = re.compile(r"^(?:evolution|evolution/(v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?))$")

DEFAULT_WORKFLOW_INPUTS: dict[str, set[str]] = {
    "setup-auto.yml": {"key", "mode", "shards", "tengoku_ref", "force", "dry_run"},
    "bump-sharded.yml": {
        "key",
        "mathlib",
        "toolchain",
        "shards",
        "max_targets",
        "parallel",
        "recut_from",
        "drop",
        "scope",
        "tengoku_ref",
        "parts",
        "verify",
        "verify_partial",
        "verify_modes",
        "fork_identical",
        "dups",
        "from_tree",
        "gate2_budget_min",
        "gate2_skip",
        "gate2_rss_share",
        "heavy",
        "only_shards",
        "fill_from",
        "fill_unrecorded",
        "imports",
    },
    "evolution-controller.yml": {
        "key",
        "target_toolchain",
        "target_mathlib",
        "evolution_branch",
        "preservation_floor_bps",
        "step_minors",
        "allow_colab_patches",
        "upstream_updated_libs",
        "target",
        "dry_run",
    },
}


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


def _resolve_default_target(global_cfg: Any) -> Any:
    if isinstance(global_cfg, dict) and "default_target" in global_cfg:
        return global_cfg["default_target"]
    return "sandbox"


def _effective_target(entry: dict[str, Any], default_target: Any = "sandbox") -> Any:
    return entry["target"] if "target" in entry else default_target


def compute_config_hash(entry: dict[str, Any], default_target: Any = "sandbox") -> str:
    """Deterministic SHA-256 over the effective intake configuration."""
    if entry.get("kind") == "self-bump":
        raw_up = entry.get("upstream_updated_libs", [])
        norm_up = sorted(set(raw_up)) if isinstance(raw_up, list) and all(isinstance(x, str) for x in raw_up) else raw_up
        canonical_payload: dict[str, Any] = {
            "kind": "self-bump",
            "target": _effective_target(entry, default_target),
            "target_toolchain": entry.get("target_toolchain"),
            "target_mathlib": entry.get("target_mathlib"),
            "evolution_branch": entry.get("evolution_branch"),
            "preservation_floor_bps": entry.get("preservation_floor_bps", 9999),
            "step_minors": entry.get("step_minors", 2),
            "allow_colab_patches": entry.get("allow_colab_patches", True),
            "upstream_updated_libs": norm_up,
            "options": entry.get("options"),
        }
    else:
        canonical_payload = {
            "commit": entry.get("commit"),
            "target": _effective_target(entry, default_target),
            "options": entry.get("options"),
        }
    encoded = json.dumps(canonical_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def _source_matches_title_or_branch(key: str, title: str, branch: str = "") -> bool:
    """Match intake/extend/setup/bump PR titles, branches, or run displayTitles without prefix collisions
    (`flt` never matches `flt-anthropic`)."""
    key_esc = re.escape(key)
    if branch:
        branch_pat = re.compile(
            rf"^(?:intake|extend|exports|setup|bump)/{key_esc}(?:$|[-/][0-9a-z._-]+$)",
            re.IGNORECASE,
        )
        if branch_pat.search(branch):
            return True
    title_pat = re.compile(
        rf"^(?:intake|extend|exports|setup|setup-auto|setup-sharded|bump|bump-sharded|evolution-controller)\b.*"
        rf"(?<![a-z0-9-]){key_esc}(?![a-z0-9-])",
        re.IGNORECASE,
    )
    return bool(title_pat.search(title.strip()))


def parse_workflow_dispatch_inputs(yml_text: str) -> set[str]:
    """Extract `on.workflow_dispatch.inputs` keys from a GitHub Actions workflow YAML without PyYAML."""
    lines = yml_text.splitlines()
    in_wd = False
    wd_indent = -1
    in_inputs = False
    inputs_indent = -1
    found: set[str] = set()

    for raw in lines:
        stripped = raw.split("#", 1)[0].rstrip()
        if not stripped.strip():
            continue
        indent = len(stripped) - len(stripped.lstrip(" "))
        token = stripped.strip()

        if not in_wd:
            if token.startswith("workflow_dispatch:"):
                in_wd = True
                wd_indent = indent
            continue

        if indent <= wd_indent:
            break

        if not in_inputs:
            if token.startswith("inputs:"):
                in_inputs = True
                inputs_indent = indent
            continue

        if indent <= inputs_indent:
            in_inputs = False
            continue

        # Direct child key under `inputs:` (indent == inputs_indent + 2)
        if indent == inputs_indent + 2 and ":" in token:
            key_name = token.split(":", 1)[0].strip()
            if re.match(r"^[A-Za-z_][A-Za-z0-9_-]*$", key_name):
                found.add(key_name)
    return found


def discover_workflow_inputs(emissary_root: Path) -> dict[str, set[str]]:
    out: dict[str, set[str]] = {}
    wf_dir = emissary_root / ".github" / "workflows"
    for wf_name, fallback in DEFAULT_WORKFLOW_INPUTS.items():
        p = wf_dir / wf_name
        if p.is_file():
            parsed = parse_workflow_dispatch_inputs(p.read_text(encoding="utf-8"))
            out[wf_name] = parsed if parsed else set(fallback)
        else:
            out[wf_name] = set(fallback)
    return out


# ---- The 5 Independent Fail-Closed Veto Channels --------------------------------


def ch1_tengoku_main(key: str, entry: dict[str, Any], world: dict[str, Any], default_target: Any = "sandbox") -> ChannelVote:
    """Channel 1: Veto if `<key>` (or every requested `only_modules` target) is already merged in `tengoku` `main`."""
    try:
        tengoku_ingested = world.get("tengoku_ingested")
        if not isinstance(tengoku_ingested, dict):
            return ChannelVote("ch1_tengoku_main", False, "fail-closed: tengoku main intake state unavailable")
        if entry.get("kind") == "self-bump":
            target_tc = entry.get("target_toolchain")
            eff_target = _effective_target(entry, default_target)
            if eff_target == "sandbox":
                main_tc = world.get("tengoku_sandbox_toolchain")
                repo_lbl = "tengoku-sandbox"
            elif eff_target == "prod":
                main_tc = world.get("tengoku_main_toolchain")
                repo_lbl = "tengoku"
            else:
                return ChannelVote("ch1_tengoku_main", False, f"fail-closed: invalid self-bump target {eff_target!r}")
            if not isinstance(main_tc, str) or not TOOLCHAIN_RE.fullmatch(main_tc.strip()):
                return ChannelVote("ch1_tengoku_main", False, f"fail-closed: {repo_lbl} main toolchain unavailable or invalid")
            if not isinstance(target_tc, str) or not TOOLCHAIN_RE.fullmatch(target_tc.strip()):
                return ChannelVote("ch1_tengoku_main", False, "fail-closed: self-bump target_toolchain missing or invalid")
            if main_tc.strip() == target_tc.strip():
                return ChannelVote("ch1_tengoku_main", False, f"{repo_lbl} main is already on {target_tc.strip()}")
            return ChannelVote("ch1_tengoku_main", True, f"{repo_lbl} main toolchain ({main_tc.strip()}) != {target_tc.strip()}")
        want_commit = entry.get("commit")
        opts = entry.get("options") if isinstance(entry.get("options"), dict) else {}
        only_mods = opts.get("only_modules") if isinstance(opts.get("only_modules"), list) else []

        existing = tengoku_ingested.get(key)
        if existing is not None:
            if isinstance(existing, dict):
                merged_commit = existing.get("commit")
                merged_modules = existing.get("modules")
                if only_mods and isinstance(merged_modules, (set, list, tuple)) and merged_commit == want_commit:
                    merged_set = {canonicalize_lean_module_name(m) for m in merged_modules if isinstance(m, str)}
                    missing_mods = [
                        m for m in only_mods if isinstance(m, str) and canonicalize_lean_module_name(m) not in merged_set
                    ]
                    if missing_mods:
                        return ChannelVote(
                            "ch1_tengoku_main",
                            True,
                            f"{len(missing_mods)} requested only_modules not yet merged in tengoku main",
                        )
                    return ChannelVote(
                        "ch1_tengoku_main",
                        False,
                        f"all {len(only_mods)} requested only_modules already merged in tengoku main",
                    )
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


def ch2_open_prs(
    key: str,
    entry: dict[str, Any],
    world: dict[str, Any],
    default_target: Any = "sandbox",
) -> ChannelVote:
    """Channel 2: Veto if an open PR already exists for `<key>` on the target tengoku repo or emissary."""
    try:
        open_prs = world.get("open_prs")
        if not isinstance(open_prs, list):
            return ChannelVote("ch2_open_prs", False, "fail-closed: open PR list unavailable")
        eff_target = _effective_target(entry, default_target)
        is_self_bump = entry.get("kind") == "self-bump"
        if is_self_bump:
            if eff_target == "sandbox":
                expected_tengoku_repo = "competemath/tengoku-sandbox"
            elif eff_target == "prod":
                expected_tengoku_repo = "competemath/tengoku"
            else:
                return ChannelVote("ch2_open_prs", False, f"fail-closed: invalid self-bump target {eff_target!r}")
        else:
            expected_tengoku_repo = "competemath/tengoku-sandbox" if eff_target == "sandbox" else "competemath/tengoku"
        for pr in open_prs:
            if not isinstance(pr, dict):
                return ChannelVote("ch2_open_prs", False, "fail-closed: malformed PR entry")
            title = str(pr.get("title") or "")
            branch = str(pr.get("headRefName") or "")
            repo = str(pr.get("repo") or "")
            num = pr.get("number")
            if is_self_bump:
                if repo and repo != expected_tengoku_repo:
                    continue
                evo_br = str(entry.get("evolution_branch") or "")
                bump_id = str(entry.get("target_mathlib") or "")
                evo_pr_branches = (
                    {
                        f"evolution-seed/{bump_id}",
                        f"evolution-sync/{bump_id}",
                        f"evolution-promote/{bump_id}",
                        f"evolution/seed-{bump_id}",
                        f"evolution/sync-{bump_id}",
                        f"evolution/promote-{bump_id}",
                    }
                    if bump_id
                    else set()
                )
                title_l = title.lower()
                if (
                    (evo_br and evo_br != "evolution" and branch == evo_br)
                    or branch in evo_pr_branches
                    or (
                        bump_id
                        and (
                            f"evolution-promote: {bump_id.lower()}" in title_l
                            or f"evolution-seed: {bump_id.lower()}" in title_l
                            or f"evolution-sync: {bump_id.lower()}" in title_l
                        )
                    )
                ):
                    return ChannelVote("ch2_open_prs", False, f"evolution PR already open ({repo}#{num}: {title[:80]})")
            else:
                if repo and repo not in (expected_tengoku_repo, "competemath/emissary-archangel"):
                    continue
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
    """Channel 3: Veto if global pause is set, a job is active for `<key>`, or concurrency/daily/runner-job caps are full."""
    try:
        if not isinstance(global_cfg, dict):
            return ChannelVote("ch3_runner_and_budget", False, "fail-closed: missing global config")
        if global_cfg.get("paused") is not False:
            return ChannelVote("ch3_runner_and_budget", False, "global.paused is true")

        active_runs = world.get("active_runs")
        active_runner_jobs = world.get("active_runner_jobs")
        recent_dispatches_24h = world.get("recent_cannon_dispatches_24h")
        if (
            not isinstance(active_runs, list)
            or not isinstance(active_runner_jobs, int)
            or isinstance(active_runner_jobs, bool)
            or not isinstance(recent_dispatches_24h, int)
            or isinstance(recent_dispatches_24h, bool)
        ):
            return ChannelVote("ch3_runner_and_budget", False, "fail-closed: live runner/job/dispatch telemetry unavailable")

        req_conc = global_cfg.get("max_concurrent_sources")
        req_daily = global_cfg.get("max_daily_dispatches")
        if not isinstance(req_conc, int) or isinstance(req_conc, bool) or not isinstance(req_daily, int) or isinstance(req_daily, bool):
            return ChannelVote("ch3_runner_and_budget", False, "fail-closed: invalid global concurrency/daily caps")

        eff_max_conc = min(max(0, req_conc), HARD_MAX_CONCURRENT_SOURCES)
        eff_max_daily = min(max(0, req_daily), HARD_MAX_DAILY_DISPATCHES)

        if active_runner_jobs >= MAX_ACTIVE_ORG_JOBS:
            return ChannelVote(
                "ch3_runner_and_budget",
                False,
                f"org runner headroom full ({active_runner_jobs} active/queued jobs >= {MAX_ACTIVE_ORG_JOBS})",
            )

        active_cannon_sources: set[str] = set()
        for run in active_runs:
            if not isinstance(run, dict):
                return ChannelVote("ch3_runner_and_budget", False, "fail-closed: malformed active run telemetry")
            title = str(run.get("displayTitle") or "")
            wf = str(run.get("workflowName") or "")
            if _source_matches_title_or_branch(key, title):
                return ChannelVote("ch3_runner_and_budget", False, f"workflow already running for {key} ({wf}: {title[:70]})")
            if wf == "evolution-controller":
                parts = title.split()
                ev_key = parts[1] if len(parts) >= 2 and KEY_RE.fullmatch(parts[1]) else "__evolution-controller__"
                if ev_key == key or (ev_key == "__evolution-controller__" and key == "tengoku-self"):
                    return ChannelVote("ch3_runner_and_budget", False, f"evolution-controller already running for {key} ({title[:70]})")
                active_cannon_sources.add(ev_key)
            elif wf in ("setup-auto", "setup-sharded", "setup-libraries", "bump-sharded", "bump-library"):
                parts = title.split()
                if len(parts) >= 2 and KEY_RE.fullmatch(parts[1]):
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
        return ChannelVote("ch3_runner_and_budget", True, "runner job headroom and concurrency/daily budgets available")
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
        if (
            status not in ("idle", "running", "succeeded", "completed", "failed", "skipped")
            or not isinstance(last_nonce, int)
            or isinstance(last_nonce, bool)
        ):
            return ChannelVote("ch4_ledger", False, "fail-closed: invalid ledger status or retry_nonce")

        want_commit = entry.get("target_toolchain") if entry.get("kind") == "self-bump" else entry.get("commit")
        want_nonce = entry.get("retry_nonce", 0)

        if status == "running" and last_commit == want_commit and last_nonce >= want_nonce:
            return ChannelVote("ch4_ledger", False, f"ledger marks {key}@{str(want_commit)[:10]} as already running")
        if status in ("succeeded", "completed") and last_commit == want_commit:
            return ChannelVote("ch4_ledger", False, f"ledger marks {key}@{str(want_commit)[:10]} as already {status}")
        if status == "failed" and last_commit == want_commit and last_hash == cfg_hash and last_nonce >= want_nonce:
            return ChannelVote(
                "ch4_ledger",
                False,
                f"terminal failure locked in ledger for {key}@{str(want_commit)[:10]} (bump retry_nonce > {last_nonce} to retry)",
            )
        return ChannelVote("ch4_ledger", True, f"ledger clear for dispatch (prior status={status})")
    except Exception as exc:
        return ChannelVote("ch4_ledger", False, f"fail-closed exception: {type(exc).__name__}")


def _validate_workflow_option_support(
    action: str,
    eff_target: str,
    opts: dict[str, Any],
    wf_inputs: set[str],
) -> str | None:
    """Return an error reason if `action`'s `workflow_dispatch` inputs cannot honor any configured option."""
    if eff_target == "sandbox" and "target" not in wf_inputs:
        return f"target='sandbox' cannot be honored by {action} (workflow has no 'target' input)"

    frugal = opts.get("frugal_fallback", "off")
    if frugal != "off" and "frugal_fallback" not in wf_inputs:
        return f"options.frugal_fallback={frugal!r} is not yet accepted by {action} inputs"

    per_mod = opts.get("per_module_export", "off")
    if per_mod != "off" and "per_module_export" not in wf_inputs:
        return f"options.per_module_export={per_mod!r} is not yet accepted by {action} inputs"

    split_chk = opts.get("split_check", "off")
    if split_chk != "off" and "split_check" not in wf_inputs:
        return f"options.split_check={split_chk!r} is not yet accepted by {action} inputs"

    swap = opts.get("heavy_swap_gb", 0)
    if swap != 0 and "heavy" not in wf_inputs and "heavy_swap_gb" not in wf_inputs:
        return f"options.heavy_swap_gb={swap} cannot be passed to {action}"

    only_mods = opts.get("only_modules", [])
    if only_mods and "heavy" not in wf_inputs and "only_modules" not in wf_inputs:
        return f"options.only_modules cannot be passed to {action}"

    parts = opts.get("parts_size", 300)
    if parts != 300 and "parts" not in wf_inputs and "parts_size" not in wf_inputs:
        return f"options.parts_size={parts} cannot be passed to {action}"

    return None


def ch5_registration_and_caps(
    key: str,
    entry: Any,
    world: dict[str, Any],
    default_target: Any = "sandbox",
) -> ChannelVote:
    """Channel 5: Veto unless enabled, `kind == 'library'`, within hard caps, supported by target workflow, and dual-registered."""
    try:
        if not KEY_RE.fullmatch(key) or not isinstance(entry, dict):
            return ChannelVote("ch5_registration_and_caps", False, "invalid source key or entry object")
        kind = entry.get("kind")
        if kind == "self-bump":
            if entry.get("enabled") is not True:
                return ChannelVote("ch5_registration_and_caps", False, "self-bump is reserved and disabled (enabled != true)")
            target = _effective_target(entry, default_target)
            if not isinstance(target, str) or target not in ("sandbox", "prod"):
                return ChannelVote("ch5_registration_and_caps", False, f"self-bump is reserved: invalid target {target!r}")
            t_tc = entry.get("target_toolchain")
            t_ml = entry.get("target_mathlib")
            evo_br = entry.get("evolution_branch")
            if (
                not isinstance(t_tc, str)
                or not TOOLCHAIN_RE.fullmatch(t_tc)
                or not isinstance(t_ml, str)
                or not BUMP_ID_RE.fullmatch(t_ml)
                or t_tc != f"leanprover/lean4:{t_ml}"
                or evo_br not in ("evolution", f"evolution/{t_ml}")
            ):
                return ChannelVote(
                    "ch5_registration_and_caps",
                    False,
                    "self-bump is reserved and requires matching target_toolchain, target_mathlib, and evolution_branch",
                )
            floor_bps = entry.get("preservation_floor_bps", 9999)
            if not isinstance(floor_bps, int) or isinstance(floor_bps, bool) or floor_bps != 9999:
                return ChannelVote(
                    "ch5_registration_and_caps",
                    False,
                    "self-bump preservation_floor_bps must be 9999 (waivers require CODEOWNER override.json + @mikaelbashir14096545 PR approval in tengoku)",
                )
            step_m = entry.get("step_minors", 2)
            if not isinstance(step_m, int) or isinstance(step_m, bool) or not (1 <= step_m <= 4):
                return ChannelVote("ch5_registration_and_caps", False, "self-bump step_minors must be integer 1..4")
            allow_colab = entry.get("allow_colab_patches", True)
            if not isinstance(allow_colab, bool):
                return ChannelVote("ch5_registration_and_caps", False, "self-bump allow_colab_patches must be a boolean")
            up_libs = entry.get("upstream_updated_libs", [])
            if (
                not isinstance(up_libs, list)
                or len(up_libs) > 200
                or any(not isinstance(u, str) or not KEY_RE.fullmatch(u) for u in up_libs)
            ):
                return ChannelVote("ch5_registration_and_caps", False, "self-bump upstream_updated_libs must be a list of valid source keys")
            nonce = entry.get("retry_nonce", 0)
            if not isinstance(nonce, int) or isinstance(nonce, bool) or not (0 <= nonce <= HARD_MAX_RETRY_NONCE):
                return ChannelVote("ch5_registration_and_caps", False, f"retry_nonce out of bounds (0..{HARD_MAX_RETRY_NONCE})")
            wf_map = world.get("workflow_inputs")
            if not isinstance(wf_map, dict) or "evolution-controller.yml" not in wf_map:
                return ChannelVote("ch5_registration_and_caps", False, "self-bump is reserved: evolution-controller.yml unavailable")
            ev_inputs = set(wf_map["evolution-controller.yml"]) if isinstance(wf_map["evolution-controller.yml"], (set, list, tuple)) else set()
            if up_libs and "upstream_updated_libs" not in ev_inputs:
                return ChannelVote("ch5_registration_and_caps", False, "self-bump upstream_updated_libs is not accepted by evolution-controller.yml")
            return ChannelVote("ch5_registration_and_caps", True, f"self-bump validated for {evo_br} ({t_tc}, floor={floor_bps} bps)")
        if kind != "library":
            return ChannelVote("ch5_registration_and_caps", False, f"unsupported kind: {kind!r}")
        if entry.get("enabled") is not True:
            return ChannelVote("ch5_registration_and_caps", False, "source is disabled (enabled != true)")
        target = _effective_target(entry, default_target)
        if not isinstance(target, str) or target not in ("sandbox", "prod"):
            return ChannelVote("ch5_registration_and_caps", False, f"invalid target: {target!r}")
        commit = entry.get("commit")
        if not isinstance(commit, str) or not SHA_RE.fullmatch(commit):
            return ChannelVote("ch5_registration_and_caps", False, "commit must be a 40-char lowercase hex SHA")
        nonce = entry.get("retry_nonce", 0)
        if not isinstance(nonce, int) or isinstance(nonce, bool) or not (0 <= nonce <= HARD_MAX_RETRY_NONCE):
            return ChannelVote("ch5_registration_and_caps", False, f"retry_nonce out of bounds (0..{HARD_MAX_RETRY_NONCE})")

        opts = entry.get("options")
        if not isinstance(opts, dict):
            return ChannelVote("ch5_registration_and_caps", False, "missing options object")
        if opts.get("frugal_fallback", "off") not in ("off", "auto", "always", "on"):
            return ChannelVote("ch5_registration_and_caps", False, "invalid options.frugal_fallback")
        if opts.get("per_module_export", "off") not in ("off", "fallback", "on", "only", "shadow"):
            return ChannelVote("ch5_registration_and_caps", False, "invalid options.per_module_export")
        if opts.get("split_check", "off") not in ("off", "shadow", "auto", "always", "on"):
            return ChannelVote("ch5_registration_and_caps", False, "invalid options.split_check")
        swap = opts.get("heavy_swap_gb", 0)
        if not isinstance(swap, int) or isinstance(swap, bool) or not (0 <= swap <= HARD_MAX_SWAP_GB):
            return ChannelVote("ch5_registration_and_caps", False, f"heavy_swap_gb exceeds server cap (0..{HARD_MAX_SWAP_GB})")
        parts = opts.get("parts_size", 300)
        if not isinstance(parts, int) or isinstance(parts, bool) or not (HARD_MIN_PARTS_SIZE <= parts <= HARD_MAX_PARTS_SIZE):
            return ChannelVote(
                "ch5_registration_and_caps",
                False,
                f"parts_size outside server bounds ({HARD_MIN_PARTS_SIZE}..{HARD_MAX_PARTS_SIZE})",
            )
        only_mods = opts.get("only_modules", [])
        if (
            not isinstance(only_mods, list)
            or len(only_mods) > HARD_MAX_ONLY_MODULES
            or any(not is_valid_lean_module_name(m) for m in only_mods)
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

        setup_ready: set[str] = set(world.get("setup_completed_sources") or ())
        action = "bump-sharded.yml" if key in setup_ready else "setup-auto.yml"
        wf_map = world.get("workflow_inputs")
        if isinstance(wf_map, dict) and isinstance(wf_map.get(action), (set, list, tuple)):
            wf_inputs = set(wf_map[action])
        else:
            wf_inputs = set(DEFAULT_WORKFLOW_INPUTS[action])

        unsupported = _validate_workflow_option_support(action, target, opts, wf_inputs)
        if unsupported is not None:
            return ChannelVote("ch5_registration_and_caps", False, unsupported)

        return ChannelVote("ch5_registration_and_caps", True, "dual-registered, workflow-compatible, and within all server-side caps")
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
    default_target = _resolve_default_target(global_cfg)
    sources_map: dict[str, Any] = intake_cfg["sources"]
    setup_ready: set[str] = set(world.get("setup_completed_sources") or ())
    decisions: list[SourceDecision] = []
    dispatched = 0

    for key in sorted(sources_map):
        entry = sources_map[key]
        entry_dict = entry if isinstance(entry, dict) else {}
        cfg_hash = (
            compute_config_hash(entry_dict, default_target=default_target)
            if entry_dict.get("kind") in ("library", "self-bump")
            else None
        )

        votes = [
            ch1_tengoku_main(key, entry_dict, world, default_target=default_target),
            ch2_open_prs(key, entry_dict, world, default_target=default_target),
            ch3_runner_and_budget(key, global_cfg, world, dispatched_this_tick=dispatched),
            ch4_ledger(key, entry_dict, cfg_hash or "", world),
            ch5_registration_and_caps(key, entry, world, default_target=default_target),
        ]
        unanimous_go = all(v.go for v in votes)
        action: str | None = None
        target_repo: str | None = None
        if unanimous_go:
            dispatched += 1
            target_repo = "competemath/emissary-archangel"
            if entry_dict.get("kind") == "self-bump":
                action = "evolution-controller.yml"
            else:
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


def _gh_json(args: list[str], extra_env: dict[str, str] | None = None) -> Any:
    env = os.environ.copy()
    if extra_env:
        env.update(extra_env)
    proc = subprocess.run(["gh", *args], capture_output=True, text=True, check=False, env=env)
    if proc.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args[:3])} failed (exit {proc.returncode}): {proc.stderr.strip()[:200]}")
    return json.loads(proc.stdout)


def _gh_paginated_list(endpoint: str) -> list[dict[str, Any]]:
    """Fetch every page of a JSON-array GitHub REST endpoint via `--paginate --slurp` (never silently truncated)."""
    pages = _gh_json(["api", "--paginate", "--slurp", endpoint])
    if not isinstance(pages, list):
        raise RuntimeError(f"expected paginated list from {endpoint}")
    flat: list[dict[str, Any]] = []
    for page in pages:
        if not isinstance(page, list):
            raise RuntimeError(f"malformed page payload from {endpoint}")
        for row in page:
            if not isinstance(row, dict):
                raise RuntimeError(f"malformed row payload from {endpoint}")
            flat.append(row)
    return flat


def _gh_paginated_object_array(endpoint: str, list_key: str) -> list[dict[str, Any]]:
    """Fetch every page of a `{list_key: [...]}` GitHub REST endpoint via `--paginate --slurp`."""
    pages = _gh_json(["api", "--paginate", "--slurp", endpoint])
    if not isinstance(pages, list):
        raise RuntimeError(f"expected paginated list of page objects from {endpoint}")
    flat: list[dict[str, Any]] = []
    for page in pages:
        if not isinstance(page, dict) or not isinstance(page.get(list_key), list):
            raise RuntimeError(f"malformed page payload (missing {list_key}) from {endpoint}")
        for row in page[list_key]:
            if not isinstance(row, dict):
                raise RuntimeError(f"malformed {list_key} row from {endpoint}")
            flat.append(row)
    return flat


def _gh_repo_file_json(repo: str, path: str, ref: str = "main") -> Any:
    obj = _gh_json(["api", f"repos/{repo}/contents/{path}?ref={ref}"])
    if not isinstance(obj, dict) or "content" not in obj:
        raise RuntimeError(f"malformed file payload for {repo}:{path}")
    content_b64 = str(obj.get("content") or "")
    if not content_b64.strip() and obj.get("sha"):
        blob = _gh_json(["api", f"repos/{repo}/git/blobs/{obj['sha']}"])
        content_b64 = str(blob.get("content") or "")
    raw = base64.b64decode(content_b64).decode("utf-8")
    return json.loads(raw)


def _load_tengoku_manifest_summary(key: str) -> dict[str, Any]:
    """Read `data/intake/<key>/manifest.jsonl` on `competemath/tengoku` `main` to extract merged commit & modules."""
    obj = _gh_json(["api", f"repos/competemath/tengoku/contents/data/intake/{key}/manifest.jsonl?ref=main"])
    if not isinstance(obj, dict):
        raise RuntimeError(f"malformed manifest metadata for {key}")
    content_b64 = str(obj.get("content") or "")
    if not content_b64.strip() and obj.get("sha"):
        blob = _gh_json(["api", f"repos/competemath/tengoku/git/blobs/{obj['sha']}"])
        content_b64 = str(blob.get("content") or "")
    raw = base64.b64decode(content_b64).decode("utf-8")
    merged_commit: str | None = None
    modules: set[str] = set()
    for line in raw.splitlines():
        line = line.strip()
        if not line:
            continue
        rec = json.loads(line)
        if not isinstance(rec, dict):
            raise RuntimeError(f"malformed manifest record for {key}: expected JSON object")
        src_url = rec.get("source_url")
        if not isinstance(src_url, str) or not src_url:
            raise RuntimeError(f"malformed manifest record for {key}: missing source_url")
        m = BLOB_COMMIT_RE.search(src_url)
        if not m:
            raise RuntimeError(f"malformed manifest record for {key}: missing commit SHA in source_url")
        if merged_commit is None:
            merged_commit = m.group(1)
        src_path = rec.get("source_path")
        if not isinstance(src_path, str) or not src_path.endswith(".lean") or src_path == ".lean":
            raise RuntimeError(f"malformed manifest record for {key}: invalid source_path")
        stem_parts = src_path[: -len(".lean")].split("/")
        if any(not part or part in (".", "..") for part in stem_parts):
            raise RuntimeError(f"malformed manifest record for {key}: invalid source_path segments")
        modules.add(".".join(_esc_lean_module_component(part) for part in stem_parts))
    if not modules or merged_commit is None:
        raise RuntimeError(f"malformed or empty manifest.jsonl for {key}")
    return {"commit": merged_commit, "modules": sorted(modules)}


def load_live_world(emissary_root: Path, dead_drop_repo: str = "competemath/dead-drop") -> tuple[Any, dict[str, Any]]:
    """Fetch live read-only state across `dead-drop`, `tengoku`, and `emissary-archangel` (fail-closed on any malformed API payload)."""
    if not re.match(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$", dead_drop_repo):
        raise ValueError(f"invalid dead_drop_repo: {dead_drop_repo!r}")

    intake_cfg = _gh_repo_file_json(dead_drop_repo, "intake.json")
    configured_keys: set[str] = set()
    if isinstance(intake_cfg, dict) and isinstance(intake_cfg.get("sources"), dict):
        configured_keys = {k for k in intake_cfg["sources"] if isinstance(k, str) and KEY_RE.fullmatch(k)}

    # Channel 4: `dead-drop/ledger` MUST return a JSON directory listing (contains `.gitkeep` + `*.json`).
    ledgers: dict[str, Any] = {}
    listing = _gh_json(["api", f"repos/{dead_drop_repo}/contents/ledger?ref=main"])
    if not isinstance(listing, list):
        raise RuntimeError("fail-closed: dead-drop contents/ledger did not return a JSON list")
    for item in listing:
        if not isinstance(item, dict):
            raise RuntimeError("fail-closed: malformed entry in dead-drop contents/ledger")
        name = str(item.get("name") or "")
        if name.endswith(".json"):
            stem = name[: -len(".json")]
            ledgers[stem] = _gh_repo_file_json(dead_drop_repo, f"ledger/{name}")

    with open(emissary_root / "sources.json", encoding="utf-8") as f:
        emissary_sources = json.load(f)["sources"]
    tengoku_registry = _gh_repo_file_json("competemath/tengoku", "schemas/sources.json")

    # Channel 1: check `data/intake/<key>/` directories (and any `<key>.json` entries) on `competemath/tengoku` `main`.
    tengoku_ingested: dict[str, Any] = {}
    intake_listing = _gh_json(["api", "repos/competemath/tengoku/contents/data/intake?ref=main"])
    if not isinstance(intake_listing, list):
        raise RuntimeError("fail-closed: tengoku contents/data/intake did not return a JSON list")
    for item in intake_listing:
        if not isinstance(item, dict):
            raise RuntimeError("fail-closed: malformed entry in tengoku contents/data/intake")
        nm = str(item.get("name") or "")
        item_type = str(item.get("type") or "")
        if item_type == "dir" and KEY_RE.fullmatch(nm):
            if nm in configured_keys:
                tengoku_ingested[nm] = _load_tengoku_manifest_summary(nm)
            else:
                tengoku_ingested[nm] = True
        elif nm.endswith(".json"):
            tengoku_ingested[nm[: -len(".json")]] = True

    # Channel 2: fully paginated open PRs across tengoku, tengoku-sandbox, and emissary-archangel (no 200-row ceiling).
    open_prs: list[dict[str, Any]] = []
    for repo in ("competemath/tengoku", "competemath/tengoku-sandbox", "competemath/emissary-archangel"):
        prs = _gh_paginated_list(f"repos/{repo}/pulls?state=open&per_page=100")
        for pr in prs:
            head = pr.get("head") if isinstance(pr.get("head"), dict) else {}
            open_prs.append(
                {
                    "repo": repo,
                    "number": pr.get("number"),
                    "title": pr.get("title"),
                    "headRefName": head.get("ref"),
                }
            )

    # Channel 3: paginated active workflow runs + queued/in-progress JOB count across the 20-runner org pool + 24h dispatches.
    active_runs: list[dict[str, Any]] = []
    active_runner_jobs = 0
    for repo in MONITORED_REPOS:
        seen_run_ids: set[int] = set()
        for st in ("in_progress", "queued"):
            runs = _gh_paginated_object_array(f"repos/{repo}/actions/runs?status={st}&per_page=100", "workflow_runs")
            for r in runs:
                run_id = r.get("id")
                if not isinstance(run_id, int) or isinstance(run_id, bool):
                    raise RuntimeError(f"fail-closed: missing id in active run on {repo}")
                if run_id in seen_run_ids:
                    continue
                seen_run_ids.add(run_id)
                active_runs.append(
                    {
                        "databaseId": run_id,
                        "displayTitle": r.get("display_title") or r.get("name") or "",
                        "workflowName": r.get("name") or "",
                        "createdAt": r.get("created_at") or "",
                    }
                )
                jobs_list = _gh_paginated_object_array(f"repos/{repo}/actions/runs/{run_id}/jobs?per_page=100", "jobs")
                for jb in jobs_list:
                    if jb.get("status") in ("queued", "in_progress", "waiting", "pending"):
                        active_runner_jobs += 1

    since_iso = (datetime.now(tz=UTC) - timedelta(hours=24)).strftime("%Y-%m-%dT%H:%M:%SZ")
    recent_24h = 0
    for wf_name in ("setup-auto.yml", "bump-sharded.yml", "evolution-controller.yml"):
        resp = _gh_json(
            [
                "api",
                f"repos/competemath/emissary-archangel/actions/workflows/{wf_name}/runs?event=workflow_dispatch&created=%3E%3D{since_iso}&per_page=100",
            ]
        )
        wf_runs = resp.get("workflow_runs") if isinstance(resp, dict) else None
        if not isinstance(wf_runs, list):
            raise RuntimeError(f"fail-closed: malformed workflow_runs for {wf_name}")
        total_count = resp.get("total_count")
        recent_24h += int(total_count) if isinstance(total_count, int) else len(wf_runs)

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

    def _read_validated_toolchain(repo: str) -> str:
        tc_obj = _gh_json(["api", f"repos/{repo}/contents/lean-toolchain?ref=main"])
        if not isinstance(tc_obj, dict) or not isinstance(tc_obj.get("content"), str) or not tc_obj["content"].strip():
            raise RuntimeError(f"fail-closed: malformed {repo} lean-toolchain payload")
        decoded = base64.b64decode(tc_obj["content"]).decode("utf-8").strip()
        if not TOOLCHAIN_RE.fullmatch(decoded):
            raise RuntimeError(f"fail-closed: invalid {repo} lean-toolchain payload: {decoded!r}")
        return decoded

    tengoku_main_tc = _read_validated_toolchain("competemath/tengoku")
    tengoku_sandbox_tc: str | None = None
    try:
        tengoku_sandbox_tc = _read_validated_toolchain("competemath/tengoku-sandbox")
    except Exception:
        tengoku_sandbox_tc = None

    world = {
        "tengoku_ingested": tengoku_ingested,
        "tengoku_main_toolchain": tengoku_main_tc,
        "tengoku_sandbox_toolchain": tengoku_sandbox_tc,
        "open_prs": open_prs,
        "active_runs": active_runs,
        "active_runner_jobs": active_runner_jobs,
        "recent_cannon_dispatches_24h": recent_24h,
        "ledgers": ledgers,
        "emissary_sources": emissary_sources,
        "tengoku_registry": tengoku_registry,
        "setup_completed_sources": setup_completed,
        "workflow_inputs": discover_workflow_inputs(emissary_root),
    }
    return intake_cfg, world


def build_dispatch_command(
    decision: SourceDecision,
    intake_cfg: dict[str, Any],
    workflow_inputs: dict[str, set[str]] | None = None,
) -> list[str]:
    """Build the exact `gh workflow run` argv for `decision.action` forwarding every validated option."""
    key = decision.source
    if not KEY_RE.fullmatch(key):
        raise ValueError(f"refusing invalid source key: {key!r}")
    action = decision.action
    if action not in ("setup-auto.yml", "bump-sharded.yml", "evolution-controller.yml"):
        raise ValueError(f"unsupported dispatch action: {action!r}")
    target_repo = decision.target_repo or "competemath/emissary-archangel"
    if target_repo != "competemath/emissary-archangel":
        raise ValueError(f"unsupported dispatch repository: {target_repo!r}")

    entry = intake_cfg["sources"][key]
    default_target = _resolve_default_target(intake_cfg.get("global"))
    raw_target = _effective_target(entry, default_target)
    if not isinstance(raw_target, str) or raw_target not in ("sandbox", "prod"):
        raise ValueError(f"refusing dispatch for {key}: invalid target: {raw_target!r}")
    eff_target = raw_target

    if action == "evolution-controller.yml":
        allow_colab = entry.get("allow_colab_patches", True)
        if not isinstance(allow_colab, bool):
            raise ValueError(f"refusing dispatch for {key}: allow_colab_patches must be boolean, got {allow_colab!r}")
        floor_bps = entry.get("preservation_floor_bps", 9999)
        if not isinstance(floor_bps, int) or isinstance(floor_bps, bool) or floor_bps != 9999:
            raise ValueError(f"refusing dispatch for {key}: preservation_floor_bps must be 9999, got {floor_bps!r}")
        up_libs = entry.get("upstream_updated_libs", [])
        if not isinstance(up_libs, list) or any(not isinstance(u, str) or not KEY_RE.fullmatch(u) for u in up_libs):
            raise ValueError(f"refusing dispatch for {key}: invalid upstream_updated_libs")
        cmd = [
            "gh",
            "workflow",
            "run",
            action,
            "-R",
            target_repo,
            "-f",
            f"key={key}",
            "-f",
            f"target_toolchain={entry['target_toolchain']}",
            "-f",
            f"target_mathlib={entry['target_mathlib']}",
            "-f",
            f"evolution_branch={entry['evolution_branch']}",
            "-f",
            f"preservation_floor_bps={floor_bps}",
            "-f",
            f"step_minors={int(entry.get('step_minors', 2))}",
            "-f",
            f"allow_colab_patches={'true' if allow_colab else 'false'}",
            "-f",
            f"target={eff_target}",
            "-f",
            "dry_run=false",
        ]
        if up_libs:
            cmd.extend(["-f", f"upstream_updated_libs={','.join(sorted(set(up_libs)))}"])
        return cmd

    opts = entry["options"]
    wf_map = workflow_inputs if workflow_inputs is not None else DEFAULT_WORKFLOW_INPUTS
    wf_inputs = set(wf_map.get(action) or DEFAULT_WORKFLOW_INPUTS[action])

    unsupported = _validate_workflow_option_support(action, eff_target, opts, wf_inputs)
    if unsupported is not None:
        raise ValueError(f"refusing dispatch for {key}: {unsupported}")

    cmd = [
        "gh",
        "workflow",
        "run",
        action,
        "-R",
        target_repo,
        "-f",
        f"key={key}",
    ]

    if "dry_run" in wf_inputs:
        cmd.extend(["-f", "dry_run=false"])

    if "parts" in wf_inputs:
        parts_size = int(opts.get("parts_size", 300))
        cmd.extend(["-f", f"parts={parts_size}"])
    elif "parts_size" in wf_inputs:
        cmd.extend(["-f", f"parts_size={int(opts.get('parts_size', 300))}"])

    swap_gb = int(opts.get("heavy_swap_gb", 0))
    only_mods = list(opts.get("only_modules") or [])
    if "heavy" in wf_inputs:
        heavy_segments: list[str] = []
        if swap_gb > 0:
            heavy_segments.append(f"swap_gb={swap_gb}")
        if only_mods:
            heavy_segments.append(f"only_modules={','.join(only_mods)}")
        if heavy_segments:
            cmd.extend(["-f", f"heavy={';'.join(heavy_segments)}"])
    else:
        if "heavy_swap_gb" in wf_inputs and swap_gb > 0:
            cmd.extend(["-f", f"heavy_swap_gb={swap_gb}"])
        if "only_modules" in wf_inputs and only_mods:
            cmd.extend(["-f", f"only_modules={','.join(only_mods)}"])

    for opt_key in ("frugal_fallback", "per_module_export", "split_check"):
        if opt_key in wf_inputs and opt_key in opts:
            cmd.extend(["-f", f"{opt_key}={opts[opt_key]}"])

    if "target" in wf_inputs:
        cmd.extend(["-f", f"target={eff_target}"])
    if "commit" in wf_inputs and isinstance(entry.get("commit"), str):
        cmd.extend(["-f", f"commit={entry['commit']}"])
    if "retry_nonce" in wf_inputs:
        cmd.extend(["-f", f"retry_nonce={int(entry.get('retry_nonce', 0))}"])

    return cmd


def record_running_ledger_entry(
    decision: SourceDecision,
    intake_cfg: dict[str, Any],
    dead_drop_repo: str = "competemath/dead-drop",
    ledger_token: str | None = None,
) -> None:
    """Persist `status: 'running'` to `dead-drop/ledger/<key>.json` before dispatching so Channel 4 locks immediately."""
    key = decision.source
    if not KEY_RE.fullmatch(key):
        raise ValueError(f"invalid source key: {key!r}")
    if not re.match(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$", dead_drop_repo):
        raise ValueError(f"invalid dead_drop_repo: {dead_drop_repo!r}")

    token = (ledger_token if ledger_token is not None else os.environ.get("DEAD_DROP_LEDGER_TOKEN") or "").strip()
    if not token:
        raise RuntimeError("fail-closed: DEAD_DROP_LEDGER_TOKEN is required to write running lock before live dispatch")

    entry = intake_cfg["sources"][key]
    default_target = _resolve_default_target(intake_cfg.get("global"))
    cfg_hash = decision.config_hash or compute_config_hash(entry, default_target=default_target)
    token_env = {"GH_TOKEN": token}
    path = f"repos/{dead_drop_repo}/contents/ledger/{key}.json"

    existing_sha: str | None = None
    probe = subprocess.run(
        ["gh", "api", f"{path}?ref=main"],
        capture_output=True,
        text=True,
        check=False,
        env={**os.environ, **token_env},
    )
    if probe.returncode == 0:
        existing_obj = json.loads(probe.stdout)
        if not isinstance(existing_obj, dict) or not isinstance(existing_obj.get("sha"), str) or not existing_obj["sha"]:
            raise RuntimeError(f"fail-closed: malformed ledger metadata for {key}")
        existing_sha = existing_obj["sha"]
        content_b64 = str(existing_obj.get("content") or "")
        if not content_b64.strip():
            blob = _gh_json(["api", f"repos/{dead_drop_repo}/git/blobs/{existing_sha}"], extra_env=token_env)
            content_b64 = str(blob.get("content") or "") if isinstance(blob, dict) else ""
        if not content_b64.strip():
            raise RuntimeError(f"fail-closed: empty ledger payload for {key}")
        live_rec = json.loads(base64.b64decode(content_b64).decode("utf-8"))
        recheck = ch4_ledger(key, entry, cfg_hash, {"ledgers": {key: live_rec}})
        if not recheck.go:
            raise RuntimeError(f"fail-closed: concurrent or terminal ledger lock present for {key}: {recheck.reason}")
    elif "404" not in probe.stderr and "Not Found" not in probe.stderr:
        raise RuntimeError(f"fail-closed: unable to inspect ledger/{key}.json before dispatch: {probe.stderr.strip()[:200]}")

    payload_doc = {
        "source": key,
        "last_commit": entry["target_toolchain"] if entry.get("kind") == "self-bump" else entry["commit"],
        "config_hash": cfg_hash,
        "retry_nonce": int(entry.get("retry_nonce", 0)),
        "status": "running",
        "action": decision.action,
        "run_url": None,
        "pr_urls": [],
        "failure_reason": None,
        "updated_at": datetime.now(tz=UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    encoded_content = base64.b64encode((json.dumps(payload_doc, indent=2) + "\n").encode("utf-8")).decode("ascii")
    gh_cmd = [
        "api",
        "-X",
        "PUT",
        path,
        "-f",
        f"message=chore(ledger): mark {key} running via cannon-poll",
        "-f",
        f"content={encoded_content}",
        "-f",
        "branch=main",
    ]
    if existing_sha:
        gh_cmd.extend(["-f", f"sha={existing_sha}"])
    _gh_json(gh_cmd, extra_env=token_env)


def dispatch_decision(
    decision: SourceDecision,
    intake_cfg: dict[str, Any],
    workflow_inputs: dict[str, set[str]] | None = None,
    dead_drop_repo: str = "competemath/dead-drop",
    ledger_token: str | None = None,
) -> list[str]:
    """Write `running` lock to `dead-drop/ledger/<key>.json`, then dispatch `decision.action` with validated inputs."""
    cmd = build_dispatch_command(decision, intake_cfg, workflow_inputs=workflow_inputs)
    record_running_ledger_entry(
        decision,
        intake_cfg,
        dead_drop_repo=dead_drop_repo,
        ledger_token=ledger_token,
    )
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise SystemExit(f"cannon_poll: dispatch failed for {decision.source}: {proc.stderr.strip()}")
    return cmd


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
        wf_inputs = world.get("workflow_inputs") if isinstance(world.get("workflow_inputs"), dict) else None
        for d in decisions:
            if d.fire:
                dispatch_decision(
                    d,
                    intake_cfg,
                    workflow_inputs=wf_inputs,
                    dead_drop_repo=args.dead_drop_repo,
                )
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
