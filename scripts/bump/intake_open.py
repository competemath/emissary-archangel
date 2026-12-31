#!/usr/bin/env python3
"""intake_open.py — open the next intake / extend PRs of the factory's finished bundles. Runs in GitHub Actions (intake-open.yml), as the intake App.

  intake_open.py [--target competemath/tengoku] [--max-open 80] [--daily-cap 400] [--per-tick 12] [--pace 90] [--keys "a b"] [--auto-merge] [--dry-run]

State is what GitHub says and nothing else: the factory's successful bump runs (bundles are kept 3 days) and the PR branches `intake/<key>-<run>[-part-NNN]` of the target.
For every library with a finished bundle:
  * one open PR per library at a time;
  * part 1 opens when the library has no PR that merged; part N+1 opens when part N is merged (`Depends-On`), from the SAME run (a later run needs a recut from the tree);
  * a library whose last part merged, a library that arrived as one unparted bundle, a library that is in the tree without an intake (seeded, hand-made), and a PR closed without merging for this run are left alone;
  * a bundle with no verified theorem is refused by open_intake_pr.py and costs nothing but the attempt.
How many it opens in one tick is the smallest of: room under --max-open open PRs, what is left of --daily-cap for the last 24 hours (counted from the App's own PRs), --per-tick.
The pace between two PRs is --pace seconds (GitHub flagged a bot account that opened 38 in minutes). `--auto-merge` arms the merge queue on EXTEND parts; `--auto-merge-first` on a first part too (the user's call, 2026-10-10: automate it all; a first part adds a line to
Tengoku/All.lean, which CODEOWNERS no longer owns, and the gates decide who may edit it). Whether the lane is on at all is the workflow's switch (the repository variable LANE_ENABLED).
"""

from __future__ import annotations

import argparse
import base64
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bundle_tar import write_tar  # noqa: E402
from isnad_tag import canonical_text  # noqa: E402
from open_intake_pr import choose_free_gap, occupied_gaps_of_line, pascal, target_env, with_import  # noqa: E402

FACTORY = "competemath/emissary-archangel"
TARGET = "competemath/tengoku"
ALLOWED_TARGETS = ("competemath/tengoku", "competemath/tengoku-sandbox")
SAFE_REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
SAFE_KEY_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{0,127}$")
SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
SAFE_API_PATH_RE = re.compile(r"^repos/competemath/(?:tengoku|tengoku-sandbox)/[^\x00-\x20\\]{1,400}$")
TRANSIENT_API_ERR = re.compile(r"HTTP 5\d\d|timed out|timeout|connection reset|EOF|unexpected end of JSON input", re.I)
IDEMPOTENT_GIT_WRITE = re.compile(r"/git/(?:blobs|trees)$")
BRANCH = re.compile(
    r"^intake/(?:(?P<evo>v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)/)?(?P<key>[^/]+)-(?P<run>\d{9,})(?:-part-(?P<part>\d+))?$"
)
RUN_TITLE = re.compile(
    r"^bump(?:-sharded)? (?P<key>\S+?)(?P<tree> \(from tree\))?(?: \[(?P<branch>evolution/v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)\])?$"
)  # a recut that continues after what the tree has says so in its title; evolution bumps carry `[evolution/v4.XX.Y]`
OF_TOTAL = re.compile(r"part (\d+) of (\d+)")
MAIN = "main"
EVO_BRANCH_RE = re.compile(r"^(?:evolution|evolution/v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)$")
TOOLCHAIN_TAG_RE = re.compile(r"^leanprover/lean4:(v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)$")
KEEP = timedelta(hours=72)  # the factory's artifacts are kept 3 days


def resolve_evo_id(base_branch: str = MAIN, evo_tag: str | None = None) -> str | None:
    if base_branch == MAIN:
        return None
    if base_branch == "evolution":
        if not evo_tag or not re.fullmatch(r"v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?", evo_tag):
            raise ValueError(f"permanent branch 'evolution' requires active bump id (got {evo_tag!r})")
        return evo_tag
    return base_branch.split("/", 1)[1]


@dataclass(frozen=True)
class Pr:
    number: int
    state: str  # OPEN | CLOSED | MERGED
    key: str
    run: int
    part: int
    title: str
    parted: bool = True  # the branch has `-part-NNN`: the library was cut into parts; an older bundle is a single `intake/<key>-<run>`


def trusted_author_logins(author: str) -> frozenset[str]:
    """Canonical GitHub login forms for the trusted intake App (`app/<slug>` in GraphQL/CLI, `<slug>[bot]` in REST)."""
    raw = (author or "").strip()
    if raw.startswith("app/"):
        slug = raw[4:]
    elif raw.endswith("[bot]"):
        slug = raw[:-5]
    else:
        slug = raw
    if not slug or not SAFE_KEY_RE.fullmatch(slug):
        return frozenset()
    return frozenset({f"app/{slug}", f"{slug}[bot]"})


def _row_has_trusted_repo_and_author(row: dict, target: str, author: str) -> bool:
    if row.get("isCrossRepository") is not False:
        return False
    head_repo = row.get("headRepository") if isinstance(row.get("headRepository"), dict) else {}
    head_owner = row.get("headRepositoryOwner") if isinstance(row.get("headRepositoryOwner"), dict) else {}
    nwo = str(head_repo.get("nameWithOwner") or "")
    if not nwo and head_owner.get("login") and head_repo.get("name"):
        nwo = f"{head_owner['login']}/{head_repo['name']}"
    if nwo != target:
        return False
    pr_author = row.get("author") if isinstance(row.get("author"), dict) else {}
    if pr_author.get("is_bot") is not True or str(pr_author.get("login") or "") not in trusted_author_logins(author):
        return False
    return True


def verified_run_ids_by_key(rows: list[dict], base_branch: str = MAIN, evo_tag: str | None = None) -> dict[str, set[int]]:
    """All succeeded main-branch factory run IDs by library key matching `base_branch` / `evo_tag`."""
    evo_id = resolve_evo_id(base_branch, evo_tag)
    want_branch = None if evo_id is None else f"evolution/{evo_id}"
    out: dict[str, set[int]] = {}
    for r in rows:
        m = RUN_TITLE.match(str(r.get("displayTitle") or ""))
        if not m or r.get("conclusion") != "success" or r.get("headBranch") != MAIN or m["branch"] != want_branch:
            continue
        rid = r.get("databaseId")
        if isinstance(rid, int) and rid > 0:
            out.setdefault(m["key"], set()).add(rid)
    return out


def is_verified_open_intake_pr(
    row: dict,
    *,
    target: str,
    author: str,
    factory: str,
    key: str,
    run_id: int,
    valid_runs_by_key: dict[str, set[int]],
) -> bool:
    """Fail-closed provenance gate for open PR reconciliation (CMO-FD-17): requires same-repository non-fork head,
    trusted intake bot author, and a succeeded main-branch factory run referenced in the PR body."""
    if not _row_has_trusted_repo_and_author(row, target, author):
        return False
    if run_id not in valid_runs_by_key.get(key, set()):
        return False
    body = str(row.get("body") or "")
    if f"https://github.com/{factory}/actions/runs/{run_id}" not in body:
        return False
    return True


def _parse_attestation_certs(raw_json: str) -> list[dict]:
    try:
        entries = json.loads(raw_json or "[]")
    except ValueError:
        return []
    if not isinstance(entries, list):
        return []
    certs: list[dict] = []
    for entry in entries:
        if not isinstance(entry, dict):
            continue
        vr = entry.get("verificationResult")
        sig = vr.get("signature") if isinstance(vr, dict) else None
        cert = sig.get("certificate") if isinstance(sig, dict) else None
        if isinstance(cert, dict):
            certs.append(cert)
    return certs


def parse_prs(
    rows: list[dict],
    base_branch: str = MAIN,
    evo_tag: str | None = None,
    *,
    target: str | None = None,
    author: str | None = None,
) -> dict[str, list[Pr]]:
    """The intake PRs of the target by library, from `gh pr list --json number,state,headRefName,title,...`."""
    want_evo = resolve_evo_id(base_branch, evo_tag)
    out: dict[str, list[Pr]] = {}
    for r in rows:
        if target and author and any(k in r for k in ("isCrossRepository", "headRepository", "author")):
            if not _row_has_trusted_repo_and_author(r, target, author):
                continue
        m = BRANCH.match(r["headRefName"])
        if m and m["evo"] == want_evo:
            out.setdefault(m["key"], []).append(Pr(r["number"], r["state"], m["key"], int(m["run"]), int(m["part"] or 1), r.get("title", ""), bool(m["part"])))
    return out


def newest_bundles(rows: list[dict], now: datetime, base_branch: str = MAIN, evo_tag: str | None = None) -> dict[str, tuple[int, str, bool]]:
    """key -> (run id, created, from_tree) of the newest successful bump run of each library whose artifacts are still kept; `rows` are `gh run list --json databaseId,displayTitle,conclusion,createdAt`.
    from_tree: the run is a recut whose parts continue after the parts the tree already has."""
    evo_id = resolve_evo_id(base_branch, evo_tag)
    want_branch = None if evo_id is None else f"evolution/{evo_id}"
    best: dict[str, tuple[int, str, bool]] = {}
    for r in rows:
        m = RUN_TITLE.match(r["displayTitle"])
        if not m or r["conclusion"] != "success":
            continue
        if m["branch"] != want_branch:
            continue
        if r.get("headBranch") != MAIN:  # only code that was reviewed and merged opens pull requests: a trial run from a feature branch (stafford38-formal 2026-10-28) has no parts and failed every tick for a day
            continue
        if now - datetime.fromisoformat(r["createdAt"].replace("Z", "+00:00")) > KEEP:
            continue
        if m["key"] not in best or r["createdAt"] > best[m["key"]][1]:
            best[m["key"]] = (r["databaseId"], r["createdAt"], bool(m["tree"]))
    return best


def last_part_merged(merged: list[Pr]) -> bool:
    t = OF_TOTAL.search(merged[-1].title)
    return bool(t) and int(t.group(1)) >= int(t.group(2))


def parts_still_owed(mine: list[Pr]) -> bool:
    """the last merged part's title says 'part N of M' with N < M: parts are expected, a missing archive is then a failure"""
    merged = sorted((p for p in mine if p.state == "MERGED"), key=lambda p: p.part)
    t = OF_TOTAL.search(merged[-1].title) if merged else None
    return bool(t) and int(t.group(1)) < int(t.group(2))


def decide(mine: list[Pr], run: int | None, unmanaged_in_tree: bool, from_tree: bool = False, tree_last: int | None = None) -> tuple[str, str | dict]:
    """("open", {part, run, depends_on}) or ("skip", why) for one library. `from_tree`: the newest run is a recut cut from the tree, so its parts start at the next number and replace the old run's.
    `tree_last`: the highest part number the tree itself has (data/intake/<key>/parts/NNN.json). A recut is numbered from the tree, not from the pull requests: after a raze the old
    pull requests carry numbers the tree has forgotten (navier-stokes-euler, 2026-10-20: part 5 of an old run merged, the tree restarted at 001/002, the recut cut part 003 and the opener
    asked for part 6: 'the run has no part 6')."""
    if any(p.state == "OPEN" for p in mine):
        return "skip", "a pull request of this library is open"
    merged = sorted((p for p in mine if p.state == "MERGED"), key=lambda p: p.part)
    # the merged part says 'part N of N' for the run it came from. A recut cut from the tree after it (`from_tree`, a newer run) has parts after N (lean-pool, 2026-10-19: part 14 of 14 merged, and the
    # dups recut cut part 15): they are not behind the library's end. The run that has no such part is still found out when the part is opened ('the run has no part N: every part of it is in the tree').
    if merged and last_part_merged(merged) and not (from_tree and merged[-1].run != run):
        return "skip", "every part is in the tree"
    if merged and not merged[-1].parted and not OF_TOTAL.search(merged[-1].title):
        return "skip", "the library arrived as one bundle, not in parts: nothing follows it"  # leaninfotheory: 'part 2' of a run that has no part archives, every 10 minutes
    if run is None:
        return "skip", "no finished bundle"
    if not merged and unmanaged_in_tree:
        return "skip", "in the tree without an intake"
    nxt = merged[-1].part + 1 if merged else 1
    depends = f"#{merged[-1].number}" if merged else None
    if from_tree and tree_last is not None and merged:
        nxt = tree_last + 1
        depends = f"#{max(merged, key=lambda p: p.number).number}"  # the newest merged part: the tree's last
    if merged and merged[-1].run != run and not from_tree:
        return "skip", f"part {nxt} would come from run {run}, but part {merged[-1].part} merged from run {merged[-1].run}: needs a recut from the tree"
    if any(p.state == "CLOSED" and p.run == run and p.part == nxt for p in mine):
        return "skip", "closed without merging for this run: a person decides, or a newer run comes"
    return "open", {"part": nxt, "run": run, "depends_on": depends}


def budget(open_now: int, opened_24h: int, max_open: int, daily_cap: int, per_tick: int) -> int:
    return max(0, min(max_open - open_now, daily_cap - opened_24h, per_tick))


class Gh:
    """The calls that touch GitHub, in one place so a test can replace them."""

    def __init__(self, target: str, factory: str, author: str, base_branch: str = MAIN):
        self.target, self.factory, self.author, self.base_branch = target, factory, author, base_branch

    @staticmethod
    def run(*a: str, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
        return subprocess.run(["gh", *a], capture_output=True, text=True, env=env)

    def _target_env(self) -> dict[str, str] | None:
        return target_env(dict(os.environ)) if os.environ.get("TENGOKU_TOKEN") else None

    def json(self, *a: str, for_target: bool = False):
        r = self.run(*a, env=self._target_env() if for_target else None)
        if r.returncode:
            raise RuntimeError(f"gh {' '.join(a)}: {r.stderr.strip()[:300]}")
        return json.loads(r.stdout)

    def prs(self) -> list[dict]:
        return self.json(
            "pr",
            "list",
            "-R",
            self.target,
            "--base",
            self.base_branch,
            "--state",
            "all",
            "--limit",
            "2000",
            "--json",
            "number,state,headRefName,title,isCrossRepository,headRepository,headRepositoryOwner,author",
            for_target=True,
        )

    def runs(self) -> list[dict]:
        rows: list[dict] = []
        for wf in ("bump-library.yml", "bump-sharded.yml"):
            rows += self.json("run", "list", "-R", self.factory, "--workflow", wf, "--branch", MAIN, "--status", "success", "--limit", "200", "--json", "databaseId,displayTitle,conclusion,createdAt,headBranch")
        return rows

    def opened_since(self, since: datetime) -> int:
        q = f"author:{self.author} created:>={since.strftime('%Y-%m-%dT%H:%M:%SZ')}"
        return len(self.json("pr", "list", "-R", self.target, "--state", "all", "--search", q, "--limit", "1000", "--json", "number", for_target=True))

    def exists(self, path: str) -> bool:
        r = self.run("api", f"repos/{self.target}/contents/{path}?ref={self.base_branch}", "--silent", env=self._target_env())
        if r.returncode == 0:
            return True
        if "404" in r.stderr:
            return False
        raise RuntimeError(f"gh api contents/{path}: {r.stderr.strip()[:300]}")

    def tree_last_part(self, key: str) -> int | None:
        """The highest part number in the tree's data/intake/<key>/parts, or None when there is none (a library that came in one bundle, or is not there)."""
        r = self.run("api", f"repos/{self.target}/contents/data/intake/{key}/parts?ref={self.base_branch}", "--jq", "[.[].name]", env=self._target_env())
        if r.returncode:
            if "404" in r.stderr:
                return None
            raise RuntimeError(f"gh api contents/data/intake/{key}/parts: {r.stderr.strip()[:300]}")
        nums = [int(m.group(1)) for n in json.loads(r.stdout or "[]") if (m := re.fullmatch(r"(\d+)\.json", n))]
        return max(nums) if nums else None

    def unmanaged_in_tree(self, key: str) -> bool:
        return self.exists(f"Tengoku/{pascal(key)}") and not self.exists(f"data/intake/{key}/manifest.jsonl")

    def evolution_bump_id(self) -> str | None:
        if self.base_branch != "evolution":
            return None
        doc = self.json("api", f"repos/{self.target}/contents/lean-toolchain?ref={self.base_branch}", for_target=True)
        raw = base64.b64decode(doc.get("content", "")).decode("utf-8").strip()
        m = TOOLCHAIN_TAG_RE.fullmatch(raw)
        if not m:
            raise RuntimeError(f"{self.target} (evolution) lean-toolchain {raw!r} is not a supported v4.33+ tag")
        return m.group(1)

    def evolution_cache_ready(self, evo_id: str) -> bool:
        """Whether `build.yml` has published `cache-latest-evo-<evo_id>` on the target repository."""
        if not re.fullmatch(r"v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?", evo_id):
            raise ValueError(f"invalid evolution bump id: {evo_id!r}")
        r = self.run("api", f"repos/{self.target}/releases/tags/cache-latest-evo-{evo_id}", "--silent", env=self._target_env())
        if r.returncode == 0:
            return True
        if "404" in r.stderr:
            return False
        raise RuntimeError(f"gh api releases/tags/cache-latest-evo-{evo_id}: {r.stderr.strip()[:300]}")

    def _safe_target(self) -> str:
        for allowed in ALLOWED_TARGETS:
            if self.target == allowed:
                return allowed
        raise ValueError(f"unsupported target repository: {self.target!r}")

    def target_api(self, method: str, path: str, body: dict | None = None):
        if method not in ("GET", "POST", "PATCH") or not SAFE_API_PATH_RE.fullmatch(path) or ".." in path.split("/"):
            raise ValueError(f"refused API path: {method} {path[:120]}")
        cmd = ["gh", "api", "-X", method, path]
        if body is not None:
            cmd += ["--input", "-"]
        payload = json.dumps(body) if body is not None else None
        repeatable = method == "GET" or (method == "POST" and IDEMPOTENT_GIT_WRITE.search(path) is not None)
        attempts = 4 if repeatable else 1
        r: subprocess.CompletedProcess[str] | None = None
        for attempt in range(attempts):
            r = subprocess.run(cmd, input=payload, capture_output=True, text=True, env=self._target_env(), check=False)
            if r.returncode == 0 or not TRANSIENT_API_ERR.search(r.stderr or "") or attempt == attempts - 1:
                break
            time.sleep(2**attempt)
        assert r is not None
        if r.returncode != 0:
            raise RuntimeError(f"gh api {method} {path}: {(r.stderr or '').strip()[:300]}")
        return json.loads(r.stdout) if (r.stdout or "").strip() else {}

    def open_pr_states(self) -> list[dict]:
        tgt = self._safe_target()
        return self.json(
            "pr",
            "list",
            "-R",
            tgt,
            "--base",
            self.base_branch,
            "--state",
            "open",
            "--limit",
            "200",
            "--json",
            "number,headRefName,headRefOid,isCrossRepository,headRepository,headRepositoryOwner,author,body,mergeable,mergeStateStatus,autoMergeRequest,labels",
            for_target=True,
        )

    def base_all_lean_state(self) -> dict:
        tgt = self._safe_target()
        if self.base_branch != MAIN and not EVO_BRANCH_RE.fullmatch(self.base_branch):
            raise ValueError(f"invalid base_branch: {self.base_branch!r}")
        ref_doc = self.target_api("GET", f"repos/{tgt}/git/ref/heads/{self.base_branch}")
        base_sha = str(((ref_doc.get("object") or {}).get("sha")) or "")
        if not SHA40_RE.fullmatch(base_sha):
            raise RuntimeError(f"could not resolve {tgt}:{self.base_branch} commit SHA")
        commit_doc = self.target_api("GET", f"repos/{tgt}/git/commits/{base_sha}")
        base_tree_sha = str(((commit_doc.get("tree") or {}).get("sha")) or "")
        if not SHA40_RE.fullmatch(base_tree_sha):
            raise RuntimeError(f"could not resolve {tgt}@{base_sha[:10]} tree SHA")
        all_doc = self.target_api("GET", f"repos/{tgt}/contents/Tengoku/All.lean?ref={base_sha}")
        all_text = base64.b64decode(all_doc.get("content", "")).decode("utf-8")
        return {"base_sha": base_sha, "base_tree_sha": base_tree_sha, "all_text": all_text}

    def pr_all_lean_text(self, head_sha: str) -> str:
        tgt = self._safe_target()
        if not SHA40_RE.fullmatch(head_sha):
            raise ValueError(f"invalid head_sha: {head_sha!r}")
        doc = self.target_api("GET", f"repos/{tgt}/contents/Tengoku/All.lean?ref={head_sha}")
        return base64.b64decode(doc.get("content", "")).decode("utf-8")

    def _blob_bytes_by_sha(self, tgt: str, bsha: str) -> bytes:
        if not SHA40_RE.fullmatch(bsha):
            raise ValueError(f"invalid blob SHA: {bsha!r}")
        doc = self.target_api("GET", f"repos/{tgt}/git/blobs/{bsha}")
        return base64.b64decode(doc.get("content", ""))

    def _blob_at_commit(self, tgt: str, commit_sha: str, rel_path: str) -> bytes:
        if not SHA40_RE.fullmatch(commit_sha) or not rel_path or ".." in rel_path.split("/"):
            raise ValueError(f"invalid commit/path lookup: {commit_sha!r} {rel_path!r}")
        commit_doc = self.target_api("GET", f"repos/{tgt}/git/commits/{commit_sha}")
        tree_sha = str(((commit_doc.get("tree") or {}).get("sha")) or "")
        parts = [p for p in rel_path.split("/") if p]
        for idx, seg in enumerate(parts):
            if not SHA40_RE.fullmatch(tree_sha):
                raise RuntimeError(f"invalid tree SHA while resolving {rel_path}")
            tree_doc = self.target_api("GET", f"repos/{tgt}/git/trees/{tree_sha}")
            entries = tree_doc.get("tree") if isinstance(tree_doc.get("tree"), list) else []
            match = next((e for e in entries if isinstance(e, dict) and e.get("path") == seg), None)
            if match is None:
                raise RuntimeError(f"{rel_path} missing at {commit_sha[:10]}")
            if idx == len(parts) - 1:
                if match.get("type") != "blob":
                    raise RuntimeError(f"{rel_path} at {commit_sha[:10]} is not a blob")
                return self._blob_bytes_by_sha(tgt, str(match.get("sha") or ""))
            if match.get("type") != "tree":
                raise RuntimeError(f"{seg} in {rel_path} at {commit_sha[:10]} is not a tree")
            tree_sha = str(match.get("sha") or "")
        raise RuntimeError(f"empty path {rel_path!r}")

    def verify_open_pr_attestation(
        self,
        *,
        pr_number: int,
        key: str,
        part_no: int,
        run_id: int,
        head_ref: str,
        head_sha: str,
    ) -> list[tuple[str, str]]:
        """Fail-closed PR provenance & Sigstore SLSA bundle verification (CMO-FD-17).

        Verifies via GitHub's REST API that the PR lives in `self.target` (non-fork), targets `self.base_branch`,
        was opened by the trusted intake bot at `(head_ref, head_sha)`, touches only the expected intake/extend paths,
        and that the canonical archive rebuilt directly from the PR's Git blobs passes `gh attestation verify`
        against `self.factory` (`refs/heads/main`, `github-hosted`, `run_id`). Returns the non-`All.lean` `(path, blob_sha)` pairs.
        """
        tgt = self._safe_target()
        num = int(pr_number)
        pno = int(part_no)
        rid = int(run_id)
        if num < 1 or pno < 1 or rid < 1 or not SAFE_KEY_RE.fullmatch(key):
            raise ValueError(f"invalid PR provenance parameters: pr={num}, key={key!r}, part={pno}, run={rid}")
        if not SAFE_REPO_RE.fullmatch(self.factory):
            raise ValueError(f"invalid factory repository: {self.factory!r}")
        if not BRANCH.fullmatch(head_ref) or ".." in head_ref.split("/") or not SHA40_RE.fullmatch(head_sha):
            raise ValueError(f"invalid head_ref/head_sha on PR #{num}")
        info = self.target_api("GET", f"repos/{tgt}/pulls/{num}")
        if info.get("state") != "open":
            raise RuntimeError(f"PR #{num} is no longer open")
        head_info = info.get("head") or {}
        base_info = info.get("base") or {}
        head_repo_info = head_info.get("repo") or {}
        base_repo_info = base_info.get("repo") or {}
        if head_info.get("sha") != head_sha or head_info.get("ref") != head_ref:
            raise RuntimeError(f"PR #{num} head moved from {head_sha[:10]} to {str(head_info.get('sha'))[:10]}")
        if head_repo_info.get("full_name") != tgt or head_repo_info.get("fork") is not False:
            raise RuntimeError(f"PR #{num} is a cross-repository or fork pull request")
        if base_repo_info.get("full_name") != tgt or base_info.get("ref") != self.base_branch:
            raise RuntimeError(f"PR #{num} base repository/branch mismatch")
        user_info = info.get("user") or {}
        if user_info.get("type") != "Bot" or str(user_info.get("login") or "") not in trusted_author_logins(self.author):
            raise RuntimeError(f"PR #{num} author {user_info.get('login')!r} is not the trusted intake bot")
        base_sha = str(base_info.get("sha") or "")
        if not SHA40_RE.fullmatch(base_sha):
            raise RuntimeError(f"PR #{num} missing valid base commit SHA")

        ns = pascal(key)
        umbrella_path = f"Tengoku/{ns}.lean"
        manifest_path = f"data/intake/{key}/manifest.jsonl"
        report_path = f"data/intake/{key}/report.json" if pno == 1 else f"data/intake/{key}/parts/{pno:03d}.json"
        mod_prefix = f"Tengoku/{ns}/"

        bundle_blobs: list[tuple[str, str]] = []
        saw_all_lean = False
        page = 1
        while True:
            if page > 10:
                raise RuntimeError(f"PR #{num} exceeds 1000 files; refusing provenance verification")
            rows = self.target_api("GET", f"repos/{tgt}/pulls/{num}/files?per_page=100&page={page}")
            if not isinstance(rows, list):
                raise RuntimeError(f"PR #{num} files response is not a list")
            for row in rows:
                fn = str(row.get("filename") or "")
                st = str(row.get("status") or "")
                bsha = str(row.get("sha") or "")
                if not fn or ".." in fn.split("/") or fn.startswith("/"):
                    raise RuntimeError(f"PR #{num} has unsafe path {fn!r}")
                if fn == "Tengoku/All.lean":
                    if pno != 1 or st != "modified":
                        raise RuntimeError(f"PR #{num} unexpectedly touches Tengoku/All.lean (part={pno}, status={st!r})")
                    saw_all_lean = True
                    continue
                if not SHA40_RE.fullmatch(bsha):
                    raise RuntimeError(f"PR #{num} file {fn!r} missing valid blob SHA")
                is_mod = fn.startswith(mod_prefix) and fn.endswith(".lean")
                if pno == 1:
                    if st != "added" or not (fn in {umbrella_path, manifest_path, report_path} or is_mod):
                        raise RuntimeError(f"PR #{num} touches unexpected file {fn!r} (status={st!r})")
                else:
                    expected_mod = fn in {umbrella_path, manifest_path} and st == "modified"
                    expected_add = (fn == report_path or is_mod) and st == "added"
                    if not (expected_mod or expected_add):
                        raise RuntimeError(f"PR #{num} extend part {pno} touches unexpected file {fn!r} (status={st!r})")
                bundle_blobs.append((fn, bsha))
            if len(rows) < 100:
                break
            page += 1

        if (pno == 1 and not saw_all_lean) or not bundle_blobs:
            raise RuntimeError(f"PR #{num} is missing required intake files")

        with ThreadPoolExecutor(max_workers=8) as pool:
            fetched = list(pool.map(lambda pair: (pair[0], self._blob_bytes_by_sha(tgt, pair[1])), bundle_blobs))

        raw_members: dict[str, bytes] = {}
        for fn, raw in fetched:
            if fn == manifest_path:
                if pno > 1:
                    base_manifest = self._blob_at_commit(tgt, base_sha, manifest_path)
                    if not raw.startswith(base_manifest):
                        raise RuntimeError(f"PR #{num} extend manifest does not append cleanly to base")
                    raw_members["manifest.jsonl"] = raw[len(base_manifest) :]
                else:
                    raw_members["manifest.jsonl"] = raw
            elif fn == report_path:
                raw_members["report.json"] = raw
            else:
                raw_members[fn] = raw

        if not {"manifest.jsonl", "report.json", umbrella_path} <= set(raw_members):
            raise RuntimeError(f"PR #{num} archive missing manifest, report, or umbrella module")

        expected_run_prefix = f"https://github.com/{self.factory}/actions/runs/{rid}/"
        verified = False
        with tempfile.TemporaryDirectory() as td:
            tar_path = str(Path(td) / "bundle.tar")
            for canonical in (True, False):
                packed: dict[str, bytes] = {}
                for k_path, raw in raw_members.items():
                    if canonical and k_path.endswith(".lean"):
                        try:
                            raw = canonical_text(raw.decode("utf-8")).encode("utf-8")
                        except UnicodeDecodeError:
                            pass
                    packed[k_path] = raw
                write_tar(packed, tar_path)
                for wf in ("bump-library", "bump-sharded"):
                    res = subprocess.run(
                        [
                            "gh",
                            "attestation",
                            "verify",
                            tar_path,
                            "--repo",
                            self.factory,
                            "--signer-workflow",
                            f"{self.factory}/.github/workflows/{wf}.yml",
                            "--deny-self-hosted-runners",
                            "--format",
                            "json",
                        ],
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    if res.returncode != 0:
                        continue
                    for cert in _parse_attestation_certs(res.stdout):
                        if (
                            cert.get("runnerEnvironment") == "github-hosted"
                            and cert.get("sourceRepositoryRef") == "refs/heads/main"
                            and str(cert.get("runInvocationURI") or "").startswith(expected_run_prefix)
                        ):
                            verified = True
                            break
                    if verified:
                        break
                if verified:
                    break
        if not verified:
            raise RuntimeError(f"PR #{num} failed Sigstore SLSA bundle attestation check against {self.factory} run {rid}")
        return bundle_blobs

    def _enable_auto_merge_cli(self, tgt: str, num: int) -> bool:
        r = self.run("pr", "merge", str(num), "-R", tgt, "--auto", "--merge", env=self._target_env())
        return r.returncode == 0

    def arm_auto_merge(
        self,
        pr_number: int,
        *,
        key: str,
        part_no: int,
        run_id: int,
        head_ref: str,
        head_sha: str,
    ) -> bool:
        tgt = self._safe_target()
        num = int(pr_number)
        if num < 1:
            return False
        self.verify_open_pr_attestation(
            pr_number=num,
            key=key,
            part_no=part_no,
            run_id=run_id,
            head_ref=head_ref,
            head_sha=head_sha,
        )
        return self._enable_auto_merge_cli(tgt, num)

    def heal_all_lean_conflict(
        self,
        *,
        pr_number: int,
        key: str,
        run_id: int,
        head_ref: str,
        head_sha: str,
        base_state: dict,
        gap: int,
        evo_tag: str | None = None,
        auto_merge: bool = False,
    ) -> str:
        """Resolve a Tengoku/All.lean merge conflict on a verified open first-part intake PR via the Git Data API,
        preserving every isnad-tagged module blob SHA and fast-forwarding the PR branch (`force: False`)."""
        tgt = self._safe_target()
        num = int(pr_number)
        g = int(gap)
        if num < 1 or g < 0 or not SAFE_KEY_RE.fullmatch(key):
            raise ValueError(f"invalid heal parameters: pr={num}, key={key!r}, gap={g}")
        if not BRANCH.fullmatch(head_ref) or ".." in head_ref.split("/"):
            raise ValueError(f"refused non-intake head_ref: {head_ref!r}")
        if not (SHA40_RE.fullmatch(head_sha) and SHA40_RE.fullmatch(base_state["base_sha"]) and SHA40_RE.fullmatch(base_state["base_tree_sha"])):
            raise ValueError("invalid commit or tree SHA in heal_all_lean_conflict")
        if self.base_branch == "evolution":
            live_evo = self.evolution_bump_id()
            if evo_tag and live_evo != evo_tag:
                raise RuntimeError(f"{tgt} (evolution) lean-toolchain moved to {live_evo!r}, expected {evo_tag!r}")
        ns = pascal(key)
        if self.exists(f"Tengoku/{ns}") or self.exists(f"Tengoku/{ns}.lean") or self.exists(f"data/intake/{key}/manifest.jsonl"):
            raise RuntimeError(f"{tgt} ({self.base_branch}) already contains {key}; refusing conflict heal")
        added_blobs = self.verify_open_pr_attestation(
            pr_number=num,
            key=key,
            part_no=1,
            run_id=run_id,
            head_ref=head_ref,
            head_sha=head_sha,
        )
        new_all = with_import(base_state["all_text"], f"import Tengoku.{ns}", gap=g)
        all_blob = self.target_api(
            "POST",
            f"repos/{tgt}/git/blobs",
            {"content": base64.b64encode(new_all.encode("utf-8")).decode(), "encoding": "base64"},
        )
        tree_entries = [{"path": "Tengoku/All.lean", "mode": "100644", "type": "blob", "sha": all_blob["sha"]}]
        for fn, bsha in sorted(added_blobs):
            tree_entries.append({"path": fn, "mode": "100644", "type": "blob", "sha": bsha})
        new_tree = self.target_api("POST", f"repos/{tgt}/git/trees", {"base_tree": base_state["base_tree_sha"], "tree": tree_entries})
        bot_name = os.environ.get("BOT_NAME") or "tengoku-intake[bot]"
        bot_email = os.environ.get("BOT_EMAIL") or "tengoku-intake[bot]@users.noreply.github.com"
        who = {"name": bot_name, "email": bot_email}
        msg = (
            f"intake: rebase {key} Tengoku/All.lean onto {self.base_branch} (gap {g})\n\n"
            f"Signed-off-by: {bot_name} <{bot_email}>\n"
        )
        commit = self.target_api(
            "POST",
            f"repos/{tgt}/git/commits",
            {"message": msg, "tree": new_tree["sha"], "parents": [head_sha, base_state["base_sha"]], "author": who, "committer": who},
        )
        self.target_api("PATCH", f"repos/{tgt}/git/refs/heads/{head_ref}", {"sha": commit["sha"], "force": False})
        if auto_merge:
            self._enable_auto_merge_cli(tgt, num)
        return str(commit["sha"])


def open_pr(
    target: str,
    key: str,
    act: dict,
    auto_merge: bool,
    auto_first: bool = False,
    base_branch: str = MAIN,
    evo_tag: str | None = None,
) -> subprocess.CompletedProcess:
    cmd = [sys.executable, str(Path(__file__).with_name("open_intake_pr.py")), "--key", key, "--run", str(act["run"]), "--repo", target, "--mode", "proposed", "--part", str(act["part"])]
    if base_branch != MAIN:
        cmd += ["--base-branch", base_branch]
    if base_branch == "evolution" and evo_tag:
        cmd += ["--evo-tag", evo_tag]
    if act["depends_on"]:
        cmd += ["--depends-on", act["depends_on"]]
    if act.get("gap") is not None:
        cmd += ["--gap", str(int(act["gap"]))]
    env = None
    if auto_merge and (act["depends_on"] or auto_first):  # a first part only when the lane says so: LANE_AUTOMERGE_FIRST
        cmd += ["--auto-merge"]
        if auto_first:
            env = {**os.environ, "LANE_AUTOMERGE_FIRST": "true"}
    return subprocess.run(cmd, capture_output=True, text=True, env=env)


def tick(a: argparse.Namespace, gh: Gh, opener=open_pr, sleep=time.sleep, now: datetime | None = None) -> dict:
    now = now or datetime.now(timezone.utc)
    base_br = getattr(a, "base_branch", MAIN) or MAIN
    evo_tag = gh.evolution_bump_id() if base_br == "evolution" else None
    if base_br != MAIN and not a.dry_run:
        evo_id = resolve_evo_id(base_br, evo_tag)
        cache_ready = getattr(gh, "evolution_cache_ready", None)
        if evo_id and callable(cache_ready) and not cache_ready(evo_id):
            print(f"evolution cache cache-latest-evo-{evo_id} is not published yet on {a.target}; deferring PR opening until build.yml completes")
            return {"opened": [], "skipped": {"*": f"waiting for cache-latest-evo-{evo_id}"}, "failed": []}
    trusted_author = getattr(a, "author", None) or getattr(gh, "author", "app/tengoku-intake") or "app/tengoku-intake"
    by_key = parse_prs(gh.prs(), base_branch=base_br, evo_tag=evo_tag, target=a.target, author=trusted_author)
    run_rows = gh.runs()
    valid_runs_by_key = verified_run_ids_by_key(run_rows, base_branch=base_br, evo_tag=evo_tag)
    factory_repo = getattr(a, "factory", None) or getattr(gh, "factory", FACTORY) or FACTORY
    occupied_gaps: set[int] = set()
    num_all_imports: int | None = None
    healed: list[str] = []
    open_states_fn = getattr(gh, "open_pr_states", None)
    base_all_fn = getattr(gh, "base_all_lean_state", None)
    if callable(open_states_fn) and callable(base_all_fn):
        want_evo = resolve_evo_id(base_br, evo_tag)
        open_rows = open_states_fn()
        if not a.dry_run and any(
            (m := BRANCH.match(str(r.get("headRefName") or "")))
            and m["evo"] == want_evo
            and int(m["part"] or 1) == 1
            and is_verified_open_intake_pr(
                r,
                target=a.target,
                author=trusted_author,
                factory=factory_repo,
                key=m["key"],
                run_id=int(m["run"]),
                valid_runs_by_key=valid_runs_by_key,
            )
            and r.get("mergeable") == "UNKNOWN"
            for r in open_rows
        ):
            sleep(5)
            open_rows = open_states_fn()
        base_state = base_all_fn()
        num_all_imports = sum(1 for ln in base_state["all_text"].split("\n") if ln.startswith("import "))
        conflicting: list[tuple[int, str, int, str, str]] = []
        for r in sorted(open_rows, key=lambda x: int(x.get("number") or 0)):
            m = BRANCH.match(str(r.get("headRefName") or ""))
            if not m or m["evo"] != want_evo:
                continue
            k = m["key"]
            run_id = int(m["run"])
            if not is_verified_open_intake_pr(
                r,
                target=a.target,
                author=trusted_author,
                factory=factory_repo,
                key=k,
                run_id=run_id,
                valid_runs_by_key=valid_runs_by_key,
            ):
                continue
            labels = {str(lb.get("name") or "") for lb in (r.get("labels") or []) if isinstance(lb, dict)}
            if "ejected" in labels:
                continue
            num = int(r["number"])
            part_no = int(m["part"] or 1)
            href = str(r["headRefName"])
            hsha = str(r.get("headRefOid") or "")
            mergeable = str(r.get("mergeable") or "")
            mstatus = str(r.get("mergeStateStatus") or "")
            if part_no == 1 and (mergeable == "CONFLICTING" or mstatus == "DIRTY"):
                conflicting.append((num, k, run_id, href, hsha))
                continue
            if part_no == 1 and SHA40_RE.fullmatch(hsha) and callable(getattr(gh, "pr_all_lean_text", None)):
                try:
                    pr_all = gh.pr_all_lean_text(hsha)
                    occupied_gaps |= occupied_gaps_of_line(base_state["all_text"], pr_all, f"import Tengoku.{pascal(k)}")
                except Exception as exc:  # noqa: BLE001
                    print(f"warning: could not inspect All.lean gap for open PR #{num} ({k}): {exc}")
            should_arm = a.auto_merge and (part_no > 1 or a.auto_merge_first)
            if not a.dry_run and should_arm and not r.get("autoMergeRequest") and mergeable == "MERGEABLE":
                if callable(getattr(gh, "arm_auto_merge", None)):
                    try:
                        if gh.arm_auto_merge(
                            num,
                            key=k,
                            part_no=part_no,
                            run_id=run_id,
                            head_ref=href,
                            head_sha=hsha,
                        ):
                            print(f"re-armed auto-merge on open PR #{num} ({k} part {part_no})")
                    except Exception as exc:  # noqa: BLE001
                        print(f"warning: refused to arm auto-merge on PR #{num} ({k}): {exc}")
        for num, k, run_id, href, hsha in conflicting:
            if a.keys and k not in set(a.keys.split()):
                continue
            g = choose_free_gap(f"import Tengoku.{pascal(k)}", num_all_imports, occupied_gaps)
            if g is None:
                print(f"deferring All.lean conflict heal for PR #{num} ({k}): all non-adjacent gaps occupied on {base_br}")
                break
            if a.dry_run:
                print(f"DRY-HEAL #{num} ({k}) -> gap {g}")
                occupied_gaps.add(g)
                healed.append(k)
                continue
            try:
                new_sha = gh.heal_all_lean_conflict(
                    pr_number=num,
                    key=k,
                    run_id=run_id,
                    head_ref=href,
                    head_sha=hsha,
                    base_state=base_state,
                    gap=g,
                    evo_tag=evo_tag,
                    auto_merge=(a.auto_merge and a.auto_merge_first),
                )
                print(f"healed All.lean conflict on PR #{num} ({k}) -> gap {g} ({new_sha[:10]})")
                occupied_gaps.add(g)
                healed.append(k)
            except Exception as exc:  # noqa: BLE001
                print(f"warning: failed to heal All.lean conflict on PR #{num} ({k}): {exc}")
    open_now = sum(1 for ps in by_key.values() for p in ps if p.state == "OPEN")
    room = budget(open_now, gh.opened_since(now - timedelta(hours=24)), a.max_open, a.daily_cap, a.per_tick)
    print(f"open intake/extend PRs: {open_now}; this tick opens at most {room} (max-open {a.max_open}, daily cap {a.daily_cap}, per tick {a.per_tick})")
    bundles = newest_bundles(run_rows, now, base_branch=base_br, evo_tag=evo_tag)
    wanted = set(a.keys.split()) if a.keys else None
    opened, skipped, failed = [], {}, []
    for key, (run, _, from_tree) in sorted(bundles.items(), key=lambda kv: kv[1][1]):  # oldest bundle first: they expire first
        if wanted is not None and key not in wanted:
            continue
        if len(opened) >= room:
            break
        mine = by_key.get(key, [])
        exists_fn = getattr(gh, "exists", None)
        if callable(exists_fn) and any(p.state == "MERGED" for p in mine) and not any(p.state == "OPEN" for p in mine):
            if not exists_fn(f"data/intake/{key}/manifest.jsonl"):
                mine = [p for p in mine if p.state != "MERGED"]
        unmanaged = not mine and gh.unmanaged_in_tree(key)
        verdict, what = decide(mine, run, unmanaged, from_tree, gh.tree_last_part(key) if from_tree else None)
        if verdict == "skip":
            skipped[key] = str(what)
            continue
        assert isinstance(what, dict)
        chosen_gap: int | None = None
        if num_all_imports is not None and not what["depends_on"]:
            chosen_gap = choose_free_gap(f"import Tengoku.{pascal(key)}", num_all_imports, occupied_gaps)
            if chosen_gap is None:
                skipped[key] = "waiting for free non-adjacent gap in Tengoku/All.lean"
                continue
            what = {**what, "gap": chosen_gap}
        line = f"{key} part {what['part']} from run {what['run']}" + (f" (after {what['depends_on']})" if what["depends_on"] else "")
        if a.dry_run:
            print("DRY", line)
            if chosen_gap is not None:
                occupied_gaps.add(chosen_gap)
            opened.append(key)
            continue
        base_br = getattr(a, "base_branch", MAIN) or MAIN
        if base_br == MAIN:
            r = opener(a.target, key, what, a.auto_merge, a.auto_merge_first)
        elif base_br == "evolution":
            r = opener(a.target, key, what, a.auto_merge, a.auto_merge_first, base_branch=base_br, evo_tag=evo_tag)
        else:
            r = opener(a.target, key, what, a.auto_merge, a.auto_merge_first, base_branch=base_br)
        tail = (r.stdout.strip().splitlines() or [""])[-1]
        if r.returncode == 0:
            print("opened", line, "->", tail)
            if chosen_gap is not None:
                occupied_gaps.add(chosen_gap)
            opened.append(key)
            if len(opened) < room:
                sleep(a.pace)
        elif "EMPTY BUNDLE" in r.stderr:
            skipped[key] = "no verified theorem in the bundle"
        elif what["depends_on"] and "has no archive" in r.stderr and not parts_still_owed(mine):
            # a recut from the tree names no total ('part 13', not 'part 13 of 14'): after its last part there is no archive for the next number. That is the end of the library, not a failure
            # (2026-10-18: lean-pool 'part 14' of a run that had only part 13 failed every run of this workflow for a day)
            skipped[key] = f"the run has no part {what['part']}: every part of it is in the tree"
        else:
            print("FAILED", line, "::", failure_tail(r.stderr))
            failed.append(key)
    return {"opened": opened, "skipped": skipped, "failed": failed}


def failure_tail(stderr: str, lines: int = 8) -> str:
    """The end of a failed opener's stderr, on one line: a refused push says why in the `remote:` lines BEFORE its last line ('error: failed to push
    some refs'), and the last line alone hid the reason (quotient-submodule-equidistribution part 1, 2 Nov 2026)."""
    rows = [x.strip() for x in stderr.strip().splitlines() if x.strip()] or ["?"]
    return " | ".join(rows[-lines:])[:1500]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", default=TARGET)
    ap.add_argument("--factory", default=FACTORY)
    ap.add_argument("--author", default="app/tengoku-intake", help="the App's login in a search: the daily cap counts its PRs")
    ap.add_argument("--max-open", type=int, default=80)
    ap.add_argument("--daily-cap", type=int, default=400)
    ap.add_argument("--per-tick", type=int, default=12)
    ap.add_argument("--pace", type=int, default=90)
    ap.add_argument("--keys", default="")
    ap.add_argument("--auto-merge", action="store_true")
    ap.add_argument("--auto-merge-first", action="store_true", help="also arm auto-merge on a library's FIRST part (LANE_AUTOMERGE_FIRST; needs Tengoku/All.lean unowned in CODEOWNERS)")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--base-branch", default=MAIN, help="target branch in --target (main, evolution, or evolution/v4.XX.Y)")
    a = ap.parse_args(argv)
    if a.base_branch != MAIN and not EVO_BRANCH_RE.fullmatch(a.base_branch):
        sys.exit(f"--base-branch must be main, evolution, or evolution/v4.XX.Y, got {a.base_branch!r}")
    res = tick(a, Gh(a.target, a.factory, a.author, base_branch=a.base_branch))
    print(json.dumps(res, indent=1))
    return 1 if res["failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
