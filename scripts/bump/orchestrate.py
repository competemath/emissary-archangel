#!/usr/bin/env python3
"""orchestrate.py — run the bump over many libraries in the cloud, as fast as the runners allow, with nobody watching.

Each library is dispatched as `bump-library.yml` (one runner) or `bump-sharded.yml` (a plan, N shards in parallel, a merge) by
its size. GitHub runs 20 jobs of a repository at once, so a dispatch waits until the jobs it will use fit: a big library first
(it decides the finish time), small ones in the slots it leaves. The orchestrator is itself a job and may not outlive six
hours: it hands what it has not dispatched to a fresh copy of itself before that. State is only what the runs already say
(in-flight runs are found by their run-name), so a restart or a copy loses nothing.

  orchestrate.py --keys "a b c" [--capacity 20] [--skip "x y"] [--deadline-min 330] [--dispatch-self]
                 [--mathlib TAG] [--toolchain TC] [--target-branch BRANCH] [--tengoku-repo REPO]
                 [--frugal-fallback off|auto|on] [--parts 300] [--parallel 6] [--skip-done-hours 48]
"""

from __future__ import annotations

import argparse
import json
import math
import re
import subprocess
import sys
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path

REPO = ""
SMALL = "bump-library.yml"
BIG = "bump-sharded.yml"
SAFE_KEY_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{0,127}$")
RUN_TITLE_RE = re.compile(
    r"^(?:bump|bump-sharded) (?P<key>\S+?)(?: \(from tree\))?(?: \[(?P<tag>[^\]]+)\])?$"
)


def gh(*args: str, check: bool = True) -> str:
    # a read (`run list`, `run view`) that hit a GitHub 5xx or a network blip is tried again: one 503 killed an orchestrator that had
    # six hours of dispatches ahead of it. A dispatch is never repeated (a failure after it was accepted would start the run twice).
    attempts = 6 if args[:1] == ("run",) and args[1:2] in (("list",), ("view",)) else 1
    for attempt in range(1, attempts + 1):
        r = subprocess.run(["gh", *args], capture_output=True, text=True)
        if not r.returncode or attempt == attempts:
            break
        time.sleep(15 * attempt)
    if check and r.returncode:
        raise RuntimeError(f"gh {' '.join(args)}: {r.stderr.strip()[:300]}")
    return r.stdout.strip()


def size_of(key: str) -> tuple[int, int]:
    """(modules, lines) of the library's setup: how big a job it is."""
    if not SAFE_KEY_RE.fullmatch(key):
        return 0, 0
    base = Path("data/exports").resolve()
    p = (base / key / "setup.ci.json").resolve()
    if not p.is_relative_to(base) or not p.is_file():
        return 0, 0
    d = json.loads(p.read_text(encoding="utf-8"))
    modules = int(d.get("modules", 0) or 0)
    return modules, int(d.get("lines", 0) or modules * 450)


def jobs_needed(key: str, parallel: int = 6) -> tuple[str, int]:
    modules, lines = size_of(key)
    if modules >= 350 or lines >= 200_000:
        return BIG, min(max(1, parallel), max(2, math.ceil(lines / 200_000)))
    return SMALL, 1


def expected_title_tag(target_branch: str, mathlib: str) -> str | None:
    if not target_branch or target_branch == "main":
        return None
    if target_branch == "evolution":
        return f"evolution/{mathlib}" if mathlib else "evolution"
    return target_branch


def parse_run_title(title: str) -> tuple[str, str | None] | None:
    m = RUN_TITLE_RE.match((title or "").strip())
    if not m:
        return None
    return m.group("key"), m.group("tag")


def active_jobs_for_run(run_id: int, wf: str, key: str, parallel: int) -> int:
    """Actual non-completed runner slots used by `run_id` (falls back to `jobs_needed` while `plan` is still running)."""
    if wf == SMALL or run_id <= 0:
        return 1
    try:
        doc = json.loads(gh("api", f"repos/{REPO}/actions/runs/{run_id}/jobs?per_page=100", check=False) or "{}")
    except ValueError:
        return jobs_needed(key, parallel=parallel)[1]
    jobs = doc.get("jobs") if isinstance(doc, dict) else None
    if not isinstance(jobs, list) or not jobs:
        return jobs_needed(key, parallel=parallel)[1]
    if any(j.get("name") == "plan" and j.get("status") != "completed" for j in jobs if isinstance(j, dict)):
        return jobs_needed(key, parallel=parallel)[1]
    active = sum(1 for j in jobs if isinstance(j, dict) and j.get("status") != "completed")
    return max(1, min(max(1, parallel), active))


def in_flight(parallel: int = 6) -> dict[str, int]:
    """key -> actual active runner slots reserved by its runs that have not finished."""
    out: dict[str, int] = {}
    for wf in (SMALL, BIG):
        for status in ("in_progress", "queued", "waiting", "pending"):
            rows = json.loads(
                gh("run", "list", "-R", REPO, "--workflow", wf, "--status", status, "--limit", "100", "--json", "databaseId,displayTitle")
                or "[]"
            )
            for r in rows:
                parsed = parse_run_title(r.get("displayTitle", ""))
                if parsed:
                    key, _ = parsed
                    rid = int(r.get("databaseId") or 0)
                    slots = active_jobs_for_run(rid, wf, key, parallel)
                    out[key] = max(out.get(key, 0), slots)
    return out


def recent_succeeded(target_branch: str, mathlib: str, hours: int) -> set[str]:
    """Keys that already have a completed successful run for this (target_branch, mathlib) within `hours`."""
    if hours <= 0:
        return set()
    want_tag = expected_title_tag(target_branch, mathlib)
    cutoff = datetime.now(timezone.utc) - timedelta(hours=hours)
    done: set[str] = set()
    for wf in (SMALL, BIG):
        rows = json.loads(
            gh(
                "run", "list", "-R", REPO, "--workflow", wf, "--branch", "main",
                "--status", "success", "--limit", "300", "--json", "displayTitle,createdAt",
            )
            or "[]"
        )
        for r in rows:
            parsed = parse_run_title(r.get("displayTitle", ""))
            if not parsed:
                continue
            key, tag = parsed
            if tag != want_tag:
                continue
            raw_ts = str(r.get("createdAt") or "")
            if raw_ts:
                try:
                    ts = datetime.fromisoformat(raw_ts.replace("Z", "+00:00"))
                    if ts < cutoff:
                        continue
                except ValueError:
                    pass
            done.add(key)
    return done


def build_dispatch_args(
    wf: str,
    key: str,
    *,
    mathlib: str = "",
    toolchain: str = "",
    target_branch: str = "main",
    tengoku_repo: str = "competemath/tengoku",
    frugal_fallback: str = "off",
    parts: str = "300",
    parallel: int = 6,
) -> list[str]:
    args = ["workflow", "run", wf, "-R", REPO, "--ref", "main", "-f", f"key={key}"]
    if mathlib:
        args.extend(["-f", f"mathlib={mathlib}"])
    if toolchain:
        args.extend(["-f", f"toolchain={toolchain}"])
    if parts:
        args.extend(["-f", f"parts={parts}"])
    if wf == SMALL:
        if target_branch and target_branch != "main":
            args.extend(["-f", f"target_branch={target_branch}"])
            args.extend(["-f", f"tengoku_ref={target_branch}"])
        if tengoku_repo and tengoku_repo != "competemath/tengoku":
            args.extend(["-f", f"tengoku_repo={tengoku_repo}"])
        if frugal_fallback and frugal_fallback != "off":
            args.extend(["-f", f"frugal_fallback={frugal_fallback}"])
    else:
        args.extend(["-f", f"parallel={parallel}"])
        heavy_parts: list[str] = []
        if target_branch and target_branch != "main":
            args.extend(["-f", f"tengoku_ref={target_branch}"])
            heavy_parts.append(f"target_branch={target_branch}")
        if tengoku_repo and tengoku_repo != "competemath/tengoku":
            heavy_parts.append(f"target_repo={tengoku_repo}")
        if frugal_fallback and frugal_fallback != "off":
            heavy_parts.append(f"frugal_fallback={frugal_fallback}")
        if target_branch and target_branch != "main":
            heavy_parts.extend(["swap_gb=24", "build_timeout_min=90"])
        if heavy_parts:
            args.extend(["-f", f"heavy={';'.join(heavy_parts)}"])
    return args


def main() -> None:
    global REPO
    ap = argparse.ArgumentParser()
    ap.add_argument("--keys", required=True)
    ap.add_argument("--repo", required=True)
    ap.add_argument("--capacity", type=int, default=14)  # the repository has 20 runners; tengoku CI needs some
    ap.add_argument("--skip", default="")
    ap.add_argument("--deadline-min", type=int, default=330)
    ap.add_argument("--dispatch-self", action="store_true")
    ap.add_argument("--mathlib", default="")
    ap.add_argument("--toolchain", default="")
    ap.add_argument("--target-branch", default="main")
    ap.add_argument("--tengoku-repo", default="competemath/tengoku")
    ap.add_argument("--frugal-fallback", default="off")
    ap.add_argument("--parts", default="300")
    ap.add_argument("--parallel", type=int, default=6)
    ap.add_argument("--skip-done-hours", type=int, default=48)
    a = ap.parse_args()
    REPO = a.repo
    start = time.time()
    skip_set = set(a.skip.split())
    done_recent = recent_succeeded(a.target_branch, a.mathlib, a.skip_done_hours) if a.target_branch != "main" else set()
    keys = [k for k in a.keys.split() if k and SAFE_KEY_RE.fullmatch(k) and k not in skip_set and k not in done_recent]
    keys.sort(key=lambda k: -size_of(k)[1])  # the biggest decides when everything is done
    pending = list(keys)
    flight = in_flight(parallel=a.parallel)
    print(
        f"{len(pending)} libraries to dispatch (skipped {len(done_recent)} already succeeded for {a.target_branch}/{a.mathlib or 'default'}); "
        f"{len(flight)} runs already in flight: {flight}",
        flush=True,
    )
    while pending:
        if time.time() - start > a.deadline_min * 60:
            break
        flight = in_flight(parallel=a.parallel)
        used = sum(flight.values())
        for k in list(pending):
            if k in flight:
                pending.remove(k)  # already running (a previous copy dispatched it)
                continue
            wf, need = jobs_needed(k, parallel=a.parallel)
            if used + need <= a.capacity or (used == 0 and need > a.capacity):
                d_args = build_dispatch_args(
                    wf,
                    k,
                    mathlib=a.mathlib,
                    toolchain=a.toolchain,
                    target_branch=a.target_branch,
                    tengoku_repo=a.tengoku_repo,
                    frugal_fallback=a.frugal_fallback,
                    parts=a.parts,
                    parallel=a.parallel,
                )
                gh(*d_args)
                print(f"{time.strftime('%H:%M:%S')} dispatched {k} ({wf}, {need} jobs); {used + need}/{a.capacity} in use", flush=True)
                pending.remove(k)
                used += need
                time.sleep(8)  # the run appears in the listing
        if pending:
            time.sleep(120)
    if pending:
        print(f"deadline: handing {len(pending)} libraries to a fresh copy", flush=True)
        if a.dispatch_self:
            self_args = [
                "workflow", "run", "bump-all.yml", "-R", REPO, "--ref", "main",
                "-f", f"keys={' '.join(pending)}",
                "-f", f"capacity={a.capacity}",
                "-f", f"target_branch={a.target_branch}",
                "-f", f"tengoku_repo={a.tengoku_repo}",
                "-f", f"frugal_fallback={a.frugal_fallback}",
                "-f", f"parts={a.parts}",
                "-f", f"parallel={a.parallel}",
            ]
            if a.mathlib:
                self_args.extend(["-f", f"mathlib={a.mathlib}"])
            if a.toolchain:
                self_args.extend(["-f", f"toolchain={a.toolchain}"])
            gh(*self_args)
    else:
        print("every library has been dispatched", flush=True)


if __name__ == "__main__":
    main()
