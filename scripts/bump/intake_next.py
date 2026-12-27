#!/usr/bin/env python3
"""The opener again as soon as an intake pull request merges: intake_next.py --target competemath/tengoku (intake-next.yml).

A library in parts gets one part at a time: part N+1 opens when part N has merged (intake_open.py). The opener runs on a schedule that says every 10 minutes, but
GitHub ran it at 22:24, 00:21 and 02:04 and then not until 08:45 on 10-11 Nov 2026: aintlib's part 1 merged at 02:06 and part 2 waited six and a half hours for an
opener started by hand (run 42989534423). flt-anthropic's bundle will be cut into tens of parts, each waiting for the one before it.

This waits instead: it notes the lane's open pull requests (head branch intake/<key>-<run>[-part-NNN], intake_open.BRANCH), asks again every POLL seconds, and when
one of them is no longer open (merged, or closed by a person) it starts the opener, which opens whatever is now due, for every library. With nothing open it ends at
once. A wait that reaches its deadline starts itself again, so a pull request that takes longer than one job is still followed. It reads public pull requests and starts
two workflows of this repository: it opens, closes and merges nothing.
"""

from __future__ import annotations

import argparse
import base64
import json
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Callable

sys.path.insert(0, str(Path(__file__).resolve().parent))
from intake_open import BRANCH, MAIN, TOOLCHAIN_TAG_RE, resolve_evo_id  # noqa: E402

EVO_BRANCH_RE = re.compile(r"^(?:evolution|evolution/v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)$")

FIELDS = "number,headRefName,state,closedAt"
OPEN_LIMIT, CLOSED_LIMIT = 1000, 500  # a list that comes back this long may be cut: it is refused (a failed read), never read as complete (cubic, #172)
POLL = 120  # seconds between looks: the queue takes ~40 minutes or more per part, so two minutes is nothing next to it
TRIES = 5  # a look that fails (an API hiccup) is tried again this many times before the wait gives up and leaves it to the schedule


def lane(rows: list[dict], base_branch: str = MAIN, evo_tag: str | None = None) -> list[dict]:
    want_evo = resolve_evo_id(base_branch, evo_tag)
    out = []
    for r in rows:
        m = BRANCH.match(r.get("headRefName", ""))
        if m and m["evo"] == want_evo:
            out.append(r)
    return out


def lane_open(rows: list[dict], base_branch: str = MAIN, evo_tag: str | None = None) -> set[int]:
    """the numbers of the open pull requests of the intake lane, from `gh pr list --state all --json number,headRefName,state,closedAt`"""
    return {r["number"] for r in lane(rows, base_branch=base_branch, evo_tag=evo_tag) if r.get("state", "OPEN") == "OPEN"}


def closed_since(rows: list[dict], since: datetime | None, base_branch: str = MAIN, evo_tag: str | None = None) -> list[int]:
    """the lane's pull requests merged or closed at or after `since` (the start of the opener run that started this wait): a part that merged between that run's look and this
    wait's first look is no longer open when the wait starts, and the change would be missed (cubic, #172)"""
    if since is None:
        return []
    return sorted(
        r["number"]
        for r in lane(rows, base_branch=base_branch, evo_tag=evo_tag)
        if r.get("state") in ("MERGED", "CLOSED") and r.get("closedAt") and parse_time(r["closedAt"]) >= since
    )


def parse_time(s: str) -> datetime:
    t = datetime.fromisoformat(s.replace("Z", "+00:00"))
    if t.tzinfo is None:
        raise ValueError(f"a time without a zone: {s}")
    return t


def fetch_rows(gh: Callable[[list[str]], list[dict]], target: str, since: datetime | None, base_branch: str = MAIN) -> list[dict]:
    """Every open pull request of the target, and (with `since`) every one closed or merged since then: two queries, each complete or refused, not the newest N of all."""
    open_cmd = ["pr", "list", "-R", target, "--state", "open", "-L", str(OPEN_LIMIT), "--json", FIELDS]
    if base_branch != MAIN:
        open_cmd += ["--base", base_branch]
    rows = gh(open_cmd)
    if len(rows) >= OPEN_LIMIT:
        raise RuntimeError(f"{len(rows)} open pull requests: the list may be cut")
    if since is not None:
        q = f"closed:>={since.astimezone(timezone.utc):%Y-%m-%dT%H:%M:%SZ}"
        if base_branch != MAIN:
            q = f"{q} base:{base_branch}"
        closed = gh(["pr", "list", "-R", target, "--state", "all", "--search", q, "-L", str(CLOSED_LIMIT), "--json", FIELDS])
        if len(closed) >= CLOSED_LIMIT:
            raise RuntimeError(f"{len(closed)} pull requests closed since {since}: the list may be cut")
        rows = rows + [r for r in closed if r.get("state") != "OPEN"]
    return rows


def wait(fetch: Callable[[], list[dict]], sleep: Callable[[float], None], clock: Callable[[], float], deadline_s: float, poll: float = POLL,
         since: datetime | None = None, base_branch: str = MAIN, evo_tag: str | None = None) -> tuple[str, list[int]]:
    """("changed", the numbers no longer open) when a lane pull request merged or closed since `since` or during the wait; ("none", []) when nothing of the lane is open and
    nothing closed since `since`; ("deadline", the numbers still open) when the time ran out first; ("blind", []) when GitHub could not be read TRIES times in a row (the
    schedule is left to it)."""
    end = clock() + deadline_s

    def look() -> list[dict] | None:
        for _ in range(TRIES):
            try:
                return fetch()
            except Exception:  # noqa: BLE001 - any failure to read is a failure to read: wait and try again
                if clock() + poll >= end:
                    return None
                sleep(poll)
        return None

    rows = look()
    if rows is None:
        return "blind", []
    already = closed_since(rows, since, base_branch=base_branch, evo_tag=evo_tag)
    if already:
        return "changed", already
    first = lane_open(rows, base_branch=base_branch, evo_tag=evo_tag)
    if not first:
        return "none", []
    while clock() < end:
        sleep(min(poll, end - clock()))  # the last look comes at the deadline itself, not up to a poll before it (cubic, #172)
        rows = look()
        if rows is None:
            return "blind", []
        gone = first - lane_open(rows, base_branch=base_branch, evo_tag=evo_tag)
        if gone:
            return "changed", sorted(gone)
    return "deadline", sorted(first)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", default="competemath/tengoku")
    ap.add_argument("--repo", default="competemath/emissary-archangel", help="this repository: where the opener and this wait run")
    ap.add_argument("--deadline-min", type=float, default=330)
    ap.add_argument("--since", default="", help="when the opener run that started this wait began (ISO 8601 with a zone): a part merged after it counts as a change")
    ap.add_argument("--base-branch", default=MAIN, help="target branch in --target (main, evolution, or evolution/v4.XX.Y)")
    a = ap.parse_args()
    if a.base_branch != MAIN and not EVO_BRANCH_RE.fullmatch(a.base_branch):
        sys.exit(f"--base-branch must be main, evolution, or evolution/v4.XX.Y, got {a.base_branch!r}")
    since = parse_time(a.since) if a.since else None

    def gh(args: list[str]) -> list[dict]:
        out = subprocess.run(["gh", *args], check=True, capture_output=True, text=True, timeout=120)
        return json.loads(out.stdout)

    evo_tag: str | None = None
    if a.base_branch == "evolution":
        raw_tc: str | None = None
        for attempt in range(TRIES):
            try:
                out = subprocess.run(
                    ["gh", "api", f"repos/{a.target}/contents/lean-toolchain?ref=evolution"],
                    check=True,
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
                raw_tc = base64.b64decode(json.loads(out.stdout).get("content", "")).decode("utf-8").strip()
                break
            except Exception:  # noqa: BLE001 - transient API failures retry then degrade to blind so the schedule takes over
                if attempt + 1 < TRIES:
                    time.sleep(POLL)
        if raw_tc is None:
            print("::warning::the target's evolution lean-toolchain could not be read: the opener's schedule takes over")
            return 0
        m_tc = TOOLCHAIN_TAG_RE.fullmatch(raw_tc)
        if not m_tc:
            sys.exit(f"{a.target} (evolution) lean-toolchain {raw_tc!r} is not a supported v4.33+ tag")
        evo_tag = m_tc.group(1)

    def fetch() -> list[dict]:
        return fetch_rows(gh, a.target, since, base_branch=a.base_branch)

    what, prs = wait(fetch, time.sleep, time.monotonic, a.deadline_min * 60, since=since, base_branch=a.base_branch, evo_tag=evo_tag)
    if what == "changed":
        print(f"no longer open: {', '.join(f'#{n}' for n in prs)}: the opener is started")
        # `automatic=true`: the opener runs only while the lane is switched on (LANE_ENABLED), as its schedule does; a person's dispatch is not held by the switch (cubic, #172)
        subprocess.run(
            ["gh", "workflow", "run", "intake-open.yml", "-R", a.repo, "--ref", "main", "-f", f"target={a.target}", "-f", f"base_branch={a.base_branch}", "-f", "dry_run=false", "-f", "automatic=true"],
            check=True,
        )
    elif what == "deadline":
        now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        print(f"still open after {a.deadline_min:g} minutes: {', '.join(f'#{n}' for n in prs)}: this wait is started again")
        subprocess.run(
            ["gh", "workflow", "run", "intake-next.yml", "-R", a.repo, "--ref", "main", "-f", f"since={now}", "-f", f"base_branch={a.base_branch}"],
            check=True,
        )
    elif what == "blind":
        print("::warning::the target's pull requests could not be read: the opener's schedule takes over")
    else:
        print("nothing of the intake lane is open: nothing to wait for")
    return 0


if __name__ == "__main__":
    sys.exit(main())
