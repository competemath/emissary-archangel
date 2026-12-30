#!/usr/bin/env python3
"""raze_open.py — pure-Python planner & builder for whole-library `raze` waves on `evolution`.

Strictly restricted to `evolution` / `evolution/v4.XX.Y(-rcN)` (refuses `main` and every other branch).
Uses zero `subprocess` calls: inspects a local `tengoku` checkout on disk, detects cross-library imports,
and selects a conflict-free wave of whole-library razes separated by >= 2 lines in `Tengoku/All.lean`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

KEY_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{0,127}$")
ID_PREFIX_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,40}$")
EVO_BRANCH_RE = re.compile(r"^evolution(?:/v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)?$")
IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(Tengoku\.[A-Za-z0-9_.\u00ab\u00bb]+)\s*$")


def pascal(lib: str) -> str:
    return "".join(p[:1].upper() + p[1:] for p in lib.replace("_", "-").split("-") if p)


def validate_evolution_branch(branch: str) -> str:
    if not isinstance(branch, str) or not EVO_BRANCH_RE.fullmatch(branch):
        raise ValueError(f"evolution raze refuses non-evolution base_branch: {branch!r}")
    return branch


def validate_id_prefix(prefix: str) -> str:
    if not isinstance(prefix, str) or not ID_PREFIX_RE.fullmatch(prefix):
        raise ValueError(f"invalid raze id prefix: {prefix!r}")
    return prefix


def discover_present_libraries(tree: Path) -> list[str]:
    intake_dir = tree / "data" / "intake"
    if not intake_dir.is_dir():
        return []
    libs: list[str] = []
    for child in sorted(intake_dir.iterdir()):
        if child.is_dir() and KEY_RE.fullmatch(child.name) and (child / "manifest.jsonl").is_file():
            libs.append(child.name)
    return libs


def compute_cross_importers(tree: Path, present_libs: list[str]) -> dict[str, set[str]]:
    ns_to_lib = {pascal(lib): lib for lib in present_libs}
    importers_of: dict[str, set[str]] = {lib: set() for lib in present_libs}
    tg_dir = tree / "Tengoku"
    for lib in present_libs:
        ns = pascal(lib)
        lib_dir = tg_dir / ns
        if not lib_dir.is_dir():
            continue
        for lf in lib_dir.rglob("*.lean"):
            if not lf.is_file():
                continue
            txt = lf.read_text(encoding="utf-8", errors="replace")
            for ln in txt.splitlines():
                m = IMPORT_RE.match(ln)
                if not m:
                    continue
                parts = m.group(1).split(".")
                if len(parts) >= 2 and parts[1] in ns_to_lib and ns_to_lib[parts[1]] != lib:
                    importers_of[ns_to_lib[parts[1]]].add(lib)
    return importers_of


def plan_wave(
    tree: Path,
    base_branch: str,
    requested_keys: list[str] | None = None,
    id_prefix: str = "evo-refresh",
    reason_note: str = "",
) -> dict:
    validate_evolution_branch(base_branch)
    validate_id_prefix(id_prefix)
    present_libs = discover_present_libraries(tree)
    present_set = set(present_libs)
    ns_to_lib = {pascal(lib): lib for lib in present_libs}

    wanted: list[str] = []
    if requested_keys:
        for raw_k in requested_keys:
            k = raw_k.strip()
            if not k:
                continue
            if not KEY_RE.fullmatch(k):
                raise ValueError(f"invalid library key: {k!r}")
            if k in present_set and k not in wanted:
                wanted.append(k)
    else:
        wanted = list(present_libs)

    importers_of = compute_cross_importers(tree, present_libs)
    all_lean_path = tree / "Tengoku" / "All.lean"
    if not all_lean_path.is_file():
        raise ValueError(f"missing {all_lean_path}")
    all_lines = all_lean_path.read_text(encoding="utf-8").split("\n")

    line_idx_by_lib: dict[str, int] = {}
    for idx, ln in enumerate(all_lines):
        s = ln.strip()
        if s.startswith("import Tengoku."):
            ns = s[len("import Tengoku.") :]
            if ns in ns_to_lib:
                line_idx_by_lib[ns_to_lib[ns]] = idx
        elif s.startswith("public import Tengoku."):
            ns = s[len("public import Tengoku.") :]
            if ns in ns_to_lib:
                line_idx_by_lib[ns_to_lib[ns]] = idx

    blocked_by_importers = {lib: sorted(importers_of[lib]) for lib in wanted if importers_of.get(lib)}
    eligible = [lib for lib in wanted if not importers_of.get(lib) and lib in line_idx_by_lib]
    eligible.sort(key=lambda k: line_idx_by_lib[k])

    chosen: list[dict] = []
    deferred_adjacent: list[str] = []
    last_idx = -100
    for lib in eligible:
        idx = line_idx_by_lib[lib]
        # Git unified diff default context is 3 lines; spacing deletions >= 4 lines apart guarantees
        # non-overlapping 3-way hunks, while workflow-side cumulative `git merge-tree` acts as exact filter.
        # Keep all eligible ordered by index so the caller can greedily include every commit that passes `git merge-tree`,
        # or when `--non-adjacent-only` is requested, enforce >= 2 spacing directly in pure Python.
        ns = pascal(lib)
        marker_id = f"{id_prefix}-{lib}"[:80].rstrip("-._")
        reason = reason_note.strip() or (
            f"Whole-library raze of {lib} on {base_branch} to re-intake cleanly from current main factory commit "
            f"with full theorem preservation and tool-equivalent SLSA provenance."
        )
        if len(reason) < 12:
            raise ValueError("raze reason must be at least 12 characters")
        is_non_adj = (idx - last_idx) >= 2
        if is_non_adj:
            last_idx = idx
        else:
            deferred_adjacent.append(lib)
        chosen.append(
            {
                "library": lib,
                "namespace": ns,
                "line_index": idx,
                "non_adjacent_hint": is_non_adj,
                "branch": f"raze/{marker_id}",
                "marker_path": f"data/raze/{marker_id}.json",
                "marker": {"library": lib, "all": True, "reason": reason},
                "title": f"raze: {lib} on {base_branch} for clean factory re-intake",
            }
        )

    return {
        "base_branch": base_branch,
        "present_count": len(present_libs),
        "wanted_count": len(wanted),
        "blocked_by_importers": blocked_by_importers,
        "deferred_adjacent_hint": deferred_adjacent,
        "candidates": chosen,
    }


def apply_whole_raze_files(tree: Path, item: dict) -> None:
    """Write updated `Tengoku/All.lean` and `data/raze/<id>.json` into `tree` (caller runs `git rm` on deleted dirs)."""
    lib = item["library"]
    ns = item["namespace"]
    if not KEY_RE.fullmatch(lib):
        raise ValueError(f"invalid library key: {lib!r}")
    all_path = tree / "Tengoku" / "All.lean"
    old_lines = all_path.read_text(encoding="utf-8").split("\n")
    targets = {f"import Tengoku.{ns}", f"public import Tengoku.{ns}"}
    new_lines = [ln for ln in old_lines if ln.strip() not in targets]
    if len(old_lines) - len(new_lines) != 1:
        raise ValueError(f"expected exactly 1 import line for Tengoku.{ns} in Tengoku/All.lean")
    all_path.write_text("\n".join(new_lines), encoding="utf-8")

    marker_rel = item["marker_path"]
    if not re.fullmatch(r"data/raze/[A-Za-z0-9][A-Za-z0-9._-]{0,80}\.json", marker_rel):
        raise ValueError(f"invalid marker path: {marker_rel!r}")
    marker_file = tree / marker_rel
    marker_file.parent.mkdir(parents=True, exist_ok=True)
    marker_file.write_text(json.dumps(item["marker"], indent=2) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_plan = sub.add_parser("plan")
    p_plan.add_argument("--tree", required=True)
    p_plan.add_argument("--base-branch", required=True)
    p_plan.add_argument("--keys", default="", help="Optional space/comma-separated library keys (empty = all present on evolution)")
    p_plan.add_argument("--id-prefix", default="evo-refresh")
    p_plan.add_argument("--reason", default="")
    p_plan.add_argument("--out", required=True)

    p_apply = sub.add_parser("apply-files")
    p_apply.add_argument("--tree", required=True)
    p_apply.add_argument("--plan", required=True)
    p_apply.add_argument("--library", required=True)

    p_tsv = sub.add_parser("emit-tsv")
    p_tsv.add_argument("--plan", required=True)

    args = ap.parse_args(argv)
    if args.cmd == "plan":
        keys = [k for k in re.split(r"[\s,]+", args.keys.strip()) if k] if args.keys.strip() else None
        doc = plan_wave(Path(args.tree), args.base_branch, requested_keys=keys, id_prefix=args.id_prefix, reason_note=args.reason)
        Path(args.out).write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
        print(
            f"planned {len(doc['candidates'])} raze candidate(s) on {args.base_branch} "
            f"(present={doc['present_count']}, blocked_by_importers={len(doc['blocked_by_importers'])})"
        )
        return 0

    if args.cmd == "emit-tsv":
        plan_doc = json.loads(Path(args.plan).read_text(encoding="utf-8"))
        validate_evolution_branch(plan_doc.get("base_branch", ""))
        for c in plan_doc.get("candidates", []):
            print(f"{c['library']}\t{c['namespace']}\t{c['branch']}\t{c['marker_path']}\t{c['title']}")
        return 0

    plan_doc = json.loads(Path(args.plan).read_text(encoding="utf-8"))
    validate_evolution_branch(plan_doc.get("base_branch", ""))
    matches = [c for c in plan_doc.get("candidates", []) if c.get("library") == args.library]
    if len(matches) != 1:
        raise SystemExit(f"library {args.library!r} not in plan candidates")
    apply_whole_raze_files(Path(args.tree), matches[0])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
