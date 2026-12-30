#!/usr/bin/env python3
"""batch_wave_open.py — Pure-Python planner & stager for multi-library evolution intake waves.

Strictly restricted to protected `evolution` / `evolution/v4.XX.Y(-rcN)` branches (refuses `main`
and every other branch). Uses zero `subprocess` imports: reads attested `bundle-<lib>-proposed.tar`
archives + pre-computed `@isnad1` overlays on disk, orders libraries topologically by cross-library
imports, groups them into bounded waves (`<= max_wave_modules`, `<= max_wave_libs`), verifies the
`canonical_text(tagged) == tar_canonical` invariant on every `.lean` module, and stages each wave
with conflict-free `Tengoku/All.lean` gap placement.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import tarfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
BUMP_DIR = HERE.parent / "bump"
for _p in (str(HERE), str(BUMP_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import isnad_tag

KEY_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{0,127}$")
EVO_BRANCH_RE = re.compile(r"^evolution(?:/v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)?$")
BUNDLE_FILE_RE = re.compile(r"^bundle-([a-z0-9][a-z0-9_-]{0,127})-proposed\.tar$")
IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(Tengoku\.[A-Za-z0-9_.\u00ab\u00bb]+)\s*$")


def pascal(lib: str) -> str:
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[-_ ]+", lib) if p)


def validate_evolution_branch(branch: str) -> str:
    if not isinstance(branch, str) or not EVO_BRANCH_RE.fullmatch(branch):
        raise ValueError(f"batch_wave_open refuses non-evolution base_branch: {branch!r}")
    return branch


def _safe_tar_members(tar_path: Path) -> dict[str, bytes]:
    members: dict[str, bytes] = {}
    with tarfile.open(tar_path, "r") as tf:
        for info in tf.getmembers():
            if not info.isfile():
                if info.isdir():
                    continue
                raise ValueError(f"{tar_path.name}: non-regular tar entry {info.name!r}")
            norm = info.name.lstrip("./")
            if not norm or ".." in Path(norm).parts or norm.startswith("/"):
                raise ValueError(f"{tar_path.name}: unsafe tar path {info.name!r}")
            f = tf.extractfile(info)
            if f is None:
                raise ValueError(f"{tar_path.name}: unreadable entry {info.name!r}")
            members[norm] = f.read()
    return members


def inspect_bundle(lib: str, tar_path: Path) -> dict[str, Any]:
    ns = pascal(lib)
    members = _safe_tar_members(tar_path)
    manifest_raw = members.get("manifest.jsonl")
    report_raw = members.get("report.json")
    umbrella_raw = members.get(f"Tengoku/{ns}.lean")
    if manifest_raw is None or report_raw is None or umbrella_raw is None:
        raise ValueError(f"{tar_path.name}: missing manifest.jsonl, report.json, or Tengoku/{ns}.lean")
    rep = json.loads(report_raw.decode("utf-8"))
    if rep.get("gate2_unjudged") != []:
        raise ValueError(f"{tar_path.name}: gate2_unjudged is not []")
    rows = [json.loads(ln) for ln in manifest_raw.decode("utf-8").splitlines() if ln.strip()]
    if not rows:
        raise ValueError(f"{tar_path.name}: empty manifest.jsonl")

    mod_count = 0
    imported_namespaces: set[str] = set()
    for path, raw in members.items():
        if path.startswith(f"Tengoku/{ns}/") and path.endswith(".lean"):
            mod_count += 1
            for ln in raw.decode("utf-8", errors="replace").splitlines()[:120]:
                m = IMPORT_RE.match(ln)
                if m:
                    parts = m.group(1).split(".")
                    if len(parts) >= 2 and parts[1] not in ("Seed", "EquationalTheories", ns):
                        imported_namespaces.add(parts[1])
    return {
        "library": lib,
        "namespace": ns,
        "tar_path": str(tar_path),
        "tar_sha256": hashlib.sha256(tar_path.read_bytes()).hexdigest(),
        "modules": mod_count,
        "theorems": len(rows),
        "imported_namespaces": sorted(imported_namespaces),
    }


def plan_waves(
    *,
    bundles_dir: Path,
    evo_tree: Path,
    base_branch: str,
    run_id: int,
    max_wave_modules: int = 5500,
    max_wave_libs: int = 65,
    only_keys: list[str] | None = None,
) -> dict[str, Any]:
    validate_evolution_branch(base_branch)
    if max_wave_modules < 1 or max_wave_modules > 15000:
        raise ValueError("max_wave_modules must be in 1..15000")
    if max_wave_libs < 1 or max_wave_libs > 300:
        raise ValueError("max_wave_libs must be in 1..300")

    present_libs: set[str] = set()
    intake_dir = evo_tree / "data" / "intake"
    if intake_dir.is_dir():
        for child in sorted(intake_dir.iterdir()):
            if child.is_dir() and (child / "manifest.jsonl").is_file():
                present_libs.add(child.name)

    wanted_filter = set(only_keys) if only_keys else None
    bundle_infos: dict[str, dict[str, Any]] = {}
    for p in sorted(bundles_dir.glob("bundle-*-proposed.tar")):
        m = BUNDLE_FILE_RE.match(p.name)
        if not m:
            continue
        lib = m.group(1)
        if lib in present_libs:
            continue
        if wanted_filter is not None and lib not in wanted_filter:
            continue
        bundle_infos[lib] = inspect_bundle(lib, p)

    ns_to_lib = {pascal(lib): lib for lib in (set(bundle_infos) | present_libs)}
    deps_of: dict[str, set[str]] = {}
    blocked_missing_deps: dict[str, list[str]] = {}
    for lib, info in bundle_infos.items():
        dlibs: set[str] = set()
        missing: list[str] = []
        for dep_ns in info["imported_namespaces"]:
            dep_lib = ns_to_lib.get(dep_ns)
            if dep_lib is None:
                missing.append(dep_ns)
            elif dep_lib not in present_libs and dep_lib != lib:
                if dep_lib in bundle_infos:
                    dlibs.add(dep_lib)
                else:
                    missing.append(dep_lib)
        if missing:
            blocked_missing_deps[lib] = sorted(missing)
        else:
            deps_of[lib] = dlibs

    # Topological layering of ready libraries
    ready_pool = {lib for lib in bundle_infos if lib not in blocked_missing_deps}
    satisfied = set(present_libs)
    ordered_libs: list[str] = []
    while ready_pool:
        layer = sorted(
            (lib for lib in ready_pool if deps_of.get(lib, set()) <= satisfied),
            key=lambda k: (len(deps_of.get(k, set())), bundle_infos[k]["modules"], k),
        )
        if not layer:
            for rem in sorted(ready_pool):
                blocked_missing_deps[rem] = sorted(deps_of.get(rem, set()) - satisfied)
            break
        for lib in layer:
            ordered_libs.append(lib)
            satisfied.add(lib)
            ready_pool.remove(lib)

    # Greedily pack into bounded waves respecting cross-library dependency ordering:
    # if `lib` depends on `dep_lib` placed in wave W, `lib` may be in wave >= W (same wave is valid in Tengoku!).
    waves: list[dict[str, Any]] = []
    cur_libs: list[str] = []
    cur_mods = 0
    cur_thms = 0

    def _flush_wave() -> None:
        nonlocal cur_libs, cur_mods, cur_thms
        if not cur_libs:
            return
        w_idx = len(waves) + 1
        waves.append(
            {
                "wave": w_idx,
                "branch": f"intake/wave-{run_id}-{w_idx:02d}",
                "libraries": list(cur_libs),
                "modules": cur_mods,
                "theorems": cur_thms,
                "tar_files": [bundle_infos[k]["tar_path"] for k in cur_libs],
                "title": f"intake(evolution): wave {w_idx} ({len(cur_libs)} libraries, {cur_thms} verified theorems in {cur_mods} modules)",
            }
        )
        cur_libs = []
        cur_mods = 0
        cur_thms = 0

    for lib in ordered_libs:
        info = bundle_infos[lib]
        lmods = info["modules"]
        lthms = info["theorems"]
        if lmods > 15000:
            blocked_missing_deps[lib] = [f"exceeds MAX_WAVE_MODULES (15000): {lmods}"]
            continue
        if cur_libs and (len(cur_libs) + 1 > max_wave_libs or cur_mods + lmods > max_wave_modules):
            _flush_wave()
        cur_libs.append(lib)
        cur_mods += lmods
        cur_thms += lthms
    _flush_wave()

    # Compute conflict-free gap indices in `evo_tree/Tengoku/All.lean` (`|g_i - g_j| >= 4`)
    all_lean = evo_tree / "Tengoku" / "All.lean"
    import_lines = [
        ln for ln in all_lean.read_text(encoding="utf-8").split("\n") if ln.startswith("import ")
    ]
    num_gaps = len(import_lines) + 1
    free_gaps = list(range(0, num_gaps, 4)) or [num_gaps - 1]
    for i, w in enumerate(waves):
        # Any wave whose library depends on an earlier wave MUST wait for that earlier wave unless merged;
        # independent waves get distinct `>= 4`-spaced gaps in `All.lean` when available.
        w_deps = set().union(*(deps_of.get(k, set()) for k in w["libraries"]))
        depends_on_earlier_wave = any(
            bool(w_deps & set(prev["libraries"])) for prev in waves[:i]
        )
        if i < len(free_gaps) and not depends_on_earlier_wave:
            w["gap_index"] = free_gaps[i]
            w["concurrent_ready"] = True
        else:
            w["gap_index"] = None
            w["concurrent_ready"] = i == 0

    return {
        "base_branch": base_branch,
        "run_id": run_id,
        "already_present_count": len(present_libs),
        "ready_libraries_count": sum(len(w["libraries"]) for w in waves),
        "blocked_libraries": blocked_missing_deps,
        "all_lean_import_count": len(import_lines),
        "waves": waves,
    }


def apply_wave(
    *,
    plan_doc: dict[str, Any],
    wave_num: int,
    tagged_dir: Path | None,
    tree: Path,
) -> dict[str, Any]:
    validate_evolution_branch(str(plan_doc.get("base_branch") or ""))
    matches = [w for w in plan_doc.get("waves", []) if int(w["wave"]) == wave_num]
    if len(matches) != 1:
        raise ValueError(f"wave {wave_num} not found in plan")
    wave = matches[0]

    written_files = 0
    tagged_files = 0
    import_additions: list[str] = []

    for lib, tar_str in zip(wave["libraries"], wave["tar_files"], strict=True):
        if not KEY_RE.fullmatch(lib):
            raise ValueError(f"invalid library key {lib!r}")
        ns = pascal(lib)
        members = _safe_tar_members(Path(tar_str))
        for rel, raw in sorted(members.items()):
            if rel == "manifest.jsonl":
                dst = tree / "data" / "intake" / lib / "manifest.jsonl"
            elif rel == "report.json":
                dst = tree / "data" / "intake" / lib / "report.json"
            elif rel == f"Tengoku/{ns}.lean" or rel.startswith(f"Tengoku/{ns}/"):
                dst = tree / rel
            else:
                raise ValueError(f"{lib}: unexpected archive member {rel!r}")

            out_bytes = raw
            if tagged_dir is not None and rel.startswith(f"Tengoku/{ns}/") and rel.endswith(".lean"):
                tag_cand = tagged_dir / lib / rel
                if tag_cand.is_file():
                    tbytes = tag_cand.read_bytes()
                    if isnad_tag.canonical_text(tbytes.decode("utf-8")).encode("utf-8") != raw:
                        raise ValueError(
                            f"{lib}: tagged overlay {rel} does not canonicalize to attested bundle bytes"
                        )
                    out_bytes = tbytes
                    tagged_files += 1

            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(out_bytes)
            written_files += 1
        import_additions.append(f"import Tengoku.{ns}")

    all_path = tree / "Tengoku" / "All.lean"
    lines = all_path.read_text(encoding="utf-8").split("\n")
    existing_set = set(lines)
    to_insert = [imp for imp in import_additions if imp not in existing_set]
    import_positions = [i for i, ln in enumerate(lines) if ln.startswith("import ")]
    gap = wave.get("gap_index")
    if not import_positions or gap is None or int(gap) >= len(import_positions):
        # Append cleanly before trailing empty line
        if lines and lines[-1] == "":
            new_lines = [*lines[:-1], *to_insert, ""]
        else:
            new_lines = [*lines, *to_insert, ""]
    else:
        at = import_positions[max(0, int(gap))]
        new_lines = [*lines[:at], *to_insert, *lines[at:]]
    all_path.write_text("\n".join(new_lines), encoding="utf-8")

    return {
        "wave": wave_num,
        "libraries": len(wave["libraries"]),
        "written_files": written_files,
        "tagged_files": tagged_files,
        "added_imports": len(to_insert),
    }


def cmd_plan(a: argparse.Namespace) -> int:
    only = [k.strip() for k in re.split(r"[,\s]+", a.keys or "") if k.strip()]
    doc = plan_waves(
        bundles_dir=Path(a.bundles_dir).resolve(),
        evo_tree=Path(a.evo_tree).resolve(),
        base_branch=a.base_branch,
        run_id=int(a.run_id),
        max_wave_modules=int(a.max_wave_modules),
        max_wave_libs=int(a.max_wave_libs),
        only_keys=only or None,
    )
    Path(a.out).write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "ready_libraries": doc["ready_libraries_count"],
                "waves": len(doc["waves"]),
                "concurrent_waves": sum(1 for w in doc["waves"] if w["concurrent_ready"]),
                "blocked": len(doc["blocked_libraries"]),
            }
        )
    )
    return 0


def cmd_emit_tsv(a: argparse.Namespace) -> int:
    doc = json.loads(Path(a.plan).read_text(encoding="utf-8"))
    only_wave = int(a.wave) if a.wave else 0
    for w in doc.get("waves", []):
        wn = int(w["wave"])
        if only_wave and wn != only_wave:
            continue
        if not only_wave and a.concurrent_only and not w.get("concurrent_ready"):
            continue
        libs_csv = ",".join(w["libraries"])
        print(f"{wn}\t{w['branch']}\t{w['modules']}\t{w['theorems']}\t{libs_csv}\t{w['title']}")
    return 0


def cmd_apply(a: argparse.Namespace) -> int:
    doc = json.loads(Path(a.plan).read_text(encoding="utf-8"))
    tdir = Path(a.tagged_dir).resolve() if a.tagged_dir and Path(a.tagged_dir).is_dir() else None
    res = apply_wave(
        plan_doc=doc,
        wave_num=int(a.wave),
        tagged_dir=tdir,
        tree=Path(a.tree).resolve(),
    )
    print(json.dumps(res))
    return 0


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Multi-library evolution intake wave planner and stager")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_plan = sub.add_parser("plan")
    p_plan.add_argument("--bundles-dir", required=True)
    p_plan.add_argument("--evo-tree", required=True)
    p_plan.add_argument("--base-branch", required=True)
    p_plan.add_argument("--run-id", type=int, required=True)
    p_plan.add_argument("--max-wave-modules", type=int, default=5500)
    p_plan.add_argument("--max-wave-libs", type=int, default=65)
    p_plan.add_argument("--keys", default="")
    p_plan.add_argument("--out", required=True)

    p_tsv = sub.add_parser("emit-tsv")
    p_tsv.add_argument("--plan", required=True)
    p_tsv.add_argument("--wave", type=int, default=0)
    p_tsv.add_argument("--concurrent-only", action="store_true")

    p_app = sub.add_parser("apply")
    p_app.add_argument("--plan", required=True)
    p_app.add_argument("--wave", type=int, required=True)
    p_app.add_argument("--tagged-dir", default="")
    p_app.add_argument("--tree", required=True)

    return ap


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    if args.cmd == "plan":
        return cmd_plan(args)
    if args.cmd == "emit-tsv":
        return cmd_emit_tsv(args)
    return cmd_apply(args)


if __name__ == "__main__":
    raise SystemExit(main())
