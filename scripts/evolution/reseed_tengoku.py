#!/usr/bin/env python3
"""reseed_tengoku.py — Reseed a Tengoku checkout to a target Mathlib / Lean release for `evolution-seed`.

Fetches Mathlib at tag `--bump-id` plus the 8 dependency packages listed in its `lake-manifest.json`
at their exact pinned commits (source files only — zero Lean compilation), invokes Tengoku's own
`scripts/seed.py` to rewrite `Tengoku/Seed/**`, `Tengoku.lean`, and `SEED.md`, then applies the
exact post-seed invariants required by Tengoku's `evolution-seed` gate:

  1. Preserves all `[[lean_exe]]` tool targets in `lakefile.toml` (`tengoku-extract`, `tengoku-axioms`,
     `tengoku-leakscan`, `tengoku-isnad`) which `seed.py` does not emit.
  2. Strips `public import Tengoku.EquationalTheories` from `Tengoku.lean` (`Tengoku.lean` is a
     `module` file and cannot `public import` non-module legacy files).
  3. Removes stale `widget/` when the target Mathlib tag no longer ships `widget/`.
  4. Removes prior-toolchain intake bundles (`Tengoku/<Ns>.lean`, `Tengoku/<Ns>/`, `data/intake/<lib>/`)
     for every library recorded in `seed.json.baseline_intake_counts` (never touching `Tengoku/Seed/`,
     `Tengoku/EquationalTheories*`, `data/trusted/`, `data/staging/`, `data/tentative/`).
  5. Regenerates `Tengoku/All.lean` to import only `Tengoku` and any preserved non-intake subtrees.
  6. Writes `data/evolution/<bump_id>/seed.json` and verifies `lean-toolchain` matches `--target-toolchain`.
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

BUMP_ID_RE = re.compile(r"^v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
TOOLCHAIN_RE = re.compile(
    r"^leanprover/lean4:v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$"
)
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
HTTPS_GIT_URL_RE = re.compile(
    r"^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:\.git)?$"
)
PKG_NAME_RE = re.compile(r"^[A-Za-z0-9_-]{1,64}$")
LIB_KEY_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,63}$")
RESERVED_NAMESPACES = frozenset(
    {"Seed", "Native", "EquationalTheories", "CompeteMath", "MerelyTrue"}
)

MATHLIB_URL = "https://github.com/leanprover-community/mathlib4.git"
SEED_PACKAGES = (
    "batteries",
    "aesop",
    "Qq",
    "proofwidgets",
    "plausible",
    "LeanSearchClient",
    "importGraph",
    "Cli",
)


def pascal(key: str) -> str:
    return "".join(w[:1].upper() + w[1:] for w in key.split("-") if w)


def _run(cmd: list[str], *, cwd: Path | None = None) -> str:
    res = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"command failed ({res.returncode}): {' '.join(cmd)}\nstdout: {res.stdout[-500:]}\nstderr: {res.stderr[-500:]}"
        )
    return res.stdout


def extract_lean_exe_tail(lakefile_text: str) -> str:
    """Return the `[[lean_exe]]` section (with its leading comment block) from `lakefile.toml`."""
    lines = lakefile_text.splitlines(keepends=True)
    first_exe = next(
        (i for i, ln in enumerate(lines) if ln.strip() == "[[lean_exe]]"), None
    )
    if first_exe is None:
        return ""
    start = first_exe
    while start > 0 and lines[start - 1].lstrip().startswith("#"):
        start -= 1
    return "".join(lines[start:])


def strip_non_module_imports(root_lean_text: str) -> str:
    """Drop `public import Tengoku.EquationalTheories` / `CompeteMath` from module-system `Tengoku.lean`."""
    drop = {
        "public import Tengoku.EquationalTheories",
        "public import Tengoku.CompeteMath",
    }
    out = [ln for ln in root_lean_text.splitlines() if ln.strip() not in drop]
    return "\n".join(out) + "\n"


def filter_all_lean(all_lean_text: str, removed_ns: set[str]) -> str:
    """Keep header comments and non-intake imports in `Tengoku/All.lean`, removing cleared intake libraries."""
    kept: list[str] = []
    for ln in all_lean_text.splitlines():
        s = ln.strip()
        if s.startswith("import "):
            mod = s.split()[1]
            parts = mod.split(".")
            if len(parts) >= 2 and parts[0] == "Tengoku" and parts[1] in removed_ns:
                continue
        kept.append(ln)
    return "\n".join(kept).rstrip() + "\n"


def fetch_seed_packages(
    bump_id: str, target_toolchain: str, staging_root: Path
) -> tuple[Path, Path, bool]:
    """Shallow-clone Mathlib `@bump_id` and its 8 manifest dependencies into `staging_root/.lake/packages`.

    Returns `(packages_dir, combined_manifest_path, mathlib_has_widget)`.
    """
    if not BUMP_ID_RE.fullmatch(bump_id):
        raise ValueError(f"invalid bump_id: {bump_id!r}")
    if target_toolchain != f"leanprover/lean4:{bump_id}":
        raise ValueError(
            f"target_toolchain {target_toolchain!r} does not match bump_id {bump_id!r}"
        )

    pkgs_dir = staging_root / ".lake" / "packages"
    pkgs_dir.mkdir(parents=True, exist_ok=True)
    mathlib_dir = pkgs_dir / "mathlib"

    _run(
        [
            "git",
            "clone",
            "-q",
            "--depth",
            "1",
            "--branch",
            bump_id,
            MATHLIB_URL,
            str(mathlib_dir),
        ]
    )
    mathlib_rev = _run(["git", "rev-parse", "HEAD"], cwd=mathlib_dir).strip()
    if not SHA_RE.fullmatch(mathlib_rev):
        raise RuntimeError(f"unexpected mathlib HEAD sha: {mathlib_rev!r}")

    ml_tc = (mathlib_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    if ml_tc != target_toolchain:
        raise ValueError(
            f"Mathlib {bump_id} lean-toolchain is {ml_tc!r}, expected {target_toolchain!r}"
        )
    (staging_root / "lean-toolchain").write_text(ml_tc + "\n", encoding="utf-8")

    manifest_raw = json.loads(
        (mathlib_dir / "lake-manifest.json").read_text(encoding="utf-8")
    )
    packages_list = manifest_raw.get("packages")
    if not isinstance(packages_list, list):
        raise TypeError("Mathlib lake-manifest.json missing packages list")
    by_name: dict[str, dict[str, Any]] = {}
    for entry in packages_list:
        if isinstance(entry, dict) and isinstance(entry.get("name"), str):
            by_name[entry["name"]] = entry

    combined_packages: list[dict[str, Any]] = [
        {"name": "mathlib", "url": MATHLIB_URL, "rev": mathlib_rev},
    ]
    for pkg in SEED_PACKAGES:
        if not PKG_NAME_RE.fullmatch(pkg):
            raise ValueError(f"invalid package name: {pkg!r}")
        entry = by_name.get(pkg)
        if not isinstance(entry, dict):
            raise TypeError(
                f"Mathlib {bump_id} lake-manifest.json missing required package {pkg!r}"
            )
        url = str(entry.get("url") or "").strip()
        rev = str(entry.get("rev") or "").strip()
        if not HTTPS_GIT_URL_RE.fullmatch(url):
            raise ValueError(
                f"refusing non-GitHub-HTTPS package url for {pkg}: {url!r}"
            )
        if not SHA_RE.fullmatch(rev):
            raise ValueError(f"invalid commit rev for {pkg}: {rev!r}")
        pkg_dir = pkgs_dir / pkg
        pkg_dir.mkdir(parents=True, exist_ok=True)
        _run(["git", "init", "-q"], cwd=pkg_dir)
        _run(["git", "remote", "add", "origin", url], cwd=pkg_dir)
        _run(["git", "fetch", "-q", "--depth", "1", "origin", rev], cwd=pkg_dir)
        _run(["git", "checkout", "-q", "FETCH_HEAD"], cwd=pkg_dir)
        combined_packages.append({"name": pkg, "url": url, "rev": rev})

    manifest_out = staging_root / "lake-manifest.json"
    manifest_out.write_text(
        json.dumps({"version": "1.3.0", "packages": combined_packages}, indent=2)
        + "\n",
        encoding="utf-8",
    )
    return pkgs_dir, manifest_out, (mathlib_dir / "widget").is_dir()


def reseed_tengoku(
    *,
    bump_id: str,
    target_toolchain: str,
    tengoku_dir: Path,
    seed_manifest_path: Path,
    packages_dir: Path | None = None,
    manifest_path: Path | None = None,
    mathlib_has_widget: bool | None = None,
) -> dict[str, Any]:
    if not BUMP_ID_RE.fullmatch(bump_id):
        raise ValueError(f"invalid bump_id: {bump_id!r}")
    if (
        not TOOLCHAIN_RE.fullmatch(target_toolchain)
        or target_toolchain != f"leanprover/lean4:{bump_id}"
    ):
        raise ValueError(
            f"invalid target_toolchain {target_toolchain!r} for {bump_id!r}"
        )

    tg = tengoku_dir.resolve()
    seed_script = tg / "scripts" / "seed.py"
    if not seed_script.is_file():
        raise FileNotFoundError(f"missing {seed_script}")

    seed_doc = json.loads(seed_manifest_path.read_text(encoding="utf-8"))
    if not isinstance(seed_doc, dict) or seed_doc.get("bump_id") != bump_id:
        raise ValueError(f"seed manifest bump_id mismatch: expected {bump_id!r}")
    baseline_counts = seed_doc.get("baseline_intake_counts")
    if not isinstance(baseline_counts, dict):
        raise TypeError("seed manifest missing baseline_intake_counts")
    for lib in baseline_counts:
        if not isinstance(lib, str) or not LIB_KEY_RE.fullmatch(lib):
            raise ValueError(f"invalid intake library key in seed manifest: {lib!r}")

    # 1. Preserve [[lean_exe]] targets and non-intake Tengoku/All.lean lines before seed.py overwrites them.
    lakefile_path = tg / "lakefile.toml"
    exe_tail = (
        extract_lean_exe_tail(lakefile_path.read_text(encoding="utf-8"))
        if lakefile_path.is_file()
        else ""
    )
    all_lean_path = tg / "Tengoku" / "All.lean"
    orig_all_lean = (
        all_lean_path.read_text(encoding="utf-8")
        if all_lean_path.is_file()
        else "-- Everything in the tree\nimport Tengoku\n"
    )
    removed_libs = sorted(baseline_counts.keys())
    removed_ns = {pascal(lib) for lib in removed_libs} - RESERVED_NAMESPACES

    with tempfile.TemporaryDirectory() as td:
        if packages_dir is None:
            pkgs, mpath, has_widget = fetch_seed_packages(
                bump_id, target_toolchain, Path(td)
            )
        else:
            pkgs = packages_dir.resolve()
            mpath = (
                manifest_path.resolve()
                if manifest_path is not None
                else pkgs.parent.parent / "lake-manifest.json"
            )
            has_widget = (
                (pkgs / "mathlib" / "widget").is_dir()
                if mathlib_has_widget is None
                else mathlib_has_widget
            )

        # 2. Run Tengoku's own seed.py to populate Tengoku/Seed/**, Tengoku.lean, lakefile.toml, SEED.md.
        cmd = [sys.executable, str(seed_script), "--from", str(pkgs), "--out", str(tg)]
        if mpath.is_file():
            cmd.extend(["--manifest", str(mpath)])
        _run(cmd, cwd=tg)

    # 3. Restore [[lean_exe]] targets in lakefile.toml.
    if exe_tail:
        base_lake = lakefile_path.read_text(encoding="utf-8").rstrip("\n")
        lakefile_path.write_text(
            base_lake + "\n\n" + exe_tail.lstrip("\n"), encoding="utf-8"
        )

    # 4. Ensure Tengoku.lean does not `public import` non-module subtrees.
    root_lean = tg / "Tengoku.lean"
    if root_lean.is_file():
        root_lean.write_text(
            strip_non_module_imports(root_lean.read_text(encoding="utf-8")),
            encoding="utf-8",
        )

    # 5. Pin lean-toolchain explicitly.
    (tg / "lean-toolchain").write_text(target_toolchain + "\n", encoding="utf-8")

    # 6. Remove stale widget/ if the target Mathlib tag omits it.
    widget_dir = tg / "widget"
    removed_widget = False
    if not has_widget and widget_dir.exists():
        shutil.rmtree(widget_dir)
        removed_widget = True

    # 7. Clear prior-toolchain intake bundles recorded in baseline_intake_counts (never deleting reserved namespaces).
    cleared_intake = 0
    for lib in removed_libs:
        ns = pascal(lib)
        if ns not in RESERVED_NAMESPACES:
            ns_file = tg / "Tengoku" / f"{ns}.lean"
            ns_dir = tg / "Tengoku" / ns
            if ns_file.exists():
                ns_file.unlink()
            if ns_dir.exists():
                shutil.rmtree(ns_dir)
        in_dir = tg / "data" / "intake" / lib
        if in_dir.exists():
            shutil.rmtree(in_dir)
            cleared_intake += 1

    # 8. Regenerate Tengoku/All.lean without cleared intake imports.
    all_lean_path.parent.mkdir(parents=True, exist_ok=True)
    all_lean_path.write_text(
        filter_all_lean(orig_all_lean, removed_ns), encoding="utf-8"
    )

    # 9. Write data/evolution/<bump_id>/seed.json.
    dst_seed = tg / "data" / "evolution" / bump_id / "seed.json"
    dst_seed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(seed_manifest_path, dst_seed)

    return {
        "bump_id": bump_id,
        "target_toolchain": target_toolchain,
        "preserved_lean_exe": bool(exe_tail),
        "removed_widget": removed_widget,
        "cleared_intake_libraries": cleared_intake,
        "seed_json": str(dst_seed.relative_to(tg)),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Reseed a Tengoku checkout to a target Mathlib / Lean release"
    )
    ap.add_argument("--bump-id", required=True)
    ap.add_argument("--target-toolchain", required=True)
    ap.add_argument("--tengoku-dir", required=True)
    ap.add_argument("--seed-manifest", required=True)
    ap.add_argument(
        "--packages-dir",
        default=None,
        help="Optional pre-fetched .lake/packages directory (for offline tests)",
    )
    ap.add_argument(
        "--manifest", default=None, help="Optional pre-fetched lake-manifest.json path"
    )
    args = ap.parse_args(argv)

    summary = reseed_tengoku(
        bump_id=args.bump_id,
        target_toolchain=args.target_toolchain,
        tengoku_dir=Path(args.tengoku_dir),
        seed_manifest_path=Path(args.seed_manifest),
        packages_dir=Path(args.packages_dir) if args.packages_dir else None,
        manifest_path=Path(args.manifest) if args.manifest else None,
    )
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
