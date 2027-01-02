#!/usr/bin/env python3
"""in_tree_bump.py — Whole-Tree Parallel Batch Evolution Engine for Tengoku.

Stages already-pruned, namespace-isolated intake modules directly from `competemath/tengoku`
`origin/main` (`Tengoku/<Ns>/**` + `data/intake/<lib>/manifest.jsonl`) into a `cache-latest-evo-*`
seeded `evolution` workspace, partitions all ~37,230 modules across balanced dependency-closed
shards, repairs moved Seed imports and broken non-declaration glue headers, prepares batched
Gate 2 kernel verification (`#gate2_qualify_roots`), prunes tainted blocks, enforces Tengoku's
content allowlist, preserves pre-computed `@isnad1` tags alongside canonical bytes, and composes
per-library canonical `bundle-<lib>-proposed.tar` archives for Sigstore SLSA attestation.

Pure Python (`0` `subprocess` imports) — all git/Lean/Lake/gh process execution stays in the
pinned workflow steps of `bump-sharded.yml` and `bump-shard.yml`.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import re
import shutil
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
BUMP_DIR = HERE.parent / "bump"
LINT_DIR = BUMP_DIR / "lint"
for _p in (str(HERE), str(BUMP_DIR), str(LINT_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import allowlist
import bundle_tar
import isnad_tag
import keep_closure
import plan_shards as ps
import portfolio
import records
import root_lines
import roots_tree
import safe_patch
import scope_bundle
import strip_attrs
import tolerant_build as tb
import tree_verify as tv

OLEAN_PACK_SUFFIXES: tuple[str, ...] = (
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir.sig",
    ".ir",
)

TREE_BATCH_KEY = "__evolution_tree__"
KEY_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{0,127}$")
BUMP_ID_RE = re.compile(r"^v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
IMPORT_LINE_RE = re.compile(
    r"^(\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?)([A-Za-z_][\w.\u00ab\u00bb]*)(.*)$"
)
MODULE_LINE_RE = re.compile(r"^\s*(?:module|prelude)\s*$")
TREE_IMPORT_RE = re.compile(r"^(?:Tengoku|Lean|Std|Init)(?:\.|$)")
NOTATION_OK_RE = re.compile(r"`(?:notation3?|infix[lr]?|prefix|postfix|scoped|local)`")
ERROR_AT_RE = re.compile(r"^error: (?:\./)*(.+?\.lean):(\d+):(\d+): (.*)$")
GATE2_VERDICT_RE = re.compile(
    r"GATE2B_(PASS|FAIL) old=(\S+) new=(\S+)(?: via=(\w+))?(?: reason=(\w+))?"
)
DEFCONTROL_BAD_RE = re.compile(r"GATE2B_DEFCONTROL (\S+) (\S+) result=WRONGLY_PASSED")

# Non-declaration top-level glue prefixes safe to comment out when Lean reports an error on that exact line.
# Never matches theorem, lemma, def, abbrev, instance, structure, class, inductive, namespace, section, end,
# import, variable, universe, axiom, opaque, or doc/credit comments.
SAFE_GLUE_LINE_RE = re.compile(
    r"^[ \t]*(?:open\b|export\b|#check\b|#print\b|#align\b|omit\b|include\b|attribute\s*\[[^\]]+\])"
)
DECL_GUARD_RE = re.compile(
    r"\b(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|namespace|section|end|import|Authors?:|Copyright)\b"
)

SEED_MAP_PREFIXES: tuple[tuple[str, str], ...] = (
    ("LeanSearchClient", "Tengoku.Seed.Search.LeanSearchClient"),
    ("ImportGraph", "Tengoku.Seed.Meta.ImportGraph"),
    ("Plausible", "Tengoku.Seed.Testing.Random"),
    ("Aesop", "Tengoku.Seed.Tactic.Aesop"),
    ("Qq", "Tengoku.Seed.Meta.Qq"),
    ("Cli", "Tengoku.Seed.Meta.Cli"),
    ("ProofWidgets", "Tengoku.Seed.Widgets"),
    ("Batteries", "Tengoku.Seed.Std"),
    ("Mathlib", "Tengoku.Seed"),
)


def pascal(lib: str) -> str:
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[-_ ]+", lib) if p)


def unquote_mod_parts(mod: str) -> list[str]:
    return [p.strip("\u00ab\u00bb") for p in tb.split_mod(mod)]


def mod_to_rel_lean(mod: str) -> Path:
    parts = unquote_mod_parts(mod)
    return Path(*parts[:-1], parts[-1] + ".lean")


def rel_lean_to_mod(rel: Path) -> str:
    parts = list(rel.with_suffix("").parts)
    return ".".join(tb.esc(p) for p in parts)


def pkg_mod_to_tengoku_seed(pkg_mod: str) -> str | None:
    for pkg_root, seed_pfx in SEED_MAP_PREFIXES:
        if pkg_mod == pkg_root:
            return "Tengoku" if pkg_root == "Mathlib" else seed_pfx
        if pkg_mod.startswith(pkg_root + "."):
            return seed_pfx + pkg_mod[len(pkg_root) :]
    return None


def tengoku_seed_to_mathlib(seed_mod: str) -> str | None:
    if seed_mod.startswith("Tengoku.Seed."):
        tail = seed_mod[len("Tengoku.Seed.") :]
        for pkg_root, seed_pfx in SEED_MAP_PREFIXES:
            if seed_pfx == "Tengoku.Seed":
                continue
            sub = seed_pfx[len("Tengoku.Seed.") :]
            if tail == sub:
                return pkg_root
            if tail.startswith(sub + "."):
                return pkg_root + tail[len(sub) :]
        return "Mathlib." + tail
    return None


def index_seed_modules(evo_tree: Path) -> set[str]:
    seed_root = evo_tree / "Tengoku" / "Seed"
    out: set[str] = {"Tengoku", "Tengoku.Seed"}
    if not seed_root.is_dir():
        return out
    for lf in seed_root.rglob("*.lean"):
        if lf.is_file():
            rel = lf.relative_to(evo_tree)
            out.add(rel_lean_to_mod(rel))
            out.add(".".join(rel.with_suffix("").parts))
    return out


def discover_intake_manifests(tree: Path) -> dict[str, list[dict[str, Any]]]:
    intake_dir = tree / "data" / "intake"
    out: dict[str, list[dict[str, Any]]] = {}
    if not intake_dir.is_dir():
        return out
    for child in sorted(intake_dir.iterdir()):
        if not child.is_dir() or not KEY_RE.fullmatch(child.name):
            continue
        mf = child / "manifest.jsonl"
        if not mf.is_file():
            continue
        rows: list[dict[str, Any]] = []
        for ln in mf.read_text(encoding="utf-8", errors="replace").splitlines():
            if ln.strip():
                rows.append(json.loads(ln))
        if rows:
            out[child.name] = rows
    return out


def remap_header_imports_for_seed(
    text: str,
    seed_mods: set[str],
    moves: dict[str, list[str]],
) -> str:
    """Remap moved/deleted `Tengoku.Seed.*` imports using `moves` or fallback `import Tengoku`."""
    lines = text.split("\n")
    out: list[str] = []
    seen_imports: set[tuple[str, str]] = set()
    in_block_comment = 0
    header_done = False

    for ln in lines:
        stripped = ln.strip()
        if not header_done:
            # Track simple block comments in header so doc comments are never touched
            tmp = stripped
            if in_block_comment > 0:
                in_block_comment += tmp.count("/-") - tmp.count("-/")
                out.append(ln)
                continue
            if tmp.startswith("/-"):
                in_block_comment += tmp.count("/-") - tmp.count("-/")
                out.append(ln)
                continue
            if not tmp or tmp.startswith("--") or MODULE_LINE_RE.match(ln):
                out.append(ln)
                continue
            m = IMPORT_LINE_RE.match(ln)
            if not m:
                header_done = True
                out.append(ln)
                continue
            prefix, mod, suffix = m.group(1), m.group(2), m.group(3)
            imp_kind = " ".join(prefix.split())
            plain_mod = mod.replace("\u00ab", "").replace("\u00bb", "")
            if (
                mod.startswith("Tengoku.Seed.")
                and mod not in seed_mods
                and plain_mod not in seed_mods
            ):
                pkg_old = tengoku_seed_to_mathlib(plain_mod)
                replacements: list[str] = []
                if pkg_old and pkg_old in moves:
                    for tgt in moves[pkg_old]:
                        mapped = pkg_mod_to_tengoku_seed(tgt)
                        if mapped and (
                            mapped == "Tengoku"
                            or mapped in seed_mods
                            or mapped.replace("\u00ab", "").replace("\u00bb", "") in seed_mods
                        ):
                            replacements.append(mapped)
                if not replacements:
                    replacements = ["Tengoku"]
                for rmod in replacements:
                    if (imp_kind, rmod) not in seen_imports:
                        seen_imports.add((imp_kind, rmod))
                        out.append(f"{prefix}{rmod}{suffix}")
                continue
            if (imp_kind, mod) not in seen_imports:
                seen_imports.add((imp_kind, mod))
                out.append(ln)
            continue
        out.append(ln)
    return "\n".join(out)


def _extract_manifest_commits(rows: list[dict[str, Any]]) -> set[str]:
    commits: set[str] = set()
    for r in rows:
        su = str(r.get("source_url") or "")
        m = re.search(r"/blob/([0-9a-f]{40})/", su)
        if m:
            commits.add(m.group(1))
        sc = str(r.get("source_commit") or r.get("commit") or "")
        if re.fullmatch(r"[0-9a-f]{40}", sc):
            commits.add(sc)
    return commits


def _plan_library_grouped_shards(
    imp: dict[str, list[str]],
    weight: dict[str, int],
    mod_to_lib: dict[str, str],
    k: int,
    max_targets: int = 0,
) -> dict[str, Any]:
    """Partition modules into `k` shards while keeping whole libraries intact wherever possible.

    Only giant libraries exceeding `split_threshold` modules are split across dedicated shards via `ps.plan`;
    all remaining libraries stay 100% single-shard (`duplication = 1.0`), avoiding cross-shard `.olean` drift
    and cutting release export downloads by 4x.
    """
    all_mods = set(imp)
    if k <= 1 or len(all_mods) <= 1:
        return ps.plan(imp, weight, max(1, k), wanted=all_mods, max_targets=max_targets, max_closure_lines=0)

    mods_by_lib: dict[str, list[str]] = defaultdict(list)
    for m in sorted(all_mods):
        mods_by_lib[mod_to_lib[m]].append(m)

    # Connected components of libraries under cross-library imports
    lib_adj: dict[str, set[str]] = {lib: set() for lib in mods_by_lib}
    for m, deps in imp.items():
        lm = mod_to_lib[m]
        for d in deps:
            ld = mod_to_lib.get(d)
            if ld and ld != lm:
                lib_adj[lm].add(ld)
                lib_adj[ld].add(lm)

    seen_libs: set[str] = set()
    components: list[tuple[list[str], list[str], int]] = []
    for lib in sorted(lib_adj):
        if lib in seen_libs:
            continue
        comp_libs: list[str] = []
        q = [lib]
        seen_libs.add(lib)
        while q:
            cur = q.pop()
            comp_libs.append(cur)
            for nb in sorted(lib_adj[cur]):
                if nb not in seen_libs:
                    seen_libs.add(nb)
                    q.append(nb)
        comp_libs.sort()
        comp_mods = [m for cl in comp_libs for m in mods_by_lib[cl]]
        comp_lines = sum(weight[m] for m in comp_mods)
        components.append((comp_libs, comp_mods, comp_lines))

    total_lines_all = sum(weight.values())
    target_mods = max(1, math.ceil(len(all_mods) / k))
    target_lines = max(1, math.ceil(total_lines_all / k))
    split_threshold = max(2000, int(target_mods * 1.25))
    if max_targets > 0:
        split_threshold = min(split_threshold, max_targets)
    line_split_threshold = max(350_000, int(target_lines * 1.35))

    giant_comps = [c for c in components if len(c[1]) > split_threshold or c[2] > line_split_threshold]
    whole_comps = [c for c in components if len(c[1]) <= split_threshold and c[2] <= line_split_threshold]

    final_shards: list[dict[str, Any]] = []
    deferred_all: list[str] = []

    remaining_whole = len(whole_comps)
    for _clibs, cmods, _clines in sorted(giant_comps, key=lambda c: (-c[2], -len(c[1]), c[0][0])):
        cset = set(cmods)
        cimp = {m: [d for d in imp[m] if d in cset] for m in cmods}
        cweight = {m: weight[m] for m in cmods}
        max_avail = max(1, k - len(final_shards) - (1 if remaining_whole > 0 else 0))
        sub_k = min(
            max(2, round(max(len(cmods) / target_mods, _clines / target_lines))),
            max_avail,
        )
        sub_plan = ps.plan(cimp, cweight, sub_k, wanted=cset, max_targets=max_targets, max_closure_lines=0)
        deferred_all.extend(sub_plan.get("deferred") or [])
        for sh in sub_plan["shards"]:
            if sh["targets"]:
                final_shards.append(
                    {
                        "shard": len(final_shards),
                        "targets": list(sh["targets"]),
                        "build": list(sh["build"]),
                        "lines": int(sh["lines"]),
                    }
                )

    if whole_comps:
        rem_k = min(len(whole_comps), max(1, k - len(final_shards)))
        bins_mods: list[list[str]] = [[] for _ in range(rem_k)]
        bins_lines: list[int] = [0 for _ in range(rem_k)]
        for _clibs, cmods, clines in sorted(whole_comps, key=lambda c: (-c[2], -len(c[1]), c[0][0])):
            best_b = min(range(rem_k), key=lambda b: (bins_lines[b], len(bins_mods[b]), b))
            bins_mods[best_b].extend(cmods)
            bins_lines[best_b] += clines

        for b in range(rem_k):
            if not bins_mods[b]:
                continue
            bset = set(bins_mods[b])
            bimp = {m: [d for d in imp[m] if d in bset] for m in bset}
            bweight = {m: weight[m] for m in bset}
            if max_targets > 0 and len(bset) > max_targets:
                sub_k = math.ceil(len(bset) / max_targets)
                sub_plan = ps.plan(bimp, bweight, sub_k, wanted=bset, max_targets=max_targets, max_closure_lines=0)
                deferred_all.extend(sub_plan.get("deferred") or [])
                for sh in sub_plan["shards"]:
                    if sh["targets"]:
                        final_shards.append(
                            {
                                "shard": len(final_shards),
                                "targets": list(sh["targets"]),
                                "build": list(sh["build"]),
                                "lines": int(sh["lines"]),
                            }
                        )
            else:
                ordered = ps.topo(bimp)
                final_shards.append(
                    {
                        "shard": len(final_shards),
                        "targets": list(ordered),
                        "build": list(ordered),
                        "lines": sum(bweight.values()),
                    }
                )

    for idx, sh in enumerate(final_shards):
        sh["shard"] = idx

    total_lines = sum(weight.values())
    total_built = sum(sh["lines"] for sh in final_shards)
    return {
        "k": len(final_shards),
        "modules": len(all_mods),
        "lines": total_lines,
        "total_built_lines": total_built,
        "duplication": round(total_built / max(1, total_lines), 3),
        "max_shard_lines": max((sh["lines"] for sh in final_shards), default=0),
        "deferred": deferred_all,
        "shards": final_shards,
    }


def _apply_dead_drop_patch_to_in_tree_lib(patch_bytes: bytes, evo_tree: Path, lib: str) -> int:
    """Validate and apply a dead-drop unified diff to `evo_tree/Tengoku/<Ns>` with per-file rollback on mismatch."""
    touched, errs = safe_patch.validate_patch_bytes(patch_bytes)
    if errs:
        return 0
    ns = pascal(lib)
    lib_target = evo_tree / "Tengoku" / ns
    if not lib_target.is_dir():
        return 0
    per_file = safe_patch.parse_unified_diff_by_file(patch_bytes.decode("utf-8"))
    applied = 0
    prefix = f"Tengoku/{ns}/"
    for rel in touched:
        sub_rel = rel.removeprefix(prefix)
        resolved = safe_patch._resolve_regular_file_inside(lib_target, sub_rel)
        if resolved is None:
            continue
        target, real_sub_rel = resolved
        file_patch = per_file.get(rel)
        if not file_patch:
            continue
        retargeted = safe_patch._retarget_single_file_diff(file_patch, rel, f"Tengoku/{ns}/{real_sub_rel}")
        orig_bytes = target.read_bytes()
        ok, _msg = safe_patch._apply_single_file_diff(evo_tree.resolve(), retargeted)
        if not ok:
            target.write_bytes(orig_bytes)
            continue
        applied += 1
    return applied


def cmd_plan(a: argparse.Namespace) -> int:
    main_tree = Path(a.main_tree).resolve()
    evo_tree = Path(a.evo_tree).resolve()
    out_dir = Path(a.out).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    target_tc = (evo_tree / "lean-toolchain").read_text(encoding="utf-8").strip()
    main_manifests = discover_intake_manifests(main_tree)
    evo_manifests = discover_intake_manifests(evo_tree)

    only_keys = [
        k.strip()
        for k in re.split(r"[,\s]+", a.only_keys or "")
        if k.strip()
    ]
    for k in only_keys:
        if not KEY_RE.fullmatch(k):
            raise SystemExit(f"in_tree_bump plan: invalid library key {k!r}")
        if k not in main_manifests:
            raise SystemExit(f"in_tree_bump plan: unknown intake library {k!r} on main")

    already_done: set[str] = set()
    for lib, rows in evo_manifests.items():
        if rows and all(r.get("toolchain") == target_tc for r in rows):
            already_done.add(lib)

    skipped_upstream_updated: set[str] = set()
    if getattr(a, "emissary_sources", "") and Path(a.emissary_sources).is_file() and not only_keys:
        esrc_doc = json.loads(Path(a.emissary_sources).read_text(encoding="utf-8"))
        esrc = esrc_doc.get("sources") if isinstance(esrc_doc, dict) else None
        if isinstance(esrc, dict):
            for lib, rows in main_manifests.items():
                base_commits = _extract_manifest_commits(rows)
                ec = str((esrc.get(lib) or {}).get("commit") or "")
                if base_commits and re.fullmatch(r"[0-9a-f]{40}", ec) and ec not in base_commits:
                    skipped_upstream_updated.add(lib)

    if only_keys:
        selected_libs = sorted(set(only_keys))
    else:
        selected_libs = sorted(
            lib for lib in main_manifests if lib not in already_done and lib not in skipped_upstream_updated
        )

    if not selected_libs:
        raise SystemExit("in_tree_bump plan: 0 libraries selected to bump")

    # Include modules of libraries already on evolution only if imported, or map all main_manifests namespaces
    ns_to_lib = {pascal(lib): lib for lib in main_manifests}
    selected_set = set(selected_libs)

    mod_to_lib: dict[str, str] = {}
    mod_to_path: dict[str, Path] = {}

    for lib in selected_libs:
        ns = pascal(lib)
        lib_dir = main_tree / "Tengoku" / ns
        if not lib_dir.is_dir():
            continue
        for lf in sorted(lib_dir.rglob("*.lean")):
            if not lf.is_file() or lf.name == "Deps.lean":
                continue
            rel = lf.relative_to(main_tree)
            mod = rel_lean_to_mod(rel)
            mod_to_lib[mod] = lib
            mod_to_path[mod] = lf

    # Also ensure any cross-library dependency from `selected_libs` into another `main` library is staged in `imp`
    extra_dep_libs: set[str] = set()
    for mod, lf in list(mod_to_path.items()):
        for imp_mod in tb.header_imports(lf.read_text(encoding="utf-8", errors="replace")):
            parts = unquote_mod_parts(imp_mod)
            if len(parts) >= 3 and parts[0] == "Tengoku" and parts[1] in ns_to_lib:
                dep_lib = ns_to_lib[parts[1]]
                if dep_lib not in selected_set and dep_lib not in already_done:
                    extra_dep_libs.add(dep_lib)
    for lib in sorted(extra_dep_libs):
        ns = pascal(lib)
        lib_dir = main_tree / "Tengoku" / ns
        if not lib_dir.is_dir():
            continue
        for lf in sorted(lib_dir.rglob("*.lean")):
            if not lf.is_file() or lf.name == "Deps.lean":
                continue
            rel = lf.relative_to(main_tree)
            mod = rel_lean_to_mod(rel)
            mod_to_lib[mod] = lib
            mod_to_path[mod] = lf

    # Every module in `Tengoku/<Ns>/` on `main` (including 0-theorem helper/definition modules) must be owned
    # by exactly one shard's `targets` so it is built, linted, axiom-checked, and packed into `shard-pack`.
    all_mods = set(mod_to_path)
    wanted_mods = set(all_mods)
    plain_to_mod = {m.replace("\u00ab", "").replace("\u00bb", ""): m for m in all_mods}

    imp: dict[str, list[str]] = {}
    weight: dict[str, int] = {}
    for mod, lf in mod_to_path.items():
        txt = lf.read_text(encoding="utf-8", errors="replace")
        weight[mod] = max(1, len(txt.splitlines()))
        deps: list[str] = []
        for raw_dep in tb.header_imports(txt):
            if raw_dep in all_mods:
                deps.append(raw_dep)
            else:
                pdep = raw_dep.replace("\u00ab", "").replace("\u00bb", "")
                if pdep in plain_to_mod:
                    deps.append(plain_to_mod[pdep])
        imp[mod] = sorted(set(deps) - {mod})

    k_req = int(a.shards or 0)
    k = k_req if k_req > 0 else min(24, max(1, round(sum(weight.values()) / 500_000)))
    max_targets = int(a.max_targets or 0)
    shard_plan = _plan_library_grouped_shards(
        imp,
        weight,
        mod_to_lib,
        k,
        max_targets=max_targets,
    )

    (out_dir / "plan.json").write_text(json.dumps(shard_plan, indent=1) + "\n", encoding="utf-8")
    active_shards: list[int] = []
    for sh in shard_plan["shards"]:
        s_id = int(sh["shard"])
        targets = list(sh["targets"])
        build = list(sh["build"])
        if targets:
            active_shards.append(s_id)
        target_by_lib: dict[str, list[str]] = defaultdict(list)
        build_by_lib: dict[str, list[str]] = defaultdict(list)
        for m in targets:
            lib = mod_to_lib[m]
            ns = pascal(lib)
            sub = m.split(f"Tengoku.{ns}.", 1)[-1]
            target_by_lib[lib].append(sub)
        for m in build:
            lib = mod_to_lib[m]
            ns = pascal(lib)
            sub = m.split(f"Tengoku.{ns}.", 1)[-1]
            build_by_lib[lib].append(sub)
        meta = {
            "shard": s_id,
            "targets": targets,
            "build": build,
            "lines": sh["lines"],
            "target_libraries": sorted(target_by_lib),
            "build_libraries": sorted(build_by_lib),
            "target_submods_by_lib": {k2: sorted(v2) for k2, v2 in sorted(target_by_lib.items())},
            "build_submods_by_lib": {k2: sorted(v2) for k2, v2 in sorted(build_by_lib.items())},
        }
        (out_dir / f"tree-shard-{s_id}.json").write_text(
            json.dumps(meta, indent=1) + "\n", encoding="utf-8"
        )

    tree_mode = {
        "tree_batch": True,
        "target_toolchain": target_tc,
        "selected_libraries": selected_libs,
        "already_on_evolution": sorted(already_done),
        "skipped_upstream_updated": sorted(skipped_upstream_updated),
        "total_modules": len(all_mods),
        "wanted_modules": len(wanted_mods),
        "total_lines": sum(weight.values()),
        "active_shards": active_shards,
    }
    (out_dir / "tree-mode.json").write_text(json.dumps(tree_mode, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "selected_libraries": len(selected_libs),
                "already_on_evolution": len(already_done),
                "skipped_upstream_updated": sorted(skipped_upstream_updated),
                "modules": len(all_mods),
                "wanted_modules": len(wanted_mods),
                "lines": sum(weight.values()),
                "shards": len(active_shards),
                "duplication": shard_plan.get("duplication"),
                "max_shard_lines": shard_plan.get("max_shard_lines"),
            }
        )
    )
    return 0


def cmd_shard_setup(a: argparse.Namespace) -> int:
    meta = json.loads(Path(a.shard_meta).read_text(encoding="utf-8"))
    out = Path(a.out_dir).resolve()
    out.mkdir(parents=True, exist_ok=True)

    targets: list[str] = meta["targets"]
    build: list[str] = meta["build"]
    (out / "targets.txt").write_text("\n".join(targets) + ("\n" if targets else ""), encoding="utf-8")
    (out / "build.txt").write_text("\n".join(build) + ("\n" if build else ""), encoding="utf-8")
    (out / "own.txt").write_text("\n".join(build) + ("\n" if build else ""), encoding="utf-8")

    build_libs: list[str] = meta["build_libraries"]
    target_libs: list[str] = meta["target_libraries"]
    (out / "roots.txt").write_text(
        ",".join(f"Tengoku/{pascal(lib)}" for lib in build_libs) + "\n",
        encoding="utf-8",
    )

    main_sparse = ["/lean-toolchain", "/schemas/"]
    for lib in build_libs:
        ns = pascal(lib)
        main_sparse.append(f"/Tengoku/{ns}/")
    for lib in target_libs:
        main_sparse.append(f"/data/intake/{lib}/manifest.jsonl")
    (out / "main-sparse.txt").write_text("\n".join(sorted(set(main_sparse))) + "\n", encoding="utf-8")

    emissary_sparse = ["/scripts/", "/gate2/", "/sources.json"]
    target_submods_by_lib: dict[str, list[str]] = meta["target_submods_by_lib"]
    build_submods_by_lib: dict[str, list[str]] = meta["build_submods_by_lib"]

    total_target_submods = sum(len(v) for v in target_submods_by_lib.values())
    for lib in target_libs:
        emissary_sparse.append(f"/data/exports/{lib}/setup.ci.json")
        if total_target_submods <= 3500:
            for sub in target_submods_by_lib.get(lib, []):
                for variant in {sub, sub.replace("\u00ab", "").replace("\u00bb", "")}:
                    emissary_sparse.append(f"/data/exports/{lib}/{variant}.ndjson")
                    emissary_sparse.append(f"/data/exports/{lib}/{variant}.names.json")
    (out / "emissary-sparse.txt").write_text(
        "\n".join(dict.fromkeys(emissary_sparse)) + "\n", encoding="utf-8"
    )

    fetch_dirs = out / "fetch-lists"
    fetch_dirs.mkdir(parents=True, exist_ok=True)
    tsv_lines: list[str] = []
    for lib in target_libs:
        t_subs = target_submods_by_lib.get(lib, [])
        b_subs = build_submods_by_lib.get(lib, t_subs)
        tf = fetch_dirs / f"{lib}.targets.txt"
        bf = fetch_dirs / f"{lib}.build.txt"
        tf.write_text("\n".join(t_subs) + "\n", encoding="utf-8")
        bf.write_text("\n".join(b_subs) + "\n", encoding="utf-8")
        tsv_lines.append(f"{lib}\t{tf}\t{bf}")
    (out / "fetch-exports.tsv").write_text("\n".join(tsv_lines) + ("\n" if tsv_lines else ""), encoding="utf-8")
    print(f"shard {meta['shard']}: {len(targets)} targets across {len(target_libs)} libraries ({len(build)} build modules)")
    return 0


def cmd_stage_shard(a: argparse.Namespace) -> int:
    main_tree = Path(a.main_tree).resolve()
    evo_tree = Path(a.evo_tree).resolve()
    emissary_dir = Path(a.emissary).resolve()
    meta = json.loads(Path(a.shard_meta).read_text(encoding="utf-8"))
    exports_out = Path(a.exports_out).resolve()
    exports_out.mkdir(parents=True, exist_ok=True)
    manifest_out = Path(a.manifest_out).resolve()
    manifest_out.parent.mkdir(parents=True, exist_ok=True)

    moves: dict[str, list[str]] = {}
    if a.moves and Path(a.moves).is_file():
        moves_doc = json.loads(Path(a.moves).read_text(encoding="utf-8"))
        if isinstance(moves_doc.get("moves"), dict):
            moves = {str(k): list(v) for k, v in moves_doc["moves"].items() if isinstance(v, list)}

    seed_mods = index_seed_modules(evo_tree)

    staged_files = 0
    for mod in meta["build"]:
        rel = mod_to_rel_lean(mod)
        src = main_tree / rel
        if not src.is_file():
            raise SystemExit(f"in_tree_bump stage-shard: missing source {src} for {mod}")
        raw_txt = src.read_text(encoding="utf-8")
        clean_txt = isnad_tag.canonical_text(raw_txt)
        remapped_txt = remap_header_imports_for_seed(clean_txt, seed_mods, moves)
        dst = evo_tree / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(remapped_txt, encoding="utf-8")
        staged_files += 1

        # Apply optional verified zero-trust dead-drop patches (`<dead_drop_dir>/patches/<bump_id>/<lib>.patch`)
    patched_libs: list[str] = []
    if a.dead_drop_dir and a.bump_id and BUMP_ID_RE.fullmatch(a.bump_id):
        patch_root = Path(a.dead_drop_dir).resolve() / "patches" / a.bump_id
        if patch_root.is_dir():
            for lib in meta["build_libraries"]:
                pfile = patch_root / f"{lib}.patch"
                if pfile.is_file():
                    applied_n = _apply_dead_drop_patch_to_in_tree_lib(pfile.read_bytes(), evo_tree, lib)
                    if applied_n > 0:
                        patched_libs.append(lib)

    # Scope any legacy global notations across staged shard modules before Round 1 build
    scoped_notation_files = _scope_unscoped_notations_in_shard(
        evo_tree, list(meta["build"]), list(meta["build_libraries"])
    )

    # Link exports under `exports_out/Tengoku.<Ns>.<SubMod>.{ndjson,names.json}` and write `manifest_out`
    target_set = set(meta["targets"])
    target_plain_map = {m.replace("\u00ab", "").replace("\u00bb", ""): m for m in target_set}
    manifest_rows: list[str] = []
    linked_exports = 0

    for lib in meta["target_libraries"]:
        ns = pascal(lib)
        mf = main_tree / "data" / "intake" / lib / "manifest.jsonl"
        if mf.is_file():
            for ln in mf.read_text(encoding="utf-8", errors="replace").splitlines():
                if not ln.strip():
                    continue
                row = json.loads(ln)
                rmod = str(row.get("module") or "")
                canonical_mod = (
                    rmod
                    if rmod in target_set
                    else target_plain_map.get(rmod.replace("\u00ab", "").replace("\u00bb", ""), "")
                )
                if canonical_mod:
                    row["module"] = canonical_mod
                    row.setdefault("base_name", row["name"])
                    row.setdefault("base_statement", row["statement"])
                    manifest_rows.append(json.dumps(row, ensure_ascii=False))

        exp_dir = emissary_dir / "data" / "exports" / lib
        for sub in meta["target_submods_by_lib"].get(lib, []):
            full_mod = f"Tengoku.{ns}.{sub}"
            plain_full = full_mod.replace("\u00ab", "").replace("\u00bb", "")
            plain_sub = sub.replace("\u00ab", "").replace("\u00bb", "")
            for ext in (".ndjson", ".names.json"):
                src_exp = next(
                    (
                        exp_dir / f"{cand}{ext}"
                        for cand in (sub, plain_sub)
                        if (exp_dir / f"{cand}{ext}").is_file()
                    ),
                    None,
                )
                if src_exp is not None:
                    for dst_stem in {full_mod, plain_full}:
                        dst_exp = exports_out / f"{dst_stem}{ext}"
                        if not dst_exp.exists():
                            try:
                                os.link(src_exp, dst_exp)
                            except OSError:
                                shutil.copyfile(src_exp, dst_exp)
                    linked_exports += 1
        if exp_dir.is_dir() and exp_dir.resolve() != exports_out.resolve():
            shutil.rmtree(exp_dir, ignore_errors=True)

    manifest_out.write_text(
        "\n".join(manifest_rows) + ("\n" if manifest_rows else ""), encoding="utf-8"
    )
    print(
        json.dumps(
            {
                "staged_modules": staged_files,
                "target_manifest_theorems": len(manifest_rows),
                "linked_export_files": linked_exports,
                "patched_libraries": patched_libs,
                "scoped_notation_files": scoped_notation_files,
            }
        )
    )
    return 0


def cmd_repair_glue(a: argparse.Namespace) -> int:
    evo_tree = Path(a.evo_tree).resolve()
    log_path = Path(a.log)
    if not log_path.is_file():
        print(json.dumps({"repaired_lines": 0, "repaired_files": 0, "qualified_homonyms": 0}))
        return 0
    allowed_rels: set[str] | None = None
    if a.modules and Path(a.modules).is_file():
        allowed_rels = {
            mod_to_rel_lean(m.strip()).as_posix()
            for m in Path(a.modules).read_text(encoding="utf-8").splitlines()
            if m.strip()
        }

    already_decl_re = re.compile(r"`([^`]+)` has already been declared")
    homonym_decl_re = re.compile(
        r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec|public|scoped|local)[ \t]+)*"
        r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\b"
    )
    dotted_ident_re = re.compile(
        r"(?:\u00ab[^\u00bb]+\u00bb|[A-Za-z_\u03b1-\u03c9\u0391-\u03a9][\w']*)"
        r"(?:\.(?:\u00ab[^\u00bb]+\u00bb|[A-Za-z_\u03b1-\u03c9\u0391-\u03a9][\w']*))*"
    )

    bad_lines_by_file: dict[Path, set[int]] = defaultdict(set)
    homonyms_by_file: dict[Path, list[tuple[int, int, str]]] = defaultdict(list)
    for ln in log_path.read_text(encoding="utf-8", errors="replace").splitlines():
        m = ERROR_AT_RE.match(ln)
        if not m:
            continue
        rel_str, line_s, col_s, msg_s = m.group(1), m.group(2), m.group(3), m.group(4)
        if ".." in Path(rel_str).parts:
            continue
        cand = (evo_tree / rel_str).resolve()
        if not cand.is_relative_to(evo_tree) or not cand.is_file():
            continue
        rel_norm = cand.relative_to(evo_tree).as_posix()
        if allowed_rels is not None and rel_norm not in allowed_rels:
            continue
        lno = int(line_s)
        bad_lines_by_file[cand].add(lno)
        md = already_decl_re.search(msg_s)
        if md:
            homonyms_by_file[cand].append((lno, int(col_s), md.group(1)))

    repaired_lines = 0
    repaired_files = 0
    qualified_homonyms = 0
    qualified_map: dict[tuple[str, str], str] = {}
    for fpath in sorted(set(bad_lines_by_file) | set(homonyms_by_file)):
        lines = fpath.read_text(encoding="utf-8", errors="replace").split("\n")
        changed = False
        rel_parts = fpath.relative_to(evo_tree).parts
        ns = rel_parts[1] if len(rel_parts) >= 3 and rel_parts[0] == "Tengoku" else ""
        mod_plain = rel_lean_to_mod(fpath.relative_to(evo_tree)).replace("\u00ab", "").replace("\u00bb", "")
        homonym_done_lines: set[int] = set()
        if ns and fpath in homonyms_by_file:
            for lno, col, full_name in sorted(set(homonyms_by_file[fpath]), reverse=True):
                if (
                    lno < 1
                    or lno > len(lines)
                    or full_name.startswith((f"Tengoku.{ns}.", "_"))
                ):
                    continue
                raw_line = lines[lno - 1]
                if not homonym_decl_re.match(raw_line) or col < 0 or col >= len(raw_line):
                    continue
                mid = dotted_ident_re.match(raw_line[col:])
                if not mid:
                    continue
                written = mid.group(0)
                pw = written.replace("\u00ab", "").replace("\u00bb", "")
                if pw.startswith("_root_."):
                    pw = pw[len("_root_.") :]
                pf = full_name.replace("\u00ab", "").replace("\u00bb", "")
                if pw == pf or pf.endswith("." + pw):
                    qual_name = f"Tengoku.{ns}.{full_name}"
                    lines[lno - 1] = raw_line[:col] + f"_root_.{qual_name}" + raw_line[col + len(written) :]
                    # Also redirect downstream in-file references below `lno` so proofs and signatures in the same file
                    # refer to this qualified declaration rather than Mathlib's newly added homonym (including receiver
                    # dot-notation `G.IsBridge e` -> `(_root_.Tengoku.<Ns>.Graph.IsBridge G) e` and projection aliases).
                    full_ref_re = re.compile(rf"(?<![.\w'«])(?:_root_\.)?{re.escape(full_name)}(?![\w'»])")
                    prefix_ns, short_n = full_name.rsplit(".", 1) if "." in full_name else ("", "")
                    short_ref_re = (
                        re.compile(rf"(?<![.\w'«]){re.escape(short_n)}(?![\w'»])(?![ \t]*:=)")
                        if len(short_n) >= 6
                        else None
                    )
                    dot_recv_re = (
                        re.compile(rf"(?<![.\w'«])([A-Za-z_\u03b1-\u03c9\u0391-\u03a9][\w']*)\.{re.escape(short_n)}(?![\w'»])")
                        if len(short_n) >= 6
                        else None
                    )
                    decl_head_re = re.compile(
                        r"^([ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec|public|scoped|local)[ \t]+)*"
                        r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)[ \t]+)"
                        r"((?:\u00ab[^\u00bb]+\u00bb|[A-Za-z_\u03b1-\u03c9\u0391-\u03a9][\w']*)"
                        r"(?:\.(?:\u00ab[^\u00bb]+\u00bb|[A-Za-z_\u03b1-\u03c9\u0391-\u03a9][\w']*))*)"
                    )
                    proj_decls: list[tuple[int, str, str]] = []
                    code_after = allowlist.code_only("\n".join(lines[lno:])).split("\n")
                    for rel_k, cl_k in enumerate(code_after):
                        abs_k = lno + rel_k
                        if not cl_k.strip():
                            continue
                        orig_ln_k = lines[abs_k]
                        protected_end = 0
                        if homonym_decl_re.match(orig_ln_k):
                            mh = decl_head_re.match(orig_ln_k)
                            if not mh:
                                continue
                            protected_end = mh.end(2)
                            dname = mh.group(2)
                            if short_n and dname.startswith(short_n + "."):
                                sub_f = dname[len(short_n) + 1 :]
                                if sub_f and "." not in sub_f:
                                    proj_decls.append((abs_k + 1, sub_f, dname))
                            elif full_name and dname.startswith(full_name + "."):
                                sub_f = dname[len(full_name) + 1 :]
                                if sub_f and "." not in sub_f:
                                    proj_decls.append((abs_k + 1, sub_f, dname))
                        head_keep = orig_ln_k[:protected_end]
                        tail_orig = orig_ln_k[protected_end:]
                        tail_code = cl_k[protected_end:]
                        if not tail_code.strip():
                            continue
                        code_part, sep_c, cmt_part = tail_orig.partition("--")
                        new_cp = code_part
                        if full_ref_re.search(tail_code):
                            new_cp = full_ref_re.sub(f"_root_.{qual_name}", new_cp)
                        if dot_recv_re is not None and dot_recv_re.search(tail_code):
                            def _repl_recv(m_r: re.Match[str], pns: str = prefix_ns, qn: str = qual_name) -> str:
                                recv = m_r.group(1)
                                if recv in ("_root_", pns, pns.rsplit(".", 1)[-1]):
                                    return m_r.group(0)
                                return f"(_root_.{qn} {recv})"
                            new_cp = dot_recv_re.sub(_repl_recv, new_cp)
                        if short_ref_re is not None and short_ref_re.search(tail_code):
                            new_cp = short_ref_re.sub(f"_root_.{qual_name}", new_cp)
                        if new_cp != code_part:
                            lines[abs_k] = head_keep + new_cp + sep_c + cmt_part
                    if proj_decls:
                        segs = records.segments(lines)
                        alias_inserts: list[tuple[int, str]] = []
                        for decl_lno1, sub_f, dname in proj_decls:
                            seg_end = next((e for s, e in segs if s <= decl_lno1 <= e), decl_lno1)
                            while seg_end > decl_lno1 and not lines[seg_end - 1].strip():
                                seg_end -= 1
                            alias_ln = f"alias _root_.{qual_name}.{sub_f} := {dname} -- tengoku-homonym-alias"
                            alias_inserts.append((seg_end, alias_ln))
                        for ins_after1, alias_ln in sorted(alias_inserts, key=lambda x: -x[0]):
                            if ins_after1 >= len(lines) or lines[ins_after1].strip() != alias_ln:
                                lines[ins_after1:ins_after1] = [alias_ln]
                    qualified_map[(mod_plain, full_name)] = qual_name
                    homonym_done_lines.add(lno)
                    qualified_homonyms += 1
                    changed = True
        for lno in sorted(bad_lines_by_file.get(fpath, ())):
            if lno in homonym_done_lines or lno < 1 or lno > len(lines):
                continue
            raw_line = lines[lno - 1]
            if raw_line.lstrip().startswith("--"):
                continue
            if SAFE_GLUE_LINE_RE.match(raw_line) and not DECL_GUARD_RE.search(raw_line):
                lines[lno - 1] = f"-- tengoku-evo-glue-repair: {raw_line}"
                repaired_lines += 1
                changed = True
        if changed:
            fpath.write_text("\n".join(lines), encoding="utf-8")
            repaired_files += 1

    mf_arg = getattr(a, "in_tree_manifest", "") or ""
    if qualified_map and mf_arg and Path(mf_arg).is_file():
        mf_p = Path(mf_arg)
        out_mf: list[str] = []
        mf_changed = False
        for ln in mf_p.read_text(encoding="utf-8", errors="replace").splitlines():
            if not ln.strip():
                continue
            rec = json.loads(ln)
            rmod_p = str(rec.get("module") or "").replace("\u00ab", "").replace("\u00bb", "")
            rname = str(rec.get("name") or "")
            qnew = qualified_map.get((rmod_p, rname))
            if qnew:
                rec.setdefault("base_name", rname)
                rec.setdefault("base_statement", rec.get("statement", ""))
                rec["name"] = qnew
                mf_changed = True
            out_mf.append(json.dumps(rec, ensure_ascii=False))
        if mf_changed:
            mf_p.write_text("\n".join(out_mf) + ("\n" if out_mf else ""), encoding="utf-8")

    print(
        json.dumps(
            {
                "repaired_lines": repaired_lines,
                "repaired_files": repaired_files,
                "qualified_homonyms": qualified_homonyms,
            }
        )
    )
    return 0


def cmd_qualify_roots(a: argparse.Namespace) -> int:
    """Qualify any 1-component root-namespace declarations (`root_lines.atomic`) into `Tengoku.<Ns>.*`
    via `roots_tree.qualify_files` in memory before Gate 2 runs, updating both `evo_tree` `.lean` files
    and `in-tree-manifest.jsonl` (while preserving `base_name` and `base_statement`)."""
    evo_tree = Path(a.evo_tree).resolve()
    meta = json.loads(Path(a.shard_meta).read_text(encoding="utf-8"))
    manifest_path = Path(a.in_tree_manifest).resolve()
    out_modules = Path(a.out_modules).resolve()
    out_modules.parent.mkdir(parents=True, exist_ok=True)

    lean_out = evo_tree / ".lake" / "build" / "lib" / "lean"
    reports: dict[str, str] = {}
    for lib in meta["build_libraries"]:
        ns = pascal(lib)
        ns_dir = lean_out / "Tengoku" / ns
        if not ns_dir.is_dir():
            continue
        roots: set[str] = set()
        for rf in sorted(ns_dir.rglob("*.olean.ranges.json")):
            if rf.is_symlink():
                continue
            try:
                rows = json.loads(rf.read_text(encoding="utf-8", errors="replace"))
            except ValueError:
                continue
            if isinstance(rows, list):
                for row in rows:
                    if isinstance(row, list) and len(row) == 3 and root_lines.atomic(row[0]):
                        roots.add(str(row[0]))
        if roots:
            reports[ns] = "".join(f"root: {n}\n" for n in sorted(roots))

    if not reports:
        out_modules.write_text("", encoding="utf-8")
        print(json.dumps({"libraries_with_roots": 0, "edited_modules": 0, "manifest_records": 0}))
        return 0

    files: dict[str, str] = {}
    rel_to_mod: dict[str, str] = {}
    for mod in meta["build"]:
        rel = mod_to_rel_lean(mod)
        fpath = evo_tree / rel
        if fpath.is_file():
            rel_posix = rel.as_posix()
            files[rel_posix] = fpath.read_text(encoding="utf-8")
            rel_to_mod[rel_posix] = mod

    rows_by_lib: dict[str, list[str]] = defaultdict(list)
    lib_order: list[str] = []
    seen_libs: set[str] = set()
    if manifest_path.is_file():
        for ln in manifest_path.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            rec = json.loads(ln)
            lib = str(rec.get("library") or "")
            if lib not in seen_libs:
                seen_libs.add(lib)
                lib_order.append(lib)
            rows_by_lib[lib].append(ln)
    for lib, lines_ in rows_by_lib.items():
        files[f"data/intake/{lib}/manifest.jsonl"] = "\n".join(lines_) + "\n"

    changed, done = roots_tree.qualify_files(files, reports)
    edited_mods: list[str] = []
    manifest_changed_count = 0
    for rel_posix, new_txt in sorted(changed.items()):
        if rel_posix.startswith("Tengoku/") and rel_posix.endswith(".lean"):
            # Place `roots_tree.qualify`'s inline `namespace ... end ... open ... ` header on its own line
            # before rebuilding (`qroots`) so `records.Module` never sees `namespace` on a declaration's first line.
            new_txt = re.sub(
                r"^(namespace Tengoku\.[A-Za-z0-9_]+ end Tengoku\.[A-Za-z0-9_]+ open Tengoku\.[A-Za-z0-9_]+)[ \t]+(?=\S)",
                r"\1\n",
                new_txt,
                count=1,
                flags=re.MULTILINE,
            )
            (evo_tree / rel_posix).write_text(new_txt, encoding="utf-8")
            if rel_posix in rel_to_mod:
                edited_mods.append(rel_to_mod[rel_posix])

    if any(p.startswith("data/intake/") for p in changed):
        rebuilt_manifest: list[str] = []
        for lib in lib_order:
            mrel = f"data/intake/{lib}/manifest.jsonl"
            mtxt = changed.get(mrel, files.get(mrel, ""))
            for ln in mtxt.splitlines():
                if ln.strip():
                    rebuilt_manifest.append(ln)
        manifest_path.write_text(
            "\n".join(rebuilt_manifest) + ("\n" if rebuilt_manifest else ""),
            encoding="utf-8",
        )
        manifest_changed_count = sum(int(v.get("manifest_records") or 0) for v in done.values())

    out_modules.write_text(
        "\n".join(sorted(set(edited_mods))) + ("\n" if edited_mods else ""),
        encoding="utf-8",
    )
    print(
        json.dumps(
            {
                "libraries_with_roots": len(reports),
                "edited_modules": len(set(edited_mods)),
                "manifest_records": manifest_changed_count,
            }
        )
    )
    return 0


def cmd_keep_input(a: argparse.Namespace) -> int:
    """Write `bundle-keep.json` for `BundleKeep.lean` inside `evo_tree` (`imports` uses `Tengoku`, not `Mathlib`,
    and `libs` restricts to this shard's `build` modules without enumerating `Tengoku.Seed.*`)."""
    evo_tree = Path(a.evo_tree).resolve()
    meta = json.loads(Path(a.shard_meta).read_text(encoding="utf-8"))
    passed: dict[str, list[str]] = (
        json.loads(Path(a.passed).read_text(encoding="utf-8"))
        if Path(a.passed).is_file()
        else {}
    )
    build_mods: list[str] = list(meta["build"])
    own = set(build_mods)
    plain_to_own = {m.replace("\u00ab", "").replace("\u00bb", ""): m for m in own}

    imports_map: dict[str, list[str]] = {}
    for m in build_mods:
        fpath = evo_tree / mod_to_rel_lean(m)
        deps: list[str] = []
        if fpath.is_file():
            for d in tb.header_imports(fpath.read_text(encoding="utf-8", errors="replace")):
                cd = d if d in own else plain_to_own.get(d.replace("\u00ab", "").replace("\u00bb", ""), "")
                if cd:
                    deps.append(cd)
        imports_map[m] = deps

    dropped: set[str] = set()
    for raw_d in (a.drop or "").split(","):
        s = raw_d.strip()
        if not s:
            continue
        cd = s if s in own else plain_to_own.get(s.replace("\u00ab", "").replace("\u00bb", ""), "")
        if cd:
            dropped.add(cd)
    grew = True
    while grew:
        grew = False
        for m, ds in imports_map.items():
            if m not in dropped and any(d in dropped for d in ds):
                dropped.add(m)
                grew = True

    filtered_passed = {
        m: ns
        for m, ns in passed.items()
        if m not in dropped and plain_to_own.get(m.replace("\u00ab", "").replace("\u00bb", ""), m) not in dropped
    }
    imports = ["Tengoku", *sorted(filtered_passed)]
    names = [n for m in sorted(filtered_passed) for n in filtered_passed[m]]
    out_p = Path(a.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps({"imports": imports, "names": names, "libs": build_mods}), encoding="utf-8")
    print(f"{len(names)} passed names in {len(filtered_passed)} modules; {len(build_mods)} shard build modules")
    return 0


def _parse_axioms_bad_modules(axioms_log: Path) -> set[str]:
    """Extract failing modules from `ModuleAxioms.lean` output."""
    if not axioms_log.is_file():
        return set()
    bad: set[str] = set()
    for ln in axioms_log.read_text(encoding="utf-8", errors="replace").splitlines():
        # ModuleAxioms.lean prints lines like: `FAIL Tengoku.Foo.Bar: decl uses [sorryAx]` or `error: Tengoku.Foo.Bar ...`
        m = re.match(r"^(?:FAIL|BAD|error:)\s+(Tengoku\.[A-Za-z0-9_.\u00ab\u00bb]+)", ln.strip())
        if m:
            bad.add(m.group(1).rstrip(":"))
    return bad


_NS_SCOPE_TOK_RE = re.compile(
    r"(?<![\w.'])(?:(namespace)\s+([\w.\u00ab\u00bb']+)|(section)(?:\s+([\w.\u00ab\u00bb']+))?|"
    r"(mutual)\b|(end)(?:\s+([\w.\u00ab\u00bb']+))?)(?!\s+in\b)"
)
_BORN_THM_RE = re.compile(
    r"^(?:@\[[^\]\n]*\][ \t]*)*(?:protected[ \t]+)?(?:theorem|lemma)[ \t]+(\S+)", re.M
)
_BORN_NAME_PART_RE = re.compile(r"\u00ab[^\u00bb]*\u00bb|[^.\u00ab\u00bb]+")
_BORN_TAG_RE = re.compile(
    r"^@isnad1 id=[a-z0-9]{1,8}\.\d+h\d+v\.s\d+\.[0-9a-f]{12} "
    r"from=translated src=(?:-|[0-9a-f]{12}) shape=[0-9a-f]{8} vocab=[0-9a-f]{8}$"
)


def _born_left_out(name: str) -> bool:
    parts = [c.strip("\u00ab\u00bb") for c in _BORN_NAME_PART_RE.findall(name)]
    if parts[:1] == ["_root_"]:
        parts = parts[1:]
    return (
        not parts
        or any(c.startswith("_") for c in parts)
        or parts[-1] == "injEq"
        or parts[-1].startswith(("eq_", "proof_", "match_", "sizeOf_"))
    )


def _born_tagged_error(tagged_txt: str, canonical_txt: str, require_tags: bool = True) -> str:
    """Validate `tagged_txt` against Tengoku's `born_tagged.py` (`TENGOKU_ISNAD_REQUIRED=1`, `from=translated`)
    and `isnad_tag.equivalent` rules. Returns `""` when valid or a concise failure reason."""
    if not isnad_tag.equivalent(canonical_txt, tagged_txt):
        return "tagged text is not equivalent to canonical text"
    tags = 0
    for kind, a, b in isnad_tag.scan(tagged_txt):
        if kind != "doc":
            continue
        body = tagged_txt[a + 3 : b - 2]
        lines = body.split("\n")
        tag_idxs = [i for i, ln in enumerate(lines) if "@isnad" in ln]
        if not tag_idxs:
            continue
        if len(tag_idxs) > 1:
            return "multiple @isnad lines in one docstring"
        nonblank = [i for i, ln in enumerate(lines) if ln.strip()]
        if not nonblank or tag_idxs[0] != nonblank[-1]:
            return "@isnad tag is not the last non-blank line of its docstring"
        tline = lines[tag_idxs[0]].strip()
        if not _BORN_TAG_RE.fullmatch(tline):
            return f"malformed or non-translated @isnad1 tag: {tline[:60]}"
        tags += 1
    if require_tags:
        code = allowlist.code_only(tagged_txt)
        if tags == 0 and any(not _born_left_out(m.group(1)) for m in _BORN_THM_RE.finditer(code)):
            return "declares taggable theorems and carries no @isnad1 tag"
    return ""


def _insert_open_scoped_after_imports(text: str, scopes: list[str]) -> str:
    if not scopes:
        return text
    code_lines = allowlist.code_only(text).split("\n")
    lines = text.split("\n")
    insert_at = 0
    for idx, cl in enumerate(code_lines):
        if IMPORT_LINE_RE.match(cl) or MODULE_LINE_RE.match(cl):
            insert_at = idx + 1
    existing: set[str] = set()
    for cl in code_lines[insert_at:]:
        s = cl.strip()
        if not s:
            continue
        if s.startswith("open scoped ") and not s.endswith(" in"):
            existing.update(s[len("open scoped ") :].split())
            continue
        if s.startswith(("open ", "universe ", "set_option ")) and not s.endswith(" in"):
            continue
        break
    add_lines = [f"open scoped {sc}" for sc in scopes if sc not in existing]
    if not add_lines:
        return text
    lines[insert_at:insert_at] = add_lines
    return "\n".join(lines)


def _scope_module_notations_via_subns(text: str, ns: str) -> tuple[str, list[str]]:
    """Wrap any remaining unscoped global `notation`/`infix`/`prefix`/`postfix` commands in
    `namespace TengokuScope_<Ns> ... scoped <cmd> ... end TengokuScope_<Ns> / open scoped <FullScope>`,
    re-opening `<FullScope>` after any enclosing `section` closes so downstream file commands still see it."""
    code = allowlist.code_only(text)
    matches = list(allowlist._NOTATION_KW.finditer(code))
    unscoped_offsets: list[int] = []
    for m in matches:
        start = max(0, m.start() - 160)
        if not allowlist._SCOPED_BEFORE.search(code[start : m.start()]):
            unscoped_offsets.append(m.start())
    if not unscoped_offsets:
        return text, []

    lines = text.split("\n")
    code_lines = code.split("\n")
    # Precompute active namespace stack and active section IDs at start of each 0-based line
    ns_before_line: list[list[str]] = []
    secs_before_line: list[list[int]] = []
    sec_end_line: dict[int, int] = {}
    next_sec_id = 0
    stack: list[tuple[str, list[str], int]] = []
    for line_idx, cl in enumerate(code_lines):
        ns_before_line.append([seg for kind, frame, _ in stack if kind == "ns" for seg in frame])
        secs_before_line.append([sid for kind, _, sid in stack if kind == "sec"])
        for tm in _NS_SCOPE_TOK_RE.finditer(cl):
            if tm.group(1):  # namespace X
                stack.append(("ns", tm.group(2).split("."), -1))
            elif tm.group(3):  # section
                stack.append(("sec", [], next_sec_id))
                next_sec_id += 1
            elif tm.group(5):  # mutual
                stack.append(("mut", [], -1))
            elif tm.group(6):  # end
                if stack:
                    popped_kind, _, popped_sid = stack.pop()
                    if popped_kind == "sec" and popped_sid >= 0:
                        sec_end_line[popped_sid] = line_idx

    # Map character offsets in `code` to `(0_based_line, col)`
    line_starts: list[int] = []
    acc = 0
    for cl in code_lines:
        line_starts.append(acc)
        acc += len(cl) + 1

    import bisect

    by_line: dict[int, list[int]] = defaultdict(list)
    for off in unscoped_offsets:
        lidx = bisect.bisect_right(line_starts, off) - 1
        col = off - line_starts[lidx]
        by_line[lidx].append(col)

    sub_ns = f"TengokuScope_{ns}"
    scopes_created: list[str] = []

    # Group lines into non-overlapping command spans `[start_l, end_l]` and edit bottom-up
    spans: list[tuple[int, int, int, list[int]]] = []
    used_lines: set[int] = set()
    for lidx in sorted(by_line):
        if lidx in used_lines:
            continue
        start_l = lidx
        in_doc = False
        while start_l > 0:
            prev_s = lines[start_l - 1].strip()
            prev_c = code_lines[start_l - 1].strip()
            if in_doc:
                start_l -= 1
                if prev_s.startswith("/--"):
                    in_doc = False
                continue
            if prev_s.endswith("-/"):
                # Check if this closes a `/--` docstring (not `/-!`)
                j = start_l - 1
                while j >= 0 and "/-" not in lines[j]:
                    j -= 1
                if j >= 0 and lines[j].lstrip().startswith("/--") and not lines[j].lstrip().startswith("/--/"):
                    start_l = j
                    continue
                break
            if prev_c.startswith("@[") or re.search(r"\bin\s*$", prev_c):
                start_l -= 1
                continue
            break
        end_l = lidx
        while end_l + 1 < len(lines) and "=>" not in "\n".join(code_lines[lidx : end_l + 1]):
            if not lines[end_l + 1].strip():
                break
            end_l += 1
        for k in range(start_l, end_l + 1):
            used_lines.add(k)
        spans.append((start_l, end_l, lidx, sorted(by_line[lidx], reverse=True)))

    post_sec_reopens: dict[int, list[str]] = defaultdict(list)
    span_by_start: dict[int, tuple[int, int, list[int], str]] = {}
    for start_l, end_l, kw_l, cols_desc in sorted(spans):
        active_ns = ns_before_line[start_l]
        full_scope = ".".join([*active_ns, sub_ns]) if active_ns else sub_ns
        if full_scope not in scopes_created:
            scopes_created.append(full_scope)
        span_by_start[start_l] = (end_l, kw_l, cols_desc, full_scope)
        for sid in secs_before_line[start_l]:
            end_sec_l = sec_end_line.get(sid)
            if end_sec_l is not None and end_sec_l > end_l:
                relist = post_sec_reopens[end_sec_l]
                if full_scope not in relist:
                    relist.append(full_scope)

    # Apply edits bottom-up so 0-based line indices above each edit point never shift
    events: list[tuple[int, int, Any]] = []
    for end_sec_l, scs in post_sec_reopens.items():
        events.append((end_sec_l, 1, ("reopen", scs)))
    for start_l, (end_l, kw_l, cols_desc, full_scope) in span_by_start.items():
        events.append((start_l, 0, ("span", start_l, end_l, kw_l, cols_desc, full_scope)))

    for ev_line, _, payload in sorted(events, key=lambda x: (-x[0], -x[1])):
        if payload[0] == "reopen":
            _, scs = payload
            ins_at = ev_line + 1
            lines[ins_at:ins_at] = [f"open scoped {sc}" for sc in scs]
        else:
            _, start_l, end_l, kw_l, cols_desc, full_scope = payload
            ln_edit = lines[kw_l]
            for col in cols_desc:
                ln_edit = ln_edit[:col] + "scoped " + ln_edit[col:]
            lines[kw_l] = ln_edit
            lines[end_l + 1 : end_l + 1] = [f"end {sub_ns}", f"open scoped {full_scope}"]
            lines[start_l:start_l] = [f"namespace {sub_ns}"]

    return "\n".join(lines), scopes_created


def _scope_unscoped_notations_in_shard(
    evo_tree: Path, build_mods: list[str], build_libs: list[str]
) -> int:
    """Ensure every staged module in `evo_tree` passes `allowlist.unscoped_violations` before Round 1 build
    via dedicated `TengokuScope_<Ns>` child scopes + transitive intra-library `open scoped` imports.

    Unlike `scope_bundle.scope_dir` (which turns root-namespace notations into `local notation` and pastes
    them at the top of importers before `open Tengoku.<Ns>`, failing Lean v4.38 quotation precheck on
    `DirectedTopologyLean4`), `TengokuScope_<Ns>` scopes each notation in place where its surrounding `open`s
    are already active and activates it via `open scoped` in intra-library importers."""
    _ = build_libs
    build_set = set(build_mods)
    plain_to_mod = {m.replace("\u00ab", "").replace("\u00bb", ""): m for m in build_set}
    scopes_by_mod: dict[str, list[str]] = {}
    edited_files = 0

    for mod in build_mods:
        parts = unquote_mod_parts(mod)
        if len(parts) < 3 or parts[0] != "Tengoku":
            continue
        fp = evo_tree / mod_to_rel_lean(mod)
        if not fp.is_file():
            continue
        txt = fp.read_text(encoding="utf-8", errors="replace")
        if not allowlist.unscoped_matches(txt, macro=False):
            continue
        new_txt, scopes = _scope_module_notations_via_subns(txt, parts[1])
        if scopes and new_txt != txt:
            fp.write_text(new_txt, encoding="utf-8")
            scopes_by_mod[mod] = scopes
            edited_files += 1

    if not scopes_by_mod:
        return edited_files

    # Propagate `open scoped <FullScope>` to intra-library transitive importers in `build_mods`
    importers_of: dict[str, list[str]] = defaultdict(list)
    mod_ns = {m: unquote_mod_parts(m)[1] for m in build_mods if len(unquote_mod_parts(m)) >= 3}
    for mod in build_mods:
        ns_m = mod_ns.get(mod, "")
        if not ns_m:
            continue
        fp = evo_tree / mod_to_rel_lean(mod)
        if not fp.is_file():
            continue
        for raw_d in tb.header_imports(fp.read_text(encoding="utf-8", errors="replace")):
            cd = raw_d if raw_d in build_set else plain_to_mod.get(raw_d.replace("\u00ab", "").replace("\u00bb", ""), "")
            if cd and mod_ns.get(cd) == ns_m:
                importers_of[cd].append(mod)

    needed_scopes_by_importer: dict[str, list[str]] = defaultdict(list)
    for src_mod, sc_list in scopes_by_mod.items():
        visited: set[str] = {src_mod}
        queue = list(importers_of.get(src_mod, ()))
        while queue:
            imp = queue.pop()
            if imp in visited:
                continue
            visited.add(imp)
            cur_list = needed_scopes_by_importer[imp]
            for sc in sc_list:
                if sc not in cur_list:
                    cur_list.append(sc)
            queue.extend(importers_of.get(imp, ()))

    for imp_mod, sc_list in needed_scopes_by_importer.items():
        fp = evo_tree / mod_to_rel_lean(imp_mod)
        if not fp.is_file():
            continue
        old_t = fp.read_text(encoding="utf-8", errors="replace")
        new_t = _insert_open_scoped_after_imports(old_t, sc_list)
        if new_t != old_t:
            fp.write_text(new_t, encoding="utf-8")
            edited_files += 1
    return edited_files


def _lint_tree_lean_text(text: str, allowed_opts: set[str], cmd_keywords: set[str]) -> list[str]:
    errs: list[str] = []
    body: list[str] = []
    lines = text.split("\n")
    code_lines = allowlist.code_only(text).split("\n")
    for idx, ln in enumerate(lines):
        cl = code_lines[idx] if idx < len(code_lines) else ""
        m = IMPORT_LINE_RE.match(cl)
        if m:
            if not TREE_IMPORT_RE.match(m.group(2)):
                errs.append(f"imports {m.group(2)}, which is not the tree")
            body.append("")
        elif MODULE_LINE_RE.match(cl):
            body.append("")
        else:
            body.append(ln)
    joined = "\n".join(body)
    vs = [v for v in allowlist.violations(joined, allowed_opts, cmd_keywords) if not NOTATION_OK_RE.search(v)]
    vs += allowlist.unscoped_violations(joined, macro=False)
    errs.extend(vs[:3])
    return errs


def _extract_statement_from_module(mod_obj: records.Module, start_line: int, end_line: int) -> str:
    text = "\n".join(mod_obj.lines[start_line - 1 : end_line])
    text = re.sub(r"^\s*/--.*?-/\s*", "", text, count=1, flags=re.DOTALL)
    lines_ = text.split("\n")
    while lines_ and (span := records.prefix_span(lines_, 0, len(lines_))):
        del lines_[:span]
    text = "\n".join(lines_)
    he = portfolio.statement_end(text, 0)
    return (text[:he] if he > 0 else text.split(":=")[0]).strip()


def cmd_pack_shard(a: argparse.Namespace) -> int:
    main_tree = Path(a.main_tree).resolve()
    evo_tree = Path(a.evo_tree).resolve()
    meta = json.loads(Path(a.shard_meta).read_text(encoding="utf-8"))
    out_dir = Path(a.out).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    gate2_text = Path(a.gate2_log).read_text(encoding="utf-8", errors="replace") if Path(a.gate2_log).is_file() else ""
    # Fail closed if ANY negative control (`old != new` or `#gate2_defcontrols`) wrongly passed!
    wrong_cross: list[tuple[str, str]] = []
    via_by_name: dict[str, str] = {}
    sorry_names: set[str] = set()
    for m in GATE2_VERDICT_RE.finditer(gate2_text):
        kind, old_n, new_n, via, reason = m.groups()
        if old_n != new_n:
            if kind == "PASS":
                wrong_cross.append((old_n, new_n))
            continue
        if kind == "PASS" and via in ("equal", "entails"):
            via_by_name[new_n] = via
        elif kind == "FAIL" and reason == "uses_sorry":
            sorry_names.add(new_n)
    wrong_defs = DEFCONTROL_BAD_RE.findall(gate2_text)
    if wrong_cross or wrong_defs:
        raise SystemExit(
            f"CRITICAL GATE 2 CONTROL FAILURE: wrong_cross={wrong_cross[:5]} wrong_defs={wrong_defs[:5]}"
        )

    killed = set(json.loads(Path(a.gate2_killed).read_text(encoding="utf-8"))) if Path(a.gate2_killed).is_file() else set()
    keep_drops = {
        ln.strip()
        for ln in (Path(a.keep_drops).read_text(encoding="utf-8").splitlines() if a.keep_drops and Path(a.keep_drops).is_file() else [])
        if ln.strip()
    }
    tb_doc = json.loads(Path(a.tb_report).read_text(encoding="utf-8")) if Path(a.tb_report).is_file() else {"status": {}}
    tb_status: dict[str, dict[str, Any]] = tb_doc.get("status") or {}
    passed_by_mod: dict[str, list[str]] = (
        json.loads(Path(a.passed).read_text(encoding="utf-8"))
        if Path(a.passed).is_file()
        else {}
    )

    # Parse BundleKeep output (`BUNDLE_KEEP [...] BUNDLE_END` and `BUNDLE_GRAPH {...} BUNDLE_END`) if present
    kept_pairs: set[tuple[str, str]] = set()
    keep_graph = None
    keep_tainted = None
    if a.keep_log and Path(a.keep_log).is_file():
        klog = Path(a.keep_log).read_text(encoding="utf-8", errors="replace")
        mk = re.search(r"BUNDLE_KEEP (\[.*?\]) BUNDLE_END", klog)
        if mk:
            for item in json.loads(mk.group(1)):
                if isinstance(item, list) and len(item) == 2:
                    kept_pairs.add((str(item[0]), str(item[1])))
        keep_graph, keep_tainted = keep_closure.parse_graph(klog)

    err_lines_by_rel: dict[str, set[int]] = defaultdict(set)
    codegen_lines_by_rel: dict[str, set[int]] = defaultdict(set)
    err_log_arg = getattr(a, "errors_log", "") or ""
    if err_log_arg and Path(err_log_arg).is_file():
        for ln in Path(err_log_arg).read_text(encoding="utf-8", errors="replace").splitlines():
            me = ERROR_AT_RE.match(ln)
            if me and ".." not in Path(me.group(1)).parts:
                cand_e = (evo_tree / me.group(1)).resolve()
                if cand_e.is_relative_to(evo_tree):
                    rel_e = cand_e.relative_to(evo_tree).as_posix()
                    if "consider marking it as 'noncomputable'" in me.group(4):
                        codegen_lines_by_rel[rel_e].add(int(me.group(2)))
                    else:
                        err_lines_by_rel[rel_e].add(int(me.group(2)))

    allowed_opts = set(json.loads((LINT_DIR / "allowed-options.json").read_text(encoding="utf-8"))["allowed"])
    cmd_keywords = set(json.loads((LINT_DIR / "command-keywords.json").read_text(encoding="utf-8"))["commands"])

    targets: list[str] = list(meta["targets"])
    target_set = set(targets)
    dropped: dict[str, str] = {}
    pruned_mods: list[str] = []
    mod_objs: dict[str, records.Module] = {}
    mod_ranges: dict[str, dict[str, tuple[int, int]]] = {}
    kept_blocks_by_mod: dict[str, set[tuple[int, int]]] = {}
    state_by_mod: dict[str, str] = {}
    keep_whole_mods: set[str] = set()
    raw_keep_ranges: dict[str, set[tuple[int, int]]] = defaultdict(set)
    failed_blocks_by_mod: dict[str, set[tuple[int, int]]] = {}
    tainted_pairs_plain: set[tuple[str, str]] = {
        (tm.replace("\u00ab", "").replace("\u00bb", ""), tc) for (tm, tc) in (keep_tainted or ())
    }
    tainted_mods_plain: set[str] = {tm for (tm, _) in tainted_pairs_plain}

    for mod in targets:
        if mod in killed:
            dropped[mod] = "gate2_unjudged (killed or out of budget)"
            continue
        if mod in keep_drops:
            dropped[mod] = "import clash in BundleKeep"
            continue
        rel = mod_to_rel_lean(mod)
        fpath = evo_tree / rel
        if not fpath.is_file():
            dropped[mod] = "missing staged module file"
            continue
        st_info = tb_status.get(mod) or tb_status.get(mod.replace("\u00ab", "").replace("\u00bb", "")) or {}
        state = st_info.get("state", "missing")
        if state not in ("clean", "errors"):
            dropped[mod] = f"build state: {state}"
            continue

        # Load declaration ranges sidecar written by TolerantBuild.lean
        parts = unquote_mod_parts(mod)
        ranges_path = evo_tree.joinpath(".lake", "build", "lib", "lean", *parts[:-1], parts[-1] + ".olean.ranges.json")
        olean_path = evo_tree.joinpath(".lake", "build", "lib", "lean", *parts[:-1], parts[-1] + ".olean")
        if not olean_path.is_file():
            dropped[mod] = "no .olean produced by tolerant_build"
            continue
        rmap: dict[str, tuple[int, int]] = {}
        if ranges_path.is_file():
            try:
                for row in json.loads(ranges_path.read_text(encoding="utf-8")):
                    if isinstance(row, list) and len(row) == 3:
                        rmap[str(row[0])] = (int(row[1]), int(row[2]))
            except (ValueError, TypeError):
                pass
        mod_ranges[mod] = rmap
        m_obj = records.Module(evo_tree, mod, list(rmap.values()))
        mod_objs[mod] = m_obj
        state_by_mod[mod] = state

        rel_posix = rel.as_posix()
        m_obj.codegen_lines = set(codegen_lines_by_rel.get(rel_posix, ()))
        f_blks = {b for b in m_obj.blocks if any(b[0] <= L <= b[1] for L in err_lines_by_rel.get(rel_posix, ()))}
        for sname in sorry_names & set(rmap):
            if blk_s := m_obj.block_of(rmap[sname][0]):
                f_blks.add(blk_s)
        if f_blks:
            failed_blocks_by_mod[mod] = f_blks

        mod_plain = mod.replace("\u00ab", "").replace("\u00bb", "")
        mod_has_code_sorry = bool(keep_closure.SORRY.search(allowlist.code_only("\n".join(m_obj.lines))))
        is_keep_whole = (
            state == "clean"
            and not f_blks
            and mod_plain not in tainted_mods_plain
            and not mod_has_code_sorry
        )
        if is_keep_whole:
            keep_whole_mods.add(mod)
            raw_keep_ranges[mod] = set(m_obj.ranged)
        else:
            # Blank any `-- tengoku-homonym-alias` glue line pointing at a failed/sorry declaration before closure runs
            if f_blks and any("-- tengoku-homonym-alias" in ln for ln in m_obj.lines):
                failed_short_names = {
                    cname.rsplit(".", 1)[-1]
                    for cname, crng in rmap.items()
                    if (cblk := m_obj.block_of(crng[0])) and (cblk in f_blks or cname in sorry_names or (mod_plain, cname) in tainted_pairs_plain)
                }
                if failed_short_names:
                    for l_idx, ln_txt in enumerate(m_obj.lines):
                        if "-- tengoku-homonym-alias" in ln_txt and ":=" in ln_txt:
                            rhs_t = ln_txt.split(":=", 1)[1].split("--", 1)[0].strip()
                            if rhs_t.rsplit(".", 1)[-1] in failed_short_names:
                                m_obj.lines[l_idx] = f"-- pruned-alias: {ln_txt}"
                    fpath.write_text("\n".join(m_obj.lines), encoding="utf-8")
            mod_kept_consts = {
                c
                for (km, c) in kept_pairs
                if (km == mod or km.replace("\u00ab", "").replace("\u00bb", "") == mod_plain)
                and c not in sorry_names
                and (mod_plain, c) not in tainted_pairs_plain
            }
            for pname in passed_by_mod.get(mod, []):
                if pname not in sorry_names and (mod_plain, pname) not in tainted_pairs_plain:
                    mod_kept_consts.add(pname)
            blocks: set[tuple[int, int]] = set()
            for cname in mod_kept_consts:
                rng = rmap.get(cname)
                if rng:
                    blk = m_obj.block_of(rng[0])
                    if blk and blk not in f_blks:
                        blocks.add(rng)
            # Do NOT mark `mod` dropped yet when `blocks` is empty: `mod` may be a 0-theorem support module
            # (`Place.Degree`, definitions/structures only) whose clean blocks `keep_closure.close` pulls in below!
            raw_keep_ranges[mod] = blocks

    # Close `raw_keep_ranges` across textual references (unfolded `simp only [foo]` lemmas, `attribute [fun_prop]` glue)
    # and `BUNDLE_GRAPH` term dependencies while refusing `failed_blocks_by_mod` and `sorry`-tainted blocks!
    if any(m not in keep_whole_mods for m in state_by_mod if m not in dropped):
        _, unresolved_keep = keep_closure.close(
            mod_objs,
            mod_ranges,
            raw_keep_ranges,
            skip=set(dropped),
            failed=failed_blocks_by_mod,
            graph=keep_graph,
            tainted=keep_tainted,
            drop_tainted=True,
        )
        for umod, unames in unresolved_keep.items():
            if umod not in dropped:
                dropped[umod] = "names a sorry/failed declaration that pruning leaves out: " + ", ".join(sorted(unames)[:3])

    for mod in targets:
        if mod in dropped:
            continue
        rel = mod_to_rel_lean(mod)
        fpath = evo_tree / rel
        rmap = mod_ranges[mod]
        m_obj = mod_objs[mod]
        if mod not in keep_whole_mods:
            blocks = raw_keep_ranges.get(mod, set())
            if not blocks:
                dropped[mod] = "no clean verified block survived pruning"
                continue
            pruned_txt = m_obj.text(blocks, strip_imports=False)
            leaks = m_obj.leaks(pruned_txt, blocks)
            if leaks:
                why = leaks[0]
                dropped[mod] = f"pruning left unverified/dangling text: {why[:120]}"
                continue
            fpath.write_text(pruned_txt.rstrip("\n") + "\n", encoding="utf-8")
            m_obj = records.Module(evo_tree, mod, list(rmap.values()))
            mod_objs[mod] = m_obj
            kept_blocks_by_mod[mod] = m_obj.kept_blocks(blocks)
            pruned_mods.append(mod)

        # Strip disallowed attributes, PORTFOLIO-OK trace markers, and #print/#check lines; scope notation; and check allowlist
        cur_txt = fpath.read_text(encoding="utf-8")
        s_attr_txt, attr_counts = strip_attrs.strip_attributes(cur_txt)
        s_tr_txt, n_traces = strip_attrs.strip_portfolio_traces(s_attr_txt)
        s_pr_txt, pr_cmds = strip_attrs.strip_print_commands(s_tr_txt)
        if attr_counts or n_traces or pr_cmds:
            cur_txt = s_pr_txt
            fpath.write_text(cur_txt, encoding="utf-8")
            mod_objs[mod] = records.Module(evo_tree, mod, list(rmap.values()))
            if mod not in pruned_mods:
                pruned_mods.append(mod)
        lint_errs = _lint_tree_lean_text(cur_txt, allowed_opts, cmd_keywords)
        if lint_errs:
            # Try `scope_bundle` once on the module's library namespace if global notation was the only issue
            lib_ns = unquote_mod_parts(mod)[1]
            inner_rel = Path(*rel.parts[2:]).as_posix() if len(rel.parts) > 2 else rel.as_posix()
            scoped_map, unscoped_map = scope_bundle.dry_run({inner_rel: cur_txt}, lib_ns)
            if not unscoped_map and inner_rel in scoped_map:
                cand_txt = scoped_map[inner_rel]
                lint_errs2 = _lint_tree_lean_text(cand_txt, allowed_opts, cmd_keywords)
                if not lint_errs2:
                    fpath.write_text(cand_txt, encoding="utf-8")
                    mod_objs[mod] = records.Module(evo_tree, mod, list(rmap.values()))
                    if mod not in pruned_mods:
                        pruned_mods.append(mod)
                    lint_errs = []
        if lint_errs:
            dropped[mod] = "lint: " + "; ".join(lint_errs[:3])

    # Intra-shard importer cascade across full `build_list` (not just `targets`), so `A (target) -> B (build-only) -> C (dropped target)`
    # cascades to `A` and `postprune-build-modules.txt` is always 100% closed under intra-root imports.
    build_list: list[str] = list(meta.get("build") or targets)
    build_set = set(build_list)
    plain_to_build = {m.replace("\u00ab", "").replace("\u00bb", ""): m for m in build_set}
    plain_to_target = {m.replace("\u00ab", "").replace("\u00bb", ""): m for m in target_set}

    dropped_build: dict[str, str] = dict(dropped)
    for bmod in build_list:
        if bmod in target_set or bmod in dropped_build:
            continue
        rel_b = mod_to_rel_lean(bmod)
        if not (evo_tree / rel_b).is_file():
            dropped_build[bmod] = "missing staged build dependency"
            continue
        bparts = unquote_mod_parts(bmod)
        bolean = evo_tree.joinpath(".lake", "build", "lib", "lean", *bparts[:-1], bparts[-1] + ".olean")
        if not bolean.is_file():
            dropped_build[bmod] = "unbuilt dependency in shard"

    imports_by_build: dict[str, list[str]] = {}
    for bmod in build_list:
        if bmod in dropped_build:
            continue
        rel_b = mod_to_rel_lean(bmod)
        fp_b = evo_tree / rel_b
        if not fp_b.is_file():
            dropped_build[bmod] = "missing staged module file"
            continue
        txt = fp_b.read_text(encoding="utf-8", errors="replace")
        deps: list[str] = []
        for d in tb.header_imports(txt):
            cd = d if d in build_set else plain_to_build.get(d.replace("\u00ab", "").replace("\u00bb", ""), "")
            if cd:
                deps.append(cd)
        imports_by_build[bmod] = deps

    changed = True
    while changed:
        changed = False
        for bmod in build_list:
            if bmod not in dropped_build and any(d in dropped_build for d in imports_by_build.get(bmod, ())):
                dropped_build[bmod] = "imports a dropped module in shard"
                changed = True

    for mod in targets:
        if mod in dropped_build and mod not in dropped:
            dropped[mod] = dropped_build[mod]

    surviving = [m for m in targets if m not in dropped]
    pruned_surviving = [m for m in pruned_mods if m not in dropped]

    # Build manifest rows for surviving modules against `in-tree-manifest` (or `main_tree`'s baseline `manifest.jsonl`)
    base_rows_by_mod: dict[str, list[dict[str, Any]]] = defaultdict(list)
    if a.in_tree_manifest and Path(a.in_tree_manifest).is_file():
        for ln in Path(a.in_tree_manifest).read_text(encoding="utf-8", errors="replace").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            rmod = str(r.get("module") or "")
            cmod = rmod if rmod in target_set else plain_to_target.get(rmod.replace("\u00ab", "").replace("\u00bb", ""), "")
            if cmod:
                base_rows_by_mod[cmod].append(r)
    else:
        for lib in meta["target_libraries"]:
            mf = main_tree / "data" / "intake" / lib / "manifest.jsonl"
            if not mf.is_file():
                continue
            for ln in mf.read_text(encoding="utf-8", errors="replace").splitlines():
                if not ln.strip():
                    continue
                r = json.loads(ln)
                rmod = str(r.get("module") or "")
                cmod = rmod if rmod in target_set else plain_to_target.get(rmod.replace("\u00ab", "").replace("\u00bb", ""), "")
                if cmod:
                    base_rows_by_mod[cmod].append(r)

    passed_lookup = {m: set(ns) for m, ns in passed_by_mod.items()}
    manifest_out_rows: list[dict[str, Any]] = []
    missing_by_lib: dict[str, int] = Counter()
    preserved_by_lib: dict[str, int] = Counter()

    for mod in surviving:
        p_names = passed_lookup.get(mod, set()) | passed_lookup.get(mod.replace("\u00ab", "").replace("\u00bb", ""), set())
        m_obj = mod_objs[mod]
        rmap = mod_ranges.get(mod, {})
        kept_blks = kept_blocks_by_mod.get(mod)
        for brow in base_rows_by_mod.get(mod, []):
            cur_name = brow["name"]
            orig_base_name = str(brow.get("base_name") or cur_name)
            orig_base_stmt = str(brow.get("base_statement") or brow["statement"])
            bstmt = brow["statement"]
            lib = brow["library"]
            via = via_by_name.get(cur_name, "")
            if cur_name not in p_names or via not in ("equal", "entails"):
                missing_by_lib[lib] += 1
                continue
            rng = rmap.get(cur_name)
            if rng is None:
                missing_by_lib[lib] += 1
                continue
            if kept_blks is not None:
                blk = m_obj.block_of(rng[0])
                if blk and not m_obj.stays(blk, kept_blks):
                    missing_by_lib[lib] += 1
                    continue
            new_stmt = _extract_statement_from_module(m_obj, rng[0], rng[1])
            if not new_stmt:
                new_stmt = bstmt
            out_row: dict[str, Any] = {
                "name": cur_name,
                "statement": new_stmt,
                "module": mod,
                "library": lib,
                "toolchain": a.toolchain,
                "via": via,
            }
            if brow.get("source_path"):
                out_row["source_path"] = brow["source_path"]
            if brow.get("source_url"):
                out_row["source_url"] = brow["source_url"]
            if brow.get("authors"):
                out_row["authors"] = brow["authors"]
            if cur_name != orig_base_name or new_stmt != orig_base_stmt:
                out_row["base_name"] = orig_base_name
                out_row["base_statement"] = orig_base_stmt
            manifest_out_rows.append(out_row)
            preserved_by_lib[lib] += 1

    for mod in targets:
        if mod in dropped:
            for brow in base_rows_by_mod.get(mod, []):
                missing_by_lib[brow["library"]] += 1

    # Compute dependency-closed intra-shard module set for post-prune rebuild (`postprune-build-modules.txt`)
    needed_build: set[str] = set(surviving)
    stack_b = list(surviving)
    while stack_b:
        cur_m = stack_b.pop()
        for cd in imports_by_build.get(cur_m, ()):
            if cd not in dropped_build and cd not in needed_build:
                needed_build.add(cd)
                stack_b.append(cd)
    postprune_build = [m for m in build_list if m in needed_build]

    (out_dir / "surviving-modules.txt").write_text(
        "\n".join(surviving) + ("\n" if surviving else ""), encoding="utf-8"
    )
    (out_dir / "postprune-build-modules.txt").write_text(
        "\n".join(postprune_build) + ("\n" if postprune_build else ""), encoding="utf-8"
    )
    (out_dir / "pruned-modules.txt").write_text(
        "\n".join(pruned_surviving) + ("\n" if pruned_surviving else ""), encoding="utf-8"
    )
    (out_dir / "manifest-rows.jsonl").write_text(
        "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in manifest_out_rows),
        encoding="utf-8",
    )
    state_doc = {
        "shard": meta["shard"],
        "targets_total": len(targets),
        "surviving_modules": len(surviving),
        "pruned_modules": len(pruned_surviving),
        "dropped_modules": dropped,
        "preserved_theorems": len(manifest_out_rows),
        "preserved_by_lib": dict(sorted(preserved_by_lib.items())),
        "missing_by_lib": dict(sorted(missing_by_lib.items())),
    }
    (out_dir / "shard-report.json").write_text(json.dumps(state_doc, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in state_doc.items() if k != "dropped_modules"}))
    return 0


def _cascade_in_evo_tree(evo_tree: Path, surviving: list[str], initial_dropped: dict[str, str], reason_fmt: str) -> dict[str, str]:
    """Cascade `initial_dropped` across `surviving` including transitive paths through non-target `build` modules staged in `evo_tree`."""
    if not initial_dropped or not surviving:
        return dict(initial_dropped)
    surv_set = set(surviving)
    plain_surv = {m.replace("\u00ab", "").replace("\u00bb", ""): m for m in surv_set}
    dropped_out = dict(initial_dropped)
    tainted_plain: set[str] = {m.replace("\u00ab", "").replace("\u00bb", "") for m in dropped_out}

    # Discover all staged non-Seed Tengoku modules reachable from `surviving`
    imports_plain: dict[str, list[str]] = {}
    todo = [m for m in surviving if m not in dropped_out]
    seen: set[str] = set()
    while todo:
        cur = todo.pop()
        pcur = cur.replace("\u00ab", "").replace("\u00bb", "")
        if pcur in seen:
            continue
        seen.add(pcur)
        fp = evo_tree / mod_to_rel_lean(cur)
        if not fp.is_file():
            continue
        deps_p: list[str] = []
        for raw_d in tb.header_imports(fp.read_text(encoding="utf-8", errors="replace")):
            if raw_d.startswith("Tengoku.Seed.") or raw_d in ("Tengoku", "Tengoku.Seed"):
                continue
            if raw_d.startswith("Tengoku.") and raw_d.count(".") >= 2:
                pd = raw_d.replace("\u00ab", "").replace("\u00bb", "")
                deps_p.append(pd)
                if pd not in seen and pd not in tainted_plain:
                    todo.append(plain_surv.get(pd, raw_d))
        imports_plain[pcur] = deps_p

    changed = True
    while changed:
        changed = False
        for pmod, ds in imports_plain.items():
            if pmod not in tainted_plain and any(d in tainted_plain for d in ds):
                tainted_plain.add(pmod)
                changed = True

    for mod in surviving:
        if mod not in dropped_out and mod.replace("\u00ab", "").replace("\u00bb", "") in tainted_plain:
            dropped_out[mod] = reason_fmt
    return dropped_out


def cmd_filter_clashes(a: argparse.Namespace) -> int:
    """Filter post-prune build failures, `ModuleClashes.lean` offenders, and/or `ModuleAxioms.lean` offenders
    (+ their intra-shard importers) out of `surviving-modules.txt` before downstream single-env checks and `isnad.py tag`."""
    evo_tree = Path(a.evo_tree).resolve()
    pack_dir = Path(a.pack_dir).resolve()
    surv_file = pack_dir / "surviving-modules.txt"
    if not surv_file.is_file():
        print(json.dumps({"clash_dropped": 0}))
        return 0

    surviving = [
        ln.strip()
        for ln in surv_file.read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    surv_set = set(surviving)
    if not surv_set:
        print(json.dumps({"clash_dropped": 0}))
        return 0

    dropped_now: dict[str, str] = {}
    clean_tb_arg = getattr(a, "clean_tb_report", "") or ""
    if clean_tb_arg and Path(clean_tb_arg).is_file():
        ctb = json.loads(Path(clean_tb_arg).read_text(encoding="utf-8")).get("status") or {}
        for mod in surviving:
            st = ctb.get(mod) or ctb.get(mod.replace("\u00ab", "").replace("\u00bb", "")) or {}
            if st and st.get("state") != "clean":
                dropped_now[mod] = "failed post-prune clean build"

    clashes_arg = getattr(a, "clashes_log", "") or ""
    if clashes_arg and Path(clashes_arg).is_file():
        clashes_txt = Path(clashes_arg).read_text(encoding="utf-8", errors="replace")
        if "clashes:" in clashes_txt:
            rem_set = surv_set - set(dropped_now)
            if rem_set:
                for m, whys in tv.clash_offenders(clashes_txt, rem_set).items():
                    dropped_now[m] = f"clash: {whys[0]}"

    axioms_arg = getattr(a, "axioms_log", "") or ""
    if axioms_arg and Path(axioms_arg).is_file():
        ax_txt = Path(axioms_arg).read_text(encoding="utf-8", errors="replace")
        rem_set = surv_set - set(dropped_now)
        if rem_set:
            for m, whys in tv.axiom_offenders(ax_txt, rem_set).items():
                dropped_now[m] = f"axiom: {whys[0]}"

    if not dropped_now:
        print(json.dumps({"clash_dropped": 0, "remaining": len(surviving)}))
        return 0

    dropped_cascaded = _cascade_in_evo_tree(evo_tree, surviving, dropped_now, "imports filtered/clashing module in shard")
    kept = [m for m in surviving if m not in dropped_cascaded]
    surv_file.write_text(
        "\n".join(kept) + ("\n" if kept else ""), encoding="utf-8"
    )
    rep_p = pack_dir / "shard-report.json"
    if rep_p.is_file():
        rep = json.loads(rep_p.read_text(encoding="utf-8"))
        rep.setdefault("dropped_modules", {}).update(dropped_cascaded)
        rep_p.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"clash_dropped": len(dropped_cascaded), "remaining": len(kept)}))
    return 0


def cmd_finalize_shard(a: argparse.Namespace) -> int:
    """After post-prune clean rebuild, `ModuleAxioms.lean`, and `isnad.py tag --write` ran on `surviving-modules.txt`,
    filter out any module that failed clean rebuild or axioms, and pack canonical + tagged `.lean` files (+ optional `.olean`s)."""
    evo_tree = Path(a.evo_tree).resolve()
    pack_dir = Path(a.pack_dir).resolve()

    surviving = [
        ln.strip()
        for ln in (pack_dir / "surviving-modules.txt").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    surv_set = set(surviving)
    bad_clean: set[str] = set()
    if a.clean_failures and Path(a.clean_failures).is_file():
        bad_clean |= {
            ln.strip()
            for ln in Path(a.clean_failures).read_text(encoding="utf-8").splitlines()
            if ln.strip()
        }
    if a.clean_tb_report and Path(a.clean_tb_report).is_file():
        ctb = json.loads(Path(a.clean_tb_report).read_text(encoding="utf-8")).get("status") or {}
        for mod in surviving:
            st = ctb.get(mod) or ctb.get(mod.replace("\u00ab", "").replace("\u00bb", "")) or {}
            if st.get("state") != "clean":
                bad_clean.add(mod)
    if a.axioms_log and Path(a.axioms_log).is_file():
        ax_txt = Path(a.axioms_log).read_text(encoding="utf-8", errors="replace")
        bad_clean |= set(tv.axiom_offenders(ax_txt, surv_set))
    isnad_log_arg = getattr(a, "isnad_log", "") or ""
    if isnad_log_arg and Path(isnad_log_arg).is_file():
        for ln in Path(isnad_log_arg).read_text(encoding="utf-8", errors="replace").splitlines():
            m_sk = re.match(r"^skipped\s+(.+?\.lean):\s+(?:tagging would change more than tags|.+does not exist)", ln.strip())
            if m_sk:
                sk_p = Path(m_sk.group(1)).resolve()
                if sk_p.is_relative_to(evo_tree):
                    bad_clean.add(rel_lean_to_mod(sk_p.relative_to(evo_tree)))

    plain_map = {m.replace("\u00ab", "").replace("\u00bb", ""): m for m in surv_set}
    dropped_post: dict[str, str] = {}
    for b in bad_clean:
        cm = b if b in surv_set else plain_map.get(b.replace("\u00ab", "").replace("\u00bb", ""), "")
        if cm:
            dropped_post[cm] = "failed post-prune clean build, ModuleAxioms, or isnad tagger check"

    # Verify `born_tagged.py` (`TENGOKU_ISNAD_REQUIRED=1`) + `isnad_tag.equivalent` invariant on every surviving module
    # before cascading, so no untagged or malformed module can ever trip `born_tagged.py` in `evolution-wave-open.yml`.
    if not getattr(a, "skip_born_tagged_check", False):
        for mod in surviving:
            if mod in dropped_post:
                continue
            rel = mod_to_rel_lean(mod)
            fp = evo_tree / rel
            if not fp.is_file():
                dropped_post[mod] = "missing staged module file in finalize-shard"
                continue
            t_txt = fp.read_text(encoding="utf-8")
            c_txt = isnad_tag.canonical_text(t_txt)
            bt_err = _born_tagged_error(t_txt, c_txt, require_tags=bool(isnad_log_arg))
            if bt_err:
                dropped_post[mod] = f"born_tagged: {bt_err}"

    # Cascade post-prune failures within shard (including paths through non-target build modules)
    dropped_post = _cascade_in_evo_tree(evo_tree, surviving, dropped_post, "imports module that failed post-prune clean check")

    final_mods = [m for m in surviving if m not in dropped_post]
    final_set = set(final_mods)

    # Ensure `src/` + `gate2-killed.json` exist so `shard_pack.py complete` and `fill_from.py` accept this shard pack
    (pack_dir / "src").mkdir(parents=True, exist_ok=True)
    if not (pack_dir / "gate2-killed.json").is_file():
        (pack_dir / "gate2-killed.json").write_text("[]\n", encoding="utf-8")

    can_root = pack_dir / "canonical"
    tag_root = pack_dir / "tagged"
    oleans_root = pack_dir / "oleans"
    for rdir in (can_root, tag_root, oleans_root):
        if rdir.exists():
            shutil.rmtree(rdir)
    can_root.mkdir(parents=True, exist_ok=True)
    tag_root.mkdir(parents=True, exist_ok=True)

    lean_lib_root = evo_tree / ".lake" / "build" / "lib" / "lean"
    packed_oleans = 0
    if a.pack_oleans:
        oleans_root.mkdir(parents=True, exist_ok=True)

    for mod in final_mods:
        rel = mod_to_rel_lean(mod)
        tagged_txt = (evo_tree / rel).read_text(encoding="utf-8")
        canonical_txt = isnad_tag.canonical_text(tagged_txt)
        if isnad_tag.canonical_text(canonical_txt) != canonical_txt:
            raise SystemExit(f"canonical_text not idempotent on {rel}")
        dst_can = can_root / rel
        dst_tag = tag_root / rel
        dst_can.parent.mkdir(parents=True, exist_ok=True)
        dst_tag.parent.mkdir(parents=True, exist_ok=True)
        dst_can.write_text(canonical_txt, encoding="utf-8")
        dst_tag.write_text(tagged_txt, encoding="utf-8")
        if a.pack_oleans:
            parts = unquote_mod_parts(mod)
            stem = Path(*parts)
            for sfx in OLEAN_PACK_SUFFIXES:
                src_o = lean_lib_root / f"{stem}{sfx}"
                if src_o.is_file() and not src_o.is_symlink():
                    dst_o = oleans_root / f"{stem}{sfx}"
                    dst_o.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(src_o, dst_o)
                    if sfx == ".olean":
                        packed_oleans += 1

    # Filter manifest-rows.jsonl to `final_set`
    kept_rows: list[str] = []
    for ln in (pack_dir / "manifest-rows.jsonl").read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        r = json.loads(ln)
        if r.get("module") in final_set:
            kept_rows.append(json.dumps(r, ensure_ascii=False))
    (pack_dir / "manifest-rows.jsonl").write_text(
        "\n".join(kept_rows) + ("\n" if kept_rows else ""), encoding="utf-8"
    )

    rep = json.loads((pack_dir / "shard-report.json").read_text(encoding="utf-8"))
    rep["dropped_modules"].update(dropped_post)
    rep["final_modules"] = len(final_mods)
    rep["final_theorems"] = len(kept_rows)
    rep["packed_oleans"] = packed_oleans
    (pack_dir / "shard-report.json").write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"final_modules": len(final_mods), "final_theorems": len(kept_rows), "post_dropped": len(dropped_post), "packed_oleans": packed_oleans}))
    return 0


def cmd_compose_all(a: argparse.Namespace) -> int:
    main_tree = Path(a.main_tree).resolve()
    shards_dir = Path(a.shards_dir).resolve()
    out_dir = Path(a.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    excluded: set[str] = set()
    if a.excluded_modules and Path(a.excluded_modules).is_file():
        excluded = {
            ln.strip()
            for ln in Path(a.excluded_modules).read_text(encoding="utf-8").splitlines()
            if ln.strip()
        }

    # Discover all shard packs (`shards_dir/**/shard-pack` or `shards_dir/shard-__evolution_tree__-*/shard-pack`)
    pack_dirs = sorted(p for p in shards_dir.rglob("shard-pack") if p.is_dir())
    if not pack_dirs:
        raise SystemExit(f"in_tree_bump compose-all: no shard-pack directories found under {shards_dir}")

    can_files: dict[str, bytes] = {}  # mod -> canonical bytes
    tag_files: dict[str, bytes] = {}  # mod -> tagged bytes
    rel_by_mod: dict[str, str] = {}
    rows_by_mod: dict[str, list[dict[str, Any]]] = defaultdict(list)
    all_dropped: dict[str, str] = {}

    for pd in pack_dirs:
        rep_file = pd / "shard-report.json"
        if rep_file.is_file():
            rep = json.loads(rep_file.read_text(encoding="utf-8"))
            all_dropped.update(rep.get("dropped_modules") or {})
        can_root = pd / "canonical"
        tag_root = pd / "tagged"
        if can_root.is_dir():
            for lf in sorted(can_root.rglob("*.lean")):
                rel = lf.relative_to(can_root)
                mod = rel_lean_to_mod(rel)
                cbytes = lf.read_bytes()
                tf = tag_root / rel
                tbytes = tf.read_bytes() if tf.is_file() else cbytes
                # Assert canonical round-trip invariant!
                if isnad_tag.canonical_text(tbytes.decode("utf-8")).encode("utf-8") != cbytes:
                    raise SystemExit(f"compose-all: tagged file {rel} differs from canonical bytes after tag strip")
                can_files[mod] = cbytes
                tag_files[mod] = tbytes
                rel_by_mod[mod] = rel.as_posix()
        mf = pd / "manifest-rows.jsonl"
        if mf.is_file():
            for ln in mf.read_text(encoding="utf-8").splitlines():
                if ln.strip():
                    r = json.loads(ln)
                    rows_by_mod[r["module"]].append(r)

    # Apply `excluded` + global cross-shard / cross-library importer closure!
    avail_mods = set(can_files)
    plain_to_mod = {m.replace("\u00ab", "").replace("\u00bb", ""): m for m in avail_mods}
    removed: dict[str, str] = {}
    for ex in excluded:
        cm = ex if ex in avail_mods else plain_to_mod.get(ex.replace("\u00ab", "").replace("\u00bb", ""), "")
        if cm:
            removed[cm] = "excluded by tree verification"

    # Also drop any module that imports another intake module `Tengoku.<OtherNs>.*` that is NOT in `avail_mods`
    # (unless `<OtherNs>` is `Seed` or `EquationalTheories`)
    main_manifests = discover_intake_manifests(main_tree)
    ns_to_lib = {pascal(lib): lib for lib in main_manifests}

    imports_map: dict[str, list[str]] = {}
    for mod, cbytes in can_files.items():
        txt = cbytes.decode("utf-8")
        deps: list[str] = []
        missing_dep = ""
        for d in tb.header_imports(txt):
            parts = unquote_mod_parts(d)
            if len(parts) >= 2 and parts[0] == "Tengoku" and parts[1] in ns_to_lib:
                if len(parts) == 2:
                    continue
                cd = d if d in avail_mods else plain_to_mod.get(d.replace("\u00ab", "").replace("\u00bb", ""), "")
                if cd:
                    deps.append(cd)
                else:
                    missing_dep = d
                    break
        imports_map[mod] = deps
        if missing_dep and mod not in removed:
            removed[mod] = f"imports unbuilt intake module {missing_dep}"

    changed = True
    while changed:
        changed = False
        for mod in avail_mods:
            if mod not in removed and any(d in removed for d in imports_map.get(mod, ())):
                removed[mod] = "imports excluded or unbuilt module"
                changed = True

    kept_mods = sorted(avail_mods - set(removed))
    mods_by_lib: dict[str, list[str]] = defaultdict(list)
    for mod in kept_mods:
        ns = unquote_mod_parts(mod)[1]
        if ns in ns_to_lib:
            mods_by_lib[ns_to_lib[ns]].append(mod)

    bundles_dir = out_dir / "bundles"
    tagged_dir = out_dir / "tagged-overlay"
    shipped_tree = out_dir / "bundle-proposed"
    oleans_dst = out_dir / "lake-oleans"
    for d_ in (bundles_dir, tagged_dir, shipped_tree, oleans_dst):
        if d_.exists():
            shutil.rmtree(d_)
    for d_ in (bundles_dir, tagged_dir, shipped_tree):
        d_.mkdir(parents=True, exist_ok=True)
    (shipped_tree / "evo-tree-draft.json").write_text('{"ns": "*"}\n', encoding="utf-8")

    # Collect precompiled oleans from shard packs as a sibling `lake-oleans/` directory (`--include-oleans`)
    # so `bundle_layers.read_bundle(bundle-proposed)` never loads `.olean` binaries into Python RAM.
    if a.include_oleans:
        oleans_dst.mkdir(parents=True, exist_ok=True)
        for pd in pack_dirs:
            oroot = pd / "oleans"
            if not oroot.is_dir():
                continue
            for of in oroot.rglob("*"):
                if of.is_file() and not of.is_symlink():
                    rel_o = of.relative_to(oroot)
                    dst_o = oleans_dst / rel_o
                    if not dst_o.exists():
                        dst_o.parent.mkdir(parents=True, exist_ok=True)
                        try:
                            os.link(of, dst_o)
                        except OSError:
                            shutil.copy2(of, dst_o)

    bundles_written = 0
    preserved_total = 0
    eligible_total = 0
    per_lib_summary: dict[str, dict[str, Any]] = {}

    for lib in sorted(mods_by_lib):
        ns = pascal(lib)
        lmods = sorted(mods_by_lib[lib])
        lrows: list[dict[str, Any]] = []
        seen_names: set[str] = set()
        for m in lmods:
            for r in rows_by_mod.get(m, []):
                if r["name"] not in seen_names:
                    seen_names.add(r["name"])
                    lrows.append(r)
        if not lrows:
            continue

        submods = sorted(m.split(f"Tengoku.{ns}.", 1)[-1] for m in lmods)
        umbrella_bytes = "".join(f"import Tengoku.{ns}.{sm}\n" for sm in submods).encode("utf-8")
        deps_marker_bytes = (
            f"-- {ns}: a factory bundle (data/intake/{lib}). This file only marks the library for Tengoku/All.lean.\n"
        ).encode()
        manifest_bytes = "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in lrows).encode("utf-8")
        report_obj = {
            "library": lib,
            "lint_mode": "proposed",
            "gate2_unjudged": [],
            "gate2_left_out": 0,
            "modules_in_bundle": len(lmods) + 1,
            "theorems": len(lrows),
            "factory_changes": {},
        }
        report_bytes = (json.dumps(report_obj, indent=1) + "\n").encode("utf-8")

        tar_members: dict[str, bytes] = {
            f"Tengoku/{ns}.lean": umbrella_bytes,
            f"Tengoku/{ns}/Deps.lean": deps_marker_bytes,
            "manifest.jsonl": manifest_bytes,
            "report.json": report_bytes,
        }
        for rel_u, ubytes in ((f"Tengoku/{ns}.lean", umbrella_bytes), (f"Tengoku/{ns}/Deps.lean", deps_marker_bytes)):
            udst = shipped_tree / rel_u
            udst.parent.mkdir(parents=True, exist_ok=True)
            udst.write_bytes(ubytes)
        for m in lmods:
            rel_str = rel_by_mod[m]
            tar_members[rel_str] = can_files[m]
            mdst = shipped_tree / rel_str
            mdst.parent.mkdir(parents=True, exist_ok=True)
            mdst.write_bytes(can_files[m])
            if tag_files[m] != can_files[m]:
                tdst = tagged_dir / lib / rel_str
                tdst.parent.mkdir(parents=True, exist_ok=True)
                tdst.write_bytes(tag_files[m])

        tar_path = bundles_dir / f"bundle-{lib}-proposed.tar"
        sha256_hex = bundle_tar.write_tar(tar_members, str(tar_path))
        bundles_written += 1

        base_cnt = len(main_manifests.get(lib, []))
        eligible_total += base_cnt
        preserved_total += len(lrows)
        per_lib_summary[lib] = {
            "baseline_theorems": base_cnt,
            "preserved_theorems": len(lrows),
            "missing_theorems": max(0, base_cnt - len(lrows)),
            "modules": len(lmods),
            "tar_sha256": sha256_hex,
        }

    residuals = sorted(
        (
            {"library": lib, **info}
            for lib, info in per_lib_summary.items()
            if info["missing_theorems"] > 0
        ),
        key=lambda x: (-x["missing_theorems"], x["library"]),
    )
    summary = {
        "toolchain": a.toolchain,
        "bundles_written": bundles_written,
        "eligible_in_run": eligible_total,
        "preserved_in_run": preserved_total,
        "missing_in_run": max(0, eligible_total - preserved_total),
        "bps_in_run": (preserved_total * 10000 // eligible_total) if eligible_total else 0,
        "excluded_modules_count": len(removed),
        "top_residuals": residuals[:30],
        "libraries": per_lib_summary,
    }
    (out_dir / "corpus-evolution-summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps({k: v for k, v in summary.items() if k != "libraries"}, indent=2))
    return 0


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Whole-tree parallel batch evolution engine")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_plan = sub.add_parser("plan")
    p_plan.add_argument("--main-tree", required=True)
    p_plan.add_argument("--evo-tree", required=True)
    p_plan.add_argument("--emissary-sources", default="")
    p_plan.add_argument("--shards", type=int, default=0)
    p_plan.add_argument("--max-targets", type=int, default=0)
    p_plan.add_argument("--only-keys", default="")
    p_plan.add_argument("--out", required=True)

    p_setup = sub.add_parser("shard-setup")
    p_setup.add_argument("--shard-meta", required=True)
    p_setup.add_argument("--out-dir", required=True)

    p_stage = sub.add_parser("stage-shard")
    p_stage.add_argument("--main-tree", required=True)
    p_stage.add_argument("--evo-tree", required=True)
    p_stage.add_argument("--emissary", required=True)
    p_stage.add_argument("--shard-meta", required=True)
    p_stage.add_argument("--moves", default="")
    p_stage.add_argument("--dead-drop-dir", default="")
    p_stage.add_argument("--bump-id", default="")
    p_stage.add_argument("--exports-out", required=True)
    p_stage.add_argument("--manifest-out", required=True)

    p_glue = sub.add_parser("repair-glue")
    p_glue.add_argument("--evo-tree", required=True)
    p_glue.add_argument("--log", required=True)
    p_glue.add_argument("--modules", default="")
    p_glue.add_argument("--in-tree-manifest", default="")

    p_qual = sub.add_parser("qualify-roots")
    p_qual.add_argument("--evo-tree", required=True)
    p_qual.add_argument("--shard-meta", required=True)
    p_qual.add_argument("--in-tree-manifest", required=True)
    p_qual.add_argument("--out-modules", required=True)

    p_keep = sub.add_parser("keep-input")
    p_keep.add_argument("--evo-tree", required=True)
    p_keep.add_argument("--shard-meta", required=True)
    p_keep.add_argument("--passed", required=True)
    p_keep.add_argument("--drop", default="")
    p_keep.add_argument("--out", required=True)

    p_pack = sub.add_parser("pack-shard")
    p_pack.add_argument("--main-tree", required=True)
    p_pack.add_argument("--evo-tree", required=True)
    p_pack.add_argument("--shard-meta", required=True)
    p_pack.add_argument("--in-tree-manifest", default="")
    p_pack.add_argument("--tb-report", required=True)
    p_pack.add_argument("--passed", required=True)
    p_pack.add_argument("--gate2-log", required=True)
    p_pack.add_argument("--gate2-killed", required=True)
    p_pack.add_argument("--keep-log", default="")
    p_pack.add_argument("--keep-drops", default="")
    p_pack.add_argument("--errors-log", default="")
    p_pack.add_argument("--toolchain", required=True)
    p_pack.add_argument("--out", required=True)

    p_clsh = sub.add_parser("filter-clashes")
    p_clsh.add_argument("--evo-tree", required=True)
    p_clsh.add_argument("--pack-dir", required=True)
    p_clsh.add_argument("--clashes-log", default="")
    p_clsh.add_argument("--clean-tb-report", default="")
    p_clsh.add_argument("--axioms-log", default="")

    p_fin = sub.add_parser("finalize-shard")
    p_fin.add_argument("--evo-tree", required=True)
    p_fin.add_argument("--pack-dir", required=True)
    p_fin.add_argument("--clean-failures", default="")
    p_fin.add_argument("--clean-tb-report", default="")
    p_fin.add_argument("--axioms-log", default="")
    p_fin.add_argument("--isnad-log", default="")
    p_fin.add_argument("--skip-born-tagged-check", action="store_true")
    p_fin.add_argument("--pack-oleans", action="store_true")

    p_comp = sub.add_parser("compose-all")
    p_comp.add_argument("--main-tree", required=True)
    p_comp.add_argument("--shards-dir", required=True)
    p_comp.add_argument("--toolchain", required=True)
    p_comp.add_argument("--excluded-modules", default="")
    p_comp.add_argument("--include-oleans", action="store_true")
    p_comp.add_argument("--out-dir", required=True)

    return ap


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    dispatch = {
        "plan": cmd_plan,
        "shard-setup": cmd_shard_setup,
        "stage-shard": cmd_stage_shard,
        "repair-glue": cmd_repair_glue,
        "qualify-roots": cmd_qualify_roots,
        "keep-input": cmd_keep_input,
        "pack-shard": cmd_pack_shard,
        "filter-clashes": cmd_filter_clashes,
        "finalize-shard": cmd_finalize_shard,
        "compose-all": cmd_compose_all,
    }
    return dispatch[args.cmd](args)


if __name__ == "__main__":
    raise SystemExit(main())
