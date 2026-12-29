#!/usr/bin/env python3
"""stage_from_tengoku.py — Fallback library staging from Tengoku's own tree when an upstream repo is deleted.

When an already-ingested intake library's upstream GitHub repository has been deleted or made private
(e.g., `hellingerrepolean4`, `yamaguchi-papers`), `bump-library.yml` / `bump-sharded.yml` cannot
`git clone` the upstream repository. This script reconstructs a faithful standalone Lake project from
Tengoku's committed `Tengoku/<Ns>/**` modules on `--tengoku-ref` (typically `main`):

  - Copies every `Tengoku/<Ns>/<Root>/**/*.lean` (excluding Tengoku's `Deps.lean` marker) to `<out>/<Root>/...`
  - Inverse-rewrites Tengoku seed and namespace imports back to standalone Mathlib / package / root imports:
      `Tengoku.Seed.Std`                  -> `Batteries`
      `Tengoku.Seed.Tactic.Aesop`         -> `Aesop`
      `Tengoku.Seed.Meta.Qq`              -> `Qq`
      `Tengoku.Seed.Widgets`              -> `ProofWidgets`
      `Tengoku.Seed.Testing.Random`       -> `Plausible`
      `Tengoku.Seed.Search.LeanSearchClient` -> `LeanSearchClient`
      `Tengoku.Seed.Meta.ImportGraph`     -> `ImportGraph`
      `Tengoku.Seed.Meta.Cli`             -> `Cli`
      `Tengoku.Seed.<X>`                  -> `Mathlib.<X>`
      `Tengoku`                           -> `Mathlib`
      `Tengoku.<Ns>.<X>`                  -> `<X>`
  - Generates `lakefile.toml` with `mathlib` pinned to the base tree's toolchain tag and one `[[lean_lib]]`
    per root in `sources.json`, plus `lean-toolchain` matching the base tree.

Every theorem still goes through full Gate 2 kernel statement-entailment verification against the
committed original export in `data/exports/<key>/` before entering `evolution/<bump_id>`.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from pathlib import Path
from typing import Any

KEY_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,127}$")
REPO_RE = re.compile(r"^competemath/(?:tengoku|tengoku-sandbox)$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
REF_RE = re.compile(
    r"^(?:main|origin/main|evolution|origin/evolution|[0-9a-f]{40}|(?:origin/)?evolution/v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)$"
)
EVO_REF_RE = re.compile(
    r"^(?:origin/)?evolution(?:/v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)?$"
)
ROOT_MOD_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
IMPORT_RE = re.compile(
    r"^(\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?)([A-Za-z_][\w.«»]*)(.*)$",
    re.MULTILINE,
)
ISNAD_TAG_RE = re.compile(r"^[ \t]*@isnad1\b[^\n]*\n?", re.MULTILINE)

# Longest-prefix-first inverse mapping of `tengoku/scripts/seed.py:PACKAGES`.
INVERSE_SEED_MAP: tuple[tuple[str, str], ...] = (
    ("Tengoku.Seed.Search.LeanSearchClient", "LeanSearchClient"),
    ("Tengoku.Seed.Meta.ImportGraph", "ImportGraph"),
    ("Tengoku.Seed.Testing.Random", "Plausible"),
    ("Tengoku.Seed.Tactic.Aesop", "Aesop"),
    ("Tengoku.Seed.Meta.Qq", "Qq"),
    ("Tengoku.Seed.Meta.Cli", "Cli"),
    ("Tengoku.Seed.Widgets", "ProofWidgets"),
    ("Tengoku.Seed.Std", "Batteries"),
    ("Tengoku.Seed", "Mathlib"),
)


def pascal(key: str) -> str:
    return "".join(w[:1].upper() + w[1:] for w in key.split("-") if w)


def inverse_module(mod: str, ns: str) -> str:
    if mod == "Tengoku":
        return "Mathlib"
    ns_prefix = f"Tengoku.{ns}."
    if mod.startswith(ns_prefix):
        return mod[len(ns_prefix) :]
    for seed_prefix, pkg_root in INVERSE_SEED_MAP:
        if mod == seed_prefix:
            return pkg_root
        if mod.startswith(seed_prefix + "."):
            return pkg_root + mod[len(seed_prefix) :]
    return mod


def inverse_rewrite_source(text: str, ns: str) -> str:
    def _sub(m: re.Match[str]) -> str:
        return f"{m.group(1)}{inverse_module(m.group(2), ns)}{m.group(3)}"

    rewritten = IMPORT_RE.sub(_sub, text)
    return ISNAD_TAG_RE.sub("", rewritten)


def _extract_mathlib_tag(toolchain: str) -> str:
    if ":" in toolchain:
        return toolchain.split(":", 1)[1].strip()
    return toolchain.strip()


def _list_library_lean_files(tg: Path, ref: str, tree_prefix: str) -> list[str] | None:
    ls_res = subprocess.run(
        ["git", "-C", str(tg), "ls-tree", "-r", "--name-only", ref, tree_prefix],
        capture_output=True,
        text=True,
        check=False,
    )
    if ls_res.returncode != 0:
        return None
    return [
        p.strip()
        for p in ls_res.stdout.splitlines()
        if p.strip().endswith(".lean") and p.strip() != f"{tree_prefix}/Deps.lean"
    ]


def stage_from_local_tengoku(
    *,
    key: str,
    roots: list[str],
    tengoku_dir: Path,
    tengoku_ref: str,
    out_dir: Path,
    fallback_ref: str | None = "origin/main",
) -> dict[str, Any]:
    if not KEY_RE.fullmatch(key):
        raise ValueError(f"invalid library key: {key!r}")
    if not REF_RE.fullmatch(tengoku_ref):
        raise ValueError(f"invalid tengoku_ref: {tengoku_ref!r}")
    if fallback_ref is not None and not REF_RE.fullmatch(fallback_ref):
        raise ValueError(f"invalid fallback_ref: {fallback_ref!r}")
    if not roots or not all(ROOT_MOD_RE.fullmatch(r) for r in roots):
        raise ValueError(f"invalid roots for {key}: {roots!r}")

    ns = pascal(key)
    tg = tengoku_dir.resolve()
    out = out_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)

    tree_prefix = f"Tengoku/{ns}"
    effective_ref = tengoku_ref
    files = _list_library_lean_files(tg, effective_ref, tree_prefix)
    if files is None:
        raise RuntimeError(f"failed to list {tree_prefix} at {effective_ref}")

    if not files and fallback_ref and fallback_ref != tengoku_ref and EVO_REF_RE.fullmatch(tengoku_ref):
        for cand in dict.fromkeys((fallback_ref, "origin/main", "main")):
            if cand == tengoku_ref or not REF_RE.fullmatch(cand):
                continue
            cand_files = _list_library_lean_files(tg, cand, tree_prefix)
            if cand_files:
                effective_ref = cand
                files = cand_files
                break

    tc_res = subprocess.run(
        ["git", "-C", str(tg), "show", f"{effective_ref}:lean-toolchain"],
        capture_output=True,
        text=True,
        check=False,
    )
    if tc_res.returncode != 0 or not tc_res.stdout.strip():
        raise RuntimeError(
            f"failed to read lean-toolchain from {effective_ref}: {tc_res.stderr.strip()}"
        )
    base_toolchain = tc_res.stdout.strip()
    mathlib_tag = _extract_mathlib_tag(base_toolchain)

    written = 0
    for rel in files:
        sub = rel[len(tree_prefix) + 1 :]
        if not sub:
            continue
        blob_res = subprocess.run(
            ["git", "-C", str(tg), "show", f"{effective_ref}:{rel}"],
            capture_output=True,
            text=True,
            check=False,
        )
        if blob_res.returncode != 0:
            raise RuntimeError(f"failed to read {rel} at {effective_ref}")
        dst = out / sub
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(inverse_rewrite_source(blob_res.stdout, ns), encoding="utf-8")
        written += 1

    if written == 0:
        raise RuntimeError(
            f"no Lean modules found under {tree_prefix} at {effective_ref}"
        )

    def _fmt_part(part: str) -> str:
        if (part.startswith("«") and part.endswith("»")) or re.fullmatch(
            r"[^\W\d][\w']*", part
        ):
            return part
        return f"«{part}»"

    # Synthesize root aggregator files if missing so `lake build <Root>` works when needed.
    for root in roots:
        root_file = out / f"{root}.lean"
        root_dir = out / root
        if not root_file.exists() and root_dir.is_dir():
            mods = sorted(
                f"{_fmt_part(root)}."
                + ".".join(
                    _fmt_part(part)
                    for part in p.relative_to(root_dir).with_suffix("").parts
                )
                for p in root_dir.rglob("*.lean")
            )
            root_file.write_text(
                "\n".join(f"import {m}" for m in mods) + "\n", encoding="utf-8"
            )

    (out / "lean-toolchain").write_text(base_toolchain + "\n", encoding="utf-8")
    lake_lines = [
        f'name = "{key}"',
        "",
        "[[require]]",
        'name = "mathlib"',
        'git = "https://github.com/leanprover-community/mathlib4.git"',
        f'rev = "{mathlib_tag}"',
        "",
    ]
    for root in roots:
        lake_lines.extend(["[[lean_lib]]", f'name = "{root}"', ""])
    (out / "lakefile.toml").write_text("\n".join(lake_lines), encoding="utf-8")

    return {
        "key": key,
        "namespace": ns,
        "roots": roots,
        "modules_staged": written,
        "base_toolchain": base_toolchain,
        "mathlib_tag": mathlib_tag,
        "out_dir": str(out),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Stage a deleted-upstream library from Tengoku's tree"
    )
    ap.add_argument("--key", required=True)
    ap.add_argument("--sources", default="sources.json")
    ap.add_argument(
        "--tengoku-dir",
        default=None,
        help="Existing local Tengoku checkout (skips remote clone)",
    )
    ap.add_argument("--tengoku-repo", default="competemath/tengoku")
    ap.add_argument("--tengoku-ref", default="main")
    ap.add_argument("--out", required=True)
    args = ap.parse_args(argv)

    if not KEY_RE.fullmatch(args.key):
        raise SystemExit(f"invalid library key: {args.key!r}")
    if not REPO_RE.fullmatch(args.tengoku_repo):
        raise SystemExit(f"invalid tengoku_repo: {args.tengoku_repo!r}")
    if not REF_RE.fullmatch(args.tengoku_ref):
        raise SystemExit(f"invalid tengoku_ref: {args.tengoku_ref!r}")

    src_doc = json.loads(Path(args.sources).read_text(encoding="utf-8"))
    meta = (src_doc.get("sources") or {}).get(args.key)
    if not isinstance(meta, dict):
        raise SystemExit(f"unknown library key in {args.sources}: {args.key!r}")
    roots = list(meta.get("roots") or [])
    if not roots:
        raise SystemExit(f"library {args.key!r} has no roots in {args.sources}")

    if args.tengoku_dir:
        tg_dir = Path(args.tengoku_dir)
        summary = stage_from_local_tengoku(
            key=args.key,
            roots=roots,
            tengoku_dir=tg_dir,
            tengoku_ref=args.tengoku_ref,
            out_dir=Path(args.out),
        )
    else:
        import tempfile

        ns = pascal(args.key)
        with tempfile.TemporaryDirectory() as td:
            clone_dir = Path(td) / "tengoku"
            subprocess.run(
                [
                    "git",
                    "clone",
                    "-q",
                    "--filter=blob:none",
                    "--no-checkout",
                    f"https://github.com/{args.tengoku_repo}",
                    str(clone_dir),
                ],
                check=True,
            )
            subprocess.run(
                [
                    "git",
                    "-C",
                    str(clone_dir),
                    "sparse-checkout",
                    "set",
                    "--no-cone",
                    "/lean-toolchain",
                    f"/Tengoku/{ns}/",
                ],
                check=True,
            )
            fetch_ref = args.tengoku_ref.removeprefix("origin/")
            is_evo_ref = bool(EVO_REF_RE.fullmatch(args.tengoku_ref))
            if is_evo_ref:
                subprocess.run(
                    [
                        "git",
                        "-C",
                        str(clone_dir),
                        "fetch",
                        "-q",
                        "origin",
                        "+refs/heads/main:refs/remotes/origin/main",
                    ],
                    check=True,
                )
            fetch_spec = (
                fetch_ref
                if SHA_RE.fullmatch(fetch_ref)
                else f"+refs/heads/{fetch_ref}:refs/remotes/origin/{fetch_ref}"
            )
            subprocess.run(
                [
                    "git",
                    "-C",
                    str(clone_dir),
                    "fetch",
                    "-q",
                    "origin",
                    fetch_spec,
                ],
                check=True,
            )
            subprocess.run(
                ["git", "-C", str(clone_dir), "checkout", "-q", "FETCH_HEAD"],
                check=True,
            )
            local_ref = (
                fetch_ref
                if SHA_RE.fullmatch(fetch_ref)
                else f"origin/{fetch_ref}"
            )
            summary = stage_from_local_tengoku(
                key=args.key,
                roots=roots,
                tengoku_dir=clone_dir,
                tengoku_ref=local_ref,
                out_dir=Path(args.out),
                fallback_ref="origin/main" if is_evo_ref else None,
            )
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
