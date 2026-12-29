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
LIB_KEY_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,127}$")
RESERVED_NAMESPACES = frozenset(
    {"Seed", "Native", "EquationalTheories", "CompeteMath"}
)
TIER_COMPAT_REL_RE = re.compile(
    r"^Tengoku/EquationalTheories/(?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_.-]+\.lean$"
)
TIER_COMPAT_FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|native_decide|"
    r"ofReduceBool|ofReduceNat|trustCompiler|opaque|macro|macro_rules|elab|elab_rules|"
    r"initialize|builtin_initialize|IO|System)\b|debug\.skipKernelTC"
)
SEED_IMPORT_LINE_RE = re.compile(
    r"^(\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?)(Tengoku\.Seed\.(?:«[^»\n]+»|[A-Za-z0-9_']+)(?:\.(?:«[^»\n]+»|[A-Za-z0-9_']+))*)(.*)$",
    re.MULTILINE,
)
FOLDED_DEP_SUBDIRS = (
    "Std",
    "Tactic/Aesop",
    "Meta/Qq",
    "Widgets",
    "Testing/Random",
    "Search/LeanSearchClient",
    "Meta/ImportGraph",
    "Meta/Cli",
)
INST_TENGOKU_RE = re.compile(r"\b(inst[A-Za-z0-9_]*?)_tengoku\b")
FOLDED_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|meta|unsafe|partial|scoped|local)\s+)*"
    r"(?:class(?:\s+(?:abbrev|inductive))?|structure|inductive|abbrev|def|opaque)\s+"
    r"(?:[A-Za-z0-9_'.]+\.)?([A-Z][A-Za-z0-9_']*)\b",
    re.MULTILINE,
)
SEED_MOD_PART_RE = re.compile(r"«([^»\n]+)»|([A-Za-z0-9_']+)")
INCLUDE_STR_RE = re.compile(r'\binclude_str\s+"')
NOTICE_SUFFIX_CLAUSE = ", instance-name suffix `_mathlib` renamed `_tengoku`"
SEED_MODULE_RE = re.compile(r"^Tengoku\.Seed(?:\.(?:«[^»\n]+»|[A-Za-z0-9_']+))+$")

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


def validate_tier_compat_patch(patch_text: str) -> list[str]:
    """Fail-closed validation of a versioned `equational-theories.patch` compatibility diff."""
    touched: list[str] = []
    seen_diff = False
    current_path: str | None = None
    for raw in patch_text.splitlines():
        if raw.startswith(
            ("new file mode ", "deleted file mode ", "rename from ", "copy from ", "GIT binary patch")
        ):
            raise ValueError(f"tier compat patch may only modify existing files: {raw!r}")
        if raw.startswith("diff --git "):
            seen_diff = True
            parts = raw.split()
            if len(parts) != 4 or not parts[2].startswith("a/") or not parts[3].startswith("b/"):
                raise ValueError(f"malformed diff header in tier compat patch: {raw!r}")
            a_rel, b_rel = parts[2][2:], parts[3][2:]
            if a_rel != b_rel or ".." in Path(a_rel).parts or not TIER_COMPAT_REL_RE.fullmatch(a_rel):
                raise ValueError(f"disallowed path in tier compat patch: {a_rel!r} -> {b_rel!r}")
            current_path = a_rel
            touched.append(a_rel)
        elif raw.startswith(("--- ", "+++ ")):
            target = raw[4:].split("\t", 1)[0]
            if target == "/dev/null":
                raise ValueError("tier compat patch may not add or delete files")
            expected_prefix = "a/" if raw.startswith("--- ") else "b/"
            if not target.startswith(expected_prefix):
                raise ValueError(f"malformed path header in tier compat patch: {raw!r}")
            rel = target[2:]
            if ".." in Path(rel).parts or not TIER_COMPAT_REL_RE.fullmatch(rel):
                raise ValueError(f"disallowed target in tier compat patch: {rel!r}")
            if current_path is None or rel != current_path:
                raise ValueError(
                    f"tier compat patch header mismatch: {rel!r} != {current_path!r}"
                )
        elif raw.startswith("+") and not raw.startswith("+++"):
            added = raw[1:]
            # Only skip pure single-line comments; never split on `--` mid-line where a string literal could hide code.
            if added.lstrip().startswith("--"):
                continue
            if m := TIER_COMPAT_FORBIDDEN_RE.search(added):
                raise ValueError(f"forbidden token {m.group(0)!r} in tier compat patch")
    if not seen_diff or not touched:
        raise ValueError("tier compat patch is empty")
    return sorted(set(touched))


def apply_tier_compat_patch(
    tg: Path, bump_id: str, compat_dir: Path | None = None
) -> list[str]:
    """Apply an optional reviewed `tier_compat/<bump_id>/equational-theories.patch` (fail-closed)."""
    if not BUMP_ID_RE.fullmatch(bump_id):
        raise ValueError(f"invalid bump_id: {bump_id!r}")
    base_dir = (
        compat_dir.resolve()
        if compat_dir is not None
        else (Path(__file__).resolve().parent / "tier_compat").resolve()
    )
    patch_path = (base_dir / bump_id / "equational-theories.patch").resolve()
    if not patch_path.is_relative_to(base_dir) or not patch_path.is_file():
        return []
    patch_text = patch_path.read_text(encoding="utf-8")
    touched = validate_tier_compat_patch(patch_text)
    for rel in touched:
        if not (tg / rel).is_file():
            raise FileNotFoundError(f"tier compat target missing in tengoku checkout: {rel}")
    fwd = subprocess.run(
        ["git", "apply", "--check", "--", str(patch_path)],
        cwd=str(tg),
        capture_output=True,
        text=True,
        check=False,
    )
    if fwd.returncode == 0:
        _run(["git", "apply", "--", str(patch_path)], cwd=tg)
        return touched
    rev = subprocess.run(
        ["git", "apply", "--reverse", "--check", "--", str(patch_path)],
        cwd=str(tg),
        capture_output=True,
        text=True,
        check=False,
    )
    if rev.returncode == 0:
        return []
    raise RuntimeError(
        f"tier compat patch failed to apply cleanly and is not already applied: {patch_path}\n"
        f"stderr: {fwd.stderr[-500:]}"
    )


def _format_lean_mod_part(part: str) -> str:
    if (part.startswith("«") and part.endswith("»")) or re.fullmatch(
        r"[^\W\d][\w']*", part
    ):
        return part
    return f"«{part}»"


def _char_literal_end(line: str, i: int) -> int | None:
    """If `line[i]` begins a Lean `Char` literal (not a prime in an identifier like `x'`), return the index after its closing `'`."""
    if line[i] != "'":
        return None
    if i > 0 and (line[i - 1].isalnum() or line[i - 1] in "_'"):
        return None
    n = len(line)
    if i + 2 < n and line[i + 1] != "\\" and line[i + 1] != "'" and line[i + 2] == "'":
        return i + 3
    if i + 3 < n and line[i + 1] == "\\" and line[i + 3] == "'":
        return i + 4
    return None


def _strip_lean_comments_line(line: str, block_depth: int) -> tuple[str, int]:
    """Return the non-comment portion of a single Lean line and updated nested `/- ... -/` depth."""
    out: list[str] = []
    i = 0
    n = len(line)
    in_str = False
    while i < n:
        ch = line[i]
        nxt = line[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        ch_end = _char_literal_end(line, i)
        if ch_end is not None:
            out.append(line[i:ch_end])
            i = ch_end
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            break
        elif ch == "/" and nxt == "-":
            block_depth += 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out), block_depth


def _parse_header_seed_imports(text: str) -> list[str]:
    """Extract `Tengoku.Seed.*` module imports from a Lean file's import header only."""
    imports: list[str] = []
    block_depth = 0
    for line in text.splitlines():
        code, block_depth = _strip_lean_comments_line(line, block_depth)
        stripped = code.strip()
        if not stripped or stripped in ("module", "prelude"):
            continue
        m = SEED_IMPORT_LINE_RE.match(code)
        if m:
            imports.append(m.group(2))
            continue
        if re.match(r"^(?:(?:public|private|meta)\s+)*import\b", stripped):
            continue
        break
    return imports


def _split_seed_mod_parts(mod: str) -> list[str] | None:
    """Split `Tengoku.Seed.<parts>` on dots outside `«…»`, rejecting malformed or traversal segments."""
    if not mod.startswith("Tengoku.Seed."):
        return None
    rest = mod[len("Tengoku.Seed.") :]
    if not rest:
        return None
    parts: list[str] = []
    idx = 0
    n = len(rest)
    while idx < n:
        m = SEED_MOD_PART_RE.match(rest, idx)
        if m is None:
            return None
        part = m.group(1) if m.group(1) is not None else m.group(2)
        if not part or part in (".", "..") or "/" in part or "\\" in part:
            return None
        parts.append(part)
        idx = m.end()
        if idx < n:
            if rest[idx] != ".":
                return None
            idx += 1
            if idx == n:
                return None
    return parts


def _seed_mod_to_path(seed_root: Path, mod: str) -> Path | None:
    parts = _split_seed_mod_parts(mod)
    if not parts:
        return None
    cand = seed_root.joinpath(*parts[:-1], f"{parts[-1]}.lean")
    return cand if cand.is_file() else None


def _seed_path_to_mod(seed_root: Path, path: Path) -> str:
    rel_parts = list(path.relative_to(seed_root).parts)
    if rel_parts and rel_parts[-1].endswith(".lean"):
        rel_parts[-1] = rel_parts[-1][: -len(".lean")]
    parts = [_format_lean_mod_part(p) for p in rel_parts]
    return "Tengoku.Seed." + ".".join(parts)


def _is_folded_dep_rel(rel_posix: str) -> bool:
    return any(rel_posix == f"{sub}.lean" or rel_posix.startswith(f"{sub}/") for sub in FOLDED_DEP_SUBDIRS)


def _stem_matches_folded_decl(stem: str, dep_decls: set[str]) -> bool:
    """True when `stem` (from `inst<stem>_tengoku`) contains a folded dependency type/class name at a token boundary."""
    for decl in dep_decls:
        start = 0
        while True:
            pos = stem.find(decl, start)
            if pos == -1:
                break
            end = pos + len(decl)
            left_ok = pos == 0 or stem[pos - 1] in "_0123456789" or stem[pos - 1].islower()
            right_ok = end == len(stem) or stem[end] in "_0123456789" or stem[end].isupper()
            if left_ok and right_ok:
                return True
            start = pos + 1
    return False


def _rewrite_code_segments(line: str, block_depth: int, dep_decls: set[str]) -> tuple[str, int, bool]:
    """Strip `_tengoku` from `inst<Stem>_tengoku` in non-comment code segments when `<Stem>` matches `dep_decls`."""
    out: list[str] = []
    buf: list[str] = []
    changed = False

    def _flush() -> None:
        nonlocal changed
        if not buf:
            return
        seg = "".join(buf)
        buf.clear()

        def _sub(m: re.Match[str]) -> str:
            nonlocal changed
            base = m.group(1)
            stem = base[len("inst") :]
            if _stem_matches_folded_decl(stem, dep_decls):
                changed = True
                return base
            return m.group(0)

        out.append(INST_TENGOKU_RE.sub(_sub, seg))

    i = 0
    n = len(line)
    in_str = False
    while i < n:
        ch = line[i]
        nxt = line[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("/-")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("-/")
                i += 2
            else:
                out.append(ch)
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        ch_end = _char_literal_end(line, i)
        if ch_end is not None:
            _flush()
            out.append(line[i:ch_end])
            i = ch_end
            continue
        if ch == '"':
            _flush()
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            _flush()
            out.append(line[i:])
            break
        elif ch == "/" and nxt == "-":
            _flush()
            block_depth += 1
            out.append("/-")
            i += 2
        else:
            buf.append(ch)
            i += 1
    _flush()
    return "".join(out), block_depth, changed


def _has_code_regex(text: str, pattern: re.Pattern[str]) -> bool:
    block_depth = 0
    for line in text.splitlines():
        code, block_depth = _strip_lean_comments_line(line, block_depth)
        if code and pattern.search(code):
            return True
    return False


def reconcile_folded_instance_suffixes(tg: Path) -> list[str]:
    """Drop spurious `_tengoku` suffixes on Mathlib instances whose class/type lives in a folded dependency package.

    Lean 4's `DeclNameGen.mkBaseNameWithSuffix` only appends `_<root>` when `isProjectLocal == false`
    (no constant in the instance type shares the current module's root). Upstream Mathlib references
    instances of Batteries/Aesop/etc. types with `_mathlib`; once `scripts/seed.py` folds those
    packages under root `Tengoku` too, `isProjectLocal` flips to `true` and Lean generates plain
    `inst<Stem>` without `_tengoku`. Core Lean (`Init`/`Std`/`Lean`) instances keep `_tengoku`.
    """
    seed_root = tg / "Tengoku" / "Seed"
    if not seed_root.is_dir():
        return []
    imp_cache: dict[Path, list[Path]] = {}
    decl_cache: dict[Path, set[str]] = {}

    def _imports_of(path: Path) -> list[Path]:
        if path not in imp_cache:
            txt = path.read_text(encoding="utf-8", errors="replace")
            imp_cache[path] = [
                p for m in _parse_header_seed_imports(txt) if (p := _seed_mod_to_path(seed_root, m)) is not None
            ]
        return imp_cache[path]

    def _decls_of(path: Path) -> set[str]:
        if path not in decl_cache:
            txt = path.read_text(encoding="utf-8", errors="replace")
            code_lines: list[str] = []
            block_depth = 0
            for line in txt.splitlines():
                code, block_depth = _strip_lean_comments_line(line, block_depth)
                code_lines.append(code)
            stripped_txt = "\n".join(code_lines)
            decl_cache[path] = {m.group(1) for m in FOLDED_DECL_RE.finditer(stripped_txt) if len(m.group(1)) >= 3}
        return decl_cache[path]

    def _transitive_dep_decls(start: Path) -> set[str]:
        visited: set[Path] = set()
        queue: list[Path] = [start]
        decls: set[str] = set()
        while queue:
            cur = queue.pop()
            if cur in visited:
                continue
            visited.add(cur)
            rel_posix = cur.relative_to(seed_root).as_posix()
            if cur != start and _is_folded_dep_rel(rel_posix):
                decls.update(_decls_of(cur))
            for nxt in _imports_of(cur):
                if nxt not in visited:
                    queue.append(nxt)
        return decls

    reconciled: list[str] = []
    for path in sorted(seed_root.rglob("*.lean")):
        rel_posix = path.relative_to(seed_root).as_posix()
        if _is_folded_dep_rel(rel_posix):
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        if "_tengoku" not in text or not _has_code_regex(text, INST_TENGOKU_RE):
            continue
        dep_decls = _transitive_dep_decls(path)
        if not dep_decls:
            continue
        lines = text.splitlines(keepends=True)
        new_lines: list[str] = []
        block_depth = 0
        file_changed = False
        for raw_ln in lines:
            nl = "\r\n" if raw_ln.endswith("\r\n") else ("\n" if raw_ln.endswith("\n") else "")
            body = raw_ln[: len(raw_ln) - len(nl)] if nl else raw_ln
            rewritten, block_depth, line_changed = _rewrite_code_segments(body, block_depth, dep_decls)
            if line_changed:
                file_changed = True
            new_lines.append(rewritten + nl)
        if not file_changed:
            continue
        updated = "".join(new_lines)
        # Keep Apache-2.0 4(b) notice aligned with `tengoku/scripts/notices.py --check` when no `_tengoku` remains.
        if not _has_code_regex(updated, INST_TENGOKU_RE):
            final_lines: list[str] = []
            for raw_ln in updated.splitlines(keepends=True):
                if raw_ln.startswith("Changed for Tengoku:") and "import paths rewritten" in raw_ln:
                    raw_ln = raw_ln.replace(NOTICE_SUFFIX_CLAUSE, "")
                final_lines.append(raw_ln)
            updated = "".join(final_lines)
        path.write_text(updated, encoding="utf-8")
        reconciled.append(path.relative_to(tg).as_posix())
    return reconciled


def collect_seed_verify_targets(tg: Path, reconciled_files: list[str] | None = None) -> list[str]:
    """Collect Lean modules in `Tengoku/Seed/` that must compile in preflight to guard seeding rewrites."""
    seed_root = tg / "Tengoku" / "Seed"
    if not seed_root.is_dir():
        return []
    targets: set[str] = set()
    if (seed_root / "Init.lean").is_file():
        targets.add("Tengoku.Seed.Init")
    for rel in reconciled_files or []:
        p = tg / rel
        if p.is_file() and p.is_relative_to(seed_root):
            targets.add(_seed_path_to_mod(seed_root, p))
    for path in sorted(seed_root.rglob("*.lean")):
        text = path.read_text(encoding="utf-8", errors="replace")
        if ("_tengoku" in text and _has_code_regex(text, INST_TENGOKU_RE)) or (
            "include_str" in text and _has_code_regex(text, INCLUDE_STR_RE)
        ):
            targets.add(_seed_path_to_mod(seed_root, path))
    return sorted(t for t in targets if SEED_MODULE_RE.fullmatch(t))


def remap_preserved_seed_imports(tg: Path) -> int:
    """Remap moved `Tengoku.Seed.*` imports in preserved non-intake subtrees against the new seed."""
    seed_root = tg / "Tengoku" / "Seed"
    if not seed_root.is_dir():
        return 0
    existing: set[str] = set()
    by_suffix: dict[tuple[str, ...], list[str]] = {}
    for f in seed_root.rglob("*.lean"):
        parts = tuple(
            _format_lean_mod_part(p) for p in f.relative_to(seed_root).with_suffix("").parts
        )
        mod = "Tengoku.Seed." + ".".join(parts)
        existing.add(mod)
        for k in range(1, min(len(parts), 3) + 1):
            by_suffix.setdefault(parts[-k:], []).append(mod)

    def _resolve(mod: str) -> str:
        if mod in existing:
            return mod
        rest = mod[len("Tengoku.Seed.") :]
        parts = tuple(rest.split("."))
        # 1. Mathlib v4.38+ moved several core modules under `Basic.*` (e.g. `Logic.Basic` -> `Basic.Logic.Basic`,
        #    `Logic.Denumerable` -> `Basic.Denumerable`).
        for cand in (f"Tengoku.Seed.Basic.{rest}", f"Tengoku.Seed.Basic.{parts[-1]}"):
            if cand in existing:
                return cand
        # 2. Unique longest trailing suffix match (e.g. `Data.Real.Sqrt` -> `Analysis.Real.Sqrt`).
        for k in range(min(len(parts), 3), 0, -1):
            hits = by_suffix.get(parts[-k:], [])
            if len(hits) == 1:
                return hits[0]
        return mod

    remapped = 0
    for ns in ("EquationalTheories", "CompeteMath"):
        sub_dir = tg / "Tengoku" / ns
        if not sub_dir.is_dir():
            continue
        for f in sorted(sub_dir.rglob("*.lean")):
            orig = f.read_text(encoding="utf-8")

            def _sub(m: re.Match[str]) -> str:
                nonlocal remapped
                old_mod = m.group(2)
                new_mod = _resolve(old_mod)
                if new_mod != old_mod:
                    remapped += 1
                    return f"{m.group(1)}{new_mod}{m.group(3)}"
                return m.group(0)

            updated = SEED_IMPORT_LINE_RE.sub(_sub, orig)
            if updated != orig:
                f.write_text(updated, encoding="utf-8")
    return remapped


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
    compat_dir: Path | None = None,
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

    # 1. Preserve [[lean_exe]] targets, preserved subtree root files (e.g. Tengoku/EquationalTheories.lean),
    #    and non-intake Tengoku/All.lean lines before seed.py overwrites them.
    lakefile_path = tg / "lakefile.toml"
    exe_tail = (
        extract_lean_exe_tail(lakefile_path.read_text(encoding="utf-8"))
        if lakefile_path.is_file()
        else ""
    )
    preserved_root_files: dict[Path, bytes] = {}
    for rns in sorted(RESERVED_NAMESPACES - {"Seed"}):
        rf = tg / "Tengoku" / f"{rns}.lean"
        if rf.is_file():
            preserved_root_files[rf] = rf.read_bytes()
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

    # Unconditionally restore preserved root aggregator files if seed.py unlinked or overwrote them.
    for rf, raw_bytes in preserved_root_files.items():
        rf.write_bytes(raw_bytes)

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

    # 9. Reconcile folded-package `_tengoku` instance suffixes (e.g. Batteries classes folded into Tengoku),
    #    apply any reviewed tier-library compatibility patch, then remap moved Tengoku.Seed.* imports.
    reconciled_suffix_files = reconcile_folded_instance_suffixes(tg)
    tier_compat_files = apply_tier_compat_patch(tg, bump_id, compat_dir=compat_dir)
    remapped_seed_imports = remap_preserved_seed_imports(tg)
    seed_verify_targets = collect_seed_verify_targets(tg, reconciled_files=reconciled_suffix_files)

    # 10. Write data/evolution/<bump_id>/seed.json.
    dst_seed = tg / "data" / "evolution" / bump_id / "seed.json"
    dst_seed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(seed_manifest_path, dst_seed)

    return {
        "bump_id": bump_id,
        "target_toolchain": target_toolchain,
        "preserved_lean_exe": bool(exe_tail),
        "removed_widget": removed_widget,
        "cleared_intake_libraries": cleared_intake,
        "reconciled_instance_suffix_files": reconciled_suffix_files,
        "tier_compat_files": tier_compat_files,
        "remapped_seed_imports": remapped_seed_imports,
        "seed_verify_targets": seed_verify_targets,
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
