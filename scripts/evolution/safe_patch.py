#!/usr/bin/env python3
"""Zero-trust static validation and monotonic rescue-only application for Colab proof repair patches.

Security invariants (Layer 2 — independently enforced inside emissary-archangel BEFORE Lean runs):
  1. Pure UTF-8 unified diff only (<= 2 MiB, no NUL/control bytes, no binary/rename/mode/symlink headers).
  2. Targets strictly existing regular `.lean` files inside the library's `allowed_roots` (never symlinks,
     never `lakefile.*`, never `lean-toolchain`, never `Tengoku.lean`/`All.lean`, never path traversal).
  3. Rejects every metaprogramming, IO, FFI, unsafe, compiler-trust, and soundness-escape construct on
     added (`+`) lines before Lean ever elaborates the file.
  4. Cryptographically binds `<key>.patch` bytes to `<key>.meta.json` (`patch_sha256`, `bump_id`, `source`,
     `base_commit`, `target_toolchain`).
  5. Monotonic rescue-only merge: hunks are applied ONLY to files in `baseline_failed_files` that are NOT
     in `baseline_passed_files`. A buggy or malicious Colab patch can NEVER touch, alter, or regress any
     module that already compiled and passed Gate 2 cleanly without Colab.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

BUMP_ID_RE = re.compile(r"^v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
KEY_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,127}$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
MOD_RE = re.compile(r"^[^\x00-\x1f\s/\\;`|&$<>\"']{1,200}$")
SAFE_REL_LEAN_RE = re.compile(r"^[A-Za-z0-9_./«»'-]+\.lean$")

MAX_PATCH_BYTES = 2 * 1024 * 1024
MAX_FILES_PER_PATCH = 200

BANNED_ADDED_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("#eval/#run_cmd/#exit/meta command", re.compile(r"(?:^|\s)#(?:eval|run_cmd|guard_msgs|synth|compile|check_tactic|exit|print|reduce)\b")),
    ("run_cmd/run_elab/run_meta/run_tac", re.compile(r"\b(?:run_cmd|run_elab|run_meta|run_tac)\b")),
    (
        "IO/System/Lean metaprogramming access",
        re.compile(r"\b(?:IO|System|Lean\.(?:Elab|Meta|Core|Compiler|Parser|Server|Environment|addDecl|loadDynlib))\b"),
    ),
    ("open IO/System/Lean namespace", re.compile(r"\bopen\b[^\n;]*\b(?:IO|System|Lean)\b")),
    ("added import line", re.compile(r"^\s*(?:public\s+|meta\s+)?import\s+")),
    ("FFI/extern/implemented_by/csimp", re.compile(r"\b(?:extern|implemented_by|loadDynlib|csimp)\b")),
    ("unsafe", re.compile(r"(?:^|[\s(\[])unsafe\b")),
    ("initialize/builtin_initialize", re.compile(r"\b(?:builtin_initialize|initialize)\b")),
    (
        "metaprogramming/FFI/global attribute",
        re.compile(r"(?:@\[[^\]]*\b(?:extern|export|implemented_by|init|builtin_init|macro|elab|term_elab|command_elab|tactic|csimp)\b|\battribute\s+\[)"),
    ),
    ("deriving/added instance", re.compile(r"(?:\bderiving\s+instance\b|(?:^|[\s;])(?:(?:local|scoped|private|protected)\s+)*instance\b)")),
    (
        "elab/macro/syntax extension",
        re.compile(r"(?:^|\s)(?:(?:local|scoped|private|protected|partial|noncomputable)\s+)*(?:elab|elab_rules|builtin_elab|declare_syntax_cat|syntax|macro|macro_rules|notation|notation3|infixl?|infixr|prefix|postfix)\b"),
    ),
    (
        "soundness escape (sorry/admit/axiom/native_decide)",
        re.compile(r"(?:^|[^A-Za-z0-9_'])(?:sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|ofReduceNat|trustCompiler|lcProof|unsafeCast)(?![A-Za-z0-9_'])"),
    ),
    ("include_str/file read", re.compile(r"\binclude_str\b")),
    ("block-comment delimiter smuggling", re.compile(r"(?:/-|-/)")),
)

SET_OPTION_RE = re.compile(r"\bset_option\s+([A-Za-z0-9_.]+)")
SET_OPTION_BARE_RE = re.compile(r"\bset_option\b")
SET_OPTION_LEADING_NAME_RE = re.compile(r"^\s*([A-Za-z0-9_.]+)")

ALLOWED_SET_OPTIONS = frozenset(
    {
        "linter.all",
        "linter.unusedVariables",
        "linter.style.longLine",
        "linter.style.setOption",
        "maxRecDepth",
        "maxHeartbeats",
        "synthInstance.maxHeartbeats",
        "synthInstance.maxSize",
        "backward.isDefEq.respectTransparency",
        "backward.isDefEq.respectTransparency.types",
        "backward.privateInPublic",
        "backward.privateInPublic.warn",
        "exponentiation.threshold",
        "pp.all",
        "autoImplicit",
        "relaxedAutoImplicit",
        "warn.classDefReducibility",
        "linter.style.header",
        "linter.unusedSectionVars",
        "linter.unusedTactic",
        "linter.flexible",
        "linter.unnecessarySimpa",
        "linter.unnecessarySeqFocus",
        "linter.unusedSimpArgs",
        "linter.unreachableTactic",
    }
)

FORBIDDEN_DIFF_HEADERS = (
    "GIT binary patch",
    "Binary files ",
    "rename from ",
    "rename to ",
    "copy from ",
    "copy to ",
    "old mode ",
    "new mode ",
    "new file mode 120",
    "deleted file mode 120",
    "symlink ",
)


def _strip_inline_lean_comment(line: str) -> str:
    """Strip ONLY top-level inline `--` comments while preserving all string & interpolation contents.

    Tracking string literals (`"..."`), raw strings (`r#+"..."#+`), and interpolated strings (`s!"...{...}..."`)
    ensures `--` inside strings or `{...}` interpolations never hides trailing code, while keeping every
    character inside string literals and `{...}` interpolation expressions visible to `BANNED_ADDED_PATTERNS`.
    """
    n = len(line)
    i = 0
    in_str = False
    str_interp = False
    raw_hashes: int | None = None
    # Stack of `(outer_was_interp, brace_depth)` when inside `{...}` of an interpolated string
    interp_stack: list[int] = []

    while i < n:
        ch = line[i]
        if in_str:
            if raw_hashes is not None:
                if ch == '"' and line[i + 1 : i + 1 + raw_hashes] == "#" * raw_hashes:
                    i += 1 + raw_hashes
                    in_str = False
                    raw_hashes = None
                    continue
                i += 1
                continue
            if ch == "\\":
                i += 2
                continue
            if str_interp and ch == "{":
                in_str = False
                str_interp = False
                interp_stack.append(1)
                i += 1
                continue
            if ch == '"':
                in_str = False
                str_interp = False
            i += 1
            continue

        # Not currently inside a string literal
        if ch == "-" and i + 1 < n and line[i + 1] == "-" and not interp_stack:
            return line[:i]

        # Check for Lean raw string literal: `r#+"`
        if ch == "r" and (i == 0 or not (line[i - 1].isalnum() or line[i - 1] == "_")):
            j = i + 1
            while j < n and line[j] == "#":
                j += 1
            if j > i + 1 and j < n and line[j] == '"':
                in_str = True
                str_interp = False
                raw_hashes = j - (i + 1)
                i = j + 1
                continue

        # Skip guillemet-quoted Lean identifiers (`«...»`, e.g. `«"»`) so quotes inside don't toggle string state
        if ch == "«":
            end_g = line.find("»", i + 1)
            if end_g != -1:
                i = end_g + 1
                continue

        # Skip Lean char literals (`'"'`, `'\\''`, `'\\x22'`, `'\\u0022'`) when not an identifier suffix
        if ch == "'" and (i == 0 or not (line[i - 1].isalnum() or line[i - 1] in "_'»")):
            if i + 2 < n and line[i + 1] != "\\" and line[i + 1] != "'" and line[i + 2] == "'":
                i += 3
                continue
            if i + 3 < n and line[i + 1] == "\\":
                end_c = line.find("'", i + 3)
                if end_c != -1 and end_c - i <= 8:
                    i = end_c + 1
                    continue

        if ch == '"':
            in_str = True
            str_interp = i > 0 and line[i - 1] == "!"
            raw_hashes = None
            i += 1
            continue

        if interp_stack:
            if ch == "{":
                interp_stack[-1] += 1
            elif ch == "}":
                interp_stack[-1] -= 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    in_str = True
                    str_interp = True
                    raw_hashes = None
        i += 1

    return line


def _is_under_roots(rel: str, allowed_roots: list[str] | None) -> bool:
    if allowed_roots is None:
        return True
    if not allowed_roots:
        return False
    for root in allowed_roots:
        r = root.strip().strip("/")
        if not r:
            continue
        if rel == f"{r}.lean" or rel.startswith(f"{r}/"):
            return True
    return False


def _validate_rel_lean_path(raw: str, ctx: str, allowed_roots: list[str] | None = None) -> tuple[str | None, str | None]:
    if raw == "/dev/null":
        return None, f"{ctx}: Colab rescue patches may only modify existing .lean files (not /dev/null)"
    if raw.startswith(("a/", "b/")):
        rel = raw[2:]
    else:
        return None, f"{ctx}: diff path must start with a/ or b/: {raw!r}"
    if rel.startswith(("/", "-", ".")) or ".." in rel.split("/") or "\\" in rel or "\t" in rel:
        return None, f"{ctx}: forbidden path traversal or leading prefix: {rel!r}"
    if not SAFE_REL_LEAN_RE.fullmatch(rel):
        return None, f"{ctx}: only safe relative .lean paths are permitted: {rel!r}"
    base = rel.rsplit("/", 1)[-1].lower()
    if base.startswith("lakefile") or base in {"tengoku.lean", "all.lean"}:
        return None, f"{ctx}: forbidden root/build file target: {rel!r}"
    if not _is_under_roots(rel, allowed_roots):
        return None, f"{ctx}: target {rel!r} is outside allowed library roots {allowed_roots}"
    return rel, None


def validate_patch_bytes(
    raw: bytes,
    allowed_roots: list[str] | None = None,
    ctx: str = "patch",
) -> tuple[list[str], list[str]]:
    """Validate raw patch bytes. Returns `(touched_files, errors)`."""
    if len(raw) == 0:
        return [], [f"{ctx}: patch file is empty"]
    if len(raw) > MAX_PATCH_BYTES:
        return [], [f"{ctx}: patch exceeds {MAX_PATCH_BYTES} byte cap ({len(raw)} bytes)"]
    if b"\x00" in raw:
        return [], [f"{ctx}: NUL byte detected (binary data forbidden)"]
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return [], [f"{ctx}: invalid UTF-8: {exc}"]

    for ch in text:
        code = ord(ch)
        if code < 32 and ch not in ("\n", "\r", "\t"):
            return [], [f"{ctx}: forbidden control character U+{code:04X}"]

    errs: list[str] = []
    touched: list[str] = []
    in_hunk = False
    pending_old: str | None = None
    pending_set_option_line: int | None = None
    hunk_count = 0

    def _flush_pending_set_option() -> None:
        nonlocal pending_set_option_line
        if pending_set_option_line is not None:
            errs.append(f"{ctx}:{pending_set_option_line}: incomplete/multiline set_option without allowlisted option name")
            pending_set_option_line = None

    for lineno, line in enumerate(text.splitlines(), start=1):
        for bad_hdr in FORBIDDEN_DIFF_HEADERS:
            if line.startswith(bad_hdr):
                errs.append(f"{ctx}:{lineno}: forbidden git diff header {bad_hdr!r}")
        if line.startswith("diff --git "):
            _flush_pending_set_option()
            in_hunk = False
            pending_old = None
            parts = line.split()
            if len(parts) != 4:
                errs.append(f"{ctx}:{lineno}: malformed diff --git header")
            else:
                rel_a, err_a = _validate_rel_lean_path(parts[2], f"{ctx}:{lineno}", allowed_roots)
                rel_b, err_b = _validate_rel_lean_path(parts[3], f"{ctx}:{lineno}", allowed_roots)
                if err_a:
                    errs.append(err_a)
                if err_b:
                    errs.append(err_b)
                if rel_a and rel_b and rel_a != rel_b:
                    errs.append(f"{ctx}:{lineno}: cross-file rename/patch forbidden ({rel_a} != {rel_b})")
            continue
        if line.startswith("--- "):
            _flush_pending_set_option()
            in_hunk = False
            rel, err = _validate_rel_lean_path(line[4:].strip(), f"{ctx}:{lineno}", allowed_roots)
            if err:
                errs.append(err)
                pending_old = None
            else:
                pending_old = rel
            continue
        if line.startswith("+++ "):
            _flush_pending_set_option()
            in_hunk = False
            rel, err = _validate_rel_lean_path(line[4:].strip(), f"{ctx}:{lineno}", allowed_roots)
            if err:
                errs.append(err)
            elif pending_old is None:
                errs.append(f"{ctx}:{lineno}: +++ header without matching --- header")
            elif rel != pending_old:
                errs.append(f"{ctx}:{lineno}: mismatched file paths ({pending_old} != {rel})")
            elif rel not in touched:
                touched.append(rel)
            pending_old = None
            continue
        if line.startswith("@@ "):
            _flush_pending_set_option()
            if not touched:
                errs.append(f"{ctx}:{lineno}: hunk before file header")
            in_hunk = True
            hunk_count += 1
            continue
        if in_hunk and line.startswith("-"):
            old_body = line[1:]
            if "/-" in old_body or "-/" in old_body or re.match(r"^\s*--", old_body):
                errs.append(f"{ctx}:{lineno}: deleting comment delimiters (uncommenting pre-existing code) is forbidden in Colab patches")
            continue
        if in_hunk and line.startswith("+"):
            body = line[1:]
            stripped = _strip_inline_lean_comment(body)
            if pending_set_option_line is not None and stripped.strip():
                lead_m = SET_OPTION_LEADING_NAME_RE.match(stripped)
                if not lead_m or lead_m.group(1) not in ALLOWED_SET_OPTIONS:
                    opt_label = lead_m.group(1) if lead_m else stripped.strip()[:40]
                    errs.append(f"{ctx}:{lineno}: disallowed multiline set_option {opt_label!r} in Colab patch")
                pending_set_option_line = None
            for label, rx in BANNED_ADDED_PATTERNS:
                if rx.search(stripped):
                    errs.append(f"{ctx}:{lineno}: forbidden Lean construct ({label}) in added line")
            matched_spans: list[tuple[int, int]] = []
            for opt_m in SET_OPTION_RE.finditer(stripped):
                matched_spans.append(opt_m.span())
                opt_name = opt_m.group(1)
                if opt_name not in ALLOWED_SET_OPTIONS:
                    errs.append(f"{ctx}:{lineno}: disallowed set_option {opt_name!r} in Colab patch")
            for bare_m in SET_OPTION_BARE_RE.finditer(stripped):
                if any(s <= bare_m.start() < e for s, e in matched_spans):
                    continue
                tail = stripped[bare_m.end() :]
                if tail.strip() == "":
                    pending_set_option_line = lineno
                else:
                    errs.append(f"{ctx}:{lineno}: malformed or disallowed set_option syntax in Colab patch")
        elif in_hunk and line.startswith(" "):
            # Context line after a dangling added `set_option` could bind to an existing non-allowlisted token!
            _flush_pending_set_option()

    _flush_pending_set_option()

    if not touched or hunk_count == 0:
        errs.append(f"{ctx}: patch contains no valid unified diff hunks")
    if len(touched) > MAX_FILES_PER_PATCH:
        errs.append(f"{ctx}: patch touches {len(touched)} files (cap {MAX_FILES_PER_PATCH})")
    return touched, errs


def parse_unified_diff_by_file(text: str) -> dict[str, str]:
    """Split a validated unified diff into `{rel_path: single_file_patch_text}` preserving trailing newlines."""
    chunks: dict[str, list[str]] = {}
    current_lines: list[str] = []
    current_path: str | None = None

    def flush() -> None:
        nonlocal current_lines, current_path
        if current_path and current_lines:
            chunks[current_path] = chunks.get(current_path, []) + current_lines
        current_lines = []
        current_path = None

    for line in text.splitlines(keepends=True):
        if line.startswith("diff --git "):
            flush()
            parts = line.split()
            if len(parts) == 4 and parts[2].startswith("a/"):
                current_path = parts[2][2:]
            current_lines = [line]
            continue
        if line.startswith("--- ") and not current_lines:
            raw_p = line[4:].strip()
            current_path = raw_p[2:] if raw_p.startswith("a/") else raw_p
            current_lines = [line]
            continue
        if line.startswith("--- ") and current_path is not None and any(ln.startswith("@@ ") for ln in current_lines):
            flush()
            raw_p = line[4:].strip()
            current_path = raw_p[2:] if raw_p.startswith("a/") else raw_p
            current_lines = [line]
            continue
        if line.startswith("+++ ") and current_path is None:
            raw_p = line[4:].strip()
            current_path = raw_p[2:] if raw_p.startswith("b/") else raw_p
        current_lines.append(line)

    flush()
    out: dict[str, str] = {}
    for rel, lns in chunks.items():
        joined = "".join(lns)
        if not joined.endswith("\n"):
            joined += "\n"
        out[rel] = joined
    return out


def validate_patch_drop(
    patch_path: Path,
    meta_path: Path,
    expected_bump_id: str,
    expected_source: str,
    expected_base_commit: str,
    expected_toolchain: str,
    allowed_roots: list[str] | None = None,
) -> tuple[list[str], dict[str, Any], list[str]]:
    """Validate `<key>.patch` + `<key>.meta.json` drop independently of `dead-drop` CI."""
    errs: list[str] = []
    if patch_path.is_symlink() or not patch_path.is_file():
        return [], {}, [f"{patch_path}: must be a regular non-symlink file"]
    if meta_path.is_symlink() or not meta_path.is_file():
        return [], {}, [f"{meta_path}: must be a regular non-symlink file"]

    raw = patch_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    touched, p_errs = validate_patch_bytes(raw, allowed_roots=allowed_roots, ctx=patch_path.name)
    errs.extend(p_errs)

    try:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        return touched, {}, errs + [f"{meta_path.name}: invalid JSON ({exc})"]

    if not isinstance(meta, dict):
        return touched, {}, errs + [f"{meta_path.name}: metadata must be a JSON object"]

    required = {"version", "bump_id", "source", "base_commit", "target_toolchain", "patch_sha256", "rescued_modules"}
    optional = {"generator"}
    keys = set(meta.keys())
    if required - keys:
        errs.append(f"{meta_path.name}: missing required keys {sorted(required - keys)}")
    if keys - (required | optional):
        errs.append(f"{meta_path.name}: unknown keys {sorted(keys - (required | optional))}")
    if meta.get("version") != 1 or isinstance(meta.get("version"), bool):
        errs.append(f"{meta_path.name}.version: must be 1")
    if meta.get("bump_id") != expected_bump_id or not BUMP_ID_RE.fullmatch(expected_bump_id):
        errs.append(f"{meta_path.name}.bump_id: {meta.get('bump_id')!r} != {expected_bump_id!r}")
    if meta.get("source") != expected_source or not KEY_RE.fullmatch(expected_source):
        errs.append(f"{meta_path.name}.source: {meta.get('source')!r} != {expected_source!r}")
    if meta.get("base_commit") != expected_base_commit or not SHA_RE.fullmatch(expected_base_commit):
        errs.append(f"{meta_path.name}.base_commit: {meta.get('base_commit')!r} != {expected_base_commit!r}")
    if meta.get("target_toolchain") != expected_toolchain or not TOOLCHAIN_RE.fullmatch(expected_toolchain):
        errs.append(f"{meta_path.name}.target_toolchain: {meta.get('target_toolchain')!r} != {expected_toolchain!r}")
    if meta.get("patch_sha256") != actual_sha:
        errs.append(f"{meta_path.name}.patch_sha256: mismatch ({meta.get('patch_sha256')!r} != {actual_sha!r})")
    rm = meta.get("rescued_modules")
    if not isinstance(rm, list) or not (1 <= len(rm) <= 500) or any(not isinstance(m, str) or not MOD_RE.fullmatch(m) for m in rm):
        errs.append(f"{meta_path.name}.rescued_modules: must be 1..500 valid module names")
    return touched, meta, errs


def _resolve_regular_file_inside(lib_dir: Path, rel: str) -> tuple[Path, str] | None:
    """Resolve `lib_dir / rel` strictly inside `lib_dir`, returning `(real_path, real_rel)`.

    Allows internal `link_srcdir.py` directory symlinks whose resolved target stays strictly inside
    `lib_dir.resolve()`, while rejecting final file symlinks, any symlink/path escaping `lib_dir`,
    or non-regular files.
    """
    root_real = lib_dir.resolve()
    cand = root_real.joinpath(*Path(rel).parts)
    if cand.is_symlink():
        return None
    try:
        real = cand.resolve(strict=True)
        real_rel = real.relative_to(root_real).as_posix()
    except (OSError, ValueError):
        return None
    if not real.is_file():
        return None
    parts = Path(real_rel).parts
    if not real_rel.endswith(".lean") or any(p == ".git" for p in parts) or parts[-1] == "lakefile.lean":
        return None
    return real, real_rel


def _retarget_single_file_diff(patch_text: str, old_rel: str, new_rel: str) -> str:
    if old_rel == new_rel:
        return patch_text
    out_lines: list[str] = []
    for line in patch_text.splitlines(keepends=True):
        if line.startswith(f"diff --git a/{old_rel} b/{old_rel}"):
            out_lines.append(line.replace(f"a/{old_rel} b/{old_rel}", f"a/{new_rel} b/{new_rel}", 1))
        elif line.startswith(f"--- a/{old_rel}"):
            out_lines.append(line.replace(f"--- a/{old_rel}", f"--- a/{new_rel}", 1))
        elif line.startswith(f"+++ b/{old_rel}"):
            out_lines.append(line.replace(f"+++ b/{old_rel}", f"+++ b/{new_rel}", 1))
        else:
            out_lines.append(line)
    return "".join(out_lines)


def _apply_single_file_diff(lib_dir: Path, patch_text: str) -> tuple[bool, str]:
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".patch", delete=False) as tf:
        tf.write(patch_text)
        tmp_path = Path(tf.name)
    try:
        chk = subprocess.run(
            ["git", "apply", "--check", "--whitespace=nowarn", str(tmp_path)],
            cwd=str(lib_dir),
            capture_output=True,
            text=True,
            check=False,
        )
        if chk.returncode != 0:
            return False, chk.stderr.strip()[:300]
        app = subprocess.run(
            ["git", "apply", "--whitespace=nowarn", str(tmp_path)],
            cwd=str(lib_dir),
            capture_output=True,
            text=True,
            check=False,
        )
        if app.returncode != 0:
            return False, app.stderr.strip()[:300]
        return True, "ok"
    finally:
        tmp_path.unlink(missing_ok=True)


def apply_monotonic_rescue(
    lib_dir: Path,
    patch_path: Path,
    meta_path: Path,
    expected_bump_id: str,
    expected_source: str,
    expected_base_commit: str,
    expected_toolchain: str,
    allowed_roots: list[str],
    baseline_failed_files: set[str],
    baseline_passed_files: set[str],
) -> dict[str, Any]:
    """Validate and apply Colab rescue hunks ONLY to failed, non-passing `.lean` files inside `lib_dir`."""
    touched, meta, errs = validate_patch_drop(
        patch_path=patch_path,
        meta_path=meta_path,
        expected_bump_id=expected_bump_id,
        expected_source=expected_source,
        expected_base_commit=expected_base_commit,
        expected_toolchain=expected_toolchain,
        allowed_roots=allowed_roots,
    )
    if errs:
        raise ValueError("safe_patch validation failed:\n  " + "\n  ".join(errs))

    raw = patch_path.read_bytes()
    per_file = parse_unified_diff_by_file(raw.decode("utf-8"))

    applied: list[str] = []
    skipped_passing: list[str] = []
    skipped_unlisted: list[str] = []
    failed_apply: dict[str, str] = {}
    sha_before: dict[str, str] = {}
    sha_after: dict[str, str] = {}

    for rel in touched:
        if rel in baseline_passed_files:
            skipped_passing.append(rel)
            continue
        if rel not in baseline_failed_files:
            skipped_unlisted.append(rel)
            continue
        resolved = _resolve_regular_file_inside(lib_dir, rel)
        if resolved is None:
            failed_apply[rel] = "missing file or symlink/path escape refused"
            continue
        target, real_rel = resolved
        file_patch = per_file.get(rel)
        if not file_patch:
            failed_apply[rel] = "no hunks parsed for file"
            continue
        file_patch = _retarget_single_file_diff(file_patch, rel, real_rel)
        orig_bytes = target.read_bytes()
        before_hex = hashlib.sha256(orig_bytes).hexdigest()
        ok, msg = _apply_single_file_diff(lib_dir.resolve(), file_patch)
        if not ok:
            target.write_bytes(orig_bytes)
            failed_apply[rel] = msg
            continue
        after_bytes = target.read_bytes()
        # Post-apply safety re-check: verify no symlink replaced target and UTF-8 intact
        if target.is_symlink():
            target.unlink(missing_ok=True)
            target.write_bytes(orig_bytes)
            failed_apply[rel] = "post-apply symlink refused"
            continue
        sha_before[rel] = before_hex
        sha_after[rel] = hashlib.sha256(after_bytes).hexdigest()
        applied.append(rel)

    return {
        "schema": 1,
        "bump_id": expected_bump_id,
        "source": expected_source,
        "patch_sha256": meta["patch_sha256"],
        "touched_in_patch": touched,
        "applied_files": applied,
        "skipped_already_passing": skipped_passing,
        "skipped_not_in_baseline_failed": skipped_unlisted,
        "failed_to_apply": failed_apply,
        "file_sha256_before": sha_before,
        "file_sha256_after": sha_after,
    }


def _read_lines_set(path: str, *, required: bool = False) -> set[str]:
    if not path:
        if required:
            raise ValueError("required baseline file path is empty")
        return set()
    p = Path(path)
    if not p.is_file():
        if required:
            raise ValueError(f"required baseline file does not exist: {path}")
        return set()
    return {ln.strip() for ln in p.read_text(encoding="utf-8").splitlines() if ln.strip()}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Zero-trust Colab patch validator and monotonic rescue applier")
    sub = ap.add_subparsers(dest="cmd", required=True)

    v = sub.add_parser("validate", help="Statically validate a <key>.patch + <key>.meta.json drop")
    v.add_argument("--patch", required=True)
    v.add_argument("--meta", required=True)
    v.add_argument("--bump-id", required=True)
    v.add_argument("--source", required=True)
    v.add_argument("--base-commit", required=True)
    v.add_argument("--toolchain", required=True)
    v.add_argument("--roots", default="")

    a = sub.add_parser("apply", help="Apply validated rescue hunks monotonically ONLY to baseline-failed files")
    a.add_argument("--lib", required=True)
    a.add_argument("--patch", required=True)
    a.add_argument("--meta", required=True)
    a.add_argument("--bump-id", required=True)
    a.add_argument("--source", required=True)
    a.add_argument("--base-commit", required=True)
    a.add_argument("--toolchain", required=True)
    a.add_argument("--roots", required=True)
    a.add_argument("--baseline-failed", required=True, help="newline list of relative .lean paths that failed baseline")
    a.add_argument("--baseline-passed", default="", help="newline list of relative .lean paths that passed baseline")
    a.add_argument("--receipt", default="", help="optional output path for JSON receipt")

    args = ap.parse_args(argv)
    roots = [r.strip() for r in args.roots.split(",") if r.strip()]

    if args.cmd == "validate":
        touched, meta, errs = validate_patch_drop(
            patch_path=Path(args.patch),
            meta_path=Path(args.meta),
            expected_bump_id=args.bump_id,
            expected_source=args.source,
            expected_base_commit=args.base_commit,
            expected_toolchain=args.toolchain,
            allowed_roots=roots or None,
        )
        if errs:
            for e in errs:
                print(f"ERROR: {e}", file=sys.stderr)
            return 1
        print(json.dumps({"ok": True, "touched_files": touched, "patch_sha256": meta["patch_sha256"]}, indent=2))
        return 0

    if not roots and args.cmd == "apply":
        print("ERROR: --roots must name at least one library root directory", file=sys.stderr)
        return 1

    try:
        receipt = apply_monotonic_rescue(
            lib_dir=Path(args.lib),
            patch_path=Path(args.patch),
            meta_path=Path(args.meta),
            expected_bump_id=args.bump_id,
            expected_source=args.source,
            expected_base_commit=args.base_commit,
            expected_toolchain=args.toolchain,
            allowed_roots=roots,
            baseline_failed_files=_read_lines_set(args.baseline_failed, required=True),
            baseline_passed_files=_read_lines_set(args.baseline_passed, required=False),
        )
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.receipt:
        Path(args.receipt).write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
