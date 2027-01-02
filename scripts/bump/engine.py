#!/usr/bin/env python3
"""engine.py repair — one round of deterministic repairs on a library that was built against a newer Mathlib.

Mathlib moves itself to a new Lean by building everything, reading what the compiler reports and applying the
mechanical fixes it can name (its own scripts/fix_deprecations.py rewrites Lean's "X is deprecated, use Y" warnings).
This does the same for a library that was left behind. A round reads the build log and applies, in order:

  moved-imports   `bad import 'Mathlib.X'`: X no longer exists. mine_moves.py says where its content went (a move, a
                  split, a merge, a deprecated stub's target); the import is replaced by those modules. A module nothing
                  is known about, or a replacement that a later round finds insufficient, becomes `import Mathlib`:
                  correct by construction (the content is somewhere in Mathlib), only heavier.
  deprecations    Mathlib's fix_deprecations.py algorithm over the warnings of the last build log (position-exact rewrites).

  normalize       `normalize-imports`: every external import of a library file (Mathlib, Batteries, Aesop, Qq, ProofWidgets, …)
                  becomes the umbrella imports. That is the environment a record is verified in anyway: the Tengoku tree
                  holds ALL of Mathlib, Batteries, Aesop, Qq and ProofWidgets, and a record's own imports are stripped.
                  Moved, split and merged Mathlib modules then stop mattering, and an instance that used to arrive through
                  a module the library imported (and no longer does) is simply there.

Every repair is checked by the next build, not trusted. Only the library's own files are edited, never a statement on
purpose: imports and call-site names. Whether a statement still means what it did is Gate 2's job (gate2_batch.py).

  engine.py repair --lib DIR --log build.log --roots R,R --moves moves.json --state state.json --round N --out round.json
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from pathlib import Path

# The deprecation fixer below is Mathlib's scripts/fix_deprecations.py (Apache-2.0, Mathlib contributors) reading our own build
# log instead of running `lake build --no-build` (which replays only warnings Lake itself built; the tolerant build is not Lake's)
DEPRECATED_AT = re.compile(r"^warning: (?:\./)*(\S+?\.lean):(\d+):(\d+): .*?`([^`]+)` has been deprecated.*?[Uu]se `([^`]+)` instead")
UNKNOWN_IDENT_AT = re.compile(r"^error: (?:\./)*(.+?\.lean):(\d+):(\d+): .*?[Uu]nknown (?:constant|identifier) `([^`]+)`")
INVALID_FIELD_AT = re.compile(
    r"^error: (?:\./)*(.+?\.lean):(\d+):(\d+): Invalid field `([^`]+)`: The environment does not contain `([^`]+)`"
)
UNHANDLED_ZERO_AT = re.compile(r"^error: (?:\./)*(.+?\.lean):(\d+):(\d+): Invalid alternative name `zero`: There are no unhandled alternatives")
RENAMED_ALT_AT = re.compile(
    r"^error: (?:\./)*(.+?\.lean):(\d+):(\d+): Invalid alternative name `([A-Za-z_][\w']*)`: Expected `([A-Za-z_][\w']*)`\s*$"
)
DFUNLIKE_NAMED_F_AT = re.compile(
    r"^error: (?:\./)*(.+?\.lean):(\d+):(\d+): Invalid argument name `([A-Za-z_\u03b1-\u03c9\u0391-\u03a9][\w']*)` for function `DFunLike\.coe`"
)
NONCOMPUTABLE_ERR_AT = re.compile(
    r"^error: (?:\./)*(.+?\.lean):(\d+):\d+: failed to compile definition, consider marking it as 'noncomputable'"
)
HEARTBEAT_TIMEOUT_AT = re.compile(r"^error: (?:\./)*(.+?\.lean):(\d+):\d+: \(deterministic\) timeout at .*?maximum number of heartbeats")
RECDEPTH_TIMEOUT_AT = re.compile(r"^error: (?:\./)*(.+?\.lean):(\d+):\d+: maximum recursion depth has been reached")
DEFEQ_COMPAT_ERR_AT = re.compile(
    r"^error: (?:\./)*(.+?\.lean):(\d+):\d+: (?:Application type mismatch|Type mismatch|typeclass instance problem is stuck|"
    r"failed to synthesize|Not a definitional equality|Tactic `rewrite` failed)"
)
TOP_DECL_BLOCK_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec|public|scoped|local)[ \t]+)*"
    r"(?:theorem|lemma|def|abbrev|instance)\b",
    re.M,
)
BAD_IMPORT = re.compile(r"error: (\S+\.lean): bad import '([^']+)'")
UNKNOWN = re.compile(r"error: (\S+\.lean):\d+:\d+: .*?[Uu]nknown (?:identifier|constant|namespace)")
IMPORT_LINE = re.compile(r"^(?P<pre>\s*(?:(?:public|private|meta)\s+)*import\s+)(?P<mod>[\w.«»]+)\s*$")
EXPIRED_DEPS_PATH = Path(__file__).with_name("expired-deprecations.json")


def lean_files(lib: Path, roots: list[str]) -> list[Path]:
    files = []
    for r in roots:
        if (lib / f"{r}.lean").is_file():
            files.append(lib / f"{r}.lean")
        if (lib / r).is_dir():
            files += sorted(p for p in (lib / r).rglob("*.lean") if p.is_file())
    return files


def rewrite_imports(path: Path, replace: dict[str, list[str]]) -> dict[str, list[str]]:
    """Replace each `import X` (X in `replace`) by `import T` for T in replace[X]; returns what was done to this file."""
    lines = path.read_text().splitlines()
    have = {m.group("mod") for ln in lines if (m := IMPORT_LINE.match(ln))}
    out, done = [], {}
    for ln in lines:
        m = IMPORT_LINE.match(ln)
        if m and m.group("mod") in replace:
            targets = [t for t in replace[m.group("mod")] if t not in have or t == m.group("mod")]
            for t in targets:
                out.append(m.group("pre") + t)
                have.add(t)
            done[m.group("mod")] = replace[m.group("mod")]
            continue
        out.append(ln)
    if done:
        path.write_text("\n".join(out) + "\n")
    return done


def fix_deprecations(lib: Path, log: str, only_files: set[str] | None = None) -> tuple[int, int]:
    """Mathlib's scripts/fix_deprecations.py, on a log: at each `file:line:col` of a deprecation warning, the deprecated name
    (as written, qualified or with namespace prefixes dropped) is replaced by the one the message names.

    Skips `+typeChanged` warnings (`Note: The updated constant has a different type`) and cross-namespace dot-projections
    (`p.toFinsupp` -> `id`, where replacing `.toFinsupp` with `.id` breaks working code with `Invalid field 'id'`)."""
    by_file: dict[str, list[tuple[int, int, str, str]]] = {}
    log_lines = log.splitlines()
    msg_hdr = re.compile(r"^(?:error|warning|info): (?:\./)*\S+?\.lean:\d+:\d+:")
    for idx, ln in enumerate(log_lines):
        m = DEPRECATED_AT.match(ln)
        if not m or (only_files is not None and m.group(1) not in only_files) or not (lib / m.group(1)).exists():
            continue
        type_changed = False
        for nxt in log_lines[idx + 1 : idx + 6]:
            if msg_hdr.match(nxt):
                break
            if "The updated constant has a different type" in nxt:
                type_changed = True
                break
        if not type_changed:
            by_file.setdefault(m.group(1), []).append((int(m.group(2)), int(m.group(3)), m.group(4), m.group(5)))
    total = files = 0
    for f, ws in sorted(by_file.items()):
        path = lib / f
        lines = path.read_text().splitlines(keepends=True)
        changed = False
        for line_no, col, old, new in sorted(set(ws), reverse=True):  # last position first: an edit never shifts a pending one
            if line_no - 1 >= len(lines):
                continue
            text = lines[line_no - 1]
            op, np = old.split("."), new.split(".")
            for i in range(len(op)):
                o = ".".join(op[i:])
                n = ".".join(np[i:]) if i < len(np) else new
                if text[col : col + len(o)] == o:
                    if i > 0 and col > 0 and text[col - 1] == "." and (len(np) <= i or op[:i] != np[:i]):
                        break
                    lines[line_no - 1] = text[:col] + n + text[col + len(o) :]
                    changed = True
                    total += 1
                    break
        if changed:
            path.write_text("".join(lines))
            files += 1
    return total, files


def _safe_lib_file(lib: Path, rel: str) -> Path | None:
    if not rel or ".." in Path(rel).parts:
        return None
    root = lib.resolve()
    cand = (root / rel).resolve()
    if not cand.is_relative_to(root) or not cand.is_file():
        return None
    return cand


def fix_expired_deprecations(lib: Path, log: str, table_path: Path = EXPIRED_DEPS_PATH) -> tuple[int, int]:
    """Position-exact rewrites for Mathlib `@[deprecated]` aliases removed between v4.34 and v4.38, applied ONLY
    when the compiler reports `Unknown constant/identifier` at that exact `file:line:col`."""
    if not table_path.is_file():
        return 0, 0
    doc = json.loads(table_path.read_text(encoding="utf-8"))
    qual: dict[str, str] = doc.get("qualified") or {}
    short: dict[str, str] = doc.get("unambiguous_short") or {}
    by_file: dict[Path, list[tuple[int, int, str, str]]] = {}
    for ln in log.splitlines():
        m = UNKNOWN_IDENT_AT.match(ln)
        if m:
            safe_path = _safe_lib_file(lib, m.group(1))
            if safe_path is None:
                continue
            unk = m.group(4)
            if unk in qual:
                old_n, new_n = unk, qual[unk]
            elif unk in short:
                old_n, new_n = unk, short[unk]
            else:
                continue
            by_file.setdefault(safe_path, []).append((int(m.group(2)), int(m.group(3)), old_n, new_n))
            continue
        mf = INVALID_FIELD_AT.match(ln)
        if mf:
            safe_path = _safe_lib_file(lib, mf.group(1))
            if safe_path is None:
                continue
            field_short, full_n = mf.group(4), mf.group(5)
            target_n = qual.get(full_n)
            if target_n and "." in full_n and "." in target_n:
                old_pfx, _ = full_n.rsplit(".", 1)
                if target_n.startswith(old_pfx + "."):
                    new_field = target_n[len(old_pfx) + 1 :]
                    if new_field and new_field != field_short:
                        by_file.setdefault(safe_path, []).append((int(mf.group(2)), int(mf.group(3)), field_short, new_field))
            elif full_n == f"CategoryTheory.End.{field_short}" and field_short != "asHom":
                by_file.setdefault(safe_path, []).append((int(mf.group(2)), int(mf.group(3)), field_short, f"asHom.{field_short}"))
            elif full_n == f"CategoryTheory.Aut.{field_short}" and field_short != "asIso":
                by_file.setdefault(safe_path, []).append((int(mf.group(2)), int(mf.group(3)), field_short, f"asIso.{field_short}"))
    total = files = 0
    ident_tail = re.compile(r"[\w']")
    for path, items in sorted(by_file.items()):
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines(keepends=True)
        changed = False
        for line_no, col, old, new in sorted(set(items), reverse=True):
            if line_no - 1 >= len(lines) or line_no < 1:
                continue
            text = lines[line_no - 1]
            if new.startswith("_root_."):
                candidates = [(old, new)]
            else:
                op, np = old.split("."), new.split(".")
                candidates = [
                    (".".join(op[i:]), ".".join(np[i:]) if i < len(np) else new)
                    for i in range(len(op))
                ]
            for o, n in candidates:
                end_col = col + len(o)
                if text[col:end_col] == o and not ident_tail.match(text[end_col : end_col + 1]):
                    lines[line_no - 1] = text[:col] + n + text[end_col:]
                    changed = True
                    total += 1
                    break
        if changed:
            path.write_text("".join(lines), encoding="utf-8")
            files += 1
    return total, files


def fix_unhandled_zero_alternatives(lib: Path, log: str) -> tuple[int, int]:
    """Remove superfluous `| zero => ...` induction arms when Lean reports `Invalid alternative name 'zero': There are no unhandled alternatives`
    (e.g. `TensorProduct.inductionOn` in Mathlib >= v4.37, where `tmul` and `add` already cover all alternatives)."""
    by_file: dict[Path, set[tuple[int, int]]] = {}
    for ln in log.splitlines():
        m = UNHANDLED_ZERO_AT.match(ln)
        if m:
            safe_path = _safe_lib_file(lib, m.group(1))
            if safe_path is not None:
                by_file.setdefault(safe_path, set()).add((int(m.group(2)), int(m.group(3))))
    total = files = 0
    same_line_next_sib = re.compile(r"^(\|[ \t]*zero[ \t]*=>.*?)(?=[ \t]+\|(?![|])[ \t]*[\w`«])")
    same_line_tail_zero = re.compile(r"[ \t]*\|[ \t]*zero[ \t]*=>[^\r\n]*")
    for path, locs in sorted(by_file.items()):
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines(keepends=True)
        changed = False
        for line_no, col in sorted(locs, reverse=True):
            idx = line_no - 1
            if idx < 0 or idx >= len(lines):
                continue
            line_txt = lines[idx]
            if 0 <= col < len(line_txt):
                m_mid = same_line_next_sib.match(line_txt[col:])
                if m_mid:
                    cut_end = col + m_mid.end(1)
                    while cut_end < len(line_txt) and line_txt[cut_end] in " \t":
                        cut_end += 1
                    lines[idx] = line_txt[:col] + line_txt[cut_end:]
                    changed = True
                    total += 1
                    continue
                if re.search(r"\|(?![|])[ \t]*[\w`«]", line_txt[:col]):
                    m_tail = same_line_tail_zero.match(line_txt, max(0, col - 1))
                    if m_tail and m_tail.start() <= col:
                        eol = "\r\n" if line_txt.endswith("\r\n") else ("\n" if line_txt.endswith("\n") else "")
                        lines[idx] = line_txt[: m_tail.start()].rstrip(" \t") + eol
                        changed = True
                        total += 1
                        continue
            m_arm = re.match(r"^([ \t]*)\|[ \t]*zero[ \t]*=>", line_txt)
            if not m_arm:
                continue
            ind = m_arm.group(1)
            sib_re = re.compile(r"^" + re.escape(ind) + r"\|(?![|])")
            end = idx + 1
            while end < len(lines):
                s = lines[end].strip()
                if not s or s.startswith("--"):
                    k = end + 1
                    while k < len(lines) and (not lines[k].strip() or lines[k].strip().startswith("--")):
                        k += 1
                    if k >= len(lines) or sib_re.match(lines[k]) or (len(lines[k]) - len(lines[k].lstrip(" \t"))) <= len(ind):
                        break
                    end += 1
                    continue
                if sib_re.match(lines[end]):
                    break
                if (len(lines[end]) - len(lines[end].lstrip(" \t"))) <= len(ind):
                    break
                end += 1
            has_sibling = (end < len(lines) and bool(sib_re.match(lines[end]))) or (
                idx > 0 and any(bool(sib_re.match(lines[p])) for p in range(max(0, idx - 15), idx))
            )
            if has_sibling:
                del lines[idx:end]
                changed = True
                total += 1
        if changed:
            path.write_text("".join(lines), encoding="utf-8")
            files += 1
    return total, files


def fix_renamed_alternatives(lib: Path, log: str) -> tuple[int, int]:
    """Rename `| <old> ... =>` induction/cases arms when Lean reports a single expected alternative name
    `Invalid alternative name '<old>': Expected '<new>'` (e.g. `Nat.strong_induction_on`: `| h n ih =>` -> `| ind n ih =>`)."""
    by_file: dict[Path, list[tuple[int, int, str, str]]] = {}
    for ln in log.splitlines():
        m = RENAMED_ALT_AT.match(ln)
        if m:
            sp = _safe_lib_file(lib, m.group(1))
            if sp is not None and m.group(4) != m.group(5):
                by_file.setdefault(sp, []).append((int(m.group(2)), int(m.group(3)), m.group(4), m.group(5)))
    total = files = 0
    for path, items in sorted(by_file.items()):
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines(keepends=True)
        changed = False
        for lno, col, old_a, new_a in sorted(set(items), reverse=True):
            idx = lno - 1
            if idx < 0 or idx >= len(lines):
                continue
            txt = lines[idx]
            arm_re = re.compile(rf"(\|[ \t]*){re.escape(old_a)}(?![\w'])")
            m_arm = arm_re.search(txt, max(0, col - 4), min(len(txt), col + len(old_a) + 12))
            if m_arm:
                lines[idx] = txt[: m_arm.start()] + m_arm.group(1) + new_a + txt[m_arm.end() :]
                changed = True
                total += 1
        if changed:
            path.write_text("".join(lines), encoding="utf-8")
            files += 1
    return total, files


def _consume_lean_atom(txt: str, start: int) -> int:
    """End offset of one atomic Lean argument (`ident` or balanced `(...)`/`[...]`/`{...}`/`⟨...⟩`) at `start`, or -1."""
    if start < 0 or start >= len(txt):
        return -1
    pairs = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
    if txt[start] in pairs:
        open_c, close_c = txt[start], pairs[txt[start]]
        depth = 0
        for idx in range(start, len(txt)):
            ch = txt[idx]
            if ch == open_c:
                depth += 1
            elif ch == close_c:
                depth -= 1
                if depth == 0:
                    return idx + 1
        return -1
    m = re.match(r"[^\W\d][\w.']*", txt[start:])
    return (start + m.end()) if m else -1


_MORPHISM_COERCERS: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"→\+\*|\bRingHom\b"), "RingHomClass.toRingHom"),
    (re.compile(r"≃\+\*|\bRingEquiv\b"), "RingEquiv.ofClass"),
    (re.compile(r"→ₐc\[|\bBialgHom\b"), "BialgHom.ofClass"),
    (re.compile(r"→ₗc\[|\bCoalgHom\b"), "CoalgHom.ofClass"),
    (re.compile(r"→ₐ\[|\bAlgHom\b"), "AlgHom.ofClass"),
    (re.compile(r"≃ₐ\[|\bAlgEquiv\b"), "AlgEquiv.ofClass"),
    (re.compile(r"→ₗ\[|\bLinearMap\b"), "LinearMap.ofClass"),
    (re.compile(r"→\*₀|\bMonoidWithZeroHom\b"), "MonoidWithZeroHomClass.toMonoidWithZeroHom"),
    (re.compile(r"→\*(?![₀+])|\bMonoidHom\b"), "MonoidHomClass.toMonoidHom"),
    (re.compile(r"≃\*|\bMulEquiv\b"), "MulEquiv.ofClass"),
    (re.compile(r"→\+(?!\*)|\bAddMonoidHom\b"), "AddMonoidHomClass.toAddMonoidHom"),
    (re.compile(r"≃\+(?!\*)|\bAddEquiv\b"), "AddEquiv.ofClass"),
)


def _match_expected_coercer(body: str) -> str | None:
    m_exp = re.search(r"expected to have type\s+([\s\S]+)", body)
    if not m_exp:
        return None
    exp_txt = m_exp.group(1)
    for rx, fn in _MORPHISM_COERCERS:
        if rx.search(exp_txt):
            return fn
    return None


def _rewrite_multiline_algequiv_commutes(lines: list[str], err_lno: int) -> bool:
    """Rewrite multi-line `: ... ≃ₐ[...] ... where ... commutes' ... := ...` or `{ toFun := ... commutes' ... := ... }`
    to `AlgEquiv.ofCommutes { ... } (fun ... => ...)` when `commutes'` is the trailing field."""
    idx = err_lno - 1
    if idx < 0 or idx >= len(lines):
        return False
    m_comm = re.match(r"^([ \t]+)commutes'(?![\w'])([^:=\n]*?):=(.*)$", lines[idx].rstrip("\r\n"))
    if not m_comm:
        return False
    f_ind, binders_raw, rhs_first = m_comm.group(1), m_comm.group(2).strip(), m_comm.group(3)
    eol = "\r\n" if lines[idx].endswith("\r\n") else ("\n" if lines[idx].endswith("\n") else "")

    # Case 1: brace literal `{ toFun := ...\n  ...\n  commutes' ... := ... }`
    open_idx = -1
    for p in range(idx - 1, max(-1, idx - 80), -1):
        s = lines[p].lstrip(" \t")
        if s.startswith("{") and ("toFun" in lines[p] or (p + 1 < idx and "toFun" in lines[p + 1])):
            open_idx = p
            break
        if p < idx - 1 and lines[p].strip() and (len(lines[p]) - len(s)) < len(f_ind) and not s.startswith("--"):
            break
    if open_idx >= 0:
        end_idx = idx
        while end_idx < len(lines) and "}" not in lines[end_idx]:
            if end_idx > idx and lines[end_idx].strip():
                ind_e = len(lines[end_idx]) - len(lines[end_idx].lstrip(" \t"))
                if ind_e <= len(f_ind):
                    return False
            end_idx += 1
        if end_idx >= len(lines):
            return False
        close_ln = lines[end_idx].rstrip("\r\n")
        rbrace = close_ln.rfind("}")
        if rbrace < 0 or close_ln[rbrace + 1 :].strip():
            return False
        open_ln = lines[open_idx].rstrip("\r\n")
        lbrace = open_ln.find("{")
        before_b = open_ln[:lbrace]
        after_b = open_ln[lbrace + 1 :].strip()
        comm_lines = [lines[k].rstrip("\r\n") for k in range(idx, end_idx + 1)]
        comm_lines[-1] = comm_lines[-1][: comm_lines[-1].rfind("}")].rstrip()
        first_rhs = comm_lines[0].split(":=", 1)[1]
        lam_head = f"{f_ind}fun {binders_raw} =>" if binders_raw else f"{f_ind}"
        comm_body = [f"{lam_head}{first_rhs}"] + comm_lines[1:]
        mid_lines = [lines[k].rstrip("\r\n") for k in range(open_idx + 1, idx)]
        if after_b:
            mid_lines = [f"{f_ind}{after_b}"] + mid_lines
        base_ind = " " * (len(open_ln) - len(open_ln.lstrip(" \t")))
        repl = (
            [f"{before_b}AlgEquiv.ofCommutes {{"]
            + mid_lines
            + [f"{base_ind}}} ("]
            + comm_body
            + [f"{base_ind})"]
        )
        lines[open_idx : end_idx + 1] = [ln + eol for ln in repl]
        return True

    # Case 2: `def foo ... : ... ≃ₐ[...] ... where` with `commutes'` as final field
    where_idx = -1
    for p in range(idx - 1, max(-1, idx - 120), -1):
        raw_p = lines[p].rstrip("\r\n")
        s = raw_p.lstrip(" \t")
        if not s or s.startswith("--"):
            continue
        ind_p = len(raw_p) - len(s)
        if ind_p < len(f_ind):
            if re.search(r"\bwhere[ \t]*$", raw_p):
                where_idx = p
            break
    if where_idx < 0:
        return False
    end_idx = idx + 1
    while end_idx < len(lines):
        raw_e = lines[end_idx].rstrip("\r\n")
        s_e = raw_e.lstrip(" \t")
        if not s_e or s_e.startswith("--"):
            k = end_idx + 1
            while k < len(lines) and (not lines[k].strip() or lines[k].lstrip(" \t").startswith("--")):
                k += 1
            if k >= len(lines) or (len(lines[k]) - len(lines[k].lstrip(" \t"))) <= len(f_ind):
                break
            end_idx += 1
            continue
        if (len(raw_e) - len(s_e)) < len(f_ind):
            break
        if (len(raw_e) - len(s_e)) == len(f_ind):
            if re.match(r"^[A-Za-z_][\w']*\b.*:=", s_e) and not s_e.startswith(
                ("theorem ", "lemma ", "def ", "abbrev ", "instance ", "private ", "protected ", "noncomputable ")
            ):
                return False  # another field after `commutes'`
            break
        end_idx += 1
    hdr_ln = re.sub(r"[ \t]*\bwhere[ \t]*$", " := AlgEquiv.ofCommutes {", lines[where_idx].rstrip("\r\n"))
    base_ind = " " * (len(hdr_ln) - len(hdr_ln.lstrip(" \t")))
    mid_lines = [lines[k].rstrip("\r\n") for k in range(where_idx + 1, idx)]
    lam_head = f"{f_ind}fun {binders_raw} =>" if binders_raw else f"{f_ind}"
    comm_body = [f"{lam_head}{rhs_first}"] + [lines[k].rstrip("\r\n") for k in range(idx + 1, end_idx)]
    repl = [hdr_ln] + mid_lines + [f"{base_ind}}} ("] + comm_body + [f"{base_ind})"]
    lines[where_idx:end_idx] = [ln + eol for ln in repl]
    return True


def fix_v438_api_migrations(lib: Path, log: str) -> tuple[int, int]:
    """Position-exact v4.38 Mathlib API migrations triggered strictly by compiler error blocks:
      1. `MultilinearMap <R>` -> `MultilinearMap (RingHom.id <R>)` on `Application type mismatch` expecting `_ →+* _`.
      2. `:= <pred>` -> `:= Set.ofPred (<pred>)` on `Type mismatch` where `<pred> : _ → Prop` is expected to have type `Set _`.
      3. `(Finset.)prod_le_prod` / `prod_le_one` / `one_le_prod` / `prod_le_prod_of_subset_of_one_le` -> `...₀` on `failed to synthesize MulLeftMono`.
    """
    err_hdr_re = re.compile(r"^error: (?:\./)*(.+?\.lean):(\d+):(\d+): (.*)$")
    msg_hdr_re = re.compile(r"^(?:error|warning|info): (?:\./)*(.+?\.lean):\d+:\d+:")
    blocks_log: list[tuple[Path, int, int, str]] = []
    cur: tuple[Path, int, int, list[str]] | None = None
    for ln in log.splitlines():
        me = err_hdr_re.match(ln)
        if me:
            if cur is not None:
                blocks_log.append((cur[0], cur[1], cur[2], "\n".join(cur[3])))
            sp = _safe_lib_file(lib, me.group(1))
            cur = (sp, int(me.group(2)), int(me.group(3)), [me.group(4)]) if sp is not None else None
        elif msg_hdr_re.match(ln):
            if cur is not None:
                blocks_log.append((cur[0], cur[1], cur[2], "\n".join(cur[3])))
                cur = None
        elif cur is not None and len(cur[3]) < 16:
            cur[3].append(ln)
    if cur is not None:
        blocks_log.append((cur[0], cur[1], cur[2], "\n".join(cur[3])))

    edits_by_file: dict[Path, list[tuple[int, int, str]]] = {}
    for sp, lno, col, body in blocks_log:
        if (
            ("Application type mismatch" in body or "Type mismatch" in body)
            and re.search(r"has type\s+[\s\S]*?\bMeasurableSet\b", body)
            and re.search(r"expected to have type\s+[\s\S]*?\bNullMeasurableSet\b", body)
        ):
            edits_by_file.setdefault(sp, []).append((lno, col, "null_measurable_set"))
        elif "Application type mismatch" in body and ("→+*" in body or "RingHom" in body) and re.search(r"has type\s+(?:Type|Sort)\b", body):
            edits_by_file.setdefault(sp, []).append((lno, col, "multilinear_ringhom"))
        elif "Application type mismatch" in body and (coercer := _match_expected_coercer(body)) is not None:
            edits_by_file.setdefault(sp, []).append((lno, col, f"coerce_hom:{coercer}"))
        elif "Application type mismatch" in body:
            edits_by_file.setdefault(sp, []).append((lno, col, "of_linear_equiv_arity"))
        elif (
            "Type mismatch" in body
            and re.search(r"has type\s+[\s\S]*?(?:→|->)\s*Prop\b", body)
            and re.search(r"expected to have type\s+Set\b", body)
        ):
            edits_by_file.setdefault(sp, []).append((lno, col, "set_of_pred"))
        elif "failed to synthesize" in body and "MulLeftMono" in body:
            edits_by_file.setdefault(sp, []).append((lno, col, "finset_prod_mono0"))
        elif "Unknown constant `MvPolynomial.coeff`" in body or "Unknown identifier `MvPolynomial.coeff`" in body:
            edits_by_file.setdefault(sp, []).append((lno, col, "mvpoly_coeff_qual"))
        elif "Unknown identifier `coeff`" in body:
            edits_by_file.setdefault(sp, []).append((lno, col, "mvpoly_coeff_short"))
        elif any(
            s in body
            for s in (
                "Unknown constant `MeasureTheory.Measure.isProbabilityMeasure_map`",
                "Unknown identifier `MeasureTheory.Measure.isProbabilityMeasure_map`",
                "Unknown identifier `Measure.isProbabilityMeasure_map`",
                "Unknown constant `Measure.isProbabilityMeasure_map`",
                "Unknown identifier `isProbabilityMeasure_map`",
            )
        ):
            edits_by_file.setdefault(sp, []).append((lno, col, "prob_measure_map"))
        elif "Function expected at" in body and re.search(r"term has type\s+Set\b", body):
            edits_by_file.setdefault(sp, []).append((lno, col, "set_pred_app"))
        elif "Function expected at" in body:
            edits_by_file.setdefault(sp, []).append((lno, col, "of_set_like_or_linear_equiv"))
        elif m_om := re.search(r"cannot omit referenced section variable `([^`]+)`", body):
            edits_by_file.setdefault(sp, []).append((lno, col, f"cannot_omit:{m_om.group(1)}"))
        elif re.search(r"Invalid argument name `α` for function `(?:_root_\.)?(?:Metric|UniformCompletion)\.[A-Za-z_][\w']*`", body):
            edits_by_file.setdefault(sp, []).append((lno, col, "metric_alpha_to_X"))
        elif "`commutes'` is not a field of structure `AlgEquiv`" in body:
            edits_by_file.setdefault(sp, []).append((lno, col, "algequiv_of_commutes"))
        elif "invalid {...} notation, structure type expected" in body:
            edits_by_file.setdefault(sp, []).append((lno, col, "wfdvd_where_wf"))

    prod_re = re.compile(
        r"\b((?:Finset\.)?(?:prod_le_prod_of_subset_of_one_le|prod_le_prod|prod_le_one|one_le_prod))\b(?!₀)"
    )
    ident_tail = re.compile(r"[\w']")
    total = files = 0
    for path, items in sorted(edits_by_file.items()):
        raw_file = path.read_text(encoding="utf-8", errors="replace")
        has_mvpoly = "MvPolynomial" in raw_file
        lines = raw_file.splitlines(keepends=True)
        changed = False
        seen_line_kind: set[tuple[int, int, str]] = set()
        for lno, col, kind in sorted(set(items), reverse=True):
            if (lno, col, kind) in seen_line_kind or lno < 1 or lno > len(lines):
                continue
            seen_line_kind.add((lno, col, kind))
            txt = lines[lno - 1]
            eol = "\r\n" if txt.endswith("\r\n") else ("\n" if txt.endswith("\n") else "")
            core = txt[: len(txt) - len(eol)] if eol else txt
            if kind == "null_measurable_set":
                if 0 <= col < len(core):
                    end_atom = _consume_lean_atom(core, col)
                    if end_atom > col and not core[end_atom:].startswith(".nullMeasurableSet"):
                        atom = core[col:end_atom]
                        if not atom.endswith(".nullMeasurableSet"):
                            wrapped = f"{atom}.nullMeasurableSet" if (atom.startswith("(") and atom.endswith(")")) or re.fullmatch(r"[\w.']+", atom) else f"({atom}).nullMeasurableSet"
                            lines[lno - 1] = core[:col] + wrapped + core[end_atom:] + eol
                            changed = True
                            total += 1
            elif kind == "multilinear_ringhom" or kind.startswith("coerce_hom:"):
                coercer_fn = kind.split(":", 1)[1] if kind.startswith("coerce_hom:") else "RingHomClass.toRingHom"
                if 0 <= col < len(core) and re.search(r"\bMultilinearMap[ \t]+$", core[:col]):
                    if not core[col:].startswith("(RingHom.id ") and not core[col:].startswith("(_root_.RingHom.id "):
                        end_atom = _consume_lean_atom(core, col)
                        if end_atom > col:
                            atom = core[col:end_atom]
                            lines[lno - 1] = core[:col] + f"(RingHom.id {atom})" + core[end_atom:] + eol
                            changed = True
                            total += 1
                elif kind.startswith("coerce_hom:") and 0 <= col < len(core):
                    end_atom = _consume_lean_atom(core, col)
                    if end_atom > col:
                        atom = core[col:end_atom]
                        inner = atom.lstrip("(")
                        if not inner.startswith(
                            (coercer_fn, f"_root_.{coercer_fn}", "RingHom.id", "_root_.RingHom.id")
                        ):
                            lines[lno - 1] = core[:col] + f"({coercer_fn} {atom})" + core[end_atom:] + eol
                            changed = True
                            total += 1
            elif kind in ("of_set_like_or_linear_equiv", "of_linear_equiv_arity"):
                m_sl = re.search(r"((?:(?:PartialOrder|LE)\.)?\.?ofSetLike[ \t]+)", core) if kind == "of_set_like_or_linear_equiv" else None
                if m_sl and "ofSetLike" in m_sl.group(1):
                    p1 = m_sl.end()
                    e1 = _consume_lean_atom(core, p1)
                    if e1 > p1:
                        p2 = e1
                        while p2 < len(core) and core[p2] in " \t":
                            p2 += 1
                        e2 = _consume_lean_atom(core, p2)
                        if e2 > p2 and (not core[e2:].strip() or core[e2:].lstrip().startswith("--")):
                            lines[lno - 1] = core[:e1] + core[e2:] + eol
                            changed = True
                            total += 1
                else:
                    win_lo = max(0, lno - 3)
                    win_hi = min(len(lines), lno + 4)
                    chunk = "".join(lines[win_lo:win_hi])
                    m_ole = re.search(r"\b(?:AlgEquiv\.)?ofLinearEquiv[ \t\r\n]+", chunk)
                    if m_ole:
                        a1_s = m_ole.end()
                        a1_e = _consume_lean_atom(chunk, a1_s)
                        while a1_e > a1_s and a1_e < len(chunk) and chunk[a1_e] == ".":
                            nxt = _consume_lean_atom(chunk, a1_e + 1)
                            if nxt > a1_e + 1:
                                a1_e = nxt
                            else:
                                break
                        if a1_e > a1_s:
                            a2_s = a1_e
                            while a2_s < len(chunk) and chunk[a2_s] in " \t\r\n":
                                a2_s += 1
                            a2_e = _consume_lean_atom(chunk, a2_s)
                            if a2_e > a2_s:
                                a3_s = a2_e
                                while a3_s < len(chunk) and chunk[a3_s] in " \t\r\n":
                                    a3_s += 1
                                if a3_s < len(chunk) and chunk[a3_s : a3_s + 2] == "<|":
                                    a3_s += 2
                                    while a3_s < len(chunk) and chunk[a3_s] in " \t\r\n":
                                        a3_s += 1
                                    new_chunk = chunk[:a1_e] + " <| " + chunk[a3_s:]
                                    lines[win_lo:win_hi] = new_chunk.splitlines(keepends=True)
                                    changed = True
                                    total += 1
                                elif _consume_lean_atom(chunk, a3_s) > a3_s:
                                    sep_ws = chunk[a1_e:a2_s] or " "
                                    new_chunk = chunk[:a1_e] + sep_ws + chunk[a3_s:]
                                    lines[win_lo:win_hi] = new_chunk.splitlines(keepends=True)
                                    changed = True
                                    total += 1
                    elif m_srl := re.search(r"\bContinuousLinearMap\.smulRightL[ \t\r\n]+", chunk):
                        k_s = m_srl.end()
                        k_e = _consume_lean_atom(chunk, k_s)
                        if k_e > k_s:
                            e_s = k_e
                            while e_s < len(chunk) and chunk[e_s] in " \t\r\n":
                                e_s += 1
                            e_e = _consume_lean_atom(chunk, e_s)
                            k_atom = chunk[k_s:k_e]
                            e_atom = chunk[e_s:e_e] if e_e > e_s else ""
                            if e_e > e_s and e_atom != k_atom:
                                new_chunk = chunk[:k_e] + f" {k_atom} {k_atom}" + chunk[k_e:]
                                lines[win_lo:win_hi] = new_chunk.splitlines(keepends=True)
                                changed = True
                                total += 1
            elif kind == "set_of_pred":
                if 0 <= col < len(core) and re.search(r":=[ \t]*$", core[:col]):
                    rhs = core[col:]
                    if (
                        rhs.strip()
                        and "--" not in rhs
                        and "/-" not in rhs
                        and not rhs.lstrip().startswith(("Set.ofPred", "setOf", "by", "fun", "match", "do"))
                        and not re.search(r"\bwhere\s*$", rhs)
                    ):
                        lines[lno - 1] = core[:col] + f"Set.ofPred ({rhs.strip()})" + eol
                        changed = True
                        total += 1
            elif kind == "finset_prod_mono0":
                win_start = max(0, col)
                mp = prod_re.search(core, win_start)
                if mp:
                    lines[lno - 1] = core[: mp.end(1)] + "₀" + core[mp.end(1) :] + eol
                    changed = True
                    total += 1
            elif kind in ("mvpoly_coeff_qual", "mvpoly_coeff_short"):
                if kind == "mvpoly_coeff_short" and not has_mvpoly:
                    continue
                for tok in ("MvPolynomial.coeff", "coeff") if kind == "mvpoly_coeff_qual" else ("coeff",):
                    end_c = col + len(tok)
                    if 0 <= col and core[col:end_c] == tok and not ident_tail.match(core[end_c : end_c + 1]):
                        if col == 0 or core[col - 1] != ".":
                            lines[lno - 1] = core[:col] + "(fun m p => AddMonoidAlgebra.coeff p m)" + core[end_c:] + eol
                            changed = True
                            total += 1
                            break
            elif kind == "prob_measure_map":
                for tok in (
                    "MeasureTheory.Measure.isProbabilityMeasure_map",
                    "Measure.isProbabilityMeasure_map",
                    "isProbabilityMeasure_map",
                ):
                    end_c = col + len(tok)
                    if 0 <= col and core[col:end_c] == tok and not ident_tail.match(core[end_c : end_c + 1]):
                        if col == 0 or core[col - 1] != ".":
                            repl_pm = "(fun hf => (_root_.MeasureTheory.Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance)"
                            lines[lno - 1] = core[:col] + repl_pm + core[end_c:] + eol
                            changed = True
                            total += 1
                            break
            elif kind == "set_pred_app":
                if 0 <= col < len(core):
                    end_atom = _consume_lean_atom(core, col)
                    if end_atom > col and not core[col:].startswith("(_root_.Set.Mem "):
                        atom = core[col:end_atom]
                        lines[lno - 1] = core[:col] + f"(_root_.Set.Mem {atom})" + core[end_atom:] + eol
                        changed = True
                        total += 1
            elif kind.startswith("cannot_omit:"):
                var_n = kind.split(":", 1)[1]
                # Lean v4.38 reports `cannot omit referenced section variable` on the `omit ... in` line OR on the
                # declaration line right below it; scan `lno - 1` up to `max(0, lno - 6)`.
                for om_idx in range(lno - 1, max(-1, lno - 7), -1):
                    om_raw = lines[om_idx]
                    om_eol = "\r\n" if om_raw.endswith("\r\n") else ("\n" if om_raw.endswith("\n") else "")
                    om_core = om_raw[: len(om_raw) - len(om_eol)] if om_eol else om_raw
                    m_line = re.match(r"^([ \t]*)omit\b(.*)\bin([ \t]*(?:--.*)?)$", om_core)
                    if not m_line:
                        continue
                    indent_s, mid_s, tail_s = m_line.group(1), m_line.group(2), m_line.group(3)
                    if "✝" in var_n:
                        lines[om_idx] = om_eol
                        changed = True
                        total += 1
                        break
                    cleaned_mid = re.sub(
                        rf"\[[ \t]*{re.escape(var_n)}\b[^\]]*\]|(?<![\w.']){re.escape(var_n)}(?![\w.'])",
                        " ",
                        mid_s,
                    )
                    if cleaned_mid != mid_s:
                        if cleaned_mid.strip():
                            norm_mid = " ".join(cleaned_mid.split())
                            lines[om_idx] = f"{indent_s}omit {norm_mid} in{tail_s}{om_eol}"
                        else:
                            lines[om_idx] = om_eol
                        changed = True
                        total += 1
                        break
            elif kind == "metric_alpha_to_X":
                m_ax = re.search(r"\bα([ \t]*:=)", core[max(0, col - 4) : min(len(core), col + 16)])
                if m_ax:
                    base_off = max(0, col - 4) + m_ax.start()
                    lines[lno - 1] = core[:base_off] + "X" + core[base_off + 1 :] + eol
                    changed = True
                    total += 1
            elif kind == "algequiv_of_commutes":
                m_ae = re.search(r"\{[ \t]*([^{};,\n]+?)[ \t]+with[ \t]+commutes'[ \t]*:=[ \t]*([^{};\n]+?)[ \t]*\}", core)
                if m_ae:
                    e_expr, c_expr = m_ae.group(1).strip(), m_ae.group(2).strip()
                    repl_ae = f"AlgEquiv.ofCommutes ({e_expr}) ({c_expr})"
                    lines[lno - 1] = core[: m_ae.start()] + repl_ae + core[m_ae.end() :] + eol
                    changed = True
                    total += 1
                elif _rewrite_multiline_algequiv_commutes(lines, lno):
                    changed = True
                    total += 1
            elif kind == "wfdvd_where_wf":
                if "WfDvdMonoid" in core and re.search(r"\bwhere[ \t]*$", core) and lno < len(lines):
                    m_wf = re.match(r"^[ \t]+wf[ \t]*:=(.*)$", lines[lno].rstrip("\r\n"))
                    if m_wf:
                        lines[lno - 1] = re.sub(r"[ \t]*\bwhere[ \t]*$", f" :={m_wf.group(1)}", core) + eol
                        del lines[lno]
                        changed = True
                        total += 1
        if changed:
            path.write_text("".join(lines), encoding="utf-8")
            files += 1
    return total, files


def fix_dfunlike_named_f(lib: Path, log: str) -> tuple[int, int]:
    """Strip `(<arg> := ...)` -> `(...)` at exact positions where Lean >= v4.36 reports `Invalid argument name '<arg>' for function 'DFunLike.coe'`."""
    by_file: dict[Path, set[tuple[int, int, str]]] = {}
    for ln in log.splitlines():
        m = DFUNLIKE_NAMED_F_AT.match(ln)
        if m:
            safe_path = _safe_lib_file(lib, m.group(1))
            if safe_path is not None:
                by_file.setdefault(safe_path, set()).add((int(m.group(2)), int(m.group(3)), m.group(4)))
    total = files = 0
    for path, locs in sorted(by_file.items()):
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines(keepends=True)
        changed = False
        for line_no, col, arg_name in sorted(locs, reverse=True):
            idx = line_no - 1
            if idx < 0 or idx >= len(lines):
                continue
            txt = lines[idx]
            named_re = re.compile(rf"\b{re.escape(arg_name)}[ \t]*:=[ \t]*")
            win_start = max(0, col - 4)
            m_f = named_re.search(txt, win_start, min(len(txt), col + len(arg_name) + 16))
            if m_f and m_f.start() > 0 and txt[m_f.start() - 1] in "(, \t":
                if arg_name == "α" and "UniformCompletion." in txt[: m_f.start()]:
                    lines[idx] = txt[: m_f.start()] + "X := " + txt[m_f.end() :]
                elif "DFunLike.coe" not in txt and txt[m_f.start() - 1] == "(":
                    end_grp = _consume_lean_atom(txt, m_f.start() - 1)
                    if end_grp > m_f.end():
                        pre_s = m_f.start() - 1
                        while pre_s > 0 and txt[pre_s - 1] in " \t" and (end_grp >= len(txt) or txt[end_grp] in " \t).,\r\n"):
                            pre_s -= 1
                        lines[idx] = txt[:pre_s] + txt[end_grp:]
                    else:
                        lines[idx] = txt[: m_f.start()] + txt[m_f.end() :]
                else:
                    lines[idx] = txt[: m_f.start()] + txt[m_f.end() :]
                changed = True
                total += 1
        if changed:
            path.write_text("".join(lines), encoding="utf-8")
            files += 1
    return total, files


def fix_declaration_options(lib: Path, log: str, include_defeq_compat: bool = False, skip_paths: set[Path] | None = None) -> tuple[int, int]:
    """Prepend whitelisted `set_option ... in` directives to top-level declarations hitting v4.38 heartbeat or transparency regressions."""
    import portfolio as _pf

    skip = skip_paths or set()
    hb_by_file: dict[Path, set[int]] = {}
    rd_by_file: dict[Path, set[int]] = {}
    nc_by_file: dict[Path, set[int]] = {}
    de_by_file: dict[Path, set[int]] = {}
    for ln in log.splitlines():
        m_hb = HEARTBEAT_TIMEOUT_AT.match(ln)
        if m_hb:
            sp = _safe_lib_file(lib, m_hb.group(1))
            if sp is not None and sp not in skip:
                hb_by_file.setdefault(sp, set()).add(int(m_hb.group(2)))
            continue
        m_rd = RECDEPTH_TIMEOUT_AT.match(ln)
        if m_rd:
            sp = _safe_lib_file(lib, m_rd.group(1))
            if sp is not None and sp not in skip:
                rd_by_file.setdefault(sp, set()).add(int(m_rd.group(2)))
            continue
        m_nc = NONCOMPUTABLE_ERR_AT.match(ln)
        if m_nc:
            sp = _safe_lib_file(lib, m_nc.group(1))
            if sp is not None and sp not in skip:
                nc_by_file.setdefault(sp, set()).add(int(m_nc.group(2)))
            continue
        if include_defeq_compat:
            m_de = DEFEQ_COMPAT_ERR_AT.match(ln)
            if m_de:
                sp = _safe_lib_file(lib, m_de.group(1))
                if sp is not None and sp not in skip:
                    de_by_file.setdefault(sp, set()).add(int(m_de.group(2)))
    all_paths = sorted(set(hb_by_file) | set(rd_by_file) | set(nc_by_file) | set(de_by_file))
    total = files = 0
    nc_decl_kw = re.compile(
        r"^([ \t]*(?:@\[[^\]]*\][ \t]*)*)((?:(?:public|private|protected)[ \t]+)*)((?:(?:unsafe|partial|nonrec|scoped|local)[ \t]+)*)(def|abbrev|instance)\b",
        re.M,
    )
    for path in all_paths:
        raw = path.read_text(encoding="utf-8", errors="replace")
        eol = "\r\n" if "\r\n" in raw else "\n"
        lines = raw.split("\n")
        if lines and lines[-1] == "":
            lines = lines[:-1]
            had_trailing_nl = True
        else:
            had_trailing_nl = False
        plain = [ln.rstrip("\r") for ln in lines]
        bl = _pf.blocks(plain)
        edits_by_block: dict[tuple[int, int], list[str]] = {}
        nc_blocks: set[tuple[int, int]] = set()
        for err_ln in hb_by_file.get(path, ()):
            b = next((b for b in bl if b[0] <= err_ln <= b[1]), None)
            if b is not None:
                edits_by_block.setdefault(b, []).extend(
                    ["set_option maxHeartbeats 6400000 in", "set_option synthInstance.maxHeartbeats 1600000 in"]
                )
        for err_ln in rd_by_file.get(path, ()):
            b = next((b for b in bl if b[0] <= err_ln <= b[1]), None)
            if b is not None:
                edits_by_block.setdefault(b, []).append("set_option maxRecDepth 32768 in")
        for err_ln in nc_by_file.get(path, ()):
            b = next((b for b in bl if b[0] <= err_ln <= b[1]), None)
            if b is not None:
                nc_blocks.add(b)
        for err_ln in de_by_file.get(path, ()):
            b = next((b for b in bl if b[0] <= err_ln <= b[1]), None)
            if b is not None:
                edits_by_block.setdefault(b, []).append("set_option backward.isDefEq.respectTransparency false in")
        changed = False
        for b in sorted(set(edits_by_block) | nc_blocks, reverse=True):
            s, e = b
            b_txt = "\n".join(plain[s - 1 : e])
            if not TOP_DECL_BLOCK_RE.search(b_txt):
                continue
            if b in nc_blocks and "noncomputable" not in b_txt:
                for rel_i in range(s - 1, e):
                    new_ln, cnt = nc_decl_kw.subn(r"\1\2noncomputable \3\4", plain[rel_i], count=1)
                    if cnt:
                        plain[rel_i] = new_ln
                        changed = True
                        total += 1
                        break
            if b in edits_by_block:
                ctx_lo, ctx_hi = max(0, s - 6), min(len(plain), s + 4)
                ctx_above = "\n".join(plain[ctx_lo:ctx_hi])
                to_add: list[str] = []
                for opt_line in edits_by_block[b]:
                    parts_opt = opt_line.split()
                    opt_key, opt_val = parts_opt[1], parts_opt[2]
                    if opt_key not in ctx_above and opt_line not in to_add:
                        to_add.append(opt_line)
                    elif opt_val.isdigit():
                        want_num = int(opt_val)
                        up_re = re.compile(rf"^([ \t]*set_option[ \t]+{re.escape(opt_key)}[ \t]+)(\d+)\b")
                        for ci in range(ctx_lo, ctx_hi):
                            mu = up_re.match(plain[ci])
                            if mu and int(mu.group(2)) < want_num:
                                plain[ci] = mu.group(1) + str(want_num) + plain[ci][mu.end(2) :]
                                changed = True
                                total += 1
                if to_add:
                    ins_i = s - 1
                    while ins_i > 0:
                        prev_s = plain[ins_i - 1].strip()
                        if not prev_s:
                            break
                        if prev_s.startswith(("--", "@[")) or re.match(r"^(?:omit|include|variable)\b.*\bin$", prev_s):
                            ins_i -= 1
                            continue
                        if prev_s.endswith("-/"):
                            k = ins_i - 1
                            while k >= 0 and "/--" not in plain[k] and "/-!" not in plain[k] and not plain[k].lstrip().startswith("/-"):
                                k -= 1
                            if k >= 0 and plain[k].lstrip().startswith("/--"):
                                ins_i = k
                                continue
                        break
                    plain[ins_i:ins_i] = to_add
                    changed = True
                    total += len(to_add)
        if changed:
            out_txt = eol.join(plain) + (eol if had_trailing_nl else "")
            path.write_text(out_txt, encoding="utf-8")
            files += 1
    return total, files


UMBRELLA_ROOTS = ("Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible", "LeanSearchClient", "ImportGraph")
UMBRELLA_IMPORTS = ["Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets"]


def normalize_imports(lib: Path, roots: list[str], lean_path: str = "") -> dict:
    """Replace each file's imports of the umbrella packages' modules by the umbrella imports (the first replaced line's
    `public`/`meta` prefix is kept); every other import (the library's own, other packages) is untouched. An umbrella is only
    imported if its root module exists on `lean_path` (ProofWidgets has no root olean in some builds)."""
    umbrellas = UMBRELLA_IMPORTS
    if lean_path:
        dirs = [Path(d) for d in lean_path.split(":") if d]
        umbrellas = [m for m in UMBRELLA_IMPORTS if any((d / f"{m}.olean").exists() for d in dirs)] or ["Mathlib"]
    changed = removed = 0
    for path in lean_files(lib, roots):
        lines = path.read_text().split("\n")
        # the header: up to the first line that is not blank, a comment line, `module`/`prelude` or an import (block comments are skipped whole)
        out, i, first, prefix, dropped, in_block = [], 0, None, "", 0, 0
        while i < len(lines):
            ln = lines[i]
            s = ln.strip()
            if in_block:
                in_block += s.count("/-") - s.count("-/")
                out.append(ln)
            elif s.startswith("/-"):
                in_block = max(1, s.count("/-") - s.count("-/")) if "-/" not in s or s.count("/-") > s.count("-/") else 0
                out.append(ln)
            elif not s or s.startswith("--") or s in ("module", "prelude"):
                out.append(ln)
            else:
                m = IMPORT_LINE.match(ln)
                if not m:
                    break
                mod = m.group("mod")
                if mod.split(".")[0] in UMBRELLA_ROOTS:
                    if first is None:
                        first, prefix = len(out), m.group("pre").replace("import all", "import")
                    dropped += 1
                else:
                    out.append(ln)
            i += 1
        if first is None:
            continue
        keep_prefix = prefix if prefix.strip() else "import "
        # a file of Lean's module system (`module`) exposes what it imports only through `public import`: a private umbrella made
        # `Fact` "imported privately" in every signature of a public section (flt-regular: 6 modules of 26 broke)
        if any(ln.strip() == "module" for ln in out) and "public" not in keep_prefix:
            keep_prefix = "public import "
        ins = [keep_prefix + m for m in umbrellas]
        new = out[:first] + ins + out[first:] + lines[i:]
        if new != lines:
            path.write_text("\n".join(new))
            changed += 1
            removed += dropped
    return {"files_changed": changed, "imports_replaced": removed}


def own_file(lib: Path, mod: str) -> bool:
    """`mod` is a module of the library itself: it has a source file in the library (`P2M.Sol.S_X` is P2M/Sol/S_X.lean; a part in guillemets is one component)."""
    parts = [m.group(0).strip("«»") for m in re.finditer(r"«[^»]*»|[^.]+", mod)]
    # only a file inside the library: a part `..`, `.` or with a slash, or a symlink out of it, is not the library's own module (its import is repaired as before)
    if not parts or any(p in ("", ".", "..") or "/" in p or "\\" in p for p in parts):
        return False
    f = lib.joinpath(*parts[:-1], parts[-1] + ".lean")  # not with_suffix: `1102.4662` would become `1102.lean`
    try:
        return f.is_file() and f.resolve().is_relative_to(lib.resolve())
    except OSError:
        return False


def repair(a: argparse.Namespace) -> None:
    lib = Path(a.lib)
    roots = [r for r in a.roots.split(",") if r]
    log = Path(a.log).read_text(errors="replace")
    moves = json.loads(Path(a.moves).read_text())["moves"] if a.moves and Path(a.moves).exists() else {}
    state_path = Path(a.state)
    state = json.loads(state_path.read_text()) if state_path.exists() else {"replaced": {}}
    summary = {
        "round": a.round,
        "moved_imports": 0,
        "fell_back_to_all": 0,
        "deprecations_fixed": 0,
        "expired_deprecations_fixed": 0,
        "dfunlike_named_f_fixed": 0,
        "v438_api_migrations_fixed": 0,
        "unhandled_zero_alts_fixed": 0,
        "decl_options_added": 0,
        "files_changed": [],
    }

    # 0. deprecations (restricted to files that actually failed so clean modules keep their .olean cache and cannot be broken)
    # and exact-position v4.38 source repairs, BEFORE any import edits shift line numbers
    if a.deprecations:
        error_rels = {
            m.group(1)
            for ln in log.splitlines()
            if (m := re.match(r"^error: (?:\./)*(\S+?\.lean):\d+:", ln))
        }
        n, nfiles = fix_deprecations(lib, log, only_files=error_rels)
        summary["deprecations_fixed"] = n
        if nfiles:
            summary["files_changed"].append(f"({nfiles} files by fix_deprecations)")
        ne, nefiles = fix_expired_deprecations(lib, log)
        summary["expired_deprecations_fixed"] = ne
        if nefiles:
            summary["files_changed"].append(f"({nefiles} files by fix_expired_deprecations)")
        nf, nffiles = fix_dfunlike_named_f(lib, log)
        summary["dfunlike_named_f_fixed"] = nf
        if nffiles:
            summary["files_changed"].append(f"({nffiles} files by fix_dfunlike_named_f)")
        nra, nrafiles = fix_renamed_alternatives(lib, log)
        summary["renamed_alts_fixed"] = nra
        if nrafiles:
            summary["files_changed"].append(f"({nrafiles} files by fix_renamed_alternatives)")
        pre_mig_counts = {
            sp: len(sp.read_text(encoding="utf-8", errors="replace").splitlines())
            for rel in error_rels
            if (sp := _safe_lib_file(lib, rel)) is not None
        }
        nm, nmfiles = fix_v438_api_migrations(lib, log)
        summary["v438_api_migrations_fixed"] = nm
        if nmfiles:
            summary["files_changed"].append(f"({nmfiles} files by fix_v438_api_migrations)")
        shifted_paths = {
            sp
            for sp, old_cnt in pre_mig_counts.items()
            if len(sp.read_text(encoding="utf-8", errors="replace").splitlines()) != old_cnt
        }
        zero_paths = {
            sp
            for ln in log.splitlines()
            if (m := UNHANDLED_ZERO_AT.match(ln)) and (sp := _safe_lib_file(lib, m.group(1))) is not None
        }
        nz, nzfiles = fix_unhandled_zero_alternatives(lib, log)
        summary["unhandled_zero_alts_fixed"] = nz
        if nzfiles:
            summary["files_changed"].append(f"({nzfiles} files by fix_unhandled_zero_alternatives)")
        prior_edits = n + ne + nf + nra + nm + nz
        no, nofiles = fix_declaration_options(
            lib,
            log,
            include_defeq_compat=(a.round >= 2 or prior_edits == 0),
            skip_paths=(zero_paths if nzfiles else set()) | shifted_paths,
        )
        summary["decl_options_added"] = no
        if nofiles:
            summary["files_changed"].append(f"({nofiles} files by fix_declaration_options)")
    # 1. a replacement that a later build found insufficient (the file now has unknown names) becomes `import Mathlib` (or `import Tengoku` in the tree)
    umbrella = "Tengoku" if (lib / "Tengoku.lean").is_file() and not (lib / "Mathlib.lean").is_file() else "Mathlib"
    files_with_unknown = {m.group(1) for m in UNKNOWN.finditer(log)}
    for f, repl in list(state["replaced"].items()):
        if not any(f.endswith(u) or u.endswith(f) for u in files_with_unknown):
            continue
        fallback = {}
        for old, targets in repl.items():
            if targets != [umbrella]:
                fallback.update({t: [umbrella] for t in targets})
                repl[old] = [umbrella]
        p = lib / f
        if fallback and p.exists():
            rewrite_imports(p, fallback)
            summary["fell_back_to_all"] += len(fallback)
            summary["files_changed"].append(f)

    # 2. imports of modules that no longer exist
    mine_set = {r.replace("/", ".") for r in roots} | set(roots)
    dot_prefixes = tuple(m + "." for m in sorted(mine_set))
    per_file: dict[str, dict[str, list[str]]] = {}
    for f, mod in BAD_IMPORT.findall(log):
        if mod in ("Mathlib", "Tengoku") or mod.startswith(dot_prefixes) or mod in mine_set or own_file(lib, mod):
            # the library's own module (under the roots, or in another package of the library: flt-anthropic's P2M.Util and P2M.Sol.*,
            # imported by its Theorems): not built yet or blocked behind a failure, nothing to repair here. Replacing such an import with
            # `import Mathlib` took away P2M.Util's tactics and P2M.Sol's proofs from 828 imports of one shard (flt bump, 5 Nov).
            continue
        mapped_targets = moves.get(mod)
        if umbrella == "Tengoku" and mapped_targets:
            # Never insert a bare `Mathlib.*` import inside `Tengoku/`
            mapped_targets = [t for t in mapped_targets if t.startswith("Tengoku")] or None
        per_file.setdefault(f, {})[mod] = mapped_targets or [umbrella]
    for f, repl in per_file.items():
        p = lib / f
        if not p.exists():
            continue
        done = rewrite_imports(p, repl)
        if done:
            state["replaced"].setdefault(f, {}).update(done)
            summary["moved_imports"] += len(done)
            summary["files_changed"].append(f)

    state_path.write_text(json.dumps(state, indent=1))
    summary["changed"] = bool(
        summary["moved_imports"]
        or summary["fell_back_to_all"]
        or summary["deprecations_fixed"]
        or summary["expired_deprecations_fixed"]
        or summary["dfunlike_named_f_fixed"]
        or summary["v438_api_migrations_fixed"]
        or summary["unhandled_zero_alts_fixed"]
        or summary.get("renamed_alts_fixed", 0)
        or summary["decl_options_added"]
    )
    Path(a.out).write_text(json.dumps(summary, indent=1))
    print(json.dumps({k: v for k, v in summary.items() if k != "files_changed"}))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("repair")
    for f in ("lib", "log", "roots", "state", "out"):
        r.add_argument(f"--{f}", required=True)
    r.add_argument("--moves", default="")
    r.add_argument("--round", type=int, default=1)
    r.add_argument("--deprecations", action="store_true")
    n = sub.add_parser("normalize-imports")
    n.add_argument("--lib", required=True)
    n.add_argument("--roots", required=True)
    n.add_argument("--lean-path", default="", help="only umbrellas whose root olean is on this LEAN_PATH")
    args = ap.parse_args()
    if args.cmd == "normalize-imports":
        print(json.dumps(normalize_imports(Path(args.lib), [r for r in args.roots.split(",") if r], args.lean_path)))
    else:
        repair(args)
