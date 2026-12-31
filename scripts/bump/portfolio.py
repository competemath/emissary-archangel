#!/usr/bin/env python3
"""portfolio.py — give every theorem whose PROOF failed after a bump one more chance, with Lean's own automation.

A bumped library's remaining errors are mostly proofs that no longer close: a `simp` set that changed, a lemma whose
statement was reformulated, an `omega` that now needs a hint. The statement is untouched, the theorem's meaning is the same,
and Lean's general-purpose tactics (`grind`, `simp_all`, `aesop`, `omega`, `norm_num`, `positivity`, `linarith`, `decide`,
`tauto`) often prove the very same statement outright. This rewrites such a theorem's proof as

    theorem T <header> := by
      first
      | (grind; done; trace "PORTFOLIO grind")
      | (simp_all; done; trace "PORTFOLIO simp_all")
      | …

and the next build keeps whichever succeeds. Only the proof after the header's own `:=` is replaced, never the header, and
only for a theorem all of whose errors are of the proof-behaviour kind (unsolved goals, a tactic that made no progress or
failed); an error in the statement, an unknown name or a type mismatch is not something a hammer fixes.

Before the hammer, one exact repair: `no goals to be solved` means a tactic after the goal was already closed (a simp set that
now proves more); the tactic is deleted (a whole line, or a `; tac` / `<;> tac` tail), nothing else changes.

Nothing here decides correctness: the kernel checks the new proof, and gate2_batch.py then compares the STATEMENT with the
original's. The rewritten proof is recorded in the repair report so it can be audited (a tactic proof replaces a human's).

  portfolio.py apply --lib DIR --log build.log --out report.json [--tactics grind,simp_all,...]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from collections import defaultdict
from pathlib import Path

ERROR = re.compile(r"^error: (?:\./)*(\S+?\.lean):(\d+):(\d+): (.*)$")
# proof behaviour: the statement elaborated, the proof did not close
PROOF_ERROR = re.compile(
    r"unsolved goals|simp made no progress|`simp` made no progress|linarith failed|omega could not|`omega`|failed to prove|rewrite.* failed|Tactic `\w+` failed|"
    r"did not find (?:an )?instance of the pattern|motive is not type correct|ring failed|ring_nf failed|norm_num failed|positivity failed|aesop: failed|"
    r"`?simp`? failed|The rfl tactic failed|decide failed|nlinarith failed|failed to synthesize.*(?:Decidable)|No goals to be solved|error: no goals|"
    r"extensionality tactic|No applicable extensionality theorem|not a positivity goal|gcongr|linear_combination|field_simp|fun_prop|measurability|continuity",
    re.I,
)
TACTICS = ["grind", "simp_all", "aesop", "omega", "norm_num", "positivity", "linarith", "decide", "tauto", "(ext; rfl)", "(ext; simp)"]
CORE_TACTICS = frozenset({"grind", "simp_all", "omega", "decide", "(ext; rfl)", "(ext; simp)"})
_OPT_TACTIC_IMPORT_SUBSTR = {
    "aesop": ("Aesop",),
    "norm_num": ("NormNum",),
    "positivity": ("Positivity",),
    "linarith": ("Linarith",),
    "tauto": ("Tauto",),
}
_HEADER_IMP_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.«»]+)\s*$")


def _tactics_for_file(lines: list[str], tactics: list[str]) -> list[str]:
    """Filter default Mathlib/Aesop tactics to those whose syntax is imported by `lines` so `first | ...`
    never fails to parse with `unknown tactic` in selective-import (`module` / `faithful`) files."""
    imps: list[str] = []
    in_blk = 0
    for ln in lines:
        s = ln.strip()
        if in_blk:
            in_blk += s.count("/-") - s.count("-/")
            continue
        if s.startswith("/-"):
            if "-/" not in s or s.count("/-") > s.count("-/"):
                in_blk = max(1, s.count("/-") - s.count("-/"))
            continue
        if not s or s.startswith("--") or s in ("module", "prelude"):
            continue
        m = _HEADER_IMP_RE.match(ln)
        if not m:
            break
        imps.append(m.group(1))
    if not imps:
        return tactics
    if any(
        im in ("Mathlib", "Tengoku", "Mathlib.Tactic", "Tengoku.Seed", "Tengoku.Seed.Tactic")
        for im in imps
    ):
        return tactics
    out: list[str] = []
    for t in tactics:
        req = _OPT_TACTIC_IMPORT_SUBSTR.get(t)
        if req is None or t in CORE_TACTICS or any(any(sub in im for sub in req) for im in imps):
            out.append(t)
    return out or [t for t in tactics if t in CORE_TACTICS] or tactics
COMMAND_START = re.compile(
    r"^(?:@\[|/--|/-!|/-|--|theorem\b|lemma\b|def\b|abbrev\b|instance\b|structure\b|class\b|inductive\b|opaque\b|axiom\b|example\b|namespace\b|section\b|end\b|open\b|variable\b|"
    r"universe\b|set_option\b|attribute\b|#|macro\b|macro_rules\b|syntax\b|notation\b|infix|prefix\b|postfix\b|elab\b|mutual\b|noncomputable\b|private\b|protected\b|"
    r"local\b|scoped\b|omit\b|include\b|deriving\b|export\b|initialize\b|unsafe\b|partial\b|nonrec\b|public\b|meta\b|import\b|module\b|compile_inductive\b|alias\b|irreducible_def\b|"
    r"lemma\b|proof_wanted\b|assert_not_exists\b|run_cmd\b|add_decl_doc\b)"
)
DECL_KW = re.compile(r"^(?:(?:private|protected|noncomputable|nonrec|public|scoped|local|meta)\s+)*(theorem|lemma)\s+")
BLOCK_THM_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec|public|scoped|local|meta)[ \t]+)*(theorem|lemma)[ \t]+",
    re.M,
)


def header_end(text: str, start: int = 0) -> int:
    """Index of the `:=` that ends a declaration's header: outside brackets, strings and comments; -1 if it has none (`| pat => …`)."""
    depth, i, n = 0, start, len(text)
    while i < n:
        c = text[i]
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text.startswith("/-", i):
            j = text.find("-/", i + 2)
            i = n if j < 0 else j + 2
            continue
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
        elif c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and text.startswith(":=", i):
            return i
        i += 1
    return -1


LET_HAVE = re.compile(r"(?<![\w.'])(?:let|have)(?![\w'.])")
LET_HAVE_I = re.compile(r"(?<![\w.'])(?:letI|haveI|let|have)(?![\w'.])")
WHERE = re.compile(r"(?<![\w.'])where(?![\w'.])")


def statement_end(text: str, start: int = 0, include_letI: bool = False) -> int:
    """Like header_end, for a statement that is to be SHOWN whole: a `:=` that belongs to a `let`/`have` inside the statement (`: let S := f x; S ≤ 1`)
    is not the end of it (header_end stops there: 36 of 8,352 manifest statements ended at `let f'`). A proof written as a structure instance has no `:=` before its
    first field (`theorem t : A ↔ B where\\n  mp h := …`): the top-level `where` ends the statement there, not the `:=` of `mp` (zflean `ZFSet.sep_empty_iff`: the record kept `where\\n  mp h`)."""
    lh = LET_HAVE_I if include_letI else LET_HAVE
    depth, pending, i, n = 0, 0, start, len(text)
    while i < n:
        c = text[i]
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text.startswith("/-", i):
            j = text.find("-/", i + 2)
            i = n if j < 0 else j + 2
            continue
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
        elif c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and (m := lh.match(text, i)):
            pending += 1
            i = m.end()
            continue
        elif depth == 0 and not pending and WHERE.match(text, i):
            return i
        elif depth == 0 and text.startswith(":=", i):
            if pending:
                pending -= 1
            else:
                return i
        i += 1
    return -1


def _is_lead_in_segment(lines: list[str], s: int, e: int) -> bool:
    """Whether `lines[s-1:e]` is a standalone `/-- … -/` docstring or `@[…]` attribute segment that belongs to the command below it."""
    first = lines[s - 1]
    if first.startswith("/--") and not first.startswith("/--/"):
        seg = "\n".join(lines[s - 1 : e])
        close = seg.find("-/", 3)
        return close < 0 or not seg[close + 2 :].strip()
    if first.startswith("@["):
        seg = "\n".join(lines[s - 1 : e]).strip()
        i, n, end = 0, len(seg), 0
        while i < n:
            if seg[i].isspace():
                i += 1
                continue
            if not seg.startswith("@[", i):
                break
            depth, in_str = 0, False
            while i < n:
                ch = seg[i]
                if in_str:
                    if ch == "\\":
                        i += 1
                    elif ch == '"':
                        in_str = False
                elif ch == '"':
                    in_str = True
                elif ch == "[":
                    depth += 1
                elif ch == "]":
                    depth -= 1
                    if depth == 0:
                        i += 1
                        break
                i += 1
            else:
                return False
            end = i
        return end > 0 and not seg[end:].strip()
    return False


def _is_carry_comment_or_prefix(lines: list[str], s: int, e: int) -> bool:
    """Once a `/-- … -/` docstring or `@[…]` attribute has started `carry`, keep `carry` attached across
    any intervening `--` line comments or `omit`/`include`/`variable ... in` lines before the declaration."""
    non_empty = [ln.strip() for ln in lines[s - 1 : e] if ln.strip()]
    if not non_empty:
        return True
    if all(ln.startswith("--") for ln in non_empty):
        return True
    joined = " ".join(non_empty)
    if re.match(r"^(?:omit|include|variable)\b.*\bin$", joined):
        return True
    return False


def blocks(lines: list[str]) -> list[tuple[int, int]]:
    """(first, last) 1-based lines of every top-level command: a column-0 line that starts a command ends the previous one."""
    starts = [i + 1 for i, ln in enumerate(lines) if ln and not ln[0].isspace() and COMMAND_START.match(ln)]
    out = []
    for k, s in enumerate(starts):
        e = (starts[k + 1] - 1) if k + 1 < len(starts) else len(lines)
        out.append((s, e))
    # a docstring or attribute line belongs to the declaration after it: merge a `/--`/`@[` block into the next one
    merged, carry = [], None
    for s, e in out:
        if _is_lead_in_segment(lines, s, e) or (carry is not None and _is_carry_comment_or_prefix(lines, s, e)):
            carry = s if carry is None else carry
            continue
        merged.append((carry if carry is not None else s, e))
        carry = None
    if carry is not None and out:
        merged.append((carry, out[-1][1]))
    return merged


def _theorem_assign_pos(lines: list[str], block: tuple[int, int]) -> tuple[int, int, int] | None:
    """Return `(offset_in_block_text, 1_based_line, 0_based_col)` of a theorem/lemma's top-level `:=` (skipping `let`/`have`/`letI`/`haveI` inside the statement), or None."""
    s, e = block
    text = "\n".join(lines[s - 1 : e])
    m = BLOCK_THM_RE.search(text)
    if not m:
        return None
    he = statement_end(text, m.start(), include_letI=True)
    if he < 0 or text[he : he + 2] != ":=":
        return None
    prefix = text[:he]
    he_line = s + prefix.count("\n")
    last_nl = prefix.rfind("\n")
    he_col = he if last_nl < 0 else (he - last_nl - 1)
    return he, he_line, he_col


def rewrite(lines: list[str], block: tuple[int, int], tactics: list[str]) -> tuple[list[str], str] | None:
    s, e = block
    pos = _theorem_assign_pos(lines, block)
    if pos is None:
        return None
    he, _, _ = pos
    text = "\n".join(lines[s - 1 : e])
    body = text[he + 2 :].strip()
    if body.startswith("by") is False and "\n" not in body and len(body) > 200:
        return None
    # each alternative must CLOSE the goal (`done`): `simp_all` or `norm_num` that merely makes progress would otherwise be
    # taken by `first` and starve the alternatives after it. The `trace` says, in the build log, which one succeeded.
    new_proof = ":= by\n" + alternatives("  ", tactics)
    head = text[:he].rstrip()
    trailing = len(text) - len(text.rstrip("\n"))
    new = head + " " + new_proof + ("\n" * trailing)
    return lines[: s - 1] + new.split("\n")[: -trailing or None] + ([""] * trailing if trailing else []) + lines[e:], text[he:].strip()


def _trace_tag(tactic: str) -> str:
    return re.sub(r"\W+", "_", tactic).strip("_") or "tac"


def alternatives(ind: str, tactics: list[str]) -> str:
    """`first | … | …` at indentation `ind`. Each alternative must CLOSE every remaining goal (`all_goals … ; done`): a `simp_all` or
    `norm_num` that merely makes progress would otherwise be taken by `first` and starve the alternatives after it, and a
    goal left behind by a split would fail the proof. The `trace` (printed only when the alternative succeeded) says which one did."""
    return f"{ind}first\n" + "\n".join(f'{ind}  | (all_goals {t}; done; trace "PORTFOLIO-OK {_trace_tag(t)}")' for t in tactics)


def indent_of(s: str) -> int:
    return len(s) - len(s.lstrip())


def _block_is_tactic_theorem(lines: list[str], block: tuple[int, int] | None, err_line: int) -> bool:
    """True when `block` is a `theorem`/`lemma` whose top-level `:=` precedes `err_line` and enters tactic mode (`by`)."""
    if block is None:
        return True
    pos = _theorem_assign_pos(lines, block)
    if pos is None:
        return False
    he, he_line, _ = pos
    if err_line < he_line:
        return False
    s, e = block
    text = "\n".join(lines[s - 1 : e])
    body = text[he + 2 :].lstrip()
    return bool(re.match(r"by(?![\w'])", body))


def local_edit(lines: list[str], line: int, col: int, msg: str, tactics: list[str], block: tuple[int, int] | None = None) -> bool:
    """Keep what worked, replace what did not, at the place Lean reports:
      `unsolved goals` at a `by` that ends its line, or at a `·` bullet: the block ran, goals are left: close them at the block's end;
      any other proof error at a whole-line tactic: that tactic and the rest of ITS block become the portfolio.
    False when the error is anywhere else (the caller then rewrites the whole proof)."""
    i = line - 1
    if i >= len(lines):
        return False
    if not _block_is_tactic_theorem(lines, block, line):
        return False
    text = lines[i]
    rest = text[col:]
    if re.search(r"unsolved goals", msg):
        if re.fullmatch(r"by\s*", rest):
            base = indent_of(text)
            j = i + 1
            while j < len(lines) and (not lines[j].strip() or indent_of(lines[j]) > base):
                j += 1
            while j > i + 1 and not lines[j - 1].strip():
                j -= 1  # blank lines after the block stay after it
            if j == i + 1:
                return False
            ind = " " * indent_of(lines[i + 1])
            lines[j:j] = alternatives(ind, tactics).split("\n")
            return True
        if rest.startswith(("·", ".")):
            ind = " " * (col + 2)
            j = i + 1
            while j < len(lines) and (not lines[j].strip() or indent_of(lines[j]) >= col + 2):
                j += 1
            while j > i + 1 and not lines[j - 1].strip():
                j -= 1
            lines[j:j] = alternatives(ind, tactics).split("\n")
            return True
        return False
    if col == indent_of(text) and text.strip() and not text.lstrip().startswith(("·", ".", "case", "next", "|", "have", "show", "calc")):
        j = i + 1
        while j < len(lines) and (not lines[j].strip() or indent_of(lines[j]) >= col):
            j += 1
        while j > i + 1 and not lines[j - 1].strip():
            j -= 1
        lines[i:j] = alternatives(" " * col, tactics).split("\n")
        return True
    return False


NO_GOALS = re.compile(r"no goals to be solved|no goals", re.I)


def drop_superfluous(lines: list[str], line: int, col: int) -> bool:
    """Delete the tactic at (line, col) 1-based/0-based when it is a whole line or a `; tac` / `<;> tac` tail. True if deleted."""
    i = line - 1
    if i >= len(lines):
        return False
    text = lines[i]
    indent = len(text) - len(text.lstrip())
    if col == indent and text.strip() and not text.lstrip().startswith(("·", ".", "case", "next", "|")):
        j = i + 1  # continuation lines: more indented than the tactic
        while j < len(lines) and lines[j].strip() and (len(lines[j]) - len(lines[j].lstrip())) > indent:
            j += 1
        del lines[i:j]
        return True
    head = text[:col]
    m = re.search(r"(?:\s*<;>|\s*;)\s*$", head)
    if m and text[col:].strip():
        # the tactic ends at the end of the line, or at the first closing bracket that is not its own (`⟨a, by rw [h]; exact foo⟩`): what closes the enclosing term stays
        # (2026-10-11: lean-pool Exercise113 lost its `⟩` here, the module no longer parsed, and the merge queue rejected the part)
        tail = text[col:]
        depth, end = 0, len(tail)
        for k, ch in enumerate(tail):
            if ch in "([{⟨⦃":
                depth += 1
            elif ch in ")]}⟩⦄":
                if depth == 0:
                    end = k
                    break
                depth -= 1
        lines[i] = head[: m.start()] + tail[end:]
        return True
    return False


def apply(a: argparse.Namespace) -> None:
    lib = Path(a.lib)
    tactics = [t for t in a.tactics.split(",") if t]
    by_file: dict[str, list[tuple[int, int, str]]] = defaultdict(list)
    for ln in Path(a.log).read_text(errors="replace").splitlines():
        m = ERROR.match(ln)
        if m:
            by_file[m.group(1)].append((int(m.group(2)), int(m.group(3)), m.group(4)))
    report = {"files": 0, "theorems_rewritten": 0, "skipped": defaultdict(int), "rewritten": []}
    for f, errs in sorted(by_file.items()):
        path = lib / f
        if not path.exists():
            continue
        lines = path.read_text().split("\n")
        file_tactics = _tactics_for_file(lines, tactics)
        bl = blocks(lines)
        per_block: dict[tuple[int, int], list[str]] = defaultdict(list)
        for line, _, msg in errs:
            b = next((b for b in bl if b[0] <= line <= b[1]), None)
            if b:
                per_block[b].append(msg)
            else:
                report["skipped"]["error_outside_a_declaration"] += 1
        # exact repair first: a tactic with no goal left is deleted, bottom of the file first so line numbers stay valid
        deleted = 0
        for line, col, msg in sorted(errs, reverse=True):
            if NO_GOALS.search(msg) and drop_superfluous(lines, line, col):
                deleted += 1
        if deleted:
            report["superfluous_tactics_deleted"] = report.get("superfluous_tactics_deleted", 0) + deleted
            path.write_text("\n".join(lines))
            report["files"] += 1
            continue  # positions of the other errors moved: the next build reports them again
        # per declaration: all its errors are proof errors; every one fixed in place if it can be, else the whole proof is replaced
        proof_errs: dict[tuple[int, int], list[tuple[int, int, str]]] = defaultdict(list)
        for line, col, msg in errs:
            b = next((b for b in bl if b[0] <= line <= b[1]), None)
            if b:
                proof_errs[b].append((line, col, msg))
        changed = False
        locals_done = 0
        include_term = bool(
            getattr(a, "include_term_proofs", False)
            or os.environ.get("TENGOKU_PORTFOLIO_TERM_PROOFS") == "1"
        )
        plan: list[tuple[tuple[int, int], list[tuple[int, int, str]], bool]] = []
        for b, es in proof_errs.items():
            all_proof_kind = all(PROOF_ERROR.search(m) for _, _, m in es)
            if not all_proof_kind:
                if not include_term:
                    report["skipped"]["not_a_proof_error"] += 1
                    continue
                pos = _theorem_assign_pos(lines, b)
                last_real = b[1]
                while last_real > b[0] and not lines[last_real - 1].strip():
                    last_real -= 1
                strictly_in_proof = pos is not None and all(
                    ((ln > pos[1]) or (ln == pos[1] and col >= pos[2] + 2)) and ln <= last_real
                    for ln, col, _ in es
                )
                if not strictly_in_proof:
                    report["skipped"]["not_a_proof_error"] += 1
                    continue
            plan.append((b, es, all_proof_kind))
        for b, es, allow_local in sorted(plan, reverse=True):  # bottom first: earlier line numbers stay valid
            if allow_local:
                trial = list(lines)
                ok = True
                for line, col, msg in sorted(es, reverse=True):
                    if not local_edit(trial, line, col, msg, file_tactics, block=b):
                        ok = False
                        break
                if ok:
                    lines = trial
                    locals_done += len(es)
                    report["theorems_rewritten"] += 1
                    report["rewritten"].append({"file": f, "line": b[0], "how": "in place", "errors": len(es)})
                    changed = True
                    continue
            r = rewrite(lines, b, file_tactics)
            if r is None:
                report["skipped"]["no_header_end_or_not_a_theorem"] += 1
                continue
            lines, old = r
            report["rewritten"].append({"file": f, "line": b[0], "how": "whole proof", "old_proof": old[:300]})
            report["theorems_rewritten"] += 1
            changed = True
        report["fixed_in_place"] = report.get("fixed_in_place", 0) + locals_done
        if changed:
            path.write_text("\n".join(lines))
            report["files"] += 1
    report["skipped"] = dict(report["skipped"])
    Path(a.out).write_text(json.dumps(report, indent=1))
    report["theorems_rewritten"] = report["theorems_rewritten"]
    print(json.dumps({k: v for k, v in report.items() if k != "rewritten"}))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("apply")
    for f in ("lib", "log", "out"):
        p.add_argument(f"--{f}", required=True)
    p.add_argument("--tactics", default=",".join(TACTICS))
    p.add_argument("--include-term-proofs", action="store_true")
    args = ap.parse_args()
    apply(args)
