#!/usr/bin/env python3
"""adapters.py KEY LIB ROOTS — library-specific source rewrites that run before the bump builds the library.

Some libraries are written in a dialect of their own: commands that a package of the library defines (Compfiles: `problem`, `determine`,
`snip begin/end`, `problem_file`). The tree does not run a library's code (its allow-list lint refuses `macro`, `elab`, `syntax`), so
such a library could never be intaken: the module does not even parse without the library's command. When a command is, by the library's
own definition, a synonym of a plain Lean command, rewriting it is exact, and what the factory verifies and ships is plain Lean.

An adapter is a function of the source text that returns the source text, for ONE library, with its reason written down next to it
(the library's own source). Anything it does not recognise stays as it is (and fails the build or the lint like before): an adapter
never guesses. Positions are found in code only: comments and string literals are skipped.

  adapters.py KEY LIB ROOTS     rewrite the .lean files of LIB under ROOTS (comma list); prints how many files and rewrites
"""

from __future__ import annotations

import re
import sys
from pathlib import Path


def code_mask(text: str) -> list[bool]:
    """mask[i] is True when text[i] is code: not inside a (nested) block comment, a line comment, a string or an escaped identifier."""
    n = len(text)
    mask = [True] * n
    i = 0
    while i < n:
        if text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            for k in range(i, min(j, n)):
                mask[k] = False
            i = j
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                mask[k] = False
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            for k in range(i, min(j + 1, n)):
                mask[k] = False
            i = j + 1
        elif text[i] == "«":
            j = text.find("»", i + 1)
            j = n if j < 0 else j + 1
            for k in range(i, j):
                mask[k] = False
            i = j
        else:
            i += 1
    return mask


# ── Compfiles (https://github.com/dwrensha/compfiles, ProblemExtraction.lean) ───────────────────────────────────────────────────
# `problem` is a synonym of `theorem` (it elaborates `theorem` with the same modifiers, name, signature and value; the rest only records
# text ranges for "problem extraction"); `determine` is a synonym of `abbrev`; `snip begin` / `snip end` and `problem_file …` only record
# metadata and ranges. None of them changes any declaration, so each is replaced by its plain Lean meaning.
COMPFILES_IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+ProblemExtraction(?:\.[\w.]*)?[ \t]*(?:\n|\Z)", re.M)
COMPFILES_SNIP = re.compile(r"^[ \t]*snip[ \t]+(?:begin|end)[ \t]*(?:\n|\Z)", re.M)
COMPFILES_FILE = re.compile(r"^[ \t]*problem_file\b", re.M)
MODS = r"(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec|unsafe)[ \t]+)*"
COMPFILES_KW = {
    "problem": re.compile(r"^([ \t]*" + MODS + r")problem(?=[ \t]+[^\s:(])", re.M),
    "determine": re.compile(r"^([ \t]*" + MODS + r")determine(?=[ \t]+[^\s:(])", re.M),
}
COMPFILES_REPLACEMENT = {"problem": "theorem", "determine": "abbrev"}


def adapt_compfiles(text: str) -> tuple[str, int]:
    mask = code_mask(text)
    edits: list[tuple[int, int, str]] = []
    for m in COMPFILES_IMPORT.finditer(text):
        if mask[m.start() + len(m.group(0)) - len(m.group(0).lstrip(" \t"))]:
            edits.append((m.start(), m.end(), ""))
    for m in COMPFILES_SNIP.finditer(text):
        if mask[m.start() + len(m.group(0)) - len(m.group(0).lstrip(" \t"))]:
            edits.append((m.start(), m.end(), ""))
    for m in COMPFILES_FILE.finditer(text):
        if not mask[m.end() - 1]:
            continue
        j = m.end()
        while j < len(text) and text[j] in " \t":
            j += 1
        if j < len(text) and text[j] == "{":  # `problem_file { tags := [...] }`: the structure instance, balanced, in code
            depth, k = 0, j
            while k < len(text):
                if mask[k] and text[k] == "{":
                    depth += 1
                elif mask[k] and text[k] == "}":
                    depth -= 1
                    if depth == 0:
                        break
                k += 1
            j = k + 1
        end = text.find("\n", j)
        end = len(text) if end < 0 else end + 1
        if text[j:end].strip():  # something else follows on the line: not the command alone
            continue
        edits.append((m.start(), end, ""))
    for word, rx in COMPFILES_KW.items():
        for m in rx.finditer(text):
            kw = m.end(1)
            if mask[kw]:
                edits.append((kw, kw + len(word), COMPFILES_REPLACEMENT[word]))
    edits.sort(reverse=True)
    last = len(text) + 1
    done = 0
    for s, e, r in edits:
        if e > last:  # overlapping edits: keep the later one only
            continue
        text = text[:s] + r + text[e:]
        last = s
        done += 1
    return text, done


# ── Physlib (https://github.com/leanprover-community/physlib, Physlib/Meta/TODO/Basic.lean) ───────────────────────────────────────
# `TODO "text"` is a command whose elaborator only pushes the text, the module and the line into a private environment extension
# (`todoExtension`, read by the library's own statistics) and attaches term info to the string; it adds no declaration and changes none.
# The module that defines it holds `meta initialize` and `syntax`, which the tree cannot take: every module that imports it was lost with it.
# Without the commands, nothing needs that import.
PHYSLIB_TODO = re.compile(r"^TODO[ \t]+\"", re.M)
PHYSLIB_TODO_IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+Physlib\.Meta\.TODO\.Basic[ \t]*(?:\n|\Z)", re.M)


def adapt_physlib(text: str) -> tuple[str, int]:
    mask = code_mask(text)
    edits: list[tuple[int, int, str]] = []
    for m in PHYSLIB_TODO.finditer(text):
        if not mask[m.start()]:
            continue
        j = m.end()  # just past the opening quote
        while j < len(text) and text[j] != '"':
            j += 2 if text[j] == "\\" else 1
        end = min(len(text), j + 1)
        if text[end : end + 1] == "\n":
            end += 1
        edits.append((m.start(), end, ""))
    for m in PHYSLIB_TODO_IMPORT.finditer(text):
        if mask[m.start() + len(m.group(0)) - len(m.group(0).lstrip(" \t"))]:
            edits.append((m.start(), m.end(), ""))
    edits.sort(reverse=True)
    for s, e, r in edits:
        text = text[:s] + r + text[e:]
    return text, len(edits)


ADAPTERS = {"compfiles": adapt_compfiles, "physlib": adapt_physlib}

# ── LeanArchitect (https://github.com/hanwenzhu/LeanArchitect) ───────────────────────────────────────────────────────────────────
# `Architect` attaches LaTeX blueprint metadata (`@[blueprint …]`, `attribute [blueprint …]`, `blueprint_comment /-- … -/`) to plain
# Lean declarations; its package defines `initialize` and `elab`, so vendor_deps refuses to vendor it and the tree's content lint strips
# `blueprint` at bundle time anyway. Removing `import Architect*`, `blueprint_comment` and `blueprint` attributes before the build lets
# libraries (and vendored dependencies such as PrimeNumberTheoremAnd) compile without running LeanArchitect's elaborators.
ARCHITECT_IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+Architect(?:\.[\w.]*)?[ \t]*(?:\n|\Z)", re.M)
ARCHITECT_COMMENT = re.compile(r"^[ \t]*blueprint_comment[ \t]*/--", re.M)
_ATTR_OPEN = re.compile(r"@\[|^[ \t]*(?:(?:scoped|local)[ \t]+)?attribute[ \t]*\[", re.M)


def has_architect_import(text: str) -> bool:
    if "Architect" not in text:
        return False
    mask = code_mask(text)
    for m in ARCHITECT_IMPORT.finditer(text):
        pos = m.start() + len(m.group(0)) - len(m.group(0).lstrip(" \t"))
        if pos < len(mask) and mask[pos]:
            return True
    return False


def _attr_spans(text: str, mask: list[bool], a: int, b: int) -> list[tuple[int, int]]:
    spans, start, depth = [], a, 0
    for k in range(a, b):
        if not mask[k]:
            continue
        depth += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(text[k], 0)
        if text[k] == "," and depth == 0:
            spans.append((start, k))
            start = k + 1
    spans.append((start, b))
    return [(x, y) for x, y in spans if text[x:y].strip()]


def _attr_head_name(text: str, mask: list[bool], a: int, b: int) -> str:
    code = "".join(text[k] if mask[k] else " " for k in range(a, b)).strip().lstrip("-")
    words = code.split()
    while words and words[0] in ("scoped", "local"):
        words = words[1:]
    if not words:
        return ""
    head = re.split(r"[\s(\[{]", words[0], maxsplit=1)[0]
    return head.rstrip("↓←!")


def adapt_architect(text: str) -> tuple[str, int]:
    if "Architect" not in text and "blueprint" not in text:
        return text, 0
    mask = code_mask(text)
    edits: list[tuple[int, int, str]] = []
    for m in ARCHITECT_IMPORT.finditer(text):
        pos = m.start() + len(m.group(0)) - len(m.group(0).lstrip(" \t"))
        if pos < len(mask) and mask[pos]:
            edits.append((m.start(), m.end(), ""))
    for m in ARCHITECT_COMMENT.finditer(text):
        pos = m.start() + len(m.group(0)) - len(m.group(0).lstrip(" \t"))
        if pos >= len(mask) or not mask[pos]:
            continue
        # m.end() is just past `/--`; balance nested `/- ... -/` to find closing `-/`
        depth, j = 1, m.end()
        while j < len(text) and depth:
            if text.startswith("/-", j):
                depth, j = depth + 1, j + 2
            elif text.startswith("-/", j):
                depth, j = depth - 1, j + 2
            else:
                j += 1
        if depth == 0:
            while j < len(text) and text[j] in " \t":
                j += 1
            if j < len(text) and text[j] == "\n":
                j += 1
            edits.append((m.start(), j, ""))
    for m in _ATTR_OPEN.finditer(text):
        start_kw = m.start() if m.group(0).startswith("@") else m.start() + len(m.group(0)) - len(m.group(0).lstrip(" \t"))
        if start_kw >= len(mask) or not mask[start_kw]:
            continue
        i, depth = m.end(), 1
        while i < len(text) and depth:
            if mask[i]:
                depth += {"[": 1, "]": -1}.get(text[i], 0)
            i += 1
        if depth:
            continue
        spans = _attr_spans(text, mask, m.end(), i - 1)
        gone = [(a, b) for a, b in spans if _attr_head_name(text, mask, a, b) == "blueprint"]
        if not gone:
            continue
        keep = [text[a:b].strip() for a, b in spans if (a, b) not in gone]
        if keep:
            edits.append((m.end(), i - 1, ", ".join(keep)))
        elif m.group(0).startswith("@"):
            line_start = text.rfind("\n", 0, m.start()) + 1
            end = i
            while end < len(text) and text[end] in " \t":
                end += 1
            if text[line_start : m.start()].strip() == "" and (end == len(text) or text[end] == "\n"):
                edits.append((line_start, min(len(text), end + 1), ""))
            else:
                edits.append((m.start(), end, ""))
        else:
            nxt = re.compile(r"\n(?=\S)").search(text, i)
            edits.append((m.start(), nxt.start() + 1 if nxt else len(text), ""))
    if not edits:
        return text, 0
    edits.sort(reverse=True)
    last = len(text) + 1
    done = 0
    for s, e, r in edits:
        if e > last:
            continue
        text = text[:s] + r + text[e:]
        last = s
        done += 1
    return text, done


def adapt_library(key: str, lib: Path, roots: list[str]) -> tuple[int, int]:
    """Rewrite the library's files in place; returns (files changed, rewrites)."""
    fn = ADAPTERS.get(key)
    paths = []
    for r in roots:
        if (lib / f"{r}.lean").is_file():
            paths.append(lib / f"{r}.lean")
        if (lib / r).is_dir():
            paths += sorted(p for p in (lib / r).rglob("*.lean") if p.is_file())
    use_architect = any(
        "Architect" in (lib / mf).read_text(encoding="utf-8", errors="replace")
        for mf in ("lake-manifest.json", "lakefile.toml", "lakefile.lean")
        if (lib / mf).is_file()
    ) or any(has_architect_import(p.read_text(encoding="utf-8", errors="replace")) for p in paths)
    if fn is None and not use_architect:
        return 0, 0
    files, total = 0, 0
    for p in paths:
        old = p.read_text(encoding="utf-8")
        new, n = old, 0
        if fn is not None:
            new, k = fn(new)
            n += k
        if use_architect:
            new, k = adapt_architect(new)
            n += k
        if new != old:
            p.write_text(new, encoding="utf-8")
            files += 1
            total += n
    return files, total


if __name__ == "__main__":
    key, lib, roots = sys.argv[1], Path(sys.argv[2]), [r for r in sys.argv[3].split(",") if r]
    f, n = adapt_library(key, lib, roots)
    print(f"adapters[{key}]: {n} rewrites in {f} files" if (key in ADAPTERS or n) else f"adapters[{key}]: none registered")
