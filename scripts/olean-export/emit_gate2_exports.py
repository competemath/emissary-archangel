#!/usr/bin/env python3
"""Streaming corpus-closure + Gate 2 `.names.json` / `.ndjson` stitcher & shadow-diff verifier.

Eliminates union-import OOMs in `setup-source.mjs`:
1. Discovers compiled corpus `.olean` files (including `frugal` rolling parts `<Mod>/_frugal/p000001.olean`)
   under `--lib-dir`, never loading Mathlib or external packages.
2. Invokes `olean-export --imports` and `olean-export --gate2-batch` so each `.olean` (plus `.olean.server`
   and `.olean.private`) is mapped alone and freed (`r.free`) immediately before the next module.
3. Computes exact corpus-side closures `<M>.names.json` (attributing `<Mod>._frugal.p<digits>` constants
   to `<Mod>`) and stitches self-contained, sequentially re-indexed `<M>.ndjson` files for Gate 2.
4. With `--diff-against <stock-exports-dir>`, verifies 0 semantic differences in closures, constant kinds,
   universe arities, metadata flags, and binder-name-invariant kernel expression fingerprints.

Can be driven via `EMISSARY_OLEAN_GATE2_JOB=<json-file>` (used by `setup-source.mjs`) or CLI flags.
"""
from __future__ import annotations

import argparse
from collections import OrderedDict
import hashlib
import json
import os
import re
import subprocess
import sys
from typing import Any

if __package__:
    from .export_modules import classify_non_ascii_components, escaped_module_of_parts, is_plain_lean_ident
else:
    sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
    from export_modules import classify_non_ascii_components, escaped_module_of_parts, is_plain_lean_ident

FRUGAL_PART_RE = re.compile(r"^p\d+$")
TRUE_INTRO_NODE = ("s", ("s", None, "True"), "intro")


def unescaped_parts_of_module(mod: str) -> tuple[str, ...]:
    """Inverse of `escaped_module_of_parts`, matching `moduleComponents` in setup-source.mjs."""
    out: list[str] = []
    cur: list[str] = []
    in_quote = False
    for ch in mod:
        if ch == "«" and not in_quote:
            in_quote = True
        elif ch == "»" and in_quote:
            in_quote = False
        elif ch == "." and not in_quote:
            out.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur or mod.endswith("."):
        out.append("".join(cur))
    return tuple(p for p in out if p != "")


def is_frugal_part(parts: tuple[str, ...]) -> bool:
    return len(parts) >= 3 and parts[-2] == "_frugal" and bool(FRUGAL_PART_RE.match(parts[-1]))


def logical_parts(parts: tuple[str, ...]) -> tuple[str, ...]:
    return parts[:-2] if is_frugal_part(parts) else parts


def logical_module_name(mod: str) -> str:
    return escaped_module_of_parts(logical_parts(unescaped_parts_of_module(mod)))


def has_macro_scopes(node: tuple[Any, ...] | None) -> bool:
    """Match Lean 4 `Lean.Name.hasMacroScopes` (`src/Lean/Data/Name.lean`)."""
    cur = node
    while cur is not None and cur[0] == "n":
        cur = cur[1]
    return cur is not None and cur[0] == "s" and cur[2] in ("_hyg", "_@")


def lean_name_to_str(node: tuple[Any, ...] | None) -> str:
    """Format a structural NameNode identically to Lean's `Name.toString`."""
    if node is None:
        return "[anonymous]"
    escape = not has_macro_scopes(node)
    comps: list[str] = []
    cur = node
    while cur is not None:
        kind, parent, val = cur
        if kind == "n":
            comps.append(str(val))
        else:
            s = str(val)
            if not escape or "»" in s or is_plain_lean_ident(s):
                comps.append(s)
            else:
                comps.append(f"«{s}»")
        cur = parent
    comps.reverse()
    return ".".join(comps)


def parse_dotted_name_node(s: str) -> tuple[Any, ...] | None:
    """Parse a `Name.toString` string into a structural NameNode (matching `parseDottedName` in Gate2.lean)."""
    if not s or s == "[anonymous]":
        return None
    node: tuple[Any, ...] | None = None
    part: list[str] = []
    quoted = False
    was_quoted = False

    def push_part(cur: tuple[Any, ...] | None, text: str, q: bool) -> tuple[Any, ...]:
        if not q and text and text.isascii() and text.isdigit():
            return ("n", cur, int(text))
        return ("s", cur, text)

    for ch in s:
        if ch == "«" and not quoted:
            quoted = True
            was_quoted = True
        elif ch == "»" and quoted:
            quoted = False
        elif ch == "." and not quoted:
            node = push_part(node, "".join(part), was_quoted)
            part = []
            was_quoted = False
        else:
            part.append(ch)
    return push_part(node, "".join(part), was_quoted)


def _safe_cache_stem(parts: tuple[str, ...]) -> str:
    raw = "/".join(parts)
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:12]
    slug = re.sub(r"[^A-Za-z0-9._-]+", "_", ".".join(parts))[:96].strip("._-") or "mod"
    return f"{slug}-{digest}"


def _atomic_write_text(dest_path: str, content: str) -> None:
    tmp_path = f"{dest_path}.tmp-{os.getpid()}"
    with open(tmp_path, "w", encoding="utf-8") as f:
        f.write(content)
    os.replace(tmp_path, dest_path)


def _validate_executable(path: str) -> str:
    real = os.path.realpath(path)
    if not os.path.isfile(real) or not os.access(real, os.X_OK):
        raise SystemExit(f"emit_gate2_exports: exporter binary is not executable: {real}")
    return real


def _run_exporter(exporter_bin: str, flag: str, list_path: str) -> str:
    if flag not in ("--imports", "--batch", "--gate2-batch"):
        raise ValueError(f"unsupported exporter flag: {flag}")
    exe = _validate_executable(exporter_bin)
    proc = subprocess.run(
        [exe, flag, os.path.realpath(list_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        tail = (proc.stderr or proc.stdout or "").strip()[-500:]
        raise SystemExit(f"emit_gate2_exports: olean-export {flag} failed (exit {proc.returncode}): {tail}")
    return proc.stdout


class ParsedModule:
    """In-memory compact representation of a single module's `.ndjson` export."""

    __slots__ = ("meta_line", "names", "levels", "exprs", "decls", "decl_by_const", "decl_by_node")

    def __init__(
        self,
        meta_line: str,
        names: list[tuple[Any, ...] | None],
        levels: list[tuple[Any, ...]],
        exprs: list[tuple[Any, ...]],
        decls: list[tuple[str, dict[str, Any], list[str]]],
    ) -> None:
        self.meta_line = meta_line
        self.names = names
        self.levels = levels
        self.exprs = exprs
        self.decls = decls
        self.decl_by_const: dict[str, int] = {}
        self.decl_by_node: dict[tuple[Any, ...] | None, int] = {}
        for idx, (_, _, cnames) in enumerate(decls):
            for cn in cnames:
                self.decl_by_const.setdefault(cn, idx)
                self.decl_by_node.setdefault(parse_dotted_name_node(cn), idx)


def parse_ndjson_file(path: str) -> ParsedModule:
    """Parse and strictly validate a single Lean4export / olean-export NDJSON file."""
    names: list[tuple[Any, ...] | None] = [None]
    levels: list[tuple[Any, ...]] = [("zero",)]
    exprs: list[tuple[Any, ...]] = []
    decls: list[tuple[str, dict[str, Any], list[str]]] = []
    meta_line: str | None = None
    pending_non_ascii: list[str] = []

    with open(path, encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.strip()
            if not line:
                continue
            obj = json.loads(line)
            if "meta" in obj:
                meta_line = json.dumps({"meta": obj["meta"]}, separators=(",", ":"))
            elif "in" in obj:
                idx = obj["in"]
                if idx != len(names):
                    raise ValueError(f"{path}:{lineno}: name index {idx} != expected {len(names)}")
                if "str" in obj:
                    o = obj["str"]
                    pre = o["pre"]
                    if not (0 <= pre < len(names)):
                        raise ValueError(f"{path}:{lineno}: name pre {pre} out of range")
                    seg = str(o["str"])
                    if seg and not seg.isascii():
                        pending_non_ascii.append(seg)
                    names.append(("s", names[pre], seg))
                elif "num" in obj:
                    o = obj["num"]
                    pre = o["pre"]
                    if not (0 <= pre < len(names)):
                        raise ValueError(f"{path}:{lineno}: name pre {pre} out of range")
                    names.append(("n", names[pre], int(o["i"])))
                else:
                    raise ValueError(f"{path}:{lineno}: unrecognized `in` entry")
            elif "il" in obj:
                idx = obj["il"]
                if idx != len(levels):
                    raise ValueError(f"{path}:{lineno}: level index {idx} != expected {len(levels)}")
                if "succ" in obj:
                    v = obj["succ"]
                    if not (0 <= v < len(levels)):
                        raise ValueError(f"{path}:{lineno}: succ level {v} out of range")
                    levels.append(("succ", levels[v]))
                elif "max" in obj:
                    a, b = obj["max"]
                    if not (0 <= a < len(levels) and 0 <= b < len(levels)):
                        raise ValueError(f"{path}:{lineno}: max level out of range")
                    levels.append(("max", levels[a], levels[b]))
                elif "imax" in obj:
                    a, b = obj["imax"]
                    if not (0 <= a < len(levels) and 0 <= b < len(levels)):
                        raise ValueError(f"{path}:{lineno}: imax level out of range")
                    levels.append(("imax", levels[a], levels[b]))
                elif "param" in obj:
                    p = obj["param"]
                    if not (0 <= p < len(names)) or names[p] is None:
                        raise ValueError(f"{path}:{lineno}: param name {p} out of range")
                    levels.append(("param", names[p]))
                else:
                    raise ValueError(f"{path}:{lineno}: unrecognized `il` entry")
            elif "ie" in obj:
                idx = obj["ie"]
                if idx != len(exprs):
                    raise ValueError(f"{path}:{lineno}: expr index {idx} != expected {len(exprs)}")
                if "bvar" in obj:
                    exprs.append(("bvar", int(obj["bvar"])))
                elif "sort" in obj:
                    lv = obj["sort"]
                    if not (0 <= lv < len(levels)):
                        raise ValueError(f"{path}:{lineno}: sort level {lv} out of range")
                    exprs.append(("sort", levels[lv]))
                elif "const" in obj:
                    o = obj["const"]
                    ni = o["name"]
                    if not (0 <= ni < len(names)) or names[ni] is None:
                        raise ValueError(f"{path}:{lineno}: const name {ni} out of range")
                    us = tuple(levels[u] for u in o["us"])
                    exprs.append(("const", names[ni], us))
                elif "app" in obj:
                    o = obj["app"]
                    fn, arg = o["fn"], o["arg"]
                    if not (0 <= fn < len(exprs) and 0 <= arg < len(exprs)):
                        raise ValueError(f"{path}:{lineno}: app child out of range")
                    exprs.append(("app", fn, arg))
                elif "lam" in obj:
                    o = obj["lam"]
                    ni, ty, body, bi = o["name"], o["type"], o["body"], o["binderInfo"]
                    if not (0 <= ni < len(names) and 0 <= ty < len(exprs) and 0 <= body < len(exprs)):
                        raise ValueError(f"{path}:{lineno}: lam index out of range")
                    exprs.append(("lam", names[ni], ty, body, str(bi)))
                elif "forallE" in obj:
                    o = obj["forallE"]
                    ni, ty, body, bi = o["name"], o["type"], o["body"], o["binderInfo"]
                    if not (0 <= ni < len(names) and 0 <= ty < len(exprs) and 0 <= body < len(exprs)):
                        raise ValueError(f"{path}:{lineno}: forallE index out of range")
                    exprs.append(("forallE", names[ni], ty, body, str(bi)))
                elif "letE" in obj:
                    o = obj["letE"]
                    ni, ty, val, body = o["name"], o["type"], o["value"], o["body"]
                    if not (0 <= ni < len(names) and 0 <= ty < len(exprs) and 0 <= val < len(exprs) and 0 <= body < len(exprs)):
                        raise ValueError(f"{path}:{lineno}: letE index out of range")
                    exprs.append(("letE", names[ni], ty, val, body, bool(o["nondep"])))
                elif "proj" in obj:
                    o = obj["proj"]
                    tn, pidx, st = o["typeName"], o["idx"], o["struct"]
                    if not (0 <= tn < len(names) and names[tn] is not None and 0 <= st < len(exprs)):
                        raise ValueError(f"{path}:{lineno}: proj index out of range")
                    exprs.append(("proj", names[tn], int(pidx), st))
                elif "natVal" in obj:
                    exprs.append(("natVal", str(obj["natVal"])))
                elif "strVal" in obj:
                    exprs.append(("strVal", str(obj["strVal"])))
                elif "byteArrayVal" in obj:
                    exprs.append(("byteArrayVal", str(obj["byteArrayVal"])))
                elif "mdata" in obj:
                    o = obj["mdata"]
                    inner = o["expr"]
                    if not (0 <= inner < len(exprs)):
                        raise ValueError(f"{path}:{lineno}: mdata expr out of range")
                    exprs.append(("mdata", o.get("data"), inner))
                else:
                    raise ValueError(f"{path}:{lineno}: unrecognized `ie` entry")
            else:
                if pending_non_ascii:
                    classify_non_ascii_components(pending_non_ascii)
                    pending_non_ascii.clear()
                for kind in ("axiom", "def", "thm", "opaque", "quot", "inductive"):
                    if kind in obj:
                        body = obj[kind]
                        if kind == "inductive":
                            cnames = [
                                lean_name_to_str(names[item["name"]])
                                for sec in ("types", "ctors", "recs")
                                for item in body.get(sec, [])
                            ]
                        else:
                            cnames = [lean_name_to_str(names[body["name"]])]
                        decls.append((kind, body, cnames))
                        break
                else:
                    raise ValueError(f"{path}:{lineno}: unrecognized declaration line")

    if pending_non_ascii:
        classify_non_ascii_components(pending_non_ascii)
        pending_non_ascii.clear()
    if meta_line is None:
        raise ValueError(f"{path}: missing meta line")
    return ParsedModule(meta_line=meta_line, names=names, levels=levels, exprs=exprs, decls=decls)


def _expr_used_constants(pm: ParsedModule, root_exprs: list[int]) -> list[str]:
    """Iterative DAG walk collecting all `Expr.const` names reachable from `root_exprs`."""
    seen_e: set[int] = set()
    used: set[str] = set()
    stack = list(root_exprs)
    while stack:
        ei = stack.pop()
        if ei in seen_e:
            continue
        seen_e.add(ei)
        node = pm.exprs[ei]
        tag = node[0]
        if tag == "const":
            used.add(lean_name_to_str(node[1]))
        elif tag == "app":
            stack.append(node[1])
            stack.append(node[2])
        elif tag in ("lam", "forallE"):
            stack.append(node[2])
            stack.append(node[3])
        elif tag == "letE":
            stack.append(node[2])
            stack.append(node[3])
            stack.append(node[4])
        elif tag == "proj":
            stack.append(node[3])
        elif tag == "mdata":
            stack.append(node[2])
    return sorted(used)


def synthesize_summary_from_ndjson(pm: ParsedModule) -> dict[str, Any]:
    """Fallback summary builder when raw per-module `.ndjson` files are supplied without `.summary.json`."""
    consts: list[dict[str, Any]] = []
    for kind, body, _ in pm.decls:
        if kind == "axiom":
            consts.append({
                "name": lean_name_to_str(pm.names[body["name"]]),
                "used": _expr_used_constants(pm, [body["type"]]),
                "isPartial": False,
                "isUnsafe": bool(body.get("isUnsafe", False)),
            })
        elif kind == "def":
            safety = body.get("safety", "safe")
            consts.append({
                "name": lean_name_to_str(pm.names[body["name"]]),
                "used": _expr_used_constants(pm, [body["type"], body["value"]]),
                "isPartial": safety == "partial",
                "isUnsafe": safety == "unsafe",
            })
        elif kind == "opaque":
            consts.append({
                "name": lean_name_to_str(pm.names[body["name"]]),
                "used": _expr_used_constants(pm, [body["type"], body["value"]]),
                "isPartial": False,
                "isUnsafe": bool(body.get("isUnsafe", False)),
            })
        elif kind == "thm":
            consts.append({
                "name": lean_name_to_str(pm.names[body["name"]]),
                "used": _expr_used_constants(pm, [body["type"], body["value"]]),
                "isPartial": False,
                "isUnsafe": False,
            })
        elif kind == "quot":
            consts.append({
                "name": lean_name_to_str(pm.names[body["name"]]),
                "used": _expr_used_constants(pm, [body["type"]]),
                "isPartial": False,
                "isUnsafe": False,
            })
        elif kind == "inductive":
            for t in body.get("types", []):
                consts.append({
                    "name": lean_name_to_str(pm.names[t["name"]]),
                    "used": _expr_used_constants(pm, [t["type"]]),
                    "isPartial": False,
                    "isUnsafe": bool(t.get("isUnsafe", False)),
                })
            for c in body.get("ctors", []):
                ind_name = lean_name_to_str(pm.names[c["induct"]])
                used = set(_expr_used_constants(pm, [c["type"]]))
                used.add(ind_name)
                consts.append({
                    "name": lean_name_to_str(pm.names[c["name"]]),
                    "used": sorted(used),
                    "isPartial": False,
                    "isUnsafe": bool(c.get("isUnsafe", False)),
                })
            for r in body.get("recs", []):
                roots = [r["type"]] + [rule["rhs"] for rule in r.get("rules", [])]
                consts.append({
                    "name": lean_name_to_str(pm.names[r["name"]]),
                    "used": _expr_used_constants(pm, roots),
                    "isPartial": False,
                    "isUnsafe": bool(r.get("isUnsafe", False)),
                })
    return {"imports": [], "constants": consts}


class Gate2Stitcher:
    """Re-indexes declarations from per-module NDJSON tables into one self-contained `<M>.ndjson`."""

    def __init__(self, meta_line: str, elide_thm_values: bool = True) -> None:
        self.lines: list[str] = [meta_line]
        self.elide_thm_values = elide_thm_values
        self.name_map: dict[tuple[Any, ...] | None, int] = {None: 0}
        self.level_map: dict[tuple[Any, ...], int] = {("zero",): 0}
        self.expr_map: dict[tuple[Any, ...], int] = {}
        self.emitted_consts: set[str] = set()
        self.decl_count = 0

    def intern_name(self, node: tuple[Any, ...] | None) -> int:
        existing = self.name_map.get(node)
        if existing is not None:
            return existing
        assert node is not None
        kind, parent, val = node
        pre_idx = self.intern_name(parent)
        idx = len(self.name_map)
        if kind == "s":
            payload = {"str": {"pre": pre_idx, "str": val}, "in": idx}
        else:
            payload = {"num": {"pre": pre_idx, "i": val}, "in": idx}
        self.lines.append(json.dumps(payload, ensure_ascii=False, separators=(",", ":")))
        self.name_map[node] = idx
        return idx

    def intern_level(self, lvl: tuple[Any, ...]) -> int:
        existing = self.level_map.get(lvl)
        if existing is not None:
            return existing
        tag = lvl[0]
        if tag == "succ":
            c = self.intern_level(lvl[1])
            body: dict[str, Any] = {"succ": c}
        elif tag == "max":
            a = self.intern_level(lvl[1])
            b = self.intern_level(lvl[2])
            body = {"max": [a, b]}
        elif tag == "imax":
            a = self.intern_level(lvl[1])
            b = self.intern_level(lvl[2])
            body = {"imax": [a, b]}
        elif tag == "param":
            ni = self.intern_name(lvl[1])
            body = {"param": ni}
        else:
            raise ValueError(f"unknown level tag: {tag}")
        idx = len(self.level_map)
        body["il"] = idx
        self.lines.append(json.dumps(body, ensure_ascii=False, separators=(",", ":")))
        self.level_map[lvl] = idx
        return idx

    def intern_uparams(self, pm: ParsedModule, raw_name_idxs: list[int]) -> list[int]:
        nodes = [pm.names[i] for i in raw_name_idxs]
        out = [self.intern_name(n) for n in nodes]
        for n in nodes:
            self.intern_level(("param", n))
        return out

    def intern_names(self, pm: ParsedModule, raw_name_idxs: list[int]) -> list[int]:
        return [self.intern_name(pm.names[i]) for i in raw_name_idxs]

    def intern_true_intro(self) -> int:
        key = ("const", TRUE_INTRO_NODE, ())
        existing = self.expr_map.get(key)
        if existing is not None:
            return existing
        ni = self.intern_name(TRUE_INTRO_NODE)
        idx = len(self.expr_map)
        self.lines.append(json.dumps({"const": {"name": ni, "us": []}, "ie": idx}, separators=(",", ":")))
        self.expr_map[key] = idx
        return idx

    def intern_expr_dag(self, pm: ParsedModule, root_ei: int, local_memo: dict[int, int]) -> int:
        """Iterative post-order DAG interner so deep expression graphs never hit Python's recursion limit."""
        if root_ei in local_memo:
            return local_memo[root_ei]
        stack: list[tuple[int, bool]] = [(root_ei, False)]
        while stack:
            ei, ready = stack.pop()
            if ei in local_memo:
                continue
            node = pm.exprs[ei]
            tag = node[0]
            if tag == "mdata":
                inner = node[2]
                if inner in local_memo:
                    local_memo[ei] = local_memo[inner]
                else:
                    stack.append((ei, True))
                    stack.append((inner, False))
                continue
            if not ready:
                children: list[int] = []
                if tag == "app":
                    children = [node[1], node[2]]
                elif tag in ("lam", "forallE"):
                    children = [node[2], node[3]]
                elif tag == "letE":
                    children = [node[2], node[3], node[4]]
                elif tag == "proj":
                    children = [node[3]]
                missing = [c for c in children if c not in local_memo]
                if missing:
                    stack.append((ei, True))
                    for c in reversed(missing):
                        stack.append((c, False))
                    continue

            if tag == "bvar":
                key: tuple[Any, ...] = ("bvar", node[1])
                payload: dict[str, Any] = {"bvar": node[1]}
            elif tag == "sort":
                lv = self.intern_level(node[1])
                key = ("sort", lv)
                payload = {"sort": lv}
            elif tag == "const":
                ni = self.intern_name(node[1])
                us = tuple(self.intern_level(u) for u in node[2])
                key = ("const", ni, us)
                payload = {"const": {"name": ni, "us": list(us)}}
            elif tag == "app":
                fn = local_memo[node[1]]
                arg = local_memo[node[2]]
                key = ("app", fn, arg)
                payload = {"app": {"fn": fn, "arg": arg}}
            elif tag == "lam":
                ni = self.intern_name(node[1])
                ty = local_memo[node[2]]
                body = local_memo[node[3]]
                bi = node[4]
                key = ("lam", ni, ty, body, bi)
                payload = {"lam": {"name": ni, "type": ty, "body": body, "binderInfo": bi}}
            elif tag == "forallE":
                ni = self.intern_name(node[1])
                ty = local_memo[node[2]]
                body = local_memo[node[3]]
                bi = node[4]
                key = ("forallE", ni, ty, body, bi)
                payload = {"forallE": {"name": ni, "type": ty, "body": body, "binderInfo": bi}}
            elif tag == "letE":
                ni = self.intern_name(node[1])
                ty = local_memo[node[2]]
                val = local_memo[node[3]]
                body = local_memo[node[4]]
                # Normalize nondep to False as lean4export removeMData does.
                key = ("letE", ni, ty, val, body, False)
                payload = {"letE": {"name": ni, "type": ty, "value": val, "body": body, "nondep": False}}
            elif tag == "proj":
                tn = self.intern_name(node[1])
                pidx = node[2]
                st = local_memo[node[3]]
                key = ("proj", tn, pidx, st)
                payload = {"proj": {"typeName": tn, "idx": pidx, "struct": st}}
            elif tag == "natVal":
                key = ("natVal", node[1])
                payload = {"natVal": node[1]}
            elif tag == "strVal":
                key = ("strVal", node[1])
                payload = {"strVal": node[1]}
            elif tag == "byteArrayVal":
                key = ("byteArrayVal", node[1])
                payload = {"byteArrayVal": node[1]}
            else:
                raise ValueError(f"unknown expr tag: {tag}")

            out_idx = self.expr_map.get(key)
            if out_idx is None:
                out_idx = len(self.expr_map)
                payload["ie"] = out_idx
                self.lines.append(json.dumps(payload, ensure_ascii=False, separators=(",", ":")))
                self.expr_map[key] = out_idx
            local_memo[ei] = out_idx
        return local_memo[root_ei]

    def emit_decl(self, pm: ParsedModule, decl_idx: int, local_memo: dict[int, int]) -> None:
        kind, body, cnames = pm.decls[decl_idx]
        if any(cn in self.emitted_consts for cn in cnames):
            return
        if kind == "def" and body.get("safety") == "unsafe":
            return
        if kind in ("axiom", "opaque") and body.get("isUnsafe", False):
            return

        for cn in cnames:
            self.emitted_consts.add(cn)

        if kind == "axiom":
            out_obj = {
                "axiom": {
                    "name": self.intern_name(pm.names[body["name"]]),
                    "levelParams": self.intern_uparams(pm, body["levelParams"]),
                    "type": self.intern_expr_dag(pm, body["type"], local_memo),
                    "isUnsafe": bool(body["isUnsafe"]),
                }
            }
        elif kind == "def":
            out_obj = {
                "def": {
                    "name": self.intern_name(pm.names[body["name"]]),
                    "levelParams": self.intern_uparams(pm, body["levelParams"]),
                    "type": self.intern_expr_dag(pm, body["type"], local_memo),
                    "value": self.intern_expr_dag(pm, body["value"], local_memo),
                    "hints": body["hints"],
                    "safety": body["safety"],
                    "all": self.intern_names(pm, body["all"]),
                }
            }
        elif kind == "opaque":
            out_obj = {
                "opaque": {
                    "name": self.intern_name(pm.names[body["name"]]),
                    "levelParams": self.intern_uparams(pm, body["levelParams"]),
                    "type": self.intern_expr_dag(pm, body["type"], local_memo),
                    "value": self.intern_expr_dag(pm, body["value"], local_memo),
                    "all": self.intern_names(pm, body["all"]),
                    "isUnsafe": bool(body["isUnsafe"]),
                }
            }
        elif kind == "thm":
            ni = self.intern_name(pm.names[body["name"]])
            lps = self.intern_uparams(pm, body["levelParams"])
            ty = self.intern_expr_dag(pm, body["type"], local_memo)
            val = self.intern_true_intro() if self.elide_thm_values else self.intern_expr_dag(pm, body["value"], local_memo)
            all_ns = self.intern_names(pm, body["all"])
            out_obj = {
                "thm": {
                    "name": ni,
                    "levelParams": lps,
                    "type": ty,
                    "value": val,
                    "all": all_ns,
                }
            }
        elif kind == "quot":
            out_obj = {
                "quot": {
                    "name": self.intern_name(pm.names[body["name"]]),
                    "levelParams": self.intern_uparams(pm, body["levelParams"]),
                    "type": self.intern_expr_dag(pm, body["type"], local_memo),
                    "kind": body["kind"],
                }
            }
        elif kind == "inductive":
            types_out = []
            for t in body.get("types", []):
                t_out: dict[str, Any] = {
                    "name": self.intern_name(pm.names[t["name"]]),
                    "levelParams": self.intern_uparams(pm, t["levelParams"]),
                    "type": self.intern_expr_dag(pm, t["type"], local_memo),
                    "numParams": t["numParams"],
                    "numIndices": t["numIndices"],
                    "all": self.intern_names(pm, t["all"]),
                    "ctors": self.intern_names(pm, t["ctors"]),
                    "numNested": t["numNested"],
                    "isRec": t["isRec"],
                    "isUnsafe": t["isUnsafe"],
                }
                for flag_key in ("isReflexive", "isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"):
                    if flag_key in t:
                        t_out[flag_key] = t[flag_key]
                types_out.append(t_out)
            ctors_out = [
                {
                    "name": self.intern_name(pm.names[c["name"]]),
                    "levelParams": self.intern_uparams(pm, c["levelParams"]),
                    "type": self.intern_expr_dag(pm, c["type"], local_memo),
                    "induct": self.intern_name(pm.names[c["induct"]]),
                    "cidx": c["cidx"],
                    "numParams": c["numParams"],
                    "numFields": c["numFields"],
                    "isUnsafe": c["isUnsafe"],
                }
                for c in body.get("ctors", [])
            ]
            recs_out = [
                {
                    "name": self.intern_name(pm.names[r["name"]]),
                    "levelParams": self.intern_uparams(pm, r["levelParams"]),
                    "type": self.intern_expr_dag(pm, r["type"], local_memo),
                    "all": self.intern_names(pm, r["all"]),
                    "numParams": r["numParams"],
                    "numIndices": r["numIndices"],
                    "numMotives": r["numMotives"],
                    "numMinors": r["numMinors"],
                    "rules": [
                        {
                            "ctor": self.intern_name(pm.names[rule["ctor"]]),
                            "nfields": rule["nfields"],
                            "rhs": self.intern_expr_dag(pm, rule["rhs"], local_memo),
                        }
                        for rule in r.get("rules", [])
                    ],
                    "k": r["k"],
                    "isUnsafe": r["isUnsafe"],
                }
                for r in body.get("recs", [])
            ]
            out_obj = {"inductive": {"types": types_out, "ctors": ctors_out, "recs": recs_out}}
        else:
            raise ValueError(f"unexpected declaration kind: {kind}")

        self.lines.append(json.dumps(out_obj, ensure_ascii=False, separators=(",", ":")))
        self.decl_count += 1


def _decl_export_deps(pm: ParsedModule, decl_idx: int, elide_thm_values: bool) -> list[str]:
    """Constants actually referenced inside the exported expressions of `decl_idx` (for topological ordering)."""
    kind, body, _ = pm.decls[decl_idx]
    if kind in ("axiom", "quot"):
        roots = [body["type"]]
    elif kind in ("def", "opaque"):
        roots = [body["type"], body["value"]]
    elif kind == "thm":
        roots = [body["type"]] if elide_thm_values else [body["type"], body["value"]]
    elif kind == "inductive":
        roots = [t["type"] for t in body.get("types", [])]
        roots.extend(c["type"] for c in body.get("ctors", []))
        for r in body.get("recs", []):
            roots.append(r["type"])
            roots.extend(rule["rhs"] for rule in r.get("rules", []))
    else:
        roots = []
    return _expr_used_constants(pm, roots)


# ---- Semantic comparison (`--diff-against`) -------------------------------------


def _level_digest(lvl: tuple[Any, ...], uparam_pos: dict[tuple[Any, ...] | None, int]) -> bytes:
    tag = lvl[0]
    h = hashlib.blake2b(digest_size=16)
    if tag == "zero":
        h.update(b"L0")
    elif tag == "succ":
        h.update(b"LS")
        h.update(_level_digest(lvl[1], uparam_pos))
    elif tag == "max":
        h.update(b"LM")
        h.update(_level_digest(lvl[1], uparam_pos))
        h.update(_level_digest(lvl[2], uparam_pos))
    elif tag == "imax":
        h.update(b"LI")
        h.update(_level_digest(lvl[1], uparam_pos))
        h.update(_level_digest(lvl[2], uparam_pos))
    elif tag == "param":
        if lvl[1] in uparam_pos:
            h.update(f"LP#{uparam_pos[lvl[1]]}".encode("utf-8"))
        else:
            h.update(f"LP:{lean_name_to_str(lvl[1])}".encode("utf-8"))
    else:
        raise ValueError(f"unknown level tag: {tag}")
    return h.digest()


def _expr_digest_dag(
    pm: ParsedModule,
    root_ei: int,
    uparam_pos: dict[tuple[Any, ...] | None, int],
    memo: dict[int, bytes],
) -> bytes:
    """Binder-name, binderInfo, mdata, and letE-nondep invariant DAG hash (matching Lean's `Expr.eqv`)."""
    if root_ei in memo:
        return memo[root_ei]
    stack: list[tuple[int, bool]] = [(root_ei, False)]
    while stack:
        ei, ready = stack.pop()
        if ei in memo:
            continue
        node = pm.exprs[ei]
        tag = node[0]
        if tag == "mdata":
            inner = node[2]
            if inner in memo:
                memo[ei] = memo[inner]
            else:
                stack.append((ei, True))
                stack.append((inner, False))
            continue
        if not ready:
            children: list[int] = []
            if tag == "app":
                children = [node[1], node[2]]
            elif tag in ("lam", "forallE"):
                children = [node[2], node[3]]
            elif tag == "letE":
                children = [node[2], node[3], node[4]]
            elif tag == "proj":
                children = [node[3]]
            missing = [c for c in children if c not in memo]
            if missing:
                stack.append((ei, True))
                for c in reversed(missing):
                    stack.append((c, False))
                continue

        h = hashlib.blake2b(digest_size=16)
        if tag == "bvar":
            h.update(f"B:{node[1]}".encode("utf-8"))
        elif tag == "sort":
            h.update(b"S:")
            h.update(_level_digest(node[1], uparam_pos))
        elif tag == "const":
            h.update(f"C:{lean_name_to_str(node[1])}:{len(node[2])}:".encode("utf-8"))
            for u in node[2]:
                h.update(_level_digest(u, uparam_pos))
        elif tag == "app":
            h.update(b"A:")
            h.update(memo[node[1]])
            h.update(memo[node[2]])
        elif tag == "lam":
            h.update(b"L:")
            h.update(memo[node[2]])
            h.update(memo[node[3]])
        elif tag == "forallE":
            h.update(b"F:")
            h.update(memo[node[2]])
            h.update(memo[node[3]])
        elif tag == "letE":
            h.update(b"E:")
            h.update(memo[node[2]])
            h.update(memo[node[3]])
            h.update(memo[node[4]])
        elif tag == "proj":
            h.update(f"P:{lean_name_to_str(node[1])}:{node[2]}:".encode("utf-8"))
            h.update(memo[node[3]])
        elif tag == "natVal":
            h.update(f"N:{node[1]}".encode("utf-8"))
        elif tag == "strVal":
            h.update(b"T:" + node[1].encode("utf-8"))
        elif tag == "byteArrayVal":
            h.update(b"Y:" + node[1].encode("utf-8"))
        else:
            raise ValueError(f"unknown expr tag: {tag}")
        memo[ei] = h.digest()
    return memo[root_ei]


def semantic_signatures(ndjson_path: str) -> dict[str, dict[str, Any]]:
    """Extract canonical per-constant semantic signatures from an NDJSON export file."""
    pm = parse_ndjson_file(ndjson_path)
    sigs: dict[str, dict[str, Any]] = {}

    def ed(raw_lps: list[int], ei: int, cache: dict[tuple[tuple[int, ...], int], str]) -> str:
        lp_key = tuple(raw_lps)
        if (lp_key, ei) not in cache:
            upos = {pm.names[idx]: pos for pos, idx in enumerate(raw_lps)}
            sub_memo: dict[int, bytes] = {}
            cache[(lp_key, ei)] = _expr_digest_dag(pm, ei, upos, sub_memo).hex()
        return cache[(lp_key, ei)]

    expr_hex_cache: dict[tuple[tuple[int, ...], int], str] = {}
    for kind, body, cnames in pm.decls:
        for cn in cnames:
            if cn in sigs:
                raise ValueError(f"{ndjson_path}: duplicate declaration of {cn}")
        if kind == "axiom":
            nm = lean_name_to_str(pm.names[body["name"]])
            lps = body["levelParams"]
            sigs[nm] = {
                "kind": "axiom",
                "numLevelParams": len(lps),
                "type": ed(lps, body["type"], expr_hex_cache),
                "isUnsafe": bool(body["isUnsafe"]),
            }
        elif kind == "def":
            nm = lean_name_to_str(pm.names[body["name"]])
            lps = body["levelParams"]
            sigs[nm] = {
                "kind": "def",
                "numLevelParams": len(lps),
                "type": ed(lps, body["type"], expr_hex_cache),
                "value": ed(lps, body["value"], expr_hex_cache),
                "hints": body["hints"],
                "safety": body["safety"],
                "all": [lean_name_to_str(pm.names[i]) for i in body["all"]],
            }
        elif kind == "opaque":
            nm = lean_name_to_str(pm.names[body["name"]])
            lps = body["levelParams"]
            sigs[nm] = {
                "kind": "opaque",
                "numLevelParams": len(lps),
                "type": ed(lps, body["type"], expr_hex_cache),
                "value": ed(lps, body["value"], expr_hex_cache),
                "isUnsafe": bool(body["isUnsafe"]),
                "all": [lean_name_to_str(pm.names[i]) for i in body["all"]],
            }
        elif kind == "thm":
            nm = lean_name_to_str(pm.names[body["name"]])
            lps = body["levelParams"]
            # Proof irrelevance: Gate 2 elides theorem proof terms (`True.intro`), so compare theorem
            # statement types, universe arities, and mutual blocks (never theorem proof values).
            sigs[nm] = {
                "kind": "thm",
                "numLevelParams": len(lps),
                "type": ed(lps, body["type"], expr_hex_cache),
                "all": [lean_name_to_str(pm.names[i]) for i in body["all"]],
            }
        elif kind == "quot":
            nm = lean_name_to_str(pm.names[body["name"]])
            lps = body["levelParams"]
            sigs[nm] = {
                "kind": "quot",
                "numLevelParams": len(lps),
                "type": ed(lps, body["type"], expr_hex_cache),
                "quotKind": body["kind"],
            }
        elif kind == "inductive":
            for t in body.get("types", []):
                nm = lean_name_to_str(pm.names[t["name"]])
                lps = t["levelParams"]
                flags = {k: t[k] for k in ("isReflexive", "isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim") if k in t}
                sigs[nm] = {
                    "kind": "induct",
                    "numLevelParams": len(lps),
                    "type": ed(lps, t["type"], expr_hex_cache),
                    "numParams": t["numParams"],
                    "numIndices": t["numIndices"],
                    "all": [lean_name_to_str(pm.names[i]) for i in t["all"]],
                    "ctors": [lean_name_to_str(pm.names[i]) for i in t["ctors"]],
                    "numNested": t["numNested"],
                    "isRec": t["isRec"],
                    "isUnsafe": t["isUnsafe"],
                    "flags": flags,
                }
            for c in body.get("ctors", []):
                nm = lean_name_to_str(pm.names[c["name"]])
                lps = c["levelParams"]
                sigs[nm] = {
                    "kind": "ctor",
                    "numLevelParams": len(lps),
                    "type": ed(lps, c["type"], expr_hex_cache),
                    "induct": lean_name_to_str(pm.names[c["induct"]]),
                    "cidx": c["cidx"],
                    "numParams": c["numParams"],
                    "numFields": c["numFields"],
                    "isUnsafe": c["isUnsafe"],
                }
            for r in body.get("recs", []):
                nm = lean_name_to_str(pm.names[r["name"]])
                lps = r["levelParams"]
                sigs[nm] = {
                    "kind": "rec",
                    "numLevelParams": len(lps),
                    "type": ed(lps, r["type"], expr_hex_cache),
                    "all": [lean_name_to_str(pm.names[i]) for i in r["all"]],
                    "numParams": r["numParams"],
                    "numIndices": r["numIndices"],
                    "numMotives": r["numMotives"],
                    "numMinors": r["numMinors"],
                    "rules": sorted(
                        (
                            lean_name_to_str(pm.names[rule["ctor"]]),
                            rule["nfields"],
                            ed(lps, rule["rhs"], expr_hex_cache),
                        )
                        for rule in r.get("rules", [])
                    ),
                    "k": r["k"],
                    "isUnsafe": r["isUnsafe"],
                }
    return sigs


def diff_module_exports(module: str, out_dir: str, stock_dir: str) -> list[str]:
    """Compare `<module>.names.json` and `<module>.ndjson` between `out_dir` and `stock_dir`."""
    diffs: list[str] = []
    cand_names_p = os.path.join(out_dir, f"{module}.names.json")
    stock_names_p = os.path.join(stock_dir, f"{module}.names.json")
    if os.path.isfile(cand_names_p) != os.path.isfile(stock_names_p):
        diffs.append(f"{module}: names.json existence mismatch (per_module={os.path.isfile(cand_names_p)}, stock={os.path.isfile(stock_names_p)})")
    elif os.path.isfile(cand_names_p):
        with open(cand_names_p, encoding="utf-8") as f1, open(stock_names_p, encoding="utf-8") as f2:
            cn = json.load(f1)
            sn = json.load(f2)
        c_set, s_set = set(cn.get("names", [])), set(sn.get("names", []))
        if c_set != s_set:
            only_c = sorted(c_set - s_set)[:5]
            only_s = sorted(s_set - c_set)[:5]
            diffs.append(f"{module}: names set mismatch (only_per_module={only_c}, only_stock={only_s})")
        if set(cn.get("modules", [])) != set(sn.get("modules", [])):
            diffs.append(f"{module}: modules set mismatch (per_module={sorted(cn.get('modules', []))}, stock={sorted(sn.get('modules', []))})")
        if cn.get("moduleOf", {}) != sn.get("moduleOf", {}):
            diffs.append(f"{module}: moduleOf mapping mismatch")
        c_deps, s_deps = cn.get("deps", {}), sn.get("deps", {})
        if set(c_deps) != set(s_deps):
            diffs.append(f"{module}: deps keys mismatch")
        else:
            for k in c_deps:
                if set(c_deps[k]) != set(s_deps[k]):
                    diffs.append(f"{module}: deps[{k}] mismatch (per_module={sorted(c_deps[k])}, stock={sorted(s_deps[k])})")
                    break

    cand_nd_p = os.path.join(out_dir, f"{module}.ndjson")
    stock_nd_p = os.path.join(stock_dir, f"{module}.ndjson")
    if os.path.isfile(cand_nd_p) != os.path.isfile(stock_nd_p):
        diffs.append(f"{module}: ndjson existence mismatch (per_module={os.path.isfile(cand_nd_p)}, stock={os.path.isfile(stock_nd_p)})")
    elif os.path.isfile(cand_nd_p):
        try:
            c_sigs = semantic_signatures(cand_nd_p)
            s_sigs = semantic_signatures(stock_nd_p)
        except Exception as exc:
            diffs.append(f"{module}: ndjson parse error: {exc}")
            return diffs
        if set(c_sigs) != set(s_sigs):
            only_c = sorted(set(c_sigs) - set(s_sigs))[:5]
            only_s = sorted(set(s_sigs) - set(c_sigs))[:5]
            diffs.append(f"{module}: ndjson declared constants mismatch (only_per_module={only_c}, only_stock={only_s})")
        for cname in sorted(set(c_sigs) & set(s_sigs)):
            if c_sigs[cname] != s_sigs[cname]:
                diffs.append(f"{module}: semantic signature mismatch on {cname}: per_module={c_sigs[cname]} vs stock={s_sigs[cname]}")
                if len(diffs) >= 10:
                    break
    return diffs


# ---- End-to-end Gate 2 pipeline -------------------------------------------------


def run_gate2_pipeline(
    lib_dirs: list[str],
    cache_dir: str,
    out_dir: str,
    targets: list[str],
    exporter: str | None = None,
    roots: list[str] | None = None,
    closure_scope: str = "roots",
    diff_against: str | None = None,
    from_cache_only: bool = False,
    lru_capacity: int = 256,
) -> dict[str, Any]:
    if closure_scope not in ("roots", "target-prefix"):
        raise SystemExit(f"emit_gate2_exports: --closure-scope must be 'roots' or 'target-prefix', got {closure_scope!r}")
    cache_real = os.path.realpath(cache_dir)
    out_real = os.path.realpath(out_dir)
    os.makedirs(cache_real, exist_ok=True)
    os.makedirs(out_real, exist_ok=True)
    roots_list = [r for r in (roots or []) if r]

    # 1. Discover compiled `.olean` files across corpus `lib_dirs` (or cached `.ndjson` files in `from_cache_only` mode).
    phys_files: dict[tuple[str, ...], list[str]] = {}
    escaped_to_parts: dict[str, tuple[str, ...]] = {}
    unescaped_to_parts: dict[str, tuple[str, ...]] = {}
    logical_to_phys: dict[str, list[tuple[str, ...]]] = {}

    if not from_cache_only:
        discovered_phys: list[tuple[tuple[str, ...], list[str]]] = []
        seen_phys: set[tuple[str, ...]] = set()
        for ld in lib_dirs:
            ld_real = os.path.realpath(ld)
            if not os.path.isdir(ld_real):
                continue
            for dirpath, _, filenames in os.walk(ld_real):
                for fn in sorted(filenames):
                    if not fn.endswith(".olean"):
                        continue
                    rel_no_ext = os.path.relpath(os.path.join(dirpath, fn[: -len(".olean")]), ld_real)
                    parts = tuple(rel_no_ext.split(os.sep))
                    if len(parts) >= 2 and parts[-2] == "_frugal" and parts[-1] == "slice":
                        continue
                    if parts in seen_phys:
                        continue
                    seen_phys.add(parts)
                    base = os.path.join(dirpath, fn)
                    extra = [p for p in (base + ".server", base + ".private") if os.path.isfile(p)]
                    discovered_phys.append((parts, [base] + extra))
        classify_non_ascii_components(seg for parts, _ in discovered_phys for seg in parts)
        for parts, full_files in discovered_phys:
            if len(full_files) == 2:
                raise SystemExit(f"emit_gate2_exports: {escaped_module_of_parts(parts)} has only one of .olean.server / .olean.private")
            phys_files[parts] = full_files
            escaped_to_parts.setdefault(escaped_module_of_parts(parts), parts)
            unescaped_to_parts.setdefault(".".join(parts), parts)
            log_name = escaped_module_of_parts(logical_parts(parts))
            logical_to_phys.setdefault(log_name, []).append(parts)
        discovered_phys.clear()
        del discovered_phys, seen_phys
    else:
        # Pre-populated cache mode (for unit tests without a Lean binary): read `<Mod>.ndjson` (+ optional `<Mod>.summary.json`) in cache_dir.
        for fn in sorted(os.listdir(cache_real)):
            if not fn.endswith(".ndjson"):
                continue
            mod_str = fn[: -len(".ndjson")]
            parts = unescaped_parts_of_module(mod_str)
            phys_files[parts] = [os.path.join(cache_real, fn)]
            escaped_to_parts.setdefault(escaped_module_of_parts(parts), parts)
            unescaped_to_parts.setdefault(".".join(parts), parts)
            log_name = escaped_module_of_parts(logical_parts(parts))
            logical_to_phys.setdefault(log_name, []).append(parts)

    # Sort physical parts per logical module so `_frugal.p000001 .. pN` precede the main module `.olean`.
    for log_name, plist in logical_to_phys.items():
        plist.sort(key=lambda p: (0 if is_frugal_part(p) else 1, p))

    built_targets = [t for t in targets if t in logical_to_phys]
    unbuilt_targets = [t for t in targets if t not in logical_to_phys]

    # 2. Determine reachable corpus `.olean`s in topological import order and export any uncached ones.
    ndjson_of_parts: dict[tuple[str, ...], str] = {}
    summary_of_parts: dict[tuple[str, ...], dict[str, Any]] = {}
    topo_order: list[tuple[str, ...]] = []

    if built_targets:
        if not from_cache_only:
            if not exporter:
                raise SystemExit("emit_gate2_exports: --exporter is required unless --from-cache-only is set")
            all_parts = sorted(phys_files)
            imp_list_path = os.path.join(cache_real, f".imports-{os.getpid()}.list")
            with open(imp_list_path, "w", encoding="utf-8") as f:
                f.write("".join(phys_files[p][0] + "\n" for p in all_parts))
            try:
                imp_stdout = _run_exporter(exporter, "--imports", imp_list_path)
            finally:
                try:
                    os.remove(imp_list_path)
                except OSError:
                    pass
            imp_lines = imp_stdout.splitlines()
            if len(imp_lines) != len(all_parts):
                raise SystemExit(f"emit_gate2_exports: expected {len(all_parts)} --imports lines, got {len(imp_lines)}")
            phys_imports: dict[tuple[str, ...], list[tuple[str, ...]]] = {}
            for p, line in zip(all_parts, imp_lines):
                deps: list[tuple[str, ...]] = []
                for imp_mod in json.loads(line):
                    dp = escaped_to_parts.get(imp_mod)
                    if dp is None and "«" not in imp_mod:
                        dp = unescaped_to_parts.get(imp_mod)
                    if dp is not None:
                        deps.append(dp)
                phys_imports[p] = deps

            # Iterative topological post-order walk starting from all physical `.olean`s of `built_targets`.
            state: dict[tuple[str, ...], int] = {}
            seed_parts = [p for t in built_targets for p in logical_to_phys[t]]
            for sp in seed_parts:
                if state.get(sp):
                    continue
                state[sp] = 1
                stack = [(sp, iter(phys_imports.get(sp, [])))]
                while stack:
                    cur_p, it = stack[-1]
                    nxt = next((d for d in it if not state.get(d)), None)
                    if nxt is None:
                        topo_order.append(cur_p)
                        stack.pop()
                    else:
                        state[nxt] = 1
                        stack.append((nxt, iter(phys_imports.get(nxt, []))))

            def _valid_cached_pair(nd_file: str, sm_file: str, min_mtime: float) -> bool:
                try:
                    if not (os.path.isfile(nd_file) and os.path.isfile(sm_file)):
                        return False
                    if os.path.getmtime(nd_file) < min_mtime or os.path.getmtime(sm_file) < min_mtime:
                        return False
                    nd_sz = os.path.getsize(nd_file)
                    if nd_sz < 2:
                        return False
                    with open(nd_file, "rb") as nf:
                        nf.seek(nd_sz - 1)
                        if nf.read(1) != b"\n":
                            return False
                    with open(sm_file, encoding="utf-8") as sf:
                        sm_obj = json.load(sf)
                    return isinstance(sm_obj, dict) and isinstance(sm_obj.get("constants"), list)
                except (OSError, ValueError):
                    return False

            # Run `--gate2-batch` only on reachable corpus `.olean`s whose cache entry is missing, corrupt, or older than `.olean`.
            # Write to `.tmp-<pid>` files first and promote atomically only after the batch completes cleanly.
            batch_rows: list[str] = []
            pending_promotions: list[tuple[str, str, str, str]] = []
            for p in topo_order:
                stem = _safe_cache_stem(p)
                nd_p = os.path.join(cache_real, f"{stem}.ndjson")
                sm_p = os.path.join(cache_real, f"{stem}.summary.json")
                ndjson_of_parts[p] = nd_p
                src_mtime = max(os.path.getmtime(fp) for fp in phys_files[p])
                if not _valid_cached_pair(nd_p, sm_p, src_mtime):
                    nd_tmp = f"{nd_p}.tmp-{os.getpid()}"
                    sm_tmp = f"{sm_p}.tmp-{os.getpid()}"
                    batch_rows.append("\t".join([nd_tmp, sm_tmp] + phys_files[p]))
                    pending_promotions.append((nd_tmp, nd_p, sm_tmp, sm_p))

            if batch_rows:
                batch_list_path = os.path.join(cache_real, f".gate2-batch-{os.getpid()}.list")
                with open(batch_list_path, "w", encoding="utf-8") as f:
                    f.write("".join(r + "\n" for r in batch_rows))
                try:
                    _run_exporter(exporter, "--gate2-batch", batch_list_path)
                    for nd_tmp, nd_p, sm_tmp, sm_p in pending_promotions:
                        if not _valid_cached_pair(nd_tmp, sm_tmp, 0.0):
                            raise SystemExit(f"emit_gate2_exports: olean-export produced incomplete output for {nd_p}")
                        os.replace(sm_tmp, sm_p)
                        os.replace(nd_tmp, nd_p)
                finally:
                    try:
                        os.remove(batch_list_path)
                    except OSError:
                        pass
                    for nd_tmp, _, sm_tmp, _ in pending_promotions:
                        for tmp_f in (nd_tmp, sm_tmp):
                            try:
                                if os.path.exists(tmp_f):
                                    os.remove(tmp_f)
                            except OSError:
                                pass

            for p in topo_order:
                stem = _safe_cache_stem(p)
                sm_p = os.path.join(cache_real, f"{stem}.summary.json")
                with open(sm_p, encoding="utf-8") as f:
                    summary_of_parts[p] = json.load(f)
        else:
            # In `--from-cache-only` mode, load summaries (or synthesize them from `.ndjson`) and topologically sort via `.summary.json` imports if present.
            raw_summaries: dict[tuple[str, ...], dict[str, Any]] = {}
            for p, flist in phys_files.items():
                nd_p = flist[0]
                ndjson_of_parts[p] = nd_p
                sm_p = nd_p[: -len(".ndjson")] + ".summary.json"
                if os.path.isfile(sm_p):
                    with open(sm_p, encoding="utf-8") as f:
                        raw_summaries[p] = json.load(f)
                else:
                    raw_summaries[p] = synthesize_summary_from_ndjson(parse_ndjson_file(nd_p))

            phys_imports = {}
            for p, sm in raw_summaries.items():
                deps = []
                for imp in sm.get("imports", []):
                    if isinstance(imp, dict) and "parts" in imp:
                        dp = tuple(str(x) for x in imp["parts"])
                    elif isinstance(imp, str):
                        dp = unescaped_parts_of_module(imp)
                    else:
                        continue
                    if dp in phys_files:
                        deps.append(dp)
                phys_imports[p] = deps

            # Include all cached modules in topological order so transitive dependencies without explicit `imports` metadata are still indexed.
            state = {}
            for sp in sorted(phys_files, key=lambda p: (0 if is_frugal_part(p) else 1, p)):
                if state.get(sp):
                    continue
                state[sp] = 1
                stack = [(sp, iter(phys_imports.get(sp, [])))]
                while stack:
                    cur_p, it = stack[-1]
                    nxt = next((d for d in it if not state.get(d)), None)
                    if nxt is None:
                        topo_order.append(cur_p)
                        stack.pop()
                    else:
                        state[nxt] = 1
                        stack.append((nxt, iter(phys_imports.get(nxt, []))))
            summary_of_parts = raw_summaries

    # 3. Build global corpus constant index in topological import order (first defining module wins, matching `importModules`).
    const_to_logical_mod: dict[str, str] = {}
    const_to_phys_parts: dict[str, tuple[str, ...]] = {}
    const_used: dict[str, list[str]] = {}
    const_flags: dict[str, tuple[bool, bool]] = {}
    consts_of_logical_mod: dict[str, list[str]] = {}

    for p in topo_order:
        log_mod = escaped_module_of_parts(logical_parts(p))
        sm = summary_of_parts[p]
        for cinfo in sm.get("constants", []):
            cname = str(cinfo["name"])
            if cname == "_frugal.none" or cname.startswith("_frugal."):
                continue
            if cname in const_to_logical_mod:
                continue
            const_to_logical_mod[cname] = log_mod
            const_to_phys_parts[cname] = p
            const_used[cname] = [str(u) for u in cinfo.get("used", [])]
            const_flags[cname] = (bool(cinfo.get("isPartial", False)), bool(cinfo.get("isUnsafe", False)))
            consts_of_logical_mod.setdefault(log_mod, []).append(cname)

    # Bounded LRU cache of ParsedModule objects so stitching stays O(1) memory across huge libraries.
    parsed_lru: OrderedDict[tuple[str, ...], ParsedModule] = OrderedDict()

    def get_parsed(p: tuple[str, ...]) -> ParsedModule:
        if p in parsed_lru:
            parsed_lru.move_to_end(p)
            return parsed_lru[p]
        pm = parse_ndjson_file(ndjson_of_parts[p])
        parsed_lru[p] = pm
        while len(parsed_lru) > max(8, lru_capacity):
            parsed_lru.popitem(last=False)
        return pm

    # 4. Emit `<M>.names.json` and `<M>.ndjson` for each built target module `M`.
    exported_modules: list[str] = []
    empty_closure_modules: list[str] = []
    empty_decl_modules: list[str] = []

    for target_mod in built_targets:
        pfx = target_mod.split(".")[0]

        def is_corpus_const(cname: str) -> bool:
            dmod = const_to_logical_mod.get(cname)
            if dmod is None:
                return False
            if closure_scope == "target-prefix":
                return dmod.startswith(pfx)
            if roots_list:
                return any(dmod == r or dmod.startswith(r + ".") for r in roots_list)
            return True

        # Exact iterative DFS matching `corpus-closure-batch.lean`.
        seeds = list(reversed(consts_of_logical_mod.get(target_mod, [])))
        stack_c = list(seeds)
        visited_c: set[str] = set()
        closure_names: list[str] = []
        while stack_c:
            cn = stack_c.pop()
            if cn in visited_c:
                continue
            visited_c.add(cn)
            if not is_corpus_const(cn):
                continue
            closure_names.append(cn)
            for dep in const_used.get(cn, []):
                if dep not in visited_c:
                    stack_c.append(dep)

        if not closure_names:
            empty_closure_modules.append(target_mod)
            continue

        mod_set_ordered: list[str] = []
        seen_mods: set[str] = set()
        module_of_map: dict[str, str] = {}
        deps_map: dict[str, list[str]] = {}
        for cn in closure_names:
            m_owner = const_to_logical_mod[cn]
            if m_owner not in seen_mods:
                seen_mods.add(m_owner)
                mod_set_ordered.append(m_owner)
            module_of_map[cn] = m_owner
            deps_map[cn] = [d for d in const_used.get(cn, []) if is_corpus_const(d)]

        names_payload = {
            "names": closure_names,
            "modules": mod_set_ordered,
            "moduleOf": module_of_map,
            "deps": deps_map,
        }
        names_dest = os.path.realpath(os.path.join(out_real, f"{target_mod}.names.json"))
        if os.path.dirname(names_dest) != out_real:
            raise SystemExit(f"emit_gate2_exports: refusing invalid target filename {target_mod!r}")
        _atomic_write_text(names_dest, json.dumps(names_payload, ensure_ascii=False))

        # Stitch `<target_mod>.ndjson` in dependency-first order over `closure_names`.
        first_parts = const_to_phys_parts[closure_names[0]]
        first_pm = get_parsed(first_parts)
        stitcher = Gate2Stitcher(meta_line=first_pm.meta_line, elide_thm_values=True)
        listed_set = set(closure_names)
        local_memos: dict[tuple[str, ...], dict[int, int]] = {}
        visiting_decl: set[tuple[tuple[str, ...], int]] = set()
        emitted_decl_keys: set[tuple[tuple[str, ...], int]] = set()

        def emit_const_with_deps(root_cname: str) -> None:
            work: list[tuple[str, bool]] = [(root_cname, False)]
            while work:
                cname, ready = work.pop()
                if cname not in listed_set or cname in stitcher.emitted_consts:
                    continue
                _, is_uns = const_flags.get(cname, (False, False))
                if is_uns:
                    continue
                p = const_to_phys_parts.get(cname)
                if p is None:
                    continue
                pm = get_parsed(p)
                d_idx = pm.decl_by_const.get(cname)
                if d_idx is None:
                    d_idx = pm.decl_by_node.get(parse_dotted_name_node(cname))
                if d_idx is None:
                    continue
                d_key = (p, d_idx)
                if d_key in emitted_decl_keys:
                    continue
                if not ready:
                    if d_key in visiting_decl:
                        continue
                    visiting_decl.add(d_key)
                    work.append((cname, True))
                    _, _, block_cnames = pm.decls[d_idx]
                    block_set = set(block_cnames)
                    for dep in reversed(_decl_export_deps(pm, d_idx, elide_thm_values=True)):
                        if dep in listed_set and dep not in block_set and dep not in stitcher.emitted_consts:
                            work.append((dep, False))
                else:
                    memo = local_memos.setdefault(p, {})
                    stitcher.emit_decl(pm, d_idx, memo)
                    emitted_decl_keys.add(d_key)

        for cn in closure_names:
            emit_const_with_deps(cn)

        if stitcher.decl_count == 0:
            empty_decl_modules.append(target_mod)
            continue

        ndjson_dest = os.path.realpath(os.path.join(out_real, f"{target_mod}.ndjson"))
        if os.path.dirname(ndjson_dest) != out_real:
            raise SystemExit(f"emit_gate2_exports: refusing invalid target filename {target_mod!r}")
        _atomic_write_text(ndjson_dest, "\n".join(stitcher.lines) + "\n")
        exported_modules.append(target_mod)

    # 5. Optional shadow comparison (`--diff-against`).
    all_diffs: list[str] = []
    if diff_against:
        stock_real = os.path.realpath(diff_against)
        for m in built_targets:
            all_diffs.extend(diff_module_exports(m, out_real, stock_real))

    report = {
        "targets": len(targets),
        "built_targets": len(built_targets),
        "unbuilt_targets": unbuilt_targets,
        "reachable_corpus_oleans": len(topo_order),
        "exported": len(exported_modules),
        "empty_closure": empty_closure_modules,
        "empty_declarations": empty_decl_modules,
        "closure_scope": closure_scope,
        "diffs": all_diffs,
    }
    print(json.dumps(report))
    if all_diffs:
        for d in all_diffs[:20]:
            print(f"SHADOW DIFF: {d}", file=sys.stderr)
        raise SystemExit(f"emit_gate2_exports: {len(all_diffs)} semantic difference(s) against {diff_against}")
    return report


def main() -> None:
    job_path = os.environ.get("EMISSARY_OLEAN_GATE2_JOB")
    if job_path:
        with open(os.path.realpath(job_path), encoding="utf-8") as f:
            cfg = json.load(f)
        run_gate2_pipeline(
            lib_dirs=list(cfg.get("lib_dirs", [])),
            cache_dir=str(cfg["cache_dir"]),
            out_dir=str(cfg["out_dir"]),
            targets=list(cfg["targets"]),
            exporter=cfg.get("exporter"),
            roots=list(cfg.get("roots", [])),
            closure_scope=str(cfg.get("closure_scope", "roots")),
            diff_against=cfg.get("diff_against"),
            from_cache_only=bool(cfg.get("from_cache_only", False)),
        )
        return

    ap = argparse.ArgumentParser()
    ap.add_argument("--lib-dir", action="append", default=[], help="compiled corpus lib directory; repeatable")
    ap.add_argument("--cache-dir", required=True, help="directory for per-olean summary + ndjson cache")
    ap.add_argument("--out-dir", required=True, help="destination directory for Gate 2 <M>.names.json & <M>.ndjson")
    ap.add_argument("--target", action="append", default=[], help="target module name; repeatable")
    ap.add_argument("--targets-file", help="newline-separated list of target module names")
    ap.add_argument("--exporter", help="patched olean-export binary")
    ap.add_argument("--roots", default="", help="comma-separated corpus roots")
    ap.add_argument("--closure-scope", choices=("roots", "target-prefix"), default="roots")
    ap.add_argument("--diff-against", help="stock exports directory for shadow semantic comparison")
    ap.add_argument("--from-cache-only", action="store_true", help="stitch from pre-populated cache_dir without invoking Lean")
    args = ap.parse_args()

    targets = list(args.target)
    if args.targets_file:
        with open(os.path.realpath(args.targets_file), encoding="utf-8") as f:
            targets.extend(ln.strip() for ln in f if ln.strip())
    roots = [r.strip() for r in args.roots.split(",") if r.strip()]
    run_gate2_pipeline(
        lib_dirs=args.lib_dir,
        cache_dir=args.cache_dir,
        out_dir=args.out_dir,
        targets=targets,
        exporter=args.exporter,
        roots=roots,
        closure_scope=args.closure_scope,
        diff_against=args.diff_against,
        from_cache_only=args.from_cache_only,
    )


if __name__ == "__main__":
    main()
