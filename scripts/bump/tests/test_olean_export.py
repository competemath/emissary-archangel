import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parents[2]
OLEAN_EXPORT_DIR = SCRIPTS_DIR / "olean-export"
sys.path.insert(0, str(OLEAN_EXPORT_DIR))

import emit_gate2_exports as ege  # noqa: E402
import export_modules as exm  # noqa: E402
import patch_lean4export as ple  # noqa: E402


class NdjsonBuilder:
    """Helper to construct valid Lean4export NDJSON streams for unit tests."""

    def __init__(self, version: str = "4.34.0-rc2") -> None:
        self.lines: list[str] = [
            json.dumps({
                "meta": {
                    "exporter": {"name": "lean4export", "version": "3.1.0"},
                    "lean": {"version": version, "githash": "deadbeef"},
                    "format": {"version": "3.1.0"},
                }
            }, separators=(",", ":"))
        ]
        self.names: dict[tuple, int] = {(): 0}
        self.levels: dict[tuple, int] = {("zero",): 0}
        self.exprs: list[dict] = []

    def name(self, *parts: str | int) -> int:
        cur: tuple = ()
        for p in parts:
            cur = cur + ((("n", p) if isinstance(p, int) else ("s", p)),)
            if cur not in self.names:
                pre = self.names[cur[:-1]]
                idx = len(self.names)
                kind, val = cur[-1]
                if kind == "s":
                    self.lines.append(json.dumps({"in": idx, "str": {"pre": pre, "str": val}}, separators=(",", ":")))
                else:
                    self.lines.append(json.dumps({"in": idx, "num": {"pre": pre, "i": val}}, separators=(",", ":")))
                self.names[cur] = idx
        return self.names[cur]

    def dotted(self, s: str) -> int:
        parts: list[str | int] = []
        for raw in ege.unescaped_parts_of_module(s):
            if raw.isdigit() and f"«{raw}»" not in s:
                parts.append(int(raw))
            else:
                parts.append(raw)
        return self.name(*parts)

    def level_succ(self, lv: int) -> int:
        key = ("succ", lv)
        if key not in self.levels:
            idx = len(self.levels)
            self.lines.append(json.dumps({"il": idx, "succ": lv}, separators=(",", ":")))
            self.levels[key] = idx
        return self.levels[key]

    def level_param(self, name_idx: int) -> int:
        key = ("param", name_idx)
        if key not in self.levels:
            idx = len(self.levels)
            self.lines.append(json.dumps({"il": idx, "param": name_idx}, separators=(",", ":")))
            self.levels[key] = idx
        return self.levels[key]

    def _emit_expr(self, obj: dict) -> int:
        idx = len(self.exprs)
        row = dict(obj)
        row["ie"] = idx
        self.exprs.append(row)
        self.lines.append(json.dumps(row, separators=(",", ":")))
        return idx

    def bvar(self, i: int) -> int:
        return self._emit_expr({"bvar": i})

    def sort(self, lv: int = 0) -> int:
        return self._emit_expr({"sort": lv})

    def const(self, name_idx: int, us: list[int] | None = None) -> int:
        return self._emit_expr({"const": {"name": name_idx, "us": us or []}})

    def app(self, fn: int, arg: int) -> int:
        return self._emit_expr({"app": {"fn": fn, "arg": arg}})

    def forall_e(self, binder_name: str, ty: int, body: int, bi: str = "default") -> int:
        return self._emit_expr({"forallE": {"name": self.name(binder_name), "type": ty, "body": body, "binderInfo": bi}})

    def lam(self, binder_name: str, ty: int, body: int, bi: str = "default") -> int:
        return self._emit_expr({"lam": {"name": self.name(binder_name), "type": ty, "body": body, "binderInfo": bi}})

    def let_e(self, binder_name: str, ty: int, val: int, body: int, nondep: bool = False) -> int:
        return self._emit_expr({"letE": {"name": self.name(binder_name), "type": ty, "value": val, "body": body, "nondep": nondep}})

    def mdata(self, expr_idx: int) -> int:
        return self._emit_expr({"mdata": {"data": {"tag": "hint"}, "expr": expr_idx}})

    def add_def(self, name_idx: int, ty: int, val: int, level_params: list[int] | None = None, safety: str = "safe", hints: str | dict = "abbrev") -> None:
        lps = level_params or []
        for lp in lps:
            self.level_param(lp)
        self.lines.append(json.dumps({
            "def": {
                "name": name_idx,
                "levelParams": lps,
                "type": ty,
                "value": val,
                "hints": hints,
                "safety": safety,
                "all": [name_idx],
            }
        }, separators=(",", ":")))

    def add_thm(self, name_idx: int, ty: int, val: int, level_params: list[int] | None = None) -> None:
        lps = level_params or []
        for lp in lps:
            self.level_param(lp)
        self.lines.append(json.dumps({
            "thm": {
                "name": name_idx,
                "levelParams": lps,
                "type": ty,
                "value": val,
                "all": [name_idx],
            }
        }, separators=(",", ":")))

    def add_inductive(self, ind_name: int, ind_ty: int, ctor_name: int, ctor_ty: int, rec_name: int, rec_ty: int, rule_rhs: int) -> None:
        self.lines.append(json.dumps({
            "inductive": {
                "types": [{
                    "name": ind_name,
                    "levelParams": [],
                    "type": ind_ty,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [ind_name],
                    "ctors": [ctor_name],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }],
                "ctors": [{
                    "name": ctor_name,
                    "levelParams": [],
                    "type": ctor_ty,
                    "induct": ind_name,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 0,
                    "isUnsafe": False,
                }],
                "recs": [{
                    "name": rec_name,
                    "levelParams": [],
                    "type": rec_ty,
                    "all": [ind_name],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": ctor_name, "nfields": 0, "rhs": rule_rhs}],
                    "k": True,
                    "isUnsafe": False,
                }],
            }
        }, separators=(",", ":")))

    def text(self) -> str:
        return "\n".join(self.lines) + "\n"


SYNTHETIC_EXPORT_LEAN = """import Lean
open Lean

structure Context where
  env : Environment

structure State where
  visitedNames : Nat := 0

abbrev M := ReaderT Context <| StateT State IO

def M.run (env : Environment) (act : M α) : IO α :=
  StateT.run' (s := {}) do
    ReaderT.run (r := { env }) do
      act

def initState (env : Environment) (cliOptions : List String := []) : M Unit := do
  for (_, constInfo) in env.constants do
    pure ()

def dumpConstant (c : Name) : M Unit := do
  let some declar := (← read).env.find? c | return
  match declar with
  | .thmInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    dumpObj [
      ("thm", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("value", ← dumpExpr val.value),
        ("all", ← dumpNames val.all)
      ])
    ]
  | _ => pure ()
"""


class TestOleanExport(unittest.TestCase):
    def test_module_name_escaping_and_frugal_attribution(self) -> None:
        cases = [
            (("Theorems", "Thm_Main"), "Theorems.Thm_Main", "Theorems.Thm_Main"),
            (("Arxiv", "1102.4662", "Main"), "Arxiv.«1102.4662».Main", "Arxiv.«1102.4662».Main"),
            (("Lib", "α₁", "0"), "Lib.α₁.«0»", "Lib.α₁.«0»"),
            (("Definitions", "Def_Curve", "_frugal", "p000001"), "Definitions.Def_Curve._frugal.p000001", "Definitions.Def_Curve"),
        ]
        for parts, want_esc, want_logical in cases:
            esc = ege.escaped_module_of_parts(parts)
            self.assertEqual(esc, want_esc)
            self.assertEqual(ege.unescaped_parts_of_module(esc), parts)
            self.assertEqual(ege.logical_module_name(esc), want_logical)

        # Numeric vs string NameNode formatting (`_private.Lib.A.0.helper` vs `Lib.A.«0»`).
        priv = ("s", ("n", ("s", ("s", ("s", None, "_private"), "Lib"), "A"), 0), "helper")
        self.assertEqual(ege.lean_name_to_str(priv), "_private.Lib.A.0.helper")
        str_zero = ("s", ("s", ("s", None, "Lib"), "A"), "0")
        self.assertEqual(ege.lean_name_to_str(str_zero), "Lib.A.«0»")

    def test_patch_lean4export_idempotent(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            exp_p = Path(td) / "Export.lean"
            main_p = Path(td) / "Main.lean"
            exp_p.write_text(SYNTHETIC_EXPORT_LEAN, encoding="utf-8")
            main_p.write_text("def main : IO Unit := pure ()\n", encoding="utf-8")

            msg1 = ple.patch_checkout(td)
            self.assertIn("env edits", msg1)
            self.assertIn("elideThmValues", msg1)
            self.assertIn("Main.lean", msg1)
            patched_exp = exp_p.read_text(encoding="utf-8")
            patched_main = main_p.read_text(encoding="utf-8")
            self.assertIn("find? : Name → Option ConstantInfo", patched_exp)
            self.assertIn("Expr.const ``True.intro []", patched_exp)
            self.assertIn('"--gate2-batch"', patched_main)
            self.assertIn('"--batch"', patched_main)
            self.assertIn('"--imports"', patched_main)

            # Second invocation must be a clean idempotent no-op.
            msg2 = ple.patch_checkout(td)
            self.assertEqual(msg2, "olean-export: already patched")
            self.assertEqual(exp_p.read_text(encoding="utf-8"), patched_exp)

    def test_diamond_inductive_hygienic_partial_and_proof_elision(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache"
            out = Path(td) / "out"
            cache.mkdir()

            # Module 1: Root.Base (inductive + hygienic helper + private numeric helper)
            b1 = NdjsonBuilder()
            t1 = b1.sort(b1.level_succ(0))
            ind_n = b1.dotted("Root.Widget")
            ctor_n = b1.dotted("Root.Widget.mk")
            rec_n = b1.dotted("Root.Widget.rec")
            ind_e = b1.const(ind_n)
            b1.add_inductive(ind_n, t1, ctor_n, ind_e, rec_n, t1, ind_e)

            hyg_n = b1.name("wrapped", "_@", "Root", "Base", 2925746003, "_hygCtx", "_hyg", 2)
            b1.add_def(hyg_n, ind_e, b1.const(ctor_n))
            priv_n = b1.name("_private", "Root", "Base", 0, "secret")
            b1.add_def(priv_n, ind_e, b1.const(hyg_n))
            (cache / "Root.Base.ndjson").write_text(b1.text(), encoding="utf-8")

            # Module 2 & 3: Root.Left and Root.Right (diamond arms, referencing external Mathlib.Ring too)
            b2 = NdjsonBuilder()
            w2 = b2.const(b2.dotted("Root.Widget"))
            ext_mathlib = b2.const(b2.dotted("Mathlib.Algebra.Ring"))
            b2.add_def(b2.dotted("Root.leftVal"), w2, b2.app(ext_mathlib, b2.const(b2.name("_private", "Root", "Base", 0, "secret"))))
            (cache / "Root.Left.ndjson").write_text(b2.text(), encoding="utf-8")

            b3 = NdjsonBuilder()
            w3 = b3.const(b3.dotted("Root.Widget"))
            b3.add_def(b3.dotted("Root.rightVal"), w3, b3.const(b3.dotted("Root.Widget.mk")))
            # An `unsafe def` helper in Root.Right: skipped by stock `dumpConstant` (`!exportUnsafe`) and Gate2Stitcher
            b3.add_def(b3.dotted("Root.unsafeHelper"), w3, b3.const(b3.dotted("Root.rightVal")), safety="unsafe")
            # A compiler-generated `._unsafe_rec` def (`safety == "partial"` in Lean 4 `Declaration.lean`):
            # stock `lean4export --only-listed` emits it into .ndjson, so Gate2Stitcher retains it for 0-diff parity!
            unsafe_rec_n = b3.name("_private", "Root", "Right", 0, "Root", "rightVal", "_unsafe_rec")
            b3.add_def(unsafe_rec_n, w3, b3.const(b3.dotted("Root.rightVal")), safety="partial")
            (cache / "Root.Right.ndjson").write_text(b3.text(), encoding="utf-8")

            # Module 4: Root.Top (theorem whose statement mentions Root.leftVal and whose PROOF mentions Root.rightVal + unsafe_rec)
            b4 = NdjsonBuilder()
            prop = b4.sort(0)
            stmt = b4.forall_e("x", b4.const(b4.dotted("Root.Widget")), b4.app(b4.const(b4.dotted("Eq")), b4.const(b4.dotted("Root.leftVal"))))
            heavy_proof = b4.app(
                b4.app(b4.const(b4.dotted("Root.rightVal")), b4.const(b4.name("_private", "Root", "Right", 0, "Root", "rightVal", "_unsafe_rec"))),
                b4.const(b4.dotted("Mathlib.Tactic.normNum")),
            )
            b4.add_thm(b4.dotted("Root.main_thm"), stmt, heavy_proof)
            (cache / "Root.Top.ndjson").write_text(b4.text(), encoding="utf-8")

            # Module 5: Root.OnlyUnsafe (only an `unsafe def` -> names.json written, no .ndjson written)
            b5 = NdjsonBuilder()
            s5 = b5.sort(0)
            b5.add_def(b5.dotted("Root.unsafeOnly"), s5, s5, safety="unsafe")
            (cache / "Root.OnlyUnsafe.ndjson").write_text(b5.text(), encoding="utf-8")

            rep = ege.run_gate2_pipeline(
                lib_dirs=[],
                cache_dir=str(cache),
                out_dir=str(out),
                targets=["Root.Top", "Root.OnlyUnsafe"],
                roots=["Root"],
                closure_scope="roots",
                from_cache_only=True,
            )
            self.assertEqual(rep["exported"], 1)
            self.assertEqual(rep["empty_declarations"], ["Root.OnlyUnsafe"])
            self.assertTrue((out / "Root.OnlyUnsafe.names.json").is_file())
            self.assertFalse((out / "Root.OnlyUnsafe.ndjson").exists())

            names_top = json.loads((out / "Root.Top.names.json").read_text(encoding="utf-8"))
            want_names = {
                "Root.main_thm",
                "Root.leftVal",
                "Root.rightVal",
                "_private.Root.Right.0.Root.rightVal._unsafe_rec",
                "Root.Widget",
                "Root.Widget.mk",
                "_private.Root.Base.0.secret",
                "wrapped._@.Root.Base.2925746003._hygCtx._hyg.2",
            }
            self.assertEqual(set(names_top["names"]), want_names)
            self.assertEqual(set(names_top["modules"]), {"Root.Top", "Root.Left", "Root.Right", "Root.Base"})
            # External Mathlib/Init names never enter corpus closure
            self.assertFalse(any(n.startswith("Mathlib") or n == "Eq" for n in names_top["names"]))

            # Parse stitched Root.Top.ndjson strictly and verify theorem proof term was elided to True.intro!
            pm_top = ege.parse_ndjson_file(str(out / "Root.Top.ndjson"))
            sigs = ege.semantic_signatures(str(out / "Root.Top.ndjson"))
            self.assertIn("Root.main_thm", sigs)
            self.assertIn("Root.Widget", sigs)
            self.assertIn("Root.Widget.mk", sigs)
            self.assertIn("Root.Widget.rec", sigs)
            self.assertIn("_private.Root.Right.0.Root.rightVal._unsafe_rec", sigs)
            self.assertNotIn("Root.unsafeHelper", sigs)
            for kind, body, cnames in pm_top.decls:
                if "Root.main_thm" in cnames:
                    self.assertEqual(kind, "thm")
                    val_expr = pm_top.exprs[body["value"]]
                    self.assertEqual(val_expr[0], "const")
                    self.assertEqual(ege.lean_name_to_str(val_expr[1]), "True.intro")

    def test_frugal_rolling_parts_and_multi_root_scopes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache"
            out_roots = Path(td) / "out_roots"
            out_pfx = Path(td) / "out_pfx"
            cache.mkdir()

            # Definitions.Def_Curve split across 2 frugal parts + main module
            p1 = NdjsonBuilder()
            s0 = p1.sort(0)
            p1.add_def(p1.dotted("Definitions.part1Def"), s0, s0)
            (cache / "Definitions.Def_Curve._frugal.p000001.ndjson").write_text(p1.text(), encoding="utf-8")

            p2 = NdjsonBuilder()
            s0_2 = p2.sort(0)
            p2.add_def(p2.dotted("Definitions.part2Def"), s0_2, p2.const(p2.dotted("Definitions.part1Def")))
            (cache / "Definitions.Def_Curve._frugal.p000002.ndjson").write_text(p2.text(), encoding="utf-8")

            pm = NdjsonBuilder()
            s0_m = pm.sort(0)
            pm.add_def(pm.dotted("Definitions.curveDef"), s0_m, pm.const(pm.dotted("Definitions.part2Def")))
            (cache / "Definitions.Def_Curve.ndjson").write_text(pm.text(), encoding="utf-8")

            # Theorems.Thm_FLT uses Definitions.curveDef
            pt = NdjsonBuilder()
            p_ty = pt.app(pt.const(pt.dotted("Definitions.curveDef")), pt.sort(0))
            pt.add_thm(pt.dotted("Theorems.flt"), p_ty, pt.const(pt.dotted("True.intro")))
            (cache / "Theorems.Thm_FLT.ndjson").write_text(pt.text(), encoding="utf-8")

            # 1) Under `--closure-scope=roots` (`roots=["Theorems", "Definitions"]`), both roots + frugal parts are stitched,
            #    and every frugal part constant is attributed cleanly to `Definitions.Def_Curve` (never `_frugal`).
            ege.run_gate2_pipeline(
                lib_dirs=[],
                cache_dir=str(cache),
                out_dir=str(out_roots),
                targets=["Definitions.Def_Curve", "Theorems.Thm_FLT"],
                roots=["Theorems", "Definitions"],
                closure_scope="roots",
                from_cache_only=True,
            )
            flt_names = json.loads((out_roots / "Theorems.Thm_FLT.names.json").read_text(encoding="utf-8"))
            self.assertEqual(
                set(flt_names["names"]),
                {"Theorems.flt", "Definitions.curveDef", "Definitions.part2Def", "Definitions.part1Def"},
            )
            self.assertEqual(set(flt_names["modules"]), {"Theorems.Thm_FLT", "Definitions.Def_Curve"})
            for cname in ("Definitions.curveDef", "Definitions.part2Def", "Definitions.part1Def"):
                self.assertEqual(flt_names["moduleOf"][cname], "Definitions.Def_Curve")

            # 2) Under `--closure-scope=target-prefix` (stock corpus-closure-batch.lean compatibility for shadow mode),
            #    `Theorems.Thm_FLT` filters to `Theorems*` while `Definitions.Def_Curve` includes all its frugal parts.
            ege.run_gate2_pipeline(
                lib_dirs=[],
                cache_dir=str(cache),
                out_dir=str(out_pfx),
                targets=["Definitions.Def_Curve", "Theorems.Thm_FLT"],
                roots=["Theorems", "Definitions"],
                closure_scope="target-prefix",
                from_cache_only=True,
            )
            flt_pfx_names = json.loads((out_pfx / "Theorems.Thm_FLT.names.json").read_text(encoding="utf-8"))
            self.assertEqual(flt_pfx_names["names"], ["Theorems.flt"])
            curve_pfx_names = json.loads((out_pfx / "Definitions.Def_Curve.names.json").read_text(encoding="utf-8"))
            self.assertEqual(
                set(curve_pfx_names["names"]),
                {"Definitions.curveDef", "Definitions.part2Def", "Definitions.part1Def"},
            )

    def test_shadow_diff_ignores_binder_names_and_catches_mutations(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            cand_dir = Path(td) / "cand"
            stock_dir = Path(td) / "stock"
            cand_dir.mkdir()
            stock_dir.mkdir()

            names_obj = {
                "names": ["Lib.id_thm", "Lib.helper"],
                "modules": ["Lib.Main"],
                "moduleOf": {"Lib.id_thm": "Lib.Main", "Lib.helper": "Lib.Main"},
                "deps": {"Lib.id_thm": ["Lib.helper"], "Lib.helper": []},
            }
            (cand_dir / "Lib.Main.names.json").write_text(json.dumps(names_obj), encoding="utf-8")
            (stock_dir / "Lib.Main.names.json").write_text(json.dumps(names_obj), encoding="utf-8")

            # Candidate uses binder "x", default binderInfo, nondep=False, and different `in`/`ie` indices.
            bc = NdjsonBuilder()
            u_c = bc.name("u")
            lu_c = bc.level_param(u_c)
            ty_c = bc.forall_e("x", bc.sort(lu_c), bc.bvar(0), bi="default")
            val_c = bc.lam("x", bc.sort(lu_c), bc.let_e("z", bc.sort(lu_c), bc.bvar(0), bc.bvar(0), nondep=False), bi="default")
            bc.add_def(bc.dotted("Lib.helper"), ty_c, val_c, level_params=[u_c])
            bc.add_thm(bc.dotted("Lib.id_thm"), bc.const(bc.dotted("Lib.helper"), [lu_c]), bc.const(bc.dotted("True.intro")), level_params=[u_c])
            (cand_dir / "Lib.Main.ndjson").write_text(bc.text(), encoding="utf-8")

            # Stock interns extra names first, uses binder "y", implicit binderInfo, mdata wrapper, nondep=True,
            # level param "v", AND an unelided proof term on `Lib.id_thm` (vs candidate's `True.intro`).
            bs = NdjsonBuilder()
            bs.dotted("Unused.Padding.Name")
            v_s = bs.name("v")
            lv_s = bs.level_param(v_s)
            ty_s = bs.mdata(bs.forall_e("y", bs.sort(lv_s), bs.bvar(0), bi="implicit"))
            val_s = bs.lam("w", bs.sort(lv_s), bs.let_e("q", bs.sort(lv_s), bs.bvar(0), bs.bvar(0), nondep=True), bi="strictImplicit")
            full_thm_proof = bs.app(bs.const(bs.dotted("Lib.helper"), [lv_s]), bs.const(bs.dotted("True.intro")))
            bs.add_thm(bs.dotted("Lib.id_thm"), bs.const(bs.dotted("Lib.helper"), [lv_s]), full_thm_proof, level_params=[v_s])
            bs.add_def(bs.dotted("Lib.helper"), ty_s, val_s, level_params=[v_s])
            (stock_dir / "Lib.Main.ndjson").write_text(bs.text(), encoding="utf-8")

            # Equivalent modulo binder names / binderInfo / mdata / nondep / decl order -> 0 diffs!
            self.assertEqual(ege.diff_module_exports("Lib.Main", str(cand_dir), str(stock_dir)), [])

            # Mutation 1: change de Bruijn index bvar(0) -> bvar(1) in stock -> MUST fail!
            bm = NdjsonBuilder()
            v_m = bm.name("v")
            lv_m = bm.level_param(v_m)
            ty_m = bm.forall_e("y", bm.sort(lv_m), bm.bvar(1), bi="implicit")
            bm.add_def(bm.dotted("Lib.helper"), ty_m, ty_m, level_params=[v_m])
            bm.add_thm(bm.dotted("Lib.id_thm"), bm.const(bm.dotted("Lib.helper"), [lv_m]), bm.const(bm.dotted("True.intro")), level_params=[v_m])
            (stock_dir / "Lib.Main.ndjson").write_text(bm.text(), encoding="utf-8")
            diffs = ege.diff_module_exports("Lib.Main", str(cand_dir), str(stock_dir))
            self.assertTrue(any("semantic signature mismatch on Lib.helper" in d for d in diffs), diffs)

            # Mutation 2: names.json mismatch -> MUST fail!
            bad_names = dict(names_obj, names=["Lib.id_thm"])
            (stock_dir / "Lib.Main.names.json").write_text(json.dumps(bad_names), encoding="utf-8")
            diffs2 = ege.diff_module_exports("Lib.Main", str(cand_dir), str(stock_dir))
            self.assertTrue(any("names set mismatch" in d for d in diffs2), diffs2)

    def test_fake_exporter_subprocess_and_incremental_cache(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lib = Path(td) / "lib"
            cache = Path(td) / "cache"
            out = Path(td) / "out"
            calls_log = Path(td) / "calls.log"
            (lib / "Foo").mkdir(parents=True)

            # Create compiled .olean (+ .server + .private for Foo.A, plain .olean for Foo.B, and an unreachable Foo.Unused)
            (lib / "Foo" / "A.olean").write_bytes(b"a")
            (lib / "Foo" / "A.olean.server").write_bytes(b"as")
            (lib / "Foo" / "A.olean.private").write_bytes(b"ap")
            (lib / "Foo" / "B.olean").write_bytes(b"b")
            (lib / "Foo" / "Unused.olean").write_bytes(b"u")

            fake_bin = Path(td) / "fake-olean-export"
            fake_bin.write_text(
                f"""#!/usr/bin/env python3
import json, pathlib, sys
flag, list_file = sys.argv[1], sys.argv[2]
rows = [ln for ln in pathlib.Path(list_file).read_text().splitlines() if ln]
with open({str(calls_log)!r}, "a") as lg:
    lg.write(f"{{flag}} {{len(rows)}}\\n")
if flag == "--imports":
    for r in rows:
        if r.endswith("B.olean"):
            print(json.dumps(["Init", "Foo.A", "Mathlib.Data.Nat.Basic"]))
        else:
            print(json.dumps(["Init"]))
elif flag == "--gate2-batch":
    for r in rows:
        cols = r.split("\\t")
        nd_out, sm_out, files = cols[0], cols[1], cols[2:]
        if files[0].endswith("A.olean"):
            assert len(files) == 3, f"expected 3 module-system parts for Foo.A, got {{files}}"
            cname, used = "Foo.a_def", ["Nat"]
            nd = '\\n'.join([
                '{{"meta":{{"exporter":{{"name":"lean4export","version":"3.1.0"}},"lean":{{"version":"4.34.0-rc2","githash":"0"}},"format":{{"version":"3.1.0"}}}}}}',
                '{{"in":1,"str":{{"pre":0,"str":"Foo"}}}}',
                '{{"in":2,"str":{{"pre":1,"str":"a_def"}}}}',
                '{{"ie":0,"sort":0}}',
                '{{"def":{{"name":2,"levelParams":[],"type":0,"value":0,"hints":"abbrev","safety":"safe","all":[2]}}}}',
            ]) + '\\n'
            imps = [{{"module":"Init","unescaped":"Init","parts":["Init"]}}]
        else:
            cname, used = "Foo.b_thm", ["Foo.a_def", "Mathlib.Nat.succ"]
            nd = '\\n'.join([
                '{{"meta":{{"exporter":{{"name":"lean4export","version":"3.1.0"}},"lean":{{"version":"4.34.0-rc2","githash":"0"}},"format":{{"version":"3.1.0"}}}}}}',
                '{{"in":1,"str":{{"pre":0,"str":"Foo"}}}}',
                '{{"in":2,"str":{{"pre":1,"str":"b_thm"}}}}',
                '{{"in":3,"str":{{"pre":1,"str":"a_def"}}}}',
                '{{"in":4,"str":{{"pre":0,"str":"True"}}}}',
                '{{"in":5,"str":{{"pre":4,"str":"intro"}}}}',
                '{{"ie":0,"const":{{"name":3,"us":[]}}}}',
                '{{"ie":1,"const":{{"name":5,"us":[]}}}}',
                '{{"thm":{{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}}}',
            ]) + '\\n'
            imps = [{{"module":"Foo.A","unescaped":"Foo.A","parts":["Foo","A"]}}]
        pathlib.Path(sm_out).write_text(json.dumps({{"imports": imps, "constants": [{{"name": cname, "used": used, "isPartial": False, "isUnsafe": False}}]}}))
        pathlib.Path(nd_out).write_text(nd)
""",
                encoding="utf-8",
            )
            os.chmod(fake_bin, os.stat(fake_bin).st_mode | stat.S_IXUSR)

            rep1 = ege.run_gate2_pipeline(
                lib_dirs=[str(lib)],
                cache_dir=str(cache),
                out_dir=str(out),
                targets=["Foo.B"],
                exporter=str(fake_bin),
                roots=["Foo"],
            )
            # Only Foo.A and Foo.B are reachable from Foo.B (Foo.Unused is NOT exported!)
            self.assertEqual(rep1["reachable_corpus_oleans"], 2)
            self.assertEqual(rep1["exported"], 1)
            b_names = json.loads((out / "Foo.B.names.json").read_text(encoding="utf-8"))
            self.assertEqual(set(b_names["names"]), {"Foo.b_thm", "Foo.a_def"})
            b_sigs = ege.semantic_signatures(str(out / "Foo.B.ndjson"))
            self.assertEqual(set(b_sigs), {"Foo.b_thm", "Foo.a_def"})

            # Second run hits mtime cache -> 0 `--gate2-batch` invocations!
            rep2 = ege.run_gate2_pipeline(
                lib_dirs=[str(lib)],
                cache_dir=str(cache),
                out_dir=str(out),
                targets=["Foo.B"],
                exporter=str(fake_bin),
                roots=["Foo"],
            )
            self.assertEqual(rep2["exported"], 1)
            calls = calls_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(calls, ["--imports 3", "--gate2-batch 2", "--imports 3"])

            # Corrupting a cached NDJSON (missing trailing newline, as from a killed process) must invalidate cache and re-export!
            cached_ndjsons = sorted(cache.glob("*.ndjson"))
            self.assertEqual(len(cached_ndjsons), 2)
            cached_ndjsons[0].write_bytes(b'{"meta":')
            rep3 = ege.run_gate2_pipeline(
                lib_dirs=[str(lib)],
                cache_dir=str(cache),
                out_dir=str(out),
                targets=["Foo.B"],
                exporter=str(fake_bin),
                roots=["Foo"],
            )
            self.assertEqual(rep3["exported"], 1)
            calls_after_corrupt = calls_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(calls_after_corrupt, ["--imports 3", "--gate2-batch 2", "--imports 3", "--imports 3", "--gate2-batch 1"])

    def test_export_modules_preserves_guillemet_boundaries(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lib = Path(td) / "lib"
            out = Path(td) / "out"
            # Dotted directory `Arxiv/1102.4662/Main.olean` alongside `Arxiv/1102/4662/Main.olean`: must NOT collide!
            (lib / "Arxiv" / "1102.4662").mkdir(parents=True)
            (lib / "Arxiv" / "1102" / "4662").mkdir(parents=True)
            (lib / "Arxiv" / "1102.4662" / "Base.olean").write_bytes(b"base")
            (lib / "Arxiv" / "1102.4662" / "Main.olean").write_bytes(b"main")
            (lib / "Arxiv" / "1102" / "4662" / "Main.olean").write_bytes(b"other")

            fake_bin = Path(td) / "fake-exporter"
            fake_bin.write_text(
                """#!/usr/bin/env python3
import json, pathlib, sys
flag, list_file = sys.argv[1], sys.argv[2]
rows = [ln for ln in pathlib.Path(list_file).read_text().splitlines() if ln]
if flag == "--imports":
    for r in rows:
        if r.endswith("1102.4662/Main.olean"):
            print(json.dumps(["Arxiv.«1102.4662».Base"]))
        else:
            print(json.dumps([]))
elif flag == "--batch":
    for r in rows:
        dest = r.split("\\t")[0]
        pathlib.Path(dest).write_text('{"meta":{}}\\n')
""",
                encoding="utf-8",
            )
            os.chmod(fake_bin, os.stat(fake_bin).st_mode | stat.S_IXUSR)

            stats = exm.export_library(
                libs=[str(lib)],
                roots=["Arxiv.«1102.4662».Main"],
                exporter=str(fake_bin),
                out_dir=str(out),
                jobs=2,
            )
            self.assertEqual(stats["compiled_modules_on_disk"], 3)
            self.assertEqual(stats["modules"], 2)
            mod_list = (out / "modules.list").read_text(encoding="utf-8").splitlines()
            self.assertEqual(
                [Path(p).name for p in mod_list],
                ["Arxiv.«1102.4662».Base.ndjson", "Arxiv.«1102.4662».Main.ndjson"],
            )


if __name__ == "__main__":
    unittest.main()
