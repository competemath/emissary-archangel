#!/usr/bin/env python3
"""Unit tests for reseed_tengoku.py, stage_from_tengoku.py, and v4.38 warrant/parity wiring."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import controller
import parity_proof
import reseed_tengoku
import stage_from_tengoku


class TestReseedTengoku(unittest.TestCase):
    def test_extract_lean_exe_tail_and_strip_non_module(self) -> None:
        lake = (
            'name = "tengoku"\n[[lean_lib]]\nname = "Tengoku"\n\n'
            '# Extractor\n[[lean_exe]]\nname = "tengoku-extract"\nroot = "TengokuExtract"\n'
            '# Isnad\n[[lean_exe]]\nname = "tengoku-isnad"\nroot = "TengokuIsnad"\n'
        )
        tail = reseed_tengoku.extract_lean_exe_tail(lake)
        self.assertTrue(tail.startswith("# Extractor\n[[lean_exe]]"))
        self.assertIn("tengoku-isnad", tail)

        root_src = "module\npublic import Tengoku.Seed.Std\npublic import Tengoku.EquationalTheories\nset_option a false\n"
        cleaned = reseed_tengoku.strip_non_module_imports(root_src)
        self.assertNotIn("EquationalTheories", cleaned)
        self.assertIn("public import Tengoku.Seed.Std", cleaned)

    def test_filter_all_lean_preserves_non_intake(self) -> None:
        all_src = (
            "-- header\n"
            "import Tengoku\n"
            "import Tengoku.EquationalTheories\n"
            "import Tengoku.AlphaLib\n"
            "import Tengoku.BetaLib\n"
        )
        filtered = reseed_tengoku.filter_all_lean(all_src, {"AlphaLib", "BetaLib"})
        self.assertEqual(
            filtered, "-- header\nimport Tengoku\nimport Tengoku.EquationalTheories\n"
        )

    def test_reseed_end_to_end_offline(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tg = root / "tengoku"
            (tg / "scripts").mkdir(parents=True)
            (tg / "Tengoku" / "Seed").mkdir(parents=True)
            (tg / "Tengoku" / "AlphaLib").mkdir(parents=True)
            (tg / "Tengoku" / "EquationalTheories").mkdir(parents=True)
            (tg / "data" / "intake" / "alpha-lib").mkdir(parents=True)
            (tg / "widget" / "src").mkdir(parents=True)
            (tg / "widget" / "src" / "old.dsl").write_text("old\n", encoding="utf-8")
            (tg / "Tengoku" / "AlphaLib.lean").write_text(
                "import Tengoku\n", encoding="utf-8"
            )
            (tg / "Tengoku" / "AlphaLib" / "Mod.lean").write_text(
                "theorem t : True := trivial\n", encoding="utf-8"
            )
            (tg / "data" / "intake" / "alpha-lib" / "manifest.jsonl").write_text(
                '{"name":"t"}\n', encoding="utf-8"
            )
            (tg / "Tengoku" / "EquationalTheories.lean").write_text(
                "import Tengoku\n", encoding="utf-8"
            )
            (tg / "Tengoku" / "All.lean").write_text(
                "-- Everything\nimport Tengoku\nimport Tengoku.EquationalTheories\nimport Tengoku.AlphaLib\n",
                encoding="utf-8",
            )
            (tg / "lakefile.toml").write_text(
                'name = "tengoku"\n[[lean_lib]]\nname = "Tengoku"\n\n# Tool\n[[lean_exe]]\nname = "tengoku-isnad"\nroot = "TengokuIsnad"\n',
                encoding="utf-8",
            )
            # Stub seed.py simulating tengoku/scripts/seed.py side effects (overwriting lakefile.toml, adding public import EquationalTheories)
            (tg / "scripts" / "seed.py").write_text(
                "import argparse\nfrom pathlib import Path\n"
                "ap = argparse.ArgumentParser()\n"
                "ap.add_argument('--from', dest='src', required=True)\n"
                "ap.add_argument('--out', required=True)\n"
                "ap.add_argument('--manifest', default=None)\n"
                "a = ap.parse_args()\n"
                "out = Path(a.out)\n"
                "(out / 'Tengoku' / 'Seed' / 'Fresh.lean').write_text('theorem fresh : True := trivial\\n')\n"
                "(out / 'Tengoku.lean').write_text('module\\npublic import Tengoku.Seed.Fresh\\npublic import Tengoku.EquationalTheories\\n')\n"
                "(out / 'lakefile.toml').write_text('name = \"tengoku\"\\n[[lean_lib]]\\nname = \"Tengoku\"\\n')\n"
                "(out / 'SEED.md').write_text('# Seed\\n')\n",
                encoding="utf-8",
            )
            pkgs = root / "stage" / ".lake" / "packages"
            (pkgs / "mathlib").mkdir(parents=True)
            seed_manifest = root / "seed.json"
            (tg / "data" / "intake" / "equational-theories").mkdir(parents=True)
            (tg / "data" / "intake" / "equational-theories" / "manifest.jsonl").write_text(
                '{"name":"eq"}\n', encoding="utf-8"
            )
            seed_manifest.write_text(
                json.dumps(
                    {
                        "schema": 1,
                        "bump_id": "v4.38.0-rc2",
                        "baseline_intake_counts": {
                            "alpha-lib": 1,
                            "equational-theories": 1,
                        },
                    }
                ),
                encoding="utf-8",
            )

            summary = reseed_tengoku.reseed_tengoku(
                bump_id="v4.38.0-rc2",
                target_toolchain="leanprover/lean4:v4.38.0-rc2",
                tengoku_dir=tg,
                seed_manifest_path=seed_manifest,
                packages_dir=pkgs,
                compat_dir=root / "no-compat",
            )
            self.assertTrue(summary["preserved_lean_exe"])
            self.assertTrue(summary["removed_widget"])
            self.assertEqual(summary["cleared_intake_libraries"], 2)
            self.assertIn(
                "tengoku-isnad", (tg / "lakefile.toml").read_text(encoding="utf-8")
            )
            self.assertNotIn(
                "EquationalTheories", (tg / "Tengoku.lean").read_text(encoding="utf-8")
            )
            self.assertFalse((tg / "widget").exists())
            self.assertFalse((tg / "Tengoku" / "AlphaLib").exists())
            self.assertFalse((tg / "data" / "intake" / "alpha-lib").exists())
            self.assertFalse((tg / "data" / "intake" / "equational-theories").exists())
            self.assertTrue((tg / "Tengoku" / "EquationalTheories.lean").is_file())
            self.assertTrue((tg / "Tengoku" / "EquationalTheories").is_dir())
            self.assertEqual(
                (tg / "Tengoku" / "All.lean").read_text(encoding="utf-8"),
                "-- Everything\nimport Tengoku\nimport Tengoku.EquationalTheories\n",
            )
            self.assertEqual(
                (tg / "lean-toolchain").read_text(encoding="utf-8"),
                "leanprover/lean4:v4.38.0-rc2\n",
            )
            self.assertTrue(
                (tg / "data" / "evolution" / "v4.38.0-rc2" / "seed.json").is_file()
            )

    def test_long_key_merely_true_cleanup_root_restore_and_import_remap(self) -> None:
        long_key = "the-iwasawa-tower-law-for-ramanujan-s-third-order-mock-theta-function"
        self.assertEqual(len(long_key), 69)
        self.assertIsNotNone(reseed_tengoku.LIB_KEY_RE.fullmatch(long_key))
        self.assertIsNotNone(stage_from_tengoku.KEY_RE.fullmatch(long_key))
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tg = root / "tengoku"
            (tg / "scripts").mkdir(parents=True)
            (tg / "Tengoku" / "Seed" / "Basic" / "Logic").mkdir(parents=True)
            (tg / "Tengoku" / "Seed" / "Analysis" / "Real").mkdir(parents=True)
            (tg / "Tengoku" / "Seed" / "Data" / "Rat").mkdir(parents=True)
            (tg / "Tengoku" / "EquationalTheories").mkdir(parents=True)
            (tg / "Tengoku" / "MerelyTrue").mkdir(parents=True)
            (tg / "data" / "intake" / "merely-true").mkdir(parents=True)
            (tg / "data" / "intake" / long_key).mkdir(parents=True)
            (tg / "Tengoku" / "MerelyTrue.lean").write_text("import Tengoku\n", encoding="utf-8")
            (tg / "Tengoku" / "EquationalTheories.lean").write_text("import Tengoku.EquationalTheories.Sub\n", encoding="utf-8")
            (tg / "Tengoku" / "EquationalTheories" / "Sub.lean").write_text(
                "import Tengoku.Seed.Logic.Denumerable\n"
                "import Tengoku.Seed.Logic.Basic\n"
                "import Tengoku.Seed.Data.Real.Sqrt\n",
                encoding="utf-8",
            )
            (tg / "Tengoku" / "All.lean").write_text(
                "-- header\nimport Tengoku.MerelyTrue\nimport Tengoku\nimport Tengoku.EquationalTheories\n",
                encoding="utf-8",
            )
            (tg / "lakefile.toml").write_text('name = "tengoku"\n', encoding="utf-8")
            # Stub seed.py that intentionally unlinks Tengoku/EquationalTheories.lean (simulating older seed.py)
            (tg / "scripts" / "seed.py").write_text(
                "import argparse\nfrom pathlib import Path\n"
                "ap = argparse.ArgumentParser()\n"
                "ap.add_argument('--from', dest='src', required=True)\n"
                "ap.add_argument('--out', required=True)\n"
                "ap.add_argument('--manifest', default=None)\n"
                "a = ap.parse_args()\n"
                "out = Path(a.out)\n"
                "(out / 'Tengoku' / 'EquationalTheories.lean').unlink(missing_ok=True)\n"
                "(out / 'Tengoku' / 'Seed' / 'Basic' / 'Denumerable.lean').write_text('')\n"
                "(out / 'Tengoku' / 'Seed' / 'Basic' / 'Logic' / 'Basic.lean').write_text('')\n"
                "(out / 'Tengoku' / 'Seed' / 'Analysis' / 'Real' / 'Sqrt.lean').write_text('')\n"
                "(out / 'Tengoku' / 'Seed' / 'Data' / 'Rat' / 'Denumerable.lean').write_text('')\n"
                "(out / 'Tengoku.lean').write_text('module\\n')\n",
                encoding="utf-8",
            )
            pkgs = root / "stage" / ".lake" / "packages"
            (pkgs / "mathlib").mkdir(parents=True)
            seed_manifest = root / "seed.json"
            seed_manifest.write_text(
                json.dumps(
                    {
                        "schema": 1,
                        "bump_id": "v4.38.0-rc2",
                        "baseline_intake_counts": {"merely-true": 5, long_key: 12},
                    }
                ),
                encoding="utf-8",
            )
            summary = reseed_tengoku.reseed_tengoku(
                bump_id="v4.38.0-rc2",
                target_toolchain="leanprover/lean4:v4.38.0-rc2",
                tengoku_dir=tg,
                seed_manifest_path=seed_manifest,
                packages_dir=pkgs,
                compat_dir=root / "no-compat",
            )
            self.assertEqual(summary["cleared_intake_libraries"], 2)
            self.assertEqual(summary["remapped_seed_imports"], 3)
            self.assertTrue((tg / "Tengoku" / "EquationalTheories.lean").is_file())
            self.assertFalse((tg / "Tengoku" / "MerelyTrue").exists())
            self.assertFalse((tg / "Tengoku" / "MerelyTrue.lean").exists())
            self.assertNotIn("MerelyTrue", (tg / "Tengoku" / "All.lean").read_text(encoding="utf-8"))
            sub_txt = (tg / "Tengoku" / "EquationalTheories" / "Sub.lean").read_text(encoding="utf-8")
            self.assertIn("import Tengoku.Seed.Basic.Denumerable\n", sub_txt)
            self.assertIn("import Tengoku.Seed.Basic.Logic.Basic\n", sub_txt)
            self.assertIn("import Tengoku.Seed.Analysis.Real.Sqrt\n", sub_txt)

    def test_tier_compat_patch_validation_and_v438_patch(self) -> None:
        v438_patch = HERE / "tier_compat" / "v4.38.0-rc2" / "equational-theories.patch"
        touched = reseed_tengoku.validate_tier_compat_patch(v438_patch.read_text(encoding="utf-8"))
        self.assertEqual(
            touched,
            [
                "Tengoku/EquationalTheories/Asterix.lean",
                "Tengoku/EquationalTheories/CentralGroupoids.lean",
                "Tengoku/EquationalTheories/ForMathlib/Definability.lean",
                "Tengoku/EquationalTheories/Mathlib/Order/Greedy.lean",
            ],
        )
        for bad_name, bad_patch in (
            (
                "outside-namespace",
                "diff --git a/Tengoku/Native/Foo.lean b/Tengoku/Native/Foo.lean\n"
                "--- a/Tengoku/Native/Foo.lean\n+++ b/Tengoku/Native/Foo.lean\n@@ -1 +1 @@\n-a\n+b\n",
            ),
            (
                "new-file",
                "diff --git a/Tengoku/EquationalTheories/New.lean b/Tengoku/EquationalTheories/New.lean\n"
                "new file mode 100644\n--- /dev/null\n+++ b/Tengoku/EquationalTheories/New.lean\n@@ -0,0 +1 @@\n+x\n",
            ),
            (
                "sorry-token",
                "diff --git a/Tengoku/EquationalTheories/A.lean b/Tengoku/EquationalTheories/A.lean\n"
                "--- a/Tengoku/EquationalTheories/A.lean\n+++ b/Tengoku/EquationalTheories/A.lean\n"
                "@@ -1 +1 @@\n-theorem t : True := trivial\n+theorem t : True := sorry\n",
            ),
            (
                "midline-comment-mask",
                "diff --git a/Tengoku/EquationalTheories/A.lean b/Tengoku/EquationalTheories/A.lean\n"
                "--- a/Tengoku/EquationalTheories/A.lean\n+++ b/Tengoku/EquationalTheories/A.lean\n"
                '@@ -1 +1 @@\n-theorem t : True := trivial\n+def s := "--"; theorem t : True := sorry\n',
            ),
            (
                "header-mismatch",
                "diff --git a/Tengoku/EquationalTheories/A.lean b/Tengoku/EquationalTheories/A.lean\n"
                "--- a/Tengoku/EquationalTheories/A.lean\n+++ b/Tengoku/EquationalTheories/B.lean\n"
                "@@ -1 +1 @@\n-a\n+b\n",
            ),
        ):
            with self.subTest(bad_name):
                with self.assertRaises(ValueError):
                    reseed_tengoku.validate_tier_compat_patch(bad_patch)

        # Actually apply a synthetic compat patch via apply_tier_compat_patch() and verify content & quoted import remap
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tg = root / "tg"
            compat_root = root / "compat"
            (tg / "Tengoku" / "EquationalTheories").mkdir(parents=True)
            (tg / "Tengoku" / "Seed" / "Basic").mkdir(parents=True)
            (tg / "Tengoku" / "Seed" / "Basic" / "1-Quoted.lean").write_text("", encoding="utf-8")
            target = tg / "Tengoku" / "EquationalTheories" / "Demo.lean"
            target.write_text("import Tengoku.Seed.Old.«1-Quoted»\ntheorem t : True := by simp; trivial\n", encoding="utf-8")
            pdir = compat_root / "v4.38.0-rc2"
            pdir.mkdir(parents=True)
            (pdir / "equational-theories.patch").write_text(
                "diff --git a/Tengoku/EquationalTheories/Demo.lean b/Tengoku/EquationalTheories/Demo.lean\n"
                "--- a/Tengoku/EquationalTheories/Demo.lean\n"
                "+++ b/Tengoku/EquationalTheories/Demo.lean\n"
                "@@ -1,2 +1,2 @@\n"
                " import Tengoku.Seed.Old.«1-Quoted»\n"
                "-theorem t : True := by simp; trivial\n"
                "+theorem t : True := trivial\n",
                encoding="utf-8",
            )
            applied = reseed_tengoku.apply_tier_compat_patch(tg, "v4.38.0-rc2", compat_dir=compat_root)
            self.assertEqual(applied, ["Tengoku/EquationalTheories/Demo.lean"])
            # Applying the same compat patch a second time (e.g. pre-graduation preflight) must be idempotent
            self.assertEqual(reseed_tengoku.apply_tier_compat_patch(tg, "v4.38.0-rc2", compat_dir=compat_root), [])
            self.assertEqual(reseed_tengoku.remap_preserved_seed_imports(tg), 1)
            self.assertEqual(
                target.read_text(encoding="utf-8"),
                "import Tengoku.Seed.Basic.«1-Quoted»\ntheorem t : True := trivial\n",
            )

    def test_reconcile_folded_instance_suffixes_and_verify_targets(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tg = Path(td)
            (tg / "Tengoku" / "Seed" / "Std" / "Classes").mkdir(parents=True)
            (tg / "Tengoku" / "Seed" / "Order" / "Defs").mkdir(parents=True)
            (tg / "Tengoku" / "Seed" / "Lean").mkdir(parents=True)
            (tg / "Tengoku" / "Seed" / "Widgets" / "Component").mkdir(parents=True)
            (tg / "Tengoku" / "Seed" / "Tactic" / "Sat").mkdir(parents=True)

            (tg / "Tengoku" / "Seed" / "Init.lean").write_text("module\nimport Init\n", encoding="utf-8")
            (tg / "Tengoku" / "Seed" / "Std" / "Classes" / "Order.lean").write_text(
                "module\nnamespace Std\n/- Example:\nclass ToJson where\n-/\nclass LawfulBCmp where\nabbrev LawfulBOrd := LawfulBCmp\nend Std\n",
                encoding="utf-8",
            )
            # Quoted dotted module name in a folded package defining a `def` type alias
            (tg / "Tengoku" / "Seed" / "Std" / "Dotted.Alias.lean").write_text(
                "module\ndef FoldedDefAlias := Nat\n",
                encoding="utf-8",
            )
            # Mathlib file referencing instances of Batteries `abbrev` and dotted-module `def`: `_tengoku` must be stripped
            lin = tg / "Tengoku" / "Seed" / "Order" / "Defs" / "LinearOrder.lean"
            lin.write_text(
                "/-\nCopyright (c) 2016 Microsoft Corporation.\n"
                "Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); "
                "import paths rewritten, instance-name suffix `_mathlib` renamed `_tengoku`.\n"
                "-/\n"
                "module\n"
                "public import Tengoku.Seed.Std.Classes.Order\n"
                "public import Tengoku.Seed.Std.«Dotted.Alias»\n"
                'def quoteChar := \'"\'\n'
                '@[deprecated (since := "2026-12-10")] alias instLawfulBCmpCompare_tengoku := instLawfulBOrd_tengoku\n'
                "alias instFooFoldedDefAlias_tengoku := instBarFoldedDefAlias_tengoku\n",
                encoding="utf-8",
            )
            # Mathlib file referencing an instance of a core Lean class (Lean.ToJson PUnit): `_tengoku` must stay
            # even when an imported folded dependency mentions `class ToJson` inside a comment block!
            js = tg / "Tengoku" / "Seed" / "Lean" / "Json.lean"
            js.write_text(
                "/-\nCopyright (c) 2022 Eric Wieser.\n"
                "Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); "
                "import paths rewritten, instance-name suffix `_mathlib` renamed `_tengoku`.\n"
                "-/\n"
                "module\n"
                "public import Lean.Data.Json.FromToJson.Basic\n"
                "public import Tengoku.Seed.Std.Classes.Order\n"
                "public import Tengoku.Seed.Init\n"
                "attribute [nolint unusedArguments] Lean.instToJsonPUnit_tengoku.toJson\n",
                encoding="utf-8",
            )
            # ProofWidgets include_str file (real code) vs commented-out include_str (must be ignored)
            (tg / "Tengoku" / "Seed" / "Widgets" / "Component" / "Basic.lean").write_text(
                'module\ndef js := include_str ".." / ".." / "widget" / "js" / "a.js"\n',
                encoding="utf-8",
            )
            (tg / "Tengoku" / "Seed" / "Tactic" / "Sat" / "FromLRAT.lean").write_text(
                'module\n-- (include_str "full2.cnf")\n',
                encoding="utf-8",
            )

            reconciled = reseed_tengoku.reconcile_folded_instance_suffixes(tg)
            self.assertEqual(reconciled, ["Tengoku/Seed/Order/Defs/LinearOrder.lean"])
            lin_out = lin.read_text(encoding="utf-8")
            self.assertIn("alias instLawfulBCmpCompare := instLawfulBOrd\n", lin_out)
            self.assertIn("alias instFooFoldedDefAlias := instBarFoldedDefAlias\n", lin_out)
            self.assertNotIn("_tengoku", lin_out)
            self.assertIn("import paths rewritten.\n", lin_out)

            js_out = js.read_text(encoding="utf-8")
            self.assertIn("Lean.instToJsonPUnit_tengoku.toJson", js_out)
            self.assertIn("instance-name suffix `_mathlib` renamed `_tengoku`.", js_out)

            targets = reseed_tengoku.collect_seed_verify_targets(tg, reconciled_files=reconciled)
            self.assertEqual(
                targets,
                [
                    "Tengoku.Seed.Init",
                    "Tengoku.Seed.Lean.Json",
                    "Tengoku.Seed.Order.Defs.LinearOrder",
                    "Tengoku.Seed.Widgets.Component.Basic",
                ],
            )
            # Re-running reconciliation is idempotent
            self.assertEqual(reseed_tengoku.reconcile_folded_instance_suffixes(tg), [])


class TestStageFromTengoku(unittest.TestCase):
    def test_inverse_rewrite_source(self) -> None:
        src = (
            "import Tengoku\n"
            "import Tengoku.Seed.Data.Nat.Basic\n"
            "import Tengoku.Seed.Std.Data.List\n"
            "import Tengoku.Seed.Tactic.Aesop\n"
            "import Tengoku.Seed.Meta.Qq\n"
            "import Tengoku.Hellingerrepolean4.Hellinger.BentSmall\n"
            "public import Tengoku.Seed.Widgets.Component.Basic\n"
            "/-- doc\n"
            "@isnad1 id=foo from=translated src=- shape=1 vocab=2\n"
            "-/\n"
            "theorem t : True := trivial\n"
        )
        out = stage_from_tengoku.inverse_rewrite_source(src, "Hellingerrepolean4")
        self.assertIn("import Mathlib\n", out)
        self.assertIn("import Mathlib.Data.Nat.Basic\n", out)
        self.assertIn("import Batteries.Data.List\n", out)
        self.assertIn("import Aesop\n", out)
        self.assertIn("import Qq\n", out)
        self.assertIn("import Hellinger.BentSmall\n", out)
        self.assertIn("public import ProofWidgets.Component.Basic\n", out)
        self.assertNotIn("@isnad1", out)

    def test_stage_from_local_git_repo(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tg = root / "tg"
            tg.mkdir()
            subprocess.run(["git", "init", "-q", "-b", "main"], cwd=tg, check=True)
            subprocess.run(["git", "config", "user.email", "t@t"], cwd=tg, check=True)
            subprocess.run(["git", "config", "user.name", "t"], cwd=tg, check=True)
            (tg / "lean-toolchain").write_text(
                "leanprover/lean4:v4.34.0-rc2\n", encoding="utf-8"
            )
            mod_dir = tg / "Tengoku" / "Hellingerrepolean4" / "Hellinger"
            mod_dir.mkdir(parents=True)
            (tg / "Tengoku" / "Hellingerrepolean4" / "Deps.lean").write_text(
                "-- marker\n", encoding="utf-8"
            )
            (mod_dir / "Basic.lean").write_text(
                "import Tengoku.Seed.Algebra.Ring.Basic\nimport Tengoku.Hellingerrepolean4.Hellinger.Sub\n",
                encoding="utf-8",
            )
            (mod_dir / "Sub.lean").write_text(
                "import Tengoku\ntheorem s : True := trivial\n", encoding="utf-8"
            )
            (mod_dir / "2-special part.lean").write_text(
                "import Tengoku\ntheorem sp : True := trivial\n", encoding="utf-8"
            )
            subprocess.run(["git", "add", "-A"], cwd=tg, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=tg, check=True)

            out = root / "staged"
            info = stage_from_tengoku.stage_from_local_tengoku(
                key="hellingerrepolean4",
                roots=["Hellinger"],
                tengoku_dir=tg,
                tengoku_ref="main",
                out_dir=out,
            )
            self.assertEqual(info["modules_staged"], 3)
            self.assertFalse((out / "Deps.lean").exists())
            self.assertIn(
                "import Mathlib.Algebra.Ring.Basic",
                (out / "Hellinger" / "Basic.lean").read_text(encoding="utf-8"),
            )
            self.assertIn(
                "import Hellinger.Sub",
                (out / "Hellinger" / "Basic.lean").read_text(encoding="utf-8"),
            )
            self.assertIn(
                "import Hellinger.Basic",
                (out / "Hellinger.lean").read_text(encoding="utf-8"),
            )
            self.assertIn(
                "import Hellinger.«2-special part»",
                (out / "Hellinger.lean").read_text(encoding="utf-8"),
            )
            self.assertIn(
                'rev = "v4.34.0-rc2"',
                (out / "lakefile.toml").read_text(encoding="utf-8"),
            )

            # Simulate seeded `evolution` branch where prior intake bundles were cleared while `origin/main` still holds them
            main_branch = subprocess.check_output(["git", "-C", str(tg), "rev-parse", "--abbrev-ref", "HEAD"], text=True).strip()
            subprocess.run(["git", "-C", str(tg), "update-ref", "refs/remotes/origin/main", main_branch], check=True)
            subprocess.run(["git", "-C", str(tg), "checkout", "-q", "-b", "evolution"], check=True)
            subprocess.run(["git", "-C", str(tg), "rm", "-rf", "-q", "Tengoku/Hellingerrepolean4"], check=True)
            (tg / "lean-toolchain").write_text("leanprover/lean4:v4.38.0-rc2\n", encoding="utf-8")
            subprocess.run(["git", "-C", str(tg), "add", "-A"], check=True)
            subprocess.run(
                ["git", "-C", str(tg), "-c", "user.name=Test", "-c", "user.email=test@example.com", "commit", "-q", "-m", "seed"],
                check=True,
            )
            out_evo = Path(td) / "staged-from-evo-fallback"
            info_evo = stage_from_tengoku.stage_from_local_tengoku(
                key="hellingerrepolean4",
                roots=["Hellinger"],
                tengoku_dir=tg,
                tengoku_ref="evolution",
                out_dir=out_evo,
            )
            self.assertEqual(info_evo["modules_staged"], 3)
            self.assertEqual(info_evo["base_toolchain"], "leanprover/lean4:v4.34.0-rc2")
            self.assertTrue((out_evo / "Hellinger" / "Basic.lean").is_file())

            # Explicit pinned commit SHA must fail closed rather than silently falling back to origin/main
            evo_sha = subprocess.check_output(["git", "-C", str(tg), "rev-parse", "evolution"], text=True).strip()
            with self.assertRaises(RuntimeError):
                stage_from_tengoku.stage_from_local_tengoku(
                    key="hellingerrepolean4",
                    roots=["Hellinger"],
                    tengoku_dir=tg,
                    tengoku_ref=evo_sha,
                    out_dir=Path(td) / "staged-from-pinned-sha",
                )


class TestV438Wiring(unittest.TestCase):
    def test_parity_proof_v438_lean4export_pin(self) -> None:
        self.assertEqual(
            parity_proof.LEAN4EXPORT_PINS["v4.38"],
            "cd26dd8cde59abdaac66874e05bbfd4131d8452b",
        )

    def test_controller_accepts_warrant_independent_check_report(self) -> None:
        rep = {
            "warrant": {
                "repo": "https://github.com/competemath/warrant",
                "commit": "a" * 40,
                "declarations_checked": 68493,
                "errors": 0,
            },
            "shards": [{"shard": 0, "declarations_checked": 68493}],
            "axiom_scan": {
                "passed": True,
                "failures": [],
                "resting_on_other_axioms": {},
                "trusted_records": {
                    "total": 100,
                    "in_export": 100,
                    "resting_only_on_standard_axioms": 100,
                    "resting_on_more": [],
                    "missing_from_compiled_libraries": [],
                    "intake_not_under_manifest_name": [],
                    "not_in_export_libraries_not_compiled": {},
                },
            },
        }
        summary, errs = controller.extract_independent_check_summary(rep)
        self.assertEqual(errs, [])
        self.assertEqual(summary["mode"], "splitcheck")
        self.assertEqual(summary["verdict"], "PASS")


if __name__ == "__main__":
    unittest.main()
