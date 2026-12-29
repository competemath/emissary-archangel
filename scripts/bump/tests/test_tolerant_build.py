"""Header parsing of scripts/bump/tolerant_build.py: the scheduler orders modules by these imports, so a missed import
starts a module before its dependency (zkevm-clean: a multi-line copyright block hid every import below it)."""

import importlib.util
import sys
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location("tolerant_build", Path(__file__).resolve().parents[1] / "tolerant_build.py")
tb = importlib.util.module_from_spec(spec)
sys.modules["tolerant_build"] = tb
spec.loader.exec_module(tb)


class HeaderImports(unittest.TestCase):
    def test_copyright_block_then_imports(self):
        text = "/-\nCopyright (c) 2024 X. All rights reserved.\nReleased under Apache 2.0 license.\nAuthors: Y\n-/\nimport Mathlib.Data.Nat.Basic\nimport Clean.Utils.Misc\n\nnamespace A\n"
        self.assertEqual(tb.header_imports(text), ["Mathlib.Data.Nat.Basic", "Clean.Utils.Misc"])

    def test_module_keyword_public_imports_and_comments(self):
        text = "module\n\n-- a comment\npublic import Mathlib.Algebra.Group.Defs -- trailing\nmeta import Lean.Elab.Command\nimport all Foo.Bar\n/-! module doc\nimport NotAnImport\n-/\nimport After.Doc\ntheorem x : True := trivial\nimport Too.Late\n"
        self.assertEqual(tb.header_imports(text), ["Mathlib.Algebra.Group.Defs", "Lean.Elab.Command", "Foo.Bar", "After.Doc"])

    def test_nested_comment_and_prelude(self):
        text = "prelude\n/- outer /- inner -/ still outer\nimport Hidden -/\nimport Init.Core\n"
        self.assertEqual(tb.header_imports(text), ["Init.Core"])

    def test_no_imports(self):
        self.assertEqual(tb.header_imports("namespace Foo\nimport NotAHeader\n"), [])
        self.assertEqual(tb.header_imports(""), [])

    def test_guillemets_and_dotted_names(self):
        self.assertEqual(tb.header_imports("import Foo.«1102.4662».C\nimport «weird name».B\n"), ["Foo.«1102.4662».C", "«weird name».B"])


class CacheKeyIncludesToolchain(unittest.TestCase):
    def test_changing_lean_toolchain_invalidates_cached_olean(self):
        import argparse
        import tempfile
        from unittest import mock

        with tempfile.TemporaryDirectory() as d:
            lib = Path(d)
            (lib / "Foo").mkdir()
            (lib / "Foo" / "A.lean").write_text("import Init.Core\ndef a : Nat := 1\n")
            (lib / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc2\n")
            calls = []

            def fake_run(cmd, **kw):
                calls.append(cmd)
                olean = Path(cmd[-1])
                olean.parent.mkdir(parents=True, exist_ok=True)
                olean.write_bytes(b"olean-bytes")
                Path(str(olean) + ".ranges.json").write_text("[]")
                return mock.Mock(returncode=0, stdout="", stderr="")

            args = argparse.Namespace(
                lib=str(lib), roots="Foo", cache=str(lib / ".bump-cache"), timeout=5, deadline=0,
                frugal_fallback="off", frugal_bin="", jobs=1, modules="", own="",
            )
            with mock.patch.object(tb, "lake_env", return_value={"LEAN_PATH": ""}), mock.patch.object(tb.subprocess, "run", side_effect=fake_run):
                b1 = tb.Builder(args)
                b1.done["Foo.A"].set()
                b1.build_one("Foo.A")
                # Persist cache files the way build() / build_one writes them:
                kf, lf = b1.cache / "Foo.A.key", b1.cache / "Foo.A.log.json"
                self.assertEqual(len(calls), 1)
                # Write cache key from first run if build_one wrote it, and verify same toolchain hits cache
                b2 = tb.Builder(args)
                b2.build_one("Foo.A")
                self.assertTrue(b2.status["Foo.A"].get("cached"))
                self.assertEqual(len(calls), 1)
                # Switching lean-toolchain must miss cache and rebuild
                (lib / "lean-toolchain").write_text("leanprover/lean4:v4.38.0-rc2\n")
                b3 = tb.Builder(args)
                b3.build_one("Foo.A")
                self.assertFalse(b3.status["Foo.A"].get("cached", False))
                self.assertEqual(len(calls), 2)


if __name__ == "__main__":
    unittest.main()
