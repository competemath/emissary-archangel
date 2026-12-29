"""The real Gate2.lean, run by a real Lean on small cases (no Tengoku tree needed: the Vendor modules import only Lean).

Regression, 2026-10-05: the original is replayed into the session as a STATEMENT-ONLY AXIOM (server.py), and nothing stopped the submitted proof of
`NewType → OldType` from citing it, so `fun _ => Old n` "proved" the entailment for any new statement: an unrelated translation got GATE2_PASS.

The Vendor modules are copied into a temporary Lake project without the tree dependency (gate2/lakefile.toml requires it) and built once; each case writes a
Lean file that imports them, stands in for the replay (the export loader is the one thing not exercised) and runs `#gate2_verify`.
"""

from __future__ import annotations

import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

GATE2 = Path(__file__).resolve().parent.parent
HAVE_LEAN = shutil.which("lake") is not None

STAND_IN = """
open Lean Elab Command in
/-- What the replay leaves behind: the original's constants in `importedConstantsRef` as the export had them (a theorem), and in the environment as a
statement-only axiom. -/
run_cmd (do
  for n in [`Old] do
    let some ci := (← getEnv).find? n | throwError "no {n}"
    importedConstantsRef.modify (·.insert n (.thmInfo { toConstantVal := ci.toConstantVal, value := mkConst ``True.intro, all := [n] })) : CommandElabM Unit)
"""


@unittest.skipUnless(HAVE_LEAN, "needs a Lean toolchain (lake on PATH): run by the gate2-tests workflow")
class Gate2Lean(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.proj = Path(cls.tmp.name) / "proj"
        shutil.copytree(GATE2 / "Vendor", cls.proj / "Vendor")
        shutil.copy(GATE2 / "Vendor.lean", cls.proj / "Vendor.lean")
        shutil.copy(GATE2 / "lean-toolchain", cls.proj / "lean-toolchain")
        (cls.proj / "lakefile.toml").write_text('name = "gate2test"\ndefaultTargets = ["Vendor"]\n\n[[lean_lib]]\nname = "Vendor"\n')
        r = subprocess.run(["lake", "build", "Vendor"], cwd=cls.proj, capture_output=True, text=True, check=False)
        assert r.returncode == 0, r.stdout[-1500:] + r.stderr[-1500:]

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def verdict(self, declarations: str, call: str) -> str:
        f = self.proj / "Case.lean"
        f.write_text("import Vendor.Gate2\nopen Lean Elab Command\n" + declarations + STAND_IN + call + "\n")
        r = subprocess.run(["lake", "env", "lean", "Case.lean"], cwd=self.proj, capture_output=True, text=True, check=False)
        out = r.stdout + r.stderr
        m = re.search(r"GATE2_(PASS|FAIL)[^\n]*", out)
        self.assertIsNotNone(m, out[-1500:])
        return m.group(0)

    OLD = "axiom Old : ∀ n : Nat, n + 0 = n\n"

    def test_the_same_statement_passes_with_the_identity(self):
        v = self.verdict(self.OLD + "theorem NewSame : ∀ m : Nat, m + 0 = m := fun m => Nat.add_zero m\n", '#gate2_verify "NewSame" "Old" "Bridge" "fun h => h"')
        self.assertTrue(v.startswith("GATE2_PASS"), v)

    def test_a_proof_that_cites_the_original_does_not_certify_an_unrelated_statement(self):
        # the bug: the original is an axiom in the session, so `fun _ => Old n` proved `new → old` for ANY new
        v = self.verdict(self.OLD + "theorem NewUnrelated : ∀ n : Nat, n ≤ n + 1 := fun n => Nat.le_succ n\n", '#gate2_verify "NewUnrelated" "Old" "BridgeCheat" "fun _ => Old n"')
        self.assertTrue(v.startswith("GATE2_FAIL"), v)
        self.assertIn("bridge_cites_the_original", v)

    def test_citing_the_original_is_refused_even_for_a_statement_that_does_imply_it(self):
        v = self.verdict(self.OLD + "theorem NewSame : ∀ n : Nat, n + 0 = n := fun n => Nat.add_zero n\n", '#gate2_verify "NewSame" "Old" "Bridge" "fun _ => Old n"')
        self.assertTrue(v.startswith("GATE2_FAIL"), v)
        self.assertIn("bridge_cites_the_original", v)

    def test_a_weaker_translation_is_still_rejected(self):
        old = "axiom Old : ∀ n : Nat, 0 < n → n ≠ 0\n"
        v = self.verdict(old + "theorem NewWeak : ∀ n : Nat, 1 < n → n ≠ 0 := fun n h => Nat.ne_of_gt (by omega)\n", '#gate2_verify "NewWeak" "Old" "Bridge" "fun h => h"')
        self.assertTrue(v.startswith("GATE2_FAIL"), v)

    def test_a_real_bridge_through_a_tree_lemma_is_still_accepted(self):
        # the fix must not forbid helper lemmas that are not the original: `0 + n = n` gives `n + 0 = n` through Nat.add_zero and Nat.zero_add
        v = self.verdict(
            self.OLD + "theorem NewZeroAdd : ∀ n : Nat, 0 + n = n := fun n => Nat.zero_add n\n",
            '#gate2_verify "NewZeroAdd" "Old" "Bridge" "fun _ => Nat.add_zero n"',
        )
        self.assertTrue(v.startswith("GATE2_PASS"), v)

    def test_a_private_name_is_read_back_as_the_declaration_lean_made(self):
        """padic-l-functions (bump run 42427653347, 7 Nov 2026): 474 of 1,253 records were private lemmas and none was judged ('old_name_not_in_export'),
        because `_private.<Module>.0.<name>` was split into string parts and the `0` became `«0»`. A real private theorem's real name, printed as Lean prints it
        and parsed back, must be that declaration; so must a name with a part in guillemets, one with a guillemet inside a quoted part, and one with a bare `»`."""
        f = self.proj / "Names.lean"
        f.write_text("""import Vendor.Gate2
open Lean Elab Command

namespace PadicLFunctions.Coleman
private theorem norm_sub_one_eq : True := trivial
end PadicLFunctions.Coleman
theorem «1102.4662».«1».x : True := trivial

run_cmd (do
  let env ← getEnv
  let priv := (env.constants.toList.map (·.1)).filter (fun n => n.isInternal && (toString n).endsWith "norm_sub_one_eq")
  let some p := priv.head? | throwError "no private name"
  let back := parseDottedName (toString p)
  unless back == p do throwError "private name read back as {back}, not {p}"
  unless env.contains back do throwError "{back} is not in the environment"
  let q := ``«1102.4662».«1».x
  unless parseDottedName (toString q) == q do throwError "quoted name read back as {parseDottedName (toString q)}, not {q}"
  unless parseDottedName "Foo.bar_1.baz" == `Foo.bar_1.baz do throwError "ordinary name changed"
  -- a guillemet inside a quoted component is a character of it: Lean prints the component `a«b` as `«a«b»`
  let g := Name.mkStr (Name.mkStr .anonymous "Foo") "a«b"
  unless toString g == "Foo.«a«b»" do throwError "Lean printed {toString g}, not Foo.«a«b»"
  unless parseDottedName (toString g) == g do throwError "a guillemet inside a quoted part: read back as {repr (parseDottedName (toString g))}"
  -- a component holding `»` cannot be quoted, and Lean prints it bare: it is read back whole
  let h := Name.mkStr (Name.mkStr .anonymous "Foo") "a»b"
  unless parseDottedName (toString h) == h do throwError "a bare » read back as {repr (parseDottedName (toString h))}"
  logInfo m!"NAMES_OK {p}" : CommandElabM Unit)
""")
        r = subprocess.run(["lake", "env", "lean", "Names.lean"], cwd=self.proj, capture_output=True, text=True, check=False)
        out = r.stdout + r.stderr
        self.assertIn("NAMES_OK", out, out[-1500:])
        self.assertIn("_private.", out)

    def test_the_name_guards_still_hold(self):
        # the translation reusing the original's name is the v0.0.4 tautology
        v = self.verdict(self.OLD, '#gate2_verify "Old" "Old" "Bridge" "fun h => h"')
        self.assertIn("GATE2_FAIL", v)
        self.assertIn("new_name_is_an_export_name", v)

    def test_compat_shims_install_cleanly_on_lean_core(self):
        server_src = (GATE2 / "server.py").read_text()
        m = re.search(r'^_HEADER = """(.*?)^"""', server_src, re.S | re.M)
        self.assertIsNotNone(m)
        core = m.group(1).replace("import Mathlib\n", "", 1)
        (self.proj / "Vendor" / "Core.lean").write_text(core)
        r_build = subprocess.run(["lake", "build", "Vendor.Core"], cwd=self.proj, capture_output=True, text=True, check=False)
        self.assertEqual(r_build.returncode, 0, r_build.stdout[-1500:] + r_build.stderr[-1500:])
        f = self.proj / "CompatCase.lean"
        f.write_text(
            "import Vendor.Core\nopen Lean Elab Command\nset_option Elab.async false\n#gate2_install_compat\n"
            "run_cmd (do\n"
            "  let env ← getEnv\n"
            "  unless env.contains `Nat.elimOffset do throwError \"missing Nat.elimOffset\"\n"
            "  logInfo m!\"COMPAT_CORE_OK\" : CommandElabM Unit)\n"
        )
        r = subprocess.run(["lake", "env", "lean", "CompatCase.lean"], cwd=self.proj, capture_output=True, text=True, check=False)
        out = r.stdout + r.stderr
        self.assertEqual(r.returncode, 0, out[-1500:])
        self.assertIn("COMPAT_CORE_OK", out, out[-1500:])


if __name__ == "__main__":
    unittest.main()
