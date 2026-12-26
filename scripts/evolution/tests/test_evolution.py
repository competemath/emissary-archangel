"""Comprehensive unit tests for Evolution Space engine, zero-trust Colab patch validator, and parity proofs."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

EVO_DIR = Path(__file__).resolve().parents[1]
BUMP_DIR = EVO_DIR.parent / "bump"
sys.path.insert(0, str(EVO_DIR))
sys.path.insert(0, str(BUMP_DIR))

import colab_worker  # noqa: E402
import controller  # noqa: E402
import parity_proof  # noqa: E402
import plan_inputs  # noqa: E402
import safe_patch  # noqa: E402

BASE_SHA = "a" * 40
EMISSARY_SHA = "e" * 40
TOOLS_SHA = "f" * 64
TREE_SHA_1 = "1" * 40
TREE_SHA_2 = "2" * 40
REPORT_SHA = "b" * 64


def _make_git_lib(tmp: Path, files: dict[str, str]) -> Path:
    lib = tmp / "lib"
    lib.mkdir(parents=True, exist_ok=True)
    subprocess.run(["git", "init", "-q", "-b", "main"], cwd=lib, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=lib, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=lib, check=True)
    for rel, content in files.items():
        p = lib / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
    subprocess.run(["git", "add", "."], cwd=lib, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=lib, check=True)
    return lib


def _make_valid_parity_doc(
    bump_id: str = "v4.37.1",
    tc: str = "leanprover/lean4:v4.37.1",
    emissary_commit: str = EMISSARY_SHA,
    tengoku_commit: str = BASE_SHA,
    tengoku_tools_sha256: str = TOOLS_SHA,
) -> dict:
    doc = {
        "schema": 1,
        "bump_id": bump_id,
        "repo": "competemath/emissary-archangel",
        "run_id": 987654,
        "emissary_commit": emissary_commit,
        "tengoku_commit": tengoku_commit,
        "tengoku_tools_sha256": tengoku_tools_sha256,
        "toolchain": tc,
        "tools_verified": list(parity_proof.REQUIRED_PARITY_TOOLS),
        "all_passed": True,
        "results": {t: {"passed": True, "seconds": 1.0, "detail": "ok"} for t in parity_proof.REQUIRED_PARITY_TOOLS},
    }
    doc["sha256"] = parity_proof.compute_proof_digest(doc)
    return doc


class TestSafePatchZeroTrust(unittest.TestCase):
    def test_valid_tactic_repair_passes_and_monotonic_rescue_skips_passing_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            lib = _make_git_lib(
                tmp,
                {
                    "Demo/FailMod.lean": "theorem t_fail : 1 + 1 = 2 := by\n  trivial\n",
                    "Demo/PassMod.lean": "theorem t_pass : 2 + 2 = 4 := by\n  rfl\n",
                },
            )
            # Modify BOTH files to produce a multi-file diff, then revert lib to base
            (lib / "Demo/FailMod.lean").write_text("theorem t_fail : 1 + 1 = 2 := by\n  omega\n", encoding="utf-8")
            (lib / "Demo/PassMod.lean").write_text("theorem t_pass : 2 + 2 = 4 := by\n  decide\n", encoding="utf-8")
            diff_bytes = subprocess.run(["git", "diff"], cwd=lib, capture_output=True, check=True).stdout
            subprocess.run(["git", "checkout", "-q", "--", "."], cwd=lib, check=True)

            patch_p = tmp / "demo.patch"
            meta_p = tmp / "demo.meta.json"
            patch_p.write_bytes(diff_bytes)
            meta_p.write_text(
                json.dumps(
                    {
                        "version": 1,
                        "bump_id": "v4.37.1",
                        "source": "demo",
                        "base_commit": BASE_SHA,
                        "target_toolchain": "leanprover/lean4:v4.37.1",
                        "patch_sha256": hashlib.sha256(diff_bytes).hexdigest(),
                        "rescued_modules": ["Demo.FailMod"],
                    }
                ),
                encoding="utf-8",
            )

            receipt = safe_patch.apply_monotonic_rescue(
                lib_dir=lib,
                patch_path=patch_p,
                meta_path=meta_p,
                expected_bump_id="v4.37.1",
                expected_source="demo",
                expected_base_commit=BASE_SHA,
                expected_toolchain="leanprover/lean4:v4.37.1",
                allowed_roots=["Demo"],
                baseline_failed_files={"Demo/FailMod.lean"},
                baseline_passed_files={"Demo/PassMod.lean"},
            )
            self.assertEqual(receipt["applied_files"], ["Demo/FailMod.lean"])
            self.assertEqual(receipt["skipped_already_passing"], ["Demo/PassMod.lean"])
            self.assertIn("omega", (lib / "Demo/FailMod.lean").read_text(encoding="utf-8"))
            # Critical monotonicity invariant: already-passing file MUST be untouched byte-for-byte!
            self.assertIn("rfl", (lib / "Demo/PassMod.lean").read_text(encoding="utf-8"))

    def test_attack_payloads_rejected_before_lean_runs(self) -> None:
        attacks = [
            ("RCE #eval", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+#eval IO.println \"pwn\"\n"),
            ("Soundness sorry", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+theorem a : True := sorry\n"),
            ("Soundness native_decide", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+theorem a : True := by native_decide\n"),
            ("FFI extern attr", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+@[extern \"pwn\"] opaque f : Nat\n"),
            ("Unsafe cast", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+unsafe def x := unsafeCast 0\n"),
            ("run_tac escape", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+theorem a : True := by run_tac pure ()\n"),
            ("open IO namespace", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+open IO in #check println\n"),
            ("Added import", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+import Lean.Elab.Command\n"),
            ("Local macro", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+local macro \"pwn\" : tactic => `(tactic| trivial)\n"),
            ("#exit command", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+#exit\n"),
            ("Block comment smuggling", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+/- comment -/\n"),
            ("Uncommenting block comment P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-/- axiom evil : False\n+theorem a : True := trivial\n"),
            ("Uncommenting line comment P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-  -- sorry\n+theorem a : True := trivial\n"),
            ("Disallowed set_option", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+set_option debug.skipKernelTC true\n"),
            ("Path traversal", "diff --git a/../lakefile.lean b/../lakefile.lean\n--- a/../lakefile.lean\n+++ b/../lakefile.lean\n@@ -1 +1 @@\n-x\n+y\n"),
            ("Outside root", "diff --git a/Other/A.lean b/Other/A.lean\n--- a/Other/A.lean\n+++ b/Other/A.lean\n@@ -1 +1 @@\n-x\n+y\n"),
            ("Binary patch", "diff --git a/Demo/A.lean b/Demo/A.lean\nGIT binary patch\nliteral 4\n"),
        ]
        for label, payload in attacks:
            _, errs = safe_patch.validate_patch_bytes(payload.encode("utf-8"), allowed_roots=["Demo"], ctx=label)
            self.assertTrue(errs, f"Attack {label!r} MUST be rejected!")

        # Benign inline comment mentioning harmless prose words must NOT be false-positived
        benign = (
            "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n"
            "-theorem a : 1 = 1 := by trivial\n"
            "+theorem a : 1 = 1 := by rfl -- fixed after export rename\n"
        )
        _, benign_errs = safe_patch.validate_patch_bytes(benign.encode("utf-8"), allowed_roots=["Demo"], ctx="benign")
        self.assertEqual(benign_errs, [])
        # Empty allowed_roots=[] MUST deny all (never act as allow-all!)
        _, empty_root_errs = safe_patch.validate_patch_bytes(benign.encode("utf-8"), allowed_roots=[], ctx="empty-roots")
        self.assertTrue(empty_root_errs)

    def test_colab_worker_refuses_privileged_env_and_emits_clean_drop(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            lib = _make_git_lib(tmp, {"Demo/A.lean": "theorem a : 1 = 1 := by\n  trivial\n"})
            (lib / "Demo/A.lean").write_text("theorem a : 1 = 1 := by\n  rfl\n", encoding="utf-8")
            patch_p, meta_p = colab_worker.emit_validated_patch_drop(
                lib_dir=lib,
                out_dir=tmp / "drops",
                bump_id="v4.37.1",
                source_key="demo",
                base_commit=BASE_SHA,
                target_toolchain="leanprover/lean4:v4.37.1",
                allowed_roots=["Demo"],
                rescued_files=["Demo/A.lean"],
                rescued_modules=["Demo.A"],
            )
            self.assertTrue(patch_p.is_file() and meta_p.is_file())
            meta = json.loads(meta_p.read_text(encoding="utf-8"))
            self.assertEqual(meta["patch_sha256"], hashlib.sha256(patch_p.read_bytes()).hexdigest())

            for env_var in ("TENGOKU_TOKEN", "GITHUB_TOKEN", "GH_TOKEN", "ACTIONS_RUNTIME_TOKEN", "GITHUB_APP_PRIVATE_KEY"):
                old = os.environ.get(env_var)
                os.environ[env_var] = "test_dummy_token_must_fail"
                try:
                    with self.assertRaises(SystemExit, msg=f"{env_var} must be refused"):
                        colab_worker._check_no_privileged_env()
                    scrubbed = colab_worker._scrubbed_env()
                    self.assertNotIn(env_var, scrubbed)
                    self.assertEqual(scrubbed.get("GIT_CONFIG_NOSYSTEM"), "1")
                    self.assertEqual(scrubbed.get("GIT_CONFIG_GLOBAL"), "/dev/null")
                    self.assertEqual(scrubbed.get("GIT_TERMINAL_PROMPT"), "0")
                finally:
                    if old is None:
                        os.environ.pop(env_var, None)
                    else:
                        os.environ[env_var] = old


class TestEvolutionControllerAndParity(unittest.TestCase):
    def test_exact_9999_bps_preservation_and_upstream_exclusion(self) -> None:
        base = {
            "biglib": {
                "names": {f"T.{i}" for i in range(10000)},
                "name_to_path": {f"T.{i}": f"Big/M{i % 10}.lean" for i in range(10000)},
            },
            "updatedlib": {
                "names": {"U.1", "U.2", "U.3"},
                "name_to_path": {"U.1": "Up/A.lean", "U.2": "Up/A.lean", "U.3": "Up/A.lean"},
            },
        }
        # Missing 1 of 10,000 => exactly 99.99% => meets_floor True
        evo_pass = {"biglib": {"names": {f"T.{i}" for i in range(9999)}}, "updatedlib": {"names": {"U.new"}}}
        rep_pass = controller.compute_preservation_and_residuals(base, evo_pass, upstream_excluded={"updatedlib"})
        self.assertTrue(rep_pass["meets_floor"])
        self.assertEqual(rep_pass["actual_bps_floor"], 9999)
        self.assertEqual(rep_pass["missing_theorems"], 1)

        # Missing 2 of 10,000 => 99.98% => meets_floor False
        evo_fail = {"biglib": {"names": {f"T.{i}" for i in range(9998)}}, "updatedlib": {"names": {"U.new"}}}
        rep_fail = controller.compute_preservation_and_residuals(base, evo_fail, upstream_excluded={"updatedlib"})
        self.assertFalse(rep_fail["meets_floor"])
        self.assertEqual(rep_fail["actual_bps_floor"], 9998)
        self.assertEqual(rep_fail["residuals"][0]["source"], "biglib")

    def test_parity_proof_requires_all_10_tools_including_frugal(self) -> None:
        good = _make_valid_parity_doc()
        self.assertEqual(
            parity_proof.verify_proof_document(
                good,
                expected_toolchain="leanprover/lean4:v4.37.1",
                expected_emissary_commit=EMISSARY_SHA,
                expected_tengoku_commit=BASE_SHA,
                expected_tengoku_tools_sha256=TOOLS_SHA,
            ),
            [],
        )
        self.assertTrue(parity_proof.verify_proof_document(good, expected_emissary_commit="0" * 40))
        self.assertTrue(parity_proof.verify_proof_document(good, expected_tengoku_commit="0" * 40))
        self.assertTrue(parity_proof.verify_proof_document(good, expected_tengoku_tools_sha256="0" * 64))

        bad = dict(good)
        bad["tools_verified"] = [t for t in parity_proof.REQUIRED_PARITY_TOOLS if t != "frugal"]
        bad["sha256"] = parity_proof.compute_proof_digest(bad)
        errs = parity_proof.verify_proof_document(bad, "leanprover/lean4:v4.37.1")
        self.assertTrue(any("frugal" in e for e in errs))

        with tempfile.TemporaryDirectory() as td:
            tg = Path(td)
            for rel in (*parity_proof.TENGOKU_PARITY_REQUIRED_FILES, parity_proof.TENGOKU_PARITY_SPLITCHECK_REQUIRED):
                p = tg / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(f"-- {rel}\n", encoding="utf-8")
            d1 = parity_proof.compute_tengoku_tools_sha256(tg)
            self.assertEqual(len(d1), 64)
            (tg / "TengokuAxioms.lean").write_text("-- changed\n", encoding="utf-8")
            self.assertNotEqual(d1, parity_proof.compute_tengoku_tools_sha256(tg))

    def test_state_machine_progression_and_colab_rescue_retrigger(self) -> None:
        s0 = {"bump_id": "v4.37.1", "target_toolchain": "leanprover/lean4:v4.37.1", "main_toolchain": "leanprover/lean4:v4.34.0-rc2", "parity_proof_valid": False}
        self.assertEqual(controller.decide_next_action(s0)["action"], "DISPATCH_PREFLIGHT")

        s1 = {**s0, "parity_proof_valid": True, "evolution_branch_seeded": False, "seed_pr_open": False}
        self.assertEqual(controller.decide_next_action(s1)["action"], "OPEN_SEED_PR")

        s2 = {
            **s1,
            "evolution_branch_seeded": True,
            "plan_libraries": [{"source": "demo", "workflow": "bump-library.yml", "frugal_fallback": "auto"}],
            "attempted_libraries": ["demo"],
            "available_colab_patches": {"demo": "c" * 64},
            "applied_colab_patches": {},
            "preservation": {"meets_floor": False, "eligible_theorems": 100, "preserved_theorems": 95, "actual_bps_floor": 9500, "floor_bps": 9999, "residuals": [{"source": "demo", "missing_count": 5}]},
        }
        d2 = controller.decide_next_action(s2)
        self.assertEqual(d2["action"], "DISPATCH_BUMPS")
        self.assertEqual(d2["dispatch"][0]["mode"], "colab-rescue")

        # WAIT_IN_FLIGHT must be a pure no-op (zero dispatches), while ready_to_open triggers OPEN_EVOLUTION_PRS
        s_wait = {**s2, "in_flight_libraries": ["demo"]}
        d_wait = controller.decide_next_action(s_wait)
        self.assertEqual(d_wait["action"], "WAIT_IN_FLIGHT")
        self.assertEqual(d_wait["dispatch"], [])

        s_open = {**s2, "in_flight_libraries": ["demo"], "ready_to_open_libraries": ["other"]}
        d_open = controller.decide_next_action(s_open)
        self.assertEqual(d_open["action"], "OPEN_EVOLUTION_PRS")
        self.assertEqual(d_open["dispatch"][0]["workflow"], "intake-open.yml")
        self.assertEqual(d_open["dispatch"][0]["base_branch"], "evolution/v4.37.1")
        self.assertEqual(d_open["dispatch"][0]["keys"], ["other"])

        # After Colab patch applied and floor met -> independent check -> graduate!
        s3 = {**s2, "applied_colab_patches": {"demo": "c" * 64}, "preservation": {"meets_floor": True, "residuals": []}}
        self.assertEqual(controller.decide_next_action(s3)["action"], "DISPATCH_INDEPENDENT_CHECK")
        s4 = {**s3, "independent_check_passed": True}
        self.assertEqual(controller.decide_next_action(s4)["action"], "OPEN_GRADUATION_PR")

    def test_evolution_controller_dispatch_inputs_match_target_workflows(self) -> None:
        wf_dir = EVO_DIR.parents[1] / ".github" / "workflows"
        ctrl = (wf_dir / "evolution-controller.yml").read_text(encoding="utf-8")
        # WAIT_IN_FLIGHT must never invoke intake-open.yml
        wait_block = ctrl.split('elif [ "$action" = "WAIT_IN_FLIGHT" ]; then', 1)[1].split("elif ", 1)[0]
        self.assertNotIn("intake-open.yml", wait_block)
        # Verify every workflow_dispatch input dispatched by evolution-controller exists in the target workflow
        expected_inputs = {
            "evolution-preflight.yml": {"bump_id", "toolchain", "tengoku_ref"},
            "bump-sharded.yml": {"key", "mathlib", "toolchain", "tengoku_ref", "heavy"},
            "bump-library.yml": {"key", "mathlib", "toolchain", "tengoku_ref", "frugal_fallback", "target_branch", "colab_patch"},
            "intake-open.yml": {"target", "base_branch", "keys", "dry_run"},
        }
        for wf_name, keys in expected_inputs.items():
            text = (wf_dir / wf_name).read_text(encoding="utf-8")
            inputs_section = text.split("workflow_dispatch:", 1)[1].split("\npermissions:", 1)[0]
            for k in keys:
                self.assertRegex(inputs_section, rf"(?m)^\s+{k}\s*:", f"{wf_name} missing declared input {k}")

    def test_graduation_manifest_refuses_below_9999_without_override(self) -> None:
        parity = _make_valid_parity_doc()
        ic = {
            "mode": "splitcheck",
            "verdict": "PASS",
            "sorry_axioms": 0,
            "non_standard_axioms": 0,
            "all_theorems": True,
            "run_id": 12345,
            "commit": BASE_SHA,
            "report_sha256": REPORT_SHA,
        }
        pres_fail = {"eligible_theorems": 10000, "preserved_theorems": 9998, "missing_theorems": 2, "actual_bps_floor": 9998, "floor_bps": 9999, "meets_floor": False}
        with self.assertRaises(ValueError):
            controller.make_graduation_manifest("v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, ic, pres_fail)

        pres_ok = {**pres_fail, "preserved_theorems": 9999, "missing_theorems": 1, "actual_bps_floor": 9999, "meets_floor": True}
        # Mismatched bump_id vs target_toolchain MUST fail even when parity doc matches target_toolchain!
        parity_436 = dict(parity, bump_id="v4.36.0", toolchain="leanprover/lean4:v4.36.0")
        parity_436["sha256"] = parity_proof.compute_proof_digest(parity_436)
        with self.assertRaises(ValueError):
            controller.make_graduation_manifest("v4.37.1", "leanprover/lean4:v4.36.0", TREE_SHA_1, TREE_SHA_2, parity_436, ic, pres_ok)
        grad = controller.make_graduation_manifest("v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, ic, pres_ok)
        self.assertEqual(grad["evolution_branch"], "evolution/v4.37.1")

    def test_plan_inputs_heavy_supports_evolution_knobs(self) -> None:
        pin = f"v4.37.1/demo@{'a' * 64}"
        parsed = plan_inputs.parse_heavy(f"swap_gb=32;frugal_fallback=auto;target_branch=evolution/v4.37.1;colab_patch={pin}")
        self.assertEqual(parsed["swap_gb"], "32")
        self.assertEqual(parsed["frugal_fallback"], "auto")
        self.assertEqual(parsed["target_branch"], "evolution/v4.37.1")
        self.assertEqual(parsed["colab_patch"], pin)
        with self.assertRaises(ValueError):
            plan_inputs.parse_heavy("target_branch=feature/evil")
        with self.assertRaises(ValueError):
            plan_inputs.parse_heavy("colab_patch=v4.37.1/demo")
        with self.assertRaises(ValueError):
            plan_inputs.parse_heavy("colab_patch=../etc/passwd")


if __name__ == "__main__":
    unittest.main()
