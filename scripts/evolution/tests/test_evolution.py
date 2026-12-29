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
NEW_UPSTREAM_SHA = "d" * 40
EMISSARY_SHA = "e" * 40
TOOLS_SHA = "f" * 64
TREE_SHA_1 = "1" * 40
TREE_SHA_2 = "2" * 40

EXPECTED_PARITY_TOOLS = frozenset(
    {
        "frugal",
        "olean-export",
        "splitcheck",
        "gate2-vendor",
        "tolerant-build",
        "tengoku-axioms",
        "tengoku-extract",
        "tengoku-isnad",
        "tengoku-leak",
        "command-keywords",
    }
)

EXPECTED_FORBIDDEN_ENV_VARS = frozenset(
    {
        "GITHUB_TOKEN",
        "GH_TOKEN",
        "ACTIONS_RUNTIME_TOKEN",
        "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
        "GITHUB_PRIVATE_KEY",
        "GITHUB_APP_PRIVATE_KEY",
        "TENGOKU_TOKEN",
        "INTAKE_APP_KEY",
        "DEAD_DROP_LEDGER_TOKEN",
        "EMISSARY_TOKEN",
    }
)


def _make_ic_report_and_meta(
    commit: str = BASE_SHA,
    toolchain: str = "leanprover/lean4:v4.37.1",
    tengoku_tree_sha: str = TREE_SHA_1,
    data_intake_tree_sha: str = TREE_SHA_2,
    nanoda_errors: int = 0,
    axiom_passed: bool = True,
    all_theorems: bool = True,
) -> tuple[dict, bytes]:
    rep = {
        "commit": commit,
        "toolchain": toolchain,
        "tengoku_tree_sha": tengoku_tree_sha,
        "data_intake_tree_sha": data_intake_tree_sha,
        "all_theorems": all_theorems,
        "nanoda": {"errors": nanoda_errors},
        "axiom_scan": {"passed": axiom_passed, "sorry_axioms": 0, "unexpected_axioms": []},
    }
    raw = (json.dumps(rep, sort_keys=True) + "\n").encode("utf-8")
    meta = {
        "mode": "splitcheck",
        "verdict": "PASS",
        "sorry_axioms": 0,
        "non_standard_axioms": 0,
        "all_theorems": all_theorems,
        "run_id": 12345,
        "commit": commit,
        "report_sha256": hashlib.sha256(raw).hexdigest(),
    }
    return meta, raw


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
        "tools_verified": sorted(EXPECTED_PARITY_TOOLS),
        "all_passed": True,
        "results": {t: {"passed": True, "seconds": 1.0, "detail": "ok"} for t in sorted(EXPECTED_PARITY_TOOLS)},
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

            orig_pass_bytes = (lib / "Demo/PassMod.lean").read_bytes()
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
            self.assertEqual((lib / "Demo/PassMod.lean").read_bytes(), orig_pass_bytes)

    def test_srcdir_internal_symlink_applies_while_external_escape_is_refused(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            lib = _make_git_lib(tmp, {"Src/Demo/FailMod.lean": "theorem t : 1 + 1 = 2 := by\n  trivial\n"})
            # Internal link_srcdir-style symlink stays strictly inside lib
            (lib / "Demo").symlink_to("Src/Demo")
            (lib / "Src/Demo/FailMod.lean").write_text("theorem t : 1 + 1 = 2 := by\n  omega\n", encoding="utf-8")
            raw_diff = (
                "diff --git a/Demo/FailMod.lean b/Demo/FailMod.lean\n"
                "--- a/Demo/FailMod.lean\n+++ b/Demo/FailMod.lean\n"
                "@@ -1,2 +1,2 @@\n theorem t : 1 + 1 = 2 := by\n-  trivial\n+  omega\n"
            ).encode("utf-8")
            (lib / "Src/Demo/FailMod.lean").write_text("theorem t : 1 + 1 = 2 := by\n  trivial\n", encoding="utf-8")
            patch_p = tmp / "demo.patch"
            meta_p = tmp / "demo.meta.json"
            patch_p.write_bytes(raw_diff)
            meta_p.write_text(
                json.dumps(
                    {
                        "version": 1,
                        "bump_id": "v4.37.1",
                        "source": "demo",
                        "base_commit": BASE_SHA,
                        "target_toolchain": "leanprover/lean4:v4.37.1",
                        "patch_sha256": hashlib.sha256(raw_diff).hexdigest(),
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
                baseline_passed_files=set(),
            )
            self.assertEqual(receipt["applied_files"], ["Demo/FailMod.lean"])
            self.assertEqual(receipt["failed_to_apply"], {})
            self.assertIn("omega", (lib / "Src/Demo/FailMod.lean").read_text(encoding="utf-8"))

            # Symlink escaping lib MUST still be rejected
            outside = tmp / "outside.lean"
            outside.write_text("theorem t : True := trivial\n", encoding="utf-8")
            (lib / "Escape.lean").symlink_to(outside)
            self.assertIsNone(safe_patch._resolve_regular_file_inside(lib, "Escape.lean"))

            # Final file symlink inside lib aliasing another file MUST also be rejected
            (lib / "Src/Demo/Alias.lean").symlink_to("FailMod.lean")
            self.assertIsNone(safe_patch._resolve_regular_file_inside(lib, "Demo/Alias.lean"))
            self.assertIsNone(safe_patch._resolve_regular_file_inside(lib, "Src/Demo/Alias.lean"))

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
            ("Multiline split set_option P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1,2 @@\n-theorem a : True := trivial\n+set_option\n+  debug.skipKernelTC true\n"),
            ("Dangling set_option P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+set_option\n"),
            ("Path traversal", "diff --git a/../lakefile.lean b/../lakefile.lean\n--- a/../lakefile.lean\n+++ b/../lakefile.lean\n@@ -1 +1 @@\n-x\n+y\n"),
            ("Outside root", "diff --git a/Other/A.lean b/Other/A.lean\n--- a/Other/A.lean\n+++ b/Other/A.lean\n@@ -1 +1 @@\n-x\n+y\n"),
            ("Binary patch", "diff --git a/Demo/A.lean b/Demo/A.lean\nGIT binary patch\nliteral 4\n"),
            ("String interpolation sorry P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+def s := s!\"val={sorry}\"\n"),
            ("String interpolation unsafeCast P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+def s := m!\"val={unsafeCast 0}\"\n"),
            ("String interpolation run_tac P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+def s := s!\"val={run_tac pure ()}\"\n"),
            ("Nested quote comment in interpolation P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+def s := s!\"{\"--\"} {sorry}\"\n"),
            ("Dash-dash inside string literal P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+def s := \"a--b\" ++ sorry\n"),
            ("Raw string with quote and dash-dash P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+def s := r#\"a \" -- \"# ++ sorry\n"),
            ("Char quote literal before dash-dash string P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+def s := '\"' ++ \"--\" ++ sorry\n"),
            ("Guillemet quote before dash-dash string P0", "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1 @@\n-theorem a : True := trivial\n+def «\"» := \"--\" ++ sorry\n"),
        ]
        for label, payload in attacks:
            _, errs = safe_patch.validate_patch_bytes(payload.encode("utf-8"), allowed_roots=["Demo"], ctx=label)
            self.assertTrue(errs, f"Attack {label!r} MUST be rejected!")

        # Benign inline comment AND benign string literal mentioning 'import' must NOT be false-positived
        benign = (
            "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1,2 @@\n"
            "-theorem a : 1 = 1 := by trivial\n"
            "+def msg : String := \"please import Foo\"\n"
            "+theorem a : 1 = 1 := by rfl -- fixed after export rename\n"
        )
        _, benign_errs = safe_patch.validate_patch_bytes(benign.encode("utf-8"), allowed_roots=["Demo"], ctx="benign")
        self.assertEqual(benign_errs, [])
        # Allowlisted multiline set_option works cleanly
        good_opt = (
            "diff --git a/Demo/A.lean b/Demo/A.lean\n--- a/Demo/A.lean\n+++ b/Demo/A.lean\n@@ -1 +1,2 @@\n"
            "-theorem a : 1 = 1 := by trivial\n"
            "+set_option\n"
            "+  maxHeartbeats 400000 in theorem a : 1 = 1 := by rfl\n"
        )
        _, opt_errs = safe_patch.validate_patch_bytes(good_opt.encode("utf-8"), allowed_roots=["Demo"], ctx="good-opt")
        self.assertEqual(opt_errs, [])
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

            # Independently assert full privileged-env denylist membership and test EVERY denylisted variable
            self.assertEqual(set(colab_worker.FORBIDDEN_ENV_VARS), EXPECTED_FORBIDDEN_ENV_VARS)
            self.assertEqual(len(colab_worker.FORBIDDEN_ENV_VARS), 10)
            for env_var in sorted(EXPECTED_FORBIDDEN_ENV_VARS):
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
    def test_exact_9999_bps_preservation_and_verified_upstream_exclusion(self) -> None:
        base = {
            "biglib": {
                "names": {f"T.{i}" for i in range(10000)},
                "name_to_path": {f"T.{i}": f"Big/M{i % 10}.lean" for i in range(10000)},
                "commits": {BASE_SHA},
                "toolchains": {"leanprover/lean4:v4.34.0-rc2"},
            },
            "updatedlib": {
                "names": {"U.1", "U.2", "U.3"},
                "name_to_path": {"U.1": "Up/A.lean", "U.2": "Up/A.lean", "U.3": "Up/A.lean"},
                "commits": {BASE_SHA},
                "toolchains": {"leanprover/lean4:v4.34.0-rc2"},
            },
        }
        # Unverified exclusion (unchanged commit) MUST raise ValueError (P0)
        evo_unchanged = {
            "biglib": {"names": {f"T.{i}" for i in range(9999)}, "commits": {BASE_SHA}, "toolchains": {"leanprover/lean4:v4.37.1"}},
            "updatedlib": {"names": {"U.new"}, "commits": {BASE_SHA}, "toolchains": {"leanprover/lean4:v4.37.1"}},
        }
        with self.assertRaises(ValueError):
            controller.compute_preservation_and_residuals(base, evo_unchanged, upstream_excluded={"updatedlib"})

        # Verified upstream commit advancement succeeds; missing 1 of 10,000 => exactly 99.99% => meets_floor True
        evo_pass = {
            "biglib": {"names": {f"T.{i}" for i in range(9999)}, "commits": {BASE_SHA}, "toolchains": {"leanprover/lean4:v4.37.1"}},
            "updatedlib": {"names": {"U.new"}, "commits": {NEW_UPSTREAM_SHA}, "toolchains": {"leanprover/lean4:v4.37.1"}},
        }
        rep_pass = controller.compute_preservation_and_residuals(base, evo_pass, upstream_excluded={"updatedlib"}, target_toolchain="leanprover/lean4:v4.37.1")
        self.assertTrue(rep_pass["meets_floor"])
        self.assertEqual(rep_pass["actual_bps_floor"], 9999)
        self.assertEqual(rep_pass["missing_theorems"], 1)

        # Missing 2 of 10,000 => 99.98% => meets_floor False
        evo_fail = {
            "biglib": {"names": {f"T.{i}" for i in range(9998)}, "commits": {BASE_SHA}, "toolchains": {"leanprover/lean4:v4.37.1"}},
            "updatedlib": {"names": {"U.new"}, "commits": {NEW_UPSTREAM_SHA}, "toolchains": {"leanprover/lean4:v4.37.1"}},
        }
        rep_fail = controller.compute_preservation_and_residuals(base, evo_fail, upstream_excluded={"updatedlib"}, target_toolchain="leanprover/lean4:v4.37.1")
        self.assertFalse(rep_fail["meets_floor"])
        self.assertEqual(rep_fail["actual_bps_floor"], 9998)
        self.assertEqual(rep_fail["residuals"][0]["source"], "biglib")

        # Empty baseline MUST fail closed (meets_floor=False, actual_bps_floor=0)
        rep_empty = controller.compute_preservation_and_residuals({}, {})
        self.assertFalse(rep_empty["meets_floor"])
        self.assertEqual(rep_empty["actual_bps_floor"], 0)

        # Unresolvable git rev AND invalid UTF-8 manifest fail closed with RuntimeError
        with tempfile.TemporaryDirectory() as td:
            repo = _make_git_lib(Path(td), {"README.md": "hi\n"})
            with self.assertRaises(RuntimeError):
                controller.read_intake_manifests_from_git(repo, "refs/heads/does-not-exist")
            bad_m = repo / "data" / "intake" / "badutf8" / "manifest.jsonl"
            bad_m.parent.mkdir(parents=True, exist_ok=True)
            bad_m.write_bytes(b'{"name": "Bad\xffName"}\n')
            subprocess.run(["git", "add", "."], cwd=repo, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "bad-utf8"], cwd=repo, check=True)
            with self.assertRaises(RuntimeError):
                controller.read_intake_manifests_from_git(repo, "HEAD")

    def test_parity_proof_requires_all_10_tools_including_frugal(self) -> None:
        # Independently assert exact 10-tool membership and length
        self.assertEqual(len(EXPECTED_PARITY_TOOLS), 10)
        self.assertEqual(set(parity_proof.REQUIRED_PARITY_TOOLS), EXPECTED_PARITY_TOOLS)
        self.assertEqual(len(parity_proof.REQUIRED_PARITY_TOOLS), 10)
        self.assertEqual(parity_proof._resolve_lean4export_commit("leanprover/lean4:v4.34.0-rc2"), parity_proof.LEAN4EXPORT_PINS["v4.34"])
        self.assertEqual(parity_proof._resolve_lean4export_commit("leanprover/lean4:v4.37.1"), parity_proof.LEAN4EXPORT_PINS["v4.37"])
        # Unpinned future/unlisted minors MUST fail closed (never silently reuse v4.37 pin)
        self.assertEqual(parity_proof._resolve_lean4export_commit("leanprover/lean4:v4.38.0-rc2"), "cd26dd8cde59abdaac66874e05bbfd4131d8452b")
        self.assertEqual(parity_proof._resolve_lean4export_commit("leanprover/lean4:v4.39.0"), "")
        self.assertEqual(parity_proof._resolve_lean4export_commit("leanprover/lean4:v4.36.0"), "")

        good = _make_valid_parity_doc()
        self.assertEqual(
            parity_proof.verify_proof_document(
                good,
                expected_toolchain="leanprover/lean4:v4.37.1",
                expected_emissary_commit=EMISSARY_SHA,
                expected_tengoku_commit=BASE_SHA,
                expected_tengoku_tools_sha256=TOOLS_SHA,
                expected_bump_id="v4.37.1",
            ),
            [],
        )
        self.assertTrue(parity_proof.verify_proof_document(good, expected_emissary_commit="0" * 40))
        self.assertTrue(parity_proof.verify_proof_document(good, expected_tengoku_commit="0" * 40))
        self.assertTrue(parity_proof.verify_proof_document(good, expected_tengoku_tools_sha256="0" * 64))
        self.assertTrue(parity_proof.verify_proof_document(good, expected_bump_id="v4.36.0"))

        # Missing per-tool results dict or failed tool result MUST be rejected
        no_res = dict(good)
        no_res.pop("results")
        no_res["sha256"] = parity_proof.compute_proof_digest(no_res)
        self.assertTrue(parity_proof.verify_proof_document(no_res, expected_toolchain="leanprover/lean4:v4.37.1"))
        failed_res = dict(good, results={**good["results"], "frugal": {"passed": False, "seconds": 1.0, "detail": "fail"}})
        failed_res["sha256"] = parity_proof.compute_proof_digest(failed_res)
        self.assertTrue(any("frugal" in e for e in parity_proof.verify_proof_document(failed_res, expected_toolchain="leanprover/lean4:v4.37.1")))

        bad = dict(good)
        bad["tools_verified"] = [t for t in sorted(EXPECTED_PARITY_TOOLS) if t != "frugal"]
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

        # Freshly seeded branch with unchanged manifests (residuals == [], completed == []) MUST still dispatch all planned libraries!
        s_fresh = {
            **s1,
            "evolution_branch_seeded": True,
            "plan_libraries": [{"source": "demo", "workflow": "bump-library.yml", "frugal_fallback": "auto"}],
            "attempted_libraries": [],
            "completed_libraries": [],
            "preservation": {"meets_floor": True, "residuals": [], "completed_libraries": []},
        }
        d_fresh = controller.decide_next_action(s_fresh)
        self.assertEqual(d_fresh["action"], "DISPATCH_BUMPS")
        self.assertEqual(d_fresh["dispatch"][0]["source"], "demo")
        self.assertEqual(d_fresh["dispatch"][0]["mode"], "initial-bump")

        s2 = {
            **s1,
            "evolution_branch_seeded": True,
            "plan_libraries": [{"source": "demo", "workflow": "bump-library.yml", "frugal_fallback": "auto"}],
            "attempted_libraries": ["demo"],
            "completed_libraries": [],
            "available_colab_patches": {"demo": "c" * 64},
            "applied_colab_patches": {},
            "preservation": {"meets_floor": False, "eligible_theorems": 100, "preserved_theorems": 95, "actual_bps_floor": 9500, "floor_bps": 9999, "residuals": [{"source": "demo", "missing_count": 5}]},
        }
        d2 = controller.decide_next_action(s2)
        self.assertEqual(d2["action"], "DISPATCH_BUMPS")
        self.assertEqual(d2["dispatch"][0]["source"], "demo")
        self.assertEqual(d2["dispatch"][0]["workflow"], "bump-library.yml")
        self.assertEqual(d2["dispatch"][0]["colab_patch_sha256"], "c" * 64)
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
        s3 = {**s2, "applied_colab_patches": {"demo": "c" * 64}, "completed_libraries": ["demo"], "preservation": {"meets_floor": True, "residuals": [], "completed_libraries": ["demo"]}}
        self.assertEqual(controller.decide_next_action(s3)["action"], "DISPATCH_INDEPENDENT_CHECK")
        s4 = {**s3, "independent_check_passed": True}
        self.assertEqual(controller.decide_next_action(s4)["action"], "OPEN_GRADUATION_PR")

    def test_ejected_seed_pr_self_healing_state_machine_and_preflight_wiring(self) -> None:
        base = {
            "bump_id": "v4.38.0-rc2",
            "evolution_branch": "evolution",
            "evolution_branch_exists": True,
            "evolution_needs_sync": False,
            "evolution_branch_seeded": False,
            "target_toolchain": "leanprover/lean4:v4.38.0-rc2",
            "main_toolchain": "leanprover/lean4:v4.34.0-rc2",
            "seed_pr_open": True,
        }
        # Healthy open seed PR waits for approval even if parity_proof_valid is false
        self.assertEqual(
            controller.decide_next_action({**base, "seed_pr_ejected": False, "parity_proof_valid": False})["action"],
            "WAIT_SEED_APPROVAL",
        )
        # Ejected seed PR without fresh parity dispatches preflight (or waits if preflight is already running)
        self.assertEqual(
            controller.decide_next_action({**base, "seed_pr_ejected": True, "parity_proof_valid": False, "preflight_in_flight": False})["action"],
            "DISPATCH_PREFLIGHT",
        )
        self.assertEqual(
            controller.decide_next_action({**base, "seed_pr_ejected": True, "parity_proof_valid": False, "preflight_in_flight": True})["action"],
            "WAIT_IN_FLIGHT",
        )
        # Ejected seed PR with newly verified parity and stale PR seed.json refreshes PR in place
        self.assertEqual(
            controller.decide_next_action({**base, "seed_pr_ejected": True, "parity_proof_valid": True, "seed_pr_needs_refresh": True})["action"],
            "OPEN_SEED_PR",
        )
        # Ejected seed PR already carrying the latest verified parity proof waits for approval (no infinite push loop)
        self.assertEqual(
            controller.decide_next_action({**base, "seed_pr_ejected": True, "parity_proof_valid": True, "seed_pr_needs_refresh": False})["action"],
            "WAIT_SEED_APPROVAL",
        )

        wf_dir = EVO_DIR.parents[1] / ".github" / "workflows"
        pre_txt = (wf_dir / "evolution-preflight.yml").read_text(encoding="utf-8")
        # Preflight must verify reseeded compilation, notices, and asset paths BEFORE uploading parity artifact for attestation,
        # using command substitution (not process substitution `< <(...)` which swallows Python validator exit codes).
        self.assertIn("reseed_tengoku.py", pre_txt)
        self.assertIn("notices.py --root tengoku-seed-verify --check", pre_txt)
        self.assertIn("restructure.verify(root)", pre_txt)
        self.assertIn('targets_text="$(python3 - <<\'PY\'', pre_txt)
        self.assertNotIn("< <(python3", pre_txt)
        self.assertIn('lake build "${targets[@]}"', pre_txt)
        self.assertLess(pre_txt.index('lake build "${targets[@]}"'), pre_txt.index("name: parity-raw-"))

        ctrl_txt = (wf_dir / "evolution-controller.yml").read_text(encoding="utf-8")
        self.assertIn("seed_pr_ejected", ctrl_txt)
        self.assertIn("ejection_cutoff_dt", ctrl_txt)
        self.assertIn("seed_pr_needs_refresh", ctrl_txt)
        self.assertLess(ctrl_txt.index("ejection_cutoff_dt = None"), ctrl_txt.index("parity_valid = False"))
        self.assertIn('--force-with-lease="refs/heads/$seed_branch:${old_seed_sha}"', ctrl_txt)
        self.assertIn("--remove-label ejected", ctrl_txt)
        self.assertIn("Updated existing evolution-seed PR in place", ctrl_txt)

    def test_evolution_controller_dispatch_inputs_match_target_workflows(self) -> None:
        import re
        import cannon_poll

        wf_dir = EVO_DIR.parents[1] / ".github" / "workflows"
        ctrl = (wf_dir / "evolution-controller.yml").read_text(encoding="utf-8")
        # WAIT_IN_FLIGHT must never invoke intake-open.yml
        wait_block = ctrl.split('elif [ "$action" = "WAIT_IN_FLIGHT" ]; then', 1)[1].split("elif ", 1)[0]
        self.assertNotIn("intake-open.yml", wait_block)

        # Parse EVERY `gh workflow run <wf> ... -f <key>=...` dispatch in evolution-controller.yml (shell + Python)
        declared = {
            wf.name: cannon_poll.parse_workflow_dispatch_inputs(wf.read_text(encoding="utf-8"))
            for wf in wf_dir.glob("*.yml")
        }
        exec_block = re.sub(r"\\\n\s*", " ", ctrl.split("Execute next evolution step", 1)[1])
        shell_dispatches = re.findall(r"gh workflow run ([A-Za-z0-9_.-]+\.yml)", exec_block)
        self.assertIn("evolution-preflight.yml", shell_dispatches)
        self.assertIn("intake-open.yml", shell_dispatches)
        for m in re.finditer(r"gh workflow run ([A-Za-z0-9_.-]+\.yml)([^\n]*)", exec_block):
            wf_name, rest = m.group(1), m.group(2)
            if wf_name not in declared:
                continue  # cross-repo workflow (e.g. tengoku's independent-check.yml)
            passed_keys = set(re.findall(r"-f\s+([A-Za-z0-9_]+)=", rest))
            self.assertTrue(passed_keys, f"expected -f keys for {wf_name}")
            self.assertLessEqual(passed_keys, declared[wf_name], f"{wf_name} received undeclared inputs: {passed_keys - declared[wf_name]}")

        # Also validate Python bump dispatch keys for both bump-library.yml and bump-sharded.yml
        py_block = exec_block.split('elif [ "$action" = "DISPATCH_BUMPS" ]; then', 1)[1].split("<<'PY'\n", 1)[1].split("\n          PY", 1)[0]
        common_keys = set(re.findall(r'"-f",\s*f?"([A-Za-z0-9_]+)=', py_block.split("if wf ==", 1)[0]))
        sharded_keys = common_keys | set(re.findall(r'"-f",\s*f?"([A-Za-z0-9_]+)=', py_block.split("if wf ==", 1)[1].split("else:", 1)[0]))
        lib_keys = common_keys | set(re.findall(r'"-f",\s*f?"([A-Za-z0-9_]+)=', py_block.split("else:", 1)[1]))
        self.assertTrue(sharded_keys <= declared["bump-sharded.yml"], sharded_keys - declared["bump-sharded.yml"])
        self.assertTrue(lib_keys <= declared["bump-library.yml"], lib_keys - declared["bump-library.yml"])

        # evolution-controller.yml must use extract_independent_check_summary (never hardcoding all_theorems=True)
        self.assertIn("controller.extract_independent_check_summary(rep)", ctrl)
        self.assertNotIn('"all_theorems": True', ctrl)

        # bump-library.yml attest & bump-sharded.yml finish must propagate TENGOKU_REPO/TARGET_BRANCH to FROM_TREE lookups
        for wf_name in ("bump-library.yml", "bump-sharded.yml"):
            wf_txt = (wf_dir / wf_name).read_text(encoding="utf-8")
            self.assertIn("raw.githubusercontent.com/${TENGOKU_REPO:-competemath/tengoku}/${TARGET_BRANCH:-main}/Tengoku/$ns.lean", wf_txt)
            self.assertIn("api.github.com/repos/${TENGOKU_REPO:-competemath/tengoku}/contents/data/intake/$KEY/parts?ref=${TARGET_BRANCH:-main}", wf_txt)

        # colab/evolution_worker.ipynb must parse as JSON and validate BUMP_ID before deleting run_drop_dir
        nb = json.loads((EVO_DIR.parents[1] / "colab" / "evolution_worker.ipynb").read_text(encoding="utf-8"))
        cell3 = "".join(nb["cells"][3]["source"])
        self.assertLess(cell3.index("Invalid BUMP_ID"), cell3.index("shutil.rmtree(run_drop_dir)"))

    def test_graduation_manifest_enforces_authenticated_override_and_verified_ic_report(self) -> None:
        parity = _make_valid_parity_doc()
        ic, ic_raw = _make_ic_report_and_meta()
        pres_fail = {"eligible_theorems": 10000, "preserved_theorems": 9998, "missing_theorems": 2, "actual_bps_floor": 9998, "floor_bps": 9999, "meets_floor": False}
        # Below 99.99% without override -> refused
        with self.assertRaises(ValueError):
            controller.make_graduation_manifest(
                "v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, ic, pres_fail,
                evo_head_sha=BASE_SHA, independent_check_report_bytes=ic_raw,
            )

        # Unauthenticated or wrong-approver or wrong-commit override -> refused
        ov_doc = {
            "schema": 1,
            "bump_id": "v4.37.1",
            "approved_by": "mikaelbashir14096545",
            "approved_floor_bps": 9995,
            "max_missing_theorems": 5,
            "reason": "Two deprecated upstream theorems removed in Lean v4.37.1 core",
        }
        wrong_user_reviews = [{"user": {"login": "someone-else"}, "state": "APPROVED", "commit_id": BASE_SHA, "body": "evolution-override: v4.37.1"}]
        with self.assertRaises(ValueError):
            controller.make_graduation_manifest(
                "v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, ic, pres_fail,
                evo_head_sha=BASE_SHA, independent_check_report_bytes=ic_raw,
                override_doc=ov_doc, override_reviews=wrong_user_reviews,
            )
        wrong_sha_reviews = [{"user": {"login": "mikaelbashir14096545"}, "state": "APPROVED", "commit_id": "0" * 40, "body": "evolution-override: v4.37.1"}]
        with self.assertRaises(ValueError):
            controller.make_graduation_manifest(
                "v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, ic, pres_fail,
                evo_head_sha=BASE_SHA, independent_check_report_bytes=ic_raw,
                override_doc=ov_doc, override_reviews=wrong_sha_reviews,
            )
        # Authentic active approval by @mikaelbashir14096545 on exact evo_head_sha -> succeeds!
        good_reviews = [{"user": {"login": "mikaelbashir14096545"}, "state": "APPROVED", "commit_id": BASE_SHA, "body": "LGTM\nevolution-override: v4.37.1\n"}]
        grad_ov = controller.make_graduation_manifest(
            "v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, ic, pres_fail,
            evo_head_sha=BASE_SHA, independent_check_report_bytes=ic_raw,
            override_doc=ov_doc, override_reviews=good_reviews,
        )
        self.assertEqual(grad_ov["evolution_branch"], "evolution/v4.37.1")

        # Tampered/unverified independent-check report bytes or mismatched commit -> refused (P0)
        pres_ok = {**pres_fail, "preserved_theorems": 9999, "missing_theorems": 1, "actual_bps_floor": 9999, "meets_floor": True}
        with self.assertRaises(ValueError):
            controller.make_graduation_manifest(
                "v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, ic, pres_ok,
                evo_head_sha=BASE_SHA, independent_check_report_bytes=b"{}",
            )
        bad_ic, bad_ic_raw = _make_ic_report_and_meta(nanoda_errors=1)
        with self.assertRaises(ValueError):
            controller.make_graduation_manifest(
                "v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, bad_ic, pres_ok,
                evo_head_sha=BASE_SHA, independent_check_report_bytes=bad_ic_raw,
            )
        # Mismatched bump_id vs target_toolchain MUST fail even when parity doc matches target_toolchain!
        parity_436 = _make_valid_parity_doc("v4.36.0", "leanprover/lean4:v4.36.0")
        ic_436, ic_436_raw = _make_ic_report_and_meta(toolchain="leanprover/lean4:v4.36.0")
        with self.assertRaises(ValueError):
            controller.make_graduation_manifest(
                "v4.37.1", "leanprover/lean4:v4.36.0", TREE_SHA_1, TREE_SHA_2, parity_436, ic_436, pres_ok,
                evo_head_sha=BASE_SHA, independent_check_report_bytes=ic_436_raw,
            )
        grad = controller.make_graduation_manifest(
            "v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, ic, pres_ok,
            evo_head_sha=BASE_SHA, independent_check_report_bytes=ic_raw,
        )
        self.assertEqual(grad["evolution_branch"], "evolution/v4.37.1")

        # Omitted or mistyped sorry_axioms / unexpected_axioms / all_theorems MUST be rejected (fail closed)
        for bad_rep in (
            {"commit": BASE_SHA, "toolchain": "leanprover/lean4:v4.37.1", "all_theorems": True, "nanoda": {"errors": 0}, "axiom_scan": {"passed": True}},
            {"commit": BASE_SHA, "toolchain": "leanprover/lean4:v4.37.1", "all_theorems": True, "nanoda": {"errors": 0}, "axiom_scan": {"passed": True, "sorry_axioms": "0", "unexpected_axioms": []}},
            {"commit": BASE_SHA, "toolchain": "leanprover/lean4:v4.37.1", "all_theorems": True, "nanoda": {"errors": 0}, "axiom_scan": {"passed": True, "sorry_axioms": False, "unexpected_axioms": []}},
            {"commit": BASE_SHA, "toolchain": "leanprover/lean4:v4.37.1", "all_theorems": True, "nanoda": {"errors": 0}, "axiom_scan": {"passed": True, "sorry_axioms": 0, "unexpected_axioms": None}},
            {"commit": BASE_SHA, "toolchain": "leanprover/lean4:v4.37.1", "nanoda": {"errors": 0}, "axiom_scan": {"passed": True, "sorry_axioms": 0, "unexpected_axioms": []}},
            {"commit": BASE_SHA, "toolchain": "leanprover/lean4:v4.37.1", "all_theorems": False, "nanoda": {"errors": 0}, "axiom_scan": {"passed": True, "sorry_axioms": 0, "unexpected_axioms": []}},
        ):
            raw_b = (json.dumps(bad_rep, sort_keys=True) + "\n").encode("utf-8")
            meta_b = {**ic, "report_sha256": hashlib.sha256(raw_b).hexdigest()}
            with self.assertRaises(ValueError):
                controller.make_graduation_manifest(
                    "v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, meta_b, pres_ok,
                    evo_head_sha=BASE_SHA, independent_check_report_bytes=raw_b,
                )

        # Real `tengoku/scripts/ci/independent_check.py merge` schema with full trusted_records + shard 0 succeeds
        merged_rep = {
            "commit": BASE_SHA,
            "toolchain": "leanprover/lean4:v4.37.1",
            "nanoda": {"declarations_checked": 50000, "errors": 0},
            "axiom_scan": {
                "passed": True,
                "failures": [],
                "resting_on_other_axioms": {},
                "trusted_records": {
                    "total": 10000,
                    "in_export": 10000,
                    "resting_only_on_standard_axioms": 10000,
                    "intake_theorems": 10000,
                    "resting_on_more": [],
                    "missing_from_compiled_libraries": [],
                    "intake_not_under_manifest_name": [],
                    "not_in_export_libraries_not_compiled": {},
                },
            },
            "shards": [{"shard": 0, "declarations_checked": 40000}, {"shard": 1, "declarations_checked": 10000}],
        }
        summary, s_errs = controller.extract_independent_check_summary(merged_rep)
        self.assertEqual(s_errs, [])
        self.assertEqual(summary["verdict"], "PASS")
        self.assertTrue(summary["all_theorems"])
        merged_raw = (json.dumps(merged_rep, sort_keys=True) + "\n").encode("utf-8")
        merged_meta = {**summary, "run_id": 55555, "commit": BASE_SHA, "report_sha256": hashlib.sha256(merged_raw).hexdigest()}
        grad_merged = controller.make_graduation_manifest(
            "v4.37.1", "leanprover/lean4:v4.37.1", TREE_SHA_1, TREE_SHA_2, parity, merged_meta, pres_ok,
            evo_head_sha=BASE_SHA, independent_check_report_bytes=merged_raw,
        )
        self.assertEqual(grad_merged["evolution_branch"], "evolution/v4.37.1")

        # Partial merged report (uncompiled library, missing shard 0, or non-standard axiom) MUST fail closed
        for mutator in (
            lambda r: r["axiom_scan"]["trusted_records"].update({"not_in_export_libraries_not_compiled": {"foo": 3}}),
            lambda r: r["axiom_scan"]["trusted_records"].update({"in_export": 9999}),
            lambda r: r.update({"shards": [{"shard": 1, "declarations_checked": 10000}]}),
            lambda r: r["axiom_scan"].update({"resting_on_other_axioms": {"sorryAx": ["T.1"]}}),
        ):
            bad_m = json.loads(json.dumps(merged_rep))
            mutator(bad_m)
            bad_s, bad_errs = controller.extract_independent_check_summary(bad_m)
            self.assertTrue(bad_errs)
            self.assertEqual(bad_s["verdict"], "FAIL")

    def test_plan_inputs_heavy_supports_evolution_knobs(self) -> None:
        long_key = "a" * 80
        pin = f"v4.37.1/{long_key}@{'a' * 64}"
        parsed = plan_inputs.parse_heavy(
            f"swap_gb=32;frugal_fallback=auto;target_branch=evolution/v4.37.1;target_repo=competemath/tengoku-sandbox;colab_patch={pin}"
        )
        self.assertEqual(parsed["swap_gb"], "32")
        self.assertEqual(parsed["frugal_fallback"], "auto")
        self.assertEqual(parsed["target_branch"], "evolution/v4.37.1")
        self.assertEqual(parsed["target_repo"], "competemath/tengoku-sandbox")
        self.assertEqual(parsed["colab_patch"], pin)
        with self.assertRaises(ValueError):
            plan_inputs.parse_heavy("target_branch=feature/evil")
        with self.assertRaises(ValueError):
            plan_inputs.parse_heavy("target_repo=evil/tengoku")
        with self.assertRaises(ValueError):
            plan_inputs.parse_heavy("colab_patch=v4.37.1/demo")
        with self.assertRaises(ValueError):
            plan_inputs.parse_heavy("colab_patch=../etc/passwd")

        # Permanent `evolution` branch is accepted by parse_heavy too
        parsed_perm = plan_inputs.parse_heavy("frugal_fallback=auto;target_branch=evolution")
        self.assertEqual(parsed_perm["target_branch"], "evolution")

    def test_permanent_evolution_branch_state_machine_sync_and_conflict_free_promote_overlay(self) -> None:
        # 1. State machine: missing permanent `evolution` -> NEED_EVOLUTION_BRANCH_SETUP; needs sync -> OPEN_SYNC_PR -> WAIT_SYNC_APPROVAL
        s_missing = {
            "bump_id": "v4.38.0-rc2",
            "evolution_branch": "evolution",
            "evolution_branch_exists": False,
            "target_toolchain": "leanprover/lean4:v4.38.0-rc2",
            "main_toolchain": "leanprover/lean4:v4.34.0-rc2",
        }
        self.assertEqual(controller.decide_next_action(s_missing)["action"], "NEED_EVOLUTION_BRANCH_SETUP")

        s_sync = {
            **s_missing,
            "evolution_branch_exists": True,
            "evolution_branch_seeded": False,
            "evolution_needs_sync": True,
            "sync_pr_open": False,
            "parity_proof_valid": False,
        }
        self.assertEqual(controller.decide_next_action(s_sync)["action"], "OPEN_SYNC_PR")
        self.assertEqual(controller.decide_next_action({**s_sync, "sync_pr_open": True})["action"], "WAIT_SYNC_APPROVAL")

        # Once synced, proceeds to DISPATCH_PREFLIGHT -> OPEN_SEED_PR -> OPEN_EVOLUTION_PRS (base_branch='evolution') -> DISPATCH_INDEPENDENT_CHECK (branch='evolution')
        s_synced = {**s_sync, "evolution_needs_sync": False}
        self.assertEqual(controller.decide_next_action(s_synced)["action"], "DISPATCH_PREFLIGHT")
        self.assertEqual(controller.decide_next_action({**s_synced, "parity_proof_valid": True})["action"], "OPEN_SEED_PR")
        d_open = controller.decide_next_action(
            {
                **s_synced,
                "parity_proof_valid": True,
                "evolution_branch_seeded": True,
                "attempted_libraries": ["alpha-lib"],
                "ready_to_open_libraries": ["alpha-lib"],
                "plan_libraries": [{"source": "alpha-lib", "workflow": "bump-library.yml"}],
            }
        )
        self.assertEqual(d_open["action"], "OPEN_EVOLUTION_PRS")
        self.assertEqual(d_open["dispatch"][0]["base_branch"], "evolution")
        d_ic = controller.decide_next_action(
            {
                **s_synced,
                "parity_proof_valid": True,
                "evolution_branch_seeded": True,
                "attempted_libraries": ["alpha-lib"],
                "completed_libraries": ["alpha-lib"],
                "plan_libraries": [{"source": "alpha-lib", "workflow": "bump-library.yml"}],
                "preservation": {"meets_floor": True, "eligible_theorems": 10, "preserved_theorems": 10, "floor_bps": 9999, "actual_bps_floor": 10000, "residuals": []},
                "independent_check_passed": False,
            }
        )
        self.assertEqual(d_ic["action"], "DISPATCH_INDEPENDENT_CHECK")
        self.assertEqual(d_ic["dispatch"][0]["branch"], "evolution")

        # 2. Pure git plumbing: `build_sync_commit` + `build_promote_commit` produce conflict-free overlay commits!
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td) / "tg"
            repo.mkdir()
            def git(*a: str) -> str:
                return subprocess.run(["git", "-C", str(repo), *a], capture_output=True, text=True, check=True).stdout.strip()
            git("init", "-q", "-b", "main")
            git("config", "user.name", "t")
            git("config", "user.email", "t@t")
            def w(rel: str, txt: str) -> None:
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(txt, encoding="utf-8")
            w("lean-toolchain", "leanprover/lean4:v4.34.0-rc2\n")
            w("lakefile.toml", 'name = "tengoku"\n')
            w("lake-manifest.json", '{"version": 7}\n')
            w("Tengoku.lean", "import Tengoku.Seed.Basic\n")
            w("Tengoku/Seed/Basic.lean", "-- old seed\n")
            w("Tengoku/All.lean", "import Tengoku.Seed.Basic\nimport Tengoku.Alpha\n")
            w("Tengoku/Alpha.lean", "import Tengoku.Alpha.M\n")
            w("Tengoku/Alpha/M.lean", "theorem a : True := trivial\n")
            w("data/intake/alpha/manifest.jsonl", '{"name":"a"}\n')
            w("data/trusted/t.jsonl", '{"name":"t"}\n')
            w("scripts/ci/gate.py", "# v1\n")
            w("widget/old.js", "// drop me\n")
            git("add", "-A")
            git("commit", "-q", "-m", "base")
            base_sha = git("rev-parse", "HEAD")

            # Evolution branch upgrades toolchain, drops widget/, adds seed.json, upgrades Alpha
            git("checkout", "-q", "-b", "evolution")
            w("lean-toolchain", "leanprover/lean4:v4.38.0-rc2\n")
            w("Tengoku/Seed/Basic.lean", "-- new v4.38 seed\n")
            w("Tengoku/Alpha/M.lean", "theorem a : True := by trivial\n")
            w("data/intake/alpha/manifest.jsonl", '{"name":"a","toolchain":"leanprover/lean4:v4.38.0-rc2"}\n')
            w("data/evolution/v4.38.0-rc2/seed.json", '{"schema":1}\n')
            git("rm", "-rfq", "widget")
            git("add", "-A")
            git("commit", "-q", "-m", "evo bumped")
            evo_sha = git("rev-parse", "HEAD")

            # Main advances concurrently with CI script + docs changes (never touched by evolution!)
            git("checkout", "-q", "main")
            w("scripts/ci/gate.py", "# v2 concurrent security fix on main!\n")
            w("docs/new.md", "new doc on main\n")
            git("add", "-A")
            git("commit", "-q", "-m", "main concurrent CI update")
            main_sha = git("rev-parse", "HEAD")

            # build_promote_commit overlays ONLY evolution-allowed paths on top of main_sha!
            grad_bytes = b'{"schema":1,"bump_id":"v4.38.0-rc2","evolution_branch":"evolution"}\n'
            prom_br, prom_sha = controller.build_promote_commit(
                repo,
                bump_id="v4.38.0-rc2",
                target_toolchain="leanprover/lean4:v4.38.0-rc2",
                graduation_json_bytes=grad_bytes,
                main_ref="main",
                evo_ref="evolution",
            )
            self.assertEqual(prom_br, "evolution-promote/v4.38.0-rc2")
            self.assertEqual(git("rev-parse", f"{prom_sha}^"), main_sha)
            self.assertEqual(git("rev-parse", f"{prom_sha}:Tengoku"), git("rev-parse", f"{evo_sha}:Tengoku"))
            self.assertEqual(git("rev-parse", f"{prom_sha}:data/intake"), git("rev-parse", f"{evo_sha}:data/intake"))
            # Concurrent main CI + docs MUST survive untouched (never reverted by graduation)!
            self.assertIn("v2 concurrent security fix", git("show", f"{prom_sha}:scripts/ci/gate.py"))
            self.assertIn("new doc on main", git("show", f"{prom_sha}:docs/new.md"))
            self.assertEqual(git("show", f"{prom_sha}:data/evolution/v4.38.0-rc2/graduation.json").strip(), grad_bytes.decode().strip())
            # Dropped widget/ must be gone in promote commit
            self.assertEqual(git("ls-tree", prom_sha, "--", "widget"), "")
            # Diff from main_sha -> prom_sha touches ZERO files under scripts/ or docs/!
            diff_paths = git("diff", "--name-only", main_sha, prom_sha).splitlines()
            self.assertFalse(any(p.startswith(("scripts/", "docs/")) for p in diff_paths), diff_paths)

            # build_sync_commit aligns evolution to main_sha^{tree} before Bump N+1
            sync_br, sync_sha = controller.build_sync_commit(repo, bump_id="v4.39.0", evo_ref="evolution", main_ref="main")
            self.assertEqual(sync_br, "evolution-sync/v4.39.0")
            self.assertEqual(git("rev-parse", f"{sync_sha}^"), evo_sha)
            self.assertEqual(git("rev-parse", f"{sync_sha}^{{tree}}"), git("rev-parse", f"{main_sha}^{{tree}}"))

    def test_wave_avoids_redundant_preflight_and_tracks_in_flight_runs(self) -> None:
        base_state = {
            "bump_id": "v4.38.0-rc2",
            "evolution_branch": "evolution",
            "evolution_branch_exists": True,
            "evolution_needs_sync": False,
            "target_toolchain": "leanprover/lean4:v4.38.0-rc2",
            "main_toolchain": "leanprover/lean4:v4.34.0-rc2",
            "parity_proof_valid": False,
            "preflight_in_flight": False,
            "evolution_branch_seeded": False,
            "seed_pr_open": False,
            "plan_libraries": [{"source": "alpha-lib", "workflow": "bump-library.yml"}],
            "preservation": {
                "meets_floor": False,
                "eligible_theorems": 10,
                "preserved_theorems": 0,
                "floor_bps": 9999,
                "actual_bps_floor": 0,
                "residuals": [{"source": "alpha-lib", "missing_count": 10}],
            },
            "independent_check_passed": False,
            "independent_check_in_flight": False,
            "promote_pr_open": False,
        }
        # Pre-seed: respects open seed PR and in-flight preflight without duplicating dispatches
        self.assertEqual(controller.decide_next_action({**base_state, "seed_pr_open": True})["action"], "WAIT_SEED_APPROVAL")
        self.assertEqual(controller.decide_next_action({**base_state, "preflight_in_flight": True})["action"], "WAIT_IN_FLIGHT")
        self.assertEqual(controller.decide_next_action(base_state)["action"], "DISPATCH_PREFLIGHT")

        # During seeded library wave: parity_proof_valid=False (because evo_head_sha advances on every library merge)
        # MUST NOT re-trigger evolution-preflight on every merge — proceed directly to bumps, PR opens, and IC!
        seeded_wave = {**base_state, "evolution_branch_seeded": True, "parity_proof_valid": False}
        self.assertEqual(controller.decide_next_action(seeded_wave)["action"], "DISPATCH_BUMPS")
        self.assertEqual(
            controller.decide_next_action(
                {**seeded_wave, "attempted_libraries": ["alpha-lib"], "ready_to_open_libraries": ["alpha-lib"]}
            )["action"],
            "OPEN_EVOLUTION_PRS",
        )
        met_pres = {
            "meets_floor": True,
            "eligible_theorems": 10,
            "preserved_theorems": 10,
            "floor_bps": 9999,
            "actual_bps_floor": 10000,
            "residuals": [],
        }
        ready_for_ic = {
            **seeded_wave,
            "attempted_libraries": ["alpha-lib"],
            "completed_libraries": ["alpha-lib"],
            "preservation": met_pres,
        }
        self.assertEqual(controller.decide_next_action(ready_for_ic)["action"], "DISPATCH_INDEPENDENT_CHECK")
        self.assertEqual(
            controller.decide_next_action({**ready_for_ic, "independent_check_in_flight": True})["action"],
            "WAIT_IN_FLIGHT",
        )

        # Pre-graduation: once independent_check passes, require fresh parity_proof bound to final evolution HEAD
        ready_for_grad = {**ready_for_ic, "independent_check_passed": True}
        self.assertEqual(controller.decide_next_action(ready_for_grad)["action"], "DISPATCH_PREFLIGHT")
        self.assertEqual(
            controller.decide_next_action({**ready_for_grad, "preflight_in_flight": True})["action"],
            "WAIT_IN_FLIGHT",
        )
        self.assertEqual(
            controller.decide_next_action({**ready_for_grad, "parity_proof_valid": True})["action"],
            "OPEN_GRADUATION_PR",
        )
        self.assertEqual(
            controller.decide_next_action({**ready_for_grad, "promote_pr_open": True})["action"],
            "WAIT_GRADUATION_MERGE",
        )

        # Regression guard on evolution-controller.yml artifact download and in-flight tracking
        wf_text = (Path(__file__).resolve().parents[3] / ".github" / "workflows" / "evolution-controller.yml").read_text(encoding="utf-8")
        self.assertIn("-n independent-check -D evo-out/ic-art", wf_text)
        self.assertIn('Path("evo-out/ic-art/independent-check.json")', wf_text)
        self.assertIn('"preflight_in_flight": preflight_in_flight', wf_text)
        self.assertIn('"independent_check_in_flight": independent_check_in_flight', wf_text)
        self.assertIn('ACTIVE_RUN_STATUSES = ("queued", "in_progress", "waiting", "pending", "requested")', wf_text)
        self.assertLess(wf_text.index("if allowed_factory_shas and run_head_sha not in allowed_factory_shas:"), wf_text.index("preflight_in_flight = True"))
        self.assertIn('"max_concurrent_bumps": 12', wf_text)
        self.assertIn('"imports=faithful"', wf_text)
        self.assertIn('"dups=true"', wf_text)
        self.assertIn('"max_targets=250"', wf_text)

        # Job-budget packing: multiple small bumps fit concurrently while respecting MAX_ACTIVE_ORG_JOBS (14) and SHARDED_JOB_FOOTPRINT (7)
        multi_plan = [
            {"source": f"small-{i}", "workflow": "bump-library.yml", "baseline_theorems": 10}
            for i in range(6)
        ] + [
            {"source": "big-1", "workflow": "bump-sharded.yml", "baseline_theorems": 500},
            {"source": "big-2", "workflow": "bump-sharded.yml", "baseline_theorems": 600},
        ]
        packed = controller.decide_next_action(
            {
                **seeded_wave,
                "active_runner_jobs": 1,
                "max_concurrent_bumps": 12,
                "plan_libraries": multi_plan,
            }
        )
        self.assertEqual(packed["action"], "DISPATCH_BUMPS")
        # 14 - 1 = 13 job slots: 6 small (6 jobs) + big-1 (7 jobs) = 13 jobs -> 7 items; big-2 waits!
        self.assertEqual([x["source"] for x in packed["dispatch"]], [*(f"small-{i}" for i in range(6)), "big-1"])

        # When active_runner_jobs leaves <7 slots and only sharded bumps remain, wait for headroom instead of exceeding 14
        wait_sharded = controller.decide_next_action(
            {
                **seeded_wave,
                "active_runner_jobs": 10,
                "max_concurrent_bumps": 12,
                "plan_libraries": [{"source": "big-1", "workflow": "bump-sharded.yml", "baseline_theorems": 500}],
            }
        )
        self.assertEqual(wait_sharded["action"], "WAIT_RUNNER_HEADROOM")

        # 13 small libraries with 14 available jobs must cap at max_concurrent_bumps=12
        cap_12 = controller.decide_next_action(
            {
                **seeded_wave,
                "active_runner_jobs": 0,
                "max_concurrent_bumps": 12,
                "plan_libraries": [
                    {"source": f"small-{i}", "workflow": "bump-library.yml", "baseline_theorems": 10}
                    for i in range(13)
                ],
            }
        )
        self.assertEqual(cap_12["action"], "DISPATCH_BUMPS")
        self.assertEqual(len(cap_12["dispatch"]), 12)


if __name__ == "__main__":
    unittest.main()
