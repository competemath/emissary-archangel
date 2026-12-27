from __future__ import annotations

import base64
import copy
import io
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest import mock

BUMP_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BUMP_DIR))

import cannon_poll as cp  # noqa: E402

FLT_COMMIT = "aa2d8b34692b16c70f699536de0d8e75b9a3e9ef"
FLT_REPO = "https://github.com/anthropics/fermats-last-theorem"
SECOND_COMMIT = "bb2d8b34692b16c70f699536de0d8e75b9a3e9ef"
SECOND_REPO = "https://github.com/teorth/pfr"


def make_clean_intake(enabled: bool = True, paused: bool = False) -> dict:
    return {
        "version": 1,
        "global": {
            "paused": paused,
            "max_concurrent_sources": 1,
            "max_daily_dispatches": 2,
            "default_target": "prod",
        },
        "sources": {
            "flt-anthropic": {
                "kind": "library",
                "enabled": enabled,
                "target": "prod",
                "commit": FLT_COMMIT,
                "retry_nonce": 0,
                "options": {
                    "frugal_fallback": "off",
                    "per_module_export": "off",
                    "split_check": "off",
                    "heavy_swap_gb": 0,
                    "parts_size": 300,
                    "only_modules": [],
                },
            },
            "tengoku-self": {
                "kind": "self-bump",
                "enabled": False,
            },
        },
    }


def make_clean_world() -> dict:
    return {
        "tengoku_ingested": {},
        "open_prs": [],
        "active_runs": [],
        "active_runner_jobs": 0,
        "recent_cannon_dispatches_24h": 0,
        "ledgers": {},
        "emissary_sources": {
            "flt-anthropic": {
                "repo": FLT_REPO,
                "commit": FLT_COMMIT,
                "toolchain": "leanprover/lean4:v4.33.0",
                "roots": ["Theorems", "Definitions"],
            },
            "pfr": {
                "repo": SECOND_REPO,
                "commit": SECOND_COMMIT,
                "toolchain": "leanprover/lean4:v4.34.0-rc2",
                "roots": ["PFR"],
            },
        },
        "tengoku_registry": {
            "allowed": [FLT_REPO, SECOND_REPO],
            "corpora": {
                "flt-anthropic": {
                    "repo": FLT_REPO,
                    "commit": FLT_COMMIT,
                    "roots": ["Theorems", "Definitions"],
                },
                "pfr": {
                    "repo": SECOND_REPO,
                    "commit": SECOND_COMMIT,
                    "roots": ["PFR"],
                },
            },
        },
        "setup_completed_sources": set(),
        "workflow_inputs": copy.deepcopy(cp.DEFAULT_WORKFLOW_INPUTS),
    }


class TestCannonPoll(unittest.TestCase):
    def _decision_for(self, decisions: list[cp.SourceDecision], key: str) -> cp.SourceDecision:
        return next(d for d in decisions if d.source == key)

    def test_unanimous_5_of_5_go_fires_once_and_blocks_self_bump(self) -> None:
        intake = make_clean_intake(enabled=True, paused=False)
        world = make_clean_world()
        decisions = cp.evaluate_poll(intake, world)

        flt = self._decision_for(decisions, "flt-anthropic")
        self.assertTrue(flt.fire)
        self.assertEqual(len(flt.votes), 5)
        self.assertTrue(all(v.go for v in flt.votes))
        self.assertEqual(flt.action, "setup-auto.yml")
        self.assertEqual(flt.target_repo, "competemath/emissary-archangel")

        # Even if an attacker forces `tengoku-self.enabled = True`, Channel 5 hard-vetoes `self-bump`.
        intake["sources"]["tengoku-self"]["enabled"] = True
        decisions2 = cp.evaluate_poll(intake, world)
        self_dec = self._decision_for(decisions2, "tengoku-self")
        self.assertFalse(self_dec.fire)
        ch5 = next(v for v in self_dec.votes if v.channel == "ch5_registration_and_caps")
        self.assertFalse(ch5.go)
        self.assertIn("self-bump is reserved", ch5.reason)

    def test_channel_1_vetoes_alone_when_already_in_tengoku_main_and_supports_partial_only_modules(self) -> None:
        intake = make_clean_intake(enabled=True, paused=False)
        world = make_clean_world()
        world["tengoku_ingested"]["flt-anthropic"] = {
            "commit": FLT_COMMIT,
            "modules": ["Definitions.Def_AbstractHeckeOperator"],
        }

        flt = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertFalse(flt.fire)
        self.assertEqual(
            {v.channel: v.go for v in flt.votes},
            {
                "ch1_tengoku_main": False,
                "ch2_open_prs": True,
                "ch3_runner_and_budget": True,
                "ch4_ledger": True,
                "ch5_registration_and_caps": True,
            },
        )

        # When setup is completed (`bump-sharded.yml`) and `only_modules` targets an unmerged module, Channel 1 votes GO;
        # once that module is present in `manifest.jsonl`, Channel 1 vetoes.
        world["setup_completed_sources"] = {"flt-anthropic"}
        intake["sources"]["flt-anthropic"]["options"]["only_modules"] = ["Theorems.Thm_fermat_last_theorem"]
        flt_ext = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertTrue(flt_ext.fire)
        self.assertEqual(flt_ext.action, "bump-sharded.yml")

        world["tengoku_ingested"]["flt-anthropic"]["modules"].append("Theorems.Thm_fermat_last_theorem")
        flt_done = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertFalse(flt_done.fire)
        self.assertFalse(next(v for v in flt_done.votes if v.channel == "ch1_tengoku_main").go)

    def test_channel_2_vetoes_alone_when_pr_is_open_without_prefix_collision(self) -> None:
        intake = make_clean_intake(enabled=True, paused=False)
        world = make_clean_world()
        # A PR for `flt` must NOT false-veto `flt-anthropic`!
        world["open_prs"] = [{"repo": "competemath/tengoku", "number": 500, "title": "intake: flt part 1", "headRefName": "intake/flt-1"}]
        flt_clean = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertTrue(flt_clean.fire)

        # A PR for `flt-anthropic` vetoes Channel 2 alone.
        world["open_prs"].append(
            {"repo": "competemath/tengoku", "number": 921, "title": "extend: flt-anthropic part 20", "headRefName": "extend/flt-anthropic-20"}
        )
        flt = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertFalse(flt.fire)
        self.assertEqual(
            {v.channel: v.go for v in flt.votes},
            {
                "ch1_tengoku_main": True,
                "ch2_open_prs": False,
                "ch3_runner_and_budget": True,
                "ch4_ledger": True,
                "ch5_registration_and_caps": True,
            },
        )

    def test_channel_3_vetoes_alone_on_pause_active_job_headroom_concurrency_or_daily_budget(self) -> None:
        # 3a: Global pause
        intake_paused = make_clean_intake(enabled=True, paused=True)
        flt_paused = self._decision_for(cp.evaluate_poll(intake_paused, make_clean_world()), "flt-anthropic")
        self.assertFalse(flt_paused.fire)
        self.assertEqual(
            {v.channel: v.go for v in flt_paused.votes},
            {
                "ch1_tengoku_main": True,
                "ch2_open_prs": True,
                "ch3_runner_and_budget": False,
                "ch4_ledger": True,
                "ch5_registration_and_caps": True,
            },
        )

        # 3b: Job already running for source
        intake = make_clean_intake(enabled=True, paused=False)
        world_running = make_clean_world()
        world_running["active_runs"] = [{"workflowName": "setup-sharded", "displayTitle": "setup-sharded flt-anthropic round 1"}]
        flt_run = self._decision_for(cp.evaluate_poll(intake, world_running), "flt-anthropic")
        self.assertFalse(flt_run.fire)
        self.assertFalse(next(v for v in flt_run.votes if v.channel == "ch3_runner_and_budget").go)

        # 3c: Multi-shard run consuming >= 12 active runner jobs (even though len(active_runs) == 1!)
        world_jobs = make_clean_world()
        world_jobs["active_runs"] = [{"workflowName": "independent-check", "displayTitle": "independent-check main"}]
        world_jobs["active_runner_jobs"] = cp.MAX_ACTIVE_ORG_JOBS
        flt_jobs = self._decision_for(cp.evaluate_poll(intake, world_jobs), "flt-anthropic")
        self.assertFalse(flt_jobs.fire)
        self.assertEqual(
            {v.channel: v.go for v in flt_jobs.votes},
            {
                "ch1_tengoku_main": True,
                "ch2_open_prs": True,
                "ch3_runner_and_budget": False,
                "ch4_ledger": True,
                "ch5_registration_and_caps": True,
            },
        )
        self.assertIn("active/queued jobs", next(v for v in flt_jobs.votes if v.channel == "ch3_runner_and_budget").reason)

        # 3d: 24h daily dispatch budget reached (`recent_cannon_dispatches_24h == max_daily_dispatches`)
        world_daily = make_clean_world()
        world_daily["recent_cannon_dispatches_24h"] = 2
        flt_daily = self._decision_for(cp.evaluate_poll(intake, world_daily), "flt-anthropic")
        self.assertFalse(flt_daily.fire)
        self.assertEqual(
            {v.channel: v.go for v in flt_daily.votes},
            {
                "ch1_tengoku_main": True,
                "ch2_open_prs": True,
                "ch3_runner_and_budget": False,
                "ch4_ledger": True,
                "ch5_registration_and_caps": True,
            },
        )
        self.assertIn("24h dispatch budget reached", next(v for v in flt_daily.votes if v.channel == "ch3_runner_and_budget").reason)

        # 3e: Even if `intake.json` requests `max_concurrent_sources = 2`, server-side `HARD_MAX_CONCURRENT_SOURCES = 1` blocks a second source
        intake_two = make_clean_intake(enabled=True, paused=False)
        intake_two["global"]["max_concurrent_sources"] = 2
        intake_two["sources"]["pfr"] = copy.deepcopy(intake_two["sources"]["flt-anthropic"])
        intake_two["sources"]["pfr"]["commit"] = SECOND_COMMIT
        decs_two = cp.evaluate_poll(intake_two, make_clean_world())
        flt_d = self._decision_for(decs_two, "flt-anthropic")
        pfr_d = self._decision_for(decs_two, "pfr")
        self.assertTrue(flt_d.fire)
        self.assertFalse(pfr_d.fire)
        self.assertIn("concurrent source cap reached", next(v for v in pfr_d.votes if v.channel == "ch3_runner_and_budget").reason)

    def test_channel_4_vetoes_alone_on_terminal_failure_until_retry_nonce_bumped(self) -> None:
        intake = make_clean_intake(enabled=True, paused=False)
        world = make_clean_world()
        cfg_hash = cp.compute_config_hash(intake["sources"]["flt-anthropic"])
        world["ledgers"]["flt-anthropic"] = {
            "source": "flt-anthropic",
            "last_commit": FLT_COMMIT,
            "config_hash": cfg_hash,
            "retry_nonce": 0,
            "status": "failed",
            "failure_reason": "shard 12 OOM",
            "updated_at": "2026-12-25T00:00:00Z",
        }

        flt_locked = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertFalse(flt_locked.fire)
        self.assertEqual(
            {v.channel: v.go for v in flt_locked.votes},
            {
                "ch1_tengoku_main": True,
                "ch2_open_prs": True,
                "ch3_runner_and_budget": True,
                "ch4_ledger": False,
                "ch5_registration_and_caps": True,
            },
        )

        intake["sources"]["flt-anthropic"]["retry_nonce"] = 1
        flt_retried = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertTrue(flt_retried.fire)

        world["ledgers"]["flt-anthropic"]["status"] = "completed"
        flt_done = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertFalse(flt_done.fire)

    def test_channel_5_vetoes_alone_on_unregistered_source_commit_drift_cap_breach_or_unsupported_workflow_option(self) -> None:
        # 5a: Hardcoded server-side cap breach (`parts_size = 501 > 500` and `heavy_swap_gb = 128 > 64`)
        for field, bad_val in (("heavy_swap_gb", 128), ("parts_size", 501), ("parts_size", 0)):
            intake_cap = make_clean_intake(enabled=True, paused=False)
            world_bump = make_clean_world()
            world_bump["setup_completed_sources"] = {"flt-anthropic"}
            intake_cap["sources"]["flt-anthropic"]["options"][field] = bad_val
            flt_cap = self._decision_for(cp.evaluate_poll(intake_cap, world_bump), "flt-anthropic")
            self.assertFalse(flt_cap.fire)
            self.assertEqual(
                {v.channel: v.go for v in flt_cap.votes},
                {
                    "ch1_tengoku_main": True,
                    "ch2_open_prs": True,
                    "ch3_runner_and_budget": True,
                    "ch4_ledger": True,
                    "ch5_registration_and_caps": False,
                },
            )

        # 5b: Option that the target workflow's `workflow_dispatch.inputs` cannot yet honor is fail-closed vetoed
        intake_unsup = make_clean_intake(enabled=True, paused=False)
        intake_unsup["sources"]["flt-anthropic"]["options"]["per_module_export"] = "on"
        flt_unsup = self._decision_for(cp.evaluate_poll(intake_unsup, make_clean_world()), "flt-anthropic")
        self.assertFalse(flt_unsup.fire)
        self.assertIn("not yet accepted by setup-auto.yml inputs", next(v for v in flt_unsup.votes if v.channel == "ch5_registration_and_caps").reason)

        # Once the workflow declares `per_module_export` in `workflow_inputs`, Channel 5 votes GO and `build_dispatch_command` forwards it!
        world_with_input = make_clean_world()
        world_with_input["workflow_inputs"]["setup-auto.yml"].add("per_module_export")
        flt_sup = self._decision_for(cp.evaluate_poll(intake_unsup, world_with_input), "flt-anthropic")
        self.assertTrue(flt_sup.fire)
        cmd = cp.build_dispatch_command(flt_sup, intake_unsup, workflow_inputs=world_with_input["workflow_inputs"])
        self.assertIn("per_module_export=on", cmd)
        self.assertIn("dry_run=false", cmd)

        # 5c: Commit drift & missing Tengoku registry
        intake_drift = make_clean_intake(enabled=True, paused=False)
        intake_drift["sources"]["flt-anthropic"]["commit"] = "f" * 40
        self.assertFalse(self._decision_for(cp.evaluate_poll(intake_drift, make_clean_world()), "flt-anthropic").fire)

        world_missing_tg = make_clean_world()
        del world_missing_tg["tengoku_registry"]["corpora"]["flt-anthropic"]
        flt_no_tg = self._decision_for(cp.evaluate_poll(make_clean_intake(True, False), world_missing_tg), "flt-anthropic")
        self.assertFalse(flt_no_tg.fire)
        self.assertIn("tengoku schemas/sources.json", next(v for v in flt_no_tg.votes if v.channel == "ch5_registration_and_caps").reason)

    def test_dispatch_decision_and_execute_mode_forward_bump_sharded_options_and_write_running_ledger_lock(self) -> None:
        intake = make_clean_intake(enabled=True, paused=False)
        intake["sources"]["flt-anthropic"]["options"]["heavy_swap_gb"] = 48
        intake["sources"]["flt-anthropic"]["options"]["parts_size"] = 250
        intake["sources"]["flt-anthropic"]["options"]["only_modules"] = ["Theorems.Thm_fermat_last_theorem"]
        world = make_clean_world()
        world["setup_completed_sources"] = {"flt-anthropic"}

        flt = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertTrue(flt.fire)
        self.assertEqual(flt.action, "bump-sharded.yml")

        # Missing `DEAD_DROP_LEDGER_TOKEN` fails closed BEFORE `gh workflow run` is ever invoked!
        with mock.patch("subprocess.run") as m_run:
            with self.assertRaises(RuntimeError):
                cp.dispatch_decision(flt, intake, workflow_inputs=world["workflow_inputs"], ledger_token="")
            m_run.assert_not_called()

        # With `DEAD_DROP_LEDGER_TOKEN`, writes `running` lock to `dead-drop/ledger/flt-anthropic.json`, then dispatches `bump-sharded.yml`
        recorded_cmds: list[list[str]] = []

        def fake_run(cmd: list[str], **kwargs):
            recorded_cmds.append(cmd)
            if "contents/ledger/flt-anthropic.json?ref=main" in " ".join(cmd):
                return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="HTTP 404: Not Found")
            if "-X" in cmd and "PUT" in cmd:
                return subprocess.CompletedProcess(cmd, 0, stdout='{"content":{"sha":"new"}}', stderr="")
            if cmd[:4] == ["gh", "workflow", "run", "bump-sharded.yml"]:
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
            raise AssertionError(f"unexpected subprocess command: {cmd}")

        with mock.patch("subprocess.run", side_effect=fake_run):
            dispatched_cmd = cp.dispatch_decision(
                flt,
                intake,
                workflow_inputs=world["workflow_inputs"],
                ledger_token="ghs_test_scoped",
            )

        self.assertEqual(
            dispatched_cmd,
            [
                "gh",
                "workflow",
                "run",
                "bump-sharded.yml",
                "-R",
                "competemath/emissary-archangel",
                "-f",
                "key=flt-anthropic",
                "-f",
                "parts=250",
                "-f",
                "heavy=swap_gb=48;only_modules=Theorems.Thm_fermat_last_theorem",
            ],
        )
        self.assertEqual(len(recorded_cmds), 3)
        put_cmd = recorded_cmds[1]
        self.assertIn("PUT", put_cmd)
        self.assertIn("repos/competemath/dead-drop/contents/ledger/flt-anthropic.json", put_cmd)
        content_arg = next(arg for arg in put_cmd if arg.startswith("content="))
        written_ledger = json.loads(base64.b64decode(content_arg[len("content=") :]).decode("utf-8"))
        self.assertEqual(written_ledger["source"], "flt-anthropic")
        self.assertEqual(written_ledger["status"], "running")
        self.assertEqual(written_ledger["last_commit"], FLT_COMMIT)
        self.assertEqual(written_ledger["config_hash"], flt.config_hash)
        self.assertEqual(written_ledger["retry_nonce"], 0)
        self.assertEqual(written_ledger["action"], "bump-sharded.yml")

        # Concurrent `running` lock written after evaluation is caught on pre-PUT re-read BEFORE overwriting or dispatching!
        concurrent_doc = {
            "source": "flt-anthropic",
            "last_commit": FLT_COMMIT,
            "config_hash": flt.config_hash,
            "retry_nonce": 0,
            "status": "running",
        }
        concurrent_probe = json.dumps(
            {
                "sha": "existing_lock_sha_123",
                "content": base64.b64encode(json.dumps(concurrent_doc).encode("utf-8")).decode("ascii"),
            }
        )
        race_cmds: list[list[str]] = []

        def fake_race_run(cmd: list[str], **kwargs):
            race_cmds.append(cmd)
            if "contents/ledger/flt-anthropic.json?ref=main" in " ".join(cmd):
                return subprocess.CompletedProcess(cmd, 0, stdout=concurrent_probe, stderr="")
            raise AssertionError(f"must not PUT or dispatch when concurrent lock exists: {cmd}")

        with mock.patch("subprocess.run", side_effect=fake_race_run):
            with self.assertRaisesRegex(RuntimeError, "concurrent or terminal ledger lock"):
                cp.dispatch_decision(
                    flt,
                    intake,
                    workflow_inputs=world["workflow_inputs"],
                    ledger_token="ghs_test_scoped",
                )
        self.assertEqual(len(race_cmds), 1)

        # Conversely, when `retry_nonce` is bumped above an old `failed` record, pre-PUT re-read passes AND passes `sha=` CAS!
        intake_retry = copy.deepcopy(intake)
        intake_retry["sources"]["flt-anthropic"]["retry_nonce"] = 1
        flt_retry = self._decision_for(cp.evaluate_poll(intake_retry, world), "flt-anthropic")
        old_failed_doc = {
            "source": "flt-anthropic",
            "last_commit": FLT_COMMIT,
            "config_hash": flt_retry.config_hash,
            "retry_nonce": 0,
            "status": "failed",
        }
        old_failed_probe = json.dumps(
            {
                "sha": "cas_sha_abc",
                "content": base64.b64encode(json.dumps(old_failed_doc).encode("utf-8")).decode("ascii"),
            }
        )
        cas_cmds: list[list[str]] = []

        def fake_cas_run(cmd: list[str], **kwargs):
            cas_cmds.append(cmd)
            if "contents/ledger/flt-anthropic.json?ref=main" in " ".join(cmd):
                return subprocess.CompletedProcess(cmd, 0, stdout=old_failed_probe, stderr="")
            if "-X" in cmd and "PUT" in cmd:
                return subprocess.CompletedProcess(cmd, 0, stdout='{"content":{"sha":"new2"}}', stderr="")
            if cmd[:4] == ["gh", "workflow", "run", "bump-sharded.yml"]:
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
            raise AssertionError(f"unexpected cmd: {cmd}")

        with mock.patch("subprocess.run", side_effect=fake_cas_run):
            cp.dispatch_decision(
                flt_retry,
                intake_retry,
                workflow_inputs=world["workflow_inputs"],
                ledger_token="ghs_test_scoped",
            )
        self.assertIn("sha=cas_sha_abc", cas_cmds[1])

        # Also exercise `main(["--execute"])` end-to-end
        with (
            mock.patch.object(cp, "load_live_world", return_value=(intake, world)),
            mock.patch.object(cp, "dispatch_decision", return_value=dispatched_cmd) as m_disp,
            mock.patch("sys.stdout", new_callable=io.StringIO) as buf,
        ):
            rc = cp.main(["--emissary-root", ".", "--execute"])
        self.assertEqual(rc, 0)
        m_disp.assert_called_once()
        out = json.loads(buf.getvalue())
        self.assertFalse(out["dry_run"])
        self.assertEqual(out["fired"], ["flt-anthropic"])

    def test_default_target_hash_falsy_target_rejection_unicode_modules_manifest_strictness_and_run_pagination(self) -> None:
        # 1. Omitting `target` hashes effective `global.default_target`, so flipping default_target unlocks a prior failed attempt
        intake = make_clean_intake(enabled=True, paused=False)
        del intake["sources"]["flt-anthropic"]["target"]
        intake["global"]["default_target"] = "sandbox"
        world = make_clean_world()
        world["workflow_inputs"]["setup-auto.yml"].add("target")

        sandbox_dec = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertTrue(sandbox_dec.fire)
        world["ledgers"]["flt-anthropic"] = {
            "source": "flt-anthropic",
            "last_commit": FLT_COMMIT,
            "config_hash": sandbox_dec.config_hash,
            "retry_nonce": 0,
            "status": "failed",
        }
        self.assertFalse(self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic").fire)

        intake["global"]["default_target"] = "prod"
        prod_dec = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertNotEqual(sandbox_dec.config_hash, prod_dec.config_hash)
        self.assertTrue(prod_dec.fire)

        # 2. Explicit falsy `target` (`False`, `""`, `None`) is rejected rather than inheriting `global.default_target`
        for bad_target in (False, "", None, 0):
            intake_bad_t = make_clean_intake(enabled=True, paused=False)
            intake_bad_t["sources"]["flt-anthropic"]["target"] = bad_target
            dec_bad = self._decision_for(cp.evaluate_poll(intake_bad_t, make_clean_world()), "flt-anthropic")
            self.assertFalse(dec_bad.fire)
            ch5 = next(v for v in dec_bad.votes if v.channel == "ch5_registration_and_caps")
            self.assertFalse(ch5.go)
            self.assertIn("invalid target", ch5.reason)

        # 3. Unicode & punctuation module names accepted by setup/bump pass Channel 5; shell/space/invalid names fail
        intake_uni = make_clean_intake(enabled=True, paused=False)
        world_uni = make_clean_world()
        world_uni["setup_completed_sources"] = {"flt-anthropic"}
        intake_uni["sources"]["flt-anthropic"]["options"]["only_modules"] = [
            "Bourbaki.Théorème_1?",
            "Αλφα.Βήτα!",
            "Arxiv.«1102.4662».Base'",
        ]
        self.assertTrue(self._decision_for(cp.evaluate_poll(intake_uni, world_uni), "flt-anthropic").fire)

        for bad_mod in ("A B", "Theorems.A;id", "Theorems/A", "2bad", "«unclosed"):
            intake_uni["sources"]["flt-anthropic"]["options"]["only_modules"] = [bad_mod]
            self.assertFalse(self._decision_for(cp.evaluate_poll(intake_uni, world_uni), "flt-anthropic").fire)

        # 4. Malformed `manifest.jsonl` rows (missing/non-.lean/traversal `source_path`, missing/invalid `source_url` SHA, non-dict, empty) all raise RuntimeError
        malformed_cases = [
            (json.dumps({"name": "foo", "source_url": f"https://github.com/x/y/blob/{FLT_COMMIT}/A.lean"}) + "\n", "invalid source_path"),
            (json.dumps({"name": "foo", "source_path": "README.md", "source_url": f"https://github.com/x/y/blob/{FLT_COMMIT}/README.md"}) + "\n", "invalid source_path"),
            (json.dumps({"name": "foo", "source_path": ".lean", "source_url": f"https://github.com/x/y/blob/{FLT_COMMIT}/.lean"}) + "\n", "invalid source_path"),
            (json.dumps({"name": "foo", "source_path": "A/../B.lean", "source_url": f"https://github.com/x/y/blob/{FLT_COMMIT}/A/B.lean"}) + "\n", "invalid source_path segments"),
            (json.dumps({"name": "foo", "source_path": "A.lean"}) + "\n", "missing source_url"),
            (json.dumps({"name": "foo", "source_path": "A.lean", "source_url": "https://github.com/x/y/blob/not-a-40-hex-sha/A.lean"}) + "\n", "missing commit SHA in source_url"),
            ("[1, 2]\n", "expected JSON object"),
            ("\n", "malformed or empty manifest.jsonl"),
        ]
        for bad_raw, expected_err in malformed_cases:
            bad_b64 = base64.b64encode(bad_raw.encode("utf-8")).decode("ascii")
            with mock.patch.object(cp, "_gh_json", return_value={"content": bad_b64}):
                with self.assertRaisesRegex(RuntimeError, expected_err):
                    cp._load_tengoku_manifest_summary("flt-anthropic")

        good_manifest = "\n".join(
            [
                json.dumps(
                    {
                        "name": "foo",
                        "source_path": "Arxiv/1102.4662/Base.lean",
                        "source_url": f"https://github.com/x/y/blob/{FLT_COMMIT}/Arxiv/1102.4662/Base.lean",
                    }
                ),
                json.dumps(
                    {
                        "name": "bar",
                        "source_path": "Bourbaki/Foo!.lean",
                        "source_url": f"https://github.com/x/y/blob/{FLT_COMMIT}/Bourbaki/Foo!.lean",
                    }
                ),
                json.dumps(
                    {
                        "name": "baz",
                        "source_path": "Bourbaki/Théorème_1?.lean",
                        "source_url": f"https://github.com/x/y/blob/{FLT_COMMIT}/Bourbaki/Théorème_1?.lean",
                    }
                ),
            ]
        ) + "\n"
        good_b64 = base64.b64encode(good_manifest.encode("utf-8")).decode("ascii")
        with mock.patch.object(cp, "_gh_json", return_value={"content": good_b64}):
            summary = cp._load_tengoku_manifest_summary("flt-anthropic")
        self.assertEqual(
            summary,
            {
                "commit": FLT_COMMIT,
                "modules": ["Arxiv.«1102.4662».Base", "Bourbaki.Foo!", "Bourbaki.Théorème_1?"],
            },
        )

        # Channel 1 matches punctuation-named modules from `manifest.jsonl` whether `only_modules` writes `Bourbaki.Foo!` or `Bourbaki.«Foo!»`
        world_uni["tengoku_ingested"]["flt-anthropic"] = summary
        for spelled in (["Bourbaki.Foo!"], ["Bourbaki.«Foo!»"], ["Bourbaki.Théorème_1?", "Arxiv.«1102.4662».Base"]):
            intake_uni["sources"]["flt-anthropic"]["options"]["only_modules"] = spelled
            dec_merged = self._decision_for(cp.evaluate_poll(intake_uni, world_uni), "flt-anthropic")
            self.assertFalse(dec_merged.fire)
            self.assertFalse(next(v for v in dec_merged.votes if v.channel == "ch1_tengoku_main").go)

        # 5. Paginated `{workflow_runs: [...]}` passes `['api', '--paginate', '--slurp', endpoint]` and flattens >100 runs across pages
        endpoint = "repos/competemath/emissary-archangel/actions/runs?status=in_progress&per_page=100"
        page1_runs = [{"id": idx, "name": "ci", "display_title": f"ci {idx}"} for idx in range(1, 101)]
        page2_runs = [
            {"id": 101, "name": "setup-auto", "display_title": "setup-auto pfr"},
            {"id": 102, "name": "bump-sharded", "display_title": "bump-sharded flt-anthropic"},
        ]
        pages_payload = [
            {"total_count": 102, "workflow_runs": page1_runs},
            {"total_count": 102, "workflow_runs": page2_runs},
        ]
        with mock.patch.object(cp, "_gh_json", return_value=pages_payload) as m_gh_json:
            rows = cp._gh_paginated_object_array(endpoint, "workflow_runs")
            m_gh_json.assert_called_once_with(["api", "--paginate", "--slurp", endpoint])
        self.assertEqual(len(rows), 102)
        self.assertEqual(rows[0]["id"], 1)
        self.assertEqual(rows[-1]["id"], 102)

    def test_every_channel_fails_closed_when_telemetry_is_missing(self) -> None:
        intake = make_clean_intake(enabled=True, paused=False)
        empty_world: dict = {}
        flt = self._decision_for(cp.evaluate_poll(intake, empty_world), "flt-anthropic")
        self.assertFalse(flt.fire)
        for vote in flt.votes:
            self.assertFalse(vote.go, f"{vote.channel} failed open on missing telemetry: {vote}")

    def test_configured_self_bump_routes_to_evolution_controller_and_respects_all_5_channels(self) -> None:
        intake = make_clean_intake(enabled=False, paused=False)
        intake["sources"]["tengoku-self"] = {
            "kind": "self-bump",
            "enabled": True,
            "target": "prod",
            "target_toolchain": "leanprover/lean4:v4.37.1",
            "target_mathlib": "v4.37.1",
            "evolution_branch": "evolution/v4.37.1",
            "preservation_floor_bps": 9999,
            "step_minors": 2,
            "allow_colab_patches": True,
            "retry_nonce": 0,
        }
        world = make_clean_world()
        world["tengoku_main_toolchain"] = "leanprover/lean4:v4.34.0-rc2"
        dec = self._decision_for(cp.evaluate_poll(intake, world), "tengoku-self")
        self.assertTrue(dec.fire, dec.votes)
        self.assertEqual(dec.action, "evolution-controller.yml")
        cmd = cp.build_dispatch_command(dec, intake, workflow_inputs=world["workflow_inputs"])
        self.assertIn("evolution-controller.yml", cmd)
        self.assertIn("target_toolchain=leanprover/lean4:v4.37.1", cmd)
        self.assertIn("preservation_floor_bps=9999", cmd)

        # Channel 1 fails closed when tengoku main toolchain lookup failed (None / empty / malformed "unknown")
        for bad_tc in (None, "", "unknown"):
            world["tengoku_main_toolchain"] = bad_tc
            dec_missing_tc = self._decision_for(cp.evaluate_poll(intake, world), "tengoku-self")
            self.assertFalse(dec_missing_tc.fire)
            self.assertFalse(next(v for v in dec_missing_tc.votes if v.channel == "ch1_tengoku_main").go)

        # Sandbox target checks tengoku_sandbox_toolchain rather than prod tengoku_main_toolchain
        world["tengoku_main_toolchain"] = "leanprover/lean4:v4.34.0-rc2"
        world["tengoku_sandbox_toolchain"] = "leanprover/lean4:v4.37.1"
        intake_sb = json.loads(json.dumps(intake))
        intake_sb["sources"]["tengoku-self"]["target"] = "sandbox"
        dec_sb_done = self._decision_for(cp.evaluate_poll(intake_sb, world), "tengoku-self")
        self.assertFalse(dec_sb_done.fire)
        self.assertFalse(next(v for v in dec_sb_done.votes if v.channel == "ch1_tengoku_main").go)

        # Channel 2 vetoes sandbox self-bump when a seed OR graduation PR is open in competemath/tengoku-sandbox
        world["tengoku_sandbox_toolchain"] = "leanprover/lean4:v4.34.0-rc2"
        for pr_obj in (
            {"repo": "competemath/tengoku-sandbox", "number": 7, "title": "evolution-seed: v4.37.1 (leanprover/lean4:v4.37.1)", "headRefName": "evolution/seed-v4.37.1"},
            {"repo": "competemath/tengoku-sandbox", "number": 8, "title": "evolution-promote: v4.37.1 (leanprover/lean4:v4.37.1)", "headRefName": "evolution/v4.37.1"},
        ):
            world["open_prs"] = [pr_obj]
            dec_sb_pr = self._decision_for(cp.evaluate_poll(intake_sb, world), "tengoku-self")
            self.assertFalse(dec_sb_pr.fire)
            self.assertFalse(next(v for v in dec_sb_pr.votes if v.channel == "ch2_open_prs").go)
            # Sandbox PR must NOT falsely block prod self-bump!
            dec_prod_ok = self._decision_for(cp.evaluate_poll(intake, world), "tengoku-self")
            self.assertTrue(dec_prod_ok.fire, dec_prod_ok.votes)
        world["open_prs"] = []

        # Trailing newline in key or upstream_updated_libs MUST be rejected by KEY_RE.fullmatch in Ch5 & build_dispatch_command
        intake_nl = json.loads(json.dumps(intake))
        intake_nl["sources"]["tengoku-self"]["upstream_updated_libs"] = ["pfr\n"]
        dec_nl = self._decision_for(cp.evaluate_poll(intake_nl, world), "tengoku-self")
        self.assertFalse(dec_nl.fire)
        self.assertFalse(next(v for v in dec_nl.votes if v.channel == "ch5_registration_and_caps").go)
        with self.assertRaises(ValueError):
            cp.build_dispatch_command(dec, intake_nl, workflow_inputs=world["workflow_inputs"])
        bad_key_dec = cp.SourceDecision("tengoku-self\n", True, "evolution-controller.yml", "competemath/emissary-archangel", "sha256:x", [])
        with self.assertRaises(ValueError):
            cp.build_dispatch_command(bad_key_dec, intake, workflow_inputs=world["workflow_inputs"])

        # Channel 1 vetoes once tengoku main is already on v4.37.1
        world["tengoku_main_toolchain"] = "leanprover/lean4:v4.37.1"
        dec_done = self._decision_for(cp.evaluate_poll(intake, world), "tengoku-self")
        self.assertFalse(dec_done.fire)
        self.assertFalse(next(v for v in dec_done.votes if v.channel == "ch1_tengoku_main").go)

        # Channel 3 duplicate-run guard vetoes when an evolution-controller run is already active for tengoku-self
        world["tengoku_main_toolchain"] = "leanprover/lean4:v4.34.0-rc2"
        world["active_runs"] = [{"databaseId": 999, "displayTitle": "evolution-controller tengoku-self v4.37.1", "workflowName": "evolution-controller"}]
        dec_dup = self._decision_for(cp.evaluate_poll(intake, world), "tengoku-self")
        self.assertFalse(dec_dup.fire)
        self.assertFalse(next(v for v in dec_dup.votes if v.channel == "ch3_runner_and_budget").go)
        world["active_runs"] = []

        # Permanent `evolution` branch passes all 5 channels and detects open sync/seed/promote PRs
        intake_perm = json.loads(json.dumps(intake))
        intake_perm["sources"]["tengoku-self"]["evolution_branch"] = "evolution"
        dec_perm = self._decision_for(cp.evaluate_poll(intake_perm, world), "tengoku-self")
        self.assertTrue(dec_perm.fire, dec_perm.votes)
        for pr_obj in (
            {"repo": "competemath/tengoku", "number": 10, "title": "evolution-seed: v4.37.1 (leanprover/lean4:v4.37.1)", "headRefName": "evolution-seed/v4.37.1"},
            {"repo": "competemath/tengoku", "number": 11, "title": "evolution-sync: v4.37.1 (sync evolution to main)", "headRefName": "evolution-sync/v4.37.1"},
            {"repo": "competemath/tengoku", "number": 12, "title": "evolution-promote: v4.37.1 (leanprover/lean4:v4.37.1)", "headRefName": "evolution-promote/v4.37.1"},
        ):
            world["open_prs"] = [pr_obj]
            dec_blocked = self._decision_for(cp.evaluate_poll(intake_perm, world), "tengoku-self")
            self.assertFalse(dec_blocked.fire)
            self.assertFalse(next(v for v in dec_blocked.votes if v.channel == "ch2_open_prs").go)
        world["open_prs"] = []

        # Channel 5 vetoes mismatched target_toolchain vs target_mathlib
        intake_mm = json.loads(json.dumps(intake))
        intake_mm["sources"]["tengoku-self"]["target_toolchain"] = "leanprover/lean4:v4.36.0"
        dec_mm = self._decision_for(cp.evaluate_poll(intake_mm, world), "tengoku-self")
        self.assertFalse(dec_mm.fire)
        self.assertFalse(next(v for v in dec_mm.votes if v.channel == "ch5_registration_and_caps").go)

        # Channel 5 vetoes non-boolean allow_colab_patches (e.g. string "false")
        intake_str_bool = json.loads(json.dumps(intake))
        intake_str_bool["sources"]["tengoku-self"]["allow_colab_patches"] = "false"
        dec_sb_bool = self._decision_for(cp.evaluate_poll(intake_str_bool, world), "tengoku-self")
        self.assertFalse(dec_sb_bool.fire)
        self.assertFalse(next(v for v in dec_sb_bool.votes if v.channel == "ch5_registration_and_caps").go)

        # Channel 5 forwards validated upstream_updated_libs into evolution-controller dispatch
        intake_up = json.loads(json.dumps(intake))
        intake_up["sources"]["tengoku-self"]["upstream_updated_libs"] = ["pfr", "flt-anthropic"]
        dec_up = self._decision_for(cp.evaluate_poll(intake_up, world), "tengoku-self")
        self.assertTrue(dec_up.fire, dec_up.votes)
        cmd_up = cp.build_dispatch_command(dec_up, intake_up, workflow_inputs=world["workflow_inputs"])
        self.assertIn("upstream_updated_libs=flt-anthropic,pfr", cmd_up)

        # Floor < 9999 MUST be vetoed by Channel 5 even with arbitrary override_reason text in untrusted dead-drop
        intake["sources"]["tengoku-self"]["preservation_floor_bps"] = 9900
        intake["sources"]["tengoku-self"]["override_reason"] = "untrusted attacker text longer than twenty chars"
        dec_low = self._decision_for(cp.evaluate_poll(intake, world), "tengoku-self")
        self.assertFalse(dec_low.fire)
        self.assertFalse(next(v for v in dec_low.votes if v.channel == "ch5_registration_and_caps").go)


if __name__ == "__main__":
    unittest.main()
