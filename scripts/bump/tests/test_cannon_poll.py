from __future__ import annotations

import copy
from pathlib import Path
import sys
import unittest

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
            "default_target": "sandbox",
        },
        "sources": {
            "flt-anthropic": {
                "kind": "library",
                "enabled": enabled,
                "target": "prod",
                "commit": FLT_COMMIT,
                "retry_nonce": 0,
                "options": {
                    "frugal_fallback": "auto",
                    "per_module_export": "on",
                    "split_check": "auto",
                    "heavy_swap_gb": 48,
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

    def test_channel_1_vetoes_alone_when_already_in_tengoku_main(self) -> None:
        intake = make_clean_intake(enabled=True, paused=False)
        world = make_clean_world()
        world["tengoku_ingested"]["flt-anthropic"] = {"commit": FLT_COMMIT}

        flt = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertFalse(flt.fire)
        votes = {v.channel: v.go for v in flt.votes}
        self.assertEqual(
            votes,
            {
                "ch1_tengoku_main": False,
                "ch2_open_prs": True,
                "ch3_runner_and_budget": True,
                "ch4_ledger": True,
                "ch5_registration_and_caps": True,
            },
        )

    def test_channel_2_vetoes_alone_when_pr_is_open(self) -> None:
        intake = make_clean_intake(enabled=True, paused=False)
        world = make_clean_world()
        world["open_prs"] = [{"repo": "competemath/tengoku", "number": 921, "title": "intake: flt-anthropic part 1/12", "headRefName": "intake/flt-anthropic-1"}]

        flt = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertFalse(flt.fire)
        votes = {v.channel: v.go for v in flt.votes}
        self.assertEqual(
            votes,
            {
                "ch1_tengoku_main": True,
                "ch2_open_prs": False,
                "ch3_runner_and_budget": True,
                "ch4_ledger": True,
                "ch5_registration_and_caps": True,
            },
        )

    def test_channel_3_vetoes_alone_on_pause_active_job_concurrency_or_daily_budget(self) -> None:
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

        # 3c: Second ready source in the same tick is vetoed by `max_concurrent_sources = 1`
        intake_two = make_clean_intake(enabled=True, paused=False)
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

        # Day 2 tick with identical commit + options + retry_nonce=0 -> Channel 4 vetoes alone!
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

        # Maintainer increments `retry_nonce` to 1 -> Channel 4 unlocks!
        intake["sources"]["flt-anthropic"]["retry_nonce"] = 1
        flt_retried = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertTrue(flt_retried.fire)

        # Once ledger records `succeeded` at `FLT_COMMIT`, bumping `retry_nonce` does NOT refire!
        world["ledgers"]["flt-anthropic"]["status"] = "succeeded"
        flt_done = self._decision_for(cp.evaluate_poll(intake, world), "flt-anthropic")
        self.assertFalse(flt_done.fire)

    def test_channel_5_vetoes_alone_on_unregistered_source_commit_drift_or_cap_breach(self) -> None:
        # 5a: Hardcoded server-side cap breach (`heavy_swap_gb = 128 > 64`)
        intake_cap = make_clean_intake(enabled=True, paused=False)
        intake_cap["sources"]["flt-anthropic"]["options"]["heavy_swap_gb"] = 128
        flt_cap = self._decision_for(cp.evaluate_poll(intake_cap, make_clean_world()), "flt-anthropic")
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

        # 5b: Commit in `dead-drop` differs from signed `sources.json` commit
        intake_drift = make_clean_intake(enabled=True, paused=False)
        intake_drift["sources"]["flt-anthropic"]["commit"] = "f" * 40
        flt_drift = self._decision_for(cp.evaluate_poll(intake_drift, make_clean_world()), "flt-anthropic")
        self.assertFalse(flt_drift.fire)
        self.assertFalse(next(v for v in flt_drift.votes if v.channel == "ch5_registration_and_caps").go)

        # 5c: Registered in emissary-archangel but missing from tengoku `schemas/sources.json`
        world_missing_tg = make_clean_world()
        del world_missing_tg["tengoku_registry"]["corpora"]["flt-anthropic"]
        flt_no_tg = self._decision_for(cp.evaluate_poll(make_clean_intake(True, False), world_missing_tg), "flt-anthropic")
        self.assertFalse(flt_no_tg.fire)
        self.assertIn("tengoku schemas/sources.json", next(v for v in flt_no_tg.votes if v.channel == "ch5_registration_and_caps").reason)

    def test_every_channel_fails_closed_when_telemetry_is_missing(self) -> None:
        intake = make_clean_intake(enabled=True, paused=False)
        empty_world: dict = {}
        flt = self._decision_for(cp.evaluate_poll(intake, empty_world), "flt-anthropic")
        self.assertFalse(flt.fire)
        # Every single channel that depends on external telemetry must vote False (VETO), never True!
        for vote in flt.votes:
            self.assertFalse(vote.go, f"{vote.channel} failed open on missing telemetry: {vote}")


if __name__ == "__main__":
    unittest.main()
