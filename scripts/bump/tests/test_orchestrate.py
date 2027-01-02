import subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import orchestrate  # noqa: E402


def done(code, out="", err=""):
    return subprocess.CompletedProcess([], code, out, err)


class Gh(unittest.TestCase):
    def test_a_read_that_hits_a_5xx_is_tried_again(self):
        with (
            mock.patch.object(
                orchestrate.subprocess,
                "run",
                side_effect=[
                    done(1, err="HTTP 503"),
                    done(1, err="HTTP 503"),
                    done(0, "[]"),
                ],
            ) as run,
            mock.patch.object(orchestrate.time, "sleep"),
        ):
            self.assertEqual(orchestrate.gh("run", "list", "-R", "x/y"), "[]")
        self.assertEqual(run.call_count, 3)

    def test_a_read_that_keeps_failing_raises(self):
        with (
            mock.patch.object(
                orchestrate.subprocess, "run", return_value=done(1, err="HTTP 503")
            ) as run,
            mock.patch.object(orchestrate.time, "sleep"),
        ):
            with self.assertRaises(RuntimeError):
                orchestrate.gh("run", "view", "1")
        self.assertEqual(run.call_count, 6)

    def test_a_dispatch_is_never_repeated(self):
        with (
            mock.patch.object(
                orchestrate.subprocess, "run", return_value=done(1, err="HTTP 503")
            ) as run,
            mock.patch.object(orchestrate.time, "sleep"),
        ):
            with self.assertRaises(RuntimeError):
                orchestrate.gh("workflow", "run", "bump-library.yml")
        self.assertEqual(run.call_count, 1)


class EvolutionOrchestration(unittest.TestCase):
    def test_parse_run_title_handles_plain_and_evolution_tags(self):
        self.assertEqual(orchestrate.parse_run_title("bump add-combi"), ("add-combi", None))
        self.assertEqual(
            orchestrate.parse_run_title("bump add-combi [evolution/v4.38.0-rc2]"),
            ("add-combi", "evolution/v4.38.0-rc2"),
        )
        self.assertEqual(
            orchestrate.parse_run_title("bump-sharded tauceti (from tree) [evolution/v4.38.0-rc2]"),
            ("tauceti", "evolution/v4.38.0-rc2"),
        )
        self.assertIsNone(orchestrate.parse_run_title("unrelated workflow"))

    def test_build_dispatch_args_for_small_and_sharded_evolution(self):
        orchestrate.REPO = "competemath/emissary-archangel"
        small = orchestrate.build_dispatch_args(
            orchestrate.SMALL,
            "add-combi",
            mathlib="v4.38.0-rc2",
            toolchain="leanprover/lean4:v4.38.0-rc2",
            target_branch="evolution",
            frugal_fallback="auto",
            parts="300",
        )
        self.assertIn("target_branch=evolution", small)
        self.assertIn("tengoku_ref=evolution", small)
        self.assertIn("frugal_fallback=auto", small)
        self.assertIn("mathlib=v4.38.0-rc2", small)

        big = orchestrate.build_dispatch_args(
            orchestrate.BIG,
            "tauceti",
            mathlib="v4.38.0-rc2",
            toolchain="leanprover/lean4:v4.38.0-rc2",
            target_branch="evolution",
            frugal_fallback="auto",
            parts="300",
            parallel=4,
        )
        self.assertIn("tengoku_ref=evolution", big)
        self.assertIn("parallel=4", big)
        self.assertTrue(any(a.startswith("heavy=") and "target_branch=evolution" in a and "frugal_fallback=auto" in a for a in big))

    def test_active_jobs_for_run_counts_real_non_completed_shards(self):
        orchestrate.REPO = "competemath/emissary-archangel"
        fake_jobs = '{"jobs":[{"name":"plan","status":"completed"},{"name":"shard (0) / shard","status":"in_progress"},{"name":"shard (1) / shard","status":"in_progress"}]}'
        with mock.patch.object(orchestrate, "gh", return_value=fake_jobs):
            self.assertEqual(orchestrate.active_jobs_for_run(12345, orchestrate.BIG, "flt-anthropic", 6), 2)


if __name__ == "__main__":
    unittest.main()
