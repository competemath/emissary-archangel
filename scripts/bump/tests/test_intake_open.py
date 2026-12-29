import argparse
import subprocess
import sys
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import intake_open as io  # noqa: E402

NOW = datetime(2026, 10, 10, 12, 0, tzinfo=timezone.utc)


def pr(number, state, key="lib", run=100000000, part=1, title=""):
    return io.Pr(number, state, key, run, part, title)


def rows(*specs):
    return [{"number": n, "state": s, "headRefName": b, "title": t} for n, s, b, t in specs]


class FailureTail(unittest.TestCase):
    def test_the_remote_lines_before_the_last_line_are_kept(self):
        err = "remote: error: GH013: Repository rule violations found\nremote: - Push cannot contain secrets\nerror: failed to push some refs to 'x'\n"
        got = io.failure_tail(err)
        self.assertIn("Push cannot contain secrets", got)
        self.assertIn("failed to push some refs", got)

    def test_nothing_is_still_a_message(self):
        self.assertEqual(io.failure_tail(""), "?")


class ParsePrs(unittest.TestCase):
    def test_the_key_the_run_and_the_part_come_from_the_branch(self):
        got = io.parse_prs(rows((1, "OPEN", "intake/erdos-unit-distance-1-38055889087-part-001", "x"), (2, "MERGED", "intake/prismriver-37978594492", "y"), (3, "OPEN", "feature/other", "z")))
        self.assertEqual(sorted(got), ["erdos-unit-distance-1", "prismriver"])
        self.assertEqual((got["erdos-unit-distance-1"][0].run, got["erdos-unit-distance-1"][0].part), (38055889087, 1))
        self.assertEqual(got["prismriver"][0].part, 1)  # an unparted bundle is part 1
        self.assertEqual((got["prismriver"][0].parted, got["erdos-unit-distance-1"][0].parted), (False, True))

    def test_a_branch_that_is_not_an_intake_branch_is_ignored(self):
        self.assertEqual(io.parse_prs(rows((1, "OPEN", "isnad/tags", ""), (2, "OPEN", "intake/short-1", ""))), {})

    def test_evolution_branch_prefix_normalizes_key_and_isolates_from_main(self):
        pr_rows = rows(
            (10, "MERGED", "intake/v4.37.1/erdos-unit-distance-1-38055889087-part-001", "intake: erdos-unit-distance-1 part 1 of 2"),
            (11, "OPEN", "intake/erdos-unit-distance-1-38055889087-part-001", "intake: erdos-unit-distance-1 part 1 of 2"),
        )
        evo_got = io.parse_prs(pr_rows, base_branch="evolution/v4.37.1")
        self.assertEqual(list(evo_got), ["erdos-unit-distance-1"])
        self.assertEqual(evo_got["erdos-unit-distance-1"][0].number, 10)
        main_got = io.parse_prs(pr_rows, base_branch="main")
        self.assertEqual(list(main_got), ["erdos-unit-distance-1"])
        self.assertEqual(main_got["erdos-unit-distance-1"][0].number, 11)

    def test_evolution_runs_are_isolated_from_main_bundles(self):
        evo_run = {"databaseId": 100, "displayTitle": "bump demo [evolution/v4.37.1]", "conclusion": "success", "headBranch": "main", "createdAt": (NOW - timedelta(hours=1)).strftime("%Y-%m-%dT%H:%M:%SZ")}
        evo_run2 = {"databaseId": 102, "displayTitle": "bump demo [evolution/v4.38.0-rc2]", "conclusion": "success", "headBranch": "main", "createdAt": (NOW - timedelta(minutes=30)).strftime("%Y-%m-%dT%H:%M:%SZ")}
        main_run = {"databaseId": 101, "displayTitle": "bump demo", "conclusion": "success", "headBranch": "main", "createdAt": (NOW - timedelta(hours=2)).strftime("%Y-%m-%dT%H:%M:%SZ")}
        self.assertEqual(list(io.newest_bundles([evo_run, evo_run2, main_run], NOW, base_branch="main").values())[0][0], 101)
        self.assertEqual(list(io.newest_bundles([evo_run, evo_run2, main_run], NOW, base_branch="evolution/v4.37.1").values())[0][0], 100)
        # Permanent `evolution` branch isolates Bump 1 (v4.37.1) from Bump 2 (v4.38.0-rc2) via active toolchain tag!
        self.assertEqual(list(io.newest_bundles([evo_run, evo_run2, main_run], NOW, base_branch="evolution", evo_tag="v4.38.0-rc2").values())[0][0], 102)
        pr_rows = rows(
            (10, "MERGED", "intake/v4.37.1/demo-100000000-part-001", "intake: demo part 1 of 1"),
            (12, "OPEN", "intake/v4.38.0-rc2/demo-100000002-part-001", "intake: demo part 1 of 1"),
        )
        got_bump2 = io.parse_prs(pr_rows, base_branch="evolution", evo_tag="v4.38.0-rc2")
        self.assertEqual([p.number for p in got_bump2["demo"]], [12])


class NewestBundles(unittest.TestCase):
    def run_row(self, run, title, concl="success", hours_ago=1):
        return {"databaseId": run, "displayTitle": title, "conclusion": concl, "headBranch": "main", "createdAt": (NOW - timedelta(hours=hours_ago)).strftime("%Y-%m-%dT%H:%M:%SZ")}

    def test_the_newest_successful_run_of_each_library_from_either_workflow(self):
        got = io.newest_bundles([self.run_row(1, "bump a", hours_ago=5), self.run_row(2, "bump-sharded a", hours_ago=2), self.run_row(3, "bump b")], NOW)
        self.assertEqual({k: v[0] for k, v in got.items()}, {"a": 2, "b": 3})

    def test_a_failed_run_an_expired_one_and_another_title_do_not_count(self):
        got = io.newest_bundles([self.run_row(1, "bump a", concl="failure"), self.run_row(2, "bump b", hours_ago=73), self.run_row(3, "translate-all"), self.run_row(4, "bump c", hours_ago=71)], NOW)
        self.assertEqual(list(got), ["c"])

    def test_a_run_from_a_feature_branch_never_counts_even_when_it_is_newer(self):
        """stafford38-formal 2026-10-28: a trial bump dispatched from a feature branch was the newest run, had no parts, and made this workflow fail every ten minutes."""
        trial = dict(self.run_row(9, "bump a", hours_ago=1), headBranch="feat/upstream-duplicate-removal")
        got = io.newest_bundles([self.run_row(1, "bump a", hours_ago=5), trial, dict(self.run_row(2, "bump b"), headBranch="feat/x")], NOW)
        self.assertEqual({k: v[0] for k, v in got.items()}, {"a": 1})

    def test_a_row_that_does_not_say_its_branch_does_not_count(self):
        row = self.run_row(1, "bump a")
        del row["headBranch"]
        self.assertEqual(io.newest_bundles([row], NOW), {})

    def test_the_listing_asks_for_the_branch_and_for_main_only(self):
        """without headBranch in --json every row would be dropped; without --branch main the cap of 200 rows is spent on feature-branch runs before the filter sees a main one"""
        src = Path(io.__file__).read_text()
        self.assertIn("databaseId,displayTitle,conclusion,createdAt,headBranch", src)
        self.assertIn('"--workflow", wf, "--branch", MAIN, "--status", "success"', src)


class Decide(unittest.TestCase):
    def test_a_new_library_opens_part_one(self):
        self.assertEqual(io.decide([], 5, False), ("open", {"part": 1, "run": 5, "depends_on": None}))

    def test_one_open_pr_per_library(self):
        self.assertEqual(io.decide([pr(1, "OPEN")], 5, False)[0], "skip")

    def test_the_next_part_follows_the_merged_one_and_depends_on_it(self):
        merged = pr(7, "MERGED", run=5, part=2, title="intake: lib part 2 of 9 (1 verified theorems in 1 modules)")
        self.assertEqual(io.decide([pr(6, "MERGED", run=5, part=1), merged], 5, False), ("open", {"part": 3, "run": 5, "depends_on": "#7"}))

    def test_the_last_part_merged_ends_the_library(self):
        self.assertEqual(io.decide([pr(7, "MERGED", run=5, part=9, title="extend: lib part 9 of 9 (3 verified theorems in 1 modules)")], 5, False), ("skip", "every part is in the tree"))

    def test_a_later_run_needs_a_recut_not_a_new_part(self):
        verdict, why = io.decide([pr(7, "MERGED", run=5, part=1, title="intake: lib part 1 of 3 (2 verified theorems in 1 modules)")], 6, False)
        self.assertEqual(verdict, "skip")
        self.assertIn("recut", why)

    def test_no_bundle_and_a_library_in_the_tree_without_an_intake_are_left_alone(self):
        self.assertEqual(io.decide([], None, False)[0], "skip")
        self.assertEqual(io.decide([], 5, True), ("skip", "in the tree without an intake"))

    def test_a_library_that_came_as_one_unparted_bundle_has_no_next_part(self):
        # 2026-10-10: leaninfotheory merged from `intake/leaninfotheory-<run>` (no `-part-`, no 'part N of M' in the title); the opener tried 'part 2' of that run every 10 minutes and failed: no archive
        merged = io.Pr(348, "MERGED", "lib", 5, 1, "intake: lib (12 verified theorems in 3 modules)", False)
        verdict, why = io.decide([merged], 5, False)
        self.assertEqual(verdict, "skip")
        self.assertIn("one bundle", why)
        self.assertEqual(io.decide([io.Pr(348, "MERGED", "lib", 5, 1, "intake: lib part 1 of 3 (1 verified theorems in 1 modules)", True)], 5, False)[0], "open")  # a parted one continues
        self.assertEqual(io.decide([io.Pr(348, "MERGED", "lib", 5, 1, "intake: lib part 1 of 3 (1 verified theorems in 1 modules)", False)], 5, False)[0], "open")  # so does one whose title says it is part 1 of 3

    def test_a_pr_closed_without_merging_for_this_run_is_not_opened_again_but_a_newer_run_is(self):
        closed = pr(3, "CLOSED", run=5, part=1)
        self.assertEqual(io.decide([closed], 5, False)[0], "skip")  # else the lane would reopen what a person closed, every tick
        self.assertEqual(io.decide([closed], 6, False)[0], "open")


class Budget(unittest.TestCase):
    def test_the_smallest_of_the_three_limits_and_never_below_zero(self):
        self.assertEqual(io.budget(10, 0, 80, 400, 12), 12)
        self.assertEqual(io.budget(75, 0, 80, 400, 12), 5)
        self.assertEqual(io.budget(0, 395, 80, 400, 12), 5)
        self.assertEqual(io.budget(90, 0, 80, 400, 12), 0)
        self.assertEqual(io.budget(0, 500, 80, 400, 12), 0)


class FakeGh:
    def __init__(self, prs=(), runs=(), opened=0, in_tree=(), tree_parts=None):
        self._prs, self._runs, self._opened, self._in_tree = list(prs), list(runs), opened, set(in_tree)
        self._tree_parts = dict(tree_parts or {})

    def prs(self):
        return self._prs

    def runs(self):
        return self._runs

    def opened_since(self, since):
        return self._opened

    def unmanaged_in_tree(self, key):
        return key in self._in_tree

    def tree_last_part(self, key):
        return self._tree_parts.get(key)


def run_row(run, key, hours_ago):
    return {"databaseId": run, "displayTitle": f"bump {key}", "conclusion": "success", "headBranch": "main", "createdAt": (NOW - timedelta(hours=hours_ago)).strftime("%Y-%m-%dT%H:%M:%SZ")}


def args(**kw):
    base = dict(target="o/t", max_open=80, daily_cap=400, per_tick=12, pace=90, keys="", auto_merge=False, auto_merge_first=False, dry_run=False)
    return argparse.Namespace(**{**base, **kw})


class Tick(unittest.TestCase):
    def go(self, gh, a=None, results=None):
        calls, sleeps = [], []

        def opener(target, key, act, auto_merge, auto_first=False):
            calls.append((key, act["part"], auto_merge))
            r = (results or {}).get(key, (0, "", "https://github.com/o/t/pull/1"))
            return subprocess.CompletedProcess([], r[0], stdout=r[2], stderr=r[1])

        out = io.tick(a or args(), gh, opener=opener, sleep=sleeps.append, now=NOW)
        return out, calls, sleeps

    def test_oldest_bundle_first_up_to_the_room_and_paced_between_prs(self):
        gh = FakeGh(runs=[run_row(1, "newer", 1), run_row(2, "older", 9), run_row(3, "middle", 5)])
        out, calls, sleeps = self.go(gh, args(per_tick=2))
        self.assertEqual([c[0] for c in calls], ["older", "middle"])
        self.assertEqual(sleeps, [90])  # between the two, not after the last

    def test_nothing_opens_when_the_open_limit_or_the_daily_cap_is_reached(self):
        gh = FakeGh(prs=rows(*[(i, "OPEN", f"intake/k{i}-10000000{i}", "") for i in range(3)]), runs=[run_row(1, "fresh", 1)])
        self.assertEqual(self.go(gh, args(max_open=3))[1], [])
        self.assertEqual(self.go(FakeGh(runs=[run_row(1, "fresh", 1)], opened=400))[1], [])

    def test_dry_run_calls_nothing(self):
        out, calls, sleeps = self.go(FakeGh(runs=[run_row(1, "a", 1)]), args(dry_run=True))
        self.assertEqual((calls, sleeps, out["opened"]), ([], [], ["a"]))

    def test_keys_restricts_the_libraries(self):
        out, calls, _ = self.go(FakeGh(runs=[run_row(1, "a", 1), run_row(2, "b", 2)]), args(keys="b"))
        self.assertEqual([c[0] for c in calls], ["b"])

    def test_one_failure_does_not_stop_the_others_and_an_empty_bundle_is_not_a_failure(self):
        gh = FakeGh(runs=[run_row(1, "bad", 9), run_row(2, "empty", 8), run_row(3, "good", 7)])
        out, calls, _ = self.go(gh, results={"bad": (1, "boom", ""), "empty": (1, "EMPTY BUNDLE: no verified theorem", "")})
        self.assertEqual((out["failed"], out["opened"]), (["bad"], ["good"]))
        self.assertEqual(out["skipped"]["empty"], "no verified theorem in the bundle")

    def test_a_run_with_no_part_after_the_last_merged_one_is_done_not_failed(self):
        # 2026-10-18: lean-pool's recut run had only 'part 13' (the title names no total); the opener tried part 14 of it every run and the workflow was red for a day
        gh = FakeGh(prs=rows((7, "MERGED", "intake/lib-100000000-part-013", "extend: lib part 13 (324 verified theorems in 28 modules)")), runs=[run_row(100000000, "lib", 1)])
        no_archive = "run 100000000 has no archive bundle-lib-proposed-part-014.tar (was it dispatched with `parts`?)"
        out, calls, _ = self.go(gh, results={"lib": (1, no_archive, "")})
        self.assertEqual(calls, [("lib", 14, False)])  # it was asked for
        self.assertEqual(out["failed"], [])
        self.assertIn("every part of it is in the tree", out["skipped"]["lib"])

    def test_a_missing_part_is_still_a_failure_when_the_merged_title_says_more_are_owed(self):
        # CodeRabbit on emissary#57: 'part 13 of 15' merged, the archive of part 14 is missing: that is a real failure
        gh = FakeGh(prs=rows((7, "MERGED", "intake/lib-100000000-part-013", "extend: lib part 13 of 15 (324 verified theorems in 28 modules)")), runs=[run_row(100000000, "lib", 1)])
        no_archive = "run 100000000 has no archive bundle-lib-proposed-part-014.tar (was it dispatched with `parts`?)"
        out, _, _ = self.go(gh, results={"lib": (1, no_archive, "")})
        self.assertEqual((out["failed"], out["skipped"]), (["lib"], {}))

    def test_a_first_part_whose_run_has_no_archive_is_still_a_failure(self):
        gh = FakeGh(runs=[run_row(100000000, "lib", 1)])
        no_archive = "run 100000000 has no archive bundle-lib-proposed-part-001.tar (was it dispatched with `parts`?)"
        out, _, _ = self.go(gh, results={"lib": (1, no_archive, "")})
        self.assertEqual((out["failed"], out["skipped"]), (["lib"], {}))

    def test_auto_merge_is_only_asked_for_when_the_lane_is_on(self):
        gh = FakeGh(prs=rows((7, "MERGED", "intake/lib-100000000", "intake: lib part 1 of 3 (1 verified theorems in 1 modules)")), runs=[run_row(100000000, "lib", 1)])
        self.assertEqual(self.go(gh)[1], [("lib", 2, False)])
        self.assertEqual(self.go(gh, args(auto_merge=True))[1], [("lib", 2, True)])

    def test_a_library_in_the_tree_without_an_intake_is_skipped(self):
        out, calls, _ = self.go(FakeGh(runs=[run_row(1, "seeded", 1)], in_tree=["seeded"]))
        self.assertEqual((calls, out["skipped"]), ([], {"seeded": "in the tree without an intake"}))


class FromTreeRecuts(unittest.TestCase):
    """2026-10-10: openai-math part 2 failed in the queue, was recut from the tree (parts 2-9 cut again from a new run) and the opener skipped it ('needs a recut'): a person opened the
    replacement and queued it by hand. A recut that says so in its title continues by itself."""

    def test_the_title_of_a_from_tree_recut_is_read(self):
        rows = [
            {"databaseId": 1, "displayTitle": "bump-sharded openai-math (from tree)", "conclusion": "success", "headBranch": "main", "createdAt": "2026-10-10T12:00:00Z"},
            {"databaseId": 2, "displayTitle": "bump-sharded lean-pool", "conclusion": "success", "headBranch": "main", "createdAt": "2026-10-10T11:00:00Z"},
            {"databaseId": 3, "displayTitle": "bump complexitylib (from tree)", "conclusion": "success", "headBranch": "main", "createdAt": "2026-10-10T10:00:00Z"},
        ]
        got = io.newest_bundles(rows, NOW)
        self.assertEqual({k: (v[0], v[2]) for k, v in got.items()}, {"openai-math": (1, True), "lean-pool": (2, False), "complexitylib": (3, True)})

    def test_a_from_tree_recut_opens_the_next_part_after_the_merged_one_and_a_plain_newer_run_still_waits(self):
        merged = io.Pr(413, "MERGED", "lib", 5, 1, "intake: lib part 1 of 9 (1 verified theorems in 1 modules)", True)
        self.assertEqual(io.decide([merged], 6, False, from_tree=True), ("open", {"part": 2, "run": 6, "depends_on": "#413"}))
        self.assertEqual(io.decide([merged], 6, False)[0], "skip")  # an ordinary newer run is not a recut from the tree: its part 2 would not match the tree
        self.assertEqual(io.decide([merged, io.Pr(433, "OPEN", "lib", 6, 2, "", True)], 6, False, from_tree=True)[0], "skip")  # one open PR per library still

    def test_a_from_tree_recut_goes_on_after_a_last_part_that_said_n_of_n(self):
        """lean-pool 2026-10-19: part 14 of 14 merged from one run; the dups recut (from the tree, a newer run) cut part 15, and the opener said 'every part is in the tree' and never opened it."""
        merged = io.Pr(638, "MERGED", "lib", 5, 14, "extend: lib part 14 of 14 (801 verified theorems in 94 modules)", True)
        self.assertEqual(io.decide([merged], 6, False, from_tree=True), ("open", {"part": 15, "run": 6, "depends_on": "#638"}))

    def test_the_run_the_last_part_came_from_still_ends_the_library_even_when_it_is_a_recut(self):
        merged = io.Pr(638, "MERGED", "lib", 5, 14, "extend: lib part 14 of 14 (801 verified theorems in 94 modules)", True)
        self.assertEqual(io.decide([merged], 5, False, from_tree=True), ("skip", "every part is in the tree"))

    def test_a_newer_plain_run_does_not_continue_a_finished_library(self):
        merged = io.Pr(638, "MERGED", "lib", 5, 14, "extend: lib part 14 of 14 (801 verified theorems in 94 modules)", True)
        self.assertEqual(io.decide([merged], 6, False, from_tree=False), ("skip", "every part is in the tree"))

    def test_a_recut_is_numbered_from_the_tree_not_from_old_pull_requests(self):
        """navier-stokes-euler 2026-10-20: part 5 of an old run merged; a raze reset the tree to parts 001-002; the recut cut part 003. The opener asked for part 6."""
        old = io.Pr(578, "MERGED", "lib", 4, 5, "extend: lib part 5 of 5 (1357 verified theorems in 282 modules)", True)
        newer = io.Pr(602, "MERGED", "lib", 5, 2, "extend: lib part 2 (5392 verified theorems in 276 modules)", True)
        self.assertEqual(io.decide([old, newer], 6, False, from_tree=True), ("open", {"part": 6, "run": 6, "depends_on": "#578"}))  # without the tree: the old behaviour
        self.assertEqual(io.decide([old, newer], 6, False, from_tree=True, tree_last=2), ("open", {"part": 3, "run": 6, "depends_on": "#602"}))

    def test_the_tree_does_not_number_a_run_that_is_not_a_recut(self):
        merged = io.Pr(7, "MERGED", "lib", 5, 3, "extend: lib part 3 of 9 (3 verified theorems in 1 modules)", True)
        self.assertEqual(io.decide([merged], 5, False, from_tree=False, tree_last=7), ("open", {"part": 4, "run": 5, "depends_on": "#7"}))

    def test_a_library_with_no_parts_in_the_tree_is_numbered_as_before(self):
        merged = io.Pr(7, "MERGED", "lib", 5, 3, "extend: lib part 3 (3 verified theorems in 1 modules)", True)
        self.assertEqual(io.decide([merged], 6, False, from_tree=True, tree_last=None), ("open", {"part": 4, "run": 6, "depends_on": "#7"}))

    def test_a_from_tree_recut_that_was_closed_without_merging_is_not_reopened(self):
        merged = io.Pr(413, "MERGED", "lib", 5, 1, "intake: lib part 1 of 9 (1 verified theorems in 1 modules)", True)
        closed = io.Pr(433, "CLOSED", "lib", 6, 2, "", True)
        self.assertEqual(io.decide([merged, closed], 6, False, from_tree=True)[0], "skip")


class FirstPartsAutomatic(unittest.TestCase):
    """2026-10-10: 'automate it all': with Tengoku/All.lean unowned a first part needs no person, so the opener may arm auto-merge on it too, when LANE_AUTOMERGE_FIRST says so."""

    def cmd_env(self, act, auto_merge, auto_first):
        with mock.patch.object(io.subprocess, "run") as run:
            io.open_pr("o/t", "lib", act, auto_merge, auto_first)
            return run.call_args[0][0], run.call_args[1].get("env")

    def test_a_first_part_is_armed_only_when_both_switches_are_on(self):
        first = {"part": 1, "run": 5, "depends_on": None}
        cmd, env = self.cmd_env(first, True, True)
        self.assertIn("--auto-merge", cmd)
        self.assertEqual(env["LANE_AUTOMERGE_FIRST"], "true")
        self.assertNotIn("--auto-merge", self.cmd_env(first, True, False)[0])  # LANE_AUTOMERGE alone: extend parts only
        self.assertNotIn("--auto-merge", self.cmd_env(first, False, True)[0])  # the lane's main switch is off

    def test_an_extend_part_is_armed_with_the_main_switch_alone(self):
        ext = {"part": 2, "run": 5, "depends_on": "#7"}
        cmd, env = self.cmd_env(ext, True, False)
        self.assertIn("--auto-merge", cmd)
        self.assertIsNone(env)

    def test_the_tick_hands_the_second_switch_to_the_opener(self):
        seen = []

        def opener(target, key, act, auto_merge, auto_first=False):
            seen.append((auto_merge, auto_first))
            return subprocess.CompletedProcess([], 0, stdout="https://x/pull/1", stderr="")

        io.tick(args(auto_merge=True, auto_merge_first=True), FakeGh(runs=[run_row(1, "a", 1)]), opener=opener, sleep=lambda s: None, now=NOW)
        self.assertEqual(seen, [(True, True)])


class OpenPrCommand(unittest.TestCase):
    def cmd(self, act, auto_merge):
        with mock.patch.object(io.subprocess, "run") as run:
            io.open_pr("o/t", "lib", act, auto_merge)
            return run.call_args[0][0]

    def test_a_first_part_never_gets_auto_merge_and_an_extend_part_gets_it_on_request(self):
        first = self.cmd({"part": 1, "run": 5, "depends_on": None}, True)
        self.assertNotIn("--auto-merge", first)
        ext = self.cmd({"part": 2, "run": 5, "depends_on": "#7"}, True)
        self.assertIn("--auto-merge", ext)
        self.assertEqual(ext[ext.index("--depends-on") + 1], "#7")
        self.assertNotIn("--auto-merge", self.cmd({"part": 2, "run": 5, "depends_on": "#7"}, False))

    def test_evolution_base_branch_pins_evo_tag(self):
        act = {"part": 1, "run": 5, "depends_on": None}
        with mock.patch.object(io.subprocess, "run") as run:
            io.open_pr("o/t", "lib", act, False, base_branch="evolution", evo_tag="v4.38.0-rc2")
            cmd = run.call_args[0][0]
        self.assertEqual(cmd[cmd.index("--base-branch") + 1], "evolution")
        self.assertEqual(cmd[cmd.index("--evo-tag") + 1], "v4.38.0-rc2")
        with mock.patch.object(io.subprocess, "run") as run:
            io.open_pr("o/t", "lib", act, False, base_branch="main", evo_tag="v4.38.0-rc2")
            cmd_main = run.call_args[0][0]
        self.assertNotIn("--evo-tag", cmd_main)
        self.assertNotIn("--base-branch", cmd_main)

    def test_evolution_tick_defers_until_evolution_cache_is_published(self):
        class EvoGh(FakeGh):
            def __init__(self, ready: bool):
                super().__init__(
                    runs=[{
                        "databaseId": 999000001,
                        "displayTitle": "bump alpha [evolution/v4.38.0-rc2]",
                        "conclusion": "success",
                        "headBranch": "main",
                        "createdAt": (NOW - timedelta(hours=1)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    }]
                )
                self._ready = ready

            def evolution_bump_id(self):
                return "v4.38.0-rc2"

            def evolution_cache_ready(self, evo_id: str) -> bool:
                assert evo_id == "v4.38.0-rc2"
                return self._ready

        opened_calls = []

        def opener(target, key, act, auto_merge, auto_first=False, base_branch="main", evo_tag=None):
            opened_calls.append((key, base_branch, evo_tag))
            return subprocess.CompletedProcess([], 0, stdout="https://x/pull/2", stderr="")

        res_not_ready = io.tick(args(base_branch="evolution"), EvoGh(False), opener=opener, sleep=lambda s: None, now=NOW)
        self.assertEqual(res_not_ready["opened"], [])
        self.assertEqual(opened_calls, [])
        self.assertIn("cache-latest-evo-v4.38.0-rc2", res_not_ready["skipped"].get("*", ""))

        res_ready = io.tick(args(base_branch="evolution"), EvoGh(True), opener=opener, sleep=lambda s: None, now=NOW)
        self.assertEqual(res_ready["opened"], ["alpha"])
        self.assertEqual(opened_calls, [("alpha", "evolution", "v4.38.0-rc2")])

    def test_conflicting_first_parts_are_healed_and_gaps_spaced_apart(self):
        base_all = "import Tengoku.Seed\nimport Tengoku.EquationalTheories\nimport Tengoku.Fagin\nimport Tengoku.Qrcp\nimport Tengoku.CharSet\n"

        class HealGh(FakeGh):
            def __init__(self):
                super().__init__(
                    prs=rows(
                        (101, "OPEN", "intake/v4.38.0-rc2/alpha-100000001-part-001", "intake: alpha part 1 of 1"),
                        (102, "OPEN", "intake/v4.38.0-rc2/beta-100000002-part-001", "intake: beta part 1 of 1"),
                        (103, "MERGED", "intake/v4.38.0-rc2/giant-100000003-part-001", "intake: giant part 1 of 2"),
                    ),
                    runs=[
                        {
                            "databaseId": 100000003,
                            "displayTitle": "bump-sharded giant [evolution/v4.38.0-rc2]",
                            "conclusion": "success",
                            "headBranch": "main",
                            "createdAt": (NOW - timedelta(hours=2)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                        },
                        {
                            "databaseId": 100000004,
                            "displayTitle": "bump gamma [evolution/v4.38.0-rc2]",
                            "conclusion": "success",
                            "headBranch": "main",
                            "createdAt": (NOW - timedelta(hours=1)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                        },
                        {
                            "databaseId": 100000005,
                            "displayTitle": "bump delta [evolution/v4.38.0-rc2]",
                            "conclusion": "success",
                            "headBranch": "main",
                            "createdAt": (NOW - timedelta(minutes=30)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                        },
                    ],
                )
                self.heals = []

            def evolution_bump_id(self):
                return "v4.38.0-rc2"

            def evolution_cache_ready(self, evo_id: str) -> bool:
                return True

            def open_pr_states(self):
                return [
                    {
                        "number": 101,
                        "headRefName": "intake/v4.38.0-rc2/alpha-100000001-part-001",
                        "headRefOid": "a" * 40,
                        "mergeable": "CONFLICTING",
                        "mergeStateStatus": "DIRTY",
                        "autoMergeRequest": None,
                        "labels": [],
                    },
                    {
                        "number": 102,
                        "headRefName": "intake/v4.38.0-rc2/beta-100000002-part-001",
                        "headRefOid": "b" * 40,
                        "mergeable": "CONFLICTING",
                        "mergeStateStatus": "DIRTY",
                        "autoMergeRequest": None,
                        "labels": [],
                    },
                ]

            def base_all_lean_state(self):
                return {"base_sha": "c" * 40, "base_tree_sha": "d" * 40, "all_text": base_all}

            def heal_all_lean_conflict(self, **kw):
                self.heals.append((kw["pr_number"], kw["key"], kw["gap"], kw["auto_merge"]))
                return "e" * 40

        gh = HealGh()
        opened_acts = []

        def opener(target, key, act, auto_merge, auto_first=False, base_branch="main", evo_tag=None):
            opened_acts.append((key, act))
            return subprocess.CompletedProcess([], 0, stdout="https://x/pull/200", stderr="")

        res = io.tick(args(base_branch="evolution", auto_merge=True, auto_merge_first=True), gh, opener=opener, sleep=lambda s: None, now=NOW)
        self.assertEqual([h[1] for h in gh.heals], ["alpha", "beta"])
        # 5 imports -> max 3 non-adjacent gaps (0, 2, 4): alpha + beta take 2 gaps, gamma takes the 3rd, delta is deferred, while extend PR giant part 2 still opens!
        self.assertEqual(res["opened"], ["giant", "gamma"])
        self.assertIn("non-adjacent gap", res["skipped"].get("delta", ""))
        all_gaps = [h[2] for h in gh.heals] + [act["gap"] for k, act in opened_acts if k == "gamma"]
        self.assertEqual(len(all_gaps), 3)
        for i, g1 in enumerate(all_gaps):
            for g2 in all_gaps[i + 1 :]:
                self.assertGreaterEqual(abs(g1 - g2), 2)


if __name__ == "__main__":
    unittest.main()
