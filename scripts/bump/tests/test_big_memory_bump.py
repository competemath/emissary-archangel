"""Modules too big for a runner's RAM, in the bump (flt-anthropic, 5 Nov 2026: 86 modules, the top of the proof, were left out of its setup because the P2M.Sol proofs they import
needed more than 14 GB; the bump rebuilds the library on the tree's Mathlib and judges it in one Lean process, on the same 16 GB runners).

  1. gate2_guard counts swap when the job added it: the limit is a share of RAM + swap, and a process's own footprint is RssAnon + VmSwap (falling back to VmRSS if RssAnon is missing). Checked on a grid of machines and on the real
     /proc of the machine the test runs on (Linux; skipped elsewhere), and with broken versions that must be caught.
  2. only_modules (plan_shards.restrict_wanted): judge the named modules only. Checked on the REAL module names of every library set up so far (scripts/fixtures/real-module-lists.json,
     110 libraries, 14,913 modules) with import graphs laid over them, through the real planner: the targets of the plan are exactly the named modules that have entries, every shard builds
     the closure of its targets, a name the library does not have stops the run.
  3. the workflows carry the knobs through (swap_gb, build_timeout_min, only_modules) and validate them before they reach a shell.
"""

import json
import os
import random
import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import gate2_guard as gg  # noqa: E402
import plan_shards as ps  # noqa: E402

ROOT = Path(__file__).resolve().parents[3]
WORKFLOWS = ROOT / ".github" / "workflows"
REAL = json.loads((ROOT / "scripts" / "fixtures" / "real-module-lists.json").read_text())


def meminfo(mem_kb: int, swap_kb: int) -> str:
    return "\n".join([f"MemTotal:       {mem_kb} kB", f"MemFree:        {mem_kb // 3} kB", f"MemAvailable:   {mem_kb // 2} kB", "Buffers:          123456 kB", f"SwapCached:            0 kB",
                      f"SwapTotal:      {swap_kb} kB", f"SwapFree:       {swap_kb} kB", "Dirty:               456 kB", ""])


class GuardCountsSwap(unittest.TestCase):
    GB = 1024 * 1024

    def test_limit_grid(self):
        n = 0
        for mem_gb in (2, 4, 7, 8, 16, 32, 64):
            for swap_gb in (0, 1, 4, 16, 48, 100):
                for share in (0.1, 0.5, 0.8, 0.92, 1.0):
                    text = meminfo(mem_gb * self.GB, swap_gb * self.GB)
                    plain = gg.limit_from_meminfo(text, share, False)
                    counted = gg.limit_from_meminfo(text, share, True)
                    self.assertEqual(plain, int(mem_gb * self.GB * share))
                    self.assertEqual(counted, int((mem_gb + swap_gb) * self.GB * share))
                    self.assertGreaterEqual(counted, plain)
                    n += 1
        self.assertGreaterEqual(n, 200)

    def test_default_is_unchanged(self):
        # without count_swap nothing changes, whatever the swap: the 4 GB a hosted runner has by default must not raise the limit
        self.assertEqual(gg.limit_from_meminfo(meminfo(16 * self.GB, 4 * self.GB)), int(16 * self.GB * gg.RUNNER_SHARE))
        self.assertEqual(gg.mem_limit_kb.__defaults__, (gg.RUNNER_SHARE, False))

    def test_no_memtotal(self):
        self.assertIsNone(gg.limit_from_meminfo("SwapTotal: 100 kB\n", 0.8, True))
        self.assertIsNone(gg.limit_from_meminfo("", 0.8, False))

    def test_footprint_from_status(self):
        for anon in (0, 1, 123456, 15 * self.GB):
            for swap in (0, 1, 98765, 40 * self.GB):
                rss = anon + 7 * self.GB
                text = f"Name:\tlean\nVmPeak:\t{rss + swap + 5} kB\nVmRSS:\t{rss} kB\nRssAnon:\t{anon} kB\nRssFile:\t{7 * self.GB} kB\nVmSwap:\t{swap} kB\nThreads:\t4\n"
                self.assertEqual(gg.footprint_from_status(text), anon + swap)
                self.assertEqual(gg.footprint_from_status(text, count_swap=False), anon)
        self.assertEqual(gg.footprint_from_status("VmRSS:\t100 kB\nVmSwap:\t900 kB\n"), 1000)
        self.assertEqual(gg.footprint_from_status("Name:\tx\nThreads:\t1\n"), 0)

    def test_a_process_that_maps_the_library_is_not_charged_for_it(self):
        # flt-anthropic and grh-compact workers map ~7-8 GB of .olean files (RssFile) with 0.5-2.75 GB of private RssAnon;
        # VmRSS hits 7.1-9.8 GB while own memory stays well under a 10 GB limit.
        text = "Name:\tlean\nVmRSS:\t9800000 kB\nRssAnon:\t2750000 kB\nRssFile:\t7050000 kB\nVmSwap:\t0 kB\n"
        self.assertEqual(gg.footprint_from_status(text), 2750000)
        self.assertLess(gg.footprint_from_status(text), 10 * 1024 * 1024)

    @unittest.skipUnless(Path("/proc/self/status").exists() and Path("/proc/meminfo").exists(), "needs a Linux /proc")
    def test_real_proc(self):
        real = Path("/proc/self/status").read_text()
        anon = re.search(r"^RssAnon:\s+(\d+) kB", real, re.M)
        rss = re.search(r"^VmRSS:\s+(\d+) kB", real, re.M)
        swap = re.search(r"^VmSwap:\s+(\d+) kB", real, re.M)
        want_rss = int(anon.group(1)) if anon else (int(rss.group(1)) if rss else 0)
        want_swap = int(swap.group(1)) if swap else 0
        want = want_rss + want_swap
        self.assertEqual(gg.footprint_from_status(real), want)
        self.assertEqual(gg.footprint_from_status(real, count_swap=False), want_rss)
        self.assertGreater(want, 0)
        info = Path("/proc/meminfo").read_text()
        mem = int(re.search(r"^MemTotal:\s+(\d+) kB", info, re.M).group(1))
        swap = int(re.search(r"^SwapTotal:\s+(\d+) kB", info, re.M).group(1))
        self.assertEqual(gg.limit_from_meminfo(info, 0.8, False), int(mem * 0.8))
        self.assertEqual(gg.limit_from_meminfo(info, 0.8, True), int((mem + swap) * 0.8))
        self.assertEqual(gg.mem_limit_kb(0.8, True), int((mem + swap) * 0.8))
        # the process group of a real child: counting swap never reports less than not counting it
        import subprocess
        p = subprocess.Popen([sys.executable, "-c", "import time; x = bytearray(30_000_000); time.sleep(3)"], start_new_session=True)
        try:
            time.sleep(0.5)
            self.assertGreaterEqual(gg.rss_kb(p.pid, True), gg.rss_kb(p.pid, False))
            self.assertGreater(gg.rss_kb(p.pid, False), 20_000)
        finally:
            p.kill()
            p.wait()

    def test_guard_kills_on_the_footprint_when_asked(self):
        # run_guarded takes count_swap and passes it to the reading; a child under the limit ends on its own either way
        log = Path(tempfile.mkdtemp()) / "g.log"
        for count_swap in (False, True):
            r = gg.run_guarded([sys.executable, "-c", "print(1)"], ".", dict(os.environ), log, 20, 10**9, poll_s=0.05, count_swap=count_swap)
            self.assertEqual(r.kind, "ok")

    def test_broken_versions_are_caught(self):
        def broken_always(meminfo_text, share=0.8, count_swap=False):
            return gg.limit_from_meminfo(meminfo_text, share, True)

        def broken_never(meminfo_text, share=0.8, count_swap=False):
            return gg.limit_from_meminfo(meminfo_text, share, False)

        def broken_status(text):
            return sum(int(m.group(1)) for m in re.finditer(r"^VmRSS:\s+(\d+) kB", text, re.M))

        text = meminfo(16 * self.GB, 48 * self.GB)
        self.assertNotEqual(broken_always(text, 0.8, False), gg.limit_from_meminfo(text, 0.8, False))
        self.assertNotEqual(broken_never(text, 0.8, True), gg.limit_from_meminfo(text, 0.8, True))
        status = "VmRSS:\t100 kB\nRssAnon:\t40 kB\nVmSwap:\t900 kB\n"
        self.assertNotEqual(broken_status(status), gg.footprint_from_status(status))
        broken_rss_plus_swap = lambda s: sum(int(m.group(1)) for m in re.finditer(r"^(?:VmRSS|VmSwap):\s+(\d+)", s, re.M))
        self.assertNotEqual(broken_rss_plus_swap(status), gg.footprint_from_status(status))

    def test_the_driver_and_the_shard_pass_it_on(self):
        drv = (HERE / "gate2_driver.py").read_text()
        self.assertIn('ap.add_argument("--count-swap", action="store_true"', drv)
        self.assertIn("mem_limit_kb(a.rss_share, a.count_swap)", drv)
        self.assertIn("count_swap=a.count_swap", drv)
        shard = (WORKFLOWS / "bump-shard.yml").read_text()
        self.assertIn('$([ "$SWAP_GB" != 0 ] && echo --count-swap)', shard)


def real_graph(rng: random.Random, mods: list[str]):
    """Real module names with a random import graph over them: each module imports up to 3 earlier ones (a DAG), and has a size."""
    order = sorted(mods)
    rng.shuffle(order)
    imp = {m: [] for m in order}
    for i, m in enumerate(order):
        if i:
            imp[m] = sorted({order[rng.randrange(max(0, i - 40), i)] for _ in range(rng.randint(0, 3))})
    weight = {m: rng.randint(20, 3000) for m in order}
    return imp, weight


def closure(imp: dict[str, list[str]], ms) -> set[str]:
    out, stack = set(), list(ms)
    while stack:
        m = stack.pop()
        if m in out:
            continue
        out.add(m)
        stack.extend(imp[m])
    return out


class OnlyModules(unittest.TestCase):
    def test_restrict_wanted_on_real_names(self):
        rng = random.Random(20261105)
        cases = 0
        for lib, mods in REAL.items():
            mods = sorted(set(mods))
            if len(mods) < 3:
                continue
            modset = set(mods)
            for _ in range(8):
                wanted = {m for m in mods if rng.random() < rng.choice((0.1, 0.5, 0.9, 1.0))}
                only = set(rng.sample(mods, rng.randint(1, min(len(mods), 40))))
                cases += 1
                expect = wanted & only
                if expect:
                    got = ps.restrict_wanted(wanted, only, modset)
                    self.assertEqual(got, expect, lib)
                    self.assertLessEqual(got, only)
                    self.assertLessEqual(got, wanted)
                else:
                    with self.assertRaises(ValueError, msg=lib):
                        ps.restrict_wanted(wanted, only, modset)
                # nothing named: nothing changes (and the result is a copy)
                same = ps.restrict_wanted(wanted, set(), modset)
                self.assertEqual(same, wanted)
                self.assertIsNot(same, wanted)
                # a name the library does not have stops the run, whatever else is named
                with self.assertRaises(ValueError) as cm:
                    ps.restrict_wanted(wanted, only | {lib + ".NoSuchModule"}, modset)
                self.assertIn("does not have", str(cm.exception))
                self.assertIn(lib + ".NoSuchModule", str(cm.exception))
        self.assertGreaterEqual(cases, 800)

    def test_the_real_planner_judges_exactly_the_named_modules(self):
        rng = random.Random(7)
        planned = 0
        for lib, mods in REAL.items():
            mods = sorted(set(mods))
            if len(mods) < 12:
                continue
            imp, weight = real_graph(rng, mods)
            wanted = {m for m in mods if rng.random() < 0.8}
            only = set(rng.sample(sorted(wanted), rng.randint(1, min(len(wanted), 30))))
            restricted = ps.restrict_wanted(wanted, only, set(imp))
            for k in (1, 3, 8):
                plan = ps.plan(imp, weight, k, wanted=restricted)
                targets = [t for s in plan["shards"] for t in s["targets"]]
                self.assertEqual(sorted(targets), sorted(restricted), f"{lib} k={k}: every named module is judged once, and nothing else")
                for s in plan["shards"]:
                    self.assertEqual(set(s["build"]), closure(imp, s["targets"]), f"{lib} k={k}: a shard builds exactly the closure of its targets, no module more")
                full = ps.plan(imp, weight, k, wanted=wanted)
                self.assertLessEqual(sum(len(s["build"]) for s in plan["shards"]), sum(len(s["build"]) for s in full["shards"]) + len(mods), f"{lib} k={k}")
                planned += 1
        self.assertGreaterEqual(planned, 200)

    def test_broken_versions_are_caught(self):
        mods = {"A", "B", "C"}
        # a version that ignores the named modules, one that drops the unknown-name error, and one that lets an empty result through
        def ignores(wanted, only, modules):
            return set(wanted)

        def no_error(wanted, only, modules):
            return wanted & only if only else set(wanted)

        self.assertNotEqual(ignores({"A", "B"}, {"A"}, mods), ps.restrict_wanted({"A", "B"}, {"A"}, mods))
        self.assertEqual(no_error({"A"}, {"Z"}, mods), set())  # the broken one says nothing where the real one stops
        with self.assertRaises(ValueError):
            ps.restrict_wanted({"A"}, {"Z"}, mods)
        with self.assertRaises(ValueError):
            ps.restrict_wanted({"A"}, {"B"}, mods)


def knob_problems(sharded: str, shard: str) -> list[str]:
    """What is wrong with the way the two workflows carry swap_gb, build_timeout_min and only_modules (empty: nothing)."""
    bad = []
    need = [
        (sharded, r'heavy: \{ description: "[^"]*", default: "" \}', "bump-sharded heavy input (swap_gb, build_timeout_min, only_modules in one: GitHub allows 25 inputs), default empty"),
        (shard, r'swap_gb: \{ type: string, default: "0"', "bump-shard swap_gb input, default 0"),
        (shard, r'build_timeout_min: \{ type: string, default: "90"', "bump-shard build_timeout_min input, default 90"),
        (sharded, re.escape("swap_gb: ${{ needs.plan.outputs.swap_gb }}"), "swap_gb handed to the shards from the checked heavy settings"),
        (sharded, re.escape("build_timeout_min: ${{ needs.plan.outputs.build_timeout_min }}"), "build_timeout_min handed to the shards from the checked heavy settings"),
        (sharded, re.escape('ONLY_MODULES: "${{ steps.heavy.outputs.only_modules }}"'), "only_modules reaches the plan through the checked heavy step"),
        (sharded, re.escape('out=$(python3 scripts/bump/plan_inputs.py heavy "$HEAVY") || { echo "$out"; exit 1; }'), "the heavy settings are parsed and checked by plan_inputs.py before anything uses them, and an error is shown, not written to $GITHUB_OUTPUT"),
        (sharded, re.escape("ps.restrict_wanted(wanted, only, set(imp))"), "the plan restricts the wanted set"),
        (shard, re.escape('--timeout "$BUILD_TIMEOUT_MIN"'), "tolerant_build gets the timeout"),
        (shard, re.escape('node scripts/fetch-exports.mjs "$KEY" --modules ../targets.txt'), "the early fetch reads targets.txt from the workspace root (the copy into emissary/ comes with the build step, after it)"),
        (shard, r"- name: This shard's modules[\s\S]*- name: The old exports of this shard's targets[\s\S]*- name: elan[\s\S]*- name: The library at its pinned commit[\s\S]*- name: Build this shard's modules", "the old exports are fetched before the library is built (a failed download must cost minutes, not the shard)"),
        (shard, re.escape('run: sh emissary/scripts/add-swap.sh "$SWAP_GB" 40'), "the swap is added by add-swap.sh, sized from the free space"),
        (shard, re.escape('$([ "$SWAP_GB" != 0 ] && echo --count-swap)'), "Gate 2 counts swap when swap was added"),
        (shard, r'BUILD_TIMEOUT_MIN" =~ \^\[1-9\]\[0-9\]\{0,2\}\$ \]\] && \[ "\$BUILD_TIMEOUT_MIN" -le 170 \]', "build_timeout_min is checked: 1-170 (the job has 345 minutes)"),
        (sharded, re.escape("python3 scripts/bump/plan_inputs.py ../plan/inputs.json"), "the plan records what the shards are built with through plan_inputs.py"),
        (sharded, re.escape('--plan-new plan-new --unrecorded "$UNRECORDED"'), "a fill checks every earlier run's plan and settings (fill_from.py same_plan)"),
        ((HERE / "fill_from.py").read_text(), re.escape("(mathlib, toolchain, imports, tengoku_ref, swap_gb, build_timeout_min) than this run"), "a rejected fill names every setting the record holds"),
        (sharded, re.escape("ps.parse_only(os.environ.get(\"ONLY_MODULES\", \"\"))"), "only_modules is parsed strictly (a list with no name is an error)"),
        (shard, r'SWAP_GB" =~ \^\(0\|\[1-9\]\[0-9\]\{0,2\}\)\$', "swap_gb is checked: a number of GB"),
    ]
    for text, pattern, what in need:
        if not re.search(pattern, text):
            bad.append(what)
    if "ps.restrict_wanted" in sharded and 'k = int(os.environ["SHARDS"] or 0)' in sharded and sharded.index("ps.restrict_wanted") > sharded.index('k = int(os.environ["SHARDS"] or 0)'):
        bad.append("the plan is cut before the wanted set is restricted")
    if "    steps:\n" in shard:
        steps = shard.split("    steps:\n", 1)[1]
        marks = [steps.find(x) for x in ("The memory knobs are numbers", "- name: Free disk", "This shard's modules, and only the exports", "Swap (swap_gb)", "The library at its pinned commit")]
        if -1 in marks or marks != sorted(marks):
            bad.append("the steps are not in the order: knobs checked, disk freed, scripts checked out, swap added, library built")
        swap_body = steps.split("Swap (swap_gb)", 1)[1].split("      - ", 1)[0] if "Swap (swap_gb)" in steps else ""
        if "${{" in swap_body.split("run: |", 1)[-1]:
            bad.append("a ${{ }} expression sits inside the swap step's shell")
    return bad


class WorkflowsCarryTheKnobs(unittest.TestCase):
    def setUp(self):
        self.sharded = (WORKFLOWS / "bump-sharded.yml").read_text()
        self.shard = (WORKFLOWS / "bump-shard.yml").read_text()

    def test_the_real_workflows_carry_the_knobs(self):
        self.assertEqual(knob_problems(self.sharded, self.shard), [])

    def test_broken_workflows_are_caught(self):
        s, h = self.sharded, self.shard
        mutants = {
            "no swap_gb in the sharded workflow": (s.replace("swap_gb: ${{ needs.plan.outputs.swap_gb }}", ""), h),
            "the heavy settings are not checked": (s.replace('out=$(python3 scripts/bump/plan_inputs.py heavy "$HEAVY") || { echo "$out"; exit 1; }', 'out="$HEAVY"'), h),
            "an error goes into $GITHUB_OUTPUT": (s.replace('|| { echo "$out"; exit 1; }', '>> "$GITHUB_OUTPUT"'), h),
            "no timeout for tolerant_build": (s, h.replace(' --timeout "$BUILD_TIMEOUT_MIN"', "")),
            "Gate 2 never counts swap": (s, h.replace('$([ "$SWAP_GB" != 0 ] && echo --count-swap)', "")),
            "the timeout is not checked": (s, h.replace('-le 170', "-le 99999")),
            "the timeout cap is the whole job again": (s, h.replace('-le 170', "-le 340")),
            "the swap size is not checked": (s, h.replace("^(0|[1-9][0-9]{0,2})$", "^[0-9]+$")),
            "only_modules is not applied": (s.replace("ps.restrict_wanted(wanted, only, set(imp))", "wanted"), h),
            "the plan is cut before the restriction": (s.replace('          try:  # ONLY THESE', '          k = int(os.environ["SHARDS"] or 0)\n          try:  # ONLY THESE', 1), h),
            "the swap comes before the disk is freed": (s, h.replace("- name: Free disk", "- name: Swap (swap_gb), for modules that do not fit in a runner's RAM\n        if: inputs.swap_gb != '0'\n        run: true\n      - name: Free disk", 1)),
            "the swap comes before the scripts are checked out": (s, h.replace("      - uses: actions/download-artifact", "      - name: Swap (swap_gb), for modules that do not fit in a runner's RAM\n        run: true\n      - uses: actions/download-artifact", 1)),
            "an expression inside the swap shell": (s, h.replace('add-swap.sh "$SWAP_GB" 40', 'add-swap.sh "${{ inputs.swap_gb }}" 40')),
            "the old exports are fetched after the build again": (s, h.replace(h[h.index("      - name: The old exports of this shard's targets"):h.index("      - name: elan\n")], "").replace("      - name: What the passed theorems are made of\n", "      - name: The old exports of this shard's targets\n        run: node scripts/fetch-exports.mjs \"$KEY\" --modules targets.txt\n      - name: What the passed theorems are made of\n", 1)),
            "a fixed swap file instead of add-swap.sh": (s, h.replace('run: sh emissary/scripts/add-swap.sh "$SWAP_GB" 40', 'run: sudo fallocate -l "${SWAP_GB}G" /swapfile')),
        }
        for name, (ms, mh) in mutants.items():
            self.assertNotEqual((ms, mh), (s, h), name + ": the mutation did not apply")
            self.assertTrue(knob_problems(ms, mh), f"not caught: {name}")


import time  # noqa: E402  (used by the real-proc test)

class FetchExportsRetries(unittest.TestCase):
    def test_a_504_is_retried_for_minutes_and_a_part_is_appended_only_when_complete(self):
        src = (ROOT / "scripts" / "fetch-exports.mjs").read_text()
        m = re.search(r"curl -fL --retry (\d+) --retry-delay (\d+) --progress-bar -o \"\$2\" \"\$1\"", src)
        self.assertIsNotNone(m, "curl needs --retry N --retry-delay S and -o PART: each part into its own file")
        self.assertGreaterEqual(int(m.group(1)) * int(m.group(2)), 90, "the retries must span at least a minute and a half (3 retries over 7 seconds lost a 3-hour shard)")
        self.assertNotIn("--retry-all-errors", src, "curl already retries 408, 429 and 5xx; --retry-all-errors would also retry a 404 for two minutes")
        self.assertIn('cat "$1" >> "$2"', src)
        self.assertLess(src.index('-o "$2" "$1"'), src.index('cat "$1" >> "$2"'))

    @unittest.skipUnless(shutil.which("node") and shutil.which("tar") and shutil.which("zstd"), "needs node, tar and zstd")
    def test_the_real_script_with_a_fake_curl(self):
        # a two-part archive; curl is a recorder that honours -o. A failing second part must leave nothing of it in the archive and fail the script; a good run unpacks the files.
        import hashlib
        import subprocess

        tmp = Path(tempfile.mkdtemp())
        exports = tmp / "exports" / "k"
        exports.mkdir(parents=True)
        stage = tmp / "stage"
        stage.mkdir()
        (stage / "Lib.A.ndjson").write_text("a\n" * 2000)
        (stage / "Lib.A.names.json").write_text("[]")
        archive = tmp / "k.tar.zst"
        subprocess.run(["tar", "--zstd", "-cf", str(archive), "-C", str(stage), "."], check=True)
        blob = archive.read_bytes()
        half = len(blob) // 2
        (tmp / "p1").write_bytes(blob[:half])
        (tmp / "p2").write_bytes(blob[half:])
        rec = {"archive": {"sha256": hashlib.sha256(blob).hexdigest(), "asset": "k.tar.zst", "bytes": len(blob), "files": 2, "url": "http://x/whole",
                           "parts": [{"url": "http://x/p1"}, {"url": "http://x/p2"}]}}
        (exports / "setup.ci.json").write_text(json.dumps(rec))
        (tmp / "mods.txt").write_text("Lib.A\n")
        bindir = tmp / "bin"
        bindir.mkdir()
        curl = bindir / "curl"
        curl.write_text('#!/bin/sh\nurl=; out=\nwhile [ $# -gt 0 ]; do case "$1" in -o) out=$2; shift;; http*) url=$1;; esac; shift; done\n'
                        'echo "$url" >> "$CURL_LOG"\n'
                        'case "$url" in\n  */p1) cp "$P1" "$out";;\n  */p2) if [ -n "$FAIL_P2" ]; then head -c 1000 "$P2" > "$out"; exit 22; fi; cp "$P2" "$out";;\nesac\n')
        curl.chmod(0o755)
        env = {**os.environ, "PATH": f"{bindir}:{os.environ['PATH']}", "GATE2_EXPORTS_DIR": str(tmp / "exports"), "CURL_LOG": str(tmp / "log"), "P1": str(tmp / "p1"), "P2": str(tmp / "p2")}
        script = str(ROOT / "scripts" / "fetch-exports.mjs")
        bad = subprocess.run(["node", script, "k", "--modules", str(tmp / "mods.txt")], env={**env, "FAIL_P2": "1"}, capture_output=True, text=True)
        self.assertNotEqual(bad.returncode, 0, "a part that cannot be downloaded must fail the script")
        self.assertFalse((exports / "Lib.A.ndjson").exists())
        good = subprocess.run(["node", script, "k", "--modules", str(tmp / "mods.txt")], env=env, capture_output=True, text=True)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        self.assertEqual((exports / "Lib.A.ndjson").read_text(), "a\n" * 2000)
        self.assertEqual(list((tmp / "log").read_text().split()).count("http://x/p1"), 2)


class FetchExportsStaleRecord(unittest.TestCase):
    """flt-anthropic, 6 Nov 2026: a pilot started at 11:56; at ~15:00 a setup round republished the library's archive (same asset, new bytes, new sha256) and the record on main; every shard of the pilot that started
    afterwards failed in 1-2 minutes with "the download's sha256 is c335..., the record says bcbf..." (its checkout held the old record). The current record is read first."""

    def setup_case(self, record_url_works=True, fresh_same=False, fresh_commit="c1", midway=False):
        import hashlib
        import subprocess

        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(lambda: shutil.rmtree(tmp, ignore_errors=True))
        exports = tmp / "exports" / "k"
        exports.mkdir(parents=True)
        stage = tmp / "stage"
        stage.mkdir()
        (stage / "Lib.A.ndjson").write_text("new\n" * 500)
        (stage / "Lib.A.names.json").write_text("[]")
        archive = tmp / "k.tar.zst"
        subprocess.run(["tar", "--zstd", "-cf", str(archive), "-C", str(stage), "."], check=True)
        blob = archive.read_bytes()
        new_sha = hashlib.sha256(blob).hexdigest()
        old = {"commit": "c1", "archive": {"sha256": "0" * 64, "asset": "k.tar.zst", "bytes": len(blob), "files": 2, "url": "http://x/asset"}}
        fresh = {"commit": fresh_commit, "archive": {"sha256": new_sha, "asset": "k.tar.zst", "bytes": len(blob), "files": 2, "url": "http://x/asset"}}
        (exports / "setup.ci.json").write_text(json.dumps(fresh if fresh_same else old))
        (tmp / "fresh.json").write_text(json.dumps(fresh))
        (tmp / "stale.json").write_text(json.dumps(old))
        (tmp / "asset").write_bytes(blob)
        (tmp / "mods.txt").write_text("Lib.A\n")
        bindir = tmp / "bin"
        bindir.mkdir()
        curl = bindir / "curl"
        curl.write_text('#!/bin/sh\nall="$*"; url=; out=\nwhile [ $# -gt 0 ]; do case "$1" in -o) out=$2; shift;; http*) url=$1;; esac; shift; done\n'
                        'echo "$all" >> "$CURL_LOG"\n'
                        # MIDWAY: the record still names the stale archive until the archive has been downloaded once (the republish happens during the run)
                        'case "$url" in\n  */setup.ci.json) if [ -n "$NO_RECORD" ]; then exit 22; fi; if [ -n "$MIDWAY" ] && [ ! -f "$FLAG" ]; then cat "$STALE"; else cat "$FRESH"; fi;;\n'
                        '  */asset) touch "$FLAG"; cp "$ASSET" "$out";;\nesac\n')
        curl.chmod(0o755)
        env = {**os.environ, "PATH": f"{bindir}:{os.environ['PATH']}", "GATE2_EXPORTS_DIR": str(tmp / "exports"), "CURL_LOG": str(tmp / "log"), "FRESH": str(tmp / "fresh.json"), "STALE": str(tmp / "stale.json"), "FLAG": str(tmp / "flag"), "ASSET": str(tmp / "asset"),
               "GITHUB_REPOSITORY": "o/r"}
        if midway:
            env["MIDWAY"] = "1"
        if not record_url_works:
            env["NO_RECORD"] = "1"
        return tmp, exports, env

    @unittest.skipUnless(shutil.which("node") and shutil.which("tar") and shutil.which("zstd"), "needs node, tar and zstd")
    def test_the_current_record_is_used_when_the_archive_was_republished(self):
        import subprocess

        tmp, exports, env = self.setup_case()
        script = str(ROOT / "scripts" / "fetch-exports.mjs")
        p = subprocess.run(["node", script, "k", "--modules", str(tmp / "mods.txt")], env=env, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("the archive was republished; using the current one", p.stdout)
        self.assertEqual((exports / "Lib.A.ndjson").read_text(), "new\n" * 500)
        self.assertIn("raw.githubusercontent.com/o/r/main/data/exports/k/setup.ci.json", (tmp / "log").read_text())

    @unittest.skipUnless(shutil.which("node") and shutil.which("tar") and shutil.which("zstd"), "needs node, tar and zstd")
    def test_an_unreachable_record_falls_back_to_the_checkouts_and_the_mismatch_says_what_may_have_happened(self):
        import subprocess

        tmp, exports, env = self.setup_case(record_url_works=False)
        p = subprocess.run(["node", str(ROOT / "scripts" / "fetch-exports.mjs"), "k", "--modules", str(tmp / "mods.txt")], env=env, capture_output=True, text=True)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("may have been republished", p.stderr)
        self.assertFalse((exports / "Lib.A.ndjson").exists())

    @unittest.skipUnless(shutil.which("node") and shutil.which("tar") and shutil.which("zstd"), "needs node, tar and zstd")
    def test_names_only_modules_get_their_names_and_not_their_exports(self):
        import hashlib
        import subprocess

        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(lambda: shutil.rmtree(tmp, ignore_errors=True))
        exports = tmp / "exports" / "k"
        exports.mkdir(parents=True)
        stage = tmp / "stage"
        stage.mkdir()
        for m in ("Lib.A", "Lib.B", "Lib.C"):
            (stage / f"{m}.ndjson").write_text("x\n")
            (stage / f"{m}.names.json").write_text('{"names": []}')
        archive = tmp / "k.tar.zst"
        subprocess.run(["tar", "--zstd", "-cf", str(archive), "-C", str(stage), "."], check=True)
        blob = archive.read_bytes()
        rec = {"commit": "c1", "archive": {"sha256": hashlib.sha256(blob).hexdigest(), "asset": "k.tar.zst", "bytes": len(blob), "files": 6, "url": "http://x/asset"}}
        (exports / "setup.ci.json").write_text(json.dumps(rec))
        (tmp / "asset").write_bytes(blob)
        (tmp / "targets.txt").write_text("Lib.A\n")
        (tmp / "build.txt").write_text("Lib.A\nLib.B\n")
        bindir = tmp / "bin"
        bindir.mkdir()
        (bindir / "curl").write_text('#!/bin/sh\nout=\nwhile [ $# -gt 0 ]; do case "$1" in -o) out=$2; shift;; esac; shift; done\n[ -n "$out" ] && cp "$ASSET" "$out"; exit 0\n')
        (bindir / "curl").chmod(0o755)
        env = {**os.environ, "PATH": f"{bindir}:{os.environ['PATH']}", "GATE2_EXPORTS_DIR": str(tmp / "exports"), "ASSET": str(tmp / "asset")}
        env.pop("GITHUB_REPOSITORY", None)
        env.pop("EMISSARY_RECORD_URL", None)
        p = subprocess.run(["node", str(ROOT / "scripts" / "fetch-exports.mjs"), "k", "--modules", str(tmp / "targets.txt"), "--names", str(tmp / "build.txt")], env=env, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        got = sorted(f.name for f in exports.iterdir() if f.name != "setup.ci.json")
        self.assertEqual(got, ["Lib.A.names.json", "Lib.A.ndjson", "Lib.B.names.json"])  # B: names only; C: nothing

    def test_the_shard_fetches_the_names_of_its_build(self):
        text = (ROOT / ".github" / "workflows" / "bump-shard.yml").read_text()
        self.assertIn('node scripts/fetch-exports.mjs "$KEY" --modules ../targets.txt --names ../build.txt', text)
        self.assertIn('for m in (p["build"] if len(p["build"]) <= 5000 else []):', text)

    @unittest.skipUnless(shutil.which("node") and shutil.which("tar") and shutil.which("zstd"), "needs node, tar and zstd")
    def test_a_record_for_another_library_commit_is_not_used(self):
        import subprocess

        tmp, exports, env = self.setup_case(fresh_commit="c2")
        p = subprocess.run(["node", str(ROOT / "scripts" / "fetch-exports.mjs"), "k", "--modules", str(tmp / "mods.txt")], env=env, capture_output=True, text=True)
        self.assertNotEqual(p.returncode, 0)  # the stale archive is gone and the other commit's exports are not taken in its place
        self.assertIn("not used", p.stdout)
        self.assertFalse((exports / "Lib.A.ndjson").exists())

    @unittest.skipUnless(shutil.which("node") and shutil.which("tar") and shutil.which("zstd"), "needs node, tar and zstd")
    def test_an_archive_republished_after_the_record_was_read_is_downloaded_again(self):
        import subprocess

        tmp, exports, env = self.setup_case(midway=True)
        p = subprocess.run(["node", str(ROOT / "scripts" / "fetch-exports.mjs"), "k", "--modules", str(tmp / "mods.txt")], env=env, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertEqual((exports / "Lib.A.ndjson").read_text(), "new\n" * 500)
        log = (tmp / "log").read_text().splitlines()
        self.assertEqual(sum("/asset" in ln for ln in log), 2)  # downloaded twice: the first one did not match the record, which had changed

    @unittest.skipUnless(shutil.which("node") and shutil.which("tar") and shutil.which("zstd"), "needs node, tar and zstd")
    def test_the_record_lookup_retries_like_the_download(self):
        import subprocess

        tmp, exports, env = self.setup_case()
        subprocess.run(["node", str(ROOT / "scripts" / "fetch-exports.mjs"), "k", "--modules", str(tmp / "mods.txt")], env=env, capture_output=True, text=True)
        lookup = [ln for ln in (tmp / "log").read_text().splitlines() if "setup.ci.json" in ln]
        self.assertTrue(lookup and all("--retry 8" in ln and "--retry-delay 15" in ln for ln in lookup), lookup)

    @unittest.skipUnless(shutil.which("node") and shutil.which("tar") and shutil.which("zstd"), "needs node, tar and zstd")
    def test_a_record_that_is_already_current_changes_nothing_and_no_repository_means_no_lookup(self):
        import subprocess

        tmp, exports, env = self.setup_case(fresh_same=True)
        script = str(ROOT / "scripts" / "fetch-exports.mjs")
        p = subprocess.run(["node", script, "k", "--modules", str(tmp / "mods.txt")], env=env, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertNotIn("republished", p.stdout)
        tmp2, exports2, env2 = self.setup_case(fresh_same=True)
        env2.pop("GITHUB_REPOSITORY")
        p = subprocess.run(["node", script, "k", "--modules", str(tmp2 / "mods.txt")], env=env2, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertNotIn("setup.ci.json", (tmp2 / "log").read_text(), "without GITHUB_REPOSITORY or EMISSARY_RECORD_URL nothing is looked up")


class PlanInputsRecord(unittest.TestCase):
    def test_defaults_leave_the_record_as_it_was_and_other_settings_change_it(self):
        import plan_inputs as pi
        base = {"MATHLIB": "v4.34.0-rc2", "TOOLCHAIN": "leanprover/lean4:v4.34.0-rc2", "IMPORTS": "faithful", "TENGOKU_REF": ""}
        old = json.dumps({k.lower(): v for k, v in base.items()}, indent=1, sort_keys=True)  # what the workflow wrote before swap_gb and build_timeout_min existed
        cases = 0
        for swap in ("0", "16", "48", "100"):
            for timeout in ("90", "120", "170"):
                for imports in ("full", "faithful"):
                    env = {**base, "IMPORTS": imports, "SWAP_GB": swap, "BUILD_TIMEOUT_MIN": timeout}
                    rec = pi.record(env)
                    cases += 1
                    if swap == "0" and timeout == "90":
                        self.assertEqual(pi.dump(rec), json.dumps({k.lower(): v for k, v in {**base, "IMPORTS": imports}.items()}, indent=1, sort_keys=True))
                    else:
                        self.assertNotEqual(pi.dump(rec), pi.dump(pi.record({**base, "IMPORTS": imports})), "other settings must not look like the defaults")
        self.assertEqual(pi.dump(pi.record(base)), old, "an environment with neither setting (an older caller) gives the old record")
        self.assertEqual(cases, 24)
        # two runs that differ only in swap or only in timeout never compare equal
        a, b, c = (pi.dump(pi.record({**base, "SWAP_GB": s, "BUILD_TIMEOUT_MIN": t})) for s, t in (("48", "90"), ("0", "170"), ("48", "170")))
        self.assertEqual(len({a, b, c, pi.dump(pi.record(base))}), 4)


class OnlyListParsing(unittest.TestCase):
    def test_a_list_with_no_name_is_an_error_not_everything(self):
        self.assertEqual(ps.parse_only(""), set())
        self.assertEqual(ps.parse_only("A,B,,C "), {"A", "B", "C"})
        self.assertEqual(ps.parse_only(" A , B"), {"A", "B"})
        for raw in (",", ",,", " ", ", ,", " , "):
            if raw.strip():
                with self.assertRaises(ValueError, msg=repr(raw)):
                    ps.parse_only(raw)
            else:
                self.assertEqual(ps.parse_only(raw), set())


class GuardEnforcesSwapAwareLimit(unittest.TestCase):
    def test_count_swap_decides_whether_the_process_is_killed(self):
        # a long-lived child; the footprint is read through rss_kb, which is replaced by one that returns what a process with 100 MB in RAM and 9.9 GB in swap would show: killed only when swap counts
        real = gg.rss_kb
        seen = []

        def fake(pid, count_swap=False):
            seen.append(count_swap)
            return 10_000_000 if count_swap else 100_000

        gg.rss_kb = fake
        try:
            log = Path(tempfile.mkdtemp()) / "g.log"
            plain = gg.run_guarded([sys.executable, "-c", "import time; time.sleep(1.5)"], ".", dict(os.environ), log, 20, 5_000_000, poll_s=0.05, count_swap=False)
            counted = gg.run_guarded([sys.executable, "-c", "import time; time.sleep(30)"], ".", dict(os.environ), log, 20, 5_000_000, poll_s=0.05, count_swap=True)
        finally:
            gg.rss_kb = real
        self.assertEqual(plain.kind, "ok", "100 MB resident is under the 5 GB limit when swap is not counted")
        self.assertEqual(counted.kind, "memory", "9.9 GB in swap is over the limit when swap is counted: the child must be killed")
        self.assertLess(counted.seconds, 10)
        self.assertEqual(set(seen), {False, True})



class HeavySettings(unittest.TestCase):
    def setUp(self):
        import plan_inputs as pi
        self.pi = pi

    def test_grid(self):
        n = 0
        for swap in (None, "0", "1", "48", "999"):
            for timeout in (None, "1", "90", "120", "170"):
                for only in (None, "A.B", "A.B,C.D", "Lib.α,«a.b».C"):
                    items = [f"{k}={v}" for k, v in (("swap_gb", swap), ("build_timeout_min", timeout), ("only_modules", only)) if v is not None]
                    for raw in (";".join(items), ";".join(reversed(items))):
                        got = self.pi.parse_heavy(raw)
                        n += 1
                        self.assertEqual(got["swap_gb"], swap or "0")
                        self.assertEqual(got["build_timeout_min"], timeout or "90")
                        self.assertEqual(got["only_modules"], only or "")
        self.assertEqual(self.pi.parse_heavy(""), self.pi.HEAVY_DEFAULTS)
        self.assertEqual(self.pi.parse_heavy("  "), self.pi.HEAVY_DEFAULTS)
        self.assertGreaterEqual(n, 200)

    def test_malformed_is_an_error(self):
        for raw in ("swap_gb", "swap_gb=", "swap_gb=48;", ";swap_gb=48", "swap_gb=4G", "swap_gb=-1", "swap_gb=0123", "swap_gb=1000", "swap_gb=48;swap_gb=16",
                    "build_timeout_min=0", "build_timeout_min=171", "build_timeout_min=340", "build_timeout_min=9x", "build_timeout_min=",
                    "only_modules=A/B", "only_modules=A..B", "only_modules=.A", "only_modules=A.", "only_modules=1A", "only_modules=,", "only_modules=,,", "only_modules=A,B/C", "only_modules=A B", "only_modules=A;id", "only_modules=A$(id)", "only_modules=A`id`", "only_modules=A|B", "only_modules=" + "x" * 60001,
                    "swap=48", "ONLY_MODULES=A", "gate2=1", "swap_gb=48;;build_timeout_min=90"):
            with self.assertRaises(ValueError, msg=raw[:40]):
                self.pi.parse_heavy(raw)

    def test_the_cli_prints_outputs_and_stops_on_an_error(self):
        import subprocess
        script = str(HERE / "plan_inputs.py")
        ok = subprocess.run([sys.executable, script, "heavy", "swap_gb=48;only_modules=A.B,C.D"], capture_output=True, text=True)
        self.assertEqual(ok.returncode, 0)
        self.assertEqual(ok.stdout.split(), ["swap_gb=48", "build_timeout_min=90", "only_modules=A.B,C.D"])
        bad = subprocess.run([sys.executable, script, "heavy", "swap_gb=4G"], capture_output=True, text=True)
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("::error::", bad.stdout)
        self.assertNotIn("swap_gb=", bad.stdout.replace("heavy: swap_gb", ""))


class DispatchInputLimit(unittest.TestCase):
    """GitHub refuses to dispatch a workflow with more than 25 inputs ("you may only define up to 25 inputs": every bump dispatch failed with HTTP 422 after #138 added three to the 24 of
    bump-sharded). Every workflow in the repository, as it is."""

    @staticmethod
    def inputs_of(text: str) -> list[str]:
        import yaml

        on = yaml.safe_load(text).get("on", yaml.safe_load(text).get(True))  # YAML reads a bare `on` as true
        if not isinstance(on, dict):
            return []
        return list(((on.get("workflow_dispatch") or {}).get("inputs") or {}).keys())

    def test_no_workflow_has_more_than_25_inputs(self):
        counted = 0
        for f in sorted(WORKFLOWS.glob("*.yml")):
            n = len(self.inputs_of(f.read_text()))
            counted += n > 0
            self.assertLessEqual(n, 25, f"{f.name} has {n} workflow_dispatch inputs: GitHub refuses to dispatch it")
        self.assertGreaterEqual(counted, 12, "the workflows with inputs were not found")

    def test_bump_sharded_is_at_the_limit_and_a_26th_would_be_caught(self):
        text = (WORKFLOWS / "bump-sharded.yml").read_text()
        names = self.inputs_of(text)
        self.assertEqual(len(names), 25)
        broken = text.replace("      heavy: {", "      extra_one: { description: \"x\", default: \"\" }\n      heavy: {", 1)
        self.assertEqual(len(self.inputs_of(broken)), 26)
        # a workflow that lists `schedule:` before `workflow_dispatch:` (intake-open, memory-intake, translate-all) is counted too
        sched = "on:\n  schedule:\n    - cron: '0 * * * *'\n  workflow_dispatch:\n    inputs:\n      a: { default: '' }\n      b: { default: '' }\njobs: {}\n"
        self.assertEqual(self.inputs_of(sched), ["a", "b"])
        self.assertEqual(self.inputs_of("on: [push]\njobs: {}\n"), [])
        self.assertLessEqual(len(names), 25)



class EarlyStepsReadFilesThatExist(unittest.TestCase):
    def test_no_step_before_the_copy_reads_a_bare_targets_txt(self):
        text = (WORKFLOWS / "bump-shard.yml").read_text()
        steps = text.split("    steps:\n", 1)[1]
        copy_at = steps.index("cp ../build.txt build.txt; cp ../targets.txt targets.txt")
        before = steps[:copy_at]
        # inside emissary/ the file does not exist yet: only ../targets.txt (or the workspace root) is readable before the copy
        for m in re.finditer(r"(?<![./\w])targets\.txt", before):
            line = before[before.rfind("\n", 0, m.start()) + 1:before.find("\n", m.end())]
            self.assertTrue(any(x in line for x in ('open("targets.txt"', "> targets.txt", "sparse.txt", "../targets.txt")) or "working-directory" in line,
                            f"a step before the copy reads targets.txt where it does not exist yet: {line.strip()[:120]}")

    def test_the_real_shard_failed_this_way(self):
        broken = (WORKFLOWS / "bump-shard.yml").read_text().replace("--modules ../targets.txt", "--modules targets.txt")
        steps = broken.split("    steps:\n", 1)[1]
        before = steps[:steps.index("cp ../build.txt build.txt; cp ../targets.txt targets.txt")]
        self.assertRegex(before, r'fetch-exports\.mjs "\$KEY" --modules targets\.txt', "the mutant (the old text) is what the regression test must refuse")


if __name__ == "__main__":
    unittest.main()
