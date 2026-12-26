// node scripts/test-memory-rules.mjs — the memory rules that decide whether a module too big for a runner is tried again, on REAL values.
//   1. availableFrom (the guard that kills the biggest process when the runner runs out of memory): scripts/fixtures/real-free-memory.json holds every real "free memory" sample
//      the sampler took on the runners that built flt-anthropic and others (build-metrics.tsv of the setup-sharded rounds, one line a minute). Each is put into a /proc/meminfo text
//      with swap of every size seen on runners (none, the 4 GB of a hosted runner, the 48 GB the escalation round adds) and checked:
//        a. without countSwap the answer is exactly MemAvailable, whatever the swap (the old guard, unchanged);
//        b. with countSwap it is MemAvailable plus SwapFree, never less than without;
//        c. the guard (under 1536 MB left) fires on the same samples as before when swap is not counted, and on none of them with 48 GB of swap counted;
//        d. a text with no MemAvailable (not Linux) is Infinity.
//   2. soloBuildMs (how long a killed module may take alone): the values the workflow inputs can hold, and values that must fall back to the default.
//   3b. buildAttempts / soloMax (how many tries a chunk gets and how many killed modules are built alone): the grid of every retry limit and every setting a person could write.
//   3. escalation (setup-plan.mjs): every combination of the build's state, and the real states flt-anthropic had.
// Then the same checks run on broken versions of each rule, and each must be caught.
import { readFileSync } from "node:fs"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"
import { aloneFirstMs, availableFrom, buildAttempts, closureBigModules, CLOSURE_BIG_MODULES_DEFAULT, closureBudgetMs, closureRetryMs, CLOSURE_RETRY_FACTOR, CLOSURE_RETRY_MAX_MS, CLOSURE_BUDGET_DEFAULT_MS, BUILD_ATTEMPTS_DEFAULT, BUILD_ATTEMPTS_ESCALATED, ESCALATED_RETRY_MB, FRUGAL_MAX_MB_DEFAULT, frugalFallbackEnabled, frugalMaxMB, frugalSupportedToolchain, membersOf, ownKB, soloBuildMs, SOLO_BUILD_DEFAULT_MS, soloMax, SOLO_MAX_DEFAULT, SOLO_MAX_ESCALATED } from "./memory-rules.mjs"
import { escalation, ESCALATE_RETRY_MB, ESCALATE_SWAP_GB, ESCALATE_SOLO_MINUTES } from "./setup-plan.mjs"

const here = dirname(fileURLToPath(import.meta.url))
const fixture = JSON.parse(readFileSync(join(here, "fixtures", "real-free-memory.json"), "utf8"))
const samples = fixture.free_mb
let bad = 0
const check = (name, ok, detail) => {
  if (!ok) { bad++; console.log("FAIL", name, detail ?? "") } else console.log("ok", name)
}
if (!Array.isArray(samples) || samples.length < 2000) { console.log(`FAIL the real sample file is missing or too small: ${samples?.length}`); process.exit(1) }

// a real /proc/meminfo has these fields in this order; only the three that matter change
const meminfo = (availMb, swapTotalMb, swapFreeMb) =>
  [
    `MemTotal:       ${16 * 1024 * 1024} kB`, `MemFree:        ${Math.round(availMb * 300)} kB`, `MemAvailable:   ${Math.round(availMb * 1024)} kB`, "Buffers:          123456 kB",
    "Cached:          3456789 kB", `SwapCached:            0 kB`, "Active:          2345678 kB", "Inactive:        1234567 kB",
    `SwapTotal:      ${Math.round(swapTotalMb * 1024)} kB`, `SwapFree:       ${Math.round(swapFreeMb * 1024)} kB`, "Dirty:               456 kB", "",
  ].join("\n")
const SWAPS = [[0, 0], [4096, 4096], [4096, 1000], [49152, 49152], [49152, 20000]]
const MIN_AVAILABLE_MB = 1536

function run(rules, print) {
  let cases = 0, violations = 0
  const v = (what, detail) => { violations++; if (print && violations <= 8) console.log("FAIL", what, detail ?? "") }
  for (const mb of samples) {
    for (const [total, free] of SWAPS) {
      const text = meminfo(mb, total, free)
      cases++
      const plain = rules.availableFrom(text, false), counted = rules.availableFrom(text, true)
      if (Math.abs(plain - Math.round(mb * 1024) / 1024) > 1e-6) v("a: without countSwap the answer is not MemAvailable", `${mb} ${total}/${free}: ${plain}`)
      if (Math.abs(counted - (Math.round(mb * 1024) + Math.round(free * 1024)) / 1024) > 1e-6) v("b: with countSwap the answer is not MemAvailable plus SwapFree", `${mb} ${total}/${free}: ${counted}`)
      if (counted < plain) v("b: counting swap made the answer smaller", `${mb}`)
      if ((plain < MIN_AVAILABLE_MB) !== (mb < MIN_AVAILABLE_MB)) v("c: the guard fires differently without swap", `${mb}`)
      if (free >= 20000 && counted < MIN_AVAILABLE_MB) v("c: with 20+ GB of free swap counted the guard still fires", `${mb} ${free}: ${counted}`)
    }
  }
  if (rules.availableFrom("Linux without the field\n", true) !== Infinity) v("d: a text with no MemAvailable is not Infinity")
  if (rules.availableFrom("", false) !== Infinity) v("d: an empty text is not Infinity")
  // soloBuildMs
  const table = [
    ["90", 90 * 60e3], ["300", 300 * 60e3], ["340", 340 * 60e3], ["1", 60e3], ["120.5", Math.round(120.5 * 60e3)], [" 90 ", 90 * 60e3],
    ["", SOLO_BUILD_DEFAULT_MS], ["0", SOLO_BUILD_DEFAULT_MS], ["-5", SOLO_BUILD_DEFAULT_MS], ["341", SOLO_BUILD_DEFAULT_MS], ["99999", SOLO_BUILD_DEFAULT_MS], ["abc", SOLO_BUILD_DEFAULT_MS],
    ["0.0000001", SOLO_BUILD_DEFAULT_MS], ["0.000001", SOLO_BUILD_DEFAULT_MS], ["0.00001", 1], ["0.0000083", SOLO_BUILD_DEFAULT_MS],
    ["300; rm -rf /", SOLO_BUILD_DEFAULT_MS], ["1e3", SOLO_BUILD_DEFAULT_MS], ["NaN", SOLO_BUILD_DEFAULT_MS], ["Infinity", SOLO_BUILD_DEFAULT_MS], ["0x10", SOLO_BUILD_DEFAULT_MS], ["9 0", SOLO_BUILD_DEFAULT_MS],
  ]
  for (const [input, want] of table) {
    cases++
    const got = rules.soloBuildMs({ EMISSARY_SOLO_BUILD_MINUTES: input })
    if (got !== want) v("soloBuildMs", `${JSON.stringify(input)}: ${got} != ${want}`)
  }
  cases++
  if (rules.soloBuildMs({}) !== SOLO_BUILD_DEFAULT_MS) v("soloBuildMs: unset is not the default")
  // every whole number of minutes 1..340 is kept, 341..400 fall back
  for (let m = 1; m <= 400; m++) {
    cases++
    const got = rules.soloBuildMs({ EMISSARY_SOLO_BUILD_MINUTES: String(m) })
    if (got !== (m <= 340 ? m * 60e3 : SOLO_BUILD_DEFAULT_MS)) v("soloBuildMs over the whole range", `${m}: ${got}`)
  }
  // escalation: the full grid, and the rule stated once more in the simplest form
  for (const complete of [true, false]) for (const toobig of [0, 1, 4, 86, 123456]) for (const retryMb of [0, 1, 10240, 14336, 40000, ESCALATE_RETRY_MB - 1, ESCALATE_RETRY_MB, ESCALATE_RETRY_MB + 1, 999999]) {
    cases++
    const g = rules.escalation({ complete, toobig, retryMb })
    const want = complete && toobig > 0 && retryMb < ESCALATE_RETRY_MB
    if (g.escalate !== want || typeof g.why !== "string" || !g.why) v("escalation", `${JSON.stringify({ complete, toobig, retryMb })}: ${JSON.stringify(g)}`)
  }
  // the real states flt-anthropic had (Nov 2026): 4 modules too big at 14336 MB, 84 behind them, the build "complete"; then after the escalation round
  const flt = [
    [{ complete: true, toobig: 4, retryMb: 14336 }, true],
    [{ complete: true, toobig: 4, retryMb: ESCALATE_RETRY_MB }, false],
    [{ complete: true, toobig: 0, retryMb: ESCALATE_RETRY_MB }, false],
    [{ complete: false, toobig: 4, retryMb: 14336 }, false],
    [{ complete: true, toobig: 0, retryMb: 14336 }, false],
  ]
  for (const [s, want] of flt) { cases++; if (rules.escalation(s).escalate !== want) v("escalation on a real state of flt-anthropic", JSON.stringify(s)) }
  // buildAttempts and soloMax: the defaults for a build without swap, the larger ones for the escalation's, a valid setting wins, anything else is ignored
  // literal expected values, written out (not recomputed with the rule's own regex): which retry limits are the escalation's (57344 MB or more, read as a number), and what each setting means
  const retries = [[undefined, false], ["", false], [" ", false], ["abc", false], ["-1", false], ["0", false], ["1", false], ["500", false], ["14336", false], ["40000", false], ["57343", false], ["57343.9", false], ["5e4", false],
    ["57344", true], [" 57344 ", true], ["57344.5", true], ["57345", true], ["6e4", true], ["99999999", true]]
  const settings = [[undefined, null], ["", null], [" ", null], ["0", null], ["1", 1], ["2", 2], ["4", 4], ["7", 7], ["25", 25], ["99", 99], ["100", 100], ["999", 999], ["1000", 1000], ["1001", null], ["99999", null], ["-3", null],
    ["2.5", null], ["1e2", null], ["abc", null], ["0012", null], [" 12 ", 12], ["12 ", 12], ["0x10", null], ["٣", null], ["5;rm", null]]
  for (const [r, isEsc] of retries) for (const [s, set] of settings) for (const [fn, key, dflt, bigger] of [["buildAttempts", "EMISSARY_BUILD_ATTEMPTS", BUILD_ATTEMPTS_DEFAULT, BUILD_ATTEMPTS_ESCALATED], ["soloMax", "EMISSARY_SOLO_MAX", SOLO_MAX_DEFAULT, SOLO_MAX_ESCALATED]]) {
    cases++
    const env = {}
    if (r !== undefined) env.EMISSARY_RETRY_FOOTPRINT_MB = r
    if (s !== undefined) env[key] = s
    const want = set ?? (isEsc ? bigger : dflt)
    const got = rules[fn](env)
    if (got !== want) v(fn, `${JSON.stringify(env)}: ${got} != ${want}`)
  }
  cases++
  if (BUILD_ATTEMPTS_DEFAULT !== 4 || SOLO_MAX_DEFAULT !== 25 || BUILD_ATTEMPTS_ESCALATED !== 100 || SOLO_MAX_ESCALATED !== 200 || ESCALATED_RETRY_MB !== 57344 || ESCALATED_RETRY_MB !== ESCALATE_RETRY_MB) v("the constants are not 4/25/100/200 and the escalation's 57344 (setup-plan.mjs ESCALATE_RETRY_MB)")
  cases++
  if (rules.buildAttempts({}) !== 4 || rules.soloMax({}) !== 25) v("buildAttempts/soloMax: the unset defaults are not 4 and 25 (a build without swap is unchanged)")
  cases++
  if (rules.buildAttempts({ EMISSARY_RETRY_FOOTPRINT_MB: "57344" }) < 86 || rules.soloMax({ EMISSARY_RETRY_FOOTPRINT_MB: "57344" }) < 86) v("the escalation's round cannot try or rescue the 86 modules of flt-anthropic")
  // the escalation round is one round: asking again with the settings it dispatched never escalates
  cases++
  if (rules.escalation({ complete: true, toobig: 9, retryMb: ESCALATE_RETRY_MB }).escalate) v("the escalated round escalates again")
  return { cases, violations }
}

const real = { availableFrom, soloBuildMs, escalation, buildAttempts, soloMax }
const good = run(real, true)
console.log(`memory rules: ${good.cases} cases over ${samples.length} real memory samples (${fixture.source}): ${good.violations} violations`)
check("the real rules hold on every case", good.violations === 0, good.violations)
check("the escalation settings are inside what a hosted runner and a job can do", ESCALATE_SWAP_GB >= 16 && ESCALATE_SWAP_GB <= 100 && ESCALATE_SOLO_MINUTES <= 340 && ESCALATE_RETRY_MB > 14336 && ESCALATE_RETRY_MB <= (16 + ESCALATE_SWAP_GB) * 1024, `${ESCALATE_RETRY_MB} ${ESCALATE_SWAP_GB} ${ESCALATE_SOLO_MINUTES}`)


// ---- membersOf: which files of a packed build belong to the modules whose closure is restored (only_modules) ----
// Every real module of every library set up so far (scripts/fixtures/real-module-lists.json: 110 libraries, 14,913 modules, with dots, guillemets and long names) gets the files a Lake build leaves for it
// (olean, ilean, hashes, trace, C output, and the setup.json that is never restored), in both places, in a made-up archive listing; a random subset is kept, and the files returned must be exactly
// the files of the kept modules, whatever their neighbours are called (A, A_b, A.B and AB all in one archive).
{
  const real = JSON.parse(readFileSync(join(here, "fixtures", "real-module-lists.json"), "utf8"))
  const componentsOf = (m) => m.match(/«[^»]+»|[^.«»]+/g)
  const pathOf = (m) => componentsOf(m).map((c) => c.replace(/^«|»$/g, "")).join("/")   // as setup-source.mjs pathOfModule: no guillemets in a file path
  const LIB = [".olean", ".ilean", ".olean.hash", ".ilean.hash", ".trace", ".hash"], IR = [".c", ".c.hash", ".setup.json"]
  const filesOf = (m) => [...LIB.map((s) => `.lake/build/lib/lean/${pathOf(m)}${s}`), ...IR.map((s) => `.lake/build/ir/${pathOf(m)}${s}`)]
  const wanted = (m) => filesOf(m).filter((f) => !f.endsWith(".setup.json"))
  let seed = 42
  const rnd = (n) => { seed = (seed + 0x6d2b79f5) | 0; let x = Math.imul(seed ^ (seed >>> 15), 1 | seed); x = (x + Math.imul(x ^ (x >>> 7), 61 | x)) ^ x; return ((x ^ (x >>> 14)) >>> 0) % n }
  const run2 = (rule, print) => {
    let cases = 0, wrongM = 0
    for (const [lib, mods] of Object.entries(real)) {
      const all = [...new Set(mods)]
      for (const frac of [0, 1, 5, 50, 100]) {
        const keepMods = all.filter(() => rnd(100) < frac)
        const keep = new Set(keepMods.map(pathOf))
        const listing = [...all.flatMap(filesOf), ".lake/build/lib/lean/", ".lake/build/", ".lake/build/lib/lean/Zzz.lock", ".lake/build/ir/Lib.c.txt", "./.lake/build/lib/lean/Elsewhere.olean"].sort(() => rnd(3) - 1).join("\n")
        const got = rule(listing, keep).sort()
        const want = keepMods.flatMap(wanted).sort()
        cases++
        // never one file too few; a file too many only where a kept module's path is the start of another module's (X/c and X/c.d)
        const wantSet = new Set(want)
        const allPaths = all.map(pathOf)
        const extraOk = (f) => [...keep].some((k) => allPaths.some((q) => q.startsWith(`${k}.`) && f.includes(`/${q}.`)))   // a file of a module whose path starts with a kept path plus a dot
        if (want.some((f) => !got.includes(f)) || got.some((f) => !wantSet.has(f) && !extraOk(f))) { wrongM++; if (print && wrongM <= 3) console.log("FAIL membersOf", lib, frac, got.length, want.length) }
      }
    }
    return { cases, wrongM }
  }
  const goodM = run2(membersOf, true)
  const nmods = Object.values(real).reduce((a, m) => a + new Set(m).size, 0)
  check(`membersOf returns every file of the kept modules and nothing else (bar a module whose path starts another's), on ${goodM.cases} real library listings (${nmods} real modules, ${nmods * 9} files, 5 keep fractions), never a setup.json`, goodM.wrongM === 0, goodM.wrongM)
  // neighbours with a similar name are not confused
  const near = ["A", "A_b", "AB", "A.B", "A.B.C", "Ab"].flatMap((m) => filesOf(m)).join("\n")
  { const odd = ["«a.b».C", "X.«c.d»", "Y.«e.f».«g.h»", "Lib.α"], ol = odd.flatMap(filesOf).join("\n"); check("modules with dotted «guillemet» components (their files are X/c.d.olean, with no guillemets) and Unicode names are found", odd.every((m) => JSON.stringify(membersOf(ol, new Set([pathOf(m)])).sort()) === JSON.stringify(wanted(m).sort())), odd.map((m) => `${m} -> ${pathOf(m)}`).join(" ")) }
  { const both = ["X.c", "X.«c.d»"], bl = both.flatMap(filesOf).join("\n"); check("a module and one whose path starts with its own (X/c and X/c.d): keeping X/c.d takes only its own files, keeping X/c may take both, never fewer", JSON.stringify(membersOf(bl, new Set(["X/c.d"])).sort()) === JSON.stringify(wanted("X.«c.d»").sort()) && wanted("X.c").every((f) => membersOf(bl, new Set(["X/c"])).includes(f)), "") }
  check("neighbouring names (A, A_b, AB, A.B, Ab) are told apart", JSON.stringify(membersOf(near, new Set(["A"])).sort()) === JSON.stringify(wanted("A").sort()) && JSON.stringify(membersOf(near, new Set(["A/B"])).sort()) === JSON.stringify(wanted("A.B").sort()), "")
  {
    const rollListing = [
      ...filesOf("A"),
      ".lake/build/lib/lean/A/_frugal/p000001.olean",
      ".lake/build/lib/lean/A/_frugal/p000002.olean.server",
      ...filesOf("A.B"),
      ".lake/build/lib/lean/A/B/_frugal/p000001.olean",
      ".lake/build/lib/lean/A/B/_frugal/p000001.olean.hash",
      ...filesOf("A.C"),
      ".lake/build/lib/lean/A/C/_frugal/p000001.olean",
    ].join("\n")
    const gotA = membersOf(rollListing, new Set(["A"])).sort()
    const wantA = [...wanted("A"), ".lake/build/lib/lean/A/_frugal/p000001.olean", ".lake/build/lib/lean/A/_frugal/p000002.olean.server"].sort()
    const gotAB = membersOf(rollListing, new Set(["A/B"])).sort()
    const wantAB = [...wanted("A.B"), ".lake/build/lib/lean/A/B/_frugal/p000001.olean", ".lake/build/lib/lean/A/B/_frugal/p000001.olean.hash"].sort()
    check("membersOf keeps frugal rolling-part .olean files (_frugal/p*.olean*) for kept modules only", JSON.stringify(gotA) === JSON.stringify(wantA) && JSON.stringify(gotAB) === JSON.stringify(wantAB), `${JSON.stringify(gotAB)} != ${JSON.stringify(wantAB)}`)
    const noRoll = (l, k) => {
      const out = []
      for (const line of l.split("\n")) {
        const m = /^\.lake\/build\/(?:lib\/lean|ir)\/(.+)$/.exec(line.replace(/^\.\//, ""))
        if (!m || line.endsWith(".setup.json")) continue
        const parts = m[1].split("/")
        const last = parts.pop()
        for (let i = last.indexOf("."); i > 0; i = last.indexOf(".", i + 1)) if (k.has([...parts, last.slice(0, i)].join("/"))) { out.push(line); break }
      }
      return out
    }
    check("mutant: a membersOf that drops _frugal rolling-part files is caught", JSON.stringify(noRoll(rollListing, new Set(["A/B"])).sort()) !== JSON.stringify(wantAB), "")
  }
  const brokenRules = {
    "setup.json files are restored too": (l, k) => { const out = []; for (const line of l.split("\n")) { const m = /^\.lake\/build\/(?:lib\/lean|ir)\/(.+)$/.exec(line); if (!m) continue; const parts = m[1].split("/"); const last = parts.pop(); if (k.has([...parts, last.split(".")[0]].join("/"))) out.push(line) } return out },
    "a module is matched by prefix (A takes A_b)": (l, k) => l.split("\n").filter((line) => [...k].some((x) => line.includes(`/${x}`))),
    "only the lib/lean files are kept, not the C output": (l, k) => membersOf(l, k).filter((f) => f.includes("/lib/lean/")),
    "the path is cut at the first dot of the file name (the old rule)": (l, k) => { const out = []; for (const line of l.split("\n")) { const m = /^\.lake\/build\/(?:lib\/lean|ir)\/(.+)$/.exec(line); if (!m || line.endsWith(".setup.json")) continue; const parts = m[1].split("/"); const last = parts.pop(); if (k.has([...parts, last.split(".")[0]].join("/"))) out.push(line) } return out },
  }
  let caughtM = 0
  for (const [name, rule] of Object.entries(brokenRules)) {
    const r = run2(rule, false)
    // names the real corpus may not have: a dotted «guillemet» component, one more neighbour
    const odd = ["«a.b».C", "X.«c.d»", "Y.«e.f».«g.h»", "Lib.α"]
    const oddListing = odd.flatMap(filesOf).join("\n")
    for (const keepOne of odd) { r.cases++; if (JSON.stringify(rule(oddListing, new Set([pathOf(keepOne)])).sort()) !== JSON.stringify(wanted(keepOne).sort())) r.wrongM++ }
    if (r.wrongM > 0) caughtM++
    check(`the broken version "${name}" is caught (${r.wrongM} of ${r.cases} listings wrong)`, r.wrongM > 0, "")
  }
  check("every broken membersOf was caught", caughtM === Object.keys(brokenRules).length, `${caughtM}`)
}

// setup-source.mjs really uses them: the solo build is bounded by the rule, the guard reads meminfo through it
{
  const src = readFileSync(join(here, "setup-source.mjs"), "utf8")
  check("buildAlone's timeout is the rule's, not a fixed 90 minutes", /const SOLO_BUILD_MS = soloBuildMs\(\)/.test(src) && /run\("lake", \["build", m\], \{ cwd: REPO, timeoutMs: SOLO_BUILD_MS \}\)/.test(src), "")
  check("a chunk is tried BUILD_ATTEMPTS times (the rule's number), not a fixed 4, and the solo cap is the rule's", /const BUILD_ATTEMPTS = buildAttempts\(\)/.test(src) && /attempt < BUILD_ATTEMPTS; attempt\+\+/.test(src) && /const SOLO_MAX = soloMax\(\)/.test(src) && !/attempt < 4/.test(src), "")
  check("the available-memory guard reads /proc/meminfo through availableFrom, counting swap only when the job said so (EMISSARY_COUNT_SWAP=1)", /availableFrom\(readFileSync\("\/proc\/meminfo", "utf8"\), COUNT_SWAP\)/.test(src) && /const COUNT_SWAP = process\.env\.EMISSARY_COUNT_SWAP === "1"/.test(src), "")
  check("the process footprint watchdog reads /proc/<pid>/status through ownKB, not raw VmRSS", /ownKB\(st\)/.test(src) && !/kb\("VmRSS"\)/.test(src), "")
  check("the frugal fallback is gated by frugalFallbackEnabled and frugalSupportedToolchain, and runs only after retryKill", /const FRUGAL_FALLBACK = frugalFallbackEnabled\(\)/.test(src) && /frugalSupportedToolchain\(src\.toolchain\)/.test(src) && /frugalMaxMB\(RETRY_FOOTPRINT_MB\)/.test(src) && src.indexOf("if (!retryKill)") > 0 && src.indexOf("await buildWithFrugal(m)") > src.indexOf("if (!retryKill)"), "")
}

// ---- closureRetryMs / closureBudgetMs: a closure that ran out of time alone gets one longer try while the job's budget holds it (flt-anthropic, 6 Nov 2026: 86 top-of-proof modules "failed") ----
{
  const MIN = 60 * 1000
  const rule = (impl) => {
    let cases = 0, wrongN = 0
    for (const singleMs of [1000, 3500, 20 * MIN, 59 * MIN, 61 * MIN, 120 * MIN, 600 * MIN]) for (const elapsedMs of [0, 1, 17 * MIN, 100 * MIN, 280 * MIN, 299 * MIN, 300 * MIN, 5000 * MIN]) for (const budgetMs of [300 * MIN, 12 * 1000, 1, 0, -5]) {
      cases++
      const want = Math.min(singleMs * 4, 4 * 60 * MIN)
      const ok = budgetMs > 0 && budgetMs - elapsedMs >= want
      if (impl({ singleMs, elapsedMs, budgetMs }) !== (ok ? want : 0)) wrongN++
    }
    for (const bad of [{ singleMs: 0, elapsedMs: 0, budgetMs: 1e9 }, { singleMs: -1, elapsedMs: 0, budgetMs: 1e9 }, { singleMs: 1000, elapsedMs: -1, budgetMs: 1e9 }, { singleMs: NaN, elapsedMs: 0, budgetMs: 1e9 }, { singleMs: 1000, elapsedMs: 0, budgetMs: NaN }]) { cases++; if (impl(bad) !== 0) wrongN++ }
    return { cases, wrongN }
  }
  const good = rule(closureRetryMs)
  check(`closureRetryMs: four times the limit, at most four hours, only while the budget holds it, on ${good.cases} cases`, good.wrongN === 0 && CLOSURE_RETRY_FACTOR === 4 && CLOSURE_RETRY_MAX_MS === 4 * 60 * MIN, good.wrongN)
  check("the real case: a module alone gets 20 minutes, its retry is 80 minutes, 17 minutes into a 300-minute budget", closureRetryMs({ singleMs: 20 * MIN, elapsedMs: 17 * MIN, budgetMs: 300 * MIN }) === 80 * MIN && closureRetryMs({ singleMs: 20 * MIN, elapsedMs: 230 * MIN, budgetMs: 300 * MIN }) === 0, "")
  for (const [name, impl] of Object.entries({
    "the factor is 2": ({ singleMs, elapsedMs, budgetMs }) => (budgetMs - elapsedMs >= Math.min(singleMs * 2, 4 * 60 * MIN) ? Math.min(singleMs * 2, 4 * 60 * MIN) : 0),
    "no four hour ceiling": ({ singleMs, elapsedMs, budgetMs }) => (budgetMs - elapsedMs >= singleMs * 4 ? singleMs * 4 : 0),
    "the budget is ignored": ({ singleMs }) => Math.min(singleMs * 4, 4 * 60 * MIN),
    "a try is made that does not fit the budget": ({ singleMs, elapsedMs, budgetMs }) => (budgetMs - elapsedMs > 0 ? Math.min(singleMs * 4, 4 * 60 * MIN) : 0),
  })) check(`mutant: ${name} is noticed`, rule(impl).wrongN > 0, "")
  const budgetTable = [["299", 299 * MIN], [undefined, CLOSURE_BUDGET_DEFAULT_MS], ["", CLOSURE_BUDGET_DEFAULT_MS], ["abc", CLOSURE_BUDGET_DEFAULT_MS], ["0", CLOSURE_BUDGET_DEFAULT_MS], ["-5", CLOSURE_BUDGET_DEFAULT_MS], ["1e2", CLOSURE_BUDGET_DEFAULT_MS], ["341", CLOSURE_BUDGET_DEFAULT_MS], ["340", CLOSURE_BUDGET_DEFAULT_MS], ["301", CLOSURE_BUDGET_DEFAULT_MS], ["0.2", 12000], ["120", 120 * MIN], [" 120 ", 120 * MIN], ["300", 300 * MIN]]
  check(`closureBudgetMs: minutes, a number up to 300 (the shard process timeout), anything else is the default (${budgetTable.length} settings)`, budgetTable.every(([v, want]) => closureBudgetMs(v === undefined ? {} : { EMISSARY_CLOSURE_BUDGET_MINUTES: v }) === want), "")
}

// ---- aloneFirstMs / closureBigModules: a module whose closure is most of the library goes alone first, with an equal share of the budget left (flt-anthropic, 7 Nov 2026: 63 of the 86 "no closure") ----
{
  const MIN = 60 * 1000
  const rule = (impl) => {
    let cases = 0, wrongN = 0
    for (const elapsedMs of [0, 1, 17 * MIN, 40 * MIN, 100 * MIN, 280 * MIN, 299 * MIN, 300 * MIN, 5000 * MIN]) for (const budgetMs of [300 * MIN, 12 * 1000, 1, 0, -5]) for (const left of [1, 2, 3, 8, 63, 0, -1, 1.5]) {
      cases++
      const got = impl({ elapsedMs, budgetMs, left })
      const rest = budgetMs - elapsedMs
      const valid = budgetMs > 0 && Number.isInteger(left) && left >= 1
      const want = valid && rest > 0 ? Math.min(Math.floor(rest / left), 4 * 60 * MIN) : 0
      // the invariants: never more than four hours, never more than an equal share of what is left (so the last big module still gets its turn), 0 when nothing is left
      if (got !== Math.max(0, want) || got > 4 * 60 * MIN || (valid && got * left > Math.max(0, rest))) wrongN++
    }
    return { cases, wrongN }
  }
  const good = rule(aloneFirstMs)
  check(`aloneFirstMs: an equal share of the budget left, at most four hours, 0 when nothing is left, on ${good.cases} cases`, good.wrongN === 0, good.wrongN)
  check("the real case: 63 big modules in 8 shards (8 each), the first 35 minutes into a 300-minute budget gets 33 minutes; a shard with 2 gets 2 h 12 min each", aloneFirstMs({ elapsedMs: 35 * MIN, budgetMs: 300 * MIN, left: 8 }) === Math.floor(265 * MIN / 8) && aloneFirstMs({ elapsedMs: 36 * MIN, budgetMs: 300 * MIN, left: 2 }) === 132 * MIN, "")
  for (const [name, impl] of Object.entries({
    "no four hour ceiling": ({ elapsedMs, budgetMs, left }) => (left >= 1 && budgetMs > 0 ? Math.max(0, Math.floor((budgetMs - elapsedMs) / left)) : 0),
    "the whole rest for each": ({ elapsedMs, budgetMs, left }) => (left >= 1 && budgetMs > 0 && budgetMs - elapsedMs > 0 ? Math.min(budgetMs - elapsedMs, 4 * 60 * MIN) : 0),
    "a fractional count is taken": ({ elapsedMs, budgetMs, left }) => (left > 0 && budgetMs > 0 && budgetMs - elapsedMs > 0 ? Math.min(Math.floor((budgetMs - elapsedMs) / left), 4 * 60 * MIN) : 0),
  })) check(`mutant: ${name} is noticed`, rule(impl).wrongN > 0, "")
  const sizeTable = [[undefined, CLOSURE_BIG_MODULES_DEFAULT], ["", CLOSURE_BIG_MODULES_DEFAULT], ["0", CLOSURE_BIG_MODULES_DEFAULT], ["-1", CLOSURE_BIG_MODULES_DEFAULT], ["1e4", CLOSURE_BIG_MODULES_DEFAULT], ["2.5", CLOSURE_BIG_MODULES_DEFAULT], ["abc", CLOSURE_BIG_MODULES_DEFAULT], ["1", 1], ["3", 3], [" 5000 ", 5000], ["99999999", 99999999], ["100000000", CLOSURE_BIG_MODULES_DEFAULT]]
  check(`closureBigModules: a positive whole number of modules (at most 8 digits), anything else is the default ${CLOSURE_BIG_MODULES_DEFAULT} (${sizeTable.length} settings)`, CLOSURE_BIG_MODULES_DEFAULT === 20000 && sizeTable.every(([v, want]) => closureBigModules(v === undefined ? {} : { EMISSARY_CLOSURE_BIG_MODULES: v }) === want), "")
}

// broken versions: each must be noticed
const valid0 = (s) => typeof s === "string" && /^[1-9][0-9]{0,3}$/.test(s.trim()) && Number(s) <= 1000
const mutants = {
  "swap is always counted": { ...real, availableFrom: (t) => availableFrom(t, true) },
  "swap is never counted": { ...real, availableFrom: (t) => availableFrom(t, false) },
  "SwapTotal is counted instead of SwapFree": { ...real, availableFrom: (t, c) => { const a = availableFrom(t, false); const m = /^SwapTotal:\s+(\d+) kB/m.exec(t); return c && m ? a + Number(m[1]) / 1024 : a } },
  "a text with no MemAvailable is zero": { ...real, availableFrom: (t, c) => { const r = availableFrom(t, c); return r === Infinity ? 0 : r } },
  "the solo time has no upper limit": { ...real, soloBuildMs: (env) => (Number(env.EMISSARY_SOLO_BUILD_MINUTES) > 0 ? Number(env.EMISSARY_SOLO_BUILD_MINUTES) * 60e3 : SOLO_BUILD_DEFAULT_MS) },
  "the solo time accepts a value that rounds to 0 ms": { ...real, soloBuildMs: (env) => { const v = env.EMISSARY_SOLO_BUILD_MINUTES; if (typeof v !== "string" || !/^[0-9]+(\.[0-9]+)?$/.test(v.trim())) return SOLO_BUILD_DEFAULT_MS; const m = Number(v); return m > 0 && m <= 340 ? Math.round(m * 60e3) : SOLO_BUILD_DEFAULT_MS } },
  "the solo time accepts anything Number() accepts": { ...real, soloBuildMs: (env) => (Number(env.EMISSARY_SOLO_BUILD_MINUTES) > 0 && Number(env.EMISSARY_SOLO_BUILD_MINUTES) <= 340 ? Math.round(Number(env.EMISSARY_SOLO_BUILD_MINUTES) * 60e3) : SOLO_BUILD_DEFAULT_MS) },
  "a chunk is always tried 4 times": { ...real, buildAttempts: () => 4 },
  "the escalation's round gets the same tries as any build": { ...real, buildAttempts: (env) => { const v = env.EMISSARY_BUILD_ATTEMPTS; return typeof v === "string" && /^[1-9][0-9]{0,3}$/.test(v.trim()) && Number(v) <= 1000 ? Number(v) : 4 } },
  "the solo cap is always 25": { ...real, soloMax: () => 25 },
  "the tries setting accepts anything Number() accepts": { ...real, buildAttempts: (env) => (Number(env.EMISSARY_BUILD_ATTEMPTS) > 0 ? Number(env.EMISSARY_BUILD_ATTEMPTS) : real.buildAttempts({ ...env, EMISSARY_BUILD_ATTEMPTS: undefined })) },
  "the solo cap has no upper limit": { ...real, soloMax: (env) => (Number(env.EMISSARY_SOLO_MAX) > 0 ? Number(env.EMISSARY_SOLO_MAX) : real.soloMax({ ...env, EMISSARY_SOLO_MAX: undefined })) },
  "a limit just below the escalation's counts as escalated": { ...real, buildAttempts: (env) => (valid0(env.EMISSARY_BUILD_ATTEMPTS) ? Number(env.EMISSARY_BUILD_ATTEMPTS) : Number(env.EMISSARY_RETRY_FOOTPRINT_MB) >= ESCALATED_RETRY_MB - 1 ? BUILD_ATTEMPTS_ESCALATED : 4) },
  "the retry limit is read as whole digits only (57344.5 and 6e4 are not escalated)": { ...real, buildAttempts: (env) => (valid0(env.EMISSARY_BUILD_ATTEMPTS) ? Number(env.EMISSARY_BUILD_ATTEMPTS) : /^[0-9]+$/.test(String(env.EMISSARY_RETRY_FOOTPRINT_MB ?? "").trim()) && Number(env.EMISSARY_RETRY_FOOTPRINT_MB) >= ESCALATED_RETRY_MB ? BUILD_ATTEMPTS_ESCALATED : 4) },
  "the escalated limit is 49152 (not the escalation's 57344)": { ...real, buildAttempts: (env) => (valid0(env.EMISSARY_BUILD_ATTEMPTS) ? Number(env.EMISSARY_BUILD_ATTEMPTS) : Number(env.EMISSARY_RETRY_FOOTPRINT_MB) >= 49152 ? BUILD_ATTEMPTS_ESCALATED : 4) },
  "the escalation never stops (no limit check)": { ...real, escalation: (s) => ({ escalate: s.complete && s.toobig > 0, why: "x" }) },
  "the escalation ignores a build that is not complete": { ...real, escalation: (s) => ({ escalate: s.toobig > 0 && s.retryMb < ESCALATE_RETRY_MB, why: "x" }) },
  "the escalation fires with nothing too big": { ...real, escalation: (s) => ({ escalate: s.complete && s.retryMb < ESCALATE_RETRY_MB, why: "x" }) },
}
let caught = 0
for (const [name, rules] of Object.entries(mutants)) {
  const r = run(rules, false)
  if (r.violations > 0) caught++
  check(`the broken version "${name}" is caught (${r.violations} violations in ${r.cases} cases)`, r.violations > 0, "")
}
check("every broken version was caught", caught === Object.keys(mutants).length, `${caught}/${Object.keys(mutants).length}`)
// ---- ownKB: process watchdog counts RssAnon (fallback VmRSS) + VmSwap, not mmapped Mathlib .olean files (RssFile) ----
{
  const cases = [
    ["counts RssAnon + VmSwap, ignoring RssFile", "Name:\tlean\nVmRSS:\t8000000 kB\nRssAnon:\t1000000 kB\nRssFile:\t7000000 kB\nVmSwap:\t250000 kB\n", 1250000],
    ["heavy worker: 9.8 GB VmRSS from mmapped .oleans with 2.75 GB RssAnon", "Name:\tlean\nVmRSS:\t9800000 kB\nRssAnon:\t2750000 kB\nRssFile:\t7050000 kB\nVmSwap:\t0 kB\n", 2750000],
    ["RssAnon: 0 kB does not fall back to VmRSS", "Name:\tlean\nVmRSS:\t7000000 kB\nRssAnon:\t0 kB\nRssFile:\t7000000 kB\nVmSwap:\t500 kB\n", 500],
    ["falls back to VmRSS + VmSwap when RssAnon is absent", "VmRSS:\t100 kB\nVmSwap:\t900 kB\n", 1000],
    ["empty /proc/pid/status is 0", "", 0],
    ["missing memory lines is 0", "Name:\tx\nThreads:\t1\n", 0],
  ]
  for (const [name, status, want] of cases) {
    const got = ownKB(status)
    check(`ownKB: ${name}`, got === want, `got ${got}, want ${want}`)
  }

  const kbFrom = (status, key) => Number((status.match(new RegExp(`^${key}:\\s+(\\d+)`, "m")) || [0, 0])[1])
  const broken = {
    "VmRSS + VmSwap (old watchdog)": (s) => kbFrom(s, "VmRSS") + kbFrom(s, "VmSwap"),
    "RssAnon without VmSwap": (s) => (/^RssAnon:/m.test(s) ? kbFrom(s, "RssAnon") : kbFrom(s, "VmRSS")),
    "falsy-zero fallback (RssAnon || VmRSS)": (s) => (kbFrom(s, "RssAnon") || kbFrom(s, "VmRSS")) + kbFrom(s, "VmSwap"),
  }
  for (const [name, fn] of Object.entries(broken)) {
    const caught = cases.some(([, status, want]) => fn(status) !== want)
    check(`ownKB: broken version "${name}" is caught`, caught, "")
  }
}

// ---- frugalFallbackEnabled / frugalSupportedToolchain / frugalMaxMB: OOM-only compile fallback rules ----
{
  const tcCases = [
    ["leanprover/lean4:v4.33.0", true],
    ["leanprover/lean4:v4.33.1", true],
    ["leanprover/lean4:v4.34.0-rc2", true],
    ["leanprover/lean4:v4.34.0", true],
    ["leanprover/lean4:v4.35.0", true],
    ["leanprover/lean4:v4.37.1", true],
    ["leanprover/lean4:v4.40.0-rc1", true],
    [" leanprover/lean4:v4.33.0 ", true],
    ["leanprover/lean4:v4.29.1", false],
    ["leanprover/lean4:v4.32.0", false],
    ["leanprover/lean4:v4.330.0", false],
    ["leanprover/lean4:v4.33.0-nightly", false],
    ["leanprover/lean4:v4.33.0-nightly-2026-10-01", false],
    ["leanprover/lean4:v4.33.0-dev", false],
    ["leanprover/lean4:v4.33.0-rc2.extra", false],
    ["leanprover/lean4:v4.34.0-rc", false],
    ["leanprover/lean4:v4.33.0; rm -rf /", false],
    ["v4.33.0", false],
    ["", false],
    [null, false],
    [undefined, false],
  ]
  check("frugalSupportedToolchain: accepts Lean v4.33+ releases and RCs only", tcCases.every(([tc, want]) => frugalSupportedToolchain(tc) === want), "")

  const flagCases = [
    [{}, false],
    [{ EMISSARY_FRUGAL_FALLBACK: "" }, false],
    [{ EMISSARY_FRUGAL_FALLBACK: "0" }, false],
    [{ EMISSARY_FRUGAL_FALLBACK: "false" }, false],
    [{ EMISSARY_FRUGAL_FALLBACK: "TRUE" }, false],
    [{ EMISSARY_FRUGAL_FALLBACK: "yes" }, false],
    [{ EMISSARY_FRUGAL_FALLBACK: "1" }, true],
    [{ EMISSARY_FRUGAL_FALLBACK: "true" }, true],
    [{ EMISSARY_FRUGAL_FALLBACK: " true " }, true],
  ]
  check("frugalFallbackEnabled: off by default, enabled only for '1' or 'true'", flagCases.every(([env, want]) => frugalFallbackEnabled(env) === want), "")

  const mbCases = [
    [14336, {}, 2500],
    [57344, {}, 2500],
    [8000, {}, 2000],
    [500, {}, 125],
    [100, {}, 64],
    [0, {}, 2500],
    [14336, { FRUGAL_MAX_MB: "1800" }, 1800],
    [14336, { FRUGAL_MAX_MB: "0" }, 2500],
    [14336, { FRUGAL_MAX_MB: "-5" }, 2500],
    [14336, { FRUGAL_MAX_MB: "99999" }, 2500],
    [14336, { FRUGAL_MAX_MB: "abc" }, 2500],
  ]
  check(`frugalMaxMB: defaults to min(${FRUGAL_MAX_MB_DEFAULT}, retry/4) >= 64, honoring valid FRUGAL_MAX_MB`, FRUGAL_MAX_MB_DEFAULT === 2500 && mbCases.every(([lim, env, want]) => frugalMaxMB(lim, env) === want), "")

  const brokenFrugal = {
    "accepts any v4 toolchain": () => tcCases.every(([tc, want]) => (typeof tc === "string" && /^leanprover\/lean4:v4\./.test(tc)) === want),
    "accepts prefix v4.330": () => tcCases.every(([tc, want]) => (typeof tc === "string" && tc.startsWith("leanprover/lean4:v4.33")) === want),
    "accepts arbitrary pre-release suffixes": () => tcCases.every(([tc, want]) => (typeof tc === "string" && /^leanprover\/lean4:v4\.(?:3[3-9]|[4-9]\d)\.\d+(?:-[0-9A-Za-z.]+)?$/.test(tc.trim())) === want),
    "enabled by default": () => flagCases.every(([env, want]) => (env.EMISSARY_FRUGAL_FALLBACK !== "0") === want),
    "unbounded frugalMaxMB on 57 GB swap round": () => mbCases.every(([lim, , want]) => Math.floor((lim || 14336) / 4) === want),
  }
  for (const [name, fn] of Object.entries(brokenFrugal)) check(`frugal rules: broken version "${name}" is caught`, !fn(), "")
}

process.exit(bad ? 1 : 0)
