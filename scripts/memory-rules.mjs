// The memory rules of scripts/setup-source.mjs that do not need a Lean process to be checked (scripts/test-memory-rules.mjs runs them on real values).

// How long one module killed for its memory may take when built alone: 90 minutes, and for the round that gives such modules swap and a bigger limit
// (setup-sharded.yml, solo_minutes) as long as the job has. A value that is not a positive number of minutes the job can hold is the default
// (a wait longer than the job's 350 minutes would only lose the round).
export const SOLO_BUILD_DEFAULT_MS = 90 * 60 * 1000
export const SOLO_BUILD_MAX_MINUTES = 340
export function soloBuildMs(env = process.env) {
  const v = env.EMISSARY_SOLO_BUILD_MINUTES
  if (typeof v !== "string" || !/^[0-9]+(\.[0-9]+)?$/.test(v.trim())) return SOLO_BUILD_DEFAULT_MS
  const minutes = Number(v)
  const ms = Math.round(minutes * 60 * 1000)
  return minutes <= SOLO_BUILD_MAX_MINUTES && ms > 0 ? ms : SOLO_BUILD_DEFAULT_MS // a sub-millisecond value rounds to 0, which would end every solo build at once
}

// How many times one chunk of the build is tried, and how many killed modules one run builds alone. A killed module is built alone and the chunk is tried again; when a
// chain of big modules each imports the one before (flt-anthropic: a `Thm_` module imports its `P2M.Sol` proof), every try finds ONE new kill, so the number of tries is
// the number of modules the round can finish. 4 tries and 25 solos were the defaults of a build that had no swap; the round that has swap (the retry limit is the escalation's,
// 57344 MB or more, setup-plan.mjs ESCALATE_RETRY_MB) finished 4 of the 86 modules per round (round 4, 2026-11-05) while a restore alone costs 28 minutes. A try always rescues something, or the chunk stops,
// so a higher number only lets a chunk that is making progress go on. EMISSARY_BUILD_ATTEMPTS and EMISSARY_SOLO_MAX (a positive whole number up to 1000) set them; anything else is the default.
export const BUILD_ATTEMPTS_DEFAULT = 4
export const SOLO_MAX_DEFAULT = 25
export const ESCALATED_RETRY_MB = 57344 // setup-plan.mjs ESCALATE_RETRY_MB (test-memory-rules.mjs checks they are the same number)
export const BUILD_ATTEMPTS_ESCALATED = 100
export const SOLO_MAX_ESCALATED = 200
const positiveInt = (v, max) => (typeof v === "string" && /^[1-9][0-9]{0,3}$/.test(v.trim()) && Number(v) <= max ? Number(v) : null)
const escalated = (env) => Number(env.EMISSARY_RETRY_FOOTPRINT_MB) >= ESCALATED_RETRY_MB // the same reading of the number as setup-source.mjs RETRY_FOOTPRINT_MB (57344.5 and 6e4 count)
export const buildAttempts = (env = process.env) => positiveInt(env.EMISSARY_BUILD_ATTEMPTS, 1000) ?? (escalated(env) ? BUILD_ATTEMPTS_ESCALATED : BUILD_ATTEMPTS_DEFAULT)
export const soloMax = (env = process.env) => positiveInt(env.EMISSARY_SOLO_MAX, 1000) ?? (escalated(env) ? SOLO_MAX_ESCALATED : SOLO_MAX_DEFAULT)

// A kill storm: several Lean processes at once, each needing more than a share of the machine, are killed one after another for the whole round. finite-simple-groups-lean, 13 Nov 2026: 610
// `FiniteSimpleGroups.Sporadic.Co2.SiftCert<N>` modules of 3.4-7.9 GB each (median 6.2 GB) on a 16 GB runner with four threads: one kill every 30-60 seconds for 4.96 hours, ONE `lake build` chunk that
// never ended, so no module was ever built alone (settle() runs after a chunk) and 15 of 3,964 modules were built in two rounds of 5 hours. Past EMISSARY_STORM_KILLS kills in one `lake build` with
// more than one thread the chunk is stopped, the killed modules are built alone as always, and the rest of the build runs ONE job at a time (LEAN_NUM_THREADS=1), where a module of 6-8 GB fits.
// Not with one thread: there a kill is a module that does not fit alone, which the solo rule already handles.
export const STORM_KILLS_DEFAULT = 8
export const stormKills = (env = process.env) => positiveInt(env.EMISSARY_STORM_KILLS, 1000) ?? STORM_KILLS_DEFAULT
export const stormTripped = ({ kills, threads, limit }) => threads > 1 && kills >= limit

// A module whose closure ran out of time alone gets ONE more try with a longer limit (flt-anthropic, 6 Nov 2026: the closure of the 86 top-of-proof modules, the final theorem among them, took
// more than the 20 minutes a single module gets, so the export recorded "86 failed" after 5 hours and nobody could tell the library from a module that needs more time). The retry is four times the
// first limit, at most four hours, and only when what is left of the job's budget (EMISSARY_CLOSURE_BUDGET_MINUTES, default and at most 300: the shard process's own timeout) holds it; 0 means no retry.
export const CLOSURE_RETRY_FACTOR = 4
export const CLOSURE_RETRY_MAX_MS = 4 * 60 * 60 * 1000
export const CLOSURE_BUDGET_DEFAULT_MS = 300 * 60 * 1000
export function closureBudgetMs(env = process.env) {
  const v = env.EMISSARY_CLOSURE_BUDGET_MINUTES
  if (typeof v !== "string" || !/^[0-9]+(\.[0-9]+)?$/.test(v.trim())) return CLOSURE_BUDGET_DEFAULT_MS
  const ms = Math.round(Number(v) * 60 * 1000)
  return ms > 0 && ms <= CLOSURE_BUDGET_DEFAULT_MS ? ms : CLOSURE_BUDGET_DEFAULT_MS  // never more than the 300 minutes of the shard process (setup-sharded.yml): a longer budget could be cut off by the workflow before it ends
}
export function closureRetryMs({ singleMs, elapsedMs, budgetMs }) {
  if (!(singleMs > 0) || !(elapsedMs >= 0) || !(budgetMs > 0)) return 0
  const want = Math.min(singleMs * CLOSURE_RETRY_FACTOR, CLOSURE_RETRY_MAX_MS)
  return budgetMs - elapsedMs >= want ? want : 0
}

// A module whose closure is most of the library (flt-anthropic's 86 top-of-proof modules import ~62,000 modules: the final theorem, the Frey package) is not tried in a batch first:
// a batch of 8 such modules ran out of its 14 minutes, then 4, then 2, each loading the whole library again, so a module reached its own try ~40 minutes late and the shard's 300-minute
// budget ran out before the longer retry (7 Nov 2026: 63 of the 86 recorded "no closure"). Such a module goes ALONE FIRST, with an equal share of what is left of the budget for the big
// modules still to do, at most four hours. EMISSARY_CLOSURE_BIG_MODULES (a positive whole number) sets the size, in library modules of its import closure, from which a module counts as big.
export const CLOSURE_BIG_MODULES_DEFAULT = 20000
export function closureBigModules(env = process.env) {
  const v = env.EMISSARY_CLOSURE_BIG_MODULES
  return typeof v === "string" && /^[1-9][0-9]{0,7}$/.test(v.trim()) ? Number(v) : CLOSURE_BIG_MODULES_DEFAULT
}
export function aloneFirstMs({ elapsedMs, budgetMs, left }) {
  if (!(elapsedMs >= 0) || !(budgetMs > 0) || !Number.isInteger(left) || left < 1) return 0
  const share = Math.floor((budgetMs - elapsedMs) / left)
  return share > 0 ? Math.min(share, CLOSURE_RETRY_MAX_MS) : 0
}

// Memory a process can still get, in MB, from the text of /proc/meminfo. With `countSwap` (the job added swap for the modules that do not fit in a runner's RAM,
// EMISSARY_COUNT_SWAP=1) the free swap counts too: those modules are meant to run on swap, and RAM alone is nearly all used then, which the guard would take for a
// shortage and kill the very module the swap was added for. Without it swap is not counted: the 4 GB a hosted runner has by default must not hide a real shortage.
// Infinity when the text has no MemAvailable (not Linux): nothing to judge by.
export function availableFrom(meminfo, countSwap = false) {
  const m = /^MemAvailable:\s+(\d+) kB/m.exec(meminfo)
  if (!m) return Infinity
  const swap = countSwap ? /^SwapFree:\s+(\d+) kB/m.exec(meminfo) : null
  return (Number(m[1]) + (swap ? Number(swap[1]) : 0)) / 1024
}

// The files of a packed build (.lake/build/lib/lean/<path>.* and .lake/build/ir/<path>.*, never *.setup.json) that belong to the modules in `keep`; `listing` is `tar -t` of the archive.
// `keep` holds module paths as setup-source.mjs's pathOfModule writes them (a «guillemet» component is written without the guillemets, dots inside it stay: X.«c.d» is X/c.d).
// A file is <path>.<suffixes>, and a path may itself hold dots, so every dot of the last component is tried as the end of the path. That can take the files of a module X/c.d along with those
// of a module X/c (when both exist): a few files too many, never one too few.
export function membersOf(listing, keep) {
  const out = []
  for (const line of listing.split("\n")) {
    const f = line.replace(/^\.\//, "")
    const m = /^\.lake\/build\/(?:lib\/lean|ir)\/(.+)$/.exec(f)
    if (!m || f.endsWith(".setup.json")) continue
    const parts = m[1].split("/")
    const last = parts.pop()
    if (parts.length >= 2 && parts[parts.length - 1] === "_frugal" && /^p\d{6}\.olean(?:\.(?:server|private|hash))?$/.test(last)) {
      if (keep.has(parts.slice(0, -1).join("/"))) out.push(f)
      continue
    }
    for (let i = last.indexOf("."); i > 0; i = last.indexOf(".", i + 1)) {
      if (keep.has([...parts, last.slice(0, i)].join("/"))) {
        out.push(f)
        break
      }
    }
  }
  return out
}

// A process's own memory in KB from /proc/<pid>/status: RssAnon (fallback VmRSS
// when RssAnon is absent) plus VmSwap. RssFile (shared mmapped .olean pages)
// belongs to no single worker and is excluded.
export function ownKB(status) {
  const kb = (k) => Number((status.match(new RegExp(`^${k}:\\s+(\\d+)`, "m")) || [0, 0])[1])
  return (/^RssAnon:/m.test(status) ? kb("RssAnon") : kb("VmRSS")) + kb("VmSwap")
}

// The frugal rolling-parts OOM fallback (scripts/frugal/, scripts/build-frugal.sh):
// Frugal.lean dynamically mirrors Lean.Environment and proves LCNF ABI identity at compile time,
// supporting Lean v4.33+ releases and RCs (v4.33..v4.99) while failing closed at compile time
// if any future Lean version changes Environment or extension internals incompatibly.
// Strictly fallback-only: runs only when EMISSARY_FRUGAL_FALLBACK is enabled, on a supported toolchain,
// and only after buildAlone(m) was killed by the memory watchdog.
export const FRUGAL_MAX_MB_DEFAULT = 2500
export function frugalSupportedToolchain(tc) {
  return typeof tc === "string" && /^leanprover\/lean4:v4\.(?:3[3-9]|[4-9]\d)\.\d+(?:-rc\d+)?$/.test(tc.trim())
}
export function frugalFallbackEnabled(env = process.env) {
  if (typeof env?.EMISSARY_FRUGAL_FALLBACK !== "string") return false
  const v = env.EMISSARY_FRUGAL_FALLBACK.trim()
  return v === "1" || v === "true"
}
export function frugalMaxMB(retryFootprintMB, env = process.env) {
  const raw = env?.FRUGAL_MAX_MB
  if (typeof raw === "string" && /^[1-9][0-9]{0,4}$/.test(raw.trim()) && Number(raw) <= 65536) return Number(raw)
  const limit = Number(retryFootprintMB) > 0 ? Number(retryFootprintMB) : 14336
  return Math.max(64, Math.min(FRUGAL_MAX_MB_DEFAULT, Math.floor(limit / 4)))
}
