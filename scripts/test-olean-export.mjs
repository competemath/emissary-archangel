// node scripts/test-olean-export.mjs — pure-Node unit, behavioral, mutant, and shadow-diff checks for Phase 3 per-module olean-export.
import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"
import {
  PER_MODULE_EXPORT_MODES,
  collectTools,
  oleanExportAction,
  oleanExportSupportedToolchain,
  parsePerModuleExportMode,
  patchFingerprint,
  resolvePerModuleExportMode,
  selectExporterForTools,
} from "./setup-tools.mjs"

const here = dirname(fileURLToPath(import.meta.url))
const STOCK_PATCH_SHA256 = "6b97bc97d34f8c0c63b0b0409b1d3dd8aebba2106abfa627c2780830458abb5a"

let bad = 0
const check = (name, ok, got = null) => {
  if (!ok) {
    bad++
    console.log("FAIL", name, got === null ? "" : JSON.stringify(got))
  } else {
    console.log("ok", name)
  }
}

check("PER_MODULE_EXPORT_MODES enumerates off, fallback, on, shadow", JSON.stringify(PER_MODULE_EXPORT_MODES) === JSON.stringify(["off", "fallback", "on", "shadow"]), PER_MODULE_EXPORT_MODES)
check(
  "parsePerModuleExportMode defaults empty/unset to off and accepts each valid mode",
  parsePerModuleExportMode(undefined) === "off" &&
    parsePerModuleExportMode(null) === "off" &&
    parsePerModuleExportMode("") === "off" &&
    parsePerModuleExportMode("  ") === "off" &&
    parsePerModuleExportMode("off") === "off" &&
    parsePerModuleExportMode("fallback") === "fallback" &&
    parsePerModuleExportMode("on") === "on" &&
    parsePerModuleExportMode(" shadow ") === "shadow",
)
check(
  "parsePerModuleExportMode rejects malformed or injected values",
  ["ON", "true", "false", "1", "auto", "on; id", "$(id)"].every((v) => parsePerModuleExportMode(v) === null),
)

// Toolchain support floor (>= v4.15) & mode resolution
check(
  "oleanExportSupportedToolchain requires Lean >= v4.15 and rejects older or malformed toolchains",
  oleanExportSupportedToolchain("leanprover/lean4:v4.15.0") &&
    oleanExportSupportedToolchain("leanprover/lean4:v4.34.0-rc2") &&
    oleanExportSupportedToolchain("leanprover/lean4:v4.35.0") &&
    oleanExportSupportedToolchain("leanprover/lean4:v5.0.0") &&
    !oleanExportSupportedToolchain("leanprover/lean4:v4.14.0") &&
    !oleanExportSupportedToolchain("leanprover/lean4:v4.3.0") &&
    !oleanExportSupportedToolchain("leanprover/lean4:v3.51.1") &&
    !oleanExportSupportedToolchain("") &&
    !oleanExportSupportedToolchain(null),
)
check(
  "resolvePerModuleExportMode preserves all 4 modes on >= v4.15 and downgrades fallback/on/shadow to off on < v4.15",
  (() => {
    const tc34 = "leanprover/lean4:v4.34.0-rc2"
    const tc08 = "leanprover/lean4:v4.8.0"
    return (
      PER_MODULE_EXPORT_MODES.every((m) => {
        const r = resolvePerModuleExportMode(m, tc34)
        return r.mode === m && r.downgraded === false
      }) &&
      ["fallback", "on", "shadow"].every((m) => {
        const r = resolvePerModuleExportMode(m, tc08)
        return r.mode === "off" && r.requested === m && r.downgraded === true
      }) &&
      resolvePerModuleExportMode("off", tc08).downgraded === false &&
      resolvePerModuleExportMode("invalid", tc34).mode === null
    )
  })(),
)

// Behavioral tests for toolsNow() exporter selection across off / on / fallback / shadow
{
  const TC = "leanprover/lean4:v4.34.0-rc2"
  const L4E_SHA = "1111111111111111111111111111111111111111"
  const OLE_SHA = "2222222222222222222222222222222222222222"
  const fakeExec = (cmd, args) => {
    const k = `${cmd} ${args.join(" ")}`
    if (k === "git -C /infra/l4e rev-parse HEAD") return Promise.resolve(`${L4E_SHA}\n`)
    if (k === "git -C /infra/ole rev-parse HEAD") return Promise.resolve(`${OLE_SHA}\n`)
    return Promise.resolve("")
  }
  const offTools = await collectTools({
    exec: fakeExec,
    toolchain: TC,
    ...selectExporterForTools({ mode: "off", l4eDir: "/infra/l4e", oleDir: "/infra/ole", oleExists: true, patchRecorded: "aaaaaaaaaaaa", olePatchRecorded: "bbbbbbbbbbbb" }),
  })
  const onTools = await collectTools({
    exec: fakeExec,
    toolchain: TC,
    ...selectExporterForTools({ mode: "on", l4eDir: "/infra/l4e", oleDir: "/infra/ole", oleExists: true, patchRecorded: "aaaaaaaaaaaa", olePatchRecorded: "bbbbbbbbbbbb" }),
  })
  const mixedTools = await collectTools({
    exec: fakeExec,
    toolchain: TC,
    ...selectExporterForTools({ mode: "fallback", l4eDir: "/infra/l4e", oleDir: "/infra/ole", oleExists: true, patchRecorded: "aaaaaaaaaaaa", olePatchRecorded: "bbbbbbbbbbbb" }),
  })
  check("selectExporterForTools: off mode records stock lean4export only", offTools.lean4export === "111111111111 + batch patch aaaaaaaaaaaa", offTools.lean4export)
  check("selectExporterForTools: on mode records olean-export even when stock L4E_DIR also exists", onTools.lean4export === "222222222222 + olean-export patch bbbbbbbbbbbb", onTools.lean4export)
  check(
    "selectExporterForTools: fallback/shadow records both producers when both checkouts exist",
    mixedTools.lean4export === "111111111111 + batch patch aaaaaaaaaaaa | 222222222222 + olean-export patch bbbbbbbbbbbb",
    mixedTools.lean4export,
  )
}

const fp = patchFingerprint("olean-export-v1")
const wantAction = (s) => (!s.binExists ? "build" : !s.gate2Batchable ? "rebuild-clean" : s.recorded && s.current && s.recorded.trim() !== s.current ? "rebuild-clean" : "reuse")
let allStates = true
for (const binExists of [false, true]) {
  for (const gate2Batchable of [false, true]) {
    for (const recorded of [null, "", fp, "ffffffffffff", `${fp}\n`]) {
      for (const current of [null, fp, "eeeeeeeeeeee"]) {
        allStates &&= oleanExportAction({ binExists, gate2Batchable, recorded, current }) === wantAction({ binExists, gate2Batchable, recorded, current })
      }
    }
  }
}
check("oleanExportAction matches truth table across all 60 cache states", allStates)

for (const [label, mutant] of [
  ["reusing binary without --gate2-batch", (s) => (!s.binExists ? "build" : s.recorded && s.current && s.recorded.trim() !== s.current ? "rebuild-clean" : "reuse")],
  ["ignoring patch fingerprint drift", (s) => (!s.binExists ? "build" : !s.gate2Batchable ? "rebuild-clean" : "reuse")],
]) {
  let caught = false
  for (const binExists of [false, true]) {
    for (const gate2Batchable of [false, true]) {
      for (const recorded of [null, fp, "ffffffffffff"]) {
        for (const current of [null, fp, "eeeeeeeeeeee"]) {
          caught ||= mutant({ binExists, gate2Batchable, recorded, current }) !== oleanExportAction({ binExists, gate2Batchable, recorded, current })
        }
      }
    }
  }
  check(`mutant caught: ${label}`, caught)
}

// Verify stock scripts/patch-lean4export.py is byte-for-byte untouched against its pinned SHA-256 baseline.
const stockPatchPath = join(here, "patch-lean4export.py")
const actualStockSha = existsSync(stockPatchPath) ? createHash("sha256").update(readFileSync(stockPatchPath)).digest("hex") : null
check("stock scripts/patch-lean4export.py matches pinned SHA-256 digest (byte-for-byte untouched)", actualStockSha === STOCK_PATCH_SHA256, actualStockSha)

// End-to-end behavioral + mutation test of emit_gate2_exports.py stitching & shadow `--diff-against` mode.
{
  const tmp = mkdtempSync(join(tmpdir(), "olean-export-node-test-"))
  try {
    const cacheDir = join(tmp, "cache")
    const outDir = join(tmp, "out")
    const stockDir = join(tmp, "stock")
    mkdirSync(cacheDir, { recursive: true })
    mkdirSync(outDir, { recursive: true })
    mkdirSync(stockDir, { recursive: true })

    const perModNdjson = [
      '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"lean":{"version":"4.34.0-rc2","githash":"0"},"format":{"version":"3.1.0"}}}',
      '{"in":1,"str":{"pre":0,"str":"Demo"}}',
      '{"in":2,"str":{"pre":1,"str":"thm1"}}',
      '{"in":3,"str":{"pre":0,"str":"x"}}',
      '{"ie":0,"sort":0}',
      '{"ie":1,"bvar":0}',
      '{"ie":2,"forallE":{"name":3,"type":0,"body":0,"binderInfo":"default"}}',
      '{"ie":3,"lam":{"name":3,"type":0,"body":1,"binderInfo":"default"}}',
      '{"thm":{"name":2,"levelParams":[],"type":2,"value":3,"all":[2]}}',
    ].join("\n") + "\n"
    writeFileSync(join(cacheDir, "Demo.Main.ndjson"), perModNdjson)

    // Stock export has full unelided proof term + alpha-renamed binder "y": shadow mode must pass with 0 diffs!
    const stockNdjson = perModNdjson.replace('"str":"x"', '"str":"y"')
    writeFileSync(join(stockDir, "Demo.Main.ndjson"), stockNdjson)
    writeFileSync(
      join(stockDir, "Demo.Main.names.json"),
      JSON.stringify({ names: ["Demo.thm1"], modules: ["Demo.Main"], moduleOf: { "Demo.thm1": "Demo.Main" }, deps: { "Demo.thm1": [] } }),
    )

    const passOut = execFileSync(
      "python3",
      [
        join(here, "olean-export", "emit_gate2_exports.py"),
        "--cache-dir",
        cacheDir,
        "--out-dir",
        outDir,
        "--target",
        "Demo.Main",
        "--roots",
        "Demo",
        "--diff-against",
        stockDir,
        "--from-cache-only",
      ],
      { encoding: "utf8" },
    )
    const report = JSON.parse(passOut.trim())
    check("behavioral shadow mode: emit_gate2_exports.py --diff-against passes with 0 diffs against alpha-renamed unelided stock export", report.exported === 1 && report.diffs.length === 0, report)

    // Mutate stock theorem statement type (`body:0` -> `body:1`, changing `Prop -> Prop` to `forall (y : Prop), y`): shadow mode MUST exit non-zero!
    writeFileSync(join(stockDir, "Demo.Main.ndjson"), stockNdjson.replace('"body":0,"binderInfo":"default"}}', '"body":1,"binderInfo":"default"}}'))
    let failedAsExpected = false
    try {
      execFileSync(
        "python3",
        [
          join(here, "olean-export", "emit_gate2_exports.py"),
          "--cache-dir",
          cacheDir,
          "--out-dir",
          outDir,
          "--target",
          "Demo.Main",
          "--roots",
          "Demo",
          "--diff-against",
          stockDir,
          "--from-cache-only",
        ],
        { stdio: "pipe" },
      )
    } catch {
      failedAsExpected = true
    }
    check("mutation caught: shadow --diff-against exits non-zero when theorem statement type differs", failedAsExpected)
  } finally {
    rmSync(tmp, { recursive: true, force: true })
  }
}

const setupSrc = readFileSync(join(here, "setup-source.mjs"), "utf8")
check(
  "setup-source.mjs caches olean-export separately under infra/olean-export/<TC_SLUG> and tracks .exporter-mode provenance",
  /join\(APP_ROOT, "infra", "olean-export", TC_SLUG\)/.test(setupSrc) &&
    /join\(APP_ROOT, "infra", "lean4export", TC_SLUG\)/.test(setupSrc) &&
    /EXPORTER_MODE_MARK = join\(EXPORTS, "\.exporter-mode"\)/.test(setupSrc) &&
    /resolvePerModuleExportMode\(/.test(setupSrc) &&
    /selectExporterForTools\(/.test(setupSrc),
)

process.exit(bad ? 1 : 0)
