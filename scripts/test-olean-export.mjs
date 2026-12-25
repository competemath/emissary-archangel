// node scripts/test-olean-export.mjs — pure-Node unit, behavioral, mutant, and shadow-diff checks for Phase 3 per-module olean-export.
import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"
import {
  PER_MODULE_EXPORT_MODES,
  PLAIN_COMPONENT,
  collectTools,
  exportsProvenanceMatches,
  modulesNeedingPerModuleExport,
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
  "oleanExportSupportedToolchain requires full release or -rcN Lean >= v4.15 and rejects older, nightly, or malformed toolchains",
  oleanExportSupportedToolchain("leanprover/lean4:v4.15.0") &&
    oleanExportSupportedToolchain("leanprover/lean4:v4.34.0-rc2") &&
    oleanExportSupportedToolchain("leanprover/lean4:v4.35.0") &&
    oleanExportSupportedToolchain("v4.15.0-rc1") &&
    oleanExportSupportedToolchain("leanprover/lean4:v5.0.0") &&
    !oleanExportSupportedToolchain("leanprover/lean4:v4.14.0") &&
    !oleanExportSupportedToolchain("leanprover/lean4:v4.3.0") &&
    !oleanExportSupportedToolchain("leanprover/lean4:v3.51.1") &&
    !oleanExportSupportedToolchain("leanprover/lean4:nightly-2026-01-01") &&
    !oleanExportSupportedToolchain("leanprover/lean4:nightly-2026-01-01:v4.34.0") &&
    !oleanExportSupportedToolchain("foo/leanprover/lean4:v4.34.0") &&
    !oleanExportSupportedToolchain("prefix:v4.34.0") &&
    !oleanExportSupportedToolchain("leanprover/lean4:v4.34.0-extra") &&
    !oleanExportSupportedToolchain("leanprover/lean4:v4.34.0-beta1") &&
    !oleanExportSupportedToolchain("v4.34.0+dirty") &&
    !oleanExportSupportedToolchain("leanprover/lean4:v4.34.0 garbage") &&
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

// Behavioral tests for `.exporter-mode` cache reuse vs regeneration AND shared V8 Unicode component escaping.
{
  const tmp = mkdtempSync(join(tmpdir(), "olean-export-provenance-"))
  try {
    const exportsDir = join(tmp, "exports")
    const markPath = join(exportsDir, ".exporter-mode")
    mkdirSync(exportsDir, { recursive: true })
    writeFileSync(join(exportsDir, "Demo.Main.names.json"), "{}")
    writeFileSync(join(exportsDir, "Demo.Main.ndjson"), "{}\n")
    writeFileSync(join(exportsDir, "Demo.Partial.names.json"), "{}")

    // 1. Missing `.exporter-mode` marker -> must regenerate even when `.names.json` + `.ndjson` exist
    check(
      "provenance cache: missing .exporter-mode triggers regeneration of existing exports",
      !exportsProvenanceMatches(markPath, "per-module") &&
        JSON.stringify(
          modulesNeedingPerModuleExport({
            modules: ["Demo.Main", "Demo.Unbuilt"],
            isBuilt: (m) => m !== "Demo.Unbuilt",
            exportsDir,
            exporterModeMarkPath: markPath,
            requireNames: true,
          }),
        ) === JSON.stringify(["Demo.Main"]),
    )

    // 1b. Unreadable `.exporter-mode` path (e.g., a directory where `existsSync` is true but `readFileSync` throws EISDIR) -> returns false instead of throwing
    mkdirSync(markPath, { recursive: true })
    check(
      "provenance cache: unreadable .exporter-mode (EISDIR) returns false cleanly instead of throwing",
      !exportsProvenanceMatches(markPath, "per-module"),
    )
    rmSync(markPath, { recursive: true, force: true })

    // 2. Mismatched `.exporter-mode` (`off` from a prior stock run) -> must regenerate
    writeFileSync(markPath, "off\n")
    check(
      "provenance cache: mismatched .exporter-mode ('off') triggers regeneration under per-module=on",
      !exportsProvenanceMatches(markPath, "per-module") &&
        JSON.stringify(
          modulesNeedingPerModuleExport({
            modules: ["Demo.Main"],
            isBuilt: () => true,
            exportsDir,
            exporterModeMarkPath: markPath,
            requireNames: true,
          }),
        ) === JSON.stringify(["Demo.Main"]),
    )

    // 3. Matching `.exporter-mode` (`per-module`) -> reuses complete exports and schedules only incomplete modules
    writeFileSync(markPath, "per-module\n")
    check(
      "provenance cache: matching .exporter-mode ('per-module') reuses complete exports and exports only missing files",
      exportsProvenanceMatches(markPath, "per-module") &&
        JSON.stringify(
          modulesNeedingPerModuleExport({
            modules: ["Demo.Main", "Demo.Partial", "Demo.Unbuilt"],
            isBuilt: (m) => m !== "Demo.Unbuilt",
            exportsDir,
            exporterModeMarkPath: markPath,
            requireNames: true,
          }),
        ) === JSON.stringify(["Demo.Partial"]),
    )

    // 4. Shared V8 Unicode PLAIN_COMPONENT parity between setup-tools.mjs and export_modules.py / emit_gate2_exports.py
    const samples = [
      ["Arxiv", "1102.4662", "Main"],
      ["Foo'?", "Bar!"],
      ["Algèbre", "100%", "α_1", "𞤀𞤤𞤬𞤢"],
    ]
    const jsEscaped = samples.map((parts) => parts.map((c) => (PLAIN_COMPONENT.test(c) ? c : `«${c}»`)).join("."))
    const pyOut = execFileSync(
      "python3",
      [
        "-c",
        [
          "import json, sys",
          "sys.path.insert(0, sys.argv[1])",
          "from export_modules import classify_non_ascii_components, escaped_module_of_parts",
          "from emit_gate2_exports import lean_name_to_str",
          "samples = json.loads(sys.argv[2])",
          "classify_non_ascii_components(c for p in samples for c in p)",
          "def to_node(parts):",
          "    n = None",
          "    for c in parts: n = ('s', n, c)",
          "    return n",
          "print(json.dumps({'mods': [escaped_module_of_parts(p) for p in samples], 'names': [lean_name_to_str(to_node(p)) for p in samples]}))",
        ].join("\n"),
        join(here, "olean-export"),
        JSON.stringify(samples),
      ],
      { encoding: "utf8" },
    )
    const pyParsed = JSON.parse(pyOut.trim())
    check(
      "shared Unicode PLAIN_COMPONENT: export_modules.py and lean_name_to_str match setup-source.mjs across ASCII, guillemet, and newer Unicode scripts",
      JSON.stringify(pyParsed.mods) === JSON.stringify(jsEscaped) && JSON.stringify(pyParsed.names) === JSON.stringify(jsEscaped),
      { py: pyParsed, js: jsEscaped },
    )
  } finally {
    rmSync(tmp, { recursive: true, force: true })
  }
}

const setupSrc = readFileSync(join(here, "setup-source.mjs"), "utf8")
check(
  "setup-source.mjs caches olean-export separately under infra/olean-export/<TC_SLUG> and delegates provenance checks to modulesNeedingPerModuleExport",
  /join\(APP_ROOT, "infra", "olean-export", TC_SLUG\)/.test(setupSrc) &&
    /join\(APP_ROOT, "infra", "lean4export", TC_SLUG\)/.test(setupSrc) &&
    /EXPORTER_MODE_MARK = join\(EXPORTS, "\.exporter-mode"\)/.test(setupSrc) &&
    /modulesNeedingPerModuleExport\(/.test(setupSrc) &&
    /resolvePerModuleExportMode\(/.test(setupSrc) &&
    /selectExporterForTools\(/.test(setupSrc),
)

process.exit(bad ? 1 : 0)
