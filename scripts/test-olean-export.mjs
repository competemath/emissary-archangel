// node scripts/test-olean-export.mjs — pure-Node unit, mutant, and wiring checks for Phase 3 per-module olean-export.
import { existsSync, readFileSync } from "node:fs"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"
import { PER_MODULE_EXPORT_MODES, oleanExportAction, parsePerModuleExportMode, patchFingerprint } from "./setup-tools.mjs"

const here = dirname(fileURLToPath(import.meta.url))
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

const setupSrc = readFileSync(join(here, "setup-source.mjs"), "utf8")
check(
  "setup-source.mjs caches olean-export separately under infra/olean-export/<TC_SLUG>",
  /join\(APP_ROOT, "infra", "olean-export", TC_SLUG\)/.test(setupSrc) && /join\(APP_ROOT, "infra", "lean4export", TC_SLUG\)/.test(setupSrc),
)
check(
  "setup-source.mjs preserves stock patch-lean4export.py untouched and wires all 4 modes (off, fallback, on, shadow)",
  existsSync(join(here, "patch-lean4export.py")) &&
    existsSync(join(here, "olean-export", "patch_lean4export.py")) &&
    existsSync(join(here, "olean-export", "emit_gate2_exports.py")) &&
    existsSync(join(here, "olean-export", "export_modules.py")) &&
    existsSync(join(here, "build-olean-export.sh")) &&
    /PER_MODULE_EXPORT === "on"/.test(setupSrc) &&
    /PER_MODULE_EXPORT === "fallback"/.test(setupSrc) &&
    /PER_MODULE_EXPORT === "shadow"/.test(setupSrc) &&
    /EMISSARY_OLEAN_GATE2_JOB/.test(setupSrc),
)

process.exit(bad ? 1 : 0)
