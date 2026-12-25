#!/usr/bin/env python3
"""Turn a checkout of lean4export into `olean-export`: export ONE compiled module from its own files.

Stock lean4export imports the module and everything it imports, and keeps one table of every expression
it has printed; on a big library that is where the memory goes. A compiled module file is self-contained
data: it names the constants of other modules, it does not point into them. So one module can be read and
printed with nothing else loaded, and its CompactedRegion unmapped (`r.free`) before the next module starts.

Modes supported by the patched binary:
    <checkout>/.lake/build/bin/lean4export Foo.olean [Foo.olean.server Foo.olean.private] > Foo.ndjson
    <checkout>/.lake/build/bin/lean4export --batch LIST         # full proofs, tab-separated: <out.ndjson>\t<files...>
    <checkout>/.lake/build/bin/lean4export --gate2-batch LIST   # Gate 2 mode, tab-separated: <out.ndjson>\t<out.summary.json>\t<files...>
    <checkout>/.lake/build/bin/lean4export --imports LIST       # what each compiled file imports, as JSON lines

Idempotent: running twice on the same checkout is a clean no-op.
"""
import os
import sys

MAIN = '''import Export
open Lean

/-- Format one module's summary (`imports` + `constants` with `ConstantInfo.getUsedConstantsAsSet`)
for Gate 2's streaming corpus-closure stitcher (`emit_gate2_exports.py`). -/
def writeModuleSummary (path : System.FilePath) (mod : ModuleData) : IO Unit := do
  let imps := mod.imports.map fun i =>
    let parts := i.module.components.map (fun c => Json.str (c.toString (escape := false))) |>.toArray
    Json.mkObj [
      ("module", Json.str i.module.toString),
      ("unescaped", Json.str (i.module.toString (escape := false))),
      ("parts", Json.arr parts)
    ]
  let mut cArr : Array Json := #[]
  for ci in mod.constants do
    let used := ci.getUsedConstantsAsSet.toList.map (fun n => Json.str n.toString) |>.toArray
    cArr := cArr.push <| Json.mkObj [
      ("name", Json.str ci.name.toString),
      ("used", Json.arr used),
      ("isPartial", Json.bool ci.isPartial),
      ("isUnsafe", Json.bool ci.isUnsafe)
    ]
  let summary := Json.mkObj [
    ("imports", Json.arr imps),
    ("constants", Json.arr cArr)
  ]
  IO.FS.writeFile path (summary.compress ++ "\\n")

/-- Export one compiled module from its own files: `.olean`, then (for a module-system file) `.olean.server`
and `.olean.private`, whose last part holds every declaration in full. Nothing it imports is loaded.
Returns the mapped files, so a caller that is done with them can unmap them. -/
def exportOne (files : Array System.FilePath) (elideThmValues : Bool := false) (summaryOut : Option System.FilePath := none) : IO (Array CompactedRegion) := do
  let parts ← readModuleDataParts files
  let some (mod, _) := parts.back? | throw <| IO.userError "no module file given"
  if let some sp := summaryOut then
    writeModuleSummary sp mod
  let consts : Std.HashMap Name ConstantInfo := mod.constants.foldl (init := {}) fun m c => m.insert c.name c
  M.run (fun n => consts[n]?) do
    initState mod.constants ["--ignore-missing"]
    if elideThmValues then
      modify fun st => { st with elideThmValues := true }
    dumpMetadata
    for c in mod.constNames do
      -- `--batch` (for nanoda/splitter, elideThmValues=false) skips `partial` helpers; `--gate2-batch`
      -- (elideThmValues=true) retains `partial` defs (`._unsafe_rec` has `safety == .partial`) to match
      -- stock `lean4export --only-listed` and Gate 2's `ReplayCore`, while `dumpConstant` skips `isUnsafe`.
      if !elideThmValues && (consts[c]?.map (·.isPartial)).getD false then continue
      modify (fun st => { st with noMDataExprs := {} })
      dumpConstant c
  return parts.map (·.2)

/-- Many modules in one process, one after the other (full proof terms, for `splitter ingest-modules`).
Each line of `list` is tab-separated: the output file, then the module's files. A module's files are
unmapped before the next one is read, so memory stays at the size of one module however many there are. -/
unsafe def exportBatch (list : System.FilePath) : IO Unit := do
  for line in (← IO.FS.lines list) do
    let cols := line.splitOn "\\t"
    let some out := cols.head? | continue
    if out.isEmpty then continue
    let files := cols.tail.toArray.map System.FilePath.mk
    let regions ← IO.FS.withFile out .write fun h =>
      IO.withStdout (IO.FS.Stream.ofHandle h) (exportOne files)
    for r in regions.reverse do r.free

/-- Gate 2 per-module batch: each line of `list` is tab-separated:
`<out.ndjson>\\t<out.summary.json>\\t<Module.olean>[\\t<Module.olean.server>\\t<Module.olean.private>]`.
Writes full `getUsedConstantsAsSet` metadata (before proof elision) to `<out.summary.json>`, dumps
declarations with theorem values elided to `True.intro`, and frees every CompactedRegion immediately. -/
unsafe def exportGate2Batch (list : System.FilePath) : IO Unit := do
  for line in (← IO.FS.lines list) do
    match line.splitOn "\\t" with
    | out :: summary :: rest =>
      if out.isEmpty || summary.isEmpty || rest.isEmpty then continue
      let files := rest.toArray.map System.FilePath.mk
      let regions ← IO.FS.withFile out .write fun h =>
        IO.withStdout (IO.FS.Stream.ofHandle h) (exportOne files (elideThmValues := true) (summaryOut := some (System.FilePath.mk summary)))
      for r in regions.reverse do r.free
    | _ => continue

/-- The modules each compiled module imports: one JSON line per file named in `list`. -/
unsafe def importsBatch (list : System.FilePath) : IO Unit := do
  for file in (← IO.FS.lines list) do
    if file.isEmpty then continue
    let (mod, region) ← readModuleData file
    -- preserve guillemet boundaries (`Arxiv.«1102.4662».Main`) so dotted directory components never collide
    IO.println (Json.arr (mod.imports.map fun i => Json.str i.module.toString)).compress
    region.free

unsafe def main (args : List String) : IO Unit := do
  match args with
  | ["--imports", list] => importsBatch list
  | ["--batch", list] => exportBatch list
  | ["--gate2-batch", list] => exportGate2Batch list
  | [] => throw <| IO.userError "usage: lean4export <Module.olean> [<Module.olean.server> <Module.olean.private>] | --batch <list> | --gate2-batch <list> | --imports <list>"
  | fs => discard <| exportOne (fs.toArray.map System.FilePath.mk)
'''

EDITS = [
    ("structure Context where\n  env : Environment", "structure Context where\n  find? : Name → Option ConstantInfo"),
    ("def M.run (env : Environment) (act : M α) : IO α :=", "def M.run (find? : Name → Option ConstantInfo) (act : M α) : IO α :="),
    ("ReaderT.run (r := { env }) do", "ReaderT.run (r := { find? }) do"),
    ("def initState (env : Environment) (cliOptions : List String := []) : M Unit := do", "def initState (consts : Array ConstantInfo) (cliOptions : List String := []) : M Unit := do"),
    ("  for (_, constInfo) in env.constants do", "  for constInfo in consts do"),
]

STATE_FIELD_OLD = "structure State where\n"
STATE_FIELD_NEW = "structure State where\n  elideThmValues : Bool := false\n"

THM_OLD = """  | .thmInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    dumpObj [
      ("thm", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("value", ← dumpExpr val.value),"""

THM_NEW = """  | .thmInfo val => do
    dumpDeps val.type
    let value := if (← get).elideThmValues then Expr.const ``True.intro [] else val.value
    if !(← get).elideThmValues then dumpDeps val.value
    dumpObj [
      ("thm", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("value", ← dumpExpr value),"""


def patch_checkout(root_dir: str) -> str:
    root_real = os.path.realpath(root_dir)
    if not os.path.isdir(root_real):
        raise SystemExit(f"patch_lean4export: directory not found: {root_real}")
    export_path = os.path.realpath(os.path.join(root_real, "Export.lean"))
    main_path = os.path.realpath(os.path.join(root_real, "Main.lean"))
    if os.path.dirname(export_path) != root_real or os.path.dirname(main_path) != root_real:
        raise SystemExit("patch_lean4export: refusing symlink outside checkout root")
    if not os.path.isfile(export_path):
        raise SystemExit(f"patch_lean4export: Export.lean not found in {root_real}")

    with open(export_path, encoding="utf-8") as f:
        src = f.read()

    done = []
    if "find? : Name → Option ConstantInfo" not in src:
        for old, new in EDITS:
            if src.count(old) != 1:
                raise SystemExit(f"patch_lean4export: expected exactly one {old!r}, found {src.count(old)}")
            src = src.replace(old, new, 1)
        n = src.count("(← read).env.find?")
        if n == 0:
            raise SystemExit("patch_lean4export: no environment lookups found")
        src = src.replace("(← read).env.find?", "(← read).find?")
        if ".env" in src.replace("lake env", ""):
            raise SystemExit("patch_lean4export: an environment use is left over")
        done.append(f"{len(EDITS)} env edits ({n} lookups)")

    if "elideThmValues : Bool" not in src:
        if src.count(STATE_FIELD_OLD) != 1:
            raise SystemExit("patch_lean4export: `structure State where` not found exactly once")
        src = src.replace(STATE_FIELD_OLD, STATE_FIELD_NEW, 1)
        done.append("elideThmValues state")

    if "if (← get).elideThmValues then" not in src:
        if src.count(THM_OLD) != 1:
            raise SystemExit("patch_lean4export: `.thmInfo` anchor not found exactly once")
        src = src.replace(THM_OLD, THM_NEW, 1)
        done.append("thmInfo proof elision hook")

    with open(export_path, "w", encoding="utf-8") as f:
        f.write(src)

    old_main = ""
    if os.path.isfile(main_path):
        with open(main_path, encoding="utf-8") as f:
            old_main = f.read()
    if old_main != MAIN:
        with open(main_path, "w", encoding="utf-8") as f:
            f.write(MAIN)
        done.append("Main.lean")

    msg = "olean-export: " + (", ".join(done) if done else "already patched")
    print(msg)
    return msg


def main() -> None:
    target = os.environ.get("OLEAN_EXPORT_CHECKOUT") or (sys.argv[1] if len(sys.argv) > 1 else "")
    if not target:
        raise SystemExit("usage: patch_lean4export.py <lean4export-checkout> (or set OLEAN_EXPORT_CHECKOUT)")
    patch_checkout(target)


if __name__ == "__main__":
    main()
