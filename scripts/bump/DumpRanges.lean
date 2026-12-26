/-
DumpRanges.lean — emit `<olean>.ranges.json` from an already-compiled module `.olean`
(used after a bounded-memory `frugal` OOM rescue in `tolerant_build.py` so rescued modules keep
identical declaration-range sidecars for `records.py`, `bundle.py`, `shard_pack.py`, and `gate2_batch.py`).
-/
import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [modStr, oleanFile] := args | throw <| IO.userError "usage: DumpRanges MODULE OLEAN"
  unsafe enableInitializersExecution
  initSearchPath (← findSysroot)
  let modName := modStr.toName
  let env ← importModules #[{ module := modName, importAll := true }] {} (loadExts := true)
  let some modIdx := env.getModuleIdx? modName
    | throw <| IO.userError s!"module {modName} not found in imported environment"
  let entries := declRangeExt.getModuleEntries env modIdx
  let ranges := entries.map fun (n, r) =>
    Json.arr #[toJson n.toString, toJson r.range.pos.line, toJson r.range.endPos.line]
  IO.FS.writeFile (oleanFile ++ ".ranges.json") (Json.arr ranges).compress
