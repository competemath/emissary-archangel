/- lean --run RollDump.lean <dir> <Module>
Every constant a module adds, together with the parts it was written as (modules `<Module>._frugal.p*`): one line
each, sorted: name, kind, universe parameters, structural hashes of the type and the value, and where it is in
the file (its declaration range, as Lean records it). Two dumps of the
same file, one compiled plainly and one as a chain of parts, must be identical. Also: the module's attribute and
extension entries are compared through their count per extension. -/
import Lean
open Lean

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value | .thmInfo v => some v.value | .opaqueInfo v => some v.value | _ => none

def ours (m : Name) (n : Name) : Bool := n == m || m.isPrefixOf n && (n.components.drop m.components.length).head? == some `_frugal

/-- Declaration- and attribute-level extension tables (excludes per-file bookkeeping tables that grow with part count). -/
def checkedExts : Std.HashSet String := Std.HashSet.ofList [
  "Lean.declRangeExt", "Lean.protectedExt", "Lean.noncomputableExt", "Lean.docStringExt",
  "reducibilityCore", "Lean.classExtension", "Lean.Meta.instanceExtension", "Lean.Meta.simpExtension",
  "_private.Lean.Structure.0.Lean.structureExt"]

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod] := args | throw <| IO.userError "usage: RollDump <dir> <Module>"
  let m := mod.toName
  initSearchPath (← findSysroot) [dir]
  enableInitializersExecution
  let env ← importModules #[{ module := m }] {} (loadExts := true)
  let mut lines : Array String := #[]
  let mut entries : Std.HashMap String Nat := {}
  for i in [0:env.header.moduleNames.size] do
    let mn := env.header.moduleNames[i]!
    unless ours m mn do continue
    let md := env.header.moduleData[i]!
    for c in md.constants do
      let v := (valueOf c).map (·.hash) |>.getD 0
      -- where the declaration is in the file, as written into the compiled file (line:column from-to)
      let r := match declRangeExt.find? env c.name with
        | some r => s!" @{r.range.pos.line}:{r.range.pos.column}-{r.range.endPos.line}:{r.range.endPos.column}/{r.selectionRange.pos.line}:{r.selectionRange.pos.column}"
        | none => ""
      -- the printed type and value too: binder names, which carry hygiene contexts, are not in `Expr.hash`
      let printed := mixHash (hash (toString c.type)) (hash ((valueOf c).map toString))
      lines := lines.push s!"{c.name} {kind c} {c.levelParams} {c.type.hash} {v} {printed}{r}"
    for (ext, es) in md.entries do
      let k := ext.toString
      if checkedExts.contains k then
        entries := entries.insert k (entries.getD k 0 + es.size)
  for (k, v) in entries.toArray.qsort (·.1 < ·.1) do
    lines := lines.push s!"entries {k} {v}"
  for l in lines.qsort (· < ·) do
    IO.println l
