/-
ModuleAxioms — the merge queue's axiom check (the tree's TengokuAxioms.lean), with the module of every offender in its output, so that the module can be dropped.

  lake env lean --run scripts/bump/ModuleAxioms.lean modules.txt        (in the tree, after the build; scripts/bump/tree_verify.py writes modules.txt)
  modules.txt: one module per line, exact names, with or without guillemets (`Tengoku.Lib.Foo.A-B`, `Tengoku.Lib.«2d»`; `listModuleName`): the declarations of exactly these modules are checked
  prints, for every declaration that rests on an axiom other than propext, Classical.choice, Quot.sound:
      AXIOM <TAB> module <TAB> declaration <TAB> the axioms, separated by spaces
  and last:   axioms: N declarations checked, M with non-standard axioms
  The exit status says only that the program ran (0): the offenders are in the output, and a log that has no `axioms:` line is a run that did not finish.

Gate 2 checks theorems; the tree checks every declaration (an instance made by `deriving Repr` on a Finset product rests on `lcProof`: lean-pool part 10, 2026-10-12).
The loop is TengokuAxioms.lean's, so the two agree on what is checked: every constant that is not internal and has no macro scopes.
-/
import Lean

open Lean

/-- A module name as a list spells it, `Tengoku.Lib.2d` or `Tengoku.Lib.«2d»`: split at the dots outside guillemets, every part a string component. `String.toName` reads a part that
is no identifier (`2d`, `A-B`) as no name at all and a part of digits (`1`) as a number, while a module's parts are strings: formal-conjectures' `Geometry.«2d»` made the axiom check die with
"trying to import module with anonymous name" (2026-11-07, run 42370333452), and the clash check left such a module out without a word. -/
def listModuleName (s : String) : Name := Id.run do
  -- split at the dots outside guillemets (`Lib.«1102.4662».A` has three parts), guillemets dropped
  let mut n : Name := Name.anonymous
  let mut part : String := ""
  let mut quoted := false
  for c in s.toList do
    if c == '«' then quoted := true
    else if c == '»' then quoted := false
    else if c == '.' && !quoted then
      n := Name.mkStr n part
      part := ""
    else part := part.push c
  return Name.mkStr n part

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def pushUnique (acc : Array Name) (a : Name) : Array Name :=
  if acc.contains a then acc else acc.push a

partial def collectNonStdAxioms (env : Environment) (active : NameSet) (n : Name) :
    StateM (Std.HashMap Name (Array Name)) (Array Name × Bool) := do
  if let some cached := (← get)[n]? then
    return (cached, false)
  if active.contains n then
    return (#[], true)
  let active' := active.insert n
  let stepExpr (e : Expr) (st : Array Name × Bool) :
      StateM (Std.HashMap Name (Array Name)) (Array Name × Bool) := do
    let mut (out, cyc) := st
    for c in e.getUsedConstants do
      let (sub, subCyc) ← collectNonStdAxioms env active' c
      cyc := cyc || subCyc
      for a in sub do
        out := pushUnique out a
    return (out, cyc)
  let (res, hitActive) ← match env.find? n with
    | none => pure (#[], false)
    | some (.axiomInfo _) =>
      pure (if allowed.contains n then #[] else #[n], false)
    | some (.quotInfo _) => pure (#[], false)
    | some (.defnInfo v) => do
      let st ← stepExpr v.type (#[], false)
      stepExpr v.value st
    | some (.thmInfo v) => do
      let st ← stepExpr v.type (#[], false)
      stepExpr v.value st
    | some (.opaqueInfo v) => do
      let st ← stepExpr v.type (#[], false)
      stepExpr v.value st
    | some (.ctorInfo v) =>
      stepExpr v.type (#[], false)
    | some (.recInfo v) =>
      stepExpr v.type (#[], false)
    | some (.inductInfo v) => do
      let mut (out, cyc) ← stepExpr v.type (#[], false)
      for ctor in v.ctors do
        let (sub, subCyc) ← collectNonStdAxioms env active' ctor
        cyc := cyc || subCyc
        for a in sub do
          out := pushUnique out a
      pure (out, cyc)
  if !hitActive then
    modify (·.insert n res)
  return (res, hitActive)

def check (mods : NameSet) : CoreM UInt32 := do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let mut bad := 0
  let mut checked := 0
  let mut memo : Std.HashMap Name (Array Name) := {}
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := moduleNames[idx.toNat]? | continue
    if !mods.contains m then continue
    if n.isInternal || n.hasMacroScopes then continue
    let ((extra, _), memo') := (collectNonStdAxioms env {} n).run memo
    memo := memo'
    checked := checked + 1
    if !extra.isEmpty then
      bad := bad + 1
      IO.println s!"AXIOM\t{m}\t{n}\t{" ".intercalate (extra.toList.map toString)}"
  IO.println s!"axioms: {checked} declarations checked, {bad} with non-standard axioms"
  return 0

/-- Trim leading and trailing whitespace without depending on Lean's String.trim vs String.trimAscii API changes. -/
private def trimWs (s : String) : String :=
  String.ofList (((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse)

unsafe def main (argv : List String) : IO UInt32 := do
  enableInitializersExecution
  let [file] := argv | IO.eprintln "usage: ModuleAxioms.lean <modules.txt>"; return 2
  let names := ((← IO.FS.lines file).toList.map trimWs).filter (· != "") |>.map listModuleName
  initSearchPath (← findSysroot)
  let env ← importModules (names.toArray.map fun m => { module := m }) {} (trustLevel := 0) (loadExts := false)
  let ctx : Core.Context := { fileName := "<ModuleAxioms>", fileMap := default, maxHeartbeats := 0 }
  let (code, _) ← (check (names.foldl (fun s m => s.insert m) {})).toIO ctx { env }
  return code
