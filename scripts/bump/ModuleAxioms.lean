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

private def directDeps (env : Environment) (n : Name) : Array Name × Array Name :=
  let addExpr (e : Expr) (acc : Array Name) : Array Name :=
    e.getUsedConstants.foldl (fun a c => a.push c) acc
  match env.find? n with
  | none => (#[], #[])
  | some (.axiomInfo _) =>
    (if allowed.contains n then #[] else #[n], #[])
  | some (.quotInfo _) => (#[], #[])
  | some (.defnInfo v) => (#[], addExpr v.value (addExpr v.type #[]))
  | some (.thmInfo v) => (#[], addExpr v.value (addExpr v.type #[]))
  | some (.opaqueInfo v) => (#[], addExpr v.value (addExpr v.type #[]))
  | some (.ctorInfo v) => (#[], addExpr v.type #[])
  | some (.recInfo v) => (#[], addExpr v.type #[])
  | some (.inductInfo v) =>
    (#[], v.ctors.foldl (fun a c => a.push c) (addExpr v.type #[]))

/-- Iterative Tarjan SCC over the constant-dependency graph: every Lean inductive creates a cycle (`Ind -> Ind.ctor -> Ind`),
so naive cycle-skipping fails to memoize. Every constant in an SCC shares the exact same reachable non-standard axiom set,
computed once in reverse topological order in `O(|V| + |E|)` across the entire run. -/
def ensureAxiomsComputed (env : Environment) (root : Name)
    (memo0 : Std.HashMap Name (Array Name)) : Std.HashMap Name (Array Name) := Id.run do
  if memo0.contains root then
    return memo0
  let mut memo := memo0
  let mut nextIdx : Nat := 1
  let mut disc : Std.HashMap Name Nat := {}
  let mut low : Std.HashMap Name Nat := {}
  let mut onStack : NameSet := {}
  let mut sccStack : Array Name := #[]
  let mut ownMap : Std.HashMap Name (Array Name) := {}
  let mut depsMap : Std.HashMap Name (Array Name) := {}
  let mut frames : Array (Name × Array Name × Nat) := #[]

  let (own0, deps0) := directDeps env root
  disc := disc.insert root nextIdx
  low := low.insert root nextIdx
  nextIdx := nextIdx + 1
  onStack := onStack.insert root
  sccStack := sccStack.push root
  ownMap := ownMap.insert root own0
  depsMap := depsMap.insert root deps0
  frames := frames.push (root, deps0, 0)

  while !frames.isEmpty do
    let (v, deps, i) := frames.back!
    frames := frames.pop
    if h : i < deps.size then
      let w := deps[i]
      frames := frames.push (v, deps, i + 1)
      if memo.contains w then
        pure ()
      else if !disc.contains w then
        let (ownW, depsW) := directDeps env w
        disc := disc.insert w nextIdx
        low := low.insert w nextIdx
        nextIdx := nextIdx + 1
        onStack := onStack.insert w
        sccStack := sccStack.push w
        ownMap := ownMap.insert w ownW
        depsMap := depsMap.insert w depsW
        frames := frames.push (w, depsW, 0)
      else if onStack.contains w then
        let lv := low.getD v 0
        let dw := disc.getD w 0
        if dw < lv then
          low := low.insert v dw
    else
      let lv := low.getD v 0
      if !frames.isEmpty then
        let (parent, _, _) := frames.back!
        let lp := low.getD parent 0
        if lv < lp then
          low := low.insert parent lv
      if lv == disc.getD v 0 then
        let mut comp : Array Name := #[]
        let mut popping := true
        while popping && !sccStack.isEmpty do
          let u := sccStack.back!
          sccStack := sccStack.pop
          onStack := onStack.erase u
          comp := comp.push u
          if u == v then
            popping := false
        let mut compAxioms : Array Name := #[]
        let mut compSet : NameSet := {}
        for u in comp do
          for a in ownMap.getD u #[] do
            if !compSet.contains a then
              compSet := compSet.insert a
              compAxioms := compAxioms.push a
          for w in depsMap.getD u #[] do
            if let some sub := memo[w]? then
              for a in sub do
                if !compSet.contains a then
                  compSet := compSet.insert a
                  compAxioms := compAxioms.push a
        for u in comp do
          memo := memo.insert u compAxioms
  return memo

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
    memo := ensureAxiomsComputed env n memo
    let extra := memo.getD n #[]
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
