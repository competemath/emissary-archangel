/-
ModuleClashes — the names that two modules of the tree both declare: what `import Tengoku.All` stops at ("import A failed, environment already contains 'N' from B").

  lake env lean --run scripts/bump/ModuleClashes.lean OLEAN_ROOT modules.txt PREFIX      (in the tree, after the build)
  OLEAN_ROOT: where the oleans are (`.lake/build/lib/lean`); PREFIX: only modules under it are read (`Tengoku`)
  modules.txt: the NEW modules, one per line, as Lean spells them (`Tengoku.Lib.Foo.«A-B»`; a part with a dot, `«1102.4662»`, must keep its guillemets); tree_verify.py writes it (built.txt)
  prints, for every pair of modules that declare a common name where at least one of the two is new:
      CLASH <TAB> module <TAB> other module <TAB> how many names <TAB> the first of them
  and last:   clashes: P module pair(s), N name(s)
  The exit status says only that the program ran (0); a log without the `clashes:` line is a run that did not finish.

The factory builds a library in its own environment and the verify job builds each new module in the tree, but no module imports two libraries at once, so a library that vendors a
copy of another (lean-pool's PFR/AddCombi/... against the tree's AddCombi) was first found by the merge queue, one part at a time (lean-pool part 10, 2026-10-12: the notation
`Indicator.«term𝟭_[_]»` is declared by both). Reading the declared names of every module (ModuleData.constNames, no import: an import stops at the first clash) finds every clash at once.
Not every duplicate is an error: `importModules` (Lean.Environment, `subsumesInfo`) lets two modules declare a constant of the same name when the two have the same type and universe
parameters and are both theorems (their proofs need not match), or a theorem and the axiom a theorem becomes. Lean makes such duplicates itself: `f.eq_1` and `f.congr_simp` are generated
where they are first used, so two modules that do not import each other each hold one. This program applies the same rule (the first run of the check, on lean-pool, flagged 155 modules,
most of them over those); every other duplicate (a definition, an instance, a notation, a structure, a theorem with another type) is what stops the import.
-/
import Lean

open Lean

/-- Arities of core `Init.Prelude` `Prop`-forming constants so `isPropCheap` works without loading external oleans. -/
private def builtinPropArity : Name → Option Nat
  | ``Eq => some 3
  | ``HEq => some 4
  | ``Iff => some 2
  | ``And => some 2
  | ``Or => some 2
  | ``Not => some 1
  | ``Ne => some 3
  | ``Exists => some 2
  | ``True => some 0
  | ``False => some 0
  | `LE.le => some 4
  | `LT.lt => some 4
  | `Membership.mem => some 4
  | `HasSubset.Subset => some 4
  | _ => none

/-- Rough, pure proposition check mirroring `Lean.Environment.subsumesInfo.isPropCheap` (Lean v4.38):
checks if `ty = ∀ ..., p xs...` where `p : ∀ args..., Prop` with `xs.length == args.length`. -/
def isPropCheap (find? : Name → Option ConstantInfo) (ty : Expr) : Bool := Id.run do
  let mut ty := ty
  while ty.isForall do
    let .forallE (body := body) .. := ty | return false
    ty := body
  let .const n .. := ty.getAppFn | return false
  let nargs := ty.getAppNumArgs
  if let some req := builtinPropArity n then
    return nargs == req
  let some decl := find? n | return false
  let mut p := decl.type
  for _ in [0:nargs] do
    let .forallE (body := body) .. := p | return false
    p := body
  p.isProp

/-- Lean's own rule for a constant that two modules declare (`subsumesInfo` in Lean/Environment.lean, v4.38):
the same name, type and universe parameters, and theorem/theorem, theorem/axiom, or (when BOTH modules are
`module`-system builds where theorems are exported as `.axiomInfo` in the public `.olean`) safe axiom/axiom
whose type passes `isPropCheap`. Non-`module` literal `axiom` pairs remain rejected (CodeRabbit, emissary#41). -/
def subsumes (find? : Name → Option ConstantInfo) (a : ConstantInfo) (aIsMod : Bool) (b : ConstantInfo) (bIsMod : Bool) : Bool :=
  a.name == b.name && a.type == b.type && a.levelParams == b.levelParams &&
    match a, b with
    | .thmInfo x, .thmInfo y => x.all == y.all
    | .thmInfo x, .axiomInfo y => x.all == [y.name] && !y.isUnsafe
    | .axiomInfo x, .axiomInfo y => aIsMod && bIsMod && !x.isUnsafe && !y.isUnsafe && isPropCheap find? x.type
    | _, _ => false

partial def oleans (rootLen : Nat) (dir : System.FilePath) (acc : Array (Name × System.FilePath)) : IO (Array (Name × System.FilePath)) := do
  let mut acc := acc
  for e in (← dir.readDir) do
    let p := e.path
    if (← p.isDir) then
      acc ← oleans rootLen p acc
    else if p.extension == some "olean" then
      let some stem := p.fileStem | continue
      -- the module is the path below the root: its directories, then the file's stem (no string slicing: those functions changed between Lean versions)
      let dirs := ((p.parent.getD (System.FilePath.mk ".")).components).drop rootLen
      acc := acc.push ((dirs ++ [stem]).foldl (fun n c => Name.mkStr n c) Name.anonymous, p)
  return acc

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

/-- Trim leading and trailing whitespace without depending on Lean's String.trim vs String.trimAscii API changes. -/
private def trimWs (s : String) : String :=
  String.ofList (((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse)

def main (argv : List String) : IO UInt32 := do
  let [root, file, pre] := argv | IO.eprintln "usage: ModuleClashes.lean OLEAN_ROOT modules.txt PREFIX"; return 2
  let initEnv ← try
    initSearchPath (← findSysroot)
    importModules #[{ module := `Init.Prelude }] {} (loadExts := false)
  catch _ =>
    mkEmptyEnvironment
  let newMods : NameSet := ((← IO.FS.lines file).toList.map trimWs).filter (· != "") |>.foldl (fun s m => s.insert (listModuleName m)) {}
  let prefixName := pre.toName
  let rootPath := System.FilePath.mk root
  let all ← oleans rootPath.components.length rootPath #[]
  let files := all.filter fun (m, _) => prefixName.isPrefixOf m
  let mut owner : Std.HashMap Name (Nat × ConstantInfo × Bool) := {}
  -- (earlier module, later module) -> (how many names, the first)
  let mut pairs : Std.HashMap (Nat × Nat) (Nat × Name) := {}
  for i in [0:files.size] do
    let (data, _) ← readModuleData files[i]!.2
    let iIsMod := data.isModule
    for n in data.constNames, ci in data.constants do
      match owner[n]? with
      | some (j, prev, jIsMod) =>
        let find? (k : Name) : Option ConstantInfo :=
          match initEnv.find? k with
          | some c => some c
          | none => (owner[k]?).map fun (_, c, _) => c
        if i != j && !(subsumes find? ci iIsMod prev jIsMod || subsumes find? prev jIsMod ci iIsMod) && (newMods.contains files[i]!.1 || newMods.contains files[j]!.1) then
          pairs := pairs.insert (j, i) (match pairs[(j, i)]? with | some (c, f) => (c + 1, f) | none => (1, n))
      | none => owner := owner.insert n (i, ci, iIsMod)
  let mut names := 0
  for ((j, i), (c, f)) in pairs.toList do
    names := names + c
    IO.println s!"CLASH\t{files[i]!.1}\t{files[j]!.1}\t{c}\t{f}"
  IO.println s!"clashes: {pairs.size} module pair(s), {names} name(s)"
  return 0
