import Lean

/-!
Cross-toolchain constant transfer, rewritten to run in `CoreM` and add declarations via
`Lean.addDecl` (the same primitive normal command elaboration uses) rather than manually
threading a bare `Kernel.Environment`. The original `lean4checker` `Environment.replay'`
(vendored in `Vendor/Replay.lean`) adds declarations to the kernel's constant map directly,
which the *kernel* accepts correctly, but does not update the newer async-elaboration
`VisibilityMap` that Lean's own name resolution consults — so a kernel-only replay is
kernel-sound but not citable by ordinary syntax afterward. Going through `Lean.addDecl`
keeps both in sync, because it's the actual code path every real declaration goes through.
-/

namespace TengokuImport

open Lean

private def isWittFamilyConst (c : Name) : Bool :=
  c == `WittVector || c == `TruncatedWittVector || c.getPrefix == `WittVector || c.getPrefix == `TruncatedWittVector

private def exprHasWittConst (e : Expr) : Bool :=
  (e.find? fun
    | .const c _ => isWittFamilyConst c
    | _ => false).isSome

private def tryAdaptInstArgs (fn : Expr) (c : Name) (us : List Level) (args : Array Expr) : MetaM (Option Expr) := do
  if !isWittFamilyConst c then return none
  let some ci := (← getEnv).find? c | return none
  if ci.levelParams.length != us.length then return none
  let mut ty := ci.instantiateTypeLevelParams us
  let mut idx := 0
  let mut outArgs : Array Expr := #[]
  let mut inserted := false
  while idx < args.size || ty.isForall do
    ty ← Meta.whnfD ty
    match ty with
    | .forallE _ bty body binfo =>
      let matchesArg ← if h : idx < args.size then
        Meta.withNewMCtxDepth do
          try
            let aty ← Meta.inferType args[idx]
            Meta.isDefEq aty bty
          catch _ => pure false
      else
        pure false
      if matchesArg then
        let a := args[idx]!
        outArgs := outArgs.push a
        ty := body.instantiate1 a
        idx := idx + 1
      else if binfo == .instImplicit then
        match (← try Meta.synthInstance? bty catch _ => pure none) with
        | some instVal =>
          outArgs := outArgs.push instVal
          ty := body.instantiate1 instVal
          inserted := true
        | none =>
          if idx == args.size then break else return none
      else
        if idx == args.size then break else return none
    | _ => break
  if inserted && idx == args.size then
    return some (mkAppN fn outArgs)
  return none

/-- Adapt cross-toolchain `Expr`s where `WittVector` / `TruncatedWittVector` gained `[Fact (Nat.Prime p)]`
and `[CommRing R]` `.instImplicit` parameters in Mathlib v4.38, synthesizing only missing instance arguments
from the enclosing binder `LocalContext` before handing the resulting term to Lean's kernel (`Lean.addDecl`). -/
def adaptCrossToolchainExpr (e : Expr) : CoreM Expr := do
  if !exprHasWittConst e then return e
  try
    Meta.MetaM.run' do
      Meta.transform e (post := fun sub => do
        sub.withApp fun fn args => do
          match fn with
          | .const c us =>
            match (← tryAdaptInstArgs fn c us args) with
            | some e' => return .done e'
            | none => return .done sub
          | _ => return .done sub)
  catch _ =>
    return e

local syntax (name := replayIfConst) "replay_if_const " ident " then " command " else " command : command
@[command_elab replayIfConst] private def elabReplayIfConst : Elab.Command.CommandElab
  | `(replay_if_const $c:ident then $t:command else $e:command) => do
    if (← getEnv).contains c.getId then Elab.Command.elabCommand t else Elab.Command.elabCommand e
  | _ => Elab.throwUnsupportedSyntax

replay_if_const Lean.InductiveVal.isReflexive then
private def mkInductiveType (ci : ConstantInfo) (ctors : List ConstantInfo) : InductiveType :=
  { name := ci.name
    type := ci.type
    ctors := ctors.map fun c => { name := c.name, type := c.type } }
else
private def mkInductiveType (ci : ConstantInfo) (ctors : List ConstantInfo) : InductiveType :=
  let iv := ci.inductiveVal!
  { name := ci.name
    type := ci.type
    ctors := ctors.map fun c => { name := c.name, type := c.type }
    isImpredicative := iv.isImpredicative
    isK := iv.isK
    hasProjections := iv.hasProjections
    hasEta := iv.hasEta
    hasLargeElim := iv.hasLargeElim }

private def recursorsCompatible (actual exported : RecursorVal) : Bool :=
  if actual == exported then true
  else
    -- Cross-toolchain replay from format 3.1.x into Lean >= v4.38: small-eliminating recursors
    -- have empty computation rules in v4.38 while 3.1.x exports carried them.
    actual.rules.isEmpty &&
    actual.name == exported.name &&
    actual.levelParams == exported.levelParams &&
    actual.type == exported.type &&
    actual.all == exported.all &&
    actual.numParams == exported.numParams &&
    actual.numIndices == exported.numIndices &&
    actual.numMotives == exported.numMotives &&
    actual.numMinors == exported.numMinors &&
    actual.k == exported.k &&
    actual.isUnsafe == exported.isUnsafe

structure ReplayState where
  remaining             : NameSet := {}
  pending               : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors    : NameSet := {}

abbrev ReplayM := ReaderT (Std.HashMap Name ConstantInfo) <| StateRefT ReplayState CoreM

def isTodo (name : Name) : ReplayM Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

mutual

partial def replayConstant (name : Name) : ReplayM Unit := do
  if ← isTodo name then
    let newConstants ← read
    let some ci := newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    if (← get).pending.contains name then
      match ci with
      | .defnInfo info =>
        let ty' ← adaptCrossToolchainExpr info.type
        let val' ← adaptCrossToolchainExpr info.value
        Lean.addDecl (Declaration.defnDecl { info with type := ty', value := val' })
      | .thmInfo info =>
        let env ← getEnv
        let mut skip := false
        if let some (.thmInfo info') := env.find? ci.name then
          if info.name == info'.name && info.type == info'.type &&
             info.levelParams == info'.levelParams && info.all == info'.all then
            skip := true
        if !skip then
          let ty' ← adaptCrossToolchainExpr info.type
          let val' ← adaptCrossToolchainExpr info.value
          Lean.addDecl (Declaration.thmDecl { info with type := ty', value := val' })
      | .axiomInfo info =>
        let ty' ← adaptCrossToolchainExpr info.type
        Lean.addDecl (Declaration.axiomDecl { info with type := ty' })
      | .opaqueInfo info =>
        let ty' ← adaptCrossToolchainExpr info.type
        let val' ← adaptCrossToolchainExpr info.value
        Lean.addDecl (Declaration.opaqueDecl { info with type := ty', value := val' })
      | .inductInfo info =>
        let lparams := info.levelParams
        let nparams := info.numParams
        let all ← info.all.mapM fun n => do
          let some ci := newConstants[n]? | unreachable!
          pure ci
        for o in all do
          modify fun s =>
            { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          let ctors ← ci.inductiveVal!.ctors.mapM fun n => do
            let some c := newConstants[n]? | unreachable!
            pure c
          pure (ci, ctors)
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types ← ctorInfo.mapM fun (ci, ctors) => do
          let ciTy ← adaptCrossToolchainExpr ci.type
          let ctors' ← ctors.mapM fun c => do
            let cTy ← adaptCrossToolchainExpr c.type
            pure (match c with | .ctorInfo cv => .ctorInfo { cv with type := cTy } | other => other)
          let ci' := match ci with | .inductInfo iv => .inductInfo { iv with type := ciTy } | other => other
          pure (mkInductiveType ci' ctors')
        Lean.addDecl (Declaration.inductDecl lparams nparams types false)
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        replayConstant `Eq
        Lean.addDecl Declaration.quotDecl
      modify fun s => { s with pending := s.pending.erase name }

partial def replayConstants (names : NameSet) : ReplayM Unit := do
  for n in names do replayConstant n

end

def checkPostponedConstructors : ReplayM Unit := do
  let env ← getEnv
  let newConstants ← read
  for ctor in (← get).postponedConstructors do
    match env.find? ctor, newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if !(info == info') then throwError "Invalid constructor {ctor}"
    | _, _ => throwError "No such constructor {ctor}"

def checkPostponedRecursors : ReplayM Unit := do
  let env ← getEnv
  let newConstants ← read
  for ctor in (← get).postponedRecursors do
    match env.find? ctor, newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if !(recursorsCompatible info info') then throwError "Invalid recursor {ctor}"
    | _, _ => throwError "No such recursor {ctor}"

/-- Replay `newConstants` directly into the ambient `CoreM` environment via `Lean.addDecl`,
so the result is citable by ordinary elaboration immediately afterward. -/
def replayIntoCoreEnv (newConstants : Std.HashMap Name ConstantInfo) : CoreM Unit := do
  let mut remaining : NameSet := {}
  for (n, ci) in newConstants.toList do
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  let go : ReplayM Unit := do
    replayConstant ``String
    replayConstant ``ByteArray
    replayConstant ``UInt8.ofNat
    for n in remaining do
      replayConstant n
    checkPostponedConstructors
    checkPostponedRecursors
  let _ ← StateRefT'.run (s := ({ remaining } : ReplayState)) (ReaderT.run go newConstants)

end TengokuImport
