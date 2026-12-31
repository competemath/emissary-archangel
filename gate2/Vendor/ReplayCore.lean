import Lean
import Vendor.Importer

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

/-- Redirect package-suffixed auto-named Mathlib instances (`Foo.instBar_mathlib`) to Tengoku's
reseeded package suffix (`Foo.instBar_tengoku`) or upstreamed Lean core name (`Foo.instBar`) when
the `_mathlib` spelling is absent from `env`. -/
def resolveMissingConstName (env : Environment) (c : Name) : Name :=
  if (env.find? c).isSome then c
  else
    match c with
    | .str pre s =>
      if s.endsWith "_mathlib" then
        let cTengoku := Name.str pre (s.replace "_mathlib" "_tengoku")
        if (env.find? cTengoku).isSome then cTengoku
        else
          let cBare := Name.str pre (s.replace "_mathlib" "")
          if (env.find? cBare).isSome then cBare else c
      else c
    | _ => c

private def metaChecksOk (e : Expr) : MetaM Bool := do
  try
    Meta.check e
    return true
  catch _ =>
    return false

private partial def withOldClassInsts (pairs : Array (Expr × Expr)) (idx : Nat := 0)
    (fvars : Array Expr := #[]) (vals : Array Expr := #[])
    (k : Array Expr → Array Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  if h : idx < pairs.size then
    let (v, ty) := pairs[idx]
    Meta.withLocalDecl (Name.num `_g2i idx) .instImplicit ty fun fv => do
      Meta.resetSynthInstanceCache
      withOldClassInsts pairs (idx + 1) (fvars.push fv) (vals.push v) k
  else
    k fvars vals

/-- General cross-toolchain application adapter for Mathlib constants whose typeclass binders
were relaxed (`CommSemiring -> Semiring`, `AddZeroClass -> Add`), added (`[Fact p.Prime]`, `[SMul R A]`),
removed/unbundled (`RingHom.ker`, `Ideal.mem_map_of_mem`), reordered, or whose `Set` carrier changed
from `X → Prop` to `structure Set X` (`Set.ofPred`). Every adapted term is validated by `Meta.check`
and subsequently kernel-checked by `Lean.addDecl`. -/
private def tryAdaptGeneralApp (candC : Name) (us : List Level) (args : Array Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let some ci := env.find? candC | return none
  if ci.levelParams.length == us.length then
    let direct := mkAppN (.const candC us) args
    if (← metaChecksOk direct) then return some direct
  let mut oldInsts : Array (Expr × Expr) := #[]
  let mut rem : Array (Expr × Option Expr) := #[]
  for a in args do
    let info ← try
      let aty ← Meta.inferType a
      let isCls := (← Meta.isClass? aty).isSome
      pure (some (aty, isCls))
    catch _ =>
      pure none
    match info with
    | some (aty, true) => oldInsts := oldInsts.push (a, aty)
    | some (aty, false) => rem := rem.push (a, some aty)
    | none => rem := rem.push (a, none)
  withOldClassInsts oldInsts 0 #[] #[] fun fvars vals =>
    Meta.withNewMCtxDepth do
      let lvls ← if ci.levelParams.length == us.length then pure us else Meta.mkFreshLevelMVars ci.levelParams.length
      let mut ty := ci.instantiateTypeLevelParams lvls
      let mut vIdx := 0
      let mut outArgs : Array Expr := #[]
      let mut deferred : Array (Expr × Expr) := #[]
      let mut aborted := false
      while !aborted do
        ty ← Meta.whnfD ty
        match ty with
        | .forallE _ bty body binfo =>
          let bIsClass ← if binfo == .instImplicit then pure true else
            try pure (← Meta.isClass? bty).isSome catch _ => pure false
          if bIsClass then
            if vIdx == rem.size && binfo != .instImplicit then
              break
            if vIdx < rem.size && rem[vIdx]!.2.isNone then
              vIdx := vIdx + 1
            let btyInst ← instantiateMVars bty
            let imm ← if !btyInst.hasExprMVar then
              try Meta.synthInstance? btyInst catch _ => pure none
            else
              pure none
            match imm with
            | some instVal =>
              outArgs := outArgs.push instVal
              ty := body.instantiate1 instVal
            | none =>
              if vIdx == rem.size && outArgs.size >= args.size then
                break
              let m ← Meta.mkFreshExprMVar (some bty)
              deferred := deferred.push (m, bty)
              outArgs := outArgs.push m
              ty := body.instantiate1 m
          else
            if h : vIdx < rem.size then
              let (a, atyOpt) := rem[vIdx]
              match atyOpt with
              | some aty =>
                let okDirect ← try Meta.isDefEq aty bty catch _ => pure false
                if okDirect then
                  outArgs := outArgs.push a
                  ty := body.instantiate1 a
                  vIdx := vIdx + 1
                else
                  let setAdapted ← if env.contains `Set.ofPred then
                    try
                      let aSet ← Meta.mkAppM `Set.ofPred #[a]
                      let aSetTy ← Meta.inferType aSet
                      if (← Meta.isDefEq aSetTy bty) then pure (some aSet) else pure none
                    catch _ => pure none
                  else pure none
                  match setAdapted with
                  | some aSet =>
                    outArgs := outArgs.push aSet
                    ty := body.instantiate1 aSet
                    vIdx := vIdx + 1
                  | none =>
                    -- Unbundled FunLike carrier type `{F : Type*}` dropped in v4.38: skip `F` if `rem[vIdx + 1]` matches `bty`
                    let aIsSort := (← Meta.whnfD aty).isSort
                    if aIsSort && vIdx + 1 < rem.size then
                      let (a2, aty2Opt) := rem[vIdx + 1]!
                      let okSkip ← match aty2Opt with
                        | some aty2 => try Meta.isDefEq aty2 bty catch _ => pure false
                        | none => pure false
                      if okSkip then
                        outArgs := outArgs.push a2
                        ty := body.instantiate1 a2
                        vIdx := vIdx + 2
                      else if binfo != .default && (← Meta.whnfD bty).isSort then
                        let m ← Meta.mkFreshExprMVar (some bty)
                        outArgs := outArgs.push m
                        ty := body.instantiate1 m
                      else
                        aborted := true
                    else if binfo != .default && (← Meta.whnfD bty).isSort then
                      let m ← Meta.mkFreshExprMVar (some bty)
                      outArgs := outArgs.push m
                      ty := body.instantiate1 m
                    else
                      aborted := true
              | none =>
                -- Broken proof argument (e.g. vanished `Foo._proof_1`): if `bty : Prop` is a definitional equality `lhs = rhs`, close by `Eq.refl`
                let reflOpt ← try
                  if (← Meta.inferType bty).isProp then
                    let btyW ← Meta.whnf (← instantiateMVars bty)
                    match btyW.eq? with
                    | some (_, lhs, rhs) =>
                      if (← Meta.isDefEq lhs rhs) then some <$> Meta.mkEqRefl lhs else pure none
                    | none => pure none
                  else pure none
                catch _ => pure none
                match reflOpt with
                | some prf =>
                  outArgs := outArgs.push prf
                  ty := body.instantiate1 prf
                  vIdx := vIdx + 1
                | none => aborted := true
            else
              break
        | _ => break
      if aborted || vIdx != rem.size then
        return none
      for (m, clsTy) in deferred do
        if !(← m.mvarId!.isAssigned) then
          let clsTy' ← instantiateMVars clsTy
          let some instVal ← (try Meta.synthInstance? clsTy' catch _ => pure none) | return none
          m.mvarId!.assign instVal
      let cand := (← instantiateMVars (mkAppN (.const candC lvls) outArgs)).replaceFVars fvars vals
      if cand.hasExprMVar || cand.hasLevelMVar then
        return none
      if !(← metaChecksOk cand) then
        return none
      return some cand

/-- Adapt cross-toolchain `Expr`s where Mathlib v4.35..v4.38 relaxed/added/unbundled typeclass or
universe parameters, renamed `_mathlib` instances, or converted `Set` from predicate to structure. -/
def adaptCrossToolchainExpr (e : Expr) : CoreM Expr := do
  try
    Meta.MetaM.run' do
      if (← metaChecksOk e) then return e
      Meta.transform e (post := fun sub => do
        if !sub.isApp then
          match sub with
          | .const c us =>
            let c' := resolveMissingConstName (← getEnv) c
            return .done (if c' == c then sub else .const c' us)
          | _ => return .done sub
        sub.withApp fun fn args => do
          match fn with
          | .const c us =>
            let env ← getEnv
            let c0 := resolveMissingConstName env c
            let sub0 := if c0 == c then sub else mkAppN (.const c0 us) args
            if (← metaChecksOk sub0) then
              return .done sub0
            if let some altC := compatFallbackTable[c0]? then
              if let some altCi := env.find? altC then
                if altCi.levelParams.length == us.length then
                  let altSub := mkAppN (.const altC us) args
                  if (← metaChecksOk altSub) then
                    return .done altSub
            if let some adapted ← tryAdaptGeneralApp c0 us args then
              return .done adapted
            if let some altC := compatFallbackTable[c0]? then
              if let some adaptedAlt ← tryAdaptGeneralApp altC us args then
                return .done adaptedAlt
            return .done sub0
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
        try
          Lean.addDecl (Declaration.defnDecl info)
        catch _ =>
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
          try
            Lean.addDecl (Declaration.thmDecl info)
          catch _ =>
            let ty' ← adaptCrossToolchainExpr info.type
            let val' ← adaptCrossToolchainExpr info.value
            Lean.addDecl (Declaration.thmDecl { info with type := ty', value := val' })
      | .axiomInfo info =>
        try
          Lean.addDecl (Declaration.axiomDecl info)
        catch _ =>
          let ty' ← adaptCrossToolchainExpr info.type
          Lean.addDecl (Declaration.axiomDecl { info with type := ty' })
      | .opaqueInfo info =>
        try
          Lean.addDecl (Declaration.opaqueDecl info)
        catch _ =>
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
        let rawTypes := ctorInfo.map fun (ci, ctors) => mkInductiveType ci ctors
        try
          Lean.addDecl (Declaration.inductDecl lparams nparams rawTypes false)
        catch _ =>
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
