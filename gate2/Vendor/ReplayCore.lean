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
  else if c == `integralClosure.AlgebraIsIntegral && (env.find? `integralClosure.algebraIsIntegral).isSome then
    `integralClosure.algebraIsIntegral
  else if c == `Abelianization.commGroup && (env.find? `Abelianization.instCommGroup).isSome then
    `Abelianization.instCommGroup
  else
    let sFull := c.toString
    if sFull.startsWith "PresheafOfModules." then
      let cPm := ("PresheafOfModulesOfCommRing." ++ sFull.drop "PresheafOfModules.".length).toName
      if (env.find? cPm).isSome then cPm else c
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

private def tryCoerceArg (env : Environment) (a : Expr) (bty : Expr) : MetaM (Option Expr) := do
  let btyHead := (← Meta.whnfD (← instantiateMVars bty)).getAppFn
  let coercer? : Option Name := match btyHead with
    | .const `Set _ => some `Set.ofPred
    | .const `NullMeasurableSet _ => some `MeasurableSet.nullMeasurableSet
    | .const `RingHom _ => some `RingHomClass.toRingHom
    | .const `RingEquiv _ => if env.contains `RingEquiv.ofClass then some `RingEquiv.ofClass else some `RingEquivClass.toRingEquiv
    | .const `MonoidHom _ => some `MonoidHomClass.toMonoidHom
    | .const `MonoidWithZeroHom _ => some `MonoidWithZeroHomClass.toMonoidWithZeroHom
    | .const `MulEquiv _ => if env.contains `MulEquiv.ofClass then some `MulEquiv.ofClass else some `MulEquivClass.toMulEquiv
    | .const `AddMonoidHom _ => some `AddMonoidHomClass.toAddMonoidHom
    | .const `AddEquiv _ => if env.contains `AddEquiv.ofClass then some `AddEquiv.ofClass else some `AddEquivClass.toAddEquiv
    | .const `AlgHom _ => if env.contains `AlgHom.ofClass then some `AlgHom.ofClass else some `AlgHomClass.toAlgHom
    | .const `AlgEquiv _ => if env.contains `AlgEquiv.ofClass then some `AlgEquiv.ofClass else some `AlgEquivClass.toAlgEquiv
    | .const `CoalgHom _ => if env.contains `CoalgHom.ofClass then some `CoalgHom.ofClass else some `CoalgHomClass.toCoalgHom
    | .const `BialgHom _ => if env.contains `BialgHom.ofClass then some `BialgHom.ofClass else some `BialgHomClass.toBialgHom
    | .const `LinearMap _ => if env.contains `LinearMap.ofClass then some `LinearMap.ofClass else some `SemilinearMapClass.semilinearMap
    | _ => none
  match coercer? with
  | some fnName =>
    if let some fnCi := env.find? fnName then
      let fast ← try
        let aCo ← Meta.mkAppM fnName #[a]
        let aCoTy ← Meta.inferType aCo
        if (← Meta.isDefEq aCoTy bty) then pure (some aCo) else pure none
      catch _ => pure none
      if fast.isSome then return fast
      -- Fallback: unify `fnName`'s return type against `bty` first so `outParam` domain/codomain types
      -- (e.g. `R` and `S` in `RingHomClass.toRingHom` on `BialgHom`/`AlgHom`) come directly from `bty`!
      try
        Meta.withNewMCtxDepth do
          let fnLvls ← Meta.mkFreshLevelMVars fnCi.levelParams.length
          let fnTy := fnCi.instantiateTypeLevelParams fnLvls
          let (xs, bis, retTy) ← Meta.forallMetaTelescope fnTy
          if xs.isEmpty then return none
          let lastX := xs.back!
          if !(← Meta.isDefEq retTy bty) then return none
          let aTy ← Meta.inferType a
          let lastTy ← Meta.inferType lastX
          if !(← Meta.isDefEq lastTy aTy) then return none
          if !(← Meta.isDefEq lastX a) then return none
          for idx in [:xs.size - 1] do
            let xm := xs[idx]!
            if bis[idx]! == .instImplicit && !(← xm.mvarId!.isAssigned) then
              let clsTy ← instantiateMVars (← Meta.inferType xm)
              let some iv ← Meta.synthInstance? clsTy | return none
              xm.mvarId!.assign iv
          let term ← instantiateMVars (mkAppN (.const fnName fnLvls) xs)
          if term.hasExprMVar || term.hasLevelMVar then return none
          pure (some term)
      catch _ => pure none
    else pure none
  | none => pure none

private partial def exprHeadReturnsClass (env : Environment) (e : Expr) (fuel : Nat := 6) : Bool :=
  if fuel == 0 then false else
  match e.getAppFn with
  | .proj structName _ s =>
    Lean.isClass env structName || exprHeadReturnsClass env s (fuel - 1)
  | .const fnName _ =>
    let fn' := resolveMissingConstName env fnName
    match env.find? fn' with
    | some ci =>
      match ci.type.getForallBody.getAppFn with
      | .const retName _ =>
        if Lean.isClass env retName then true
        else match env.find? retName with
          | some (.defnInfo dv) => exprHeadReturnsClass env dv.value (fuel - 1)
          | _ => false
      | _ => false
    | none => false
  | .lam _ _ b _ => exprHeadReturnsClass env b (fuel - 1)
  | .letE _ _ _ b _ => exprHeadReturnsClass env b (fuel - 1)
  | .mdata _ inner => exprHeadReturnsClass env inner (fuel - 1)
  | _ => false

private partial def isBrokenClassArg (env : Environment) (e : Expr) : MetaM Bool := do
  if exprHeadReturnsClass env e then return true
  match e.getAppFn with
  | .proj _ _ s =>
    let sCls ← try pure (← Meta.isClass? (← Meta.inferType s)).isSome catch _ => pure false
    if sCls then return true
    isBrokenClassArg env s
  | _ => return false

private partial def extractClosedLpArg (e : Expr) : Option Expr :=
  if e.getAppFn.isConstOf `lp && !e.hasLooseBVars then
    some e
  else
    match e with
    | .app f a => (extractClosedLpArg a).orElse fun _ => extractClosedLpArg f
    | .lam _ _ b _ => extractClosedLpArg b
    | .forallE _ d b _ => (extractClosedLpArg d).orElse fun _ => extractClosedLpArg b
    | .mdata _ inner => extractClosedLpArg inner
    | _ => none

/-- General cross-toolchain application adapter for Mathlib constants whose typeclass binders
were relaxed (`CommSemiring -> Semiring`, `AddZeroClass -> Add`), added (`[Fact p.Prime]`, `[SMul R A]`),
removed/unbundled (`RingHom.ker`, `Ideal.mem_map_of_mem`, `FractionalIdeal.absNorm`), reordered
(including reordered universe parameters), or whose `Set` carrier changed from `X → Prop` to `structure Set X` (`Set.ofPred`).
Every adapted term is validated by `Meta.check` and subsequently kernel-checked by `Lean.addDecl`. -/
private def tryAdaptGeneralApp (candC : Name) (us : List Level) (args : Array Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let some ci := env.find? candC | return none
  if ci.levelParams.length == us.length then
    let direct := mkAppN (.const candC us) args
    if (← metaChecksOk direct) then return some direct
  let mut oldInsts : Array (Expr × Expr) := #[]
  let mut remRaw : Array (Expr × Option Expr) := #[]
  for a in args do
    let info ← try
      let aty ← Meta.inferType a
      let isCls := (← Meta.isClass? aty).isSome
      pure (some (aty, isCls))
    catch _ =>
      pure none
    match info with
    | some (aty, true) => oldInsts := oldInsts.push (a, aty)
    | some (aty, false) => remRaw := remRaw.push (a, some aty)
    | none =>
      -- Shifted/removed superclass projections or broken class-instance constructor applications
      -- (e.g. `.proj `CommSemiring idx inst` or `@Algebra.toModule ... brokenProj`) were typeclass
      -- instance arguments in v4.34, not value arguments: drop them and re-synthesize in v4.38!
      if !(← isBrokenClassArg env a) then
        remRaw := remRaw.push (a, none)
  let rem : Array (Expr × Option Expr) :=
    if candC == `ContinuousLinearMap.smulRightL && (remRaw.size == 3 || remRaw.size == 4) then
      #[remRaw[0]!, remRaw[0]!, remRaw[0]!] ++ remRaw.extract 1 remRaw.size
    else if (candC == `LinearMap.Nondegenerate || candC == `LinearMap.SeparatingLeft || candC == `LinearMap.SeparatingRight) && remRaw.size == 9 then
      #[remRaw[2]!, remRaw[3]!, remRaw[0]!, remRaw[1]!, remRaw[2]!, remRaw[4]!, remRaw[5]!, remRaw[6]!, remRaw[7]!, remRaw[8]!]
    else
      remRaw
  withOldClassInsts oldInsts 0 #[] #[] fun fvars vals => do
    let runAttempt (useFreshLevels : Bool) : MetaM (Option Expr) :=
      Meta.withNewMCtxDepth do
        let lvls ← if !useFreshLevels && ci.levelParams.length == us.length then pure us else Meta.mkFreshLevelMVars ci.levelParams.length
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
              if vIdx == rem.size && binfo == .default then
                break
              while vIdx < rem.size && rem[vIdx]!.2.isNone do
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
                if vIdx == rem.size && binfo == .default && outArgs.size >= args.size then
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
                    match (← tryCoerceArg env a bty) with
                    | some aCo =>
                      outArgs := outArgs.push aCo
                      ty := body.instantiate1 aCo
                      vIdx := vIdx + 1
                    | none =>
                      -- Dropped parameter in v4.38 (e.g. unbundled `{F : Type*}` in FunLike or `{S : Submonoid R}` in `FractionalIdeal.absNorm`):
                      -- skip `rem[vIdx]` if `rem[vIdx + 1]` matches or coerces to `bty`!
                      if vIdx + 1 < rem.size then
                        let (a2, aty2Opt) := rem[vIdx + 1]!
                        let a2Adapted ← match aty2Opt with
                          | some aty2 =>
                            let ok2 ← try Meta.isDefEq aty2 bty catch _ => pure false
                            if ok2 then pure (some a2) else tryCoerceArg env a2 bty
                          | none => pure none
                        match a2Adapted with
                        | some a2Final =>
                          outArgs := outArgs.push a2Final
                          ty := body.instantiate1 a2Final
                          vIdx := vIdx + 2
                        | none =>
                          if binfo != .default && (← Meta.whnfD bty).isSort then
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
              else if binfo != .default && rem.size > 0 && outArgs.size < args.size + 4 then
                -- Newly generalized trailing implicit scalar type (e.g. `{S}` added after `{R A₁}` in v4.38
                -- `AlgEquiv.apply_smulCommClass` / `LinearEquiv.apply_smulCommClass`): try defaulting `{S}` to `rem[0]`
                let bIsSort ← try pure (← Meta.whnfD bty).isSort catch _ => pure false
                if bIsSort then
                  match rem[0]!.2 with
                  | some r0Ty =>
                    let ok0 ← try Meta.isDefEq r0Ty bty catch _ => pure false
                    if ok0 then
                      outArgs := outArgs.push rem[0]!.1
                      ty := body.instantiate1 rem[0]!.1
                    else
                      break
                  | none => break
                else
                  break
              else
                break
          | _ => break
        while vIdx < rem.size && rem[vIdx]!.2.isNone do
          vIdx := vIdx + 1
        -- In Lean <= v4.34, `Set α` was `α → Prop`, so constants returning `Set α` (`Subgroup.carrier`, `Submodule.carrier`, etc.)
        -- could be applied directly to an element `x : α`. In Lean >= v4.38, `Set α` is a 1-field structure (`Set.mem : Set α → α → Prop`).
        if !aborted && vIdx + 1 == rem.size then
          if (← Meta.whnfD ty).isAppOfArity `Set 1 then
            let (xArg, xTyOpt) := rem[vIdx]!
            for (m, clsTy) in deferred do
              if !(← m.mvarId!.isAssigned) then
                let clsTy' ← instantiateMVars clsTy
                let some instVal ← (try Meta.synthInstance? clsTy' catch _ => pure none) | return none
                m.mvarId!.assign instVal
            let setTerm ← instantiateMVars (mkAppN (.const candC lvls) outArgs)
            let projApp := mkApp (.proj `Set 0 setTerm) xArg
            let candSet := (← instantiateMVars projApp).replaceFVars fvars vals
            let _ := xTyOpt
            if !candSet.hasExprMVar && !candSet.hasLevelMVar && (← metaChecksOk candSet) then
              return some candSet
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
    if ci.levelParams.length == us.length then
      if let some r ← runAttempt false then
        return some r
    runAttempt true

/-- Recursively adapt cross-toolchain `Expr`s under binders (`Meta.withLocalDecl` / `Meta.withLetDecl`)
so bound variables and local typeclass instances (`[CommRing R]`, `[Algebra R S]`, etc.) are live in `LocalContext`
when `tryAdaptGeneralApp` checks types and synthesizes relaxed/reordered instances. -/
partial def adaptExprM (e : Expr) : MetaM Expr := do
  if (← metaChecksOk e) then return e
  match e with
  | .forallE n d b bi =>
    let d' ← adaptExprM d
    Meta.withLocalDecl n bi d' fun fv => do
      let b' ← adaptExprM (b.instantiate1 fv)
      Meta.mkForallFVars #[fv] b'
  | .lam n d b bi =>
    let d' ← adaptExprM d
    Meta.withLocalDecl n bi d' fun fv => do
      let b' ← adaptExprM (b.instantiate1 fv)
      Meta.mkLambdaFVars #[fv] b'
  | .letE n t v b nonDep =>
    let t' ← adaptExprM t
    let v' ← adaptExprM v
    Meta.withLetDecl n t' v' (nondep := nonDep) fun fv => do
      let b' ← adaptExprM (b.instantiate1 fv)
      return .letE n t' v' (b'.abstract #[fv]) nonDep
  | .mdata md inner =>
    return .mdata md (← adaptExprM inner)
  | .proj tName idx struct =>
    let struct' ← adaptExprM struct
    let p0 := Expr.proj tName idx struct'
    if (← metaChecksOk p0) then return p0
    if tName == ``Subtype && idx <= 1 then
      let isLp ← try pure ((← Meta.whnfD (← Meta.inferType struct')).getAppFn.isConstOf `lp) catch _ => pure false
      if isLp then
        let pLp := Expr.proj `lp idx struct'
        if (← metaChecksOk pLp) then return pLp
    return p0
  | .app .. =>
    e.withApp fun fn rawArgs => do
      let args ← rawArgs.mapM adaptExprM
      match fn with
      | .const c us =>
        let env ← getEnv
        let c0 := resolveMissingConstName env c
        let sub0 := mkAppN (.const c0 us) args
        if (← metaChecksOk sub0) then return sub0
        -- `lp` changed from `AddSubgroup (PreLp E)` (`↥(lp E p)` = `Subtype (· ∈ lp E p)`) to 2-field `structure lp` (`Type*`)
        if c0 == `SetLike.coe && args.size >= 1 then
          let lastA := args.back!
          if lastA.getAppFn.isConstOf `lp && (← metaChecksOk lastA) then
            return lastA
        if c0 == ``Subtype && args.size == 2 then
          if let some lpTerm := extractClosedLpArg args[1]! then
            if (← metaChecksOk lpTerm) then
              if (← try pure (← Meta.whnfD (← Meta.inferType lpTerm)).isSort catch _ => pure false) then
                return lpTerm
        if (c0 == ``Subtype.val || c0 == ``Subtype.property) && args.size >= 3 then
          let fArg := args[2]!
          let isLp ← try pure ((← Meta.whnfD (← Meta.inferType fArg)).getAppFn.isConstOf `lp) catch _ => pure false
          if isLp then
            let idxLp := if c0 == ``Subtype.val then 0 else 1
            let pLp := mkAppN (.proj `lp idxLp fArg) (args.extract 3 args.size)
            if (← metaChecksOk pLp) then return pLp
        if c0 == ``Subtype.mk && args.size == 4 then
          if let some lpTerm := extractClosedLpArg args[1]! then
            if (← metaChecksOk lpTerm) then
              let mkOpt ← try
                let t ← Meta.mkAppM `lp.mk #[args[2]!, args[3]!]
                if (← metaChecksOk t) then pure (some t) else pure none
              catch _ => pure none
              if let some mkLp := mkOpt then return mkLp
        if c0 != `TruncatedWittVector then
          if let some altC := compatFallbackTable[c0]? then
            if let some altCi := env.find? altC then
              if altCi.levelParams.length == us.length then
                let altSub := mkAppN (.const altC us) args
                if (← metaChecksOk altSub) then return altSub
        if let some adapted ← tryAdaptGeneralApp c0 us args then return adapted
        if let some altC := compatFallbackTable[c0]? then
          if let some altCi := env.find? altC then
            if altCi.levelParams.length == us.length then
              let altSub := mkAppN (.const altC us) args
              if (← metaChecksOk altSub) then return altSub
          if let some adaptedAlt ← tryAdaptGeneralApp altC us args then return adaptedAlt
        return sub0
      | _ =>
        let fn' ← adaptExprM fn
        let app0 := mkAppN fn' args
        if (← metaChecksOk app0) then return app0
        let fnIsSet ← try pure ((← Meta.whnfD (← Meta.inferType fn')).isAppOfArity `Set 1) catch _ => pure false
        if fnIsSet && args.size >= 1 then
          let appSet := mkAppN (.proj `Set 0 fn') args
          if (← metaChecksOk appSet) then return appSet
        return app0
  | .const c us =>
    let env ← getEnv
    let c' := resolveMissingConstName env c
    if let some ci := env.find? c' then
      if ci.levelParams.length != us.length then
        if let some adapted ← tryAdaptGeneralApp c' us #[] then
          return adapted
    return if c' == c then e else .const c' us
  | _ => return e

/-- Adapt cross-toolchain `Expr`s where Mathlib v4.35..v4.38 relaxed/added/unbundled typeclass or
universe parameters, renamed `_mathlib` instances, or converted `Set` from predicate to structure. -/
def adaptCrossToolchainExpr (e : Expr) : CoreM Expr := do
  try
    Meta.MetaM.run' (adaptExprM e)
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

/-- Try `Lean.addDecl d`, rolling back `CoreM`'s `Environment` on failure!
In Lean >= v4.38, `Lean.addDecl` registers the constant name in `env` BEFORE running the kernel check
and does NOT roll `env` back when the kernel check throws; without restoring `savedEnv`, a subsequent
adapted `Lean.addDecl` fails with `(kernel) constant has already been declared`. -/
private def tryAddDeclRollback (d : Declaration) : CoreM Bool := do
  let savedEnv ← getEnv
  try
    Lean.addDecl d
    return true
  catch _ =>
    setEnv savedEnv
    return false

private def addDeclRollbackOnThrow (d : Declaration) : CoreM Unit := do
  let savedEnv ← getEnv
  try
    Lean.addDecl d
  catch e =>
    setEnv savedEnv
    throw e

mutual

partial def replayConstant (name : Name) : ReplayM Unit := do
  if ← isTodo name then
    let newConstants ← read
    let some ci := newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    if (← get).pending.contains name then
      let env ← getEnv
      match ci with
      | .defnInfo info =>
        if !env.contains info.name then
          if !(← tryAddDeclRollback (Declaration.defnDecl info)) then
            let ty' ← adaptCrossToolchainExpr info.type
            let val' ← adaptCrossToolchainExpr info.value
            if !(← tryAddDeclRollback (Declaration.defnDecl { info with type := ty', value := val' })) then
              let tyInferred ← try Meta.MetaM.run' (Meta.inferType val') catch _ => pure ty'
              addDeclRollbackOnThrow (Declaration.defnDecl { info with type := tyInferred, value := val' })
      | .thmInfo info =>
        if !env.contains info.name then
          if !(← tryAddDeclRollback (Declaration.thmDecl info)) then
            let ty' ← adaptCrossToolchainExpr info.type
            let val' ← adaptCrossToolchainExpr info.value
            addDeclRollbackOnThrow (Declaration.thmDecl { info with type := ty', value := val' })
      | .axiomInfo info =>
        if !env.contains info.name then
          if !(← tryAddDeclRollback (Declaration.axiomDecl info)) then
            let ty' ← adaptCrossToolchainExpr info.type
            addDeclRollbackOnThrow (Declaration.axiomDecl { info with type := ty' })
      | .opaqueInfo info =>
        if !env.contains info.name then
          if !(← tryAddDeclRollback (Declaration.opaqueDecl info)) then
            let ty' ← adaptCrossToolchainExpr info.type
            let val' ← adaptCrossToolchainExpr info.value
            addDeclRollbackOnThrow (Declaration.opaqueDecl { info with type := ty', value := val' })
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
        if !(info.all.all env.contains) then
          let rawTypes := ctorInfo.map fun (ci, ctors) => mkInductiveType ci ctors
          if !(← tryAddDeclRollback (Declaration.inductDecl lparams nparams rawTypes false)) then
            let types ← ctorInfo.mapM fun (ci, ctors) => do
              let ciTy ← adaptCrossToolchainExpr ci.type
              let ctors' ← ctors.mapM fun c => do
                let cTy ← adaptCrossToolchainExpr c.type
                pure (match c with | .ctorInfo cv => .ctorInfo { cv with type := cTy } | other => other)
              let ci' := match ci with | .inductInfo iv => .inductInfo { iv with type := ciTy } | other => other
              pure (mkInductiveType ci' ctors')
            addDeclRollbackOnThrow (Declaration.inductDecl lparams nparams types false)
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
