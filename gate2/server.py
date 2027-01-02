import asyncio
import logging
import os
import re
import subprocess
import tempfile
import uuid

import uvicorn
from lsp_driver import ResidentElaborator
from mcp_compat import make_server, sse_app
from starlette.middleware.cors import CORSMiddleware

# =============================================================================
# Emissary-Archangel Gate 2 — Statement Entailment Daemon
# -----------------------------------------------------------------------------
# Deterministically checks "does the translated proof establish at least as
# much as the original" — NewType -> OldType, kernel-verified via Lean.addDecl
# (Vendor/Gate2.lean). Mirrors Leak-IV's server.py shape deliberately (FastMCP,
# SSE transport, CORS-open, no auth, one plain-text tool, deterministic verdict
# string) for operator familiarity, but the actual check-per-call mechanism is
# simpler: each call shells out to `lake env lean` on a freshly generated file,
# rather than Leak-IV's persistent LSP daemon. Correct and simple beats fast
# and fragile for a v0.0.1 — a persistent-process optimization is a documented
# later step, not a blocker now.
# =============================================================================

logging.basicConfig(level=logging.INFO, format="%(asctime)s - %(levelname)s - %(message)s")
logger = logging.getLogger("emissary-gate2")

GATE2_PROJECT_DIR = os.path.dirname(os.path.abspath(__file__))
# Lives inside this project's own data/ dir, not a scratch directory
# (~/tengoku-232-run) elsewhere — that's exactly what broke Gate 2 entirely
# once already: this project's own .lake was a symlink INTO that scratch
# dir, and cleaning it up (reasonably, as scratch) took Gate 2 down with it
# with no warning. A project's real dependencies should live under the
# project itself, not be borrowed from somewhere that looks disposable.
OLD_EXPORT_PATH = os.environ.get(
    "EMISSARY_OLD_EXPORT", os.path.join(GATE2_PROJECT_DIR, "data", "export.ndjson")
)
# A Gate 2 run re-imports Mathlib and elaborates the candidate; ~90 s when the
# machine is idle, several minutes under load. 180 s turned load into
# spurious FAILs (reason=timeout) that the harness then escalated.
VERIFY_TIMEOUT = 900.0

mcp = make_server("Emissary-Archangel-Gate2")

# The environment Gate 2 elaborates in is the Tengoku tree. `Tengoku.All` is
# root + every library of verified additions; a narrower module can be set
# for a partial local build.
GATE2_TREE_IMPORT = os.environ.get("GATE2_TREE_IMPORT", "Tengoku.All")

_HEADER = """import Lean
import Mathlib
import Vendor.Importer
import Vendor.ReplayCore
import Vendor.DriverState
import Vendor.Gate2

set_option maxErrors 0
-- The kernel's answer must reach the check that asks it. With `Elab.async` on (the command-line default) `Lean.addDecl` of a
-- THEOREM is checked by the kernel asynchronously: a refusal is reported later, as a stray `(kernel)` error, and the caller of
-- addDecl has already seen success (scripts/bump/tests/tolerant_smoke.sh shows both). Gate 2's bridge is such a theorem.
set_option Elab.async false

open Lean Elab Command TengokuImport

partial def reachableFrom (all : Std.HashMap Name ConstantInfo) (roots : List Name) :
    Std.HashMap Name ConstantInfo :=
  go roots {} {}
where
  go (stack : List Name) (visited : NameSet) (result : Std.HashMap Name ConstantInfo) :
      Std.HashMap Name ConstantInfo :=
    match stack with
    | [] => result
    | n :: rest =>
      if visited.contains n then
        go rest visited result
      else
        let visited := visited.insert n
        match all[n]? with
        | none => go rest visited result
        | some ci =>
          let result := result.insert n ci
          let newDeps := ci.getUsedConstantsAsSet.toList.filter (fun d => !visited.contains d)
          go (newDeps ++ rest) visited result

/-- What Gate 2 actually needs from the export: the original's STATEMENT and
everything that gives that statement its meaning — definitions, inductives,
instances, followed through their bodies — but never the original's proof, nor
any proof. Theorems reached this way (the original first of all) are replayed as
statement-only axioms. Following proofs used to drag in whatever core internals
a helper lemma happened to recurse over (`List.Sublist.below` and friends),
and a core change to one of those between toolchains then read as a name
collision on an entry whose statement never mentioned it. -/
partial def statementReach (all : Std.HashMap Name ConstantInfo) (roots : List Name) :
    Std.HashMap Name ConstantInfo :=
  go roots {} {}
where
  go (stack : List Name) (visited : NameSet) (result : Std.HashMap Name ConstantInfo) :
      Std.HashMap Name ConstantInfo :=
    match stack with
    | [] => result
    | n :: rest =>
      if visited.contains n then
        go rest visited result
      else
        let visited := visited.insert n
        match all[n]? with
        | none => go rest visited result
        | some ci =>
          let (ci', deps) := match ci with
            | .thmInfo t =>
              (ConstantInfo.axiomInfo { toConstantVal := t.toConstantVal, isUnsafe := false },
               t.type.getUsedConstants.toList)
            | other => (other, other.getUsedConstantsAsSet.toList)
          let result := result.insert n ci'
          go ((deps.filter (fun d => !visited.contains d)) ++ rest) visited result

/-- "Same thing" test for a name the target environment already has: same kind,
same universe arity, structurally equal type (up to universe-param renaming), and
for inductives/constructors/recursors the same constructor shape. Values are NOT
compared (a definition body may legitimately differ across toolchains while its
type — the contract every dependent proof relies on — is unchanged). -/
-- lean4export has no encoding for `mdata`, so an exported type arrives with
-- every annotation stripped, while the native declaration keeps its own —
-- e.g. `Nat.beq : (@& Nat) → (@& Nat) → Bool` carries borrow annotations as
-- mdata on the binder domains. `Expr.eqv` is structural and would call those
-- two types different, flagging a perfectly compatible core definition as a
-- collision. Annotations carry no logical content: compare with them gone.
partial def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | .app f a => .app (stripMData f) (stripMData a)
  | .lam n t b bi => .lam n (stripMData t) (stripMData b) bi
  | .forallE n t b bi => .forallE n (stripMData t) (stripMData b) bi
  | .letE n t v b nd => .letE n (stripMData t) (stripMData v) (stripMData b) nd
  | .proj s i e => .proj s i (stripMData e)
  | e => e

-- `strict`: the name is a ROOT — the very theorem Gate 2 reads back from the
-- environment by name — so its native statement must equal the export's, or
-- the entailment would be proved against the wrong statement. A non-root
-- theorem/axiom that a replayed proof merely USES needs no statement check:
-- the kernel type-checks that use against the native statement when the
-- proof is replayed, and the replayed theorem's own statement comes from the
-- export regardless (core lemmas get reformulated between toolchains all the
-- time — `Nat.eq_or_lt_of_le` did — and each such reformulation is either
-- accepted or rejected by the kernel, never silently absorbed).
-- `fromScript`: the native declaration was made by the SCRIPT UNDER TEST (it
-- has no module index), not by Mathlib/core. Such a name is the script's own
-- reproduction of one of the original's definitions, so its BODY must be the
-- original's body too: a definition that merely shares the name and type
-- (a guessed `Equation1443`, say) would otherwise be silently substituted
-- for the original's, and the replayed theorem would be "about" the wrong
-- thing while every type still lined up. Mathlib-native names keep the
-- type-level check — their bodies legitimately differ between toolchains.
-- Private names are mangled per module (`_private.<module>.0.foo`), so the
-- candidate's `private abbrev C := @congr_op` and the export's are the same
-- source declaration under two different mangled names. Erase the mangling
-- on both sides before comparing bodies.
def canonPrivate (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => match privateToUserName? n with
      | some u => some (.const u ls)
      | none => none
    | _ => none

def tengokuCompatible (strict fromScript : Bool) (exported native : ConstantInfo) : Bool :=
  let usedProofOnly := match exported, native with
    | .thmInfo _, .thmInfo _ => true
    | .axiomInfo _, .axiomInfo _ => true
    | _, _ => false
  if usedProofOnly && !strict then true else
  if exported.levelParams.length != native.levelParams.length then false else
  let inst (e : Expr) : Expr := canonPrivate (stripMData (e.instantiateLevelParams exported.levelParams (native.levelParams.map Level.param)))
  if !((inst exported.type).eqv (canonPrivate (stripMData native.type))) then false else
  match exported, native with
  | .inductInfo a, .inductInfo b => a.ctors == b.ctors && a.numParams == b.numParams && a.numIndices == b.numIndices
  | .ctorInfo a, .ctorInfo b => a.induct == b.induct && a.cidx == b.cidx && a.numFields == b.numFields
  | .recInfo a, .recInfo b => a.numParams == b.numParams && a.numMotives == b.numMotives && a.numMinors == b.numMinors
  -- Bodies are compared only for `abbrev`s the candidate defined: those are
  -- the guessable ones (an `Equation1443` written from memory) and their
  -- bodies are plain terms that elaborate identically across toolchains. A
  -- regular `def`'s elaborated body (matchers, auxiliary lemmas, instance
  -- paths) legitimately differs between toolchains even from identical
  -- source, so for those only the type is held fixed.
  | .defnInfo a, .defnInfo b =>
    match a.hints with
    | .abbrev => !fromScript || (inst a.value).eqv (canonPrivate (stripMData b.value))
    | _ => true
  | .thmInfo _, .thmInfo _ => true
  | .axiomInfo _, .axiomInfo _ => true
  | .opaqueInfo _, .opaqueInfo _ => true
  | .quotInfo _, .quotInfo _ => true
  | _, _ => false

/-- Cross-toolchain definitional compatibility shims for Gate 2 export replay (`v4.14..v4.34 -> v4.38+`).
Installed as `noncomputable def`s (never `instance`s, so native typeclass search is untouched) only when
the target name is absent and its prerequisite constants exist in the imported environment; each shim is
elaborated atomically and rolled back cleanly on any parse, elaborator, or kernel error. -/
private def tryInstallCompatShim (target : Name) (prereqs : Array Name) (src : String) : CommandElabM Unit := do
  let env ← getEnv
  if env.contains target || !(prereqs.all env.contains) then return
  let saved ← get
  modify fun s => { s with messages := {} }
  let wrapped := "set_option linter.all false in\n" ++ src
  try
    match Parser.runParserCategory env `command wrapped "<gate2_compat>" with
    | .error _ => set saved
    | .ok stx =>
      elabCommand stx
      let st ← get
      if st.messages.hasErrors || !(st.env.contains target) then
        set saved
      else
        modify fun s => { s with messages := saved.messages }
  catch _ =>
    set saved

def gate2CompatShims : Array (Name × Array Name × String) := #[
  -- Lean core offset-pattern matcher (`Init.Data.Nat`, removed in v4.35+) and `Monoid.toPow` (`Monoid` now extends `NPow`)
  (`Nat.elimOffset, #[`Nat.add_right_cancel],
    "noncomputable def _root_.Nat.elimOffset.{u} {α : Sort u} (a b k : Nat) (h : a + k = b + k) (f : a = b → α) : α := f (Nat.add_right_cancel h)"),
  (`Monoid.toPow, #[`Monoid, `NPow, `NPow.toPow],
    "noncomputable def _root_.Monoid.toPow.{u} {M : Type u} [self : _root_.Monoid M] : Pow M Nat := self.toNPow.toPow"),
  -- Algebra / Analysis class-projection wrappers refactored between v4.24 and v4.38
  (`Distrib.rightDistribClass, #[`Distrib, `RightDistribClass],
    "theorem _root_.Distrib.rightDistribClass.{u} {R : Type u} [_root_.Distrib R] : _root_.RightDistribClass R := inferInstance"),
  (`Distrib.leftDistribClass, #[`Distrib, `LeftDistribClass],
    "theorem _root_.Distrib.leftDistribClass.{u} {R : Type u} [_root_.Distrib R] : _root_.LeftDistribClass R := inferInstance"),
  (`SeminormedAddGroup.toContinuousENorm, #[`SeminormedAddGroup, `ContinuousENorm, `SeminormedAddGroup.toESeminormedAddMonoid],
    "noncomputable def _root_.SeminormedAddGroup.toContinuousENorm.{u} {E : Type u} [_root_.SeminormedAddGroup E] : _root_.ContinuousENorm E := inferInstance"),
  (`SeminormedGroup.toContinuousENorm, #[`SeminormedGroup, `ContinuousENorm, `SeminormedGroup.toESeminormedMonoid],
    "noncomputable def _root_.SeminormedGroup.toContinuousENorm.{u} {E : Type u} [_root_.SeminormedGroup E] : _root_.ContinuousENorm E := inferInstance"),
  (`NumberField.RingOfIntegers.instIsFractionRing, #[`NumberField.RingOfIntegers, `NumberField.isAlgebraic, `IsFractionRing],
    "theorem _root_.NumberField.RingOfIntegers.instIsFractionRing.{u} {K : Type u} [_root_.Field K] [_root_.NumberField K] : _root_.IsFractionRing (_root_.NumberField.RingOfIntegers K) K := have := _root_.NumberField.isAlgebraic K; inferInstance"),
  (`IsAddTorsionFree.of_isCancelMulZero_charZero, #[`Semiring, `CharZero, `IsCancelMulZero, `IsAddTorsionFree],
    "theorem _root_.IsAddTorsionFree.of_isCancelMulZero_charZero.{u} {R : Type u} [_root_.Semiring R] [_root_.CharZero R] [_root_.IsCancelMulZero R] : _root_.IsAddTorsionFree R := inferInstance"),
  (`Subsingleton.to_isMulTorsionFree, #[`Monoid, `Subsingleton, `IsMulTorsionFree],
    "theorem _root_.Subsingleton.to_isMulTorsionFree.{u} {M : Type u} [_root_.Monoid M] [Subsingleton M] : _root_.IsMulTorsionFree M := inferInstance"),
  (`Subsingleton.to_isAddTorsionFree, #[`AddMonoid, `Subsingleton, `IsAddTorsionFree],
    "theorem _root_.Subsingleton.to_isAddTorsionFree.{u} {M : Type u} [_root_.AddMonoid M] [Subsingleton M] : _root_.IsAddTorsionFree M := inferInstance"),
  (`CategoryTheory.isCofilteredOrEmpty_of_directed_ge, #[`Preorder, `IsCodirectedOrder, `CategoryTheory.IsCofilteredOrEmpty],
    "theorem _root_.CategoryTheory.isCofilteredOrEmpty_of_directed_ge.{u} (α : Type u) [_root_.Preorder α] [_root_.IsCodirectedOrder α] : _root_.CategoryTheory.IsCofilteredOrEmpty α := inferInstance"),
  (`CategoryTheory.isCofiltered_of_directed_ge_nonempty, #[`Preorder, `IsCodirectedOrder, `CategoryTheory.IsCofiltered],
    "theorem _root_.CategoryTheory.isCofiltered_of_directed_ge_nonempty.{u} (α : Type u) [_root_.Preorder α] [_root_.IsCodirectedOrder α] [Nonempty α] : _root_.CategoryTheory.IsCofiltered α := inferInstance"),
  (`PresheafOfModules.monoidalCategoryStruct, #[`PresheafOfModulesOfCommRing.monoidalCategoryStruct],
    "noncomputable abbrev _root_.PresheafOfModules.monoidalCategoryStruct := @_root_.PresheafOfModulesOfCommRing.monoidalCategoryStruct"),
  (`PresheafOfModules.monoidalCategory, #[`PresheafOfModulesOfCommRing.monoidalCategory],
    "noncomputable abbrev _root_.PresheafOfModules.monoidalCategory := @_root_.PresheafOfModulesOfCommRing.monoidalCategory"),
  (`PresheafOfModules.symmetricCategory, #[`PresheafOfModulesOfCommRing.symmetricCategory],
    "noncomputable abbrev _root_.PresheafOfModules.symmetricCategory := @_root_.PresheafOfModulesOfCommRing.symmetricCategory"),
  (`PresheafOfModules.Monoidal.tensorObj, #[`PresheafOfModulesOfCommRing.Monoidal.tensorObj],
    "noncomputable abbrev _root_.PresheafOfModules.Monoidal.tensorObj := @_root_.PresheafOfModulesOfCommRing.Monoidal.tensorObj"),
  (`PresheafOfModules.Monoidal.tensorObjMap, #[`PresheafOfModulesOfCommRing.Monoidal.tensorObjMap],
    "noncomputable abbrev _root_.PresheafOfModules.Monoidal.tensorObjMap := @_root_.PresheafOfModulesOfCommRing.Monoidal.tensorObjMap"),
  (`PresheafOfModules.Monoidal.tensorHom, #[`PresheafOfModulesOfCommRing.Monoidal.tensorHom],
    "noncomputable abbrev _root_.PresheafOfModules.Monoidal.tensorHom := @_root_.PresheafOfModulesOfCommRing.Monoidal.tensorHom"),
  (`TopCat.instCategorySheaf, #[`TopCat, `TopCat.Sheaf, `CategoryTheory.Category],
    "noncomputable def _root_.TopCat.instCategorySheaf.{w, v, u} (C : Type u) [_root_.CategoryTheory.Category.{v} C] (X : _root_.TopCat.{w}) : _root_.CategoryTheory.Category (_root_.TopCat.Sheaf.{w, v, u} C X) := inferInstance"),
  -- `ENNReal` `deriving instance` moved inside `namespace ENNReal` (`inst*ENNReal` -> `ENNReal.inst*`)
  (`instAddCommMonoidWithOneENNReal, #[`ENNReal, `AddCommMonoidWithOne],
    "noncomputable def _root_.instAddCommMonoidWithOneENNReal : _root_.AddCommMonoidWithOne _root_.ENNReal := inferInstance"),
  (`instAddENNReal, #[`ENNReal],
    "noncomputable def _root_.instAddENNReal : Add _root_.ENNReal := inferInstance"),
  (`instLEENNReal, #[`ENNReal],
    "noncomputable def _root_.instLEENNReal : LE _root_.ENNReal := inferInstance"),
  (`instTopENNReal, #[`ENNReal, `Top],
    "noncomputable def _root_.instTopENNReal : _root_.Top _root_.ENNReal := inferInstance"),
  (`instPartialOrderENNReal, #[`ENNReal, `PartialOrder],
    "noncomputable def _root_.instPartialOrderENNReal : _root_.PartialOrder _root_.ENNReal := inferInstance"),
  (`instSemilatticeSupENNReal, #[`ENNReal, `SemilatticeSup],
    "noncomputable def _root_.instSemilatticeSupENNReal : _root_.SemilatticeSup _root_.ENNReal := inferInstance"),
  (`instDistribLatticeENNReal, #[`ENNReal, `DistribLattice],
    "noncomputable def _root_.instDistribLatticeENNReal : _root_.DistribLattice _root_.ENNReal := inferInstance"),
  (`instNontrivialENNReal, #[`ENNReal, `Nontrivial],
    "theorem _root_.instNontrivialENNReal : _root_.Nontrivial _root_.ENNReal := inferInstance"),
  -- Lattice-backed `∪`, `∩`, `⊆`, `⊂` instances (`Set`, `Finset`, `ZFSet` unified on `Max`/`Min`/`LE`/`LT` in Mathlib 2026-05-24)
  (`Set.instUnion, #[`Set],
    "noncomputable def _root_.Set.instUnion.{u} {α : Type u} : Union (_root_.Set α) := ⟨Max.max⟩"),
  (`Set.instInter, #[`Set],
    "noncomputable def _root_.Set.instInter.{u} {α : Type u} : Inter (_root_.Set α) := ⟨Min.min⟩"),
  (`Set.instHasSubset, #[`Set],
    "noncomputable def _root_.Set.instHasSubset.{u} {α : Type u} : HasSubset (_root_.Set α) := ⟨LE.le⟩"),
  (`Set.instHasSSubset, #[`Set],
    "noncomputable def _root_.Set.instHasSSubset.{u} {α : Type u} : HasSSubset (_root_.Set α) := ⟨LT.lt⟩"),
  (`Finset.instUnion, #[`Finset],
    "noncomputable def _root_.Finset.instUnion.{u} {α : Type u} [DecidableEq α] : Union (_root_.Finset α) := ⟨Max.max⟩"),
  (`Finset.instInter, #[`Finset],
    "noncomputable def _root_.Finset.instInter.{u} {α : Type u} [DecidableEq α] : Inter (_root_.Finset α) := ⟨Min.min⟩"),
  (`Finset.instHasSubset, #[`Finset],
    "noncomputable def _root_.Finset.instHasSubset.{u} {α : Type u} : HasSubset (_root_.Finset α) := ⟨LE.le⟩"),
  (`Finset.instHasSSubset, #[`Finset],
    "noncomputable def _root_.Finset.instHasSSubset.{u} {α : Type u} : HasSSubset (_root_.Finset α) := ⟨LT.lt⟩"),
  (`ZFSet.instUnion, #[`ZFSet],
    "noncomputable def _root_.ZFSet.instUnion.{u} : Union _root_.ZFSet.{u} := ⟨Max.max⟩"),
  (`ZFSet.instInter, #[`ZFSet],
    "noncomputable def _root_.ZFSet.instInter.{u} : Inter _root_.ZFSet.{u} := ⟨Min.min⟩"),
  (`ZFSet.instHasSubset, #[`ZFSet],
    "noncomputable def _root_.ZFSet.instHasSubset.{u} : HasSubset _root_.ZFSet.{u} := ⟨LE.le⟩"),
  (`ZFSet.instHasSSubset, #[`ZFSet],
    "noncomputable def _root_.ZFSet.instHasSSubset.{u} : HasSSubset _root_.ZFSet.{u} := ⟨LT.lt⟩"),
  -- `Polynomial` (`structure` -> `abbrev AddMonoidAlgebra R ℕ` in Mathlib 2026-07-18)
  (`Polynomial.semiring, #[`Polynomial, `Semiring],
    "noncomputable def _root_.Polynomial.semiring.{u} {R : Type u} [_root_.Semiring R] : _root_.Semiring (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.commSemiring, #[`Polynomial, `CommSemiring],
    "noncomputable def _root_.Polynomial.commSemiring.{u} {R : Type u} [_root_.CommSemiring R] : _root_.CommSemiring (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.ring, #[`Polynomial, `Ring],
    "noncomputable def _root_.Polynomial.ring.{u} {R : Type u} [_root_.Ring R] : _root_.Ring (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.commRing, #[`Polynomial, `CommRing],
    "noncomputable def _root_.Polynomial.commRing.{u} {R : Type u} [_root_.CommRing R] : _root_.CommRing (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.instZero, #[`Polynomial, `Semiring],
    "noncomputable def _root_.Polynomial.instZero.{u} {R : Type u} [_root_.Semiring R] : Zero (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.instOne, #[`Polynomial, `Semiring],
    "noncomputable def _root_.Polynomial.instOne.{u} {R : Type u} [_root_.Semiring R] : One (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.instAdd, #[`Polynomial, `Semiring],
    "noncomputable def _root_.Polynomial.instAdd.{u} {R : Type u} [_root_.Semiring R] : Add (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.instMul, #[`Polynomial, `Semiring],
    "noncomputable def _root_.Polynomial.instMul.{u} {R : Type u} [_root_.Semiring R] : Mul (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.instNatCast, #[`Polynomial, `Semiring],
    "noncomputable def _root_.Polynomial.instNatCast.{u} {R : Type u} [_root_.Semiring R] : NatCast (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.instNeg, #[`Polynomial, `Ring],
    "noncomputable def _root_.Polynomial.instNeg.{u} {R : Type u} [_root_.Ring R] : Neg (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.instSub, #[`Polynomial, `Ring],
    "noncomputable def _root_.Polynomial.instSub.{u} {R : Type u} [_root_.Ring R] : Sub (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.instIntCast, #[`Polynomial, `Ring],
    "noncomputable def _root_.Polynomial.instIntCast.{u} {R : Type u} [_root_.Ring R] : IntCast (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.addCommMonoid, #[`Polynomial, `Semiring, `AddCommMonoid],
    "noncomputable def _root_.Polynomial.addCommMonoid.{u} {R : Type u} [_root_.Semiring R] : _root_.AddCommMonoid (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.addCommGroup, #[`Polynomial, `Ring, `AddCommGroup],
    "noncomputable def _root_.Polynomial.addCommGroup.{u} {R : Type u} [_root_.Ring R] : _root_.AddCommGroup (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.module, #[`Polynomial, `Semiring, `Module],
    "noncomputable def _root_.Polynomial.module.{u_1, u_2} {R : Type u_1} [_root_.Semiring R] {S : Type u_2} [_root_.Semiring S] [_root_.Module S R] : _root_.Module S (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.algebraOfAlgebra, #[`Polynomial, `CommSemiring, `Semiring, `Algebra],
    "noncomputable def _root_.Polynomial.algebraOfAlgebra.{u_1, u_2} {R : Type u_1} {A : Type u_2} [_root_.CommSemiring R] [_root_.Semiring A] [_root_.Algebra R A] : _root_.Algebra R (_root_.Polynomial A) := inferInstance"),
  (`Polynomial.coeff, #[`Polynomial, `AddMonoidAlgebra.coeff],
    "noncomputable def _root_.Polynomial.coeff.{u} {R : Type u} [_root_.Semiring R] (p : _root_.Polynomial R) (n : Nat) : R := _root_.AddMonoidAlgebra.coeff p n"),
  -- `MvPolynomial` (`structure` -> `abbrev AddMonoidAlgebra R (σ →₀ ℕ)`; note `{R : Type u_1} {σ : Type u_2}` binder order in Mathlib)
  (`MvPolynomial.commSemiring, #[`MvPolynomial, `CommSemiring],
    "noncomputable def _root_.MvPolynomial.commSemiring.{u_1, u_2} {R : Type u_1} {σ : Type u_2} [_root_.CommSemiring R] : _root_.CommSemiring (_root_.MvPolynomial σ R) := inferInstance"),
  (`MvPolynomial.instCommRingMvPolynomial, #[`MvPolynomial, `CommRing],
    "noncomputable def _root_.MvPolynomial.instCommRingMvPolynomial.{u_1, u_2} {R : Type u_1} {σ : Type u_2} [_root_.CommRing R] : _root_.CommRing (_root_.MvPolynomial σ R) := inferInstance"),
  (`MvPolynomial.addCommMonoid, #[`MvPolynomial, `CommSemiring, `AddCommMonoid],
    "noncomputable def _root_.MvPolynomial.addCommMonoid.{u_1, u_2} {R : Type u_1} {σ : Type u_2} [_root_.CommSemiring R] : _root_.AddCommMonoid (_root_.MvPolynomial σ R) := inferInstance"),
  (`MvPolynomial.decidableEqMvPolynomial, #[`MvPolynomial, `CommSemiring],
    "noncomputable def _root_.MvPolynomial.decidableEqMvPolynomial.{u_1, u_2} {R : Type u_1} {σ : Type u_2} [_root_.CommSemiring R] [DecidableEq σ] [DecidableEq R] : DecidableEq (_root_.MvPolynomial σ R) := inferInstance"),
  (`MvPolynomial.module, #[`MvPolynomial, `Semiring, `CommSemiring, `Module],
    "noncomputable def _root_.MvPolynomial.module.{u_1, u_2, u_3} {R : Type u_1} {S₁ : Type u_2} {σ : Type u_3} [_root_.Semiring R] [_root_.CommSemiring S₁] [_root_.Module R S₁] : _root_.Module R (_root_.MvPolynomial σ S₁) := inferInstance"),
  (`MvPolynomial.algebra, #[`MvPolynomial, `CommSemiring, `Algebra],
    "noncomputable def _root_.MvPolynomial.algebra.{u_1, u_2, u_3} {R : Type u_1} {A : Type u_2} {σ : Type u_3} [_root_.CommSemiring R] [_root_.CommSemiring A] [_root_.Algebra R A] : _root_.Algebra R (_root_.MvPolynomial σ A) := inferInstance"),
  (`MvPolynomial.coeff, #[`MvPolynomial, `Finsupp, `AddMonoidAlgebra.coeff],
    "noncomputable def _root_.MvPolynomial.coeff.{u_1, u_2} {R : Type u_1} {σ : Type u_2} [_root_.CommSemiring R] (m : _root_.Finsupp σ Nat) (p : _root_.MvPolynomial σ R) : R := _root_.AddMonoidAlgebra.coeff p m"),
  -- `PowerSeries` (`abbrev MvPowerSeries Unit R`)
  (`PowerSeries.instSemiring, #[`PowerSeries, `Semiring],
    "noncomputable def _root_.PowerSeries.instSemiring.{u} {R : Type u} [_root_.Semiring R] : _root_.Semiring (_root_.PowerSeries R) := inferInstance"),
  (`PowerSeries.instCommSemiring, #[`PowerSeries, `CommSemiring],
    "noncomputable def _root_.PowerSeries.instCommSemiring.{u} {R : Type u} [_root_.CommSemiring R] : _root_.CommSemiring (_root_.PowerSeries R) := inferInstance"),
  (`PowerSeries.instRing, #[`PowerSeries, `Ring],
    "noncomputable def _root_.PowerSeries.instRing.{u} {R : Type u} [_root_.Ring R] : _root_.Ring (_root_.PowerSeries R) := inferInstance"),
  (`PowerSeries.instCommRing, #[`PowerSeries, `CommRing],
    "noncomputable def _root_.PowerSeries.instCommRing.{u} {R : Type u} [_root_.CommRing R] : _root_.CommRing (_root_.PowerSeries R) := inferInstance"),
  -- Cross-toolchain `abbrev` bridges for Mathlib signatures unbundled/generalized in v4.35..v4.38
  (`algebraMap, #[`Algebra.algebraMap, `CommSemiring, `Semiring, `Algebra],
    "abbrev _root_.algebraMap.{u_1, u_2} (R : Type u_1) (A : Type u_2) [_root_.CommSemiring R] [_root_.Semiring A] [_root_.Algebra R A] : R →+* A := _root_.Algebra.algebraMap R A"),
  (`Gate2Compat.AlgEquiv, #[`AlgEquiv, `CommSemiring, `Semiring, `Algebra],
    "abbrev _root_.Gate2Compat.AlgEquiv.{u_1, u_2, u_3} (R : Type u_1) (A : Type u_2) (B : Type u_3) [_root_.CommSemiring R] [_root_.Semiring A] [_root_.Semiring B] [_root_.Algebra R A] [_root_.Algebra R B] : Type (max u_2 u_3) := _root_.AlgEquiv R A B"),
  (`Gate2Compat.KaehlerDifferential_map, #[`KaehlerDifferential.map, `LinearMap, `RingHom.id],
    "noncomputable abbrev _root_.Gate2Compat.KaehlerDifferential_map.{u_1, u_2, u_3, u_4} (R : Type u_1) (S : Type u_2) [_root_.CommRing R] [_root_.CommRing S] [_root_.Algebra R S] (A : Type u_3) (B : Type u_4) [_root_.CommRing A] [_root_.CommRing B] [_root_.Algebra R A] [_root_.Algebra A B] [_root_.Algebra S B] [_root_.Algebra R B] [_root_.IsScalarTower R A B] [_root_.IsScalarTower R S B] [_root_.SMulCommClass S A B] : _root_.LinearMap (_root_.RingHom.id A) (_root_.KaehlerDifferential R A) (_root_.KaehlerDifferential S B) := _root_.KaehlerDifferential.map R S A B"),
  (`Gate2Compat.FractionalIdeal_spanSingleton, #[`FractionalIdeal.spanSingleton, `IsLocalization],
    "noncomputable abbrev _root_.Gate2Compat.FractionalIdeal_spanSingleton.{u_1, u_2} {R : Type u_1} [_root_.CommRing R] (S : _root_.Submonoid R) {P : Type u_2} [_root_.CommRing P] [_root_.Algebra R P] [_root_.IsLocalization S P] (x : P) : _root_.FractionalIdeal S P := _root_.FractionalIdeal.spanSingleton S x"),
  (`Gate2Compat.Ideal_map, #[`Ideal.map, `Ideal.span, `Set.image, `FunLike],
    "noncomputable abbrev _root_.Gate2Compat.Ideal_map.{u_1, u_2, u_3} {R : Type u_1} {S : Type u_2} {F : Type u_3} [_root_.Semiring R] [_root_.Semiring S] [_root_.FunLike F R S] (f : F) (I : _root_.Ideal R) : _root_.Ideal S := _root_.Ideal.span (_root_.Set.image f I)"),
  (`Gate2Compat.Ideal_comap, #[`Ideal.comap, `RingHomClass.toRingHom],
    "abbrev _root_.Gate2Compat.Ideal_comap.{u_1, u_2, u_3} {R : Type u_1} {S : Type u_2} {F : Type u_3} [_root_.Semiring R] [_root_.Semiring S] [_root_.FunLike F R S] [_root_.RingHomClass F R S] (f : F) (I : _root_.Ideal S) : _root_.Ideal R := _root_.Ideal.comap (_root_.RingHomClass.toRingHom f) I"),
  -- Additional missing Mathlib instance/projection constants observed in Phase B v4.38 Gate 2 runs
  (`Monoid.toNatPow, #[`Monoid, `NPow, `NPow.toPow],
    "noncomputable abbrev _root_.Monoid.toNatPow.{u} {M : Type u} [self : _root_.Monoid M] : Pow M Nat := self.toNPow.toPow"),
  (`Subalgebra.instModuleSubtypeMem, #[`Subalgebra, `Module],
    "noncomputable abbrev _root_.Subalgebra.instModuleSubtypeMem.{u_1, u_2} {R : Type u_1} {A : Type u_2} [_root_.CommSemiring R] [_root_.Semiring A] [_root_.Algebra R A] (S : _root_.Subalgebra R A) : _root_.Module R S := inferInstance"),
  (`PadicInt.instCommRing, #[`PadicInt, `CommRing],
    "noncomputable abbrev _root_.PadicInt.instCommRing (p : Nat) [Fact (Nat.Prime p)] : _root_.CommRing (_root_.PadicInt p) := inferInstance"),
  (`Subgroup.instMulAction, #[`Subgroup, `MulAction],
    "noncomputable abbrev _root_.Subgroup.instMulAction.{u_1, u_2} {G : Type u_1} [_root_.Group G] {α : Type u_2} [_root_.MulAction G α] (H : _root_.Subgroup G) : _root_.MulAction H α := inferInstance"),
  (`Polynomial.distribMulAction, #[`Polynomial, `DistribMulAction],
    "noncomputable abbrev _root_.Polynomial.distribMulAction.{u_1, u_2} {R : Type u_1} [_root_.Semiring R] {S : Type u_2} [_root_.Monoid S] [_root_.DistribMulAction S R] : _root_.DistribMulAction S (_root_.Polynomial R) := inferInstance"),
  (`Ideal.instAlgebraQuotientComapRingHomAlgebraMap, #[`Ideal, `Ideal.Quotient.mk, `Algebra.algebraMap],
    "noncomputable abbrev _root_.Ideal.instAlgebraQuotientComapRingHomAlgebraMap.{u_1, u_2} {R : Type u_1} {A : Type u_2} [_root_.CommRing R] [_root_.CommRing A] [_root_.Algebra R A] (I : _root_.Ideal A) : _root_.Algebra (R ⧸ _root_.Ideal.comap (_root_.Algebra.algebraMap R A) I) (A ⧸ I) := inferInstance"),
  (`LinearMap.convOne, #[`WithConv, `Coalgebra],
    "noncomputable abbrev _root_.LinearMap.convOne.{u_1, u_2, u_3} {R : Type u_1} {A : Type u_2} {C : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A] [_root_.Algebra R A] [_root_.AddCommMonoid C] [_root_.Module R C] [_root_.Coalgebra R C] : One (_root_.WithConv (C →ₗ[R] A)) := inferInstance"),
  (`ChainCompletePartialOrder.instOfCompleteLattice, #[`ChainCompletePartialOrder, `CompleteLattice],
    "noncomputable abbrev _root_.ChainCompletePartialOrder.instOfCompleteLattice.{u} (α : Type u) [_root_.CompleteLattice α] : _root_.ChainCompletePartialOrder α := inferInstance"),
  (`NumberField.InfinitePlace.Completion.instNormedField, #[`NumberField.InfinitePlace.Completion, `NormedField],
    "noncomputable abbrev _root_.NumberField.InfinitePlace.Completion.instNormedField.{u} {K : Type u} [_root_.Field K] (v : _root_.NumberField.InfinitePlace K) : _root_.NormedField (_root_.NumberField.InfinitePlace.Completion v) := inferInstance"),
  (`Polynomial.instIsDomainOfIsCancelAdd, #[`Polynomial, `IsCancelAdd, `IsDomain],
    "theorem _root_.Polynomial.instIsDomainOfIsCancelAdd.{u} {R : Type u} [_root_.Semiring R] [_root_.IsCancelAdd R] [_root_.IsDomain R] : _root_.IsDomain (_root_.Polynomial R) := inferInstance"),
  (`PreLp, #[`NormedAddCommGroup],
    "abbrev _root_.PreLp.{u_1, u_2} {α : Type u_1} (E : α → Type u_2) [∀ i, _root_.NormedAddCommGroup (E i)] : Type (max u_1 u_2) := ∀ i, E i"),
  (`Nat.hasNotBit, #[`Nat.land, `Nat.shiftRight],
    "protected def _root_.Nat.hasNotBit : Nat → Nat → Prop := fun m n => Nat.land 1 (m.shiftRight n) ≠ 1"),
  (`Subalgebra.module', #[`Subalgebra, `CommSemiring, `Semiring, `Algebra, `Module, `IsScalarTower],
    "noncomputable abbrev _root_.Subalgebra.module'.{u', u, v} {R' : Type u'} {R : Type u} {A : Type v} [_root_.CommSemiring R] [_root_.Semiring A] [_root_.Algebra R A] (S : _root_.Subalgebra R A) [_root_.Semiring R'] [SMul R' R] [_root_.Module R' A] [_root_.IsScalarTower R' R A] : _root_.Module R' S := inferInstance"),
  (`Group.fg_of_mul_group_fg, #[`AddGroup, `AddGroup.FG, `Group.FG, `Multiplicative],
    "theorem _root_.Group.fg_of_mul_group_fg.{u} {H : Type u} [_root_.AddGroup H] [_root_.AddGroup.FG H] : _root_.Group.FG (_root_.Multiplicative H) := inferInstance"),
  (`ConditionallyCompleteLattice.toSupSet, #[`ConditionallyCompleteLattice, `SupSet],
    "noncomputable abbrev _root_.ConditionallyCompleteLattice.toSupSet.{u} {α : Type u} [self : _root_.ConditionallyCompleteLattice α] : _root_.SupSet α := inferInstance"),
  (`CategoryTheory.End.mul, #[`CategoryTheory.Category, `CategoryTheory.End],
    "noncomputable abbrev _root_.CategoryTheory.End.mul.{v, u} {C : Type u} [_root_.CategoryTheory.Category.{v, u} C] {X : C} : Mul (_root_.CategoryTheory.End X) := inferInstance"),
  (`Polynomial.instDecidableEq, #[`Polynomial, `Semiring],
    "noncomputable abbrev _root_.Polynomial.instDecidableEq.{u} {R : Type u} [_root_.Semiring R] [DecidableEq R] : DecidableEq (_root_.Polynomial R) := Classical.decEq _"),
  (`Polynomial.smulZeroClass, #[`Polynomial, `Semiring, `SMulZeroClass],
    "noncomputable abbrev _root_.Polynomial.smulZeroClass.{u_1, u_2} {R : Type u_1} [_root_.Semiring R] {S : Type u_2} [_root_.SMulZeroClass S R] : _root_.SMulZeroClass S (_root_.Polynomial R) := inferInstance"),
  (`Polynomial.distribSMul, #[`Polynomial, `Semiring, `AddZeroClass, `DistribSMul],
    "noncomputable abbrev _root_.Polynomial.distribSMul.{u_1, u_2} {R : Type u_1} [_root_.Semiring R] {S : Type u_2} [_root_.AddZeroClass S] [_root_.DistribSMul S R] : _root_.DistribSMul S (_root_.Polynomial R) := inferInstance"),
  (`Gate2Compat.Subgroup_instMulAction, #[`Subgroup, `MulAction, `Group],
    "noncomputable abbrev _root_.Gate2Compat.Subgroup_instMulAction.{u_1, u_2} {G : Type u_1} {α : Type u_2} [_root_.Group G] [_root_.MulAction G α] (H : _root_.Subgroup G) : _root_.MulAction H α := inferInstance"),
  (`Gate2Compat.AlgEquiv_aut, #[`AlgEquiv.aut, `CommSemiring, `Semiring, `Algebra, `Group],
    "noncomputable abbrev _root_.Gate2Compat.AlgEquiv_aut.{u_1, u_2} {R : Type u_1} {A₁ : Type u_2} [_root_.CommSemiring R] [_root_.Semiring A₁] [_root_.Algebra R A₁] : _root_.Group (A₁ ≃ₐ[R] A₁) := _root_.AlgEquiv.aut"),
  (`Gate2Compat.AlgEquiv_mk, #[`AlgEquiv.ofCommutes, `CommSemiring, `Semiring, `Algebra, `Equiv, `RingEquiv],
    "abbrev _root_.Gate2Compat.AlgEquiv_mk.{u_1, u_2, u_3} {R : Type u_1} {A : Type u_2} {B : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A] [_root_.Semiring B] [_root_.Algebra R A] [_root_.Algebra R B] (toEquiv : _root_.Equiv A B) (map_mul' : ∀ x y : A, toEquiv (x * y) = toEquiv x * toEquiv y) (map_add' : ∀ x y : A, toEquiv (x + y) = toEquiv x + toEquiv y) (commutes' : ∀ r : R, toEquiv (_root_.Algebra.algebraMap R A r) = _root_.Algebra.algebraMap R B r) : A ≃ₐ[R] B := _root_.AlgEquiv.ofCommutes { toEquiv := toEquiv, map_mul' := map_mul', map_add' := map_add' } commutes'"),
  (`Gate2Compat.AlgEquiv_trans, #[`AlgEquiv.trans, `CommSemiring, `Semiring, `Algebra],
    "abbrev _root_.Gate2Compat.AlgEquiv_trans.{u_1, u_2, u_3, u_4} {R : Type u_1} {A₁ : Type u_2} {A₂ : Type u_3} {A₃ : Type u_4} [_root_.CommSemiring R] [_root_.Semiring A₁] [_root_.Semiring A₂] [_root_.Semiring A₃] [_root_.Algebra R A₁] [_root_.Algebra R A₂] [_root_.Algebra R A₃] (e₁ : A₁ ≃ₐ[R] A₂) (e₂ : A₂ ≃ₐ[R] A₃) : A₁ ≃ₐ[R] A₃ := _root_.AlgEquiv.trans e₁ e₂"),
  (`Gate2Compat.AlgEquiv_symm, #[`AlgEquiv.symm, `CommSemiring, `Semiring, `Algebra],
    "abbrev _root_.Gate2Compat.AlgEquiv_symm.{u_1, u_2, u_3} {R : Type u_1} {A₁ : Type u_2} {A₂ : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A₁] [_root_.Semiring A₂] [_root_.Algebra R A₁] [_root_.Algebra R A₂] (e : A₁ ≃ₐ[R] A₂) : A₂ ≃ₐ[R] A₁ := _root_.AlgEquiv.symm e"),
  (`Gate2Compat.AlgEquiv_refl, #[`AlgEquiv.refl, `CommSemiring, `Semiring, `Algebra],
    "abbrev _root_.Gate2Compat.AlgEquiv_refl.{u_1, u_2} {R : Type u_1} {A₁ : Type u_2} [_root_.CommSemiring R] [_root_.Semiring A₁] [_root_.Algebra R A₁] : A₁ ≃ₐ[R] A₁ := _root_.AlgEquiv.refl"),
  (`Gate2Compat.AlgEquiv_toRingEquiv, #[`AlgEquiv.toRingEquiv, `CommSemiring, `Semiring, `Algebra],
    "abbrev _root_.Gate2Compat.AlgEquiv_toRingEquiv.{u_1, u_2, u_3} {R : Type u_1} {A : Type u_2} {B : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A] [_root_.Semiring B] [_root_.Algebra R A] [_root_.Algebra R B] (e : A ≃ₐ[R] B) : A ≃+* B := _root_.AlgEquiv.toRingEquiv e"),
  (`Gate2Compat.AlgEquiv_toAddEquiv, #[`AlgEquiv.toAddEquiv, `CommSemiring, `Semiring, `Algebra],
    "abbrev _root_.Gate2Compat.AlgEquiv_toAddEquiv.{u_1, u_2, u_3} {R : Type u_1} {A : Type u_2} {B : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A] [_root_.Semiring B] [_root_.Algebra R A] [_root_.Algebra R B] (e : A ≃ₐ[R] B) : A ≃+ B := _root_.AlgEquiv.toAddEquiv e"),
  (`Gate2Compat.AlgEquiv_toMulEquiv, #[`AlgEquiv.toMulEquiv, `CommSemiring, `Semiring, `Algebra],
    "abbrev _root_.Gate2Compat.AlgEquiv_toMulEquiv.{u_1, u_2, u_3} {R : Type u_1} {A : Type u_2} {B : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A] [_root_.Semiring B] [_root_.Algebra R A] [_root_.Algebra R B] (e : A ≃ₐ[R] B) : A ≃* B := _root_.AlgEquiv.toMulEquiv e"),
  (`Gate2Compat.AlgEquiv_toLinearEquiv, #[`AlgEquiv.toLinearEquiv, `CommSemiring, `Semiring, `Algebra, `LinearEquiv],
    "abbrev _root_.Gate2Compat.AlgEquiv_toLinearEquiv.{u_1, u_2, u_3} {R : Type u_1} {A₁ : Type u_2} {A₂ : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A₁] [_root_.Semiring A₂] [_root_.Algebra R A₁] [_root_.Algebra R A₂] (e : A₁ ≃ₐ[R] A₂) : A₁ ≃ₗ[R] A₂ := _root_.AlgEquiv.toLinearEquiv e"),
  (`Gate2Compat.AlgEquiv_toLinearMap, #[`AlgEquiv.toLinearMap, `CommSemiring, `Semiring, `Algebra, `LinearMap],
    "abbrev _root_.Gate2Compat.AlgEquiv_toLinearMap.{u_1, u_2, u_3} {R : Type u_1} {A₁ : Type u_2} {A₂ : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A₁] [_root_.Semiring A₂] [_root_.Algebra R A₁] [_root_.Algebra R A₂] (e : A₁ ≃ₐ[R] A₂) : A₁ →ₗ[R] A₂ := _root_.AlgEquiv.toLinearMap e"),
  (`Gate2Compat.TruncatedWittVector, #[`TruncatedWittVector],
    "abbrev _root_.Gate2Compat.TruncatedWittVector.{u} (_ : Nat) (n : Nat) (R : Type u) : Type u := Fin n → R"),
  (`Gate2Compat.Semiring_mk, #[`Semiring, `AddCommMonoid, `Monoid],
    "abbrev _root_.Gate2Compat.Semiring_mk.{u} {α : Type u} [toAddCommMonoid : _root_.AddCommMonoid α] [toMonoid : _root_.Monoid α] (left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c) (right_distrib : ∀ a b c : α, (a + b) * c = a * c + b * c) (zero_mul : ∀ a : α, 0 * a = 0) (mul_zero : ∀ a : α, a * 0 = 0) [toNatCast : NatCast α] (natCast_zero : (Nat.cast 0 : α) = 0) (natCast_succ : ∀ n : Nat, (Nat.cast (n + 1) : α) = (Nat.cast n : α) + 1) : _root_.Semiring α := { toAddCommMonoid := toAddCommMonoid, toMonoid := toMonoid, left_distrib := left_distrib, right_distrib := right_distrib, zero_mul := zero_mul, mul_zero := mul_zero, toNatCast := toNatCast, natCast_zero := natCast_zero, natCast_succ := natCast_succ }"),
  (`Gate2Compat.NonUnitalNonAssocRing_mk, #[`NonUnitalNonAssocRing, `AddCommGroup],
    "abbrev _root_.Gate2Compat.NonUnitalNonAssocRing_mk.{u} {α : Type u} [toAddCommGroup : _root_.AddCommGroup α] [toMul : Mul α] (left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c) (right_distrib : ∀ a b c : α, (a + b) * c = a * c + b * c) (zero_mul : ∀ a : α, 0 * a = 0) (mul_zero : ∀ a : α, a * 0 = 0) : _root_.NonUnitalNonAssocRing α := { toAddCommGroup := toAddCommGroup, toMul := toMul, left_distrib := left_distrib, right_distrib := right_distrib, zero_mul := zero_mul, mul_zero := mul_zero }"),
  (`Gate2Compat.RingEquiv_mapMatrix, #[`RingEquiv.mapMatrix, `Fintype, `NonAssocSemiring, `Matrix],
    "abbrev _root_.Gate2Compat.RingEquiv_mapMatrix.{u_1, u_2, u_3} {m : Type u_1} {α : Type u_2} {β : Type u_3} [_root_.Fintype m] [DecidableEq m] [_root_.NonAssocSemiring α] [_root_.NonAssocSemiring β] (f : α ≃+* β) : _root_.Matrix m m α ≃+* _root_.Matrix m m β := _root_.RingEquiv.mapMatrix f"),
  (`Gate2Compat.Set_Icc_instZero, #[`Set.Icc, `Semiring, `PartialOrder, `IsOrderedRing],
    "noncomputable abbrev _root_.Gate2Compat.Set_Icc_instZero.{u} {R : Type u} [_root_.Semiring R] [_root_.PartialOrder R] [_root_.IsOrderedRing R] : Zero (_root_.Set.Icc (0 : R) (1 : R)) := inferInstance"),
  (`Gate2Compat.Set_Icc_instOne, #[`Set.Icc, `Semiring, `PartialOrder, `IsOrderedRing],
    "noncomputable abbrev _root_.Gate2Compat.Set_Icc_instOne.{u} {R : Type u} [_root_.Semiring R] [_root_.PartialOrder R] [_root_.IsOrderedRing R] : One (_root_.Set.Icc (0 : R) (1 : R)) := inferInstance"),
  (`Gate2Compat.Monoid_mk, #[`Monoid.mk, `Semigroup, `NPow],
    "abbrev _root_.Gate2Compat.Monoid_mk.{u} {M : Type u} [toSemigroup : _root_.Semigroup M] [toOne : One M] (one_mul : ∀ a : M, 1 * a = a) (mul_one : ∀ a : M, a * 1 = a) [toNPow : _root_.NPow M] (npow_zero : ∀ x : M, x ^ 0 = 1) (npow_succ : ∀ (n : Nat) (x : M), x ^ (n + 1) = x ^ n * x) : _root_.Monoid M := @_root_.Monoid.mk M toOne toSemigroup.toMul toSemigroup.mul_assoc one_mul mul_one toNPow npow_zero npow_succ"),
  (`Gate2Compat.AddMonoid_mk, #[`AddMonoid.mk, `AddSemigroup, `NSMul],
    "abbrev _root_.Gate2Compat.AddMonoid_mk.{u} {M : Type u} [toAddSemigroup : _root_.AddSemigroup M] [toZero : Zero M] (zero_add : ∀ a : M, 0 + a = a) (add_zero : ∀ a : M, a + 0 = a) [toNSMul : _root_.NSMul M] (nsmul_zero : ∀ x : M, 0 • x = 0) (nsmul_succ : ∀ (n : Nat) (x : M), (n + 1) • x = n • x + x) : _root_.AddMonoid M := @_root_.AddMonoid.mk M toZero toAddSemigroup.toAdd toAddSemigroup.add_assoc zero_add add_zero toNSMul nsmul_zero nsmul_succ"),
  (`Gate2Compat.AlgEquiv_instFunLike, #[`AlgEquiv.instFunLike, `CommSemiring, `Semiring, `Algebra, `FunLike],
    "abbrev _root_.Gate2Compat.AlgEquiv_instFunLike.{u_1, u_2, u_3} {R : Type u_1} {A₁ : Type u_2} {A₂ : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A₁] [_root_.Semiring A₂] [_root_.Algebra R A₁] [_root_.Algebra R A₂] : _root_.FunLike (A₁ ≃ₐ[R] A₂) A₁ A₂ := _root_.AlgEquiv.instFunLike"),
  (`Gate2Compat.AlgEquiv_instEquivLike, #[`AlgEquiv.instEquivLike, `CommSemiring, `Semiring, `Algebra, `EquivLike],
    "abbrev _root_.Gate2Compat.AlgEquiv_instEquivLike.{u_1, u_2, u_3} {R : Type u_1} {A₁ : Type u_2} {A₂ : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A₁] [_root_.Semiring A₂] [_root_.Algebra R A₁] [_root_.Algebra R A₂] : _root_.EquivLike (A₁ ≃ₐ[R] A₂) A₁ A₂ := _root_.AlgEquiv.instEquivLike"),
  (`Gate2Compat.AlgEquiv_instAlgEquivClass, #[`AlgEquiv.instAlgEquivClass, `CommSemiring, `Semiring, `Algebra, `AlgEquivClass],
    "abbrev _root_.Gate2Compat.AlgEquiv_instAlgEquivClass.{u_1, u_2, u_3} {R : Type u_1} {A₁ : Type u_2} {A₂ : Type u_3} [_root_.CommSemiring R] [_root_.Semiring A₁] [_root_.Semiring A₂] [_root_.Algebra R A₁] [_root_.Algebra R A₂] : _root_.AlgEquivClass (A₁ ≃ₐ[R] A₂) R A₁ A₂ := _root_.AlgEquiv.instAlgEquivClass"),
  (`Gate2Compat.AlgEquiv_applyMulSemiringAction, #[`AlgEquiv.applyMulSemiringAction, `CommSemiring, `Semiring, `Algebra, `MulSemiringAction],
    "abbrev _root_.Gate2Compat.AlgEquiv_applyMulSemiringAction.{u_1, u_2} {R : Type u_1} {A₁ : Type u_2} [_root_.CommSemiring R] [_root_.Semiring A₁] [_root_.Algebra R A₁] : _root_.MulSemiringAction (A₁ ≃ₐ[R] A₁) A₁ := _root_.AlgEquiv.applyMulSemiringAction"),
  (`Gate2Compat.instSMulZeroClass, #[`instSMulZeroClass, `Group, `GroupWithZero, `MulDistribMulAction, `SMulZeroClass],
    "abbrev _root_.Gate2Compat.instSMulZeroClass.{u_1, u_2} {α : Type u_1} {β : Type u_2} [_root_.Group α] [_root_.GroupWithZero β] [_root_.MulDistribMulAction α β] : _root_.SMulZeroClass α β := _root_.instSMulZeroClass"),
  -- `MultilinearMap` generalized to semilinear `(Π i, M i) →ₘₛₗ[σ] N` in Mathlib v4.38
  (`Gate2Compat.MultilinearMap, #[`MultilinearMap, `Semiring, `AddCommMonoid, `Module, `RingHom.id],
    "abbrev _root_.Gate2Compat.MultilinearMap.{uR, uι, v₁, v₂} (R : Type uR) {ι : Type uι} (M₁ : ι → Type v₁) (M₂ : Type v₂) [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] : Type (max uι v₁ v₂) := _root_.MultilinearMap (_root_.RingHom.id R) M₁ M₂"),
  (`Gate2Compat.MultilinearMap_mk, #[`Gate2Compat.MultilinearMap, `MultilinearMap.mk, `Function.update],
    "abbrev _root_.Gate2Compat.MultilinearMap_mk.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] (toFun : (∀ i, M₁ i) → M₂) (map_update_add' : ∀ [DecidableEq ι] (m : ∀ i, M₁ i) (i : ι) (x y : M₁ i), toFun (Function.update m i (x + y)) = toFun (Function.update m i x) + toFun (Function.update m i y)) (map_update_smul' : ∀ [DecidableEq ι] (m : ∀ i, M₁ i) (i : ι) (c : R) (x : M₁ i), toFun (Function.update m i (c • x)) = c • toFun (Function.update m i x)) : _root_.Gate2Compat.MultilinearMap R M₁ M₂ := _root_.MultilinearMap.mk (σ := _root_.RingHom.id R) toFun map_update_add' map_update_smul'"),
  (`Gate2Compat.MultilinearMap_toFun, #[`Gate2Compat.MultilinearMap, `MultilinearMap.toFun],
    "abbrev _root_.Gate2Compat.MultilinearMap_toFun.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] (f : _root_.Gate2Compat.MultilinearMap R M₁ M₂) : (∀ i, M₁ i) → M₂ := _root_.MultilinearMap.toFun f"),
  (`Gate2Compat.MultilinearMap_mk', #[`Gate2Compat.MultilinearMap, `MultilinearMap.mk', `Function.update],
    "abbrev _root_.Gate2Compat.MultilinearMap_mk'.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] [DecidableEq ι] (f : (∀ i, M₁ i) → M₂) (h₁ : ∀ (m : ∀ i, M₁ i) (i : ι) (x y : M₁ i), f (Function.update m i (x + y)) = f (Function.update m i x) + f (Function.update m i y)) (h₂ : ∀ (m : ∀ i, M₁ i) (i : ι) (c : R) (x : M₁ i), f (Function.update m i (c • x)) = c • f (Function.update m i x)) : _root_.Gate2Compat.MultilinearMap R M₁ M₂ := _root_.MultilinearMap.mk' (σ := _root_.RingHom.id R) f h₁ h₂"),
  (`Gate2Compat.MultilinearMap_instFunLikeForall, #[`Gate2Compat.MultilinearMap, `FunLike],
    "abbrev _root_.Gate2Compat.MultilinearMap_instFunLikeForall.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] : _root_.FunLike (_root_.Gate2Compat.MultilinearMap R M₁ M₂) (∀ i, M₁ i) M₂ := inferInstance"),
  (`Gate2Compat.MultilinearMap_instAdd, #[`Gate2Compat.MultilinearMap],
    "abbrev _root_.Gate2Compat.MultilinearMap_instAdd.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] : Add (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_instZero, #[`Gate2Compat.MultilinearMap],
    "abbrev _root_.Gate2Compat.MultilinearMap_instZero.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] : Zero (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_instInhabited, #[`Gate2Compat.MultilinearMap],
    "abbrev _root_.Gate2Compat.MultilinearMap_instInhabited.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] : Inhabited (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_instNeg, #[`Gate2Compat.MultilinearMap, `AddCommGroup],
    "abbrev _root_.Gate2Compat.MultilinearMap_instNeg.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommGroup M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] : Neg (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_instSub, #[`Gate2Compat.MultilinearMap, `AddCommGroup],
    "abbrev _root_.Gate2Compat.MultilinearMap_instSub.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommGroup M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] : Sub (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_instAddMonoid, #[`Gate2Compat.MultilinearMap, `AddMonoid],
    "abbrev _root_.Gate2Compat.MultilinearMap_instAddMonoid.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] : _root_.AddMonoid (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_addCommMonoid, #[`Gate2Compat.MultilinearMap, `AddCommMonoid],
    "abbrev _root_.Gate2Compat.MultilinearMap_addCommMonoid.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] : _root_.AddCommMonoid (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_instAddCommGroup, #[`Gate2Compat.MultilinearMap, `AddCommGroup],
    "abbrev _root_.Gate2Compat.MultilinearMap_instAddCommGroup.{uR, uι, v₁, v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommGroup M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] : _root_.AddCommGroup (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_instSMul, #[`Gate2Compat.MultilinearMap, `DistribSMul, `SMulCommClass],
    "abbrev _root_.Gate2Compat.MultilinearMap_instSMul.{uR, uS, uι, v₁, v₂} {R : Type uR} {S : Type uS} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] [_root_.DistribSMul S M₂] [_root_.SMulCommClass R S M₂] : SMul S (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_instDistribMulActionOfSMulCommClass, #[`Gate2Compat.MultilinearMap, `Monoid, `DistribMulAction, `SMulCommClass],
    "abbrev _root_.Gate2Compat.MultilinearMap_instDistribMulActionOfSMulCommClass.{uR, uS, uι, v₁, v₂} {R : Type uR} {S : Type uS} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [(i : ι) → _root_.AddCommMonoid (M₁ i)] [(i : ι) → _root_.Module R (M₁ i)] [_root_.AddCommMonoid M₂] [_root_.Module R M₂] [_root_.Monoid S] [_root_.DistribMulAction S M₂] [_root_.SMulCommClass R S M₂] : _root_.DistribMulAction S (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_instModule, #[`Gate2Compat.MultilinearMap, `SMulCommClass],
    "abbrev _root_.Gate2Compat.MultilinearMap_instModule.{uR, uS, uι, v₁, v₂} {R : Type uR} {S : Type uS} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} [_root_.Semiring R] [(i : ι) → _root_.AddCommMonoid (M₁ i)] [(i : ι) → _root_.Module R (M₁ i)] [_root_.AddCommMonoid M₂] [_root_.Module R M₂] [_root_.Semiring S] [_root_.Module S M₂] [_root_.SMulCommClass R S M₂] : _root_.Module S (_root_.Gate2Compat.MultilinearMap R M₁ M₂) := inferInstance"),
  (`Gate2Compat.MultilinearMap_compLinearMap, #[`Gate2Compat.MultilinearMap, `MultilinearMap.compLinearMap, `LinearMap],
    "abbrev _root_.Gate2Compat.MultilinearMap_compLinearMap.{uR, uι, v₁, v₁', v₂} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₁' : ι → Type v₁'} {M₂ : Type v₂} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] [∀ i, _root_.AddCommMonoid (M₁' i)] [∀ i, _root_.Module R (M₁' i)] (g : _root_.Gate2Compat.MultilinearMap R M₁' M₂) (f : ∀ i, M₁ i →ₗ[R] M₁' i) : _root_.Gate2Compat.MultilinearMap R M₁ M₂ := _root_.MultilinearMap.compLinearMap g f"),
  (`Gate2Compat.LinearMap_compMultilinearMap, #[`Gate2Compat.MultilinearMap, `LinearMap.compMultilinearMap, `LinearMap],
    "abbrev _root_.Gate2Compat.LinearMap_compMultilinearMap.{uR, uι, v₁, v₂, v₃} {R : Type uR} {ι : Type uι} {M₁ : ι → Type v₁} {M₂ : Type v₂} {M₃ : Type v₃} [_root_.Semiring R] [∀ i, _root_.AddCommMonoid (M₁ i)] [_root_.AddCommMonoid M₂] [_root_.AddCommMonoid M₃] [∀ i, _root_.Module R (M₁ i)] [_root_.Module R M₂] [_root_.Module R M₃] (g : M₂ →ₗ[R] M₃) (f : _root_.Gate2Compat.MultilinearMap R M₁ M₂) : _root_.Gate2Compat.MultilinearMap R M₁ M₃ := _root_.LinearMap.compMultilinearMap g f"),
  (`Gate2Compat.MultilinearMap_currySum, #[`Gate2Compat.MultilinearMap, `MultilinearMap.currySum, `CommSemiring],
    "abbrev _root_.Gate2Compat.MultilinearMap_currySum.{uR, uι, uι', v₂, uN} {R : Type uR} {ι : Type uι} {ι' : Type uι'} {M₂ : Type v₂} [_root_.CommSemiring R] [_root_.AddCommMonoid M₂] [_root_.Module R M₂] {N : (ι ⊕ ι') → Type uN} [∀ i, _root_.AddCommMonoid (N i)] [∀ i, _root_.Module R (N i)] (f : _root_.Gate2Compat.MultilinearMap R N M₂) : _root_.Gate2Compat.MultilinearMap R (fun i : ι ↦ N (.inl i)) (_root_.Gate2Compat.MultilinearMap R (fun i : ι' ↦ N (.inr i)) M₂) := _root_.MultilinearMap.currySum f"),
  (`Gate2Compat.MultilinearMap_domCoprod, #[`Gate2Compat.MultilinearMap, `MultilinearMap.domCoprod, `TensorProduct, `CommSemiring],
    "abbrev _root_.Gate2Compat.MultilinearMap_domCoprod.{uR, uι₁, uι₂, uN₁, uN₂, uN} {R : Type uR} {ι₁ : Type uι₁} {ι₂ : Type uι₂} [_root_.CommSemiring R] {N₁ : Type uN₁} [_root_.AddCommMonoid N₁] [_root_.Module R N₁] {N₂ : Type uN₂} [_root_.AddCommMonoid N₂] [_root_.Module R N₂] {N : Type uN} [_root_.AddCommMonoid N] [_root_.Module R N] (a : _root_.Gate2Compat.MultilinearMap R (fun _ : ι₁ => N) N₁) (b : _root_.Gate2Compat.MultilinearMap R (fun _ : ι₂ => N) N₂) : _root_.Gate2Compat.MultilinearMap R (fun _ : ι₁ ⊕ ι₂ => N) (_root_.TensorProduct R N₁ N₂) := _root_.MultilinearMap.domCoprod a b"),
  (`Gate2Compat.MultilinearMap_domDomCongr, #[`Gate2Compat.MultilinearMap, `MultilinearMap.domDomCongr, `Equiv],
    "abbrev _root_.Gate2Compat.MultilinearMap_domDomCongr.{uR, v₂, v₃, uι₁, uι₂} {R : Type uR} {M₂ : Type v₂} {M₃ : Type v₃} [_root_.Semiring R] [_root_.AddCommMonoid M₂] [_root_.AddCommMonoid M₃] [_root_.Module R M₂] [_root_.Module R M₃] {ι₁ : Type uι₁} {ι₂ : Type uι₂} (σ : ι₁ ≃ ι₂) (m : _root_.Gate2Compat.MultilinearMap R (fun _ : ι₁ => M₂) M₃) : _root_.Gate2Compat.MultilinearMap R (fun _ : ι₂ => M₂) M₃ := _root_.MultilinearMap.domDomCongr σ m"),
  (`Gate2Compat.MultilinearMap_ofSubsingleton_l, #[`Gate2Compat.MultilinearMap, `MultilinearMap.ofSubsingletonₗ, `LinearEquiv, `SMulCommClass],
    "abbrev _root_.Gate2Compat.MultilinearMap_ofSubsingleton_l.{uR, uS, uι, v₂, v₃} {R : Type uR} {S : Type uS} {ι : Type uι} {M₂ : Type v₂} {M₃ : Type v₃} [_root_.Semiring R] [_root_.AddCommMonoid M₂] [_root_.Module R M₂] [_root_.Semiring S] [_root_.AddCommMonoid M₃] [_root_.Module S M₃] [_root_.Module R M₃] [_root_.SMulCommClass R S M₃] [Subsingleton ι] (i : ι) : (M₂ →ₗ[R] M₃) ≃ₗ[S] _root_.Gate2Compat.MultilinearMap R (fun _ : ι ↦ M₂) M₃ := _root_.MultilinearMap.ofSubsingletonₗ i"),
  (`TopCat.Sheaf.instAbelian, #[`TopCat.Sheaf, `TopologicalSpace.Opens.grothendieckTopology, `CategoryTheory.HasSheafify, `CategoryTheory.Abelian],
    "noncomputable abbrev _root_.TopCat.Sheaf.instAbelian.{u, v₁, v₂} {X : _root_.TopCat.{u}} {C : Type v₁} [_root_.CategoryTheory.Category.{v₂} C] [_root_.CategoryTheory.HasSheafify (_root_.TopologicalSpace.Opens.grothendieckTopology X) C] [_root_.CategoryTheory.Abelian C] : _root_.CategoryTheory.Abelian (_root_.TopCat.Sheaf C X) := inferInstanceAs (_root_.CategoryTheory.Abelian (_root_.CategoryTheory.Sheaf _ _))")
]

elab "#gate2_install_compat" : command => do
  for (target, prereqs, src) in gate2CompatShims do
    tryInstallCompatShim target prereqs src

elab "#tengoku_import_parse " path:str : command => do
  let contents <- IO.FS.readFile path.getString
  match TengokuImport.runImport contents with
  | .error e => throwError "parse failed: {e}"
  | .ok newConstants => importedConstantsRef.set newConstants

elab "#tengoku_replay_entry " id:str names:str : command => do
  let all <- importedConstantsRef.get
  let roots := ((names.getString.splitOn ",").filter (· != "")).map parseDottedName
  -- A root the export doesn't contain used to be skipped SILENTLY by
  -- reachableFrom (an empty replay looks identical to a successful one),
  -- which is how 31 translations got "verified" against nothing. Fail loudly
  -- here, with the GATE2_FAIL marker the daemon keys its verdict on, so an
  -- unqualified name (`IsRed_nil` vs `ThreeC2.IsRed_nil`) or a missing
  -- per-id export can never again pass as a replay.
  let missing := roots.filter (fun n => (all[n]?).isNone)
  if !missing.isEmpty then
    let shown := String.intercalate "," (missing.map toString)
    logInfo m!"GATE2_FAIL reason=old_name_not_in_export id={id.getString} names={shown} — nothing was replayed; the export loaded for this id does not contain these names"
    throwError "tengoku_replay_entry: names not in export: {shown}"
  let closure := statementReach all roots
  let env <- getEnv
  -- A closure name that ALREADY exists in the target environment used to be
  -- skipped on name alone, silently binding the original theorem's references
  -- to whatever native declaration happens to share the name. That is exactly
  -- how FreeMagma.Fin0_impossible got "verified" against Mathlib's FreeMagma
  -- (constructors of/mul) instead of the corpus's own (Leaf/Fork): same name,
  -- different type. A name may be reused from the environment ONLY if the
  -- native declaration is structurally the same thing as the exported one;
  -- anything else is a collision and the replay refuses, loudly.
  let delta := closure.filter (fun n _ => (env.find? n).isNone)
  -- Only the BOUNDARY matters: native names that a declaration we are about
  -- to replay references directly (in its statement or its proof), plus any
  -- root that already exists natively. A name reachable only through the
  -- proofs of native declarations is the target toolchain's own business —
  -- checking it too flagged private core matchers and reformulated core
  -- lemmas that no replayed declaration ever touches.
  let mut boundary : NameSet := {}
  for (_, ci) in delta.toList do
    for c in ci.type.getUsedConstants do
      if (env.find? c).isSome then boundary := boundary.insert c
    if let some v := ci.value? then
      for c in v.getUsedConstants do
        if (env.find? c).isSome then boundary := boundary.insert c
  for r in roots do
    if (env.find? r).isSome then boundary := boundary.insert r
  let mut collisions : List String := []
  let mut details : List MessageData := []
  for n in boundary.toList do
    match all[n]?, env.find? n with
    | some ci, some native =>
      if !(tengokuCompatible (roots.contains n) ((env.getModuleIdxFor? n).isNone) ci native) then
        collisions := s!"{n}" :: collisions
        -- Show the first few actual differences so a false positive (e.g. an
        -- annotation-only type difference) is diagnosable from the log alone.
        if details.length < 3 then
          details := m!"{n}: export type = {ci.type} | native type = {native.type}" :: details
    | _, _ => pure ()
  if !collisions.isEmpty then
    let shown := String.intercalate "," collisions
    logInfo m!"GATE2_FAIL reason=name_collision names={shown} — these names already exist in the target environment with a DIFFERENT definition than the original's export; the original cannot be replayed faithfully without renaming them. First differences: {MessageData.joinSep details.reverse m!" ;; "}"
    throwError "tengoku_replay_entry: name collision with the target environment: {shown}"
  liftCoreM (TengokuImport.replayIntoCoreEnv delta)
"""

# The environment is the tree, not a Mathlib checkout.
_HEADER = _HEADER.replace("import Mathlib\n", f"import {GATE2_TREE_IMPORT}\n", 1)


def _escape_lean_string(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


# The shared export.ndjson is one combined lean4export invocation covering
# the original 220 CompeteMath entries — its internal name/level/expr indices
# are only unique WITHIN that single file, not globally. A theorem exported
# later in a SEPARATE lean4export run starts its own indices back at 0, so
# blindly appending a new export's lines to the shared file would silently
# collide with existing indices and corrupt lookups for entries that already
# work. Per-id override files avoid that entirely: each stays a fully
# self-contained lean4export output, loaded on its own instead of merged.
# Falls back to the shared file for every id that doesn't have one — the
# original 220 are untouched by this.
def _resolve_export_path(old_id: str) -> str:
    override = os.path.join(os.path.dirname(OLD_EXPORT_PATH), "exports", f"{old_id}.ndjson")
    return override if os.path.isfile(override) else OLD_EXPORT_PATH


# _HEADER above already imports Lean/Mathlib/Vendor before the replay commands
# run — an `import` anywhere but the very start of the file is illegal in Lean,
# so an agent-submitted new_script that ALSO opens with its own `import Mathlib`
# (agents do this — it's a normal habit for a "full standalone script") lands
# mid-file and Lean rejects it outright, with the real cause buried under a
# cascade of unrelated-looking "unknown constant"/"incorrect universe levels"
# errors from everything after it failing to elaborate. Strip a leading import
# of something _HEADER already provides rather than let every submission
# rediscover this the hard way.
_LEADING_IMPORT_RE = re.compile(r"^\s*(?:import\s+[\w.«»]+\s*\n)+", re.MULTILINE)  # the tree's root import covers them all


def _build_verification_file(
    old_id: str,
    old_export_names: str,
    new_script: str,
    bridge_decl_name: str,
    proof_text: str,
) -> str:
    export_path = _resolve_export_path(old_id)
    cleaned_script = _LEADING_IMPORT_RE.sub("", new_script.strip())
    # Candidate FIRST, replay SECOND. The replay only adds closure names the
    # environment does not already have, and checks every one it finds
    # (type-level for Mathlib natives, type AND body for names the candidate
    # itself defined). That is what lets a self-contained candidate reproduce
    # the original's definitions under their original names — `Magma`,
    # `Equation1443`, the private abbrevs — and have the replayed theorem
    # genuinely share them, instead of colliding with them: with the replay
    # first, every such definition in the candidate was "already declared"
    # and the candidate never elaborated at all.
    parts = [
        _HEADER,
        "#gate2_install_compat\n",
        f'#tengoku_import_parse "{_escape_lean_string(export_path)}"\n',
        "\n-- Candidate translation, submitted verbatim:\n",
        cleaned_script.strip() + "\n",
        "\n-- Original, replayed from its export around the candidate's definitions:\n",
        f'#tengoku_replay_entry "{_escape_lean_string(old_id)}" "{_escape_lean_string(old_export_names)}"\n',
        "\n-- Gate 2 check:\n",
    ]
    return "".join(parts)


# `.*$` with MULTILINE stops at the first newline — wrong here, since Lean's
# pretty-printer wraps long expressions (exactly what `goal=`/`new_statement=`
# now include) across multiple indented lines. #gate2_verify is always the
# LAST command we generate, so there is nothing meaningful after its message —
# capture everything from the marker to the end of output instead of trying
# to bound it by line. (DOTALL makes `.` match newlines too.)
_PASS_RE = re.compile(r"GATE2_PASS\b.*\Z", re.DOTALL)
_FAIL_RE = re.compile(r"GATE2_FAIL\b.*\Z", re.DOTALL)


# One resident `lake serve` keeps the tree's imports loaded; each check is a
# didChange of a sandbox file + waitForDiagnostics (see lsp_driver.py). The
# verification text is still written to `file_path` for inspection; what
# gets elaborated is that text, in the resident process.
elaborator = ResidentElaborator(GATE2_PROJECT_DIR)


async def _run_lean(file_path: str) -> tuple[int, str]:
    with open(file_path, "r", encoding="utf-8") as f:
        text = f.read()
    return await elaborator.elaborate(text, VERIFY_TIMEOUT)


@mcp.tool()
async def gate2_verify_entailment(
    old_id: str,
    old_export_names: str,
    new_script: str,
    new_theorem_name: str,
    old_theorem_name: str,
    bridge_decl_name: str,
    proof_text: str,
) -> str:
    """Emissary-Archangel Gate 2 — statement entailment check.

    Verifies that `new_theorem_name` (defined inside `new_script`, which you
    submit verbatim — a full, self-contained candidate translation) proves at
    least as much as `old_theorem_name` (an original theorem replayed
    unmodified from the pre-translation export, identified by `old_id` +
    `old_export_names`, exactly as recorded in Tengoku) — i.e. it kernel-checks
    `new_theorem_name's type -> old_theorem_name's type`.

    You do NOT write `new_theorem_name -> old_theorem_name` as Lean syntax —
    that is a category error (a theorem's name in term position denotes its
    PROOF, not its statement). Instead, submit only `proof_text`: a raw Lean
    term/tactic proof (e.g. "fun h => h" or "by intro h; exact h") of the
    entailment. The harness builds the actual goal type directly from the two
    theorems' already-elaborated types and elaborates your proof against
    that — you cannot fake or bypass this from the agent side.

    Returns a plain-text verdict: "GATE2_PASS ..." on success, or
    "GATE2_FAIL reason=<reason> ..." with the real elaborator/kernel error on
    failure. This is deterministic and kernel-backed — same guarantee as
    verify_full_script, applied to a different question (sameness of claim,
    not mere compilability).
    """
    run_id = uuid.uuid4().hex[:12]
    file_path = os.path.join(tempfile.gettempdir(), f"gate2_{run_id}.lean")
    content = _build_verification_file(
        old_id, old_export_names, new_script, bridge_decl_name, proof_text
    )
    content += (
        f'#gate2_verify "{_escape_lean_string(new_theorem_name)}" '
        f'"{_escape_lean_string(old_theorem_name)}" '
        f'"{_escape_lean_string(bridge_decl_name)}" '
        f'"{_escape_lean_string(proof_text)}"\n'
    )
    with open(file_path, "w") as f:
        f.write(content)

    logger.info("gate2 run %s: old_id=%s new=%s old=%s", run_id, old_id, new_theorem_name, old_theorem_name)
    try:
        rc, output = await _run_lean(file_path)
    finally:
        try:
            os.remove(file_path)
        except OSError:
            pass

    pass_match = _PASS_RE.search(output)
    fail_match = _FAIL_RE.search(output)
    # a kernel refusal that surfaced as its own error line is a refusal, whatever else the output says
    if pass_match and not fail_match and "error: (kernel)" not in output:
        logger.info("gate2 run %s: PASS", run_id)
        return f"✅ {pass_match.group(0)}"
    if fail_match:
        logger.info("gate2 run %s: FAIL", run_id)
        return f"❌ {fail_match.group(0)}"
    if pass_match:
        logger.info("gate2 run %s: FAIL (kernel error beside a pass line)", run_id)
        kernel = next((ln for ln in output.splitlines() if "error: (kernel)" in ln), "")
        return f"❌ GATE2_FAIL reason=kernel_error msg={kernel[:300]}"
    logger.warning("gate2 run %s: no verdict line found, rc=%s output=%s", run_id, rc, " ".join(output.split())[-600:])
    return f"❌ GATE2_FAIL reason=no_verdict rc={rc} output={output[-2000:]}"


_DEPS_RE = re.compile(r"GATE2_DEPS\b.*\Z", re.DOTALL)
_DEPS_FAIL_RE = re.compile(r"GATE2_DEPS_FAIL\b.*\Z", re.DOTALL)


@mcp.tool()
async def gate2_list_dependencies(
    old_id: str,
    old_export_names: str,
    new_script: str,
    theorem_name: str,
) -> str:
    """Dedup support for the vendoring registry — NOT a gate.

    Lists the full transitive closure of `theorem_name`'s dependencies
    (everything it needs, directly or indirectly), one comma-separated list.
    Call this ONLY after both gates have already passed for `new_script`, so
    the harness knows exactly which declarations to record in Tengoku's
    vendoring registry — and can skip re-recording anything already known
    from an earlier translation, which is the whole point of asking.

    Returns "GATE2_DEPS name1,name2,..." — feed this list straight into the
    registry's dedup check; do not try to interpret or filter it yourself.
    """
    run_id = uuid.uuid4().hex[:12]
    file_path = os.path.join(tempfile.gettempdir(), f"gate2deps_{run_id}.lean")
    content = _build_verification_file(old_id, old_export_names, new_script, "_unused", "_unused")
    content += f'#gate2_list_dependencies "{_escape_lean_string(theorem_name)}"\n'
    with open(file_path, "w") as f:
        f.write(content)

    try:
        rc, output = await _run_lean(file_path)
    finally:
        try:
            os.remove(file_path)
        except OSError:
            pass

    deps_match = _DEPS_RE.search(output)
    fail_match = _DEPS_FAIL_RE.search(output)
    if deps_match and not fail_match:
        return deps_match.group(0)
    if fail_match:
        return fail_match.group(0)
    return f"GATE2_DEPS_FAIL reason=no_verdict rc={rc} output={output[-2000:]}"


def _tree_dir() -> str:
    """The Tengoku checkout this daemon elaborates in: TENGOKU_DIR, else the
    `tengoku` package of lake-manifest.json (a path require locally, the git
    checkout under .lake/packages in deployment)."""
    env = os.environ.get("TENGOKU_DIR")
    if env:
        return env
    import json as _json
    try:
        with open(os.path.join(GATE2_PROJECT_DIR, "lake-manifest.json"), encoding="utf-8") as f:
            for p in _json.load(f).get("packages", []):
                if p.get("name") == "tengoku" and p.get("type") == "path":
                    return p["dir"]
    except Exception:
        pass
    return os.path.join(GATE2_PROJECT_DIR, ".lake", "packages", "tengoku")


async def _sh(cmd: list[str], cwd: str, timeout: float) -> tuple[int, str, float]:
    import time as _time
    t0 = _time.time()
    p = await asyncio.create_subprocess_exec(*cmd, cwd=cwd, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.STDOUT)
    try:
        out, _ = await asyncio.wait_for(p.communicate(), timeout)
    except asyncio.TimeoutError:
        p.kill()
        return 124, f"timed out after {timeout:.0f}s", _time.time() - t0
    return p.returncode or 0, out.decode("utf-8", "replace"), _time.time() - t0


@mcp.tool()
async def gate2_sync(pull: bool = True, fetch_cache: bool = True) -> str:
    """Bring this daemon's Tengoku tree up to date and restart the resident
    elaborator, so the next check runs on the tree as it is now.

    Steps: `git pull --ff-only` in the tree checkout, `scripts/cache.sh get`
    (the tree's build cache for the current commit, if one is published),
    `lake build` of the module the checks import, then a restart of the
    resident `lake serve` — the running worker keeps the oleans it loaded, so
    without the restart a rebuilt tree is not what gets checked. Checks are
    held while the sync runs.
    """
    tree = _tree_dir()
    report = []
    async with elaborator.lock:
        if pull:
            rc, out, dt = await _sh(["git", "pull", "--ff-only"], tree, 300)
            report.append(f"git pull: rc={rc} {dt:.0f}s {' '.join(out.split())[-300:]}")
            if rc != 0:
                return "GATE2_SYNC_FAIL step=pull\n" + "\n".join(report)
        cache = os.path.join(tree, "scripts", "cache.sh")
        if fetch_cache and os.path.isfile(cache):
            rc, out, dt = await _sh(["bash", cache, "get"], tree, 3600)
            report.append(f"cache get: rc={rc} {dt:.0f}s {' '.join(out.split())[-300:]}")
        rc, out, dt = await _sh(["lake", "build", GATE2_TREE_IMPORT], tree, 4 * 3600)
        report.append(f"lake build {GATE2_TREE_IMPORT}: rc={rc} {dt:.0f}s {' '.join(out.split())[-300:]}")
        if rc != 0:
            return "GATE2_SYNC_FAIL step=build\n" + "\n".join(report)
        vendor_mods = re.findall(r"^import (Vendor\.\S+)", _HEADER, re.M)  # no Vendor.lean root: build the modules the header imports
        rc, out, dt = await _sh(["lake", "build", *vendor_mods], GATE2_PROJECT_DIR, 3600)
        report.append(f"lake build {' '.join(vendor_mods)}: rc={rc} {dt:.0f}s {' '.join(out.split())[-200:]}")
        if rc != 0:
            return "GATE2_SYNC_FAIL step=vendor\n" + "\n".join(report)
        await elaborator.restart()
        report.append("resident elaborator restarted")
    rc, out, _ = await _sh(["git", "rev-parse", "--short", "HEAD"], tree, 30)
    return f"GATE2_SYNC_OK tree={out.strip()}\n" + "\n".join(report)


async def main_serve():
    logger.info("=" * 60)
    logger.info("Booting Emissary-Archangel Gate 2 daemon...")
    logger.info("=" * 60)

    http_app = sse_app(mcp)
    http_app.add_middleware(
        CORSMiddleware,
        allow_origins=["*"],
        allow_methods=["*"],
        allow_headers=["*", "mcp-protocol-version", "mcp-session-id"],
        expose_headers=["mcp-session-id"],
    )

    port = int(os.environ.get("PORT", "7861"))
    logger.info(f"Serving MCP (SSE) on 0.0.0.0:{port}")
    config = uvicorn.Config(
        http_app, host="0.0.0.0", port=port,
        proxy_headers=True, forwarded_allow_ips="*",
        log_level="info", loop="asyncio",
    )
    await uvicorn.Server(config).serve()


if __name__ == "__main__":
    asyncio.run(main_serve())
