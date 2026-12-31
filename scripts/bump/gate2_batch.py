#!/usr/bin/env python3
"""gate2_batch.py — Gate 2 (statement entailment) for a whole built library in ONE Lean process.

Today's Gate 2 (gate2/server.py) checks one declaration per call: it imports the tree (~90 s), parses the original's
whole module export (seconds to minutes), elaborates a synthetic candidate, replays the original's statement closure
and kernel-checks `NewType → OldType`. The mechanical pass therefore costs minutes per theorem, though no
mathematics happens in them. After a whole-library build the new declarations already exist, so ONE process can
import the environment once, parse each module's export once, and check every declaration of the module.

The check per declaration is Gate 2's own, from the same Lean code (the header is read out of gate2/server.py, not
copied: `statementReach`, `tengokuCompatible`, the export parser and replay are shared), with the differences the
whole-library setting forces, each stated here:

  * a library DEFINITION the statement mentions must mean what it meant (not merely have the same type): identical type
    and value, or the kernel accepts `new = original` by `Eq.refl` with the original replayed beside it (gate2bSameDef).
  * the new declaration is the library's real one, under the original's name (per-record Gate 2 renames its candidate
    to `<name>_archangel`, because the replayed original must be able to use the original name). Here the original is
    not replayed under its name at all: its exported TYPE is compared with the native declaration's type.
  * PASS via=equal: the two types are structurally equal (up to universe-parameter renaming, `mdata` and private-name
    mangling): identical statements, the strongest verdict, and no bridge proof is needed.
  * PASS via=entails: the types differ, and the bridge `fun h => h : NewType → OldType` (Gate 2's fixed bridge) is
    accepted by the kernel (`Lean.addDecl`) after peeling shared binders: exactly Gate 2's entailment.
  * a declaration that uses `sorryAx` (a proof that failed in a tolerant build, or built on one) or any axiom beyond
    propext/Classical.choice/Quot.sound FAILs first (uses_sorry, nonstandard_axiom).
  * everything else FAILs with a reason: the original is not in its export, the new name does not exist, a library
    definition the statement mentions changed type (`tengokuCompatible`, the same boundary check, with the library's
    own definitions compared like the candidate's own ones are today: abbrev bodies too), or the bridge is rejected.
  * each check runs inside `withoutModifyingEnv`, so replays never accumulate or collide between declarations.

Controls: `--controls N` also checks N pairs of UNRELATED declarations (old statement of A against the new B); all must
FAIL, or the checker is vacuous.

  gate2_batch.py generate --key K --lib DIR --exports DIR --ledger FILE --roots R,R --out check.lean [--controls N]
  gate2_batch.py parse    --log lean.log --ledger FILE --out results.json
"""

from __future__ import annotations

import argparse
import glob
import json
import os
import random
import re
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
SERVER = HERE.parents[1] / "gate2" / "server.py"

# What the batched check adds to Gate 2's header (which supplies statementReach, tengokuCompatible, stripMData,
# canonPrivate, the export parser and the replay).
BATCH_LEAN = r'''
open Lean Elab Command TengokuImport Meta

def gate2bKind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"


/-- The copy of an original constant that lives beside its native twin while one definition is compared. -/
def gate2bCopyName (n : Name) : Name := Name.mkStr n "_gate2old"

def gate2bRename (own : NameSet) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => if own.contains n then some (.const (gate2bCopyName n) ls) else none
    | _ => none

def gate2bIsDefOrOpaque : ConstantInfo → Bool
  | .defnInfo _ | .opaqueInfo _ => true
  | _ => false

def gate2bInductRoot : ConstantInfo → Option Name
  | .inductInfo i => some i.name
  | .ctorInfo i => some i.induct
  | .recInfo i => i.all.head?
  | _ => none

def gate2bRenamable : ConstantInfo → Bool
  | .defnInfo _ | .axiomInfo _ | .opaqueInfo _ => true
  | _ => false

def gate2bRenameCi (own : NameSet) (ci : ConstantInfo) : ConstantInfo :=
  let ren := gate2bRename own
  let rn (n : Name) : Name := if own.contains n then gate2bCopyName n else n
  match ci with
  | .defnInfo i => .defnInfo { i with name := rn i.name, type := ren i.type, value := ren i.value, all := i.all.map rn }
  | .axiomInfo i => .axiomInfo { i with name := rn i.name, type := ren i.type }
  | .opaqueInfo i => .opaqueInfo { i with name := rn i.name, type := ren i.type, value := ren i.value, all := i.all.map rn }
  | other => other

def gate2bBuildCopies (env : Environment) (verifiedSame : NameSet) (keepOwn : Option Name) (all closure : Std.HashMap Name ConstantInfo) : NameSet × Std.HashMap Name ConstantInfo := Id.run do
  let mut own : NameSet := {}
  for (n, ci) in closure.toList do
    if gate2bRenamable ci && (keepOwn == some n || !verifiedSame.contains n) then
      own := own.insert n
  let mut copies : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in closure.toList do
    if own.contains n then
      copies := copies.insert (gate2bCopyName n) (gate2bRenameCi own ci)
    else if (env.find? n).isNone then
      copies := copies.insert n (gate2bRenameCi own ci)
      if let .inductInfo iv := ci then
        for mem in iv.all do
          if let some mci := all[mem]? then
            copies := copies.insert mem (gate2bRenameCi own mci)
            if let .inductInfo miv := mci then
              for ctor in miv.ctors do
                if let some cci := all[ctor]? then
                  copies := copies.insert ctor (gate2bRenameCi own cci)
  return (own, copies)

/-- Does the library definition `c` mean in this environment what it meant in the original (`all`, the committed export)?
Identical type and value: yes. Otherwise the KERNEL decides: the original definition and the original library definitions
it is built from are replayed under copy names beside the native ones (the original's theorems as statement-only axioms:
proofs are irrelevant to definitional equality), and `c = c._gate2old` is added as a theorem proved by `Eq.refl`. That
declaration is accepted exactly when the native definition and the original's are definitionally equal, their types
included, so a changed instance path or auxiliary lemma passes and a changed meaning does not. -/
def gate2bSameDefCore (all : Std.HashMap Name ConstantInfo) (oldC c : Name) : CommandElabM (Bool × String) := do
  let env ← getEnv
  let some oldCi := all[oldC]? | return (false, "not in the export")
  let some newCi := env.find? c | return (false, "no native definition")
  if oldCi.levelParams.length != newCi.levelParams.length then return (false, "universe parameter count differs")
  let lvls := newCi.levelParams.map Level.param
  let inst (e : Expr) : Expr := canonPrivate (stripMData (e.instantiateLevelParams oldCi.levelParams lvls))
  let sameValue := match oldCi, newCi with
    | .defnInfo a, .defnInfo b => (inst a.value).eqv (canonPrivate (stripMData b.value))
    | .opaqueInfo a, .opaqueInfo b => (inst a.value).eqv (canonPrivate (stripMData b.value))
    | _, _ => false
  if (inst oldCi.type).eqv (canonPrivate (stripMData newCi.type)) && sameValue then return (true, "identical")
  let closure := statementReach all [oldC]
  let memo ← gate2bDefMemo.get
  let mut verifiedSame : NameSet := {}
  for (k, (ok, _)) in memo.toList do
    if ok && k != oldC && (env.find? k).isSome then verifiedSame := verifiedSame.insert k
  let (own, copies) := gate2bBuildCopies env verifiedSame (some oldC) all closure
  withoutModifyingEnv do
    try
      liftCoreM (TengokuImport.replayIntoCoreEnv copies)
      let newTy := newCi.type.instantiateLevelParams newCi.levelParams lvls
      let (lhsTerm, rhsTerm) ← match oldCi, newCi with
        | .opaqueInfo oldOp, .opaqueInfo newOp =>
          -- Kernel never unfolds `opaqueDecl`, so two distinct opaque constants `c` and `c._gate2old` are never defeq;
          -- compare their unfolded `.value` terms directly under `Lean.addDecl` (`Eq.refl`)!
          let newVal := newOp.value.instantiateLevelParams newCi.levelParams lvls
          let oldValRaw := gate2bRename own (oldOp.value.instantiateLevelParams oldCi.levelParams lvls)
          let oldVal ← liftCoreM (TengokuImport.adaptCrossToolchainExpr oldValRaw)
          pure (newVal, oldVal)
        | _, _ =>
          pure (mkConst c lvls, mkConst (gate2bCopyName oldC) lvls)
      let r ← liftTermElabM <| observing do
        let u ← Meta.getLevel newTy
        Lean.addDecl (Declaration.thmDecl {
          name := Name.mkStr c "_gate2b_defeq"
          levelParams := newCi.levelParams
          type := mkApp3 (mkConst ``Eq [u]) newTy lhsTerm rhsTerm
          value := mkApp2 (mkConst ``Eq.refl [u]) newTy lhsTerm
        })
      match r with
      | .ok _ => return (true, "defeq")
      | .error e => return (false, s!"not definitionally equal: {(← e.toMessageData.toString).take 300}")
    catch e => return (false, s!"replay failed: {(← e.toMessageData.toString).take 300}")

def gate2bIsDef : ConstantInfo → Bool
  | .defnInfo _ => true
  | _ => false

partial def gate2bSameDef (all : Std.HashMap Name ConstantInfo) (c : Name) (visiting : NameSet := {}) : CommandElabM (Bool × String) := do
  if let some r := (← gate2bDefMemo.get)[c]? then return r
  if !visiting.contains c then
    let env ← getEnv
    let vis' := visiting.insert c
    let closure := statementReach all [c]
    for (dep, ci) in closure.toList do
      if dep != c && !vis'.contains dep && gate2bIsDefOrOpaque ci then
        if let some nci := env.find? dep then
          if gate2bIsDefOrOpaque nci && gate2bKind ci == gate2bKind nci && (← gate2bDefMemo.get)[dep]?.isNone then
            let _ ← gate2bSameDef all dep vis'
  if let some r := (← gate2bDefMemo.get)[c]? then return r
  let r ← gate2bSameDefCore all c c
  gate2bDefMemo.modify (·.insert c r)
  let (ok, msg) := r
  logInfo m!"GATE2B_DEF {c} result={if ok then msg else "drift"} GATE2B_DEFMSG {if ok then "" else msg} GATE2B_END"
  return r

/-- Kernel-certified definitional equality for a library inductive/structure family containing `c` and all constructors
of every mutual member in `oldIv0.all`: verifies identical mutual member lists, universe arity, parameter/index counts,
constructor names/indices/field counts, and proves via `Lean.addDecl` (`Eq.refl`) that every member inductive's type and
every constructor's type are definitionally equal to the original export's. -/
def gate2bSameInductCore (all : Std.HashMap Name ConstantInfo) (c : Name) : CommandElabM (Bool × String) := do
  let env ← getEnv
  let some (.inductInfo oldIv0) := all[c]? | return (false, "not an inductive in the export")
  let some (.inductInfo newIv0) := env.find? c | return (false, "not a native inductive")
  if oldIv0.levelParams.length != newIv0.levelParams.length then return (false, "universe parameter count differs")
  if oldIv0.all.isEmpty || oldIv0.all != newIv0.all then return (false, "mutual inductive family members differ")
  let lvls := newIv0.levelParams.map Level.param
  let inst (lp : List Name) (e : Expr) : Expr :=
    canonPrivate (stripMData (e.instantiateLevelParams lp lvls))
  let mut allEqv := true
  let mut seeds : List Name := []
  for mem in oldIv0.all do
    let some (.inductInfo oldIv) := all[mem]? | return (false, s!"missing mutual member {mem} in export")
    let some (.inductInfo newIv) := env.find? mem | return (false, s!"missing native mutual member {mem}")
    if oldIv.all != oldIv0.all || newIv.all != newIv0.all || oldIv.levelParams.length != newIv0.levelParams.length || newIv.levelParams != newIv0.levelParams then
      return (false, s!"mutual member {mem} universe/family metadata differs")
    if oldIv.ctors != newIv.ctors || oldIv.numParams != newIv.numParams || oldIv.numIndices != newIv.numIndices then
      return (false, s!"inductive {mem} shape or constructors differ")
    if !((inst oldIv.levelParams oldIv.type).eqv (canonPrivate (stripMData newIv.type))) then
      allEqv := false
    seeds := mem :: (oldIv.ctors ++ seeds)
    for ctor in oldIv.ctors do
      match all[ctor]?, env.find? ctor with
      | some (.ctorInfo oc), some (.ctorInfo nc) =>
        if oc.induct != mem || nc.induct != mem || oc.cidx != nc.cidx || oc.numFields != nc.numFields || oc.levelParams.length != newIv0.levelParams.length then
          return (false, s!"constructor {ctor} metadata differs")
        if !((inst oc.levelParams oc.type).eqv (canonPrivate (stripMData nc.type))) then
          allEqv := false
      | _, _ => return (false, s!"missing constructor {ctor}")
  if allEqv then return (true, "identical")
  let closure := statementReach all seeds
  let memo ← gate2bDefMemo.get
  let mut verifiedSame : NameSet := {}
  for (k, (ok, _)) in memo.toList do
    if ok && (env.find? k).isSome then verifiedSame := verifiedSame.insert k
  let (own, copies) := gate2bBuildCopies env verifiedSame none all closure
  withoutModifyingEnv do
    try
      liftCoreM (TengokuImport.replayIntoCoreEnv copies)
      let checkTypeEq (tag : Name) (oldTy newTy : Expr) : CommandElabM (Option String) := do
        let r ← liftTermElabM <| observing do
          let u ← Meta.getLevel newTy
          Lean.addDecl (Declaration.thmDecl {
            name := tag
            levelParams := newIv0.levelParams
            type := mkApp3 (mkConst ``Eq [u.succ]) (Expr.sort u) oldTy newTy
            value := mkApp2 (mkConst ``Eq.refl [u.succ]) (Expr.sort u) newTy
          })
        match r with
        | .ok _ => return none
        | .error e => return some s!"{(← e.toMessageData.toString).take 240}"
      for mem in oldIv0.all do
        let some (.inductInfo oldIv) := all[mem]? | return (false, s!"missing mutual member {mem}")
        let some (.inductInfo newIv) := env.find? mem | return (false, s!"missing native mutual member {mem}")
        let oldIndTy ← liftCoreM (TengokuImport.adaptCrossToolchainExpr (gate2bRename own (oldIv.type.instantiateLevelParams oldIv.levelParams lvls)))
        if let some err ← checkTypeEq (Name.mkStr mem "_gate2b_ind_tyeq") oldIndTy newIv.type then
          return (false, s!"inductive {mem} type not defeq: {err}")
        for ctor in oldIv.ctors do
          let some (.ctorInfo oc) := all[ctor]? | return (false, s!"missing old ctor {ctor}")
          let some (.ctorInfo nc) := env.find? ctor | return (false, s!"missing new ctor {ctor}")
          let oldCtorTy ← liftCoreM (TengokuImport.adaptCrossToolchainExpr (gate2bRename own (oc.type.instantiateLevelParams oc.levelParams lvls)))
          if let some err ← checkTypeEq (Name.mkStr ctor "_gate2b_ctor_tyeq") oldCtorTy nc.type then
            return (false, s!"constructor {ctor} type not defeq: {err}")
      return (true, "defeq")
    catch e => return (false, s!"replay failed: {(← e.toMessageData.toString).take 240}")

def gate2bSameInduct (all : Std.HashMap Name ConstantInfo) (c : Name) : CommandElabM (Bool × String) := do
  if let some r := (← gate2bInductMemo.get)[c]? then return r
  let r ← gate2bSameInductCore all c
  let members := match all[c]? with
    | some (.inductInfo iv) => if iv.all.isEmpty then [c] else iv.all
    | _ => [c]
  gate2bInductMemo.modify fun m => members.foldl (fun acc mem => acc.insert mem r) m
  return r


/-- Controls for the definition check: pairs of library definitions with the SAME type and DIFFERENT values (the original of one
against the native other). The kernel must refuse every one: if it accepts any, the check proves nothing. -/
elab "#gate2_defcontrols " n:num : command => do
  let all ← importedConstantsRef.get
  let env ← getEnv
  let mut byType : Std.HashMap UInt64 (List Name) := {}
  for (c, ci) in all.toList do
    match ci, env.find? c with
    | .defnInfo _, some (.defnInfo _) => byType := byType.insert ci.type.hash (c :: (byType.getD ci.type.hash []))
    | _, _ => pure ()
  let mut done := 0
  for (_, names) in byType.toList do
    if done ≥ n.getNat then break
    match names with
    | a :: b :: _ =>
      let some (.defnInfo av) := all[a]? | continue
      let some (.defnInfo bv) := env.find? b | continue
      if (all[a]!).type.eqv bv.type && !(av.value.eqv bv.value) && av.levelParams.isEmpty && bv.levelParams.isEmpty then
        -- two names for the same thing are not a control (`recOn`/`casesOn` of a structure, `IsRegularPrime := IsRegularNumber`,
        -- or `NodeKind.code` vs `NodeKind.ctorIdx` where `smartUnfolding` hides native kernel definitional equality from `Meta.isDefEq`):
        -- only a pair the native kernel itself distinguishes is expected to be refused
        if (← liftTermElabM (Meta.isDefEq (mkConst a) (mkConst b))) then continue
        let natKernelEq ← withoutModifyingEnv do
          let r ← liftTermElabM <| withOptions (Elab.async.set · false) <| observing do
            let u ← Meta.getLevel bv.type
            Lean.addDecl (Declaration.thmDecl {
              name := `_gate2b_nat_defctrl
              levelParams := []
              type := mkApp3 (mkConst ``Eq [u]) bv.type (mkConst a) (mkConst b)
              value := mkApp2 (mkConst ``Eq.refl [u]) bv.type (mkConst a)
            })
          pure r.isOk
        if natKernelEq then continue
        let (ok, msg) ← gate2bSameDefCore all a b
        logInfo m!"GATE2B_DEFCONTROL {a} {b} result={if ok then "WRONGLY_PASSED" else "rejected"} GATE2B_DEFMSG {msg.take 120} GATE2B_END"
        done := done + 1
    | _ => pure ()

/-- One check: the original `oldN` (from the loaded export) against the native declaration `newN`. -/
def gate2bCheck (oldN newN : Name) : CommandElabM Unit := do
  let all ← importedConstantsRef.get
  withoutModifyingEnv do
    let env ← getEnv
    match all[oldN]?, env.find? newN with
    | _, none => logInfo m!"GATE2B_FAIL old={oldN} new={newN} reason=new_name_not_found"
    | none, _ => logInfo m!"GATE2B_FAIL old={oldN} new={newN} reason=old_name_not_in_export"
    | some oldCi, some newCi =>
      -- the tolerant build keeps a module whose declaration failed: that declaration then stands on `sorryAx`, and so does
      -- everything built on it. Only a declaration with nothing but the three standard axioms is a translation.
      let axs ← collectAxioms newN
      let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
      let extra := axs.filter (fun a => !(std.contains a))
      if axs.contains ``sorryAx then
        logInfo m!"GATE2B_FAIL old={oldN} new={newN} reason=uses_sorry"
        return
      if !extra.isEmpty then
        logInfo m!"GATE2B_FAIL old={oldN} new={newN} reason=nonstandard_axiom axioms={extra.toList}"
        return
      -- Stop descending into `.value` of declarations that already exist natively in `env` (`m != oldN` and `(env.find? m).isSome`):
      -- native definitions are verified separately by `gate2bSameDef` inside their own isolated `_gate2old` closure, so dead internal
      -- auxiliary proof lemmas (`foo._proof_2`, `_match_1`) inside an old definition's body are not spuriously dragged into `delta`.
      let mut delta : Std.HashMap Name ConstantInfo := {}
      let mut visited : NameSet := {oldN}
      let mut stack : List Name := oldCi.type.getUsedConstants.toList
      while !stack.isEmpty do
        match stack with
        | [] => break
        | m :: rest =>
          stack := rest
          if visited.contains m then continue
          visited := visited.insert m
          if (env.find? m).isSome then continue
          if let some ci := all[m]? then
            let (ci', deps) := match ci with
              | .thmInfo t =>
                (ConstantInfo.axiomInfo { toConstantVal := t.toConstantVal, isUnsafe := false },
                 t.type.getUsedConstants.toList)
              | other => (other, other.getUsedConstantsAsSet.toList)
            delta := delta.insert m ci'
            stack := (deps.filter (fun d => !visited.contains d)) ++ stack
      -- the boundary: natives that a replayed declaration, or the original's own statement, mentions
      let mut boundary : NameSet := {}
      for (_, ci) in delta.toList do
        for c in ci.type.getUsedConstants do
          if (env.find? c).isSome then boundary := boundary.insert c
        if let some v := ci.value? then
          for c in v.getUsedConstants do
            if (env.find? c).isSome then boundary := boundary.insert c
      for c in oldCi.type.getUsedConstants do
        if (env.find? c).isSome then boundary := boundary.insert c
      boundary := boundary.erase oldN
      let mut collisions : List String := []
      let mut defsToCheck : List Name := []
      let mut inductsToCheck : List Name := []
      let mut firstDiff : MessageData := m!""
      for c in boundary.toList do
        match all[c]?, env.find? c with
        | some ci, some native =>
          -- a library DEFINITION or OPAQUE (`irreducible_def`): same type is not enough, the meaning must be the same (decided below, by the kernel)
          if gate2bIsDefOrOpaque ci && gate2bIsDefOrOpaque native && gate2bKind ci == gate2bKind native then
            defsToCheck := c :: defsToCheck
          else if !(tengokuCompatible false true ci native) then
            match gate2bInductRoot ci, gate2bInductRoot native with
            | some r1, some r2 =>
              if r1 == r2 && gate2bKind ci == gate2bKind native then
                if !inductsToCheck.contains r1 then inductsToCheck := r1 :: inductsToCheck
              else
                if collisions.isEmpty then firstDiff := m!"{c}: kinds old={gate2bKind ci} new={gate2bKind native}; old type = {ci.type} || new type = {native.type}"
                collisions := s!"{c}" :: collisions
            | _, _ =>
              if collisions.isEmpty then firstDiff := m!"{c}: kinds old={gate2bKind ci} new={gate2bKind native}; old type = {ci.type} || new type = {native.type}"
              collisions := s!"{c}" :: collisions
        | _, _ => pure ()
      if !collisions.isEmpty then
        logInfo m!"GATE2B_FAIL old={oldN} new={newN} reason=name_collision names={String.intercalate "," collisions} GATE2B_DIFF {firstDiff} GATE2B_END"
      else
        liftCoreM (TengokuImport.replayIntoCoreEnv delta)
        let mut drift : List String := []
        let mut why : String := ""
        for c in defsToCheck do
          let (ok, msg) ← gate2bSameDef all c
          if !ok then
            if drift.isEmpty then why := s!"{c}: {msg}"
            drift := s!"{c}" :: drift
        for c in inductsToCheck do
          let (ok, msg) ← gate2bSameInduct all c
          if !ok then
            if drift.isEmpty then why := s!"{c}: {msg}"
            drift := s!"{c}" :: drift
        if !drift.isEmpty then
          logInfo m!"GATE2B_FAIL old={oldN} new={newN} reason=name_collision names={String.intercalate "," drift} GATE2B_DIFF {why} GATE2B_END"
        else if tengokuCompatible true true oldCi newCi then
          logInfo m!"GATE2B_PASS old={oldN} new={newN} via=equal"
        else if newCi.levelParams.length != oldCi.levelParams.length then
          logInfo m!"GATE2B_FAIL old={oldN} new={newN} reason=universe_param_count_mismatch"
        else
          match Lean.Parser.runParserCategory (← getEnv) `term "fun h => h" "gate2b_bridge" with
          | .error e => logInfo m!"GATE2B_FAIL old={oldN} new={newN} reason=parse_error msg={e}"
          | .ok stx =>
            let sharedLevels := newCi.levelParams.map Level.param
            let oldTypeRaw := oldCi.type.instantiateLevelParams oldCi.levelParams sharedLevels
            let oldType ← liftCoreM (TengokuImport.adaptCrossToolchainExpr oldTypeRaw)
            let result ← liftTermElabM <| Term.withoutErrToSorry <| observing do
              peelSharedBinders newCi.type oldType #[] fun fvars newBody oldBody => do
                if (← Meta.isProp newBody) && (← Meta.isProp oldBody) then
                  let goalType := Expr.forallE `h newBody oldBody BinderInfo.default
                  let finalType ← Meta.mkForallFVars fvars goalType
                  let proofTerm ← Elab.Term.elabTermEnsuringType stx (some goalType)
                  Elab.Term.synthesizeSyntheticMVarsNoPostponing
                  let proofTerm ← instantiateMVars proofTerm
                  if proofTerm.hasSorry then throwError "contains_sorry"
                  if proofTerm.hasExprMVar then throwError "unresolved_metavariables"
                  let finalValue ← Meta.mkLambdaFVars fvars proofTerm
                  Lean.addDecl (Declaration.thmDecl {
                    name := `_gate2b_bridge
                    levelParams := newCi.levelParams
                    type := finalType
                    value := finalValue
                  })
                else
                  let u ← Meta.getLevel newBody
                  let eqTy ← Meta.mkForallFVars fvars (mkApp3 (mkConst ``Eq [u.succ]) (Expr.sort u) newBody oldBody)
                  let eqVal ← Meta.mkLambdaFVars fvars (mkApp2 (mkConst ``Eq.refl [u.succ]) (Expr.sort u) newBody)
                  Lean.addDecl (Declaration.thmDecl {
                    name := `_gate2b_bridge
                    levelParams := newCi.levelParams
                    type := eqTy
                    value := eqVal
                  })
            match result with
            | .ok _ => logInfo m!"GATE2B_PASS old={oldN} new={newN} via=entails"
            | .error e =>
              let msg ← e.toMessageData.toString
              -- the kernel's first line, then the two statements themselves, so that a rejection can be read as a changed statement or as a
              -- refactor without a Lean build (the newline-free message keeps the log line parseable)
              let first := ((msg.splitOn "\n").headD "").take 160
              logInfo m!"GATE2B_FAIL old={oldN} new={newN} reason=rejected msg={first} GATE2B_DIFF old type = {oldCi.type} || new type = {newCi.type} GATE2B_END"

/-- Every name in `names`, original and new under the same name. -/
elab "#gate2_batch " names:str : command => do
  for s in (names.getString.splitOn ",").filter (· != "") do
    let n := parseDottedName s
    gate2bCheck n n

/-- A control: the original statement of `oldS` against the native declaration `newS` (unrelated: must fail).
If `newS` already natively entails (or is definitionally equal to) `oldS`'s native declaration inside the
target environment alone — with zero reference to `importedConstantsRef` or `ReplayCore` (for example,
`TwoSidedIdeal.ringCon_inj : ∀ {I J}, I.ringCon = J.ringCon ↔ I = J` specializing `{J := ⊤}` to prove
`TwoSidedIdeal.ringCon_eq_top : ∀ {I}, I.ringCon = ⊤ ↔ I = ⊤`, or `zeroSatakeEigensystem_a/b`) — then the pair
is a genuine mathematical implication rather than a negative control and is skipped, mirroring `#gate2_defcontrols`. -/
elab "#gate2_cross " oldS:str newS:str : command => do
  let oldN := parseDottedName oldS.getString
  let newN := parseDottedName newS.getString
  let env ← getEnv
  let nativeEntails ← match env.find? oldN, env.find? newN with
    | some nativeOldCi, some newCi =>
      if nativeOldCi.levelParams.length == newCi.levelParams.length then
        withoutModifyingEnv do
          try
            let lvls := newCi.levelParams.map Level.param
            let natOldTy := nativeOldCi.type.instantiateLevelParams nativeOldCi.levelParams lvls
            let newTy := newCi.type.instantiateLevelParams newCi.levelParams lvls
            if (← liftTermElabM (Meta.isDefEq natOldTy newTy)) then
              pure true
            else
              match Lean.Parser.runParserCategory (← getEnv) `term "fun h => h" "gate2b_ctrl" with
              | .error _ => pure false
              | .ok stx =>
                let r ← liftTermElabM <| Term.withoutErrToSorry <| observing do
                  peelSharedBinders newTy natOldTy #[] fun fvars newBody oldBody => do
                    if !(← Meta.isProp newBody) || !(← Meta.isProp oldBody) then
                      throwError "not_prop"
                    let goalType := Expr.forallE `h newBody oldBody BinderInfo.default
                    let finalType ← Meta.mkForallFVars fvars goalType
                    let proofTerm ← Elab.Term.elabTermEnsuringType stx (some goalType)
                    Elab.Term.synthesizeSyntheticMVarsNoPostponing
                    let proofTerm ← instantiateMVars proofTerm
                    if proofTerm.hasSorry || proofTerm.hasExprMVar then
                      throwError "incomplete"
                    let finalValue ← Meta.mkLambdaFVars fvars proofTerm
                    Lean.addDecl (Declaration.thmDecl {
                      name := `_gate2b_native_ctrl
                      levelParams := newCi.levelParams
                      type := finalType
                      value := finalValue
                    })
                pure r.isOk
          catch _ => pure false
      else pure false
    | _, _ => pure false
  if nativeEntails then
    logInfo m!"GATE2B_CONTROL_SKIP old={oldN} new={newN} reason=native_entails"
  else
    gate2bCheck oldN newN

partial def gate2bMapExprNames (rn : Name → Name) (e : Expr) : Expr :=
  e.replace fun sub =>
    match sub with
    | .const c ls =>
      let c' := rn c
      if c' == c then none else some (.const c' ls)
    | .proj tn i s =>
      let tn' := rn tn
      if tn' == tn then none else some (.proj tn' i (gate2bMapExprNames rn s))
    | _ => none

def gate2bMapCiNames (rn : Name → Name) (ci : ConstantInfo) : ConstantInfo :=
  let me := gate2bMapExprNames rn
  match ci with
  | .axiomInfo i => .axiomInfo { i with name := rn i.name, type := me i.type }
  | .defnInfo i => .defnInfo { i with name := rn i.name, type := me i.type, value := me i.value, all := i.all.map rn }
  | .thmInfo i => .thmInfo { i with name := rn i.name, type := me i.type, value := me i.value, all := i.all.map rn }
  | .opaqueInfo i => .opaqueInfo { i with name := rn i.name, type := me i.type, value := me i.value, all := i.all.map rn }
  | .quotInfo i => .quotInfo { i with name := rn i.name, type := me i.type }
  | .inductInfo i => .inductInfo { i with name := rn i.name, type := me i.type, all := i.all.map rn, ctors := i.ctors.map rn }
  | .ctorInfo i => .ctorInfo { i with name := rn i.name, type := me i.type, induct := rn i.induct }
  | .recInfo i => .recInfo { i with name := rn i.name, type := me i.type, all := i.all.map rn, rules := i.rules.map fun r => { r with ctor := rn r.ctor, rhs := me r.rhs } }

partial def gate2bSplitPrivateName? : Name → Option (Name × Name)
  | .num p 0 =>
    let rec stripPriv : Name → Option Name
      | .str .anonymous "_private" => some .anonymous
      | .str pre s => (·.str s) <$> stripPriv pre
      | .num pre k => (·.num k) <$> stripPriv pre
      | .anonymous => none
    (·, .anonymous) <$> stripPriv p
  | .str pre s => (fun (m, u) => (m, u.str s)) <$> gate2bSplitPrivateName? pre
  | .num pre k => (fun (m, u) => (m, u.num k)) <$> gate2bSplitPrivateName? pre
  | .anonymous => none

/-- Align exported root-namespace declarations `c` that `roots_tree.py` moved to `pfx ++ c` in `Tengoku.<Ns>`,
as well as module-scoped `_private.<OldMod>.0.<User>` helpers (such as `irreducible_def` backing opaques) whose
in-tree module moved to `pfx ++ <OldMod>`. -/
elab "#gate2_qualify_roots " pfxsStr:str : command => do
  let pfxs := (pfxsStr.getString.splitOn ",").filter (· != "") |>.map parseDottedName
  if pfxs.isEmpty then return
  let all ← importedConstantsRef.get
  let env ← getEnv
  let mut renamed : Std.HashMap Name Name := {}
  for (c, _) in all.toList do
    if let some (oldMod, userDecl) := gate2bSplitPrivateName? c then
      for pfx in pfxs do
        let modPfx := Name.num (`_private ++ pfx ++ oldMod) 0
        let cand1 := modPfx ++ userDecl
        let cand2 := modPfx ++ pfx ++ userDecl
        if (env.find? cand1).isSome then
          renamed := renamed.insert c cand1
          break
        else if (env.find? cand2).isSome then
          renamed := renamed.insert c cand2
          break
    else
      for pfx in pfxs do
        let cand := pfx ++ c
        if (env.find? cand).isSome then
          renamed := renamed.insert c cand
          break
  if !renamed.isEmpty then
    let rn (n : Name) : Name := renamed.getD n n
    let mut updated : Std.HashMap Name ConstantInfo := {}
    for (c, ci) in all.toList do
      updated := updated.insert (rn c) (gate2bMapCiNames rn ci)
    importedConstantsRef.set updated
'''


def server_header() -> str:
    s = SERVER.read_text()
    m = re.search(r'^_HEADER = """(.*?)^"""', s, re.S | re.M)
    if not m:
        sys.exit("gate2/server.py: _HEADER not found")
    return m.group(1)


def esc(part: str) -> str:
    """A path component as Lean writes it in a module name: a directory `1102.4662` is «1102.4662»."""
    return part if re.fullmatch(r"[^\W\d][\w']*", part) else f"«{part}»"


def emit_vendor(a: argparse.Namespace) -> None:
    """Gate 2's helper Lean code as COMPILED modules of the Vendor project: Vendor/Core.lean is the definitions of gate2/server.py's
    `_HEADER` (one source of truth, taken from it), Vendor/Batch.lean is BATCH_LEAN. The generated check file then holds only
    commands. Parsed inside the check file, that code is read with the syntax of every library it imports, and a library that
    defines a global notation breaks it (quantumoptimization's Dirac `|ψ⟩` made `| .mdata _ e => …` unparseable); compiled in
    a project that imports only Lean, it cannot be, and a compile error shows up in the smoke test instead of after a 30 minute run."""
    out = Path(a.out)
    (out / "Vendor").mkdir(parents=True, exist_ok=True)
    header = server_header()
    core = header.replace("import Mathlib\n", "", 1)
    assert "Elab.async false" in core
    # Core is imported, so its `open` and `set_option` lines are file-local: the check file repeats the ones it needs
    (out / "Vendor" / "Core.lean").write_text(core)
    (out / "Vendor" / "Batch.lean").write_text("import Lean\nimport Vendor.Importer\nimport Vendor.ReplayCore\nimport Vendor.DriverState\nimport Vendor.Gate2\nimport Vendor.Core\n\nset_option Elab.async false\n" + BATCH_LEAN)
    root = (out / "Vendor.lean").read_text() if (out / "Vendor.lean").exists() else ""
    for m in ("Vendor.Core", "Vendor.Batch"):
        if f"import {m}" not in root:
            root += f"import {m}\n"
    (out / "Vendor.lean").write_text(root)
    print(f"wrote {out}/Vendor/Core.lean, Batch.lean")


def _split_mod_arg(val: str) -> list[str]:
    if not val:
        return []
    if val.startswith("@"):
        raw = val[1:]
        if not re.fullmatch(r"[A-Za-z0-9_./-]+", raw) or ".." in Path(raw).parts:
            raise ValueError(f"unsafe @file module list path: {raw!r}")
        base = Path.cwd().resolve()
        cand = Path(raw).resolve() if Path(raw).is_absolute() else (base / raw).resolve()
        tmp_root = Path(tempfile.gettempdir()).resolve()
        if not (cand.is_relative_to(base) or cand.is_relative_to(tmp_root) or cand.is_relative_to(Path("/tmp").resolve())):
            raise ValueError(f"@file module list outside allowed workspace: {raw!r}")
        with open(cand, encoding="utf-8") as fh:
            txt = fh.read()
        return [m for m in re.split(r"[,\s]+", txt) if m]
    return [m for m in val.split(",") if m]


def module_of(source_path: str) -> str:
    return ".".join(esc(x) for x in source_path[:-5].split("/")) if source_path.endswith(".lean") else source_path


def ledger_latest(path: Path) -> dict[str, dict]:
    latest: dict[str, dict] = {}
    for line in path.read_text().splitlines():
        try:
            r = json.loads(line)
        except ValueError:
            continue
        latest[r["name"]] = r  # later lines win (the file is in time order)
    return latest


def subdirs_of_libraries() -> dict[str, list[str]]:
    """library key -> what can come before a module's path in a repository link, longest first: the Lake project's subdirectory (sources.json `subdir`; fagin `proofs`, openai-math `lean`), then
    its source folder or folders (`srcdir`; classfieldtheory-yamaguchi `Lean4`, aintlib one per project). Empty where sources.json is not checked out."""
    try:
        sources = json.loads((Path(__file__).resolve().parents[2] / "sources.json").read_text())["sources"].items()
    except (OSError, ValueError, KeyError):
        return {}
    out: dict[str, list[str]] = {}
    for k, v in sources:
        srcdirs = [v["srcdir"]] if isinstance(v.get("srcdir"), str) else list(v.get("srcdir") or [])
        prefixes = ["/".join(x for x in (v.get("subdir"), d) if x) for d in (srcdirs or [None])]
        prefixes = sorted({p for p in prefixes if p}, key=len, reverse=True)
        if prefixes:
            out[k] = prefixes
    return out


def tentative_entries(paths: list[str]) -> dict[str, dict]:
    """The entry list of a library: the statement records tengoku harvested (data/tentative/<lib>.jsonl and data/tentative/<lib>/*.jsonl).
    The ledger only knows what the per-theorem pipeline got to (lean-pool: 2.9k of 137k)."""
    out: dict[str, dict] = {}
    subdirs = subdirs_of_libraries()
    for f in paths:
        for line in Path(f).read_text(errors="replace").splitlines():
            try:
                r = json.loads(line)
            except ValueError:
                continue
            m = re.search(r"/blob/[0-9a-f]{7,40}/([^#]+\.lean)", r.get("source_url", ""))
            if r.get("name") and m:
                path = m.group(1)
                for sub in subdirs.get(r.get("library", ""), ()):
                    if path.startswith(sub + "/"):
                        path = path[len(sub) + 1 :]
                        break  # the link is repository-relative, the library's modules are relative to its Lake project (openai-math: lean/OAI/X.lean is module OAI.X)
                key = r["name"]
                if key in out and out[key]["sourcePath"] != path:  # one short name in two modules (`mem_set_iff` in two namespaces): both are kept, `qualify` tells them apart
                    key = f"{r['name']}\t{path}"
                out[key] = {"name": r["name"], "sourcePath": path, "outcome": "untriaged"}
    return out


def qualify(entries: dict[str, dict], exports: Path, lib: Path | None) -> dict[str, dict]:
    """The entries under the Lean names their modules declare. A harvested record names a declaration as its source writes it, inside its namespace: foundation (2026-11-06) has
    `mem_set_iff` where the module declares `AdjunctiveSet.mem_set_iff`, and 5,544 of its 5,565 records were never judged ('name not in the export'; 21 passed). A name the module's export
    does not have is resolved to the ONE name the module DECLARES ITSELF that ends in `.<name>`. An export holds the library constants the module uses as well, so a name's module is
    the first module, in import order, whose export has it (a module that uses a name imports, directly or not, the module that declares it). A setup exports only the modules that
    carry records, so some imported modules have no names file (foundation: 13 of 196); a name of such a module can then look like one of its importer's own. That only ever ADDS a
    candidate: the record's own declaration is in its module's export, so the record becomes ambiguous and is left out, it is never given the other name. None or several
    candidates: not judged, as before. A name has one module (the first
    in import order), so the records of two modules never resolve to the same name. Gate 2 then compares the original and the new declaration of
    that full name, so a resolution can only choose what is judged, never what passes. Without the library's sources (`lib`) nothing is resolved. The ledger's rows come first and win."""
    if lib is None:
        return dict(entries)
    sys.path.insert(0, str(HERE))
    import tolerant_build as tb

    def names_file(mod: str) -> Path | None:
        plain = mod.replace("«", "").replace("»", "")
        return next((exports / f"{m}.names.json" for m in (mod, plain) if (exports / f"{m}.names.json").exists()), None)

    def lib_imports(mod: str) -> list[str] | None:
        parts = tb.split_mod(mod)
        f = lib.joinpath(*parts[:-1], parts[-1] + ".lean")
        if not f.is_file():
            return None
        out = []
        for d in tb.header_imports(f.read_text(errors="replace")):
            dp = tb.split_mod(d)
            if lib.joinpath(*dp[:-1], dp[-1] + ".lean").is_file():
                out.append(d)
        return out

    wanted = {module_of(r["sourcePath"]) for r in entries.values()}
    # every library module those import, directly or not, in import order (dependencies first): one walk, no recursion (a chain of thousands of modules)
    imports: dict[str, list[str]] = {}
    order: list[str] = []
    state: dict[str, int] = {}
    for root in sorted(wanted):
        if root in state:
            continue
        stack = [(root, False)]
        while stack:
            m, done = stack.pop()
            if done:
                if state.get(m) == 1:
                    state[m] = 2
                    order.append(m)
                continue
            if m in state:
                continue
            state[m] = 1
            imports[m] = lib_imports(m) or []
            stack.append((m, True))
            stack.extend((d, False) for d in reversed(imports[m]) if d not in state)
    names: dict[str, set[str] | None] = {}
    owner: dict[str, str] = {}
    for m in order:
        f = names_file(m)
        names[m] = set(json.loads(f.read_text()).get("names", [])) if f else None
        for n in names[m] or ():
            owner.setdefault(n, m)
    tails: dict[str, dict[str, list[str]]] = {}
    below: dict[str, set[str]] = {}

    def imported(mod: str) -> set[str]:
        """the library modules `mod` imports, directly or not (only asked when a name has more than one candidate)"""
        if mod not in below:
            seen: set[str] = set()
            todo = list(imports.get(mod, []))
            while todo:
                x = todo.pop()
                if x not in seen:
                    seen.add(x)
                    todo.extend(imports.get(x, []))
            below[mod] = seen
        return below[mod]

    def own_tails(mod: str) -> dict[str, list[str]]:
        if mod not in tails:
            idx: dict[str, list[str]] = defaultdict(list)
            for h in names[mod] or ():
                if owner.get(h) == mod:
                    parts = h.split(".")
                    for i in range(1, len(parts)):
                        idx[".".join(parts[i:])].append(h)
            tails[mod] = idx
        return tails[mod]

    out: dict[str, dict] = {}
    for key, r in entries.items():
        n, mod = r["name"], module_of(r["sourcePath"])
        full = n
        if names.get(mod) is not None and n not in names[mod]:
            found = own_tails(mod).get(n, [])
            # every other name of the export that ends in .<name> must come from a module this one imports; one that belongs to a module it does NOT import (two unrelated modules
            # export it, or its module has no names file) makes the choice uncertain, and an uncertain record is left out
            rivals = [h for h in names[mod] if h.endswith("." + n) and h not in found and owner.get(h) not in imported(mod)] if len(found) == 1 else []
            if len(found) == 1 and not rivals:  # a name has ONE module (`owner`), so two modules' records never resolve to the same name
                full = found[0]
        if full != n:
            out.setdefault(full, {**r, "name": full, "short": n})
        else:
            out.setdefault(key, r)
    return out


def built_modules(lib: Path, roots: list[str]) -> set[str]:
    out: set[str] = set()
    lean_out = lib / ".lake" / "build" / "lib" / "lean"
    if not lean_out.is_dir():
        return out
    dot_roots = [r.replace("/", ".") for r in roots if r]
    if dot_roots and all("/" in r for r in roots if r):
        for r in roots:
            if not r:
                continue
            sub = lean_out / r
            top_o = lean_out / f"{r}.olean"
            if top_o.is_file():
                out.add(".".join(esc(x) for x in top_o.relative_to(lean_out).with_suffix("").parts))
            if sub.is_dir():
                for p in sub.rglob("*.olean"):
                    out.add(".".join(esc(x) for x in p.relative_to(lean_out).with_suffix("").parts))
        return out
    for p in lean_out.rglob("*.olean"):
        mod = ".".join(esc(x) for x in p.relative_to(lean_out).with_suffix("").parts)
        if any(mod == r or mod.startswith(r + ".") for r in dot_roots):
            out.add(mod)
    return out


def generate(a: argparse.Namespace) -> None:
    lib, exports = Path(a.lib), Path(a.exports)
    roots = [r for r in a.roots.split(",") if r]
    in_tree_manifest = getattr(a, "in_tree_manifest", "") or ""
    in_tree_pfxs_by_mod: dict[str, str] = {}
    if in_tree_manifest and Path(in_tree_manifest).is_file():
        by_module: dict[str, list[str]] = defaultdict(list)
        for ln in Path(in_tree_manifest).read_text(encoding="utf-8", errors="replace").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            mod_name = r["module"]
            by_module[mod_name].append(r["name"])
            parts = mod_name.split(".")
            if len(parts) >= 2 and parts[0] == "Tengoku":
                in_tree_pfxs_by_mod[mod_name] = f"Tengoku.{parts[1]},{parts[1]}Fork,Tengoku.{parts[1]}Fork"
        built = built_modules(lib, roots)
    else:
        entries = ledger_latest(Path(a.ledger)) if Path(a.ledger).exists() else {}
        if a.tentative:
            tent = tentative_entries([f for pat in a.tentative.split(",") if pat for f in sorted(glob.glob(pat))])
            for n, r in tent.items():
                entries.setdefault(n, r)  # the ledger's row (with the pipeline's outcome) wins
        entries = qualify(entries, exports, lib)
        built = built_modules(lib, roots)
        by_module = defaultdict(list)
        for r in entries.values():
            by_module[module_of(r["sourcePath"])].append(r["name"])
    plan, skipped = [], Counter()
    excluded = set(_split_mod_arg(a.exclude))
    only = set(_split_mod_arg(a.only))
    sys.path.insert(0, str(HERE))
    import tolerant_build as tb

    imports_memo: dict[str, set[str]] = {}
    dot_roots = [r.replace("/", ".") for r in roots if r]

    def closure(m: str) -> set[str]:
        """m and every library module it imports, directly or not."""
        if m not in imports_memo:
            imports_memo[m] = {m}
            parts = tb.split_mod(m)
            path = lib.joinpath(*parts[:-1], parts[-1] + ".lean")
            if path.exists():
                for d in tb.header_imports(path.read_text(errors="replace")):
                    if d.split(".")[0] in roots or any(d == dr or d.startswith(dr + ".") for dr in dot_roots):
                        imports_memo[m] |= closure(d)
        return imports_memo[m]

    clashed: list[str] = []
    for mod, names in sorted(by_module.items()):
        if mod not in built:
            skipped["module_not_built"] += len(names)
            continue
        if only and mod not in only:
            continue
        # Importing the modules together failed on `excluded`: a name one declares is already declared by another (two copies of the
        # same file, a notation Mathlib also has). The modules that import it go too; they get a pass of their own.
        if closure(mod) & excluded:
            skipped["import_clash"] += len(names)
            clashed.append(mod)
            continue
        plain = mod.replace("«", "").replace("»", "")  # exports may be filed under either spelling
        export = next((exports / f"{m}.ndjson" for m in (mod, plain) if (exports / f"{m}.ndjson").exists()), exports / f"{mod}.ndjson")
        namesf = next((exports / f"{m}.names.json" for m in (mod, plain) if (exports / f"{m}.names.json").exists()), exports / f"{mod}.names.json")
        if not export.exists() or not namesf.exists():
            skipped["no_export_for_module"] += len(names)
            continue
        have = set(json.loads(namesf.read_text()).get("names", []))
        if in_tree_manifest and mod in in_tree_pfxs_by_mod:
            pfxs = [p + "." for p in in_tree_pfxs_by_mod[mod].split(",") if p]
            present = [n for n in names if n in have or any(n.startswith(pfx) and n[len(pfx):] in have for pfx in pfxs)]
        else:
            present = [n for n in names if n in have]
        skipped["name_not_in_export_closure"] += len(names) - len(present)
        if present:
            plan.append((mod, export, present))
    # what was NOT judged and why, on stderr: a counter nobody printed hid that 5,544 of foundation's 5,565 entries were never judged (short names, 2026-11-06)
    print(f"gate2 generate: {sum(len(n) for _, _, n in plan)} declarations in {len(plan)} modules to judge; not judged: {dict(skipped)}", file=sys.stderr)
    imports = "".join(f"import {mod}\n" for mod, _, _ in plan)
    if in_tree_manifest:
        seed_import = "import Tengoku\n"
    else:
        # A library that never imports Mathlib (lean4-analysis-tao: "tactic shims that replace the bits of Mathlib") is checked
        # without it: Gate 2's logic needs only Lean, and the library may declare names (a notation `≃`) Mathlib also declares,
        # which would make the two unimportable together.
        uses_mathlib = any(
            re.match(r"\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(?:Mathlib|Batteries|Aesop|Qq|ProofWidgets|Plausible)\b", ln)
            for f in lib.rglob("*.lean") if f.is_file() and ".lake" not in f.parts and f.name not in ("gate2-check.lean", "records-deps.lean")
            for ln in f.read_text(errors="replace").splitlines()[:80]
        )
        seed_import = "import Mathlib\n" if uses_mathlib else ""
    # The helper code is compiled (Vendor.Core, Vendor.Batch: `emit-vendor`); only commands are parsed here, so no notation a
    # library imports can touch them. The kernel must answer inside each check (see the comment in gate2/server.py's header).
    header = "import Lean\n" + seed_import + imports + "import Vendor.Batch\n\nset_option maxErrors 0\nset_option maxSynthPendingDepth 3\nset_option Elab.async false\n#gate2_install_compat\n"
    body = [header]
    for k, (mod, export, names) in enumerate(plan):
        body.append(f'\n-- {mod}: {len(names)} declarations\n#tengoku_import_parse "{export.resolve()}"\n')
        if in_tree_manifest and mod in in_tree_pfxs_by_mod:
            body.append(f'#gate2_qualify_roots "{in_tree_pfxs_by_mod[mod]}"\n')
        for i in range(0, len(names), 40):  # several per command line is fine; 40 keeps each message block small
            body.append(f'#gate2_batch "{",".join(names[i:i + 40])}"\n')
        if k < 3:  # same type, different value: the kernel must refuse (a few, with a small budget: asking it to prove two big unequal definitions equal is slow)
            body.append("set_option maxHeartbeats 20000 in\n#gate2_defcontrols 1\n")
    if a.controls:
        rng = random.Random(7)
        # unrelated pairs inside one module: the original statement of A against the new B
        mods = [(m, e, n) for m, e, n in plan if len(n) >= 2]
        for k in range(a.controls):
            if not mods:
                break
            mod, export, names = mods[k % len(mods)]
            x, y = rng.sample(names, 2)
            body.append(f'\n-- control {k}: the original statement of {x} against the new {y}\n#tengoku_import_parse "{export.resolve()}"\n')
            if in_tree_manifest and mod in in_tree_pfxs_by_mod:
                body.append(f'#gate2_qualify_roots "{in_tree_pfxs_by_mod[mod]}"\n')
            body.append(f'#gate2_cross "{x}" "{y}"\n')
    Path(a.out).write_text("".join(body))
    meta = {"modules_checked": len(plan), "declarations": sum(len(n) for _, _, n in plan), "skipped": dict(skipped), "controls": a.controls, "excluded_modules": clashed,
            "plan_modules": [[mod, len(names)] for mod, _, names in plan]}  # gate2_driver.py cuts the check into chunks by these
    Path(a.out).with_suffix(".plan.json").write_text(json.dumps(meta, indent=2))
    print(json.dumps(meta))


DEFLINE = re.compile(r"GATE2B_DEF (\S+) result=(\S+) GATE2B_DEFMSG (.*?) GATE2B_END", re.S)
LINE = re.compile(r"GATE2B_(PASS|FAIL) old=(\S+) new=(\S+)(?: via=(\w+))?(?: reason=(\w+))?")
# A refusal with its words: `GATE2B_FAIL old=A new=A reason=name_collision names=X,Y GATE2B_DIFF <first differences> GATE2B_END`. The counts in the
# results file say how often Gate 2B refused; this says WHAT it said, so that a refusal can be read and judged (a changed meaning, or only a
# different universe-parameter count?) long after the run log is gone.
REJECTION = re.compile(r"GATE2B_FAIL old=(\S+) new=(\S+)(?: reason=(\w+))?(?: msg=((?:(?! GATE2B_DIFF)[^\n])*))?(?: names=(\S+))?(?: GATE2B_DIFF (.*?) GATE2B_END)?", re.S)
REJECTIONS_KEPT = 400  # per results file; the rest are only counted


def rejections(text: str, limit: int = REJECTIONS_KEPT) -> dict:
    """The refusals of declarations checked against themselves (the controls, old != new, are not refusals of anything), as short records."""
    out, total = [], 0
    for m in REJECTION.finditer(text):
        old, new, reason, msg, names, diff = m.groups()
        if old != new:
            continue
        total += 1
        if len(out) < limit:
            rec = {"old": old, "reason": reason or "unspecified"}
            if msg:  # a rejected bridge or a parse error says why in its first line ("Type mismatch", "Unknown constant `algebraMap`")
                rec["msg"] = re.sub(r"\s+", " ", msg).strip()[:300]
            if names:
                rec["names"] = names.split(",")[:8]
            if diff and reason == "rejected" and " || new type = " in diff:
                # the two statements of a rejected bridge, each cut separately so that a long old one cannot hide the new one
                o, n = diff.split(" || new type = ", 1)
                rec["old_type"] = re.sub(r"\s+", " ", o.replace("old type = ", "", 1)).strip()[:700]
                rec["new_type"] = re.sub(r"\s+", " ", n).strip()[:700]
            elif diff:
                rec["diff"] = re.sub(r"\s+", " ", diff).strip()[:500]
            out.append(rec)
    return {"total": total, "kept": len(out), "items": out}


def declared_in(lib: Path, mod: str) -> set[str]:
    """the names Lean put into `mod` in this build (tolerant_build's `.olean.ranges.json` sidecar), or nothing when the module has none"""
    parts = [p.strip("«»") for p in re.findall(r"«[^»]*»|[^.]+", mod)]
    f = lib.joinpath(".lake", "build", "lib", "lean", *parts[:-1], parts[-1] + ".olean.ranges.json")  # appended, not with_suffix: a last component `«1102.4662»` keeps its dot (cubic, #173)
    try:
        return {row[0] for row in json.loads(f.read_text())}
    except (OSError, ValueError, TypeError, IndexError):
        return set()


def attribute(name: str, recorded: str, judged: list[str], lib: Path | None) -> str | None:
    """The module a passed name is credited to: the one its record names, when that is a module Gate 2 judged here (`judged`, the shard's targets; empty: every module).
    Otherwise the one judged module whose build declares the name, or None when none or more than one does. aintlib (11 Nov 2026): 956 names have records in two files
    (LutzNagell/EllipticDivisibilitySequence and HasseWeil/.../EllipticDivisibilitySequence are copies); the record is keyed by name, so a pass judged in the HasseWeil copy
    (shard 19) was credited to the LutzNagell copy, which shard 19 never built: its keep step died on "unknown module prefix 'LutzNagell'" and kept nothing."""
    if not judged or recorded in judged:
        return recorded
    if lib is None:
        return None
    hits = [m for m in judged if name in declared_in(lib, m)]
    return hits[0] if len(hits) == 1 else None


def parse(a: argparse.Namespace) -> None:
    text = Path(a.log).read_text(errors="replace")
    verdicts: dict[tuple[str, str], tuple[str, str]] = {}
    for m in LINE.finditer(text):
        kind, old, new, via, reason = m.groups()
        verdicts[(old, new)] = (kind, via or reason or "")
    in_tree_manifest = getattr(a, "in_tree_manifest", "") or ""
    if in_tree_manifest and Path(in_tree_manifest).is_file():
        entries = {}
        for ln in Path(in_tree_manifest).read_text(encoding="utf-8", errors="replace").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            entries[r["name"]] = {"name": r["name"], "sourcePath": r["module"].replace(".", "/") + ".lean", "outcome": "in_tree"}
    else:
        entries = ledger_latest(Path(a.ledger)) if Path(a.ledger).exists() else {}
        if a.tentative:
            for n, r in tentative_entries([f for pat in a.tentative.split(",") if pat for f in sorted(glob.glob(pat))]).items():
                entries.setdefault(n, r)
        if a.exports:  # the names Gate 2 judged are the qualified ones (generate): the entries are looked up under them
            entries = qualify(entries, Path(a.exports), Path(a.lib) if a.lib else None)
    own = {k: v for k, v in verdicts.items() if k[0] == k[1]}
    cross = {k: v for k, v in verdicts.items() if k[0] != k[1]}
    by_outcome: dict[str, Counter] = defaultdict(Counter)
    for (old, _), (kind, why) in own.items():
        r = entries.get(old)
        if r:
            by_outcome[r["outcome"]][f"{kind}:{why}"] += 1
    res = {
        "checked": len(own),
        "pass": sum(1 for v in own.values() if v[0] == "PASS"),
        "pass_equal": sum(1 for v in own.values() if v == ("PASS", "equal")),
        "pass_entails": sum(1 for v in own.values() if v == ("PASS", "entails")),
        "fail_reasons": dict(Counter(v[1] for v in own.values() if v[0] == "FAIL")),
        "controls": {"checked": len(cross), "wrongly_passed": [list(k) for k, v in cross.items() if v[0] == "PASS"]},
        "rejections": rejections(text),
        "by_pipeline_outcome": {k: dict(v) for k, v in by_outcome.items()},
        # library definitions the statements are built on: identical, definitionally equal (kernel-checked), or changed meaning
        "definition_controls": {
            "rejected": len(re.findall(r"GATE2B_DEFCONTROL \S+ \S+ result=rejected", text)),
            "wrongly_passed": re.findall(r"GATE2B_DEFCONTROL (\S+) (\S+) result=WRONGLY_PASSED", text),
        },
        "definitions": {
            "by_result": dict(Counter(m.group(2) for m in DEFLINE.finditer(text))),
            "drifted": {m.group(1): re.sub(r"\s+", " ", m.group(3))[:300] for m in DEFLINE.finditer(text) if m.group(2) == "drift"},
        },
    }
    # the declarations that passed, by module: what scripts/bump/records.py turns into records. A private declaration (`_private.<Module>.0.<name>`) is no record: no other
    # module can cite it, so no prover can use it, and the tree's isnad population leaves internal declarations out (TengokuIsnad.okName), so the tree cannot tag it. primecert
    # part 1 (tengoku #758, 8 Nov 2026) was 16 private lemmas and nothing else: "not born tagged" for every file. Its Gate 2 verdict stays in the results above.
    passed: dict[str, list[str]] = defaultdict(list)
    private = 0
    judged = _split_mod_arg(getattr(a, "only", "") or "")  # callers that build their own namespace (tests, older scripts) judged every module
    killed_file = getattr(a, "killed", "") or ""
    if judged and killed_file and Path(killed_file).exists():  # a target Gate 2 skipped or that killed Lean got no verdict: it was not judged here (cubic, #173)
        no_verdict = set(json.loads(Path(killed_file).read_text()))
        judged = [m for m in judged if m not in no_verdict]
    unattributed: list[str] = []
    for (old, _), (kind, _) in own.items():
        r = entries.get(old)
        if kind == "PASS" and r:
            if old.startswith("_private."):
                private += 1
                continue
            mod = attribute(old, module_of(r["sourcePath"]), judged, Path(a.lib) if a.lib else None)
            if mod is None:
                unattributed.append(old)
                continue
            passed[mod].append(old)
    res["pass_private_not_records"] = private
    res["pass_unattributed"] = sorted(unattributed)
    Path(a.out).write_text(json.dumps(res, indent=2))
    Path(a.out).with_name("passed.json").write_text(json.dumps({m: sorted(ns) for m, ns in passed.items()}))
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate")
    for f in ("key", "lib", "exports", "ledger", "roots", "out"):
        g.add_argument(f"--{f}", required=True)
    g.add_argument("--controls", type=int, default=0)
    g.add_argument("--tentative", default="", help="comma list of globs of tengoku tentative records: the entries the ledger does not know")
    g.add_argument("--exclude", default="", help="modules whose import failed: they and their importers are left out (comma list)")
    g.add_argument("--only", default="", help="check only these modules (comma list): a pass for what an earlier pass had to leave out")
    g.add_argument("--in-tree-manifest", default="", help="in-tree baseline manifest.jsonl rows (module = Tengoku.<Ns>.<SubMod>)")
    v = sub.add_parser("emit-vendor")
    v.add_argument("--out", required=True, help="the Vendor project directory (holds Vendor.lean and Vendor/)")
    q = sub.add_parser("parse")
    for f in ("log", "ledger", "out"):
        q.add_argument(f"--{f}", required=True)
    q.add_argument("--tentative", default="")
    q.add_argument("--exports", default="", help="the library's exports (data/exports/<key>): entries are looked up under the names generate qualified")
    q.add_argument("--lib", default="", help="the library's sources (what its modules import), for the same qualification as generate")
    q.add_argument("--killed", default="", help="gate2-killed.json (gate2_driver.py): targets with no verdict (skipped, or killed Lean); they are not judged for --only")
    q.add_argument("--only", default="", help="the modules Gate 2 judged (generate's --only, a comma list): a pass is credited only to one of them (attribute())")
    q.add_argument("--in-tree-manifest", default="", help="in-tree baseline manifest.jsonl rows (module = Tengoku.<Ns>.<SubMod>)")
    args = ap.parse_args()
    {"generate": generate, "parse": parse, "emit-vendor": emit_vendor}[args.cmd](args)
