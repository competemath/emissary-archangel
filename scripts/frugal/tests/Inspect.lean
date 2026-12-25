/- lean --run Inspect.lean <cut.olean> <reference.olean> [Decl.name ...]
What is in a module written with cuts, against the same module written without:
  * how many `._cut_<k>` constants there are, and of which kind (they must all be theorems);
  * for every constant of the reference module: is it there, same kind, the IDENTICAL type (`Expr ==`),
    same universe parameters; and for everything that is not a theorem, the identical value;
  * which constants are new (the pieces and what their elaboration added);
  * for the named declarations: whether the value differs (expected for a cut proof). -/
import Lean
open Lean

def isCut : Name → Bool
  | .str _ s => s.startsWith "_cut_" || s.startsWith "_term_"
  | _ => false

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value | .thmInfo v => some v.value | .opaqueInfo v => some v.value | _ => none

def bodyOfTheorem (m : Std.HashMap Name ConstantInfo) : Name → Bool
  | .str p "_f" => match m[p]? with
    | some (.thmInfo _) => true
    | _ => false
  | _ => false

def main (args : List String) : IO UInt32 := do
  let (a, _) ← readModuleData args[0]!
  let (b, _) ← readModuleData args[1]!
  let amap : Std.HashMap Name ConstantInfo := a.constants.foldl (init := {}) fun m c => m.insert c.name c
  let bmap : Std.HashMap Name ConstantInfo := b.constants.foldl (init := {}) fun m c => m.insert c.name c
  let cuts := a.constants.filter (isCut ·.name)
  let cutThms := cuts.filter (· matches .thmInfo _)
  let cutAxioms := a.constants.filter fun c => c matches .axiomInfo _ && isCut c.name
  let mut bad := 0
  let mut sameValue := 0
  let mut otherProof := #[]
  for c in b.constants do
    match amap[c.name]? with
    | none => IO.println s!"MISSING in cut module: {c.name}"; bad := bad + 1
    | some c' =>
      unless kind c == kind c' && c.type == c'.type && c.levelParams == c'.levelParams do
        IO.println s!"DIFFERENT statement/kind: {c.name}"; bad := bad + 1
      if valueOf c == valueOf c' then sameValue := sameValue + 1
      else if c matches .thmInfo _ then otherProof := otherProof.push c.name
      -- `<theorem>._f`: the body of a theorem by structural recursion; Lean declares it as a definition, it is a proof
      else if bodyOfTheorem bmap c.name then otherProof := otherProof.push c.name
      else IO.println s!"DIFFERENT value of a non-theorem: {c.name}"; bad := bad + 1
  let extra := a.constants.filter fun c => !bmap.contains c.name
  let extraNotCut := extra.filter (!isCut ·.name)
  IO.println s!"constants: {a.constants.size} (reference {b.constants.size}); pieces: {cuts.size}, of which theorems {cutThms.size}, axioms {cutAxioms.size}"
  IO.println s!"reference constants with identical kind, type and universe parameters: {b.constants.size - bad} of {b.constants.size}; identical value too: {sameValue}"
  IO.println s!"theorems with another proof: {otherProof.toList.take 8}{if otherProof.size > 8 then " ..." else ""}"
  IO.println s!"new constants that are not pieces: {extraNotCut.size} {(extraNotCut.map (·.name)).toList.take 6}"
  let bsz : Std.HashMap Name Nat := b.entries.foldl (init := {}) fun m (n, es) => m.insert n es.size
  let diff := a.entries.filterMap fun (n, es) =>
    if bsz[n]? == some es.size then none else some s!"{n.getString!}: {es.size} entries (reference {(bsz[n]?).getD 0})"
  IO.println s!"imports equal: {a.imports.map (·.module) == b.imports.map (·.module)}; extension tables: {a.entries.size} (reference {b.entries.size}); tables with another number of entries: {diff.toList}"
  for n in args.drop 2 do
    let n := n.toName
    match amap[n]?, bmap[n]? with
    | some x, some y => IO.println s!"{n}: {kind x}; type identical: {x.type == y.type}; value identical: {valueOf x == valueOf y}"
    | _, _ => IO.println s!"{n}: not in both"
  return if bad == 0 && cutThms.size == cuts.size && cutAxioms.isEmpty then 0 else 1
