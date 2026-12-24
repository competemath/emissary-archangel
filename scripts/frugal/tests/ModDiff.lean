/- lean --run ModDiff.lean <a.olean> <b.olean>
Two compiled modules of the same source, side by side: file sizes; constants (names, order, each one equal?);
extra constant names; and every extension table: number of entries, and which tables differ in size.
Entries are opaque to this program (each extension has its own type), so equal-sized tables are only compared
by count. -/
import Lean
open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def valOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value | .thmInfo v => some v.value | .opaqueInfo v => some v.value | _ => none

deriving instance BEq for QuotKind

def metaEq : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b => a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b => a.hints == b.hints && a.safety == b.safety && a.all == b.all
  | .thmInfo a, .thmInfo b => a.all == b.all
  | .opaqueInfo a, .opaqueInfo b => a.isUnsafe == b.isUnsafe && a.all == b.all
  | .quotInfo a, .quotInfo b => a.kind == b.kind
  | .inductInfo a, .inductInfo b =>
      a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all &&
      a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
      a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
      a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams &&
      a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b =>
      a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.rules == b.rules &&
      a.k == b.k && a.isUnsafe == b.isUnsafe
  | _, _ => false

def main (args : List String) : IO UInt32 := do
  let (a, _) ← readModuleData args[0]!
  let (b, _) ← readModuleData args[1]!
  let sa := (← System.FilePath.metadata args[0]!).byteSize
  let sb := (← System.FilePath.metadata args[1]!).byteSize
  IO.println s!"bytes: {sa} vs {sb} (difference {(sa.toNat : Int) - sb.toNat})"
  IO.println s!"constants: {a.constants.size} vs {b.constants.size}; same names in the same order: {a.constNames == b.constNames}"
  let bmap : Std.HashMap Name ConstantInfo := b.constants.foldl (init := {}) fun m c => m.insert c.name c
  let amap : Std.HashMap Name ConstantInfo := a.constants.foldl (init := {}) fun m c => m.insert c.name c
  for c in a.constants do
    match bmap[c.name]? with
    | none => IO.println s!"  only in first:  {kindOf c} {c.name}"
    | some d =>
      if kindOf c != kindOf d then IO.println s!"  kind differs:   {c.name}: {kindOf c} vs {kindOf d}"
      else if c.type != d.type || c.levelParams != d.levelParams then IO.println s!"  type differs:   {kindOf c} {c.name}"
      else if valOf c != valOf d then IO.println s!"  value differs:  {kindOf c} {c.name}"
      else if !metaEq c d then IO.println s!"  metadata differs: {kindOf c} {c.name}"
      else pure ()
  for d in b.constants do
    unless amap.contains d.name do IO.println s!"  only in second: {kindOf d} {d.name}"
  IO.println s!"extra constant names: {a.extraConstNames.size} vs {b.extraConstNames.size}; equal: {a.extraConstNames == b.extraConstNames}"
  IO.println s!"imports equal: {a.imports.map (·.module) == b.imports.map (·.module)}; isModule: {a.isModule} vs {b.isModule}"
  let bsz : Std.HashMap Name Nat := b.entries.foldl (init := {}) fun m (n, es) => m.insert n es.size
  IO.println s!"extension tables: {a.entries.size} vs {b.entries.size}; same tables in the same order: {a.entries.map (·.1) == b.entries.map (·.1)}"
  for (n, es) in a.entries do
    let other := bsz[n]?
    IO.println s!"  {if other == some es.size then "=" else "≠"} {n}: {es.size} vs {other}"
  for (n, es) in b.entries do
    unless (a.entries.any (·.1 == n)) do IO.println s!"  ≠ {n}: none vs {es.size}"
  return 0
