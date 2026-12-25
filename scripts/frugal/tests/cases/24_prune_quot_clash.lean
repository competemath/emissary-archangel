-- Pruned imports: two `mutual` blocks in separate pruned windows share the same short declId `sameShort` while
-- differing in command text (`quotHints` sees only the syntax hash of `mutual`, whereas `elabMutualDef` seeds
-- `withInitQuotContext` with `hash #[sameShort]`); `settle()` detects the clash and re-runs the window with `.quot`.
namespace Q1
end Q1
namespace Q2
end Q2
namespace Q1
mutual
theorem sameShort : ∀ n : Nat, ∀ m ∈ [n], m = n := by intro n m h; simpa using h
end
end Q1
theorem a0 : True := trivial
theorem a1 : True := trivial
theorem a2 : True := trivial
theorem a3 : True := trivial
namespace Q2
mutual
-- distinct command text so syntax hashes differ, identical short declId `sameShort`
theorem sameShort : ∀ n : Nat, ∀ m ∈ [n], m = n := by intro n m h; simpa using h
end
end Q2
theorem uses : ∀ n : Nat, ∀ m ∈ [n], m = n := by intro n m h; simpa using h
