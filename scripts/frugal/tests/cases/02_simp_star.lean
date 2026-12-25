-- CHECK: imp2
-- EXPECT: fallback (`simp [*]` uses `h` without naming it)
theorem imp2 (a b : Nat) (h : a = b) : a + 0 = b := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  simp [*]
