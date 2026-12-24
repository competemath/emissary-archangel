-- CHECK: first second
-- EXPECT: cut in both; the second uses the first
theorem first (n : Nat) (h : n > 0) : n ≥ 1 := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  have a5 : True := trivial
  exact h
theorem second (n : Nat) (h : n > 2) : n ≥ 1 := by
  have h0 : n > 0 := Nat.lt_trans (by decide) h
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  exact first n h0
