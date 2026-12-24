-- CHECK:
-- EXPECT: exit 1 (the script is wrong; the piece fails, the declaration is compiled again without cuts, and fails as stock does)
theorem wrong (n : Nat) : n = n + 1 := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  have a5 : True := trivial
  rfl
