-- CHECK: usesLocalSimp
-- EXPECT: fallback (`attribute [local simp] ... in` is gone when the piece runs)
def dbl (n : Nat) := n + n
theorem dbl_eq (n : Nat) : dbl n = n + n := rfl
attribute [local simp] dbl_eq in
theorem usesLocalSimp (n : Nat) : dbl n = 2 * n := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  simp
  omega
