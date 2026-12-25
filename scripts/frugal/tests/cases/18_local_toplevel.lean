-- CHECK: usesIt later
-- EXPECT: a `local` attribute in force at the top level for the rest of the file: no part may end after it
def dbl (n : Nat) := n + n
theorem dbl_eq (n : Nat) : dbl n = n + n := rfl
attribute [local simp] dbl_eq
theorem usesIt (n : Nat) : dbl n = 2 * n := by
  simp
  omega
theorem later (n : Nat) : dbl (n + 0) = n + n := by simp
