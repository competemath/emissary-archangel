-- CHECK: usesPriv
-- EXPECT: cut, in a private theorem and in the public one that uses it
private theorem priv (n : Nat) : n + 0 = n := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  rfl
theorem usesPriv (n : Nat) : n + 0 + 0 = n := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  exact (priv (n + 0)).trans (priv n)
