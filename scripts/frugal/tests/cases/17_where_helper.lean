-- CHECK: outer
-- EXPECT: fallback (the helper's own script is cut, but the theorem's piece names the `where` helper, which is not a hypothesis)
theorem outer (n : Nat) : n + 0 = n ∧ True := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  exact ⟨helper n, a1⟩
where
  helper (k : Nat) : k + 0 = k := by
    have a1 : True := trivial
    have a2 : True := trivial
    have a3 : True := trivial
    have a4 : True := trivial
    rfl
