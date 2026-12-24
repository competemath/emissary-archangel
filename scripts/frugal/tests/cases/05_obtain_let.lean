-- CHECK: ctx
-- EXPECT: cut; the `let` keeps its value in the piece's statement (the piece needs `y = x + 1` by `rfl`)
theorem ctx (h : ∃ n : Nat, n > 3) : ∃ m : Nat, m > 4 := by
  obtain ⟨x, hx⟩ := h
  let y := x + 1
  have a1 : True := trivial
  have a2 : True := trivial
  have hy : y = x + 1 := rfl
  have h3 : y > 4 := by rw [hy]; exact Nat.succ_lt_succ hx
  have a3 : True := trivial
  have a4 : True := trivial
  have a5 : True := trivial
  have h4 : x + 1 > 4 := h3
  exact ⟨y, h4⟩
