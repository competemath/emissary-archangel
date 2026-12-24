-- CHECK: vars univ
-- EXPECT: cut; the placeholder takes the universe parameters and the instance
universe u
section
variable {α : Type u} [inst : Inhabited α] (xs : List α)
theorem vars (h : xs = []) : xs.length = 0 ∧ (default : α) = default := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  subst h
  exact ⟨rfl, rfl⟩
end
theorem univ.{v, w} (β : Sort v) (γ : Sort w) (b : β) (f : β → γ) : f b = f b := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  have e : f b = f b := rfl
  exact e
