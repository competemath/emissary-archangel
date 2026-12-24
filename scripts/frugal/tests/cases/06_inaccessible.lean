-- CHECK: inacc shadow
-- EXPECT: cut; unnameable hypotheses are kept, `rename_i` finds them; of two hypotheses named `h` the newer is kept
theorem inacc : ∀ (p q : Prop), p ∧ q → q ∧ p := by
  intro _ _ h
  cases h
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  rename_i hp hq
  exact ⟨hq, hp⟩
theorem shadow (p q : Prop) (h : p) (hq : q) : q ∧ True := by
  have h : q := hq
  have this : True := trivial
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  exact ⟨h, this⟩
