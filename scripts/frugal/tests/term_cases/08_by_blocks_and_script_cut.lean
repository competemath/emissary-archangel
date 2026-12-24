-- ENV: FRUGAL_CUT_STEPS=3 FRUGAL_CUT_MIN_REST=1
-- CHECK: bb1 bb2
-- EXPECT: tactic blocks inside a large term run inside its scope; the script cut inside them still works
theorem bb1 (p q : Prop) (hp : p) (hq : q) : (p ∧ q) ∧ ((q ∧ p) ∧ (p ∧ (q ∧ True))) :=
  ⟨⟨hp, by exact hq⟩, ⟨by
      have a1 : True := trivial
      have a2 : True := trivial
      have a3 : True := trivial
      have a4 : True := trivial
      exact ⟨hq, hp⟩, ⟨hp, ⟨by assumption, by trivial⟩⟩⟩⟩
theorem bb2 (n : Nat) (h : n > 2) : (n > 0 ∧ n > 1) ∧ (n ≥ 1 ∧ (n ≠ 0 ∧ True)) := by
  have h0 : n > 0 := by omega
  have h1 : n > 1 := by omega
  have a1 : True := trivial
  have a2 : True := trivial
  exact ⟨⟨h0, h1⟩, ⟨(Nat.le_of_lt h1), ⟨(Nat.ne_of_gt h0), trivial⟩⟩⟩
