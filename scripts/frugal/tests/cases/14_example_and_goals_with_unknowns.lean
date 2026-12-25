-- CHECK: ex
-- EXPECT: the `example` is not a theorem: not cut; in `ex` no cut while the witness is unknown (steps 4-8), one after it is known
example (n : Nat) : n = n := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  have a5 : True := trivial
  rfl
theorem ex : ∃ n : Nat, n = 2 ∧ True := by
  have a1 : True := trivial
  have a2 : True := trivial
  constructor
  have a3 : True := trivial
  have a4 : True := trivial
  have a5 : True := trivial
  constructor
  · rfl
  have a6 : True := trivial
  have a7 : True := trivial
  exact a1
