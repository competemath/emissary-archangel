-- Pruned imports: a definition is loaded with what its value mentions, so it can be unfolded far away.
def a0 : Nat := 2
def a1 : Nat := a0 * 3
def a2 : Nat := a1 + a0
theorem t0 : True := trivial
theorem t1 : True := trivial
theorem t2 : True := trivial
theorem t3 : True := trivial
def f (n : Nat) : Nat := match n with
  | 0 => a2
  | n + 1 => f n + 1
theorem t4 : True := trivial
theorem t5 : True := trivial
theorem far : a2 = 8 := rfl
theorem far2 : f 3 = 11 := by decide
theorem far3 : f 2 = 10 := by simp [f, a2, a1, a0]
