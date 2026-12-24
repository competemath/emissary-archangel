-- Pruned imports: notation, instances and simp lemmas declared mid-file are global and reach every later part.
structure Pt where
  x : Nat
  y : Nat
def Pt.add (a b : Pt) : Pt := ⟨a.x + b.x, a.y + b.y⟩
instance : Add Pt := ⟨Pt.add⟩
theorem t0 : True := trivial
theorem t1 : True := trivial
notation "‖" p "‖" => Pt.x p + Pt.y p
def double (n : Nat) : Nat := n + n
@[simp] theorem double_eq (n : Nat) : double n = 2 * n := by unfold double; omega
theorem t2 : True := trivial
theorem t3 : True := trivial
theorem uses_notation : ‖(⟨1, 2⟩ : Pt)‖ = 3 := rfl
theorem uses_instance (a b : Pt) : (a + b).x = a.x + b.x := rfl
theorem uses_simp (n : Nat) : double n = 2 * n := by simp
