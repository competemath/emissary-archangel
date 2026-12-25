-- EXPECT: definitions identical to stock (value and all), still computable; proofs inside them not made theorems
def poly (x y : Nat) : Nat := ((x + y) * (x + y) + (x * (y + 1) + (y * (x + 1) + (x + (y + (1 + (2 + 3)))))))
example : poly 2 3 = 53 := rfl
#eval poly 2 3
def table : List (Nat × Nat) := [(1, (2 + (3 + (4 + 5)))), ((6 + (7 + (8 + 9))), 10), (11, (12 + (13 + (14 + 15))))]
example : table.length = 3 := rfl
def bounded (n : Nat) : { m : Nat // m > n ∧ (m ≥ n ∧ (m ≠ n ∧ True)) } :=
  ⟨n + 1, ⟨Nat.lt_succ_self n, ⟨Nat.le_succ n, ⟨Nat.succ_ne_self n, trivial⟩⟩⟩⟩
example : (bounded 4).val = 5 := rfl
structure Pt where
  x : Nat
  y : Nat
  h : x ≤ y ∧ (x = x ∧ (y = y ∧ True))
def pt : Pt := { x := (1 + (2 + (3 + 4))), y := (10 + (20 + (30 + 40))), h := ⟨by decide, ⟨rfl, ⟨rfl, trivial⟩⟩⟩ }
example : pt.y = 100 := rfl
instance : Inhabited Pt := ⟨{ x := 0, y := (0 + (0 + (0 + 0))), h := ⟨Nat.le_refl 0, ⟨rfl, ⟨rfl, trivial⟩⟩⟩ }⟩
