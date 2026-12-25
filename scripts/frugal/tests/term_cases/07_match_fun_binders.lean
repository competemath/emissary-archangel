-- EXPECT: bodies under binders keep their local variables; patterns and binders in brackets as stock
theorem mf1 (p q : Prop) (h : p ∨ q) (hpq : p → q) : (q ∨ p) ∧ (q ∧ (True ∧ (q ∨ q))) :=
  match h with
  | .inl a => ⟨.inr a, ⟨hpq a, ⟨trivial, .inl (hpq a)⟩⟩⟩
  | .inr b => ⟨.inl b, ⟨b, ⟨trivial, .inr b⟩⟩⟩
theorem mf2 : ∀ (a b : Nat), a = b → (b = a ∧ (a = b ∧ (a + 0 = b ∧ True))) :=
  fun (a : Nat) (b : Nat) (h : a = b) => ⟨h.symm, ⟨h, ⟨h, trivial⟩⟩⟩
def swapAll (xs : List (Nat × (Nat × Nat))) : List ((Nat × Nat) × Nat) :=
  xs.map (fun ⟨a, ⟨b, c⟩⟩ => ((c + (0 + (0 + 0)), b + (0 + (0 + 0))), a + (0 + (0 + 0))))
example : swapAll [(1, (2, 3))] = [((3, 2), 1)] := rfl
def cdots (xs : List Nat) : List Nat := xs.map (· + (1 + (2 + (3 + (4 + 5))))) |>.filter (· > (10 + (5 + (0 + 0))))
example : cdots [1, 2] = [16, 17] := by decide
theorem mf3 (h : ∃ x : Nat, x > (3 + (0 + (0 + (0 + 0)))) ∧ (x ≠ 0 ∧ True)) : ∃ y : Nat, y > 2 :=
  let ⟨x, ⟨hx, ⟨_, _⟩⟩⟩ := h
  ⟨x, (Nat.lt_of_succ_lt (hx : x > 3))⟩
def stateful : StateM Nat Nat := do
  let a := (← get) + (1 + (2 + (3 + 4)))
  set (a + (← get) + (0 + (0 + (0 + 0))))
  return ((← get) + (a + (0 + (0 + 0))))
example : (stateful.run 1).1 = 23 := rfl
