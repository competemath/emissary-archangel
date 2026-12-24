-- CHECK: ex1 ex2 ex3 ex4
-- EXPECT: no scope where the expected type has unknowns (`⟨_, proof⟩`, an implicit argument fixed later); scopes elsewhere
theorem ex1 : ∃ n : Nat, (n + 0 = n ∧ (n + 0 + 0 = n ∧ True)) ∧ n = 2 :=
  ⟨_, ⟨⟨(rfl : _ = _), ⟨(rfl : _ = _), trivial⟩⟩, rfl⟩⟩
theorem ex2 (a b : Nat) (h : a = b) : b = a ∧ (a = b ∧ (b = a ∧ True)) :=
  ⟨Eq.symm (h : a = b), ⟨(h : a = b), ⟨Eq.symm (h : a = b), trivial⟩⟩⟩
theorem ex3 (xs : List Nat) : (List.map (fun x => x + 0 + 0 + 0 + 0) xs).length = xs.length :=
  (List.length_map (fun x => x + 0 + 0 + 0 + 0) : (List.map (fun x => x + 0 + 0 + 0 + 0) xs).length = xs.length)
theorem ex4 : (fun (f : Nat → Nat) (x : Nat) => f (f (f x))) (fun y => y + 1 + 1 + 1) 0 = 9 := (rfl)
