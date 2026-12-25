-- CHECK: bs1 bs2 bs3
-- EXPECT: scopes in the statement (spliced, statement identical) and in the proof (auxiliary theorems), each alone too
theorem bs1 : ((((1 : Nat) = 1 ∧ (2 : Nat) = 2) ∧ ((3 : Nat) = 3 ∧ (4 : Nat) = 4)) ∧ (((5 : Nat) = 5 ∧ (6 : Nat) = 6) ∧ ((7 : Nat) = 7 ∧ (8 : Nat) = 8))) := by
  decide
theorem bs2 : True :=
  (fun (_ : (((1 : Nat) = 1 ∧ (2 : Nat) = 2) ∧ ((3 : Nat) = 3 ∧ (4 : Nat) = 4))) => trivial) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
theorem bs3 (p : Prop) (hp : p) : p :=
  (((((((((((((((((((((((((((((((((((((((((((((hp)))))))))))))))))))))))))))))))))))))))))))))
