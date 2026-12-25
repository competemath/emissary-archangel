-- EXPECT: exit 1 with the messages stock gives (each failing command is run again without term scopes or lazy parsing)
theorem er1 (p q : Prop) (hp : p) : (p ∧ q) ∧ (p ∧ (p ∧ True)) := ⟨⟨hp, hp⟩, ⟨hp, ⟨hp, trivial⟩⟩⟩
theorem ok1 (p : Prop) (hp : p) : (p ∧ p) ∧ (p ∧ (p ∧ True)) := ⟨⟨hp, hp⟩, ⟨hp, ⟨hp, trivial⟩⟩⟩
theorem er2 (n : Nat) : (n = n ∧ n = n) ∧ (n + (1 + (2 + (3 + 4))) = n ∧ True) := ⟨⟨rfl, rfl⟩, ⟨rfl, trivial⟩⟩
def er3 : Nat := (1 + (2 + (3 + ("four" + (5 + 6)))))
theorem er4 : (1 = 1 ∧ 2 = 2) ∧ (3 = 3 ∧ (4 = 4 ∧ True)) := ⟨⟨rfl, rfl⟩, ⟨rfl, ⟨rfl, trivial, trivial⟩⟩⟩
theorem er5 (p : Prop) : (p ∧ (p ∧ (p ∧ (p ∧ p)))) := ⟨sorry, ⟨sorry, ⟨sorry, ⟨sorry, sorry⟩⟩⟩⟩
