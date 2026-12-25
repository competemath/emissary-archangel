-- EXPECT: scopes with universe parameters, section variables, instances, auto-bound implicits
universe u v
theorem un1.{w} (α : Type u) (β : Sort v) (γ : Sort w) (a : α) (f : α → β) (g : β → γ) :
    (g (f a) = g (f a) ∧ f a = f a) ∧ (a = a ∧ (f = f ∧ g = g)) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, ⟨rfl, rfl⟩⟩⟩
section
variable {α : Type u} [inst : Inhabited α] (xs ys : List α)
theorem va1 (h : xs = ys) : (xs.length = ys.length ∧ ys.length = xs.length) ∧ ((default : α) = default ∧ xs ++ [] = ys) :=
  ⟨⟨congrArg List.length h, congrArg List.length h.symm⟩, ⟨rfl, (List.append_nil xs).trans h⟩⟩
end
set_option autoImplicit true in
theorem ab1 (h : n = m) (k : m = l) : (m = (n : Nat) ∧ n = l) ∧ (l = m ∧ (n = n ∧ m = m)) :=
  ⟨⟨h.symm, h.trans k⟩, ⟨k.symm, ⟨rfl, rfl⟩⟩⟩
theorem ub1 : ∀ (δ : Type _) (d : δ), (d = d ∧ d = d) ∧ (d = d ∧ (d = d ∧ d = d)) :=
  fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, ⟨rfl, rfl⟩⟩⟩
