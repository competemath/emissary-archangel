-- EXPECT: notation and macros that expand to brackets and constructors behave as stock (quotations are never lazy)
notation "⟪" a ", " b "⟫" => And.intro a b
macro "both% " a:term : term => `((And.intro ($a) ($a)))
macro "paren3% " a:term : term => `((((($a)))))
theorem mn1 (p q : Prop) (hp : p) (hq : q) : (p ∧ q) ∧ ((q ∧ p) ∧ (p ∧ p)) :=
  ⟪⟪hp, hq⟫, ⟪⟪hq, hp⟫, both% (show p from (paren3% hp))⟫⟫
syntax "tri% " term ", " term ", " term : term
macro_rules | `(tri% $a, $b, $c) => `((⟨($a), ⟨($b), ($c)⟩⟩))
theorem mn2 (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ (q ∧ r) := tri% (id (id (id hp))), (id (id (id hq))), (id (id (id hr)))
infixl:65 " +++ " => fun (a b : Nat) => (a + (b + (0 + (0 + 0))))
def useInfix : Nat := (1 +++ (2 +++ (3 +++ (4 +++ 5))))
example : useInfix = 15 := rfl
