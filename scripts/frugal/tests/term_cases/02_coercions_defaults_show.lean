-- EXPECT: statements identical to stock where coercions and default numeral types cross a bracket
theorem co1 (n : Int) (a b : Nat) : n + (a + b + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0) = n + (a + b + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0) := rfl
theorem co2 (n : Int) (a b : Nat) : (n + (a + (b + (0 + (0 + (0 + (0 + (0 + 0)))))))) = (n + (a + (b + (0 + (0 + (0 + (0 + (0 + 0)))))))) := rfl
theorem co3 : ((2 + 3 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 : Int) : Int) = (5 + (0 + (0 + (0 + (0 + 0))))) := by decide
theorem co4 (x : Nat) (i : Fin 3) : x + (i + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0) = (i + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0) + x := Nat.add_comm _ _
theorem sh1 (p q : Prop) (hp : p) (hq : q) : (p ∧ q) ∧ (q ∧ p) :=
  show (p ∧ q) ∧ (q ∧ p) from ⟨show p ∧ q from ⟨hp, hq⟩, show q ∧ p from ⟨hq, hp⟩⟩
def dflt : List Int := [1 + (2 + (3 + (4 + (5 + (6 + (7 + (8 + 9))))))), (10 + (11 + (12 + (13 + (14 + 15)))))]
example : dflt = [45, 75] := by decide
