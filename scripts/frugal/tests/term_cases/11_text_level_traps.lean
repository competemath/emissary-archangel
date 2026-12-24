-- EXPECT: brackets inside strings, characters, comments and «names» do not confuse the bracket scan
def s1 : String := ("(((" ++ (")))" ++ ("⟨⟨" ++ ("⟩" ++ "(unbalanced \" quote ( in string"))))
def c1 : List Char := ['(', ')', '\'', '"', (Char.ofNat (40 + (0 + (0 + (0 + 0)))))]
example : s1.length = 40 := by decide
example : c1.length = 5 := rfl
/- a comment with ((( unbalanced brackets ⟨⟨ /- nested ) -/ and more ) -/
-- another one ((((
def «weird (name» : Nat := (1 + (2 + (3 + (4 + (5 + 6)))))
def prime' (x' : Nat) : Nat := (x' + (x' + (x' + (x' + (0 + 0)))))
example : «weird (name» + prime' 1 = 25 := rfl
theorem tt1 (h' : 1 = 1) : (1 = 1 ∧ (1 = 1 ∧ (1 = 1 ∧ (1 = 1 ∧ True)))) := ⟨h', ⟨h', ⟨h', ⟨h', trivial⟩⟩⟩⟩
def tup : (Nat × Nat) × (Unit × (Nat × Nat)) := ((1, 2), ((), ((3 + (4 + (5 + 6))), 7)))
example : tup.2.2.1 = 18 := rfl
def asc : Nat := ((((1 : Nat) + ((2 : Nat) + ((3 : Nat) + (4 : Nat)))) : Nat) : Nat)
example : asc = 10 := rfl
