-- CHECK: br cs
-- EXPECT: cut, but not while two goals are open: the cut moves to the first step where one goal is left
theorem br (p q : Prop) (hp : p) (hq : q) : (p ∧ q) ∧ (q ∧ p) := by
  have a1 : True := trivial
  have a2 : True := trivial
  constructor
  · have x := hp
    exact ⟨x, hq⟩
  have a3 : True := trivial
  constructor <;> first | exact hq | exact hp
theorem cs (p q : Prop) (h : p ∨ q) (hp : p → q) : q := by
  have a1 : True := trivial
  have a2 : True := trivial
  cases h
  case inl x =>
    have a3 : True := trivial
    exact hp x
  have a4 : True := trivial
  have a5 : True := trivial
  have a6 : True := trivial
  rename_i y
  exact y
