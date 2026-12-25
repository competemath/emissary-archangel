-- CHECK: imp1
-- EXPECT: fallback (the hypothesis `hp` is never named after the cut; `assumption` needs it)
theorem imp1 (p : Prop) (hp : p) : p := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  assumption
