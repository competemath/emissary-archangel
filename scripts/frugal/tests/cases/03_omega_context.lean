-- CHECK: imp3
-- EXPECT: fallback (`omega` reads `h1`, `h2` from the context)
theorem imp3 (a b : Nat) (h1 : a < b) (h2 : b < 10) : a < 10 := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  omega
