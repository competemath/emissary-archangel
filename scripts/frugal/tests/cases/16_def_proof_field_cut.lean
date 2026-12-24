-- ENV: FRUGAL_CUT_DEFS=1
-- CHECK: dataDef withProof
-- EXPECT: with FRUGAL_CUT_DEFS=1 the proof field of `withProof` is cut; the definition still computes, but its value (the proof part) is no longer what stock makes
def dataDef (n : Nat) : Nat := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  have a5 : True := trivial
  exact n + 1
example : dataDef 2 = 3 := rfl
def withProof (n : Nat) : { m : Nat // m > n } := ⟨n + 1, by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  have a5 : True := trivial
  omega⟩
example : (withProof 2).val = 3 := rfl
