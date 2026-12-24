-- CHECK: dataDef withProof
-- EXPECT: no cut at all: `dataDef`'s goal is data, and by default proofs inside definitions are left alone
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
