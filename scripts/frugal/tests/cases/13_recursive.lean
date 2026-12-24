-- CHECK: recur
-- EXPECT: fallback (the rest of the script calls the theorem itself: its proof would rest on itself)
theorem recur : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n+1 => by
    have a1 : True := trivial
    have a2 : True := trivial
    have a3 : True := trivial
    have a4 : True := trivial
    exact congrArg Nat.succ (recur n)
