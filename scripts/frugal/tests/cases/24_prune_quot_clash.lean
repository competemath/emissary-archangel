-- Pruned imports: two identical commands in different windows pick the same hygiene context unless the second
-- knows of the first; the driver sees the clash and runs that window again with it given (see "Commit").
example : ∀ n : Nat, ∀ m ∈ [n], m = n := by intro n m h; simpa using h
theorem a0 : True := trivial
theorem a1 : True := trivial
theorem a2 : True := trivial
theorem a3 : True := trivial
example : ∀ n : Nat, ∀ m ∈ [n], m = n := by intro n m h; simpa using h
theorem uses : ∀ n : Nat, ∀ m ∈ [n], m = n := by intro n m h; simpa using h
