-- Pruned imports: a name from a part that was not loaded must never silently become an automatic variable.
set_option autoImplicit true
set_option relaxedAutoImplicit true
def foo : Nat := 3
def bar : Nat := 4
def «my_val» : Nat := 5
def check? : Nat := 6
theorem t0 : True := trivial
theorem t1 : True := trivial
theorem t2 : True := trivial
theorem uses_foo : foo = foo := rfl
theorem uses_bar (h : bar = 4) : bar + 0 = 4 := by simpa using h
theorem uses_special : «my_val» = «my_val» ∧ check? = check? := ⟨rfl, rfl⟩
theorem t3 : foo + bar + «my_val» + check? = 18 := rfl
