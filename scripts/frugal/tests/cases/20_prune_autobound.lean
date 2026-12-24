-- Pruned imports: a name from a part that was not loaded must never silently become an automatic variable.
set_option autoImplicit true
set_option relaxedAutoImplicit true
def foo : Nat := 3
def bar : Nat := 4
theorem t0 : True := trivial
theorem t1 : True := trivial
theorem t2 : True := trivial
theorem uses_foo : foo = foo := rfl
theorem uses_bar (h : bar = 4) : bar + 0 = 4 := by simpa using h
theorem t3 : foo + bar = 7 := rfl
