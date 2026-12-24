-- Pruned imports: every candidate of a name is loaded, in every namespace, so what is ambiguous stays ambiguous.
def foo : Nat := 1
namespace A
def foo : Nat := 2
theorem inside : foo = 2 := rfl
end A
theorem t0 : True := trivial
theorem t1 : True := trivial
open A
theorem pick_root : _root_.foo = 1 := rfl
theorem pick_a : A.foo = 2 := rfl
theorem by_type : foo = 1 ∨ foo = 2 := by decide
