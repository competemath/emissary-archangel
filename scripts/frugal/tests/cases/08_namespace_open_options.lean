-- CHECK: Bar.usesOpen Bar.inNs usesScoped
-- EXPECT: cut; the piece sees `open Foo in`, the namespace, the option, and the scoped instance of `open Sc in`
namespace Foo
def secretVal : Nat → Nat
  | 0 => 3
  | n + 1 => Nat.succ (secretVal n)
theorem helper : secretVal 0 = 3 := rfl
end Foo
namespace Sc
class Good (n : Nat) : Prop where ok : True
scoped instance : Good 5 := ⟨trivial⟩
theorem good_ok (n : Nat) [Good n] : True := trivial
end Sc
namespace Bar
theorem local_fact : (2 : Nat) + 2 = 4 := rfl
open Foo in
set_option maxRecDepth 2000 in
theorem usesOpen : secretVal 700 + 0 = 703 := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  rw [Nat.add_zero]
  rfl
theorem inNs : (2 : Nat) + 2 = 4 := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  exact local_fact
end Bar
open Sc in
theorem usesScoped : True := by
  have a1 : True := trivial
  have a2 : True := trivial
  have a3 : True := trivial
  have a4 : True := trivial
  exact good_ok 5
