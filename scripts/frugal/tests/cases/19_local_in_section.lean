-- CHECK: inside after
-- EXPECT: a `local` notation and instance inside a section: no part ends inside it; parts again after `end`
section S
local notation "⟪" x "⟫" => x + x
local instance : Inhabited Nat := ⟨7⟩
theorem inside (n : Nat) : ⟪n⟫ = 2 * n := by omega
theorem inside2 : (default : Nat) = 7 := rfl
end S
theorem after : (default : Nat) = 0 := rfl
theorem after2 (n : Nat) : n + n = 2 * n := by omega
