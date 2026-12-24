-- EXPECT: recursive definitions and theorems as stock (the recursion handle is never passed to an auxiliary theorem)
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => ((fib n) + ((fib (n+1)) + (0 + (0 + (0 + 0)))))
example : fib 10 = 55 := rfl
theorem zadd : ∀ n : Nat, (0 + n = n ∧ n = 0 + n) ∧ (n = n ∧ True)
  | 0 => ⟨⟨rfl, rfl⟩, ⟨rfl, trivial⟩⟩
  | n+1 => ⟨⟨congrArg Nat.succ ((zadd n).1).1, congrArg Nat.succ ((zadd n).1).2⟩, ⟨rfl, trivial⟩⟩
theorem outer (n : Nat) : (n + 0 = n ∧ 0 + n = n) ∧ (n = n ∧ (True ∧ True)) :=
  ⟨⟨helper n, (helper2 n)⟩, ⟨rfl, ⟨trivial, trivial⟩⟩⟩
where
  helper (k : Nat) : k + 0 = k := (rfl)
  helper2 : ∀ k : Nat, 0 + k = k
    | 0 => rfl
    | k+1 => (congrArg Nat.succ (helper2 k))
def sumTo (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => (acc + (0 + (0 + (0 + 0))))
    | k+1, acc => (go k (acc + (k + 1)))
  (go n (0 + (0 + (0 + (0 + 0)))))
example : sumTo 4 = 10 := rfl
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m+1, 0 => (ack m (1 + (0 + (0 + 0))))
  | m+1, n+1 => (ack m (ack (m + 1) (n + (0 + (0 + 0)))))
termination_by m n => (m, n)
theorem ack_zero (n : Nat) : (ack 0 n = n + 1 ∧ ack 0 n = n + 1) ∧ (True ∧ (True ∧ True)) := ⟨⟨by simp [ack], by simp [ack]⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
