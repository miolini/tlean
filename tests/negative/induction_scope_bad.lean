import Init
theorem test (P : Nat → Prop) (hz : P 0) (hs : ∀ n, P n → P (Nat.succ n)) (n : Nat) : P n := by
  induction n with
  | zero => exact ih
  | succ n ih => exact hs n ih
