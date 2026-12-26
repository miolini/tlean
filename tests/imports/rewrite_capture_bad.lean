import Mathlib.Data.Nat.Basic

theorem underTwo (m : ℕ) :
    (fun x y : ℕ => x + (0 + y)) = (fun x _ : ℕ => x + m) := by
  rw [Nat.zero_add]
