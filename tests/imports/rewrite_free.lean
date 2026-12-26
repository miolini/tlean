import Mathlib.Data.Nat.Basic

theorem underTwo (m : ℕ) :
    (fun x y : ℕ => x + (0 + m) + y) = (fun x y : ℕ => x + m + y) := by
  rw [Nat.zero_add]
