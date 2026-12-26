import Mathlib.Tactic.Positivity
theorem zeroPower (n : Nat) : (0 : Nat) ^ n ≠ 0 := by positivity
