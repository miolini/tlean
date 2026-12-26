import Mathlib.Tactic.Positivity
theorem wrongPower (n : Nat) : (2 : Nat) ^ n ≠ 1 := by positivity
