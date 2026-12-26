import Mathlib.Tactic.Positivity
theorem nonzeroPower (n : Nat) : (2 : Nat) ^ n ≠ 0 := by positivity
theorem hasPower (n : Nat) : NeZero ((2 : Nat) ^ n) := ⟨by positivity⟩
