import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.ModEq

theorem tleanPowerCancel (m t : ℕ) (h : 2 ^ (m + 2) * 2 ∣ 2 ^ (m + 2) * (2 * t + 1)) : 2 ∣ 2 * t + 1 := by
  have h3 := Nat.dvd_of_mul_dvd_mul_left (by positivity) h
  exact h3
