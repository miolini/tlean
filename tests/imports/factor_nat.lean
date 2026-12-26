import Mathlib.Tactic.Ring

theorem factorForward (a m n : ℕ) : a ^ (m + n) = a ^ m * a ^ n := by ring
theorem factorReverse (a m n : ℕ) : a ^ (m + n) = a ^ n * a ^ m := by ring
theorem factorLiteral (n : ℕ) : 3 ^ (n + 2) = 9 * 3 ^ n := by ring
