import Mathlib.Data.Nat.Totient
theorem badTotient (m n : ℕ) (hm : 1 ≤ m) : Nat.totient (2 ^ n) = 2 ^ (n - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp
