import Mathlib.Data.Nat.Totient
theorem primePowTotient (n : ℕ) (hn : 1 ≤ n) : Nat.totient (2 ^ n) = 2 ^ (n - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp
