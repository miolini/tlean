import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Multiplicity
theorem finish (N n : ℕ) (a : ℤ) [Fact (Nat.Prime 2)] (V : ℕ) (f : ℕ → ℕ)
    (lo : ¬ (a : ZMod (2 ^ N)) ^ 2 ^ n = 1) (hi : N ≤ f n) (h1 : ¬ (a : ZMod (2 ^ N)) = 1)
    (hv : ∀ j : ℕ, 1 ≤ j → f j + 1 = V + j)
    (hpow : ∀ j : ℕ, ((a : ZMod (2 ^ N)) ^ 2 ^ j = 1 ↔ N ≤ f j))
    (hK2 : N + 1 - V ≤ n + 1)
    (hK3 : n + 1 = 1 ∨ n + 1 = N + 1 - V) :
    orderOf (a : ZMod (2 ^ N)) = 2 ^ (n + 1) := by
    apply orderOf_eq_prime_pow
    · exact lo
    · rw [hpow]
      exact hi
