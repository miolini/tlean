import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
theorem t (N n : ℕ) (a : ℤ) [Fact (Nat.Prime 2)]
    (lo : ¬ (a : ZMod (2 ^ N)) ^ 2 ^ n = 1)
    (hi : (a : ZMod (2 ^ N)) ^ 2 ^ (n + 1) = 1) :
    orderOf (a : ZMod (2 ^ N)) = 2 ^ (n + 1) := by
  apply orderOf_eq_prime_pow
  · exact lo
  · exact hi
