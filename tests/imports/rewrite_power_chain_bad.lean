import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
theorem t (N n : ℕ) (a : ℤ) (h1 : ¬ (a : ZMod (2 ^ N)) = 1) (h0 : n = 1) :
    ¬ (a : ZMod (2 ^ N)) ^ 2 ^ n = 1 := by
  rw [h0, pow_zero, pow_one]; exact h1
