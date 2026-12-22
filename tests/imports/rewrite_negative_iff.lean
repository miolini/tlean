import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
theorem p (N n : ℕ) (a : ℤ) (f : ℕ → ℕ)
    (hpow : ∀ j : ℕ, ((a : ZMod (2 ^ N)) ^ 2 ^ j = 1 ↔ N ≤ f j))
    (hp : ¬ N ≤ f n) : ¬ (a : ZMod (2 ^ N)) ^ 2 ^ n = 1 := by
    rw [hpow]
    exact hp
