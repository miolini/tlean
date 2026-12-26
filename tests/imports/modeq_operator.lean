import Mathlib.Data.Nat.ModEq

theorem tleanModEqChain (x y m : ℕ) :
    x ≡ y [MOD m] ↔ x % m = y % m := by exact Iff.rfl
