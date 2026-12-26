import Mathlib.Data.Nat.ModEq

theorem tleanModEqChain (x y m : ℕ) :
    x ≡ y [MOD m] ↔ y % m = x % m := by exact Iff.rfl
