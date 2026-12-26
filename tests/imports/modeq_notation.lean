import Mathlib.Data.Nat.ModEq

theorem tleanModEq (a b n : ℕ) (h : a % n = b % n) :
    a ≡ b [MOD n] := by exact h
