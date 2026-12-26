import Mathlib.Data.Int.ModEq

theorem tleanIntModEq (a b m : ℤ) (h : Int.ModEq m a b) :
    a ≡ b [ZMOD a] := by exact h
