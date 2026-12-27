import Mathlib

theorem positive (k : ℕ) : 0 < Nat.card (ZMod (2 ^ (k + 2)))ˣ := Nat.card_pos
