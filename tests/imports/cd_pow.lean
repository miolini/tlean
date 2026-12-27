import Mathlib

open Subgroup
theorem positive (k : ℕ) (H : Subgroup (ZMod (2 ^ (k + 2)))ˣ) : 0 < Nat.card H := Nat.card_pos
