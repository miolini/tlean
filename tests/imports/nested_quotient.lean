import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

abbrev Factor (n : ℕ) : Type :=
  (ZMod (2 ^ (n + 2)))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ)
abbrev QuotProduct (n : ℕ) : Type := (ℤˣ × ℤˣ) × Factor n

theorem productMul (n : ℕ) (x y : QuotProduct n) : x * y = x * y := by
  rfl
