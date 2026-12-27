import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

open Subgroup
abbrev G := ℤˣ × ℤˣ

theorem rightUnit (x y : G) : ∃ z : G, z * 1 = x :=
  ⟨y, by rw [mul_one]⟩
