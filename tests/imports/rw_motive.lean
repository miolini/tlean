import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

open Subgroup
abbrev G := ℤˣ × ℤˣ

theorem rightUnit (x : G) : ∃ y : G, y * 1 = x :=
  ⟨x, by rw [mul_one]⟩
