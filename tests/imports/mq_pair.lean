import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

open Subgroup
abbrev G := ℤˣ × ℤˣ

theorem preimage (x y : G) : ∃ z : G ⧸ zpowers x, z = QuotientGroup.mk' (zpowers x) y :=
  ⟨QuotientGroup.mk' _ y, rfl⟩
