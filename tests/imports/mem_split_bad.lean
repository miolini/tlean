import Mathlib.Algebra.Group.Int.Units
import Mathlib.GroupTheory.QuotientGroup.Basic

open Subgroup

theorem mem (u : ℤˣ) (cases_u : u = 1 ∨ u = -1) : ((1, u) : ℤˣ × ℤˣ) ∈ Subgroup.zpowers ((-1, -1) : ℤˣ × ℤˣ) := by
  rcases cases_u with h | h <;> rw [h]
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _
