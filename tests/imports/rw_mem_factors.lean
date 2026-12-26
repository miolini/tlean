import Mathlib.Algebra.Group.Int.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

abbrev TLeanSigned := ℤˣ × ℤˣ

theorem tleanMulMem (g x : TLeanSigned) :
    (g * x)⁻¹ * g ∈ Subgroup.zpowers x := by
  rw [mul_inv_rev, inv_mul_cancel_right]
  exact inv_mem (Subgroup.mem_zpowers x)
