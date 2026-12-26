import Mathlib.Algebra.Group.Int.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

abbrev TLeanSignedGroup := ℤˣ × ℤˣ

theorem tleanMulQuot (x g : TLeanSignedGroup) :
    (QuotientGroup.mk (g * x) : TLeanSignedGroup ⧸ Subgroup.zpowers x) =
      QuotientGroup.mk g := by
  refine QuotientGroup.eq.2 ?_
  rw [mul_inv_rev, inv_mul_cancel_right]
  exact inv_mem (Subgroup.mem_zpowers x)
