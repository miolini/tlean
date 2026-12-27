import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Group

variable {H G : Type} [Group H] [Group G]

theorem move (a b z t : H) (hz : z ∈ Subgroup.center H) :
    a * z * (b * t) = a * b * (t * z) := by
  have cen := Subgroup.mem_center_iff.mp hz
  calc a * z * (b * t) = a * b * (t * z) := by
         rw [mul_assoc a z, ← mul_assoc z b, ← cen b]; group
