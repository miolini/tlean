import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]

theorem useCenter (hcen : commutator H ≤ Subgroup.center H) (a b y : H) :
    a * ⁅b, y⁆ = ⁅b, y⁆ * a := by
  have hc : ∀ z : H, z * ⁅b, y⁆ = ⁅b, y⁆ * z := fun z =>
    Subgroup.mem_center_iff.mp (hcen (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top b) (Subgroup.mem_top y))) z
  calc a * ⁅b, y⁆ = ⁅b, y⁆ * a := by exact hc a
