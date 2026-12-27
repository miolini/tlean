import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]

theorem centralBracket (hcen : commutator H ≤ Subgroup.center H) (b y : H) :
    ∀ z : H, z * ⁅b, y⁆ = ⁅b, y⁆ * z := fun (z : H) =>
    Subgroup.mem_center_iff.mp (hcen (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top b) (Subgroup.mem_top y))) z
