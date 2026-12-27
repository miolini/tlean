import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]

theorem centralBracket (b y : H) (h : ⁅b, y⁆ ∈ Subgroup.center H) :
    ∀ z : H, z * ⁅b, y⁆ = ⁅b, y⁆ * z := fun z => Subgroup.mem_center_iff.mp h z
