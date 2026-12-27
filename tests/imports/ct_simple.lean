import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]

theorem centralBracket (z b y : H) (h : ⁅b, y⁆ ∈ Subgroup.center H) :
    z * ⁅b, y⁆ = ⁅b, y⁆ * z := Subgroup.mem_center_iff.mp h z
