import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]

theorem expandNested (a b y : H) :
    ⁅a * b, y⁆ = a * (⁅b, y⁆ * (y * a⁻¹ * y⁻¹)) := by
  simp only [commutatorElement_def]; group
