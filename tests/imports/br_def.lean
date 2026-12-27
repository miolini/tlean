import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]

theorem expandBracket (a y : H) : ⁅a, y⁆ = a * y * a⁻¹ * y⁻¹ := by
  simp only [commutatorElement_def]
