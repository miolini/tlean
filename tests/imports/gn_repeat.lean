import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open scoped commutatorElement
variable {H : Type} [Group H]

theorem expandBoth (a b y : H) :
    ⁅a, y⁆ * ⁅b, y⁆ = (a * y * a⁻¹ * y⁻¹) * (b * y * b⁻¹ * y⁻¹) := by
  simp only [commutatorElement_def]
