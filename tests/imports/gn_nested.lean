import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open scoped commutatorElement
variable {H : Type} [Group H]

theorem reduceRev (a b c : H) : (a * b)⁻¹ * (a * (b * c)) = c := by
  group
