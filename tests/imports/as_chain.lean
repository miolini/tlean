import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open scoped commutatorElement
variable {H : Type} [Group H]

theorem assocList (a b c d e f g : H) :
    a * b * c * d * e * f * g = a * (b * (c * (d * (e * (f * g))))) := by
  group
