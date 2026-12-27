import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]

theorem leMem (S T : Subgroup H) (le : S ≤ T) (z : H) (hz : z ∈ S) : z ∈ T := le hz
