import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]


theorem inGenerated (a b : H) :
    ⁅a,b⁆ ∈ Subgroup.closure ({⁅a,b⁆} : Set H) := by
  set C := Subgroup.closure ({⁅a,b⁆} : Set H) with hC
  have h : ⁅a,b⁆ ∈ C := by
    apply Subgroup.subset_closure
    simp
  exact h
