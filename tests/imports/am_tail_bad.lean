import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]


theorem inGenerated (a b : H) :
    ⁅b,a⁆ ∈ Subgroup.closure ({⁅a,b⁆} : Set H) := by
  set C := Subgroup.closure ({⁅a,b⁆} : Set H) with hC
  have h : ⁅b,a⁆ ∈ C := by
    rw [← commutatorElement_inv]
    apply C.inv_mem
    apply Subgroup.subset_closure
    simp
  exact hC
