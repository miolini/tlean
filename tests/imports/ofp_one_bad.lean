import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]


theorem oneComm (C : Subgroup H) (a y : H) : (a : H) ∈ Set.ofPred (fun x : H => ⁅x, y⁆ ∈ C) := by
  simp only [Set.mem_ofPred_eq, commutatorElement_one_left]
  exact C.one_mem
