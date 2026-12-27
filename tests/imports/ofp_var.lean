import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type}


theorem simplifySet (P : H → Prop) (a : H) (h : P a) :
    a ∈ Set.ofPred (fun x : H => P x) := by
  simp only [Set.mem_ofPred_eq]
  exact h
