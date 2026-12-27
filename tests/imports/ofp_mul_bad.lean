import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]


theorem mulSub (C : Subgroup H) (a b : H)
    (ha : a ∈ Set.ofPred (fun x : H => x ∈ C)) (hb : b ∈ Set.ofPred (fun x : H => x ∈ C)) :
    a * b ∈ Set.ofPred (fun x : H => x ∈ C) := by
  simp only [Set.mem_ofPred_eq] at *
  exact C.mul_mem hb ha
