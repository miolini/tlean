import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]


def topCopy : Subgroup H where
  carrier := {x | x = x}
  mul_mem' := by
    intro a b ha hb
    rfl
  one_mem' := by rfl
  inv_mem' := by
    intro a ha
    rfl
