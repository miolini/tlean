import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]


def copySub (C : Subgroup H) : Subgroup H where
  carrier := {x | x ∈ C}
  mul_mem' := by
    intro a b ha hb
    exact C.mul_mem ha hb
  one_mem' := C.one_mem
  inv_mem_wrong' := by
    intro a ha
    exact C.inv_mem ha
