import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]


def withClosure (P : Set H)
    (mul : ∀ {a b : H}, a ∈ P → b ∈ P → a * b ∈ P)
    (one : (1 : H) ∈ P) (inv : ∀ {a : H}, a ∈ P → a⁻¹ ∈ P) : Subgroup H where
  carrier := P
  mul_mem' := mul
  one_mem' := one
  inv_mem' := inv
