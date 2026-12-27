import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H]

theorem invProduct (a b : H) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  simp only [mul_inv_rev]
