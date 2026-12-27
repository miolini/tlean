import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

theorem pairMul {A : Type} [CommGroup A] (x y : A) :
    (x, (1 : ℤˣ), (1 : ℤˣ)) * (y, 1, 1) = (x * y, 1, 1) := by
  simp only [Prod.mk_mul_mk, missing_rule]
