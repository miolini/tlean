import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

theorem pairSquare {A : Type} [CommGroup A] (x y : A) (s r : ℤ) :
    (x ^ (s + s) * y ^ (s + r), (1 : ℤˣ), (1 : ℤˣ)) = (x ^ s * y ^ r, 1, 1) ^ 2 := by
  rw [sq, zpow_add, zpow_add]
  simp only [Prod.mk_mul_mk, mul_one]
  rw [mul_mul_mul_comm]
