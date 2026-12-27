import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

variable {A B : Type} [CommGroup A] [CommGroup B]


variable (c : A →* B) (a b : A × B × B)

theorem permute (x y z w : B) : (x * y) * (z * w) = (x * z) * (y * w) := by
  rw [mul_mul_mul_comm]
