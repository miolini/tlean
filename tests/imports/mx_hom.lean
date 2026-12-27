import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

variable {A B : Type} [CommGroup A] [CommGroup B]


variable (c : A →* B) (a b : A × B × B)

theorem firstComponent : c (a.1 * b.1) * (a.2.1 * b.2.1) = (c a.1 * a.2.1) * (c b.1 * b.2.1) := by
  rw [map_mul, mul_mul_mul_comm]
