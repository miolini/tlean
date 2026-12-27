import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

variable {A B : Type} [CommGroup A] [CommGroup B]

theorem pairOne (a b : B) (h : (a,b) = 1) : a = b := by
  simp only [Prod.mk_eq_one] at h
  exact h.1
