import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

variable {A B : Type} [CommGroup A] [CommGroup B]

theorem splitOne (a b c : B) (h : (a,b,c) = 1) : a = 1 := by
  simp only [Prod.mk_eq_one] at h
  obtain ⟨ha, hb, hc⟩ := h
  exact hb
