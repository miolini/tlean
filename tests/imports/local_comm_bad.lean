import Mathlib.GroupTheory.QuotientGroup.Basic

theorem commParent {G : Type*} [CommGroup G] (x y z : G) : x * y = y * z := by
  exact mul_comm x y
