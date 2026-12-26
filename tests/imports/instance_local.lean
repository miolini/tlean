import Mathlib.Algebra.Group.Basic

theorem localGroup {G : Type} [Group G] (x : G) (_p : True) : x * 1 = x := by
  exact mul_one x
