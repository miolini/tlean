import Mathlib.Algebra.Group.Basic

theorem localGroup {G : Type} [Mul G] [One G] (x : G) (_p : True) : x * 1 = x := by
  exact mul_one x
