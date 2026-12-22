import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Int
theorem test (a : ℤ) (e : ℕ) (h : a ^ e - 1 = 0) : |a| ^ e = 2 := by rw [pow_abs, sub_eq_zero.mp h, abs_one]
