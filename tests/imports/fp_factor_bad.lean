import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

theorem negPower (s : ℤ) (a : ℤˣ) :
    ((-1 : ℤˣ) ^ (s + s) * a, (1 : ℤˣ)) = ((-1) ^ (s + s) * 1, 1) := by rfl
