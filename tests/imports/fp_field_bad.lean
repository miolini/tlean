import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

theorem nestedPower (s : ℤ) (a b : ℤˣ) (v : ℤˣ × ℤˣ × ℤˣ) :
    v * ((-1 : ℤˣ) ^ s * a, b, (1 : ℤˣ)) = v * ((-1) ^ s * a, a, 1) := by rfl
