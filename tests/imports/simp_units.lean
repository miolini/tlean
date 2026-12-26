import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Prod

def diag : ℤˣ × ℤˣ := (-1, -1)
theorem small : diag = ((-1, 1) : ℤˣ × ℤˣ) * (1, 1) * (1, -1) := by simp [diag]
