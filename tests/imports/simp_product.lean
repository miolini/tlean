import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Prod

def center (n : ℕ) : (ZMod (2 ^ n))ˣ × ℤˣ × ℤˣ := (-1, -1, -1)
theorem centerSquared (n : ℕ) : center n * center n = 1 := by
  simp [center]
