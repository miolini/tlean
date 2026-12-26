import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Prod

def constantPair : ℤ × ℤ := (-1, -1)
theorem wrong : constantPair * constantPair = constantPair := by simp [constantPair]
