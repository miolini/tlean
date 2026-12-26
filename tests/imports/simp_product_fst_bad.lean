import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Prod

def mixed : ℤ × ℤ := (2, -1)
theorem wrong : mixed * mixed = 1 := by simp [mixed]
