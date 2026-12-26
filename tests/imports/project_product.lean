import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Prod

def tleanNegTuple : ℤˣ × ℤˣ := (-1, -1)

theorem tleanNegTupleSnd (g : ℤˣ × ℤˣ) (h : g.2 = -1) :
    (g * tleanNegTuple).2 = 1 := by simp [tleanNegTuple, h]
