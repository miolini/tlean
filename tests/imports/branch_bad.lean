import Mathlib.NumberTheory.Padics.PadicVal.Basic
theorem branchBound (a b e : ℕ) (he : Even e) : (if Even e then a else b) = a := by
  rw [if_neg he]
