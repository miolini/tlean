import Mathlib.Data.ZMod.Units

theorem tleanMapNeg (n m : ℕ) (h : m ∣ n) :
    ZMod.unitsMap h (-1 : (ZMod n)ˣ) = -1 := by
  apply Units.ext
  simp [ZMod.unitsMap_def]
