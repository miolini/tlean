import Mathlib.Data.Set.Insert
theorem same (p : Prop) : p ↔ p := by
  constructor <;> exact fun h => h
