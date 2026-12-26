import Mathlib.Data.Set.Insert
theorem same (p q : Prop) : p ↔ q := by
  constructor <;> exact fun h => h
