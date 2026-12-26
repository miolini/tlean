import Mathlib.Data.Set.Insert
theorem directions (p q : Prop) (f : p → q) (g : q → p) : p ↔ q := by
  constructor
  · intro h
    exact f h
  · intro h
    exact f h
