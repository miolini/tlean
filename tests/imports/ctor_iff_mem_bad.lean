import Mathlib.Data.Set.Insert
theorem mem (α : Type) (x y : α) (s : Set α) : x ∈ s ↔ y ∈ s := by
  constructor
  · intro h
    exact h
  · intro h
    exact h
