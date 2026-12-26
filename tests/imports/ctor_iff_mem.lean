import Mathlib.Data.Set.Insert
theorem mem (α : Type) (x : α) (s : Set α) : x ∈ s ↔ x ∈ s := by
  constructor
  · intro h
    exact h
  · intro h
    exact h
