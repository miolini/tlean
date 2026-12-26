import Mathlib.Data.Set.Insert

theorem eq_mem {α : Type} (x a b : α) (ha : x = b) :
    x ∈ ({a} : Set α) := by
  simp only [Set.mem_singleton_iff]
  exact ha
