import Mathlib.Data.Set.Insert

theorem eq_mem {α : Type} (x a : α) (ha : x = a) :
    x ∈ ({a} : Set α) := by
  simp only [Set.mem_singleton_iff]
  exact ha
