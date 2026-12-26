import Mathlib.Data.Set.Insert

theorem mem_eq {α : Type} (x a : α) (h : x ∈ ({a} : Set α)) :
    x = a := by
  simp only [Set.mem_singleton_iff] at h
  exact h
