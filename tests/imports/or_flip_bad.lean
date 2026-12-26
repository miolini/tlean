import Mathlib.Data.Set.Insert
import Mathlib.Tactic.Tauto

theorem more {α : Type} (x a b c d : α) (hx : x ∈ ({a, b} : Set α)) :
    x ∈ ({a, b, c, d} : Set α) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
  tauto
