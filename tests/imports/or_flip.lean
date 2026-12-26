import Mathlib.Data.Set.Insert
import Mathlib.Tactic.Tauto

theorem more {α : Type} (x a b c d : α) (hx : x ∈ ({a, b} : Set α)) :
    x ∈ ({b, d, c, a} : Set α) := by
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx ⊢
  tauto
