import Mathlib.Tactic.Tauto

theorem more {α : Type} (x a b c d : α) (h : x = a ∨ x = b) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  tauto
