import Mathlib.Tactic.Tauto

theorem permute (P Q R S : Prop) (h : P ∨ Q ∨ R) : (S ∨ P) ∨ Q := by
  tauto
