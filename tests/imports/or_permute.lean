import Mathlib.Tactic.Tauto

theorem permute (P Q R : Prop) (h : P ∨ Q ∨ R) : (R ∨ P) ∨ Q := by
  tauto
