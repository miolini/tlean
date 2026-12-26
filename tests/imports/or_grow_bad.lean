import Mathlib.Tactic.Tauto

theorem grow (P Q R S : Prop) (h : P ∨ Q) : P ∨ R ∨ S := by
  tauto
