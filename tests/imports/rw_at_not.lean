import Mathlib.Data.Nat.Basic

theorem negateAt {P Q : Prop} (e : P ↔ Q) (h : ¬ P) : ¬ Q := by
  rw [e] at h
  exact h
