import Mathlib.Data.Nat.Basic

theorem negateAt {P Q : Prop} (e : P ↔ Q) (h : ¬ Q) : ¬ P := by
  rw [← e] at h
  exact h
