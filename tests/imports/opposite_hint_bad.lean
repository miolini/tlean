import Mathlib.GroupTheory.OrderOfElement

theorem unrelatedPremise {P Q R : Prop} (h : P = Q) (hr : R) (hn : ¬ Q) : False := by
  exact absurd (by rw [← h]; exact hr) hn
