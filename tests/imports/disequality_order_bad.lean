import Mathlib.GroupTheory.OrderOfElement

theorem unrelatedDisequality {G : Type*} {a b c : G} (h : a ≠ b) : Ne a c := by
  exact h
