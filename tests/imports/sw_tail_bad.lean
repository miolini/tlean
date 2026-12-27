import Batteries.Tactic.PermuteGoals

theorem flipCases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  swap
  · exact Or.inl hq
  exact Or.inl hp
