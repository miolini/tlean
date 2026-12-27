import Batteries.Tactic.PermuteGoals

theorem flipCases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hh | hh
  swap
  · exact Or.inl hh
  exact Or.inr hh
