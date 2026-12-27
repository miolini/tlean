import Mathlib.Tactic.Linarith

theorem checkClause (n : Nat) : n = n := by
  have previous : n + 0 = n := by
    simp
  have step : n = n + 0 := previous.symm
  exact step.trans previous
