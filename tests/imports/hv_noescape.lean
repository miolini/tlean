import Mathlib.Tactic.Linarith

theorem nested (n : Nat) : n = n := by
  have prev : n + 0 = n := by
    simp
  exact prev.symm.trans prev
