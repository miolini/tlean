import Mathlib.Tactic.Linarith

theorem unproved (n : Nat) : n = n := by
  have wrong : n + 1 = n := by
    simp
  exact rfl
