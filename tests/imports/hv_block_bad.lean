import Mathlib.Tactic.Linarith

theorem splitScopes (k n : Nat) (h : n = 2 ^ ((k + 2) - 1)) : 2 ^ (k + 2) = n := by
  have card : n = 2 ^ (k + 1) := by
    rw [h]
    simp
  have done := card
  exact done.symm
