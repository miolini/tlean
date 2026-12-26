import Mathlib.Tactic.Set

theorem referThroughBinder (a b : Nat) : b = a := by
  set n := a with hn
  have h : b = b := rfl
  have hc : b = a := hn
  exact hc
