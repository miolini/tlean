import Mathlib.Tactic.Set

theorem referThroughBinder (a b : Nat) : a = a := by
  set n := a with hn
  have h : b = b := rfl
  have hc : n = a := hn
  exact hc
