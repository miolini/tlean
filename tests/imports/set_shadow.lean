import Mathlib.Tactic.Set

theorem outerTerm (a b : Nat) : a = a := by
  set n := a with hn
  have h : b = b := by
    set n := b with hm
    exact hm
  have hc : n = a := hn
  exact hc
