import Mathlib.Tactic.Set

theorem outerTerm (a b : Nat) : b = a := by
  set n := a with hn
  have h : b = a := by
    set n := b with hm
    exact hm
  have hc : n = a := hn
  exact h
