import Mathlib.Tactic.Linarith

theorem tleanProdBound (a n : Nat) :
    3 * a ≤ a * n.succ.succ := by nlinarith
