import Mathlib.Tactic.Linarith

theorem tleanProdBound (a n : Nat) :
    2 * a ≤ a * n.succ.succ := by nlinarith
