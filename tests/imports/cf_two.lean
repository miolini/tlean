import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem both (a b : Fin 2) : a.val + b.val ≤ 2 := by
  fin_cases a <;> fin_cases b <;> decide
