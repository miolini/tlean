import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem selfEq (i : Fin 3) : i = i := by
  fin_cases i <;> rfl
