import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem testFin (i : Fin 4) : i.val < 4 := by
  fin_cases i <;> decide
