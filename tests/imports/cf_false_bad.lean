import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem testFin (i : Fin 4) : i.val < 3 := by
  fin_cases i <;> decide
