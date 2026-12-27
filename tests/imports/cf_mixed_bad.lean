import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem missing (i : Fin 2) : i = 0 := by
  fin_cases i <;> rfl
