import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem elim (i : Fin 0) : False := by
  fin_cases i
