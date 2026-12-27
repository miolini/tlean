import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem oneFin (i : Fin 1) : i = 0 := by
  fin_cases i
  rfl
