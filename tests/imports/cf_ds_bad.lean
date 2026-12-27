import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem step (i : Fin 3) : i.val < 2 := by
  fin_cases i <;> dsimp only <;> decide
