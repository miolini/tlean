import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem step (i : Fin 3) : i.val = i.val := by
  fin_cases i <;> dsimp only <;> first | rfl | decide
