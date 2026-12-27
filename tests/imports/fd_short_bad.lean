import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem split3 (i : Fin 4) : i.val < 3 := by
  fin_cases i <;> dsimp only <;> first | (assumption; done) | (decide; done)
