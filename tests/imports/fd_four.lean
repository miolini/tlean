import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem split4 (i : Fin 4) : i.val < 4 := by
  fin_cases i <;> dsimp only <;> first | (assumption; done) | (decide; done)
