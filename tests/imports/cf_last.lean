import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem idAt (i : Fin 2) (h0 : ∀ j : Fin 2, j = j) : i = i := by
  fin_cases i <;> apply h0
