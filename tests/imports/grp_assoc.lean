import Mathlib.Tactic.Group

variable {H : Type} [Group H]

theorem reassociate (a b c d : H) : a * (b * c * d) = a * b * (c * d) := by group
