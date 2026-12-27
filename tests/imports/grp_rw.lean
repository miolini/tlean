import Mathlib.Tactic.Group

variable {H : Type} [Group H]

theorem rearrange (a b c d : H) (comm : b * c = c * b) :
    a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc a b, ← mul_assoc b c, comm]; group
