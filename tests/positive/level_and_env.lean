-- Positive differential oracle test: valid universe & declaration definitions accepted by Official Lean 4.
universe u v

theorem idUniv (α : Sort (imax u 0)) (x : α) : α := x

theorem imax_zero_eq (α : Sort (imax u 0)) : α = α := rfl

def pairMax (α : Type u) (β : Type v) : Type (max u v) := Prod α β
