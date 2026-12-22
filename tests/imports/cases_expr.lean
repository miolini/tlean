import Mathlib.NumberTheory.Padics.PadicVal.Basic
theorem nn (n : ℕ) (p : Prop) (x : n = 0 → p) (y : 0 < n → p) : p := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact x h
  · exact y h
