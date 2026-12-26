import Mathlib.Data.Nat.ModEq

theorem tleanModDvd {n x : ℕ} (h : 1 + x ≡ 1 [MOD n]) : n ∣ (1 + x) - 1 := by
  have h2 := (Nat.modEq_iff_dvd' (by omega)).1 h.symm
  exact h2
