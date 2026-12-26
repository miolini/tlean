import Mathlib.Data.Nat.ModEq

theorem tleanModDvd {n x : ℕ} (h : x ≡ 1 + x [MOD n]) : n ∣ x := by
  have h2 := (Nat.modEq_iff_dvd' (by omega)).1 h.symm
  exact h2
