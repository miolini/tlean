import Mathlib.Data.Nat.ModEq

theorem tleanDvdMod {n x : ℕ} (h : n ∣ x + 1) : 1 + x ≡ 1 [MOD n] := by
  exact ((Nat.modEq_iff_dvd' (by omega)).2
    (by rw [Nat.add_sub_cancel_left]; exact h)).symm
