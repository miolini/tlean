import Mathlib.Data.Nat.Basic

theorem tleanNatAlternativesBad (n : Nat) (h0 : n = 0 → False) :
    ∃ k, n = Nat.succ (Nat.succ k) := by
  rcases n with _ | _ | k
  · exact False.elim (h0 rfl)
  · exact False.elim (h0 rfl)
  · exact ⟨k, rfl⟩
