import Mathlib.Data.Nat.Basic

theorem tleanNatAlternatives (n : Nat) (h0 : n = 0 → False) (h1 : n = 1 → False) :
    ∃ k, n = Nat.succ (Nat.succ k) := by
  rcases n with _ | _ | k
  · exact False.elim (h0 rfl)
  · exact False.elim (h1 rfl)
  · exact ⟨k, rfl⟩
