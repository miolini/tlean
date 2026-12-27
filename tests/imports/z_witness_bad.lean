import Mathlib.SetTheory.Cardinal.NatCard

theorem uniqueOther {α : Type} (x : α) (two : Nat.card α = 2) : ∃ y, y ≠ x := by
  obtain ⟨y, hy, unique⟩ := (Nat.card_eq_two_iff' x).mp two
  exact ⟨x, hy⟩
