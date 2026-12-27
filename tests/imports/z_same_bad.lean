import Mathlib.SetTheory.Cardinal.NatCard

theorem uniqueOther {α : Type} (x a b : α) (two : Nat.card α = 2)
    (ha : a ≠ x) (hb : b ≠ x) : a = b := by
  obtain ⟨y, hy, unique⟩ := (Nat.card_eq_two_iff' x).mp two
  exact (unique a ha).trans (unique a ha).symm
