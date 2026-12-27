import Mathlib.Data.Set.Insert

theorem project (x : Nat × Nat) :
    (∃ n : Nat, True ∧ (n, 0) = x) → x.2 = 0 := by
  rintro ⟨n, _, rfl⟩
  rfl
