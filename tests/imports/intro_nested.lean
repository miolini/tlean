import Mathlib.Data.Set.Insert

theorem unpack (p q r : Prop) : p ∧ q ∧ r → r := by
  rintro ⟨_, _, h⟩
  exact h
