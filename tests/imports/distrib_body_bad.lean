import Mathlib.Data.Set.Insert

theorem choose (p : Nat → Prop) (a b c : Nat) (h : a = b ∨ a = c)
    (hb : p b) (hc : p c) : p a := by
  rcases h with he | he <;> rw [he]
  · exact hc
  · exact hc
