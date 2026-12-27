theorem localUniversal (n m : Nat)
    (h : ∃ f : Nat → Nat, (∀ x : Nat, f x = x) ∧ f n = m) : n = m := by
  obtain ⟨f, hf, g⟩ := h
  rw [hf] at g
  exact g
