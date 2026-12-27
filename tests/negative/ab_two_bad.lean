theorem localRule (a b : Nat) (h : ∃ f : Nat → Nat → Nat, ∀ k j, f k j = j)
    (p : ∀ g : Nat → Nat → Nat, g a b = b) : a = b := by
  obtain ⟨f, hf⟩ := h
  have e : f a b = b := p f
  rw [hf] at e
  exact e
