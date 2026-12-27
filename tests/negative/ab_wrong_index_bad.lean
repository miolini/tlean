theorem localRule (a b : Nat) (h : ∃ f : Nat → Nat, ∀ k, f k = k)
    (p : ∀ g : Nat → Nat, g b = b) : a = b := by
  obtain ⟨f, hf⟩ := h
  have e : f b = b := p f
  rw [hf] at e
  exact e
