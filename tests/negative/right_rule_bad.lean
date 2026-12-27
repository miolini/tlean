theorem rightRule (Q R : Prop) (h : R ∨ Q ∧ (Q → R)) : R := by
  rcases h with x | ⟨p, f⟩
  · exact f p
  · exact f p
