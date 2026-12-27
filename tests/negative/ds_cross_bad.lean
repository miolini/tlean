theorem product (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨a,b⟩ := h
  exact ⟨a,b⟩
