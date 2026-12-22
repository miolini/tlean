theorem useId (p q : Prop) : (p → p) ∧ (q → q) := by
  refine ⟨fun h => ?_, fun k => ?_⟩
  · exact h
  · exact k
theorem localHave (p : Prop) (h : p) : p := by
  have := h
  exact this
