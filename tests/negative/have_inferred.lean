theorem localHave (p q : Prop) (h : p) : q := by
  have := h
  exact this
