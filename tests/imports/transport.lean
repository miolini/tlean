theorem transport {α : Type} (P : α → Prop) (x y : α) (h : x = y) (hx : P x) : P y := by
  exact h ▸ hx
