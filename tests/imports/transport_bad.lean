theorem transport {α : Type} (P : α → Prop) (x y z : α) (h : x = y) (hx : P x) : P z := by
  exact h ▸ hx
