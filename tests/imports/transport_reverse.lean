theorem transportBack {α : Type} (P : α → Prop) (x y : α) (h : x = y) (hy : P y) : P x := by
  exact h ▸ hy
