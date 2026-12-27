theorem useAt {α : Type} {p : α → Prop} {x : α} (h : p x) : p x := h

theorem keepIndex (P : Nat → Prop) (x y : Nat) (h : P x) : P y := useAt h
