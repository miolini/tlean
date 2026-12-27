theorem atLocal {α : Type} {P : α → Prop} {i : α} (h : P i) : P i := h

theorem nestedLocal (P : Nat → Prop) (h : ∀ y : Nat, P y) :
    ∀ x : Nat, P x := fun x => atLocal (h x)
