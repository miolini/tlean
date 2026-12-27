theorem inferIdx {α : Type} {P : α → Prop} {i : α} (h : P i) : P i := h

theorem twoSteps (n : Nat) (P Q : Nat → Prop) (h : P n) (f : P n → Q n) :
    Q n := inferIdx (f (inferIdx h))
