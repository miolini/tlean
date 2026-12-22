theorem negApplication (p : Nat → Prop) (n : Nat) (h : ¬ (p n)) : ¬ p n := h
theorem negConj (p q : Prop) (h : ¬ p ∧ q) : (¬ p) ∧ q := h
theorem negEq (a b : Nat) (h : ¬ a = b) : ¬ (a = b) := h
theorem negIff (p q : Prop) (h : ¬ p ↔ q) : (¬ p) ↔ q := h
