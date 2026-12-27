def withHead {α : Type} (P : α → Prop) (x : α) : Prop := P x

theorem each (P : Nat → Prop) (h : ∀ x : Nat, P x) :
    ∀ x : Nat, withHead P 0 := fun x => h x
