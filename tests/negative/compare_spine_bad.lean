def unwrap (P : Nat → Prop) (n : Nat) : Prop := P n

theorem pass (P Q : Nat → Prop) (n m : Nat) (f : P n → Q n)
    (h : unwrap P m) : unwrap Q m := f h
