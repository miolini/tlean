def unwrap (P : Nat → Prop) (n : Nat) : Prop := P n

theorem pass (P Q : Nat → Prop) (n : Nat) (f : P n → Q n)
    (h : unwrap P n) : unwrap Q n := f h
