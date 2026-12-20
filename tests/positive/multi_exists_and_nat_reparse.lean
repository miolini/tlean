-- Regression tests for Task 129:
-- 1. Multi-binder `∃ x y : Nat, ...`
-- 2. Multi-binder `∃ (n : Nat) (f : Nat → Nat), ...`

def multi_ex_shared (P : Nat → Nat → Prop) : Prop :=
  ∃ x y : Nat, P x y

def multi_ex_paren (Q : Nat → (Nat → Nat) → Prop) : Prop :=
  ∃ (n : Nat) (f : Nat → Nat), Q n f
