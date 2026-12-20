-- Regression tests for Task 128:
-- 1. Untyped `∃ x, P x`
-- 2. Untyped `∀ i,` followed by typeclass synthesis before `i` is typed
-- 3. Parenthesized ascription `(e : T)` without outer `Prop` coercion interference
-- 4. `abbrev` equality
-- 5. Deeply nested (> 32 AST levels) proposition with implicit-arg application at the leaf

class HasZero (α : Type) where
  z : α

instance : HasZero Nat where
  z := 0

def hz_id (α : Type) [HasZero α] : α := HasZero.z

def wrap {α : Type} (x : α) : α := x

def ex_untyped (P : Nat → Prop) : Prop :=
  ∃ x, P x

def univ_untyped_with_synth (f : Nat → Nat) : Prop :=
  ∀ i, hz_id Nat = 0 → f i = f i

def ascription_in_eq (n : Nat) : Prop :=
  (n : Nat) = 0

abbrev AliasNat := Nat

def abbrev_eq (x : AliasNat) (y : Nat) : Prop :=
  x = y

def deep_nested_prop (P : Prop) : Prop :=
  P → P → P → P → P → P → P → P →
  P → P → P → P → P → P → P → P →
  P → P → P → P → P → P → P → P →
  P → P → P → P → P → P → P → P →
  P → P → P → P → wrap 0 = 0
