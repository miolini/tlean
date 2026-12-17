-- Positive differential test for Unicode math tokens and extended Lean 4 surface syntax.
set_option pp.all true

abbrev MyNat := Nat

noncomputable def doubleFun : Nat → Nat := λ x ↦ x + x

theorem unicode_forall_eq : ∀ (x : Nat), x = x :=
  λ _ ↦ rfl

theorem unicode_and_proj (α β : Prop) (h : α ∧ β) : α :=
  h.1

theorem unicode_and_ctor (α β : Prop) (a : α) (b : β) : α ∧ β :=
  ⟨a, b⟩

def unicode_prod_proj (α β : Type) (p : α × β) : β :=
  p.2

def unicode_prod_ctor (α β : Type) (a : α) (b : β) : α × β :=
  ⟨a, b⟩

theorem unicode_exists_intro : ∃ (x : Nat), x = 0 :=
  ⟨0, rfl⟩

theorem unicode_not_iff (p q : Prop) : ¬p ∨ q → (p ↔ q) → (p ↔ q) :=
  λ _ hiff ↦ hiff

open Nat in
def nat_arith_ops (a b : Nat) : Nat :=
  (a + b - b) * 2 / 2

def nat_cmp_props (a b : Nat) : Prop :=
  (a < b ∧ b > a) ∨ (a ≤ b ∧ b ≥ a) ∨ (a ≠ b)
