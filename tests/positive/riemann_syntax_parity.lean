set_option linter.unusedVariables false
open scoped Nat

noncomputable section
variable (n : Nat)

theorem bare_forall_eq : ∀ s : Nat, ∀ t : Nat, s = t -> t = s :=
  fun s t h => show t = s from h.symm

theorem bare_forall_multi : ∀ a b : Nat, a = b -> b = a :=
  fun a b h => h.symm

theorem bare_forall_chain : ∀ P : Prop, ∀ a b : P, a = b -> a = b :=
  fun P a b h => (h.symm).symm

theorem not_exists_elim (h : ¬ ∃ x : Nat, True) : False :=
  h ⟨0, True.intro⟩

theorem not_forall_prop : ¬ ∀ P : Prop, P :=
  fun h => h False

structure Box (α : Type) where
  val : α

def Box.get (b : Box Nat) : Nat := b.1
def unbox (b : Box Nat) : Nat := b.get

end
