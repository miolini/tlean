namespace Demo

section Helpers

private def helper (x : Nat) : Nat := x

protected def protId (x : Nat) : Nat := x

end Helpers

end Demo

open Demo

def boolTrue : Bool := true

def boolFalse : Bool := false

theorem if_true_eq : (if true then 1 else 2) = 1 := by rfl

theorem if_false_eq : (if false then 1 else 2) = 2 := by rfl

theorem tac_id (P : Prop) : P -> P := by
  intro h
  assumption

theorem tac_apply (P Q : Prop) (f : P -> Q) (h : P) : Q := by
  apply f
  exact h
