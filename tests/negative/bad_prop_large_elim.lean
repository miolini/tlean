-- Adversarial negative differential oracle test: eliminating multi-ctor Prop (Or) into Nat MUST be rejected.
theorem badOrElim (h : True ∨ False) : Nat :=
  Or.elim h (fun _ => 1) (fun _ => 0)
