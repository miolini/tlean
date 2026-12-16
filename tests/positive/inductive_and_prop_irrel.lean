-- Positive differential oracle test: False.elim into Type, Or.elim into Prop,
-- proof irrelevance in Prop, and Quot.lift computation.

def false_elim_to_nat (h : False) : Nat :=
  False.elim h

theorem or_elim_to_prop (P Q : Prop) (h : P ∨ Q) : Q ∨ P :=
  Or.elim h (fun hp => Or.inr hp) (fun hq => Or.inl hq)

theorem prop_proof_irrel (P : Prop) (h1 h2 : P) : h1 = h2 :=
  rfl

theorem quot_lift_comp :
    Quot.lift (fun n : Nat => n + 1) (fun _ _ h => congrArg (· + 1) h) (Quot.mk Eq 41) = 42 :=
  rfl
