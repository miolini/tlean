theorem tac_have (P : Prop) (h : P) : P := by
  have q : P := h; exact q

def tac_let (n : Nat) : Nat := by
  let m : Nat := n; exact m

theorem tac_ctor_and (A B : Prop) (a : A) (b : B) : A /\ B := by
  constructor; exact a; exact b

theorem tac_left (A B : Prop) (a : A) : A \/ B := by
  left
  exact a

theorem tac_right (A B : Prop) (b : B) : A \/ B := by
  right
  exact b

theorem tac_exists (P : Nat -> Prop) (h : P 0) : ∃ x : Nat, P x := by
  exists 0

theorem tac_refine (A B : Prop) (a : A) (b : B) : A /\ B := by
  refine @And.intro A B ?_ b; exact a

theorem tac_trivial : True := by
  trivial

theorem tac_contra (P Q : Prop) (hp : P) (hn : ¬ P) : Q := by
  contradiction

theorem tac_cases_and (A B C : Prop) (h : A /\ B) (f : A -> B -> C) : C := by
  cases h with
  | intro a b => exact f a b

theorem tac_cases_or (A B C : Prop) (h : A \/ B) (f : A -> C) (g : B -> C) : C := by
  cases h with
  | inl a => exact f a
  | inr b => exact g b

def tac_cases_bool (b : Bool) : Bool := by
  cases b with
  | false => exact true
  | true => exact false

theorem tac_rw_fwd (a b : Nat) (h : a = b) (P : Nat -> Prop) (hp : P b) : P a := by
  rw [h]
  exact hp

theorem tac_rw_rev (a b : Nat) (h : a = b) (P : Nat -> Prop) (hp : P a) : P b := by
  rw [← h]
  exact hp

theorem tac_simp_eq (a b : Nat) (h : a = b) : a = b := by
  simp [h]

theorem tac_simp_cont (a b : Nat) (h : a = b) (P : Nat -> Prop) (hp : P b) : P a := by
  simp [h]
  exact hp

theorem tac_multi_intro (A B : Prop) : A -> B -> A := by
  intro a b
  exact a
