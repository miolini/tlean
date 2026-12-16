namespace Titanium.Kernel

/-- Universe level expressions in the TitaniumLEAN kernel. -/
inductive Level where
  | zero : Level
  | succ : Level → Level
  | max : Level → Level → Level
  | imax : Level → Level → Level
  | param : Nat → Level
  deriving Repr

namespace Level

/-- Structural boolean equality on `Level` (purely constructive). -/
def eqb (a b : Level) : Bool :=
  match a with
  | .zero =>
    match b with
    | .zero => true
    | .succ _ => false
    | .max _ _ => false
    | .imax _ _ => false
    | .param _ => false
  | .succ a1 =>
    match b with
    | .zero => false
    | .succ b1 => eqb a1 b1
    | .max _ _ => false
    | .imax _ _ => false
    | .param _ => false
  | .max a1 a2 =>
    match b with
    | .zero => false
    | .succ _ => false
    | .max b1 b2 => eqb a1 b1 && eqb a2 b2
    | .imax _ _ => false
    | .param _ => false
  | .imax a1 a2 =>
    match b with
    | .zero => false
    | .succ _ => false
    | .max _ _ => false
    | .imax b1 b2 => eqb a1 b1 && eqb a2 b2
    | .param _ => false
  | .param a1 =>
    match b with
    | .zero => false
    | .succ _ => false
    | .max _ _ => false
    | .imax _ _ => false
    | .param b1 => a1 == b1

instance : BEq Level where
  beq := eqb

/-- Semantic evaluation of a universe level under a parameter valuation. -/
def eval (v : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ l => eval v l + 1
  | .max l1 l2 => Nat.max (eval v l1) (eval v l2)
  | .imax l1 l2 =>
    let b := eval v l2
    if b == 0 then 0 else Nat.max (eval v l1) b
  | .param id => v id

/-- Return true iff the level is `.zero`. -/
def isZero : Level → Bool
  | .zero => true
  | .succ _ => false
  | .max _ _ => false
  | .imax _ _ => false
  | .param _ => false

/-- Smart constructor for `max` on already-normalized levels. -/
def mkMax (n1 n2 : Level) : Level :=
  if n1.isZero then n2
  else if n2.isZero then n1
  else if eqb n1 n2 then n1
  else .max n1 n2

/-- Constructive normalizer preserving semantic universe level valuation. -/
def normalize : Level → Level
  | .zero => .zero
  | .succ l => .succ (normalize l)
  | .max l1 l2 => mkMax (normalize l1) (normalize l2)
  | .imax l1 l2 =>
    let n1 := normalize l1
    let n2 := normalize l2
    match n2 with
    | .zero => .zero
    | .succ _ => mkMax n1 n2
    | .max _ _ => .imax n1 n2
    | .imax _ _ => .imax n1 n2
    | .param _ => .imax n1 n2
  | .param id => .param id

end Level

end Titanium.Kernel
