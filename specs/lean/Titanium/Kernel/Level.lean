namespace Titanium.Kernel

/-- Universe level expressions in the TitaniumLEAN kernel. -/
inductive Level where
  | zero : Level
  | succ : Level → Level
  | max : Level → Level → Level
  | imax : Level → Level → Level
  | param : Nat → Level
  deriving BEq, DecidableEq, Repr

namespace Level

/-- Semantic evaluation of a universe level under a parameter valuation. -/
def eval (v : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ l => eval v l + 1
  | .max l1 l2 => Nat.max (eval v l1) (eval v l2)
  | .imax l1 l2 =>
    let b := eval v l2
    if b == 0 then 0 else Nat.max (eval v l1) b
  | .param id => v id

/-- Smart constructor for `max` on already-normalized levels. -/
def mkMax (n1 n2 : Level) : Level :=
  match n1, n2 with
  | .zero, r => r
  | l, .zero => l
  | l, r => if l == r then l else .max l r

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
    | _ => .imax n1 n2
  | .param id => .param id

end Level

end Titanium.Kernel
