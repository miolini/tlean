import Titanium.Kernel.Level

namespace Titanium.Kernel

/-- Core De Bruijn kernel expressions. -/
inductive Expr where
  | bvar : Nat → Expr
  | sort : Level → Expr
  | const : Nat → List Level → Expr
  | app : Expr → Expr → Expr
  | lam : Expr → Expr → Expr
  | forallE : Expr → Expr → Expr
  | letE : Expr → Expr → Expr → Expr
  deriving BEq, Repr

namespace Expr

/-- Shift loose De Bruijn indices >= `cutoff` by `amount`. -/
def lift (amount cutoff : Nat) : Expr → Expr
  | .bvar idx => if idx < cutoff then .bvar idx else .bvar (idx + amount)
  | .sort u => .sort u
  | .const name ls => .const name ls
  | .app fn arg => .app (lift amount cutoff fn) (lift amount cutoff arg)
  | .lam ty body => .lam (lift amount cutoff ty) (lift amount (cutoff + 1) body)
  | .forallE ty body => .forallE (lift amount cutoff ty) (lift amount (cutoff + 1) body)
  | .letE ty val body =>
    .letE (lift amount cutoff ty) (lift amount cutoff val) (lift amount (cutoff + 1) body)

/-- Substitute `val` for loose De Bruijn variable `depth`. -/
def instantiate (val : Expr) (depth : Nat) : Expr → Expr
  | .bvar idx =>
    if idx < depth then .bvar idx
    else if idx == depth then lift depth 0 val
    else .bvar (idx - 1)
  | .sort u => .sort u
  | .const name ls => .const name ls
  | .app fn arg => .app (instantiate val depth fn) (instantiate val depth arg)
  | .lam ty body => .lam (instantiate val depth ty) (instantiate val (depth + 1) body)
  | .forallE ty body => .forallE (instantiate val depth ty) (instantiate val (depth + 1) body)
  | .letE ty v body =>
    .letE (instantiate val depth ty) (instantiate val depth v) (instantiate val (depth + 1) body)

/-- Check whether `target` occurs as a loose bound variable. -/
def hasLooseBVar (target : Nat) : Expr → Bool
  | .bvar idx => idx == target
  | .sort _ => false
  | .const _ _ => false
  | .app fn arg => hasLooseBVar target fn || hasLooseBVar target arg
  | .lam ty body => hasLooseBVar target ty || hasLooseBVar (target + 1) body
  | .forallE ty body => hasLooseBVar target ty || hasLooseBVar (target + 1) body
  | .letE ty val body =>
    hasLooseBVar target ty || hasLooseBVar target val || hasLooseBVar (target + 1) body

end Expr

end Titanium.Kernel
