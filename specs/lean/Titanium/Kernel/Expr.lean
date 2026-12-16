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

/-- Instantiate universe parameters across all `Level` occurrences in `e` (0 axioms). -/
def substLevels (params : List Nat) (args : List Level) : Expr → Expr
  | .bvar idx => .bvar idx
  | .sort u => .sort (Level.subst params args u)
  | .const name ls => .const name (ls.map (Level.subst params args))
  | .app fn arg => .app (substLevels params args fn) (substLevels params args arg)
  | .lam ty body => .lam (substLevels params args ty) (substLevels params args body)
  | .forallE ty body => .forallE (substLevels params args ty) (substLevels params args body)
  | .letE ty val body =>
    .letE (substLevels params args ty) (substLevels params args val) (substLevels params args body)

/-- Return true iff all universe parameters in `ls` are in `allowed` (0 axioms). -/
def listLevelParamsIn (allowed : List Nat) (ls : List Level) : Bool :=
  match ls with
  | [] => true
  | l :: rest => Level.paramsIn allowed l && listLevelParamsIn allowed rest

/-- Return true iff all universe `.param` occurrences in `e` are in `allowed` (0 axioms). -/
def levelParamsIn (allowed : List Nat) (e : Expr) : Bool :=
  match e with
  | .bvar _ => true
  | .sort u => Level.paramsIn allowed u
  | .const _ ls => listLevelParamsIn allowed ls
  | .app fn arg => levelParamsIn allowed fn && levelParamsIn allowed arg
  | .lam ty body => levelParamsIn allowed ty && levelParamsIn allowed body
  | .forallE ty body => levelParamsIn allowed ty && levelParamsIn allowed body
  | .letE ty val body =>
    levelParamsIn allowed ty && levelParamsIn allowed val && levelParamsIn allowed body

/-- Return true iff all `.const name _` occurrences in `e` are listed in `allowed` (0 axioms). -/
def constsIn (allowed : List Nat) (e : Expr) : Bool :=
  match e with
  | .bvar _ => true
  | .sort _ => true
  | .const name _ => Level.natInList name allowed
  | .app fn arg => constsIn allowed fn && constsIn allowed arg
  | .lam ty body => constsIn allowed ty && constsIn allowed body
  | .forallE ty body => constsIn allowed ty && constsIn allowed body
  | .letE ty val body =>
    constsIn allowed ty && constsIn allowed val && constsIn allowed body

end Expr

end Titanium.Kernel
