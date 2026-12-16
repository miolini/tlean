import Titanium.Kernel.Env

namespace Titanium.Kernel

/-- Kernel metadata for an inductive constructor. -/
structure CtorInfo where
  name : Nat
  indName : Nat
  numParams : Nat
  numFields : Nat
  cidx : Nat
  allFieldsProp : Bool
  type : Expr
  deriving BEq, Repr

/-- Return true iff constant `target` occurs anywhere in `e` (0 axioms). -/
def occursConst (target : Nat) : Expr → Bool
  | .bvar _ => false
  | .sort _ => false
  | .const name _ => name == target
  | .app fn arg => occursConst target fn || occursConst target arg
  | .lam ty body => occursConst target ty || occursConst target body
  | .forallE ty body => occursConst target ty || occursConst target body
  | .letE ty val body =>
    occursConst target ty || occursConst target val || occursConst target body

/-- Check that an expression is a valid inductive application `indName a1 ... an` with no `indName` in args (0 axioms). -/
def isValidIndApp (indName : Nat) : Expr → Bool
  | .const name _ => name == indName
  | .app fn arg => isValidIndApp indName fn && !occursConst indName arg
  | .bvar _ => false
  | .sort _ => false
  | .lam _ _ => false
  | .forallE _ _ => false
  | .letE _ _ _ => false

/-- Check strict positivity of a constructor argument type (no negative occurrence in `dom`, 0 axioms). -/
def isStrictlyPositiveArg (indName : Nat) : Expr → Bool
  | .bvar _ => true
  | .sort _ => true
  | .const _ _ => true
  | .app fn arg =>
    if !occursConst indName fn && !occursConst indName arg then
      true
    else
      isValidIndApp indName (.app fn arg)
  | .lam ty body => !occursConst indName ty && !occursConst indName body
  | .letE ty val body =>
    !occursConst indName ty && !occursConst indName val && !occursConst indName body
  | .forallE dom body => !occursConst indName dom && isStrictlyPositiveArg indName body

/-- Check strict positivity of a constructor type for inductive `indName` (0 axioms). -/
def isStrictlyPositive (indName : Nat) : Expr → Bool
  | .bvar _ => false
  | .sort _ => false
  | .const name _ => name == indName
  | .app fn arg => isValidIndApp indName (.app fn arg)
  | .lam _ _ => false
  | .letE _ _ _ => false
  | .forallE dom body => isStrictlyPositiveArg indName dom && isStrictlyPositive indName body

/-- Large-elimination guard: `Prop` inductives may only eliminate into `Type` when
    0-constructor (`False`) or 1-constructor with all `Prop` fields (`True`/`Eq`/`And`). -/
def allowLargeElim (isPropInd : Bool) (ctors : List CtorInfo) (targetLevel : Level) : Bool :=
  if !isPropInd then
    true
  else if Level.isZero (Level.normalize targetLevel) then
    true
  else
    match ctors with
    | [] => true
    | c :: rest =>
      match rest with
      | [] => c.allFieldsProp
      | _ :: _ => false

/-- Look up the recursor rule matching `ctorName` (0 axioms). -/
def findRecRule (rules : List RecRule) (ctorName : Nat) : Option RecRule :=
  match rules with
  | [] => none
  | r :: rest => if r.ctorName == ctorName then some r else findRecRule rest ctorName

/-- Perform iota-reduction lookup for `recInfo` applied to constructor `majorCtor` (0 axioms). -/
def reduceRec (recInfo : RecInfo) (majorCtor : Nat) : Option Expr :=
  match findRecRule recInfo.rules majorCtor with
  | none => none
  | some rule => some rule.rhs

/-- Quotient computation rule: `Quot.lift f h (Quot.mk r a)` reduces to `f a` (0 axioms). -/
def reduceQuotLift (f a : Expr) : Expr :=
  .app f a

end Titanium.Kernel
