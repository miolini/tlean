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
  | .lit _ => false
  | .proj s _ e => s == target || occursConst target e

/-- Check that an expression is a valid inductive application `indName a1 ... an` with no `indName` in args (0 axioms). -/
def isValidIndApp (indName : Nat) : Expr → Bool
  | .const name _ => name == indName
  | .app fn arg => isValidIndApp indName fn && !occursConst indName arg
  | .bvar _ => false
  | .sort _ => false
  | .lam _ _ => false
  | .forallE _ _ => false
  | .letE _ _ _ => false
  | .lit _ => false
  | .proj _ _ _ => false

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
  | .lit _ => true
  | .proj s _ e => s != indName && !occursConst indName e
  | .forallE dom body => !occursConst indName dom && isStrictlyPositiveArg indName body

/-- Check strict positivity of a constructor type for inductive `indName` (0 axioms). -/
def isStrictlyPositive (indName : Nat) : Expr → Bool
  | .bvar _ => false
  | .sort _ => false
  | .const name _ => name == indName
  | .app fn arg => isValidIndApp indName (.app fn arg)
  | .lam _ _ => false
  | .letE _ _ _ => false
  | .lit _ => false
  | .proj _ _ _ => false
  | .forallE dom body => isStrictlyPositiveArg indName dom && isStrictlyPositive indName body

/-- Traversal contexts for the positivity lowering. Only the head of a
    constructor result must be the inductive constant. The head of a
    field application may also be independent of the inductive. -/
def positiveAt (indName mode : Nat) (e : Expr) : Bool :=
  match mode with
  | 0 => isStrictlyPositive indName e
  | 1 => !occursConst indName e
  | 2 => isStrictlyPositiveArg indName e
  | 3 => isValidIndApp indName e
  | 4 => !occursConst indName e || isValidIndApp indName e
  | _ => false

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

/-- Check that every constructor belongs to `indName` and satisfies strict positivity (0 axioms). -/
def allCtorsValid (indName : Nat) (ctors : List CtorInfo) : Bool :=
  match ctors with
  | [] => true
  | c :: rest =>
    c.indName == indName && isStrictlyPositive indName c.type && allCtorsValid indName rest

/-- Validate and register an inductive declaration and its recursor in `env` (0 axioms). -/
def addInductive (env : Env) (indDecl : Decl) (ctors : List CtorInfo)
    (recInfo : RecInfo) (targetLevel : Level) : Except String Env :=
  if !allCtorsValid indDecl.name ctors then
    .error "non-strictly-positive constructor"
  else if recInfo.indName != indDecl.name then
    .error "recursor inductive mismatch"
  else if recInfo.canLargeElim && !allowLargeElim recInfo.isPropInd ctors targetLevel then
    .error "illegal large elimination from Prop"
  else
    match env.addDecl indDecl with
    | .error msg => .error msg
    | .ok env' => env'.addRecChecked recInfo

end Titanium.Kernel
