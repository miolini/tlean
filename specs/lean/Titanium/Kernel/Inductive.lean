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

/-- A dependent witness carries an index and positive evidence at
    that index. Its entire constructor telescope must be checked
    before its predicate argument can have traversal mode five. -/
def witnessSignature (u : Level) : Expr :=
  .forallE (.sort u) (.forallE (.forallE (.bvar 0) (.sort .zero)) (.sort .zero))

def witnessIntroduction (owner : Nat) (u : Level) : Expr :=
  .forallE (.sort u) (.forallE (.forallE (.bvar 0) (.sort .zero))
    (.forallE (.bvar 1) (.forallE (.app (.bvar 1) (.bvar 0))
      (.app (.app (.const owner [u]) (.bvar 3)) (.bvar 2)))))

def witnessFieldMode (indexed : Bool) (kind certificate : Nat) : Nat :=
  if indexed && kind == 3 && certificate == 2 then 5 else 1

def positiveWitness (indName : Nat) : Expr → Bool
  | .lam dom body => !occursConst indName dom && isStrictlyPositiveArg indName body
  | .bvar _ => false
  | .sort _ => false
  | .const _ _ => false
  | .app _ _ => false
  | .forallE _ _ => false
  | .letE _ _ _ => false
  | .lit _ => false
  | .proj _ _ _ => false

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
  | 5 => positiveWitness indName e
  | _ => false

/-- Each root fixes both the owner and the active mutual group. The
    saturated visit id disables reuse. -/
def freshOccurrenceVisit (last : Nat) : Nat :=
  if Nat.blt last 4294967296 then last+1 else last

/-- A recorded absence of recursive constants belongs to the negative
    traversal only. A hit requires the exact node and depth budget. -/
def occurrenceReusable (visit saved mode node old fuel budget : Nat) : Bool :=
  visit != 0 && Nat.blt visit 4294967296 && mode == 1 &&
    visit == saved && node == old && fuel == budget

/-- Only the whole domain of a field can expose a recursive result by
    reduction. A failed check of a binder domain, an application argument
    or a constructor result stays failed. -/
def fieldRetry (mode : Nat) (direct changed : Bool) : Bool :=
  mode == 2 && !direct && changed

def positiveAfterHead (name mode : Nat) (direct changed : Bool) (head : Expr) : Bool :=
  direct || (fieldRetry mode direct changed && isStrictlyPositiveArg name head)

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

/-- During a grouped check, the group token belongs only to the
    provisional type headers of this block. -/
def pendingInductive (active group kind actual expected : Nat) : Bool :=
  active != 0 && active == group && kind == 6 && actual == expected

def inPositiveFamily (current group kind : Nat) : Bool :=
  current != 0 && current == group && (kind == 3 || kind == 6)

/-- Only the argument of a certified positive unary constructor in
    field position can contain a nested member of the current group. -/
def nestedFieldMode (active mode : Nat) (certified : Bool) : Nat :=
  if active != 0 && mode == 2 && certified then 2 else 1

def unaryParameterIndex (depth : Nat) : Expr → Bool
  | .bvar i => i == depth
  | .sort _ => false
  | .const _ _ => false
  | .app _ _ => false
  | .lam _ _ => false
  | .forallE _ _ => false
  | .letE _ _ _ => false
  | .lit _ => false
  | .proj _ _ _ => false

/-- A unary first-order family can store the parameter itself or
    another member of the block applied to that same parameter. No
    other expression, including a function domain, has this permission. -/
def unaryParameterField (member : Nat → Bool) (depth : Nat) (field : Expr) : Bool :=
  match field with
  | .bvar i => i == depth
  | .app fn arg =>
    match fn with
    | .const head us => us.isEmpty && member head && unaryParameterIndex depth arg
    | .bvar _ => false
    | .sort _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .sort _ => false
  | .const _ _ => false
  | .lam _ _ => false
  | .forallE _ _ => false
  | .letE _ _ _ => false
  | .lit _ => false
  | .proj _ _ _ => false

/-- The constructor result must preserve its single parameter. -/
def unaryParameterBody (member : Nat → Bool) (owner depth : Nat) : Expr → Bool
  | .forallE field body =>
    unaryParameterField member depth field && unaryParameterBody member owner (depth+1) body
  | .app fn arg => unaryParameterField (fun id => id == owner) depth (.app fn arg)
  | .bvar _ => false
  | .sort _ => false
  | .const _ _ => false
  | .lam _ _ => false
  | .letE _ _ _ => false
  | .lit _ => false
  | .proj _ _ _ => false

/-- A universe-polymorphic sum of copies of a parameter may have
    any number of constructors. Each constructor stores only the
    parameter itself. Every field increases its de Bruijn index. -/
def uniformParameterFields (head : Expr) (depth : Nat) : Nat → Expr
  | 0 => .app head (.bvar depth)
  | n+1 => .forallE (.bvar depth) (uniformParameterFields head (depth+1) n)

def uniformParameterCtor (owner : Nat) (u : Level) (fields : Nat) : Expr :=
  .forallE (.sort (.succ u)) (uniformParameterFields (.const owner [u]) 0 fields)

/-- Every member of a mutual block must meet the restriction before
    any member can be used to justify nested positivity. -/
def unaryBlock (ok : Nat → Bool) (owners : List Nat) : Bool := owners.all ok

/-- The major of an auxiliary recursor can have its own number of
    parameters. Zero means use the ordinary recursor prefix. -/
def majorParamCount (recParams stored : Nat) : Nat :=
  if stored == 0 then recParams else stored - 1

/-- A group with k nested families and n direct families has n+k
    motives. The minor premises enumerate the constructors in order. -/
def groupShape (direct nested motives minors : Nat) (fields : List Nat) : Bool :=
  direct != 0 && direct + nested == motives && fields.length == motives &&
    fields.sum == minors

def groupMinor (minorCount offset fields : Nat) : Nat :=
  fields + (minorCount - (offset+1))

def groupMotive (motives minors position fields : Nat) : Nat :=
  fields + (motives + minors - (position+1))

def groupReady (seen expected : Nat) (checkedTypes checkedRules : Bool) : Bool :=
  expected != 0 && seen == expected && checkedTypes && checkedRules

/-- An ordinary recursor uses the owner's rec component. -/
def primaryRecursor (owner parent : Nat) (recComponent : Bool) : Bool :=
  owner == parent && recComponent

/-- Account for local arguments of a function field. -/
def ruleMajorIndex (field locals : Nat) : Nat := field + locals

/-- Under the local binders of a recursive function field, the major
    must still be a field, in the remaining declaration order. -/
def recursiveFieldAt (major locals fields lower : Nat) : Bool :=
  Nat.ble locals major && Nat.blt (major - locals) fields &&
    Nat.ble lower (major - locals)

def recursiveFieldCall (indexOK ownerOK sharedOK localArgsOK domainsOK : Bool) : Bool :=
  indexOK && ownerOK && sharedOK && localArgsOK && domainsOK

def ruleMinorIndex (ordinal minors fields : Nat) : Nat :=
  groupMinor minors ordinal fields

def validRuleSpine (ordinal minors fields minor : Nat)
    (prefixOK fieldArgsOK recursiveArgsOK : Bool) : Bool :=
  Nat.blt ordinal minors && minor == ruleMinorIndex ordinal minors fields &&
    prefixOK && fieldArgsOK && recursiveArgsOK

/-- A recursive hypothesis on the j-th field uses the field type under
    the remaining fields. The motive and minors sit before all fields. -/
def ruleDomain (domain : Expr) (earlier minors : Nat) : Expr :=
  Expr.lift (minors + 1) earlier domain

/-- The possible equality eliminator has a single fieldless constructor
    and a result universe which is identically zero. -/
def eligibleK (prop : Bool) (ctors fields : Nat) : Bool :=
  prop && ctors == 1 && fields == 0

def eligibleProjections (imp : Bool) (ctors indices : Nat) : Bool :=
  !imp && ctors == 1 && indices == 0

def eligibleLarge (imp positive eta k : Bool) (ctors : Nat) : Bool :=
  !imp && (positive || ctors == 0 || (ctors == 1 && (eta || k)))

def featuresOK (prop positive imp k proj eta large recursive : Bool)
    (ctors fields indices : Nat) : Bool :=
  (!imp || prop) && (!k || eligibleK prop ctors fields) &&
    (!proj || eligibleProjections imp ctors indices) &&
    (!eta || (proj && !recursive)) && (!large || eligibleLarge imp positive eta k ctors)

def effectiveEta (stream structureFlag certified : Bool) : Bool :=
  structureFlag && (!stream || certified)

def expectedMotiveSort (large : Bool) (u : Level) : Expr :=
  .sort (if large then u else .zero)

/-- Only format 3.2 enables the extended conversion rule. Field bounds
    may prove an inequality independent of the conversion rules. -/
def conversionDepth (stream modern : Bool) (limit : Nat) : Nat :=
  if stream && modern then limit else 0

/-- Check every non-parameter field in its open local context. -/
def fieldUniverseOK (impredicative : Bool) (field result : Level) : Bool :=
  impredicative || Level.casesLE Level.guardBudget field.normalize result.normalize

/-- Older exports can eliminate a predicate into data when every
    non-proof field is a direct argument in the constructor result. -/
def exposesField (legacyLarge isProof directIndex : Bool) : Bool :=
  !legacyLarge || isProof || directIndex

def constructorParamIndex (fields params ordinal : Nat) : Nat :=
  fields + (params - (ordinal + 1))

end Titanium.Kernel
