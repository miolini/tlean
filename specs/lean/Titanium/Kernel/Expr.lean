import Titanium.Kernel.Level

namespace Titanium.Kernel

/-- Maximum traversal depth of a streamed declaration and its transformations.
    The parser's JSON nesting bound is independent of this expression bound. -/
def streamTermDepth : Nat := 20480

/-- Scope visits both applications of a binary operation. Inference and
    conversion can process an application spine as one step to an argument. -/
def streamScopeDepth : Nat := 40960

/-- A spine walk discharges each sibling at the same child depth. The
    prefix itself consumes one step for every removed application. -/
def spineChildFuel (fuel : Nat) : Nat := fuel - 1

def prefixFuel (fuel removed : Nat) : Nat := fuel - removed

/-- Maximum number of simultaneously active binders. Traversing an application
    need not extend the binder stack. -/
def streamBinderDepth : Nat := 8192

/-- A transformation can finish without inspecting children for an absent term,
    an identity substitution or a subtree certified unchanged by its scope. -/
def transformStop (fuel : Nat) (empty identity unchanged : Bool) : Option Bool :=
  if empty || identity || unchanged then some true
  else if fuel == 0 then some false else none

/-- Kernel literal values (`Nat` and `String` codepoints, constructive 0-axiom `BEq`). -/
inductive Literal where
  | natVal : Nat → Literal
  | strVal : List Nat → Literal
  deriving Repr

/-- Tag 7 carries an unsigned word. Tag 10 carries an interned decimal
    literal. Both are natural numbers. Only the former supports the
    word arithmetic reduction rules. -/
def Literal.natTag (tag : Nat) : Bool := tag == 7 || tag == 10

private def listNatEqb (xs ys : List Nat) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xr =>
    match ys with
    | [] => false
    | y :: yr => x == y && listNatEqb xr yr

def Literal.eqb (a b : Literal) : Bool :=
  match a with
  | .natVal x =>
    match b with
    | .natVal y => x == y
    | .strVal _ => false
  | .strVal x =>
    match b with
    | .strVal y => listNatEqb x y
    | .natVal _ => false

instance : BEq Literal := ⟨Literal.eqb⟩

/-- Core De Bruijn kernel expressions (9 constructors matching Lean 4). -/
inductive Expr where
  | bvar : Nat → Expr
  | sort : Level → Expr
  | const : Nat → List Level → Expr
  | app : Expr → Expr → Expr
  | lam : Expr → Expr → Expr
  | forallE : Expr → Expr → Expr
  | letE : Expr → Expr → Expr → Expr
  | lit : Literal → Expr
  | proj : Nat → Nat → Expr → Expr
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
  | .lit l => .lit l
  | .proj s idx e => .proj s idx (lift amount cutoff e)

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
  | .lit l => .lit l
  | .proj s idx e => .proj s idx (instantiate val depth e)

def spineAt (i : Nat) (xs : List Expr) : Option Expr :=
  match xs with
  | [] => none
  | a :: rest => if Nat.beq i 0 then some a else spineAt (i-1) rest

/-- Argument zero is the rightmost argument in an application spine.
    Local variables stay bound. A variable outside the spine loses
    precisely the number of discharged binders. -/
def lookupArgument (args : List Expr) (depth idx : Nat) : Expr :=
  if idx < depth then .bvar idx
  else match spineAt (idx-depth) args with
    | some arg => lift depth 0 arg
    | none => .bvar (idx - args.length)

/-- A variable has no children to traverse. After the ordinary scope
and fuel checks, resolve it before consulting the compound-term cache. -/
def instantiateLeaf (args : List Expr) (depth : Nat) : Expr → Option Expr
  | .bvar i => some (lookupArgument args depth i)
  | .sort _ | .const _ _ | .app _ _ | .lam _ _ => none
  | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none

/-- Substitute a nonempty or empty argument spine in one traversal. -/
def instantiateMany (args : List Expr) (depth : Nat) : Expr → Expr
  | .bvar i => lookupArgument args depth i
  | .sort u => .sort u
  | .const name ls => .const name ls
  | .app f a => .app (instantiateMany args depth f) (instantiateMany args depth a)
  | .lam t b => .lam (instantiateMany args depth t) (instantiateMany args (depth+1) b)
  | .forallE t b => .forallE (instantiateMany args depth t) (instantiateMany args (depth+1) b)
  | .letE t v b =>
    .letE (instantiateMany args depth t) (instantiateMany args depth v) (instantiateMany args (depth+1) b)
  | .lit l => .lit l
  | .proj s i e => .proj s i (instantiateMany args depth e)

/-- The slow specification performs one ordinary substitution per
    argument, starting with the leftmost argument. -/
def instantiateSerial (args : List Expr) (depth : Nat) (e : Expr) : Expr :=
  match args with
  | [] => e
  | arg :: rest => instantiate arg depth (instantiateSerial rest (depth+1) e)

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
  | .lit _ => false
  | .proj _ _ e => hasLooseBVar target e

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
  | .lit l => .lit l
  | .proj s idx e => .proj s idx (substLevels params args e)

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
  | .lit _ => true
  | .proj _ _ e => levelParamsIn allowed e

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
  | .lit _ => true
  | .proj s _ e => Level.natInList s allowed && constsIn allowed e

/-- Code 0 means the scope bound is unknown. A positive code c bounds every
    loose index strictly below c - 1. The bound fits 32 bits. -/
def scopeJoin (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else if a < b then b else a

/-- Passing under a binder removes one required context entry. -/
def scopeBind (code : Nat) : Nat :=
  if 1 < code then code - 1 else code

def scopeCode : Expr → Nat
  | .bvar i => if i < 4294967294 then i + 2 else 0
  | .sort _ | .const _ _ | .lit _ => 1
  | .app f x => scopeJoin f.scopeCode x.scopeCode
  | .lam ty body | .forallE ty body => scopeJoin ty.scopeCode (scopeBind body.scopeCode)
  | .letE ty val body =>
    scopeJoin (scopeJoin ty.scopeCode val.scopeCode) (scopeBind body.scopeCode)
  | .proj _ _ e => e.scopeCode

/-- A live arena entry uses one word for the live bit, the certificate
    on constant identifiers and the bound on loose variables. Unallocated
    words contain zero. Copying a retained expression copies the word. -/
def entrySummary (scope : Nat) (below : Bool) : Nat :=
  4 * scope + (if below then 2 else 0) + 1

/-- Application nodes have exactly two expression children. Each child
    contributes its scope bound and constant certificate. -/
def appSummary (left right : Nat) (leftBelow rightBelow : Bool) : Nat :=
  entrySummary (scopeJoin left right) (leftBelow && rightBelow)

/-- All constant identifiers inside the term are strictly below a
    given bound. Projection metadata must respect the bound as well. -/
def constsBelow (cap : Nat) : Expr → Bool
  | .bvar _ | .sort _ | .lit _ => true
  | .const n _ => decide (n < cap)
  | .app a b | .lam a b | .forallE a b => a.constsBelow cap && b.constsBelow cap
  | .letE a b c => a.constsBelow cap && b.constsBelow cap && c.constsBelow cap
  | .proj n _ e => decide (n < cap) && e.constsBelow cap

end Expr

/-- Universe substitutions may reuse a previously built list cell only if
    it is live and both payload words agree. Slot zero is the empty list. -/
def levelCellHit (id limit capacity level tail oldLevel oldTail : Nat) : Bool :=
  ((decide (0 < id) && decide (id < limit)) && decide (id < capacity)) &&
    ((oldLevel == level) && (oldTail == tail))

/-- Interpret a bounded prefix of the immutable level list. -/
def levelPrefix (mem : Nat → Nat × Nat) (fuel address : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | n + 1 =>
    if address == 0 then []
    else (mem address).1 :: levelPrefix mem n (mem address).2
termination_by structural fuel

/-- A closed-type memo entry uses one word. Keys are expression slots.
    After a release, older generations and untagged forwarding addresses
    cannot serve as inferred types. At saturation the memo stays disabled. -/
def typeMemoBase : Nat := 4294967296

def typeMemoAdvance (generation : Nat) : Nat :=
  if generation < typeMemoBase then generation + 1 else typeMemoBase

def typeMemoEncode (generation typeId : Nat) : Nat :=
  generation * typeMemoBase + typeId

def typeMemoRead (generation limit word : Nat) : Option Nat :=
  let id := word % typeMemoBase
  if generation < typeMemoBase ∧ word / typeMemoBase = generation ∧ 0 < id ∧ id < limit
  then some id else none

/-- Each transformation cache owns consecutive rows. A field address
    is the sum of its offset in row zero and the scaled slot number. -/
def memoRow (base width slot field : Nat) : Nat :=
  base + slot * width + field

def transformWords : Nat := 5
def resultWords : Nat := 3

end Titanium.Kernel
