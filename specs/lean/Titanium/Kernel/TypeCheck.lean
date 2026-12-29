import Titanium.Kernel.Reduce

namespace Titanium.Kernel

/-- Read a projection receiver's argument spine, in reverse order,
    into the scratch row used by parameter substitution. An unread
    application cannot match the required constant head. -/
def projectionParamCapacity : Nat := 16384

def projectionParamStep (tag count : Nat) : Bool :=
  tag == 3 && Nat.blt count projectionParamCapacity

def projectionParamRead (remaining : Nat) : Option Nat :=
  if remaining == 0 then none else some (remaining - 1)

/-- Look up a bound variable's type in the local context. -/
def ctxGet (ctx : List Expr) (idx : Nat) : Option Expr :=
  match ctx with
  | [] => none
  | ty :: rest =>
    match idx with
    | 0 => some ty
    | n + 1 => ctxGet rest n

/-- Reduce an expression to WHNF and ensure it is a `Sort u`. -/
def ensureSort (fuel : Nat) (env : Env) (e : Expr) : Except String Level :=
  match whnf fuel env e with
  | .sort u => .ok u
  | .bvar _ => .error "expected sort"
  | .const _ _ => .error "expected sort"
  | .app _ _ => .error "expected sort"
  | .lam _ _ => .error "expected sort"
  | .forallE _ _ => .error "expected sort"
  | .letE _ _ _ => .error "expected sort"
  | .lit _ => .error "expected sort"
  | .proj _ _ _ => .error "expected sort"

/-- Return true iff `e` is a `Sort` or `ForallE`, which never inhabits a `Prop` (0 axioms). -/
def isSortOrForall (e : Expr) : Bool :=
  match e with
  | .sort _ => true
  | .forallE _ _ => true
  | .bvar _ => false
  | .const _ _ => false
  | .app _ _ => false
  | .lam _ _ => false
  | .letE _ _ _ => false
  | .lit _ => false
  | .proj _ _ _ => false

private def instantiateBinderList (vals : List Expr) (e : Expr) : Expr :=
  match vals with
  | [] => e
  | v :: rest => instantiateBinderList rest (Expr.instantiate v rest.length e)

private def mkProjPrefix (sName : Nat) (target : Expr) (i n : Nat) : List Expr :=
  match n with
  | 0 => []
  | n' + 1 => .proj sName i target :: mkProjPrefix sName target (i + 1) n'

private def structFieldsMatch (defEqFn : Expr → Expr → Bool) (sName : Nat)
    (other : Expr) (fieldArgs : List Expr) (idx : Nat) : Bool :=
  match fieldArgs with
  | [] => true
  | f :: rest =>
    defEqFn (.proj sName idx other) f && structFieldsMatch defEqFn sName other rest (idx + 1)

/-- A fully applied, non-recursive structure without fields has a
    unique constructor application at each choice of its parameters. -/
def emptyStructure (env : Env) (type : Expr) : Bool :=
  let (head, args) := getAppFnArgs type
  match head with
  | .const name _ =>
    match env.findStruct name with
    | some info => !info.isPropStruct && info.fieldTypes.isEmpty && args.length == info.numParams
    | none => false
  | .bvar _ => false
  | .sort _ => false
  | .app _ _ => false
  | .lam _ _ => false
  | .forallE _ _ => false
  | .letE _ _ _ => false
  | .lit _ => false
  | .proj _ _ _ => false

def uniqueInhabitant (isProof isEmptyStructure sameType : Bool) : Bool :=
  (isProof || isEmptyStructure) && sameType

/-- Distinct heads of definitions, including opaque declarations, can
    carry proofs. Only a pair with two bodies may try unfolding. The
    result codes for the unfolding search are preserved verbatim. -/
def proofHeadResult (evidence : Bool) (left right search : Nat) : Nat :=
  if evidence then 1
  else if left == 0 || right == 0 then 0 else search

/-- Try proof irrelevance on two already well-typed applications before
trying to expose their bodies. A miss leaves the
ordinary conversion path available. -/
def earlyProofPair (recover : Expr → Option Expr) (isProp : Expr → Bool)
    (same : Expr → Expr → Bool) (x y : Expr) : Bool :=
  match recover x with
  | none => false
  | some a =>
    if isProp a then
      match recover y with
      | none => false
      | some b => isProp b && uniqueInhabitant true false (same a b)
    else false

/-- A single inductive header can end in a transparent family alias.
    Expose only the outer binders and the final sort. -/
def inductiveViewSteps : Nat := 513

def exposedInductiveStep (visit : Expr → Option Expr) : Expr → Option Expr
  | .sort u => some (.sort u)
  | .forallE dom body => (visit body).map (.forallE dom)
  | .bvar _ => none
  | .const _ _ => none
  | .app _ _ => none
  | .lam _ _ => none
  | .letE _ _ _ => none
  | .lit _ => none
  | .proj _ _ _ => none

def exposeInductive (reduce : Expr → Expr) : Nat → Expr → Option Expr
  | 0, _ => none
  | fuel+1, e => exposedInductiveStep (exposeInductive reduce fuel) (reduce e)

def explicitInductive : Expr → Bool
  | .sort _ => true
  | .forallE _ body => explicitInductive body
  | .bvar _ => false
  | .const _ _ => false
  | .app _ _ => false
  | .lam _ _ => false
  | .letE _ _ _ => false
  | .lit _ => false
  | .proj _ _ _ => false

def inductiveArity : Expr → Nat
  | .forallE _ body => inductiveArity body + 1
  | .bvar _ => 0
  | .const _ _ => 0
  | .app _ _ => 0
  | .lam _ _ => 0
  | .letE _ _ _ => 0
  | .lit _ => 0
  | .proj _ _ _ => 0
  | .sort _ => 0

/-- The normal kernel header check must first establish that the
    original type has a sort. Validate the expanded type separately. -/
def checkedInductiveView (hasSort : Expr → Bool) (same : Expr → Expr → Bool)
    (original : Expr) (expanded : Option Expr) : Option Expr :=
  match expanded with
  | none => none
  | some e => if hasSort e && same original e then some e else none

def useInductiveView (stream group : Bool) (original : Expr) : Bool :=
  stream && !group && !explicitInductive original

/-- A common constructor of a proposition can hide very different
    witnesses. The owner flag only schedules the ordinary proof test. -/
def proofConstructorCandidate (sameHead validOwner : Bool) (kind prop : Nat) : Bool :=
  sameHead && kind == 4 && validOwner && prop == 1

/-- A transport nests the previous witness before its destination
    and equality proof. Recognize the shape only to try the checked
    proof rule earlier. The same shape can also carry data. -/
def nestedTransport (outer middle inner argument other : Nat) : Bool :=
  outer == 3 && middle == 3 && inner == 3 && argument == other

def proofTransportCandidate (sameHead : Bool) (kind : Nat) (left right : Bool) : Bool :=
  sameHead && kind == 2 && (left || right)

def applicationTrial (candidate proof offsets : Bool) : Bool :=
  (candidate && proof) || offsets

/-- Both lambda and dependent function comparison check domains in
the current context before opening a shared binder for the bodies. -/
def equalBinders (same : List Expr → Expr → Expr → Bool)
    (ctx : List Expr) (left right body other : Expr) : Bool :=
  if same ctx left right then same (left :: ctx) body other else false

/-- The value and its annotation have already passed ordinary checking.
Try the body under a fresh abstract variable. If that derivation succeeds,
only its type needs substitution. A dependent let that needs the actual
value retains the ordinary instantiated-body rule. The fallback disables
further trials in that subtree. -/
def letBodyType (infer : Bool → List Expr → Expr → Option Expr)
    (tryBinder : Bool) (ctx : List Expr) (dom value body : Expr) : Option Expr :=
  let general := if tryBinder then infer true (dom :: ctx) body else none
  match general with
  | some ty => some (Expr.instantiate value 0 ty)
  | none => infer false ctx (Expr.instantiate value 0 body)

/-- A generalization is optional. Bound only recursive conversion steps
under an abstract let. Structural inference retains its full depth. -/
def letTrialDepth (theoremRow : Bool) : Nat :=
  if theoremRow then 32 else 8

def letTrialFuel (theoremRow : Bool) (remaining : Nat) : Nat :=
  let cap := letTrialDepth theoremRow
  if Nat.blt remaining cap then remaining else cap

def letConversionFuel (trial theoremRow : Bool) (remaining : Nat) : Nat :=
  if trial then letTrialFuel theoremRow remaining else remaining

/-- An abstract let body gets a single head reduction pass. Outside
    a trial the complete stream and nonstream budgets are preserved. -/
def letHeadDepth : Nat := 16

def letHeadPlan (trial stream : Bool) (depth : Nat) : Nat × Nat :=
  if trial then (1, letHeadDepth) else (if stream then 64 else 1, depth)

def letBinderRoom (stream fallback : Bool) (depth : Nat) : Bool :=
  stream && !fallback && Nat.blt depth streamBinderDepth

/-- Substitution can duplicate large computations even for two bindings.
    For theorem declarations, avoid an abstract trial on short proof chains. -/
def letChainMin (proof : Bool) : Nat := if proof then 8 else 2

def letProofMode (kind : Nat) : Bool := kind == 1

def letScanStep (proof : Bool) (seen tag : Nat) : Bool :=
  Nat.blt seen (letChainMin proof) && tag == 6

/-- A scan counts the checked let and saturates at letChainMin. A trial
    can continue inside a generalization. A skipped trial leaves descendants
    eligible. A failed trial blocks all new attempts during its retry. -/
def letChainTrial (stream fallback ambient proof : Bool) (depth seen : Nat) : Bool :=
  letBinderRoom stream fallback depth && (ambient || seen == letChainMin proof)

def letNextEager (fallback trial : Bool) : Bool := fallback || trial


/-- Inferring a dependent codomain and exposing the sort of its
    type both take place under the new binder. The caller receives
    its own context back even if either check fails. -/
def inferCodomain (infer : List Expr → Expr → Except String Expr)
    (expose : List Expr → Expr → Except String Level)
    (ctx : List Expr) (dom body : Expr) : Except String Level × List Expr :=
  let inner := dom :: ctx
  let result := match infer inner body with
    | .error msg => .error msg
    | .ok ty => expose inner ty
  (result, ctx)

/-- Combined constructive bidirectional type inference and context-aware definitional equality
    (including structural recursion, neutral-head eta, and proof irrelevance). 0 axioms. -/
def kernelStep (fuel : Nat) (env : Env) :
    (List Expr → Expr → Except String Expr) × (List Expr → Expr → Expr → Bool) :=
  match fuel with
  | 0 =>
    (fun _ _ => .error "typecheck fuel exhausted", fun _ _ _ => false)
  | fuel' + 1 =>
    let step := kernelStep fuel' env
    let inferPrev := step.1
    let defEqPrev := step.2
    let inferNext : List Expr → Expr → Except String Expr := fun ctx e =>
      match e with
      | .bvar idx =>
        match ctxGet ctx idx with
        | none => .error "unbound bvar"
        | some ty => .ok (Expr.lift (idx + 1) 0 ty)
      | .sort u => .ok (.sort (.succ u))
      | .const name ls =>
        match env.find name with
        | none => .error "unknown constant"
        | some d =>
          if ls.length == d.levelParams.length then
            .ok (Expr.substLevels d.levelParams ls d.type)
          else
            .error "universe level arity mismatch"
      | .forallE dom body =>
        match inferPrev ctx dom with
        | .error msg => .error msg
        | .ok domTy =>
          match ensureSort fuel' env domTy with
          | .error msg => .error msg
          | .ok u1 =>
            match (inferCodomain inferPrev (fun _ => ensureSort fuel' env) ctx dom body).1 with
            | .error msg => .error msg
            | .ok u2 => .ok (.sort (Level.normalize (.imax u1 u2)))
      | .lam dom body =>
        match inferPrev ctx dom with
        | .error msg => .error msg
        | .ok domTy =>
          match ensureSort fuel' env domTy with
          | .error msg => .error msg
          | .ok _ =>
            match inferPrev (dom :: ctx) body with
            | .error msg => .error msg
            | .ok bodyTy => .ok (.forallE dom bodyTy)
      | .app fn arg =>
        match inferPrev ctx fn with
        | .error msg => .error msg
        | .ok fnTy =>
          match whnf fuel' env fnTy with
          | .forallE dom cod =>
            match inferPrev ctx arg with
            | .error msg => .error msg
            | .ok argTy =>
              if defEqPrev ctx dom argTy then
                .ok (Expr.instantiate arg 0 cod)
              else
                .error "application type mismatch"
          | .bvar _ => .error "expected function type"
          | .sort _ => .error "expected function type"
          | .const _ _ => .error "expected function type"
          | .app _ _ => .error "expected function type"
          | .lam _ _ => .error "expected function type"
          | .letE _ _ _ => .error "expected function type"
          | .lit _ => .error "expected function type"
          | .proj _ _ _ => .error "expected function type"
      | .lit l =>
        match l with
        | .natVal _ =>
          match env.natTypeName with
          | some n =>
            if env.contains n then .ok (.const n []) else .error "unknown Nat type for literal"
          | none => .error "unknown Nat type for literal"
        | .strVal _ =>
          match env.stringTypeName with
          | some s =>
            if env.contains s then .ok (.const s []) else .error "unknown String type for literal"
          | none => .error "unknown String type for literal"
      | .proj sName idx target =>
        match env.findStruct sName with
        | none => .error "unknown structure in projection"
        | some si =>
          match inferPrev ctx target with
          | .error msg => .error msg
          | .ok targetTy =>
            let (tHead, tArgs) := getAppFnArgs (whnf fuel' env targetTy)
            match tHead with
            | .const hName ls =>
              if hName == sName && ls.length == si.levelParams.length && tArgs.length == si.numParams then
                match listGetOpt si.fieldTypes idx with
                | none => .error "projection index out of bounds"
                | some fldTyRaw =>
                  let fldTySub := Expr.substLevels si.levelParams ls fldTyRaw
                  let priorProjs := mkProjPrefix sName target 0 idx
                  let fldTy := instantiateBinderList (tArgs ++ priorProjs) fldTySub
                  if si.isPropStruct then
                    match inferPrev ctx fldTy with
                    | .error msg => .error msg
                    | .ok fldSort =>
                      match ensureSort fuel' env fldSort with
                      | .error msg => .error msg
                      | .ok u =>
                        if Level.isZero (Level.normalize u) then
                          .ok fldTy
                        else
                          .error "illegal projection from Prop structure"
                  else
                    .ok fldTy
              else
                .error "projection target type mismatch"
            | .bvar _ => .error "projection target type mismatch"
            | .sort _ => .error "projection target type mismatch"
            | .app _ _ => .error "projection target type mismatch"
            | .lam _ _ => .error "projection target type mismatch"
            | .forallE _ _ => .error "projection target type mismatch"
            | .letE _ _ _ => .error "projection target type mismatch"
            | .lit _ => .error "projection target type mismatch"
            | .proj _ _ _ => .error "projection target type mismatch"
      | .letE ty val body =>
        match inferPrev ctx ty with
        | .error msg => .error msg
        | .ok tySort =>
          match ensureSort fuel' env tySort with
          | .error msg => .error msg
          | .ok _ =>
            match inferPrev ctx val with
            | .error msg => .error msg
            | .ok valTy =>
              if defEqPrev ctx ty valTy then
                inferPrev ctx (Expr.instantiate val 0 body)
              else
                .error "let value type mismatch"
    let defEqNext : List Expr → Expr → Expr → Bool := fun ctx e1 e2 =>
      let w1 := whnf fuel' env e1
      let w2 := whnf fuel' env e2
      let structEq :=
        match w1 with
        | .bvar i =>
          match w2 with
          | .bvar j => i == j
          | .sort _ => false
          | .const _ _ => false
          | .app _ _ => false
          | .lam ty2 b2 => defEqPrev (ty2 :: ctx) (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
          | .forallE _ _ => false
          | .letE _ _ _ => false
          | .lit _ => false
          | .proj _ _ _ => false
        | .sort u1 =>
          match w2 with
          | .bvar _ => false
          | .sort u2 => Level.equivalent u1 u2
          | .const _ _ => false
          | .app _ _ => false
          | .lam _ _ => false
          | .forallE _ _ => false
          | .letE _ _ _ => false
          | .lit _ => false
          | .proj _ _ _ => false
        | .const n1 ls1 =>
          match w2 with
          | .bvar _ => false
          | .sort _ => false
          | .const n2 ls2 => n1 == n2 && listLevelEqb ls1 ls2
          | .app _ _ => false
          | .lam ty2 b2 => defEqPrev (ty2 :: ctx) (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
          | .forallE _ _ => false
          | .letE _ _ _ => false
          | .lit _ => false
          | .proj _ _ _ => false
        | .app f1 a1 =>
          match w2 with
          | .bvar _ => false
          | .sort _ => false
          | .const _ _ => false
          | .app f2 a2 => defEqPrev ctx f1 f2 && defEqPrev ctx a1 a2
          | .lam ty2 b2 => defEqPrev (ty2 :: ctx) (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
          | .forallE _ _ => false
          | .letE _ _ _ => false
          | .lit _ => false
          | .proj _ _ _ => false
        | .lam ty1 b1 =>
          match w2 with
          | .lam ty2 b2 => equalBinders defEqPrev ctx ty1 ty2 b1 b2
          | .bvar _ => defEqPrev (ty1 :: ctx) b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
          | .sort _ => false
          | .const _ _ => defEqPrev (ty1 :: ctx) b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
          | .app _ _ => defEqPrev (ty1 :: ctx) b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
          | .forallE _ _ => false
          | .letE _ _ _ => false
          | .lit _ => false
          | .proj _ _ _ => false
        | .forallE ty1 b1 =>
          match w2 with
          | .bvar _ => false
          | .sort _ => false
          | .const _ _ => false
          | .app _ _ => false
          | .lam _ _ => false
          | .forallE ty2 b2 => equalBinders defEqPrev ctx ty1 ty2 b1 b2
          | .letE _ _ _ => false
          | .lit _ => false
          | .proj _ _ _ => false
        | .letE _ _ _ =>
          match w2 with
          | .bvar _ => false
          | .sort _ => false
          | .const _ _ => false
          | .app _ _ => false
          | .lam _ _ => false
          | .forallE _ _ => false
          | .letE _ _ _ => false
          | .lit _ => false
          | .proj _ _ _ => false
        | .lit l1 =>
          match w2 with
          | .lit l2 => l1 == l2
          | .bvar _ => false
          | .sort _ => false
          | .const _ _ => false
          | .app _ _ => false
          | .lam _ _ => false
          | .forallE _ _ => false
          | .letE _ _ _ => false
          | .proj _ _ _ => false
        | .proj s1 i1 t1 =>
          match w2 with
          | .proj s2 i2 t2 => s1 == s2 && i1 == i2 && defEqPrev ctx t1 t2
          | .bvar _ => false
          | .sort _ => false
          | .const _ _ => false
          | .app _ _ => false
          | .lam _ _ => false
          | .forallE _ _ => false
          | .letE _ _ _ => false
          | .lit _ => false
      let structEtaEq :=
        if structEq then
          true
        else
          let checkEta (ctorSide otherSide : Expr) : Bool :=
            let (cHead, cArgs) := getAppFnArgs ctorSide
            match cHead with
            | .const cName _ =>
              match env.findStructByCtor cName with
              | none => false
              | some si =>
                if cArgs.length == si.numParams + si.fieldTypes.length then
                  match inferPrev ctx otherSide with
                  | .error _ => false
                  | .ok otherTy =>
                    let (oHead, _) := getAppFnArgs (whnf fuel' env otherTy)
                    match oHead with
                    | .const oName _ =>
                      oName == si.structName &&
                      structFieldsMatch (defEqPrev ctx) si.structName otherSide
                        (listDrop si.numParams cArgs) 0
                    | .bvar _ => false
                    | .sort _ => false
                    | .app _ _ => false
                    | .lam _ _ => false
                    | .forallE _ _ => false
                    | .letE _ _ _ => false
                    | .lit _ => false
                    | .proj _ _ _ => false
                else
                  false
            | .bvar _ => false
            | .sort _ => false
            | .app _ _ => false
            | .lam _ _ => false
            | .forallE _ _ => false
            | .letE _ _ _ => false
            | .lit _ => false
            | .proj _ _ _ => false
          checkEta w1 w2 || checkEta w2 w1
      if structEtaEq then
        true
      else if isSortOrForall w1 || isSortOrForall w2 then
        false
      else
        match inferPrev ctx w1 with
        | .error _ => false
        | .ok ty1 =>
          match inferPrev ctx w2 with
          | .error _ => false
          | .ok ty2 =>
            match inferPrev ctx ty1 with
            | .error _ => false
            | .ok tySort =>
              match ensureSort fuel' env tySort with
              | .error _ => false
              | .ok u =>
                uniqueInhabitant (Level.isZero (Level.normalize u))
                  (emptyStructure env (whnf fuel' env ty1)) (defEqPrev ctx ty1 ty2)
    (inferNext, defEqNext)

/-- Bidirectional kernel type inference (fuel-bounded, 0-axiom constructive). -/
def inferType (fuel : Nat) (env : Env) (ctx : List Expr) (e : Expr) : Except String Expr :=
  (kernelStep fuel env).1 ctx e

/-- Context-aware definitional equality including proof irrelevance for `Prop` (0 axioms). -/
def isDefEqCtx (fuel : Nat) (env : Env) (ctx : List Expr) (e1 e2 : Expr) : Bool :=
  (kernelStep fuel env).2 ctx e1 e2

/-- An application telescope retains the already checked arguments in
    reverse order. Each following domain is instantiated in the original
    context before comparing the inferred argument type. -/
def checkSpineArgument (fuel : Nat) (env : Env) (ctx previous : List Expr)
    (domain argument : Expr) : Bool :=
  match inferType fuel env ctx argument with
  | .error _ => false
  | .ok ty => isDefEqCtx fuel env ctx ty (Expr.instantiateMany previous 0 domain)

/-- Type recovery for conversion uses the same substitution law as a
    checked application. Its cache is separate from checked inference. -/
def recoverSpineResult (previous : List Expr) (codomain : Expr) : Expr :=
  Expr.instantiateMany previous 0 codomain

def recoveryKey (epoch expr : Nat) : Nat :=
  typeMemoEncode epoch expr

def spineMemoKey (root count : Nat) : Nat := count * 268435473 + root

/-- A fresh slot stamp distinguishes sibling contexts of equal depth.
    The disabled value is permanent once the counter saturates. -/
def binderAdvance (next : Nat) : Nat := typeMemoAdvance next

def binderKey (depth top : Nat) : Nat :=
  if depth == 0 then 0 else top

def binderUsable (depth top : Nat) : Bool :=
  depth == 0 || (Nat.blt 0 top && Nat.blt top typeMemoBase)

def conversionKey (generation depth top : Nat) : Nat :=
  generation * typeMemoBase + binderKey depth top

/-- A stream root and every binder take distinct stamps from one
    monotone supply. Releasing scratch nodes advances past all of them. -/
def streamStamp (epoch top : Nat) (root closed : Bool) : Nat :=
  if root || closed then epoch else top

/-- Before the first release the root stamp is zero. -/
def streamTypeKey (root closed : Bool) (top : Nat) : Nat :=
  streamStamp 0 top root closed

/-- Empty-context definitional equality alias (0 axioms). -/
def isDefEq (fuel : Nat) (env : Env) (e1 e2 : Expr) : Bool :=
  isDefEqCtx fuel env [] e1 e2

/-- Return true iff `ty` is a proposition (`ty : Sort 0`) in context `ctx` (0 axioms). -/
def isPropType (fuel : Nat) (env : Env) (ctx : List Expr) (ty : Expr) : Bool :=
  match inferType fuel env ctx ty with
  | .error _ => false
  | .ok tySort =>
    match ensureSort fuel env tySort with
    | .error _ => false
    | .ok u => Level.isZero (Level.normalize u)

/-- Type-check a declaration (level scoping, dep coverage, Sort type, value match) and register it. -/
def checkDecl (fuel : Nat) (env : Env) (d : Decl) : Except String Env :=
  if !Level.natListUnique d.levelParams then
    .error "duplicate universe parameter"
  else if !Expr.levelParamsIn d.levelParams d.type then
    .error "undeclared universe parameter"
  else if !Expr.constsIn d.deps d.type then
    .error "undeclared dependency in type"
  else
    match inferType fuel env [] d.type with
    | .error msg => .error msg
    | .ok tySort =>
      match ensureSort fuel env tySort with
      | .error msg => .error msg
      | .ok _ =>
        match d.value with
        | none => env.addDecl d
        | some v =>
          if !Expr.levelParamsIn d.levelParams v then
            .error "undeclared universe parameter"
          else if !Expr.constsIn d.deps v then
            .error "undeclared dependency in value"
          else
            match inferType fuel env [] v with
            | .error msg => .error msg
            | .ok vTy =>
              if isDefEqCtx fuel env [] d.type vTy then
                env.addDecl d
              else
                .error "definition value type mismatch"

/-- Every field of a unit-like record is a proof or a unit-like value.
    A function into such a record is also unique up to conversion. -/
def allUniqueFields : List (Bool × Bool) → Bool
  | [] => true
  | (proof, unique) :: rest => (proof || unique) && allUniqueFields rest

def uniqueFamily (eta : Bool) (data : List (Bool × Bool)) : Bool :=
  eta && allUniqueFields data

def rememberUnique (params levels : Nat) (proved : Bool) : Bool :=
  params == 0 && levels == 0 && proved

def checkedKMajor (k prop sameType : Bool) (fields : Nat) : Bool :=
  k && prop && sameType && fields == 0

def expandEta (modern certified : Bool) (applied expected : Nat) : Bool :=
  modern && certified && Nat.blt applied expected

def openEtaArgument (e : Expr) : Expr :=
  .app (Expr.lift 1 0 e) (.bvar 0)

def checkedEtaResult (sameType reduced converted : Bool) : Bool :=
  sameType && reduced && converted

end Titanium.Kernel
