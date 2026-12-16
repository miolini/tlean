import Titanium.Kernel.Reduce

namespace Titanium.Kernel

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
            match inferPrev (dom :: ctx) body with
            | .error msg => .error msg
            | .ok bodyTy =>
              match ensureSort fuel' env bodyTy with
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
        | .sort u1 =>
          match w2 with
          | .bvar _ => false
          | .sort u2 => Level.eqb (Level.normalize u1) (Level.normalize u2)
          | .const _ _ => false
          | .app _ _ => false
          | .lam _ _ => false
          | .forallE _ _ => false
          | .letE _ _ _ => false
        | .const n1 ls1 =>
          match w2 with
          | .bvar _ => false
          | .sort _ => false
          | .const n2 ls2 => n1 == n2 && listLevelEqb ls1 ls2
          | .app _ _ => false
          | .lam ty2 b2 => defEqPrev (ty2 :: ctx) (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
          | .forallE _ _ => false
          | .letE _ _ _ => false
        | .app f1 a1 =>
          match w2 with
          | .bvar _ => false
          | .sort _ => false
          | .const _ _ => false
          | .app f2 a2 => defEqPrev ctx f1 f2 && defEqPrev ctx a1 a2
          | .lam ty2 b2 => defEqPrev (ty2 :: ctx) (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
          | .forallE _ _ => false
          | .letE _ _ _ => false
        | .lam ty1 b1 =>
          match w2 with
          | .lam ty2 b2 => defEqPrev ctx ty1 ty2 && defEqPrev (ty1 :: ctx) b1 b2
          | .bvar _ => defEqPrev (ty1 :: ctx) b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
          | .sort _ => false
          | .const _ _ => defEqPrev (ty1 :: ctx) b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
          | .app _ _ => defEqPrev (ty1 :: ctx) b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
          | .forallE _ _ => false
          | .letE _ _ _ => false
        | .forallE ty1 b1 =>
          match w2 with
          | .bvar _ => false
          | .sort _ => false
          | .const _ _ => false
          | .app _ _ => false
          | .lam _ _ => false
          | .forallE ty2 b2 => defEqPrev ctx ty1 ty2 && defEqPrev (ty1 :: ctx) b1 b2
          | .letE _ _ _ => false
        | .letE _ _ _ =>
          match w2 with
          | .bvar _ => false
          | .sort _ => false
          | .const _ _ => false
          | .app _ _ => false
          | .lam _ _ => false
          | .forallE _ _ => false
          | .letE _ _ _ => false
      if structEq then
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
            if defEqPrev ctx ty1 ty2 then
              match inferPrev ctx ty1 with
              | .error _ => false
              | .ok tySort =>
                match ensureSort fuel' env tySort with
                | .error _ => false
                | .ok u => Level.isZero (Level.normalize u)
            else
              false
    (inferNext, defEqNext)

/-- Bidirectional kernel type inference (fuel-bounded, 0-axiom constructive). -/
def inferType (fuel : Nat) (env : Env) (ctx : List Expr) (e : Expr) : Except String Expr :=
  (kernelStep fuel env).1 ctx e

/-- Context-aware definitional equality including proof irrelevance for `Prop` (0 axioms). -/
def isDefEqCtx (fuel : Nat) (env : Env) (ctx : List Expr) (e1 e2 : Expr) : Bool :=
  (kernelStep fuel env).2 ctx e1 e2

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

end Titanium.Kernel
