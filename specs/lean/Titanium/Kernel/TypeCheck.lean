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

/-- Bidirectional kernel type inference (fuel-bounded, 0-axiom constructive). -/
def inferType (fuel : Nat) (env : Env) (ctx : List Expr) (e : Expr) : Except String Expr :=
  match fuel with
  | 0 => .error "typecheck fuel exhausted"
  | fuel' + 1 =>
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
      match inferType fuel' env ctx dom with
      | .error msg => .error msg
      | .ok domTy =>
        match ensureSort fuel' env domTy with
        | .error msg => .error msg
        | .ok u1 =>
          match inferType fuel' env (dom :: ctx) body with
          | .error msg => .error msg
          | .ok bodyTy =>
            match ensureSort fuel' env bodyTy with
            | .error msg => .error msg
            | .ok u2 => .ok (.sort (Level.normalize (.imax u1 u2)))
    | .lam dom body =>
      match inferType fuel' env ctx dom with
      | .error msg => .error msg
      | .ok domTy =>
        match ensureSort fuel' env domTy with
        | .error msg => .error msg
        | .ok _ =>
          match inferType fuel' env (dom :: ctx) body with
          | .error msg => .error msg
          | .ok bodyTy => .ok (.forallE dom bodyTy)
    | .app fn arg =>
      match inferType fuel' env ctx fn with
      | .error msg => .error msg
      | .ok fnTy =>
        match whnf fuel' env fnTy with
        | .forallE dom cod =>
          match inferType fuel' env ctx arg with
          | .error msg => .error msg
          | .ok argTy =>
            if isDefEq fuel' env dom argTy then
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
      match inferType fuel' env ctx ty with
      | .error msg => .error msg
      | .ok tySort =>
        match ensureSort fuel' env tySort with
        | .error msg => .error msg
        | .ok _ =>
          match inferType fuel' env ctx val with
          | .error msg => .error msg
          | .ok valTy =>
            if isDefEq fuel' env ty valTy then
              inferType fuel' env ctx (Expr.instantiate val 0 body)
            else
              .error "let value type mismatch"

/-- Type-check a declaration (type is a Sort, optional value matches type) and register it in `env`. -/
def checkDecl (fuel : Nat) (env : Env) (d : Decl) : Except String Env :=
  match inferType fuel env [] d.type with
  | .error msg => .error msg
  | .ok tySort =>
    match ensureSort fuel env tySort with
    | .error msg => .error msg
    | .ok _ =>
      match d.value with
      | none => env.addDecl d
      | some v =>
        match inferType fuel env [] v with
        | .error msg => .error msg
        | .ok vTy =>
          if isDefEq fuel env d.type vTy then
            env.addDecl d
          else
            .error "definition value type mismatch"

/-- Return true iff `ty` is a proposition (`ty : Sort 0`) in context `ctx` (0 axioms). -/
def isPropType (fuel : Nat) (env : Env) (ctx : List Expr) (ty : Expr) : Bool :=
  match inferType fuel env ctx ty with
  | .error _ => false
  | .ok tySort =>
    match ensureSort fuel env tySort with
    | .error _ => false
    | .ok u => Level.isZero (Level.normalize u)

/-- Context-aware definitional equality including proof irrelevance for `Prop` (0 axioms). -/
def isDefEqCtx (fuel : Nat) (env : Env) (ctx : List Expr) (e1 e2 : Expr) : Bool :=
  if isDefEq fuel env e1 e2 then
    true
  else
    match inferType fuel env ctx e1 with
    | .error _ => false
    | .ok ty1 =>
      match inferType fuel env ctx e2 with
      | .error _ => false
      | .ok ty2 => isDefEq fuel env ty1 ty2 && isPropType fuel env ctx ty1

end Titanium.Kernel
