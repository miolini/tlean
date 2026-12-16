import Titanium.Kernel.Env

namespace Titanium.Kernel

/-- Fuel-bounded weak head normal form reduction (β, δ, ζ). Constructive (0 axioms). -/
def whnf (fuel : Nat) (env : Env) (e : Expr) : Expr :=
  match fuel with
  | 0 => e
  | fuel' + 1 =>
    match e with
    | .bvar _ => e
    | .sort _ => e
    | .lam _ _ => e
    | .forallE _ _ => e
    | .const name _ =>
      match env.find name with
      | none => e
      | some d =>
        match d.value with
        | none => e
        | some v => whnf fuel' env v
    | .letE _ val body =>
      whnf fuel' env (Expr.instantiate val 0 body)
    | .app fn arg =>
      let fn' := whnf fuel' env fn
      match fn' with
      | .lam _ body => whnf fuel' env (Expr.instantiate arg 0 body)
      | .bvar _ => .app fn' arg
      | .sort _ => .app fn' arg
      | .const _ _ => .app fn' arg
      | .app _ _ => .app fn' arg
      | .forallE _ _ => .app fn' arg
      | .letE _ _ _ => .app fn' arg

/-- Structural equality on lists of universe levels after normalization. -/
def listLevelEqb (xs ys : List Level) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xr =>
    match ys with
    | [] => false
    | y :: yr => Level.eqb (Level.normalize x) (Level.normalize y) && listLevelEqb xr yr

/-- Fuel-bounded definitional equality (WHNF + structural + η-expansion). Constructive (0 axioms). -/
def isDefEq (fuel : Nat) (env : Env) (e1 e2 : Expr) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    let w1 := whnf fuel' env e1
    let w2 := whnf fuel' env e2
    match w1 with
    | .bvar i =>
      match w2 with
      | .bvar j => i == j
      | .sort _ => false
      | .const _ _ => false
      | .app _ _ => false
      | .lam _ b2 => isDefEq fuel' env (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
      | .forallE _ _ => false
      | .letE _ _ _ => false
    | .sort u1 =>
      match w2 with
      | .bvar _ => false
      | .sort u2 => Level.eqb (Level.normalize u1) (Level.normalize u2)
      | .const _ _ => false
      | .app _ _ => false
      | .lam _ b2 => isDefEq fuel' env (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
      | .forallE _ _ => false
      | .letE _ _ _ => false
    | .const n1 ls1 =>
      match w2 with
      | .bvar _ => false
      | .sort _ => false
      | .const n2 ls2 => n1 == n2 && listLevelEqb ls1 ls2
      | .app _ _ => false
      | .lam _ b2 => isDefEq fuel' env (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
      | .forallE _ _ => false
      | .letE _ _ _ => false
    | .app f1 a1 =>
      match w2 with
      | .bvar _ => false
      | .sort _ => false
      | .const _ _ => false
      | .app f2 a2 => isDefEq fuel' env f1 f2 && isDefEq fuel' env a1 a2
      | .lam _ b2 => isDefEq fuel' env (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
      | .forallE _ _ => false
      | .letE _ _ _ => false
    | .lam ty1 b1 =>
      match w2 with
      | .lam ty2 b2 => isDefEq fuel' env ty1 ty2 && isDefEq fuel' env b1 b2
      | .bvar _ => isDefEq fuel' env b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
      | .sort _ => isDefEq fuel' env b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
      | .const _ _ => isDefEq fuel' env b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
      | .app _ _ => isDefEq fuel' env b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
      | .forallE _ _ => isDefEq fuel' env b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
      | .letE _ _ _ => isDefEq fuel' env b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
    | .forallE ty1 b1 =>
      match w2 with
      | .bvar _ => false
      | .sort _ => false
      | .const _ _ => false
      | .app _ _ => false
      | .lam _ b2 => isDefEq fuel' env (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
      | .forallE ty2 b2 => isDefEq fuel' env ty1 ty2 && isDefEq fuel' env b1 b2
      | .letE _ _ _ => false
    | .letE _ _ _ =>
      match w2 with
      | .bvar _ => false
      | .sort _ => false
      | .const _ _ => false
      | .app _ _ => false
      | .lam _ b2 => isDefEq fuel' env (.app (Expr.lift 1 0 w1) (.bvar 0)) b2
      | .forallE _ _ => false
      | .letE _ _ _ => false

end Titanium.Kernel
