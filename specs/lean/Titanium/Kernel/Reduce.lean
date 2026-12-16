import Titanium.Kernel.Inductive

namespace Titanium.Kernel

/-- Collect the application spine `(head, args)` in left-to-right order (0 axioms). -/
def getAppFnArgsAux (e : Expr) (acc : List Expr) : Expr × List Expr :=
  match e with
  | .app fn arg => getAppFnArgsAux fn (arg :: acc)
  | .bvar i => (.bvar i, acc)
  | .sort u => (.sort u, acc)
  | .const n ls => (.const n ls, acc)
  | .lam ty b => (.lam ty b, acc)
  | .forallE ty b => (.forallE ty b, acc)
  | .letE ty v b => (.letE ty v b, acc)

/-- Decompose an application `f a1 ... an` into `(f, [a1, ..., an])` (0 axioms). -/
def getAppFnArgs (e : Expr) : Expr × List Expr :=
  getAppFnArgsAux e []

/-- Rebuild an application `fn a1 ... an` from a list of arguments (0 axioms). -/
def mkAppList (fn : Expr) (args : List Expr) : Expr :=
  match args with
  | [] => fn
  | a :: rest => mkAppList (.app fn a) rest

/-- Drop the first `n` elements from a list of expressions (0 axioms). -/
def listDrop (n : Nat) (xs : List Expr) : List Expr :=
  match n with
  | 0 => xs
  | n' + 1 =>
    match xs with
    | [] => []
    | _ :: rest => listDrop n' rest

/-- Take the first `n` elements from a list of expressions (0 axioms). -/
def listTake (n : Nat) (xs : List Expr) : List Expr :=
  match n with
  | 0 => []
  | n' + 1 =>
    match xs with
    | [] => []
    | x :: rest => x :: listTake n' rest

/-- Index into a list of expressions without stdlib `Classical` dependencies (0 axioms). -/
def listGetOpt (xs : List Expr) (idx : Nat) : Option Expr :=
  match xs with
  | [] => none
  | x :: rest =>
    match idx with
    | 0 => some x
    | idx' + 1 => listGetOpt rest idx'

/-- Perform spine-unwrapping iota-reduction or `Quot.lift` computation on an application `e` (0 axioms). -/
def reduceAppHead (whnfStep : Expr → Expr) (env : Env) (e : Expr) : Option Expr :=
  let (fn, args) := getAppFnArgs e
  match fn with
  | .const fnName ls =>
    match env.findRec fnName with
    | some recInfo =>
      let majorIdx := recInfo.numParams + recInfo.numMotives + recInfo.numMinors + recInfo.numIndices
      if ls.length == recInfo.levelParams.length then
        match listGetOpt args majorIdx with
        | none => none
        | some major =>
          let majorWhnf := whnfStep major
          let (mHead, mArgs) := getAppFnArgs majorWhnf
          match mHead with
          | .const ctorName _ =>
            match findRecRule recInfo.rules ctorName with
            | none => none
            | some rule =>
              if mArgs.length == recInfo.numParams + rule.numFields then
                let prefixArgs := listTake (recInfo.numParams + recInfo.numMotives + recInfo.numMinors) args
                let fields := listTake rule.numFields (listDrop recInfo.numParams mArgs)
                let extraArgs := listDrop (majorIdx + 1) args
                let rhs := Expr.substLevels recInfo.levelParams ls rule.rhs
                some (mkAppList rhs (prefixArgs ++ fields ++ extraArgs))
              else
                none
          | .bvar _ => none
          | .sort _ => none
          | .app _ _ => none
          | .lam _ _ => none
          | .forallE _ _ => none
          | .letE _ _ _ => none
      else
        none
    | none =>
      match env.quotLiftName with
      | none => none
      | some qLift =>
        if fnName == qLift then
          match env.quotMkName with
          | none => none
          | some qMk =>
            match listGetOpt args 3 with
            | none => none
            | some f =>
              match listGetOpt args 5 with
              | none => none
              | some major =>
                let majorWhnf := whnfStep major
                let (mHead, mArgs) := getAppFnArgs majorWhnf
                match mHead with
                | .const cName _ =>
                  if cName == qMk && mArgs.length == 3 then
                    match listGetOpt mArgs 2 with
                    | none => none
                    | some a =>
                      let extraArgs := listDrop 6 args
                      some (mkAppList (.app f a) extraArgs)
                  else
                    none
                | .bvar _ => none
                | .sort _ => none
                | .app _ _ => none
                | .lam _ _ => none
                | .forallE _ _ => none
                | .letE _ _ _ => none
        else
          none
  | .bvar _ => none
  | .sort _ => none
  | .app _ _ => none
  | .lam _ _ => none
  | .forallE _ _ => none
  | .letE _ _ _ => none

/-- Fuel-bounded weak head normal form reduction (beta, delta, zeta, iota, quot). Constructive (0 axioms). -/
def whnf (fuel : Nat) (env : Env) (e : Expr) : Expr :=
  match fuel with
  | 0 => e
  | fuel' + 1 =>
    match e with
    | .bvar _ => e
    | .sort _ => e
    | .lam _ _ => e
    | .forallE _ _ => e
    | .const name ls =>
      match env.find name with
      | none => e
      | some d =>
        if ls.length == d.levelParams.length then
          match d.value with
          | none => e
          | some v => whnf fuel' env (Expr.substLevels d.levelParams ls v)
        else
          e
    | .letE _ val body =>
      whnf fuel' env (Expr.instantiate val 0 body)
    | .app fn arg =>
      let fn' := whnf fuel' env fn
      match fn' with
      | .lam _ body => whnf fuel' env (Expr.instantiate arg 0 body)
      | .bvar _ => .app fn' arg
      | .sort _ => .app fn' arg
      | .const _ _ =>
        match reduceAppHead (whnf fuel' env) env (.app fn' arg) with
        | some reduced => whnf fuel' env reduced
        | none => .app fn' arg
      | .app _ _ =>
        match reduceAppHead (whnf fuel' env) env (.app fn' arg) with
        | some reduced => whnf fuel' env reduced
        | none => .app fn' arg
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

/-- Fuel-bounded definitional equality (WHNF + structural + neutral-head eta). Constructive (0 axioms). -/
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
      | .lam _ _ => false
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
      | .sort _ => false
      | .const _ _ => isDefEq fuel' env b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
      | .app _ _ => isDefEq fuel' env b1 (.app (Expr.lift 1 0 w2) (.bvar 0))
      | .forallE _ _ => false
      | .letE _ _ _ => false
    | .forallE ty1 b1 =>
      match w2 with
      | .bvar _ => false
      | .sort _ => false
      | .const _ _ => false
      | .app _ _ => false
      | .lam _ _ => false
      | .forallE ty2 b2 => isDefEq fuel' env ty1 ty2 && isDefEq fuel' env b1 b2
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

end Titanium.Kernel
