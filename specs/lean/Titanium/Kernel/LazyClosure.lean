import Titanium.Kernel.TypeCheck

namespace Titanium.Kernel

/-!
# Wave 12-C: Zero-Eval Lazy Closure, Symbolic Equality Plans, and Free-BVar-Masked Cache

Constructive (0-axiom) specification for the accept-only Wave 12-C fast kernel engine:
1. Flat bump-allocated closure environments (`LazyClo`, zero `VApp` allocation in `App` typing).
2. Head-only call-by-need WHNF (`lazyWhnfStep`, `lazyWhnf`) and structural-first `lazyDefEq`
   with `OFF_C_PROP_PARAM_MASK` bitmask proof-argument skipping and a bounded deferred
   argument-pair queue (`LAZY_DEFER_MAX = 6`).
3. Compiled symbolic equality plans (`SymPlan`, `compileSymPlan`, `symPlanCheck`) cached per
   `(tyExpr1, domExpr2)` template pair.
4. Free-BVar-masked (`bvarMask`, 64-bit bitmask) context-reusable `infer` cache (`exprBVarMask`,
   `exprUsesOnlyMask`, `ctxAgreeOnMask`).
5. Disjoint zero-reset arena layout inside `[300,000,000 .. 360,000,000) < K_HEAP_WORDS`.
6. Accept-only declaration checker (`lazyCheckDecl`, `dualLazyCheck`).
-/

/-- Accept-only fast-engine verdict: the lazy closure engine may ONLY return `accept`
    or `fallback`, never `reject`. Every unsupported, overflow, budget-exhausted, or
    mismatching case delegates from scratch to the verified reference kernel. -/
inductive LazyResult where
  | accept
  | fallback
  deriving BEq, Repr

/-! ## 1. Zero-Eval Lazy Closures and Flat Bump-Allocated Environment Frames -/

/-- Native flat-frame lazy closure descriptor (packed into 2 x 64-bit words in
    `OFF_LAZY_ENV_SLOTS`): expression ID, flat slice `[envBase .. envBase + envLen)`,
    and universe-level environment frame ID. -/
structure LazyClo where
  exprId : Nat
  envBase : Nat
  envLen : Nat
  lenvId : Nat
  deriving BEq, Repr

/-- 32-bit field upper bound for packed 64-bit `LazyClo` words. -/
def LAZY_FIELD32_BOUND : Nat := 4294967296

/-- Pack `LazyClo` word 0: `exprId` in `[0..31]`, `lenvId` in `[32..63]`. -/
def packLazyCloWord0 (c : LazyClo) : Nat :=
  c.exprId + c.lenvId * LAZY_FIELD32_BOUND

/-- Pack `LazyClo` word 1: `envBase` in `[0..31]`, `envLen` in `[32..63]`. -/
def packLazyCloWord1 (c : LazyClo) : Nat :=
  c.envBase + c.envLen * LAZY_FIELD32_BOUND

/-- Push a flat contiguous batch of lazy argument closures onto the bump stack
    without allocating linked-list cons cells. Returns `(newStack, envBase, envLen)`. -/
def lazyEnvPush (stack args : List LazyClo) : List LazyClo × Nat × Nat :=
  (stack ++ args, stack.length, args.length)

/-- O(1) bump-pointer pop restoring the flat environment stack to `savedBase`. -/
def lazyEnvPop (stack : List LazyClo) (savedBase : Nat) : List LazyClo :=
  stack.take savedBase

/-- Constructive list indexing for `LazyClo`. -/
def lazyCloAt (xs : List LazyClo) (idx : Nat) : Option LazyClo :=
  match xs with
  | [] => none
  | x :: rest =>
    match idx with
    | 0 => some x
    | n + 1 => lazyCloAt rest n

/-- Look up De Bruijn index `idx` inside flat slice `[envBase .. envBase + envLen)`
    where index `0` is the most recently pushed argument (`envBase + envLen - 1`). -/
def lazyEnvLookup (stack : List LazyClo) (envBase envLen idx : Nat) : Option LazyClo :=
  if Nat.blt idx envLen then
    lazyCloAt stack (envBase + (envLen - 1 - idx))
  else
    none

/-- Semantic flat substitution environment in De Bruijn order (index 0 = newest binder). -/
abbrev LazySubst := List Expr

/-- Semantic lazy closure pairing an `Expr` with its flat substitution environment
    and universe parameter instantiation `(uParams, uArgs)`. -/
structure SemClo where
  expr : Expr
  subst : LazySubst
  uParams : List Nat
  uArgs : List Level
  deriving BEq, Repr

/-- Realize a semantic lazy closure into a kernel `Expr` without eager argument
    evaluation: universe-instantiate first, then apply `Expr.instantiateMany`. -/
def SemClo.denote (c : SemClo) : Expr :=
  Expr.instantiateMany c.subst 0 (Expr.substLevels c.uParams c.uArgs c.expr)

/-- Zero-`VApp` application typing step: given a `forallE dom cod` closure `fnTyClo`
    and an already-checked argument expression `arg`, push `arg` onto the flat
    substitution slice without allocating any `VApp` value node. -/
def lazyAppCodomain (cod : Expr) (subst : LazySubst)
    (uParams : List Nat) (uArgs : List Level) (arg : Expr) : SemClo :=
  { expr := cod, subst := arg :: subst, uParams := uParams, uArgs := uArgs }

/-! ## 2. Constructive Structural Equality Helpers (Strictly Single-Scrutinee) -/

/-- Constructive structural equality on `List Nat`. -/
def lazyListNatEqb (xs ys : List Nat) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xr =>
    match ys with
    | [] => false
    | y :: yr => x == y && lazyListNatEqb xr yr

/-- Constructive structural equality on `Literal`. -/
def lazyLitEqb (l1 l2 : Literal) : Bool :=
  match l1 with
  | .natVal x =>
    match l2 with
    | .natVal y => x == y
    | .strVal _ => false
  | .strVal xs =>
    match l2 with
    | .natVal _ => false
    | .strVal ys => lazyListNatEqb xs ys

/-- Constructive structural equality on `List Level`. -/
def lazyListLevelEqb (xs ys : List Level) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xr =>
    match ys with
    | [] => false
    | y :: yr => Level.eqb x y && lazyListLevelEqb xr yr

/-- Constructive structural equality on `Expr`. -/
def lazyExprEqb (e1 e2 : Expr) : Bool :=
  match e1 with
  | .bvar i1 =>
    match e2 with
    | .bvar i2 => i1 == i2
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .sort u1 =>
    match e2 with
    | .bvar _ => false
    | .sort u2 => Level.eqb u1 u2
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .const n1 ls1 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const n2 ls2 => n1 == n2 && lazyListLevelEqb ls1 ls2
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .app f1 a1 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app f2 a2 => lazyExprEqb f1 f2 && lazyExprEqb a1 a2
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .lam t1 b1 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam t2 b2 => lazyExprEqb t1 t2 && lazyExprEqb b1 b2
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .forallE t1 b1 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE t2 b2 => lazyExprEqb t1 t2 && lazyExprEqb b1 b2
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .letE t1 v1 b1 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE t2 v2 b2 => lazyExprEqb t1 t2 && lazyExprEqb v1 v2 && lazyExprEqb b1 b2
    | .lit _ => false
    | .proj _ _ _ => false
  | .lit l1 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit l2 => lazyLitEqb l1 l2
    | .proj _ _ _ => false
  | .proj s1 k1 x1 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj s2 k2 x2 => s1 == s2 && k1 == k2 && lazyExprEqb x1 x2

/-- Constructive structural equality on `Option Expr`. -/
def lazyOptExprEqb (o1 o2 : Option Expr) : Bool :=
  match o1 with
  | none =>
    match o2 with
    | none => true
    | some _ => false
  | some a =>
    match o2 with
    | none => false
    | some b => lazyExprEqb a b

/-! ## 3. Call-by-Need Head-Only WHNF and Structural-First `lazyDefEq` -/

/-- Bounded deferred argument-pair queue capacity (matching Wave 12-C Step 3). -/
def LAZY_DEFER_MAX : Nat := 6

/-- Push a non-identical argument pair onto the bounded deferred queue.
    Returns `none` on overflow (`q.length >= LAZY_DEFER_MAX`), forcing `.fallback`. -/
def deferPush {α : Type} (q : List α) (pair : α) : Option (List α) :=
  if Nat.blt q.length LAZY_DEFER_MAX then
    some (pair :: q)
  else
    none

/-- Constructive bit test on a natural-number bitmask: bit `i` is set iff
    `(mask / 2^i) % 2 == 1`. -/
def maskBit (mask i : Nat) : Bool :=
  (mask / 2 ^ i) % 2 == 1

/-- Test whether parameter `argIdx` (`< 64`) of a constant is marked as a `Prop`
    parameter in `OFF_C_PROP_PARAM_MASK[cid]`. -/
def propParamSkipArg (propParamMask argIdx : Nat) : Bool :=
  Nat.blt argIdx 64 && maskBit propParamMask argIdx

/-- Structural helper for a single head-only call-by-need WHNF step on an `Expr`
    inside closure environment `(subst, uParams, uArgs)`. -/
def lazyWhnfStepAux (env : Env) (subst : LazySubst)
    (uParams : List Nat) (uArgs : List Level) (e : Expr) : Option SemClo :=
  match e with
  | .bvar idx =>
    match Expr.spineAt idx subst with
    | some val => some { expr := val, subst := [], uParams := [], uArgs := [] }
    | none => none
  | .letE _ val body =>
    let lazyVal := SemClo.denote { expr := val, subst := subst, uParams := uParams, uArgs := uArgs }
    some { expr := body, subst := lazyVal :: subst, uParams := uParams, uArgs := uArgs }
  | .const name ls =>
    match env.find name with
    | none => none
    | some d =>
      if ls.length == d.levelParams.length then
        match d.value with
        | none => none
        | some v =>
          let instLs := ls.map (Level.subst uParams uArgs)
          some { expr := v, subst := [], uParams := d.levelParams, uArgs := instLs }
      else
        none
  | .app fn arg =>
    let stepHead := fun () =>
      match lazyWhnfStepAux env subst uParams uArgs fn with
      | some fn' =>
        let lazyArg := SemClo.denote { expr := arg, subst := subst, uParams := uParams, uArgs := uArgs }
        some { expr := .app (SemClo.denote fn') lazyArg, subst := [], uParams := [], uArgs := [] }
      | none => none
    match fn with
    | .lam _ body =>
      let lazyArg := SemClo.denote { expr := arg, subst := subst, uParams := uParams, uArgs := uArgs }
      some { expr := body, subst := lazyArg :: subst, uParams := uParams, uArgs := uArgs }
    | .bvar _ => stepHead ()
    | .sort _ => stepHead ()
    | .const _ _ => stepHead ()
    | .app _ _ => stepHead ()
    | .forallE _ _ => stepHead ()
    | .letE _ _ _ => stepHead ()
    | .lit _ => stepHead ()
    | .proj _ _ _ => stepHead ()
  | .sort _ => none
  | .lam _ _ => none
  | .forallE _ _ => none
  | .lit _ => none
  | .proj _ _ _ => none

/-- Single head-only call-by-need WHNF step on a `SemClo`.
    Returns `some c'` when a head beta, zeta, delta, or bvar-lookup step fires,
    and `none` when `c` is already in weak head normal form (never forces arguments
    in `app`, dead branches, or proof terms). -/
def lazyWhnfStep (env : Env) (c : SemClo) : Option SemClo :=
  lazyWhnfStepAux env c.subst c.uParams c.uArgs c.expr

/-- Fuel-bounded head-only call-by-need WHNF driver iterating `lazyWhnfStep`. -/
def lazyWhnf (fuel : Nat) (env : Env) (c : SemClo) : SemClo :=
  match fuel with
  | 0 => c
  | fuel' + 1 =>
    match lazyWhnfStep env c with
    | some c' => lazyWhnf fuel' env c'
    | none => c

/-- Collect non-skipped argument pairs from two spines of equal length into the
    bounded deferred queue (`<= LAZY_DEFER_MAX = 6`). Skips argument positions whose
    bit is set in `propMask`, and returns `none` on length mismatch or queue overflow. -/
def collectDeferredArgs (propMask idx : Nat)
    (xs ys : List Expr) (q : List (Expr × Expr)) : Option (List (Expr × Expr)) :=
  match xs with
  | [] =>
    match ys with
    | [] => some q
    | _ :: _ => none
  | a :: as =>
    match ys with
    | [] => none
    | b :: bs =>
      if propParamSkipArg propMask idx then
        collectDeferredArgs propMask (idx + 1) as bs q
      else if lazyExprEqb a b then
        collectDeferredArgs propMask (idx + 1) as bs q
      else
        match deferPush q (a, b) with
        | none => none
        | some q' => collectDeferredArgs propMask (idx + 1) as bs q'

/-- Drain a deferred argument-pair queue using a step checker `checkPair`. -/
def checkDeferredQueue (checkPair : Expr → Expr → LazyResult)
    (q : List (Expr × Expr)) : LazyResult :=
  match q with
  | [] => .accept
  | p :: rest =>
    match checkPair p.1 p.2 with
    | .accept => checkDeferredQueue checkPair rest
    | .fallback => .fallback

/-- Structural-first accept-only `lazyDefEq`: compares two closures structurally before
    forcing head WHNF, uses `propParamSkipArg` to skip certified `Prop` parameters, and
    queues up to `LAZY_DEFER_MAX = 6` deferred argument pairs (overflow or mismatch
    returns `.fallback`, never `.accept`). -/
def lazyDefEq (fuel : Nat) (env : Env) (propMaskOf : Nat → Nat)
    (c1 c2 : SemClo) : LazyResult :=
  match fuel with
  | 0 => .fallback
  | fuel' + 1 =>
    let e1 := SemClo.denote c1
    let e2 := SemClo.denote c2
    if lazyExprEqb e1 e2 then
      .accept
    else
      let w1 := SemClo.denote (lazyWhnf fuel' env c1)
      let w2 := SemClo.denote (lazyWhnf fuel' env c2)
      if lazyExprEqb w1 w2 then
        .accept
      else
        let p1 := getAppFnArgs w1
        let p2 := getAppFnArgs w2
        match p1.1 with
        | .const n1 ls1 =>
          match p2.1 with
          | .const n2 ls2 =>
            if n1 == n2 && listLevelEqb ls1 ls2 && p1.2.length == p2.2.length then
              match collectDeferredArgs (propMaskOf n1) 0 p1.2 p2.2 [] with
              | none => .fallback
              | some q =>
                checkDeferredQueue
                  (fun a b =>
                    lazyDefEq fuel' env propMaskOf
                      { expr := a, subst := [], uParams := [], uArgs := [] }
                      { expr := b, subst := [], uParams := [], uArgs := [] })
                  q
            else
              .fallback
          | .bvar _ => .fallback
          | .sort _ => .fallback
          | .app _ _ => .fallback
          | .lam _ _ => .fallback
          | .forallE _ _ => .fallback
          | .letE _ _ _ => .fallback
          | .lit _ => .fallback
          | .proj _ _ _ => .fallback
        | .sort u1 =>
          match p2.1 with
          | .sort u2 => if Level.equivalent u1 u2 then .accept else .fallback
          | .bvar _ => .fallback
          | .const _ _ => .fallback
          | .app _ _ => .fallback
          | .lam _ _ => .fallback
          | .forallE _ _ => .fallback
          | .letE _ _ _ => .fallback
          | .lit _ => .fallback
          | .proj _ _ _ => .fallback
        | .bvar _ => .fallback
        | .app _ _ => .fallback
        | .lam _ _ => .fallback
        | .forallE _ _ => .fallback
        | .letE _ _ _ => .fallback
        | .lit _ => .fallback
        | .proj _ _ _ => .fallback

/-! ## 4. Compiled Symbolic Equality Plans (`SymPlan`) -/

/-- Closedness check at binder depth `depth`: true iff `e` contains no loose BVars
    with index `>= depth`. -/
def isClosedAt (depth : Nat) : Expr → Bool
  | .bvar idx => Nat.blt idx depth
  | .sort _ => true
  | .const _ _ => true
  | .app fn arg => isClosedAt depth fn && isClosedAt depth arg
  | .lam ty body => isClosedAt depth ty && isClosedAt (depth + 1) body
  | .forallE ty body => isClosedAt depth ty && isClosedAt (depth + 1) body
  | .letE ty val body =>
    isClosedAt depth ty && isClosedAt depth val && isClosedAt (depth + 1) body
  | .lit _ => true
  | .proj _ _ e => isClosedAt depth e

/-- Single instruction of a compiled symbolic equality plan cached per
    `(tyExpr1, domExpr2)` pair. -/
inductive SymPlanOp where
  /-- Verify that `env1[i1]` and `env2[i2]` are identical bound arguments. -/
  | eqBVar : Nat → Nat → SymPlanOp
  /-- Verify that `env1[i1]` equals the closed constant template `e2`. -/
  | eqBVarLeftConst : Nat → Expr → SymPlanOp
  /-- Verify that the closed constant template `e1` equals `env2[i2]`. -/
  | eqBVarRightConst : Expr → Nat → SymPlanOp
  deriving BEq, Repr

/-- Compiled symbolic equality plan: compact list of environment-slot checks. -/
abbrev SymPlan := List SymPlanOp

/-- Helper emitting a right-side constant-vs-bvar plan when `e1` is closed and `i2 >= depth`. -/
def compileSymPlanRightBVar (depth : Nat) (e1 : Expr) (i2 : Nat) : Option SymPlan :=
  if !Nat.blt i2 depth && isClosedAt 0 e1 then
    some [.eqBVarRightConst e1 (i2 - depth)]
  else
    none

/-- Helper combining two optional sub-plans by concatenation. -/
def combineSymPlans (o1 o2 : Option SymPlan) : Option SymPlan :=
  match o1 with
  | none => none
  | some p1 =>
    match o2 with
    | none => none
    | some p2 => some (p1 ++ p2)

/-- Compile a structural symbolic equality plan for open type templates `(e1, e2)`
    at binder depth `depth`. Returns `none` whenever structural alignment fails,
    triggering fallback to full `lazyDefEq`. -/
def compileSymPlan (depth : Nat) (e1 e2 : Expr) : Option SymPlan :=
  match e1 with
  | .bvar i1 =>
    match e2 with
    | .bvar i2 =>
      if Nat.blt i1 depth && Nat.blt i2 depth then
        if i1 == i2 then some [] else none
      else if !Nat.blt i1 depth && !Nat.blt i2 depth then
        some [.eqBVar (i1 - depth) (i2 - depth)]
      else
        none
    | .sort _ =>
      if !Nat.blt i1 depth && isClosedAt 0 e2 then some [.eqBVarLeftConst (i1 - depth) e2] else none
    | .const _ _ =>
      if !Nat.blt i1 depth && isClosedAt 0 e2 then some [.eqBVarLeftConst (i1 - depth) e2] else none
    | .app _ _ =>
      if !Nat.blt i1 depth && isClosedAt 0 e2 then some [.eqBVarLeftConst (i1 - depth) e2] else none
    | .lam _ _ =>
      if !Nat.blt i1 depth && isClosedAt 0 e2 then some [.eqBVarLeftConst (i1 - depth) e2] else none
    | .forallE _ _ =>
      if !Nat.blt i1 depth && isClosedAt 0 e2 then some [.eqBVarLeftConst (i1 - depth) e2] else none
    | .letE _ _ _ =>
      if !Nat.blt i1 depth && isClosedAt 0 e2 then some [.eqBVarLeftConst (i1 - depth) e2] else none
    | .lit _ =>
      if !Nat.blt i1 depth && isClosedAt 0 e2 then some [.eqBVarLeftConst (i1 - depth) e2] else none
    | .proj _ _ _ =>
      if !Nat.blt i1 depth && isClosedAt 0 e2 then some [.eqBVarLeftConst (i1 - depth) e2] else none
  | .sort u1 =>
    match e2 with
    | .bvar i2 => compileSymPlanRightBVar depth e1 i2
    | .sort u2 => if Level.eqb u1 u2 then some [] else none
    | .const _ _ => none
    | .app _ _ => none
    | .lam _ _ => none
    | .forallE _ _ => none
    | .letE _ _ _ => none
    | .lit _ => none
    | .proj _ _ _ => none
  | .const n1 ls1 =>
    match e2 with
    | .bvar i2 => compileSymPlanRightBVar depth e1 i2
    | .sort _ => none
    | .const n2 ls2 => if n1 == n2 && lazyListLevelEqb ls1 ls2 then some [] else none
    | .app _ _ => none
    | .lam _ _ => none
    | .forallE _ _ => none
    | .letE _ _ _ => none
    | .lit _ => none
    | .proj _ _ _ => none
  | .lit l1 =>
    match e2 with
    | .bvar i2 => compileSymPlanRightBVar depth e1 i2
    | .sort _ => none
    | .const _ _ => none
    | .app _ _ => none
    | .lam _ _ => none
    | .forallE _ _ => none
    | .letE _ _ _ => none
    | .lit l2 => if lazyLitEqb l1 l2 then some [] else none
    | .proj _ _ _ => none
  | .app f1 a1 =>
    match e2 with
    | .bvar i2 => compileSymPlanRightBVar depth e1 i2
    | .sort _ => none
    | .const _ _ => none
    | .app f2 a2 => combineSymPlans (compileSymPlan depth f1 f2) (compileSymPlan depth a1 a2)
    | .lam _ _ => none
    | .forallE _ _ => none
    | .letE _ _ _ => none
    | .lit _ => none
    | .proj _ _ _ => none
  | .lam t1 b1 =>
    match e2 with
    | .bvar i2 => compileSymPlanRightBVar depth e1 i2
    | .sort _ => none
    | .const _ _ => none
    | .app _ _ => none
    | .lam t2 b2 => combineSymPlans (compileSymPlan depth t1 t2) (compileSymPlan (depth + 1) b1 b2)
    | .forallE _ _ => none
    | .letE _ _ _ => none
    | .lit _ => none
    | .proj _ _ _ => none
  | .forallE t1 b1 =>
    match e2 with
    | .bvar i2 => compileSymPlanRightBVar depth e1 i2
    | .sort _ => none
    | .const _ _ => none
    | .app _ _ => none
    | .lam _ _ => none
    | .forallE t2 b2 =>
      combineSymPlans (compileSymPlan depth t1 t2) (compileSymPlan (depth + 1) b1 b2)
    | .letE _ _ _ => none
    | .lit _ => none
    | .proj _ _ _ => none
  | .letE t1 v1 b1 =>
    match e2 with
    | .bvar i2 => compileSymPlanRightBVar depth e1 i2
    | .sort _ => none
    | .const _ _ => none
    | .app _ _ => none
    | .lam _ _ => none
    | .forallE _ _ => none
    | .letE t2 v2 b2 =>
      combineSymPlans
        (combineSymPlans (compileSymPlan depth t1 t2) (compileSymPlan depth v1 v2))
        (compileSymPlan (depth + 1) b1 b2)
    | .lit _ => none
    | .proj _ _ _ => none
  | .proj s1 k1 x1 =>
    match e2 with
    | .bvar i2 => compileSymPlanRightBVar depth e1 i2
    | .sort _ => none
    | .const _ _ => none
    | .app _ _ => none
    | .lam _ _ => none
    | .forallE _ _ => none
    | .letE _ _ _ => none
    | .lit _ => none
    | .proj s2 k2 x2 =>
      if s1 == s2 && k1 == k2 then
        compileSymPlan depth x1 x2
      else
        none

/-- Execute one symbolic plan check against `(env1, env2)` without allocation. -/
def symPlanOpCheck (env1 env2 : LazySubst) : SymPlanOp → Bool
  | .eqBVar i1 i2 =>
    match Expr.spineAt i1 env1 with
    | none => false
    | some v1 =>
      match Expr.spineAt i2 env2 with
      | none => false
      | some v2 => lazyExprEqb v1 v2
  | .eqBVarLeftConst i1 c2 =>
    match Expr.spineAt i1 env1 with
    | none => false
    | some v1 => lazyExprEqb v1 c2
  | .eqBVarRightConst c1 i2 =>
    match Expr.spineAt i2 env2 with
    | none => false
    | some v2 => lazyExprEqb c1 v2

/-- Execute a compiled `SymPlan` against flat substitution environments `(env1, env2)`. -/
def symPlanCheck (env1 env2 : LazySubst) : SymPlan → Bool
  | [] => true
  | op :: rest => symPlanOpCheck env1 env2 op && symPlanCheck env1 env2 rest

/-! ## 5. Free-BVar-Masked (`bvarMask`) Context-Reusable `infer` Cache -/

/-- Bit width of the 64-bit `bvarMask` cache tag. -/
def BVAR_MASK_BITS : Nat := 64

/-- Constructive 64-bit bitwise OR helper over natural-number bitmasks. -/
def maskOrAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    let bit := if a % 2 == 1 || b % 2 == 1 then 1 else 0
    bit + 2 * maskOrAux k (a / 2) (b / 2)

/-- 64-bit bitwise OR for free-BVar masks. -/
def maskOr64 (a b : Nat) : Nat :=
  maskOrAux BVAR_MASK_BITS a b

/-- Helper combining two optional 64-bit BVar masks via `maskOr64`. -/
def combineMask64 (o1 o2 : Option Nat) : Option Nat :=
  match o1 with
  | none => none
  | some m1 =>
    match o2 with
    | none => none
    | some m2 => some (maskOr64 m1 m2)

/-- Check whether `e` only references free BVars (with index `>= depth`) whose bit
    is set in `mask`. -/
def exprUsesOnlyMask (mask depth : Nat) : Expr → Bool
  | .bvar idx => if Nat.blt idx depth then true else maskBit mask (idx - depth)
  | .sort _ => true
  | .const _ _ => true
  | .app fn arg => exprUsesOnlyMask mask depth fn && exprUsesOnlyMask mask depth arg
  | .lam ty body =>
    exprUsesOnlyMask mask depth ty && exprUsesOnlyMask mask (depth + 1) body
  | .forallE ty body =>
    exprUsesOnlyMask mask depth ty && exprUsesOnlyMask mask (depth + 1) body
  | .letE ty val body =>
    exprUsesOnlyMask mask depth ty && exprUsesOnlyMask mask depth val &&
      exprUsesOnlyMask mask (depth + 1) body
  | .lit _ => true
  | .proj _ _ e => exprUsesOnlyMask mask depth e

/-- Compute the exact 64-bit free-BVar mask of `e` relative to binder depth `depth`.
    Returns `none` if `e` references any loose BVar index `>= 64` (cache bypass). -/
def exprBVarMask (depth : Nat) : Expr → Option Nat
  | .bvar idx =>
    if Nat.blt idx depth then
      some 0
    else if Nat.blt (idx - depth) BVAR_MASK_BITS then
      some (2 ^ (idx - depth))
    else
      none
  | .sort _ => some 0
  | .const _ _ => some 0
  | .lit _ => some 0
  | .app fn arg => combineMask64 (exprBVarMask depth fn) (exprBVarMask depth arg)
  | .lam ty body => combineMask64 (exprBVarMask depth ty) (exprBVarMask (depth + 1) body)
  | .forallE ty body => combineMask64 (exprBVarMask depth ty) (exprBVarMask (depth + 1) body)
  | .letE ty val body =>
    combineMask64
      (combineMask64 (exprBVarMask depth ty) (exprBVarMask depth val))
      (exprBVarMask (depth + 1) body)
  | .proj _ _ e => exprBVarMask depth e

/-- Two typing contexts `env1` and `env2` agree on all BVar indices selected by `mask`. -/
def ctxAgreeOnMask (mask : Nat) (env1 env2 : List Expr) : Prop :=
  ∀ i : Nat, maskBit mask i = true → ctxGet env1 i = ctxGet env2 i

/-- Constructive 64-bit runtime checker helper for `ctxAgreeOnMask`. -/
def ctxAgreeOnMaskBGo (mask : Nat) (env1 env2 : List Expr) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok := if maskBit mask k then lazyOptExprEqb (ctxGet env1 k) (ctxGet env2 k) else true
    ok && ctxAgreeOnMaskBGo mask env1 env2 k

/-- Constructive 64-bit runtime checker for `ctxAgreeOnMask` on indices `0..63`. -/
def ctxAgreeOnMaskB (mask : Nat) (env1 env2 : List Expr) : Bool :=
  ctxAgreeOnMaskBGo mask env1 env2 BVAR_MASK_BITS

/-- Closure condition ensuring every binder type reachable through `mask` in `ctx`
    only references BVars also included in `mask` (transitive dependency closure). -/
def ctxMaskClosed (mask : Nat) (ctx : List Expr) : Prop :=
  ∀ i ty, maskBit mask i = true → ctxGet ctx i = some ty →
    exprUsesOnlyMask mask 0 (Expr.lift (i + 1) 0 ty) = true

/-! ## 6. Giant Zero-Reset Arena Layout (`[300,000,000 .. 360,000,000) < K_HEAP_WORDS`) -/

/-- Exact kernel heap word count (`K_HEAP_WORDS = 2,143,450,496 < 2^31`) matching
    `KernelLower.lean`. -/
def LAZY_K_HEAP_WORDS : Nat := 2143450496

/-- Exclusive upper bound of legacy kernel tables below `OFF_LAZY_BASE`
    (`OFF_E_UMASK + E_COMMIT_CAP = 278,000,000 < 300,000,000`). -/
def LAZY_LEGACY_END : Nat := 300000000

/-- Wave 12-C Lazy Closure arena region `[300,000,000 .. 360,000,000)`:
    60,000,000 words (480 MB) strictly disjoint from legacy `[0 .. 300M)` and
    `OFF_EXP_E_MAP = 360,000,000 .. K_HEAP_WORDS`. -/
def OFF_LAZY_BASE : Nat := 300000000
def OFF_LAZY_LIMIT : Nat := 360000000

/-- 1. `OFF_C_PROP_PARAM_MASK`: `C_CAP = 2M` x 1 word (16 MB), per-constant 64-bit
    Prop-parameter bitmask for O(1) proof-argument skipping in `lazyDefEq`. -/
def LAZY_C_CAP : Nat := 2097152
def LAZY_C_STRIDE : Nat := 1
def OFF_C_PROP_PARAM_MASK : Nat := OFF_LAZY_BASE

/-- 2. `OFF_LAZY_ENV_SLOTS`: 8M x 2 words (134 MB), flat bump-allocated `LazyClo`
    environment frames (eliminates linked-list `V_ENV` and epoch wipes). -/
def LAZY_ENV_CAP : Nat := 8388608
def LAZY_ENV_STRIDE : Nat := 2
def OFF_LAZY_ENV_SLOTS : Nat := OFF_C_PROP_PARAM_MASK + LAZY_C_CAP * LAZY_C_STRIDE

/-- 3. `OFF_LAZY_LENV`: 1M x 2 words (16 MB), universe-level environment frames. -/
def LAZY_LENV_CAP : Nat := 1048576
def LAZY_LENV_STRIDE : Nat := 2
def OFF_LAZY_LENV : Nat := OFF_LAZY_ENV_SLOTS + LAZY_ENV_CAP * LAZY_ENV_STRIDE

/-- 4. `OFF_LAZY_LCTX`: 128K x 4 words (4 MB), local context entries. -/
def LAZY_LCTX_CAP : Nat := 131072
def LAZY_LCTX_STRIDE : Nat := 4
def OFF_LAZY_LCTX : Nat := OFF_LAZY_LENV + LAZY_LENV_CAP * LAZY_LENV_STRIDE

/-- 5. `OFF_LAZY_INF_CACHE`: 2M x 4 words (67 MB), free-BVar-masked `infer` cache. -/
def LAZY_INF_CAP : Nat := 2097152
def LAZY_INF_STRIDE : Nat := 4
def OFF_LAZY_INF_CACHE : Nat := OFF_LAZY_LCTX + LAZY_LCTX_CAP * LAZY_LCTX_STRIDE

/-- 6. `OFF_LAZY_WHNF_CACHE`: 2M x 4 words (67 MB), head-only call-by-need WHNF cache. -/
def LAZY_WHNF_CAP : Nat := 2097152
def LAZY_WHNF_STRIDE : Nat := 4
def OFF_LAZY_WHNF_CACHE : Nat := OFF_LAZY_INF_CACHE + LAZY_INF_CAP * LAZY_INF_STRIDE

/-- 7. `OFF_LAZY_DEQ_CACHE`: 1M x 4 words (33 MB), structural-first `lazyDefEq` memo. -/
def LAZY_DEQ_CAP : Nat := 1048576
def LAZY_DEQ_STRIDE : Nat := 4
def OFF_LAZY_DEQ_CACHE : Nat := OFF_LAZY_WHNF_CACHE + LAZY_WHNF_CAP * LAZY_WHNF_STRIDE

/-- 8. `OFF_LAZY_SYM_PLAN_IDX`: 1M x 2 words (16 MB), `(tyExpr1, domExpr2)` plan index. -/
def LAZY_SYM_IDX_CAP : Nat := 1048576
def LAZY_SYM_IDX_STRIDE : Nat := 2
def OFF_LAZY_SYM_PLAN_IDX : Nat := OFF_LAZY_DEQ_CACHE + LAZY_DEQ_CAP * LAZY_DEQ_STRIDE

/-- 9. `OFF_LAZY_SYM_PLAN_OPS`: 4M x 1 word (33 MB), compiled symbolic plan ops. -/
def LAZY_SYM_OPS_CAP : Nat := 4194304
def LAZY_SYM_OPS_STRIDE : Nat := 1
def OFF_LAZY_SYM_PLAN_OPS : Nat :=
  OFF_LAZY_SYM_PLAN_IDX + LAZY_SYM_IDX_CAP * LAZY_SYM_IDX_STRIDE

/-- 10. `OFF_LAZY_BVAR_MASK`: 4M x 1 word (33 MB), open-expr 64-bit `bvarMask` table. -/
def LAZY_BVAR_MASK_CAP : Nat := 4194304
def LAZY_BVAR_MASK_STRIDE : Nat := 1
def OFF_LAZY_BVAR_MASK : Nat :=
  OFF_LAZY_SYM_PLAN_OPS + LAZY_SYM_OPS_CAP * LAZY_SYM_OPS_STRIDE

/-- 11. `OFF_LAZY_DEFERRED_Q`: 64K x 4 words (2 MB), bounded deferred arg-pair queue
    scratch (`<= 6` pairs per active `lazyDefEq` frame). -/
def LAZY_DEFER_Q_CAP : Nat := 65536
def LAZY_DEFER_Q_STRIDE : Nat := 4
def OFF_LAZY_DEFERRED_Q : Nat :=
  OFF_LAZY_BVAR_MASK + LAZY_BVAR_MASK_CAP * LAZY_BVAR_MASK_STRIDE

/-- Exclusive end word of the Wave 12-C Lazy Closure arena (`353,215,232 < 360,000,000`). -/
def OFF_LAZY_END : Nat := OFF_LAZY_DEFERRED_Q + LAZY_DEFER_Q_CAP * LAZY_DEFER_Q_STRIDE

/-! ## 7. Accept-Only Declaration Checker and Dual-Engine Composition -/

/-- Boolean projection of the verified reference kernel `checkDecl`. -/
def lazyRefCheckDeclBool (fuel : Nat) (env : Env) (d : Decl) : Bool :=
  match checkDecl fuel env d with
  | .ok _ => true
  | .error _ => false

/-- Constructive declaration header and environment-commit precondition check
    shared by the Wave 12-C accept-only fast path. -/
def lazyCheckDeclHeader (env : Env) (d : Decl) : Bool :=
  Level.natListUnique d.levelParams &&
  Expr.levelParamsIn d.levelParams d.type &&
  Expr.constsIn d.deps d.type &&
  !env.contains d.name &&
  !d.deps.contains d.name &&
  d.deps.all (fun (dep : Nat) => env.contains dep) &&
  Nat.blt env.decls.length env.capacity

/-- Accept-only Wave 12-C lazy closure declaration checker (constructive).
    Returns `.accept` only when header, scoping, capacity, and fast-path typing
    succeed; returns `.fallback` on every other case (never rejects). -/
def lazyCheckDecl (fuel : Nat) (env : Env) (d : Decl) : LazyResult :=
  match fuel with
  | 0 => .fallback
  | 1 => .fallback
  | _ + 2 =>
    if !lazyCheckDeclHeader env d then
      .fallback
    else
      match d.type with
      | .sort uTy =>
        match d.value with
        | none => .accept
        | some v =>
          match v with
          | .sort uVal =>
            if Expr.levelParamsIn d.levelParams (.sort uVal) &&
               Expr.constsIn d.deps (.sort uVal) &&
               Level.equivalent uTy (.succ uVal) then
              .accept
            else
              .fallback
          | .bvar _ => .fallback
          | .const _ _ => .fallback
          | .app _ _ => .fallback
          | .lam _ _ => .fallback
          | .forallE _ _ => .fallback
          | .letE _ _ _ => .fallback
          | .lit _ => .fallback
          | .proj _ _ _ => .fallback
      | .bvar _ => .fallback
      | .const _ _ => .fallback
      | .app _ _ => .fallback
      | .lam _ _ => .fallback
      | .forallE _ _ => .fallback
      | .letE _ _ _ => .fallback
      | .lit _ => .fallback
      | .proj _ _ _ => .fallback

/-- Dual-engine accept-only wrapper: `.accept` commits immediately; `.fallback`
    delegates from scratch to the verified reference kernel `ref`. -/
def dualLazyCheck (fast : Env → Decl → LazyResult) (ref : Env → Decl → Bool)
    (env : Env) (d : Decl) : Bool :=
  match fast env d with
  | .accept => true
  | .fallback => ref env d

end Titanium.Kernel
