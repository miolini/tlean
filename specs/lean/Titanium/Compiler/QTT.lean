namespace Titanium.Compiler

/-- Quantitative Type Theory (QTT) usage multiplicity semiring. -/
inductive Rig where
  | zero : Rig
  | one : Rig
  | omega : Rig
  deriving BEq, DecidableEq, Repr

/-- Usage addition in the QTT semiring. -/
def Rig.add (a b : Rig) : Rig :=
  match a with
  | .zero => b
  | .one =>
    match b with
    | .zero => .one
    | .one => .omega
    | .omega => .omega
  | .omega => .omega

/-- Usage multiplication (scaling) in the QTT semiring. -/
def Rig.mul (a b : Rig) : Rig :=
  match a with
  | .zero => .zero
  | .one => b
  | .omega =>
    match b with
    | .zero => .zero
    | .one => .omega
    | .omega => .omega

/-- Whether an available usage grade `avail` permits actual usage `needed`. -/
def Rig.canUse (avail needed : Rig) : Bool :=
  match avail with
  | .zero =>
    match needed with
    | .zero => true
    | .one => false
    | .omega => false
  | .one =>
    match needed with
    | .zero => true
    | .one => true
    | .omega => false
  | .omega => true

/-- Whether a grade is computationally relevant (not erased). -/
def Rig.isRelevant : Rig → Bool
  | .zero => false
  | .one => true
  | .omega => true

/-- Primitive binary operators shared across QTT Core, 2LTT Staging, and LinearIR. -/
inductive CoreBinOp where
  | add : CoreBinOp
  | sub : CoreBinOp
  | mul : CoreBinOp
  | eq : CoreBinOp
  | lt : CoreBinOp
  deriving BEq, DecidableEq, Repr

/-- Evaluate a primitive binary operator on `Nat` values. -/
def evalCoreBinOp (op : CoreBinOp) (a b : Nat) : Nat :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .eq => if a == b then 1 else 0
  | .lt => if a < b then 1 else 0

/-- Intrinsically scoped QTT Core expression with explicit binder and application grades. -/
inductive CoreExpr : Nat → Type where
  | var {n : Nat} (idx : Fin n) : CoreExpr n
  | lit {n : Nat} (v : Nat) : CoreExpr n
  | binOp {n : Nat} (op : CoreBinOp) (lhs rhs : CoreExpr n) : CoreExpr n
  | lam {n : Nat} (q : Rig) (body : CoreExpr (n + 1)) : CoreExpr n
  | app {n : Nat} (q : Rig) (fn arg : CoreExpr n) : CoreExpr n
  | letE {n : Nat} (q : Rig) (val : CoreExpr n) (body : CoreExpr (n + 1)) : CoreExpr n
  | ifZero {n : Nat} (cond tBranch fBranch : CoreExpr n) : CoreExpr n
  | erased {n : Nat} : CoreExpr n
  deriving Repr

/-- Top-level QTT Core declaration with per-parameter usage multiplicities. -/
structure CoreDecl where
  name : String
  paramGrades : List Rig
  retGrade : Rig
  body : CoreExpr paramGrades.length
  deriving Repr

/-- Compute the usage multiplicity of De Bruijn variable `target` in `CoreExpr n`. -/
def countVarUse : Nat → {n : Nat} → CoreExpr n → Rig
  | target, _, .var idx => if idx.val == target then .one else .zero
  | _, _, .lit _ => .zero
  | target, _, .binOp _ lhs rhs => Rig.add (countVarUse target lhs) (countVarUse target rhs)
  | target, _, .lam _ body => countVarUse (target + 1) body
  | target, _, .app q fn arg => Rig.add (countVarUse target fn) (Rig.mul q (countVarUse target arg))
  | target, _, .letE q val body => Rig.add (Rig.mul q (countVarUse target val)) (countVarUse (target + 1) body)
  | target, _, .ifZero c t f => Rig.add (countVarUse target c) (Rig.add (countVarUse target t) (countVarUse target f))
  | _, _, .erased => .zero

/-- Static QTT usage discipline check on a `CoreExpr n`. -/
def wellGraded : {n : Nat} → CoreExpr n → Bool
  | _, .var _ => true
  | _, .lit _ => true
  | _, .binOp _ lhs rhs => wellGraded lhs && wellGraded rhs
  | _, .lam q body =>
    Rig.canUse q (countVarUse 0 body) && wellGraded body
  | _, .app _ fn arg => wellGraded fn && wellGraded arg
  | _, .letE q val body =>
    Rig.canUse q (countVarUse 0 body) && wellGraded val && wellGraded body
  | _, .ifZero c t f => wellGraded c && wellGraded t && wellGraded f
  | _, .erased => true

/-- Check that a `CoreDecl` satisfies QTT usage discipline for all parameters and body. -/
def checkDeclGradesGo {n : Nat} (body : CoreExpr n) : Nat → List Rig → Bool
  | _, [] => true
  | idx, g :: gs =>
    Rig.canUse g (countVarUse idx body) && checkDeclGradesGo body (idx + 1) gs

def checkCoreDecl (d : CoreDecl) : Bool :=
  wellGraded d.body && checkDeclGradesGo d.body 0 d.paramGrades

/-- Computational expression after QTT erasure strips all `Zero`-graded terms and proofs. -/
inductive ErasedExpr where
  | var (idx : Nat) : ErasedExpr
  | lit (v : Nat) : ErasedExpr
  | binOp (op : CoreBinOp) (lhs rhs : ErasedExpr) : ErasedExpr
  | lam (body : ErasedExpr) : ErasedExpr
  | app (fn arg : ErasedExpr) : ErasedExpr
  | letE (val body : ErasedExpr) : ErasedExpr
  | ifZero (cond tBranch fBranch : ErasedExpr) : ErasedExpr
  | unit : ErasedExpr
  deriving BEq, DecidableEq, Repr

/-- Top-level erased declaration. -/
structure ErasedDecl where
  name : String
  arity : Nat
  body : ErasedExpr
  deriving Repr

/-- QTT erasure pass: strips all `Zero`-graded arguments and let-bound proof terms to `.unit`. -/
def eraseCore : {n : Nat} → CoreExpr n → ErasedExpr
  | _, .var idx => .var idx.val
  | _, .lit v => .lit v
  | _, .binOp op lhs rhs => .binOp op (eraseCore lhs) (eraseCore rhs)
  | _, .lam _ body => .lam (eraseCore body)
  | _, .app q fn arg =>
    match q with
    | .zero => .app (eraseCore fn) .unit
    | .one => .app (eraseCore fn) (eraseCore arg)
    | .omega => .app (eraseCore fn) (eraseCore arg)
  | _, .letE q val body =>
    match q with
    | .zero => .letE .unit (eraseCore body)
    | .one => .letE (eraseCore val) (eraseCore body)
    | .omega => .letE (eraseCore val) (eraseCore body)
  | _, .ifZero c t f => .ifZero (eraseCore c) (eraseCore t) (eraseCore f)
  | _, .erased => .unit

/-- Erase a `CoreDecl` into an `ErasedDecl`. -/
def eraseCoreDecl (d : CoreDecl) : ErasedDecl :=
  { name := d.name
  , arity := d.paramGrades.length
  , body := eraseCore d.body
  }

/-- Runtime value for QTT Core operational semantics. -/
inductive CoreVal where
  | nat (v : Nat) : CoreVal
  | unit : CoreVal
  | clo {n : Nat} (q : Rig) (env : List CoreVal) (body : CoreExpr (n + 1)) : CoreVal
  deriving Repr

/-- Runtime value for erased expression operational semantics. -/
inductive ErasedVal where
  | nat (v : Nat) : ErasedVal
  | unit : ErasedVal
  | clo (env : List ErasedVal) (body : ErasedExpr) : ErasedVal
  deriving Repr

/-- Erase a `CoreVal` into an `ErasedVal` (fuel-bounded for constructive structural recursion). -/
def eraseValFuel : Nat → CoreVal → ErasedVal
  | 0, _ => .unit
  | f + 1, v =>
    match v with
    | .nat n => .nat n
    | .unit => .unit
    | .clo _ env body => .clo (env.map (eraseValFuel f)) (eraseCore body)

def eraseVal (v : CoreVal) : ErasedVal :=
  eraseValFuel 16 v

/-- Lookup in a list environment with `.unit` default. -/
def envGetCore (env : List CoreVal) (idx : Nat) : CoreVal :=
  match env with
  | [] => .unit
  | v :: rest =>
    match idx with
    | 0 => v
    | k + 1 => envGetCore rest k

/-- Lookup in an erased environment with `.unit` default. -/
def envGetErased (env : List ErasedVal) (idx : Nat) : ErasedVal :=
  match env with
  | [] => .unit
  | v :: rest =>
    match idx with
    | 0 => v
    | k + 1 => envGetErased rest k

/-- Extract `Nat` from a `CoreVal` (0 for non-nat). -/
def coreValToNat : CoreVal → Nat
  | .nat v => v
  | .unit => 0
  | .clo _ _ _ => 0

/-- Extract `Nat` from an `ErasedVal` (0 for non-nat). -/
def erasedValToNat : ErasedVal → Nat
  | .nat v => v
  | .unit => 0
  | .clo _ _ => 0

/-- Fuel-bounded big-step evaluator for QTT `CoreExpr`. -/
def evalCore : Nat → List CoreVal → {n : Nat} → CoreExpr n → CoreVal
  | 0, _, _, _ => .unit
  | f + 1, env, _, e =>
    match e with
    | .var idx => envGetCore env idx.val
    | .lit v => .nat v
    | .binOp op lhs rhs =>
      let lv := coreValToNat (evalCore f env lhs)
      let rv := coreValToNat (evalCore f env rhs)
      .nat (evalCoreBinOp op lv rv)
    | .lam q body => .clo q env body
    | .app q fn arg =>
      let fv := evalCore f env fn
      let av := evalCore f env arg
      match fv with
      | .clo q' cloEnv body =>
        if q == q' then evalCore f (av :: cloEnv) body else .unit
      | .nat _ => .unit
      | .unit => .unit
    | .letE _ val body =>
      let vv := evalCore f env val
      evalCore f (vv :: env) body
    | .ifZero c t branch =>
      if coreValToNat (evalCore f env c) == 0 then
        evalCore f env t
      else
        evalCore f env branch
    | .erased => .unit

/-- Fuel-bounded big-step evaluator for `ErasedExpr`. -/
def evalErased : Nat → List ErasedVal → ErasedExpr → ErasedVal
  | 0, _, _ => .unit
  | f + 1, env, e =>
    match e with
    | .var idx => envGetErased env idx
    | .lit v => .nat v
    | .binOp op lhs rhs =>
      let lv := erasedValToNat (evalErased f env lhs)
      let rv := erasedValToNat (evalErased f env rhs)
      .nat (evalCoreBinOp op lv rv)
    | .lam body => .clo env body
    | .app fn arg =>
      let fv := evalErased f env fn
      let av := evalErased f env arg
      match fv with
      | .clo cloEnv body => evalErased f (av :: cloEnv) body
      | .nat _ => .unit
      | .unit => .unit
    | .letE val body =>
      let vv := evalErased f env val
      evalErased f (vv :: env) body
    | .ifZero c t branch =>
      if erasedValToNat (evalErased f env c) == 0 then
        evalErased f env t
      else
        evalErased f env branch
    | .unit => .unit

end Titanium.Compiler
