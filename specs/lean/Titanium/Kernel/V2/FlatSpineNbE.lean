import Titanium.Kernel.V2.Arena

namespace Titanium.Kernel.V2

/-!
# TitaniumLEAN v2 (0.2.0) Unified Flat-Spine Hash-Consed NbE Kernel

Constructive (0-axiom, 0-unsafe, Stage-2 self-host safe) specification of the
single unified v2 kernel over the 32-bit segmented arena (`Arena.lean`):
- Normalized universe levels (`V2Level`)
- 16-byte `Expr` DAG + parse-time 64-bit `ExprInfo` free-bvar bitmasks
- Flat-spine `V2Val` domain (`vApp head args`, `vErased` Prop singleton, trimmed closures)
- Static proof-argument bitmask (`pmask`) + `vErased` elimination guard
- Non-Prop structural eta conversion (`v2TryStructEta`)
- Unified `v2Eval`, `v2Apply`, `v2Whnf`, `v2IsDefEq`, `v2InferType`, `v2CheckDecl`
- Pure IR-emission descriptor table (`v2KernelSpecs`) for `LinearIR` / `LowerMLIR`
-/

/-! ### 1. Normalized Universe Levels -/

/-- Universe level representation for the v2 kernel. -/
inductive V2Level where
  | zero
  | succ (l : V2Level)
  | max (a b : V2Level)
  | imax (a b : V2Level)
  | param (p : Nat)

/-- Constructive structural equality on `V2Level` (0 axioms, non-overlapping matches). -/
def v2LevelEq : V2Level → V2Level → Bool
  | l1, l2 =>
    match l1 with
    | .zero =>
      match l2 with
      | .zero => true
      | .succ _ => false
      | .max _ _ => false
      | .imax _ _ => false
      | .param _ => false
    | .succ a =>
      match l2 with
      | .zero => false
      | .succ b => v2LevelEq a b
      | .max _ _ => false
      | .imax _ _ => false
      | .param _ => false
    | .max a1 b1 =>
      match l2 with
      | .zero => false
      | .succ _ => false
      | .max a2 b2 => v2LevelEq a1 a2 && v2LevelEq b1 b2
      | .imax _ _ => false
      | .param _ => false
    | .imax a1 b1 =>
      match l2 with
      | .zero => false
      | .succ _ => false
      | .max _ _ => false
      | .imax a2 b2 => v2LevelEq a1 a2 && v2LevelEq b1 b2
      | .param _ => false
    | .param p1 =>
      match l2 with
      | .zero => false
      | .succ _ => false
      | .max _ _ => false
      | .imax _ _ => false
      | .param p2 => p1 == p2

/-- Constructive equality on `List V2Level` (0 axioms). -/
def v2LevelListEq : List V2Level → List V2Level → Bool
  | xs, ys =>
    match xs with
    | [] =>
      match ys with
      | [] => true
      | _ :: _ => false
    | x :: xr =>
      match ys with
      | [] => false
      | y :: yr => v2LevelEq x y && v2LevelListEq xr yr

/-- Normalized `max` constructor on `V2Level` (0 axioms). -/
def v2LevelMax (a b : V2Level) : V2Level :=
  if v2LevelEq a b then a
  else
    match a with
    | .zero => b
    | .succ _ =>
      match b with
      | .zero => a
      | .succ _ => .max a b
      | .max _ _ => .max a b
      | .imax _ _ => .max a b
      | .param _ => .max a b
    | .max _ _ =>
      match b with
      | .zero => a
      | .succ _ => .max a b
      | .max _ _ => .max a b
      | .imax _ _ => .max a b
      | .param _ => .max a b
    | .imax _ _ =>
      match b with
      | .zero => a
      | .succ _ => .max a b
      | .max _ _ => .max a b
      | .imax _ _ => .max a b
      | .param _ => .max a b
    | .param _ =>
      match b with
      | .zero => a
      | .succ _ => .max a b
      | .max _ _ => .max a b
      | .imax _ _ => .max a b
      | .param _ => .max a b

/-- Helper for `v2LevelIMax` when `b` is neither `.zero` nor `.succ`. -/
def v2LevelIMaxNonSucc (a b : V2Level) : V2Level :=
  if v2LevelEq a b then b
  else
    match a with
    | .zero => b
    | .succ _ => .imax a b
    | .max _ _ => .imax a b
    | .imax _ _ => .imax a b
    | .param _ => .imax a b

/-- Normalized `imax` constructor on `V2Level` (0 axioms). -/
def v2LevelIMax (a b : V2Level) : V2Level :=
  match b with
  | .zero => .zero
  | .succ _ => v2LevelMax a b
  | .max _ _ => v2LevelIMaxNonSucc a b
  | .imax _ _ => v2LevelIMaxNonSucc a b
  | .param _ => v2LevelIMaxNonSucc a b

/-! ### 2. 16-Byte Expression DAG & `ExprInfo` -/

def V2_EXPR_BVAR : Nat := 0
def V2_EXPR_SORT : Nat := 1
def V2_EXPR_CONST : Nat := 2
def V2_EXPR_APP : Nat := 3
def V2_EXPR_LAM : Nat := 4
def V2_EXPR_PI : Nat := 5
def V2_EXPR_LET : Nat := 6
def V2_EXPR_LIT_NAT : Nat := 7
def V2_EXPR_PROJ : Nat := 8

/-- Core expression AST for the unified v2 kernel (0 axioms). -/
inductive V2Expr where
  | bvar (idx : Nat)
  | sort (lvl : V2Level)
  | const (cid : Nat) (lvls : List V2Level)
  | app (fn arg : V2Expr)
  | lam (dom body : V2Expr)
  | pi (dom body : V2Expr)
  | letE (ty val body : V2Expr)
  | litNat (n : Nat)
  | proj (ind fieldIdx : Nat) (structExpr : V2Expr)

/-- Constructive structural equality on `V2Expr` (0 axioms, non-overlapping matches). -/
def v2ExprEq : V2Expr → V2Expr → Bool
  | .bvar i1, e2 =>
    match e2 with
    | .bvar i2 => i1 == i2
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .pi _ _ => false
    | .letE _ _ _ => false
    | .litNat _ => false
    | .proj _ _ _ => false
  | .sort u1, e2 =>
    match e2 with
    | .bvar _ => false
    | .sort u2 => v2LevelEq u1 u2
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .pi _ _ => false
    | .letE _ _ _ => false
    | .litNat _ => false
    | .proj _ _ _ => false
  | .const c1 l1, e2 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const c2 l2 => (c1 == c2) && v2LevelListEq l1 l2
    | .app _ _ => false
    | .lam _ _ => false
    | .pi _ _ => false
    | .letE _ _ _ => false
    | .litNat _ => false
    | .proj _ _ _ => false
  | .app f1 a1, e2 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app f2 a2 => v2ExprEq f1 f2 && v2ExprEq a1 a2
    | .lam _ _ => false
    | .pi _ _ => false
    | .letE _ _ _ => false
    | .litNat _ => false
    | .proj _ _ _ => false
  | .lam d1 b1, e2 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam d2 b2 => v2ExprEq d1 d2 && v2ExprEq b1 b2
    | .pi _ _ => false
    | .letE _ _ _ => false
    | .litNat _ => false
    | .proj _ _ _ => false
  | .pi d1 b1, e2 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .pi d2 b2 => v2ExprEq d1 d2 && v2ExprEq b1 b2
    | .letE _ _ _ => false
    | .litNat _ => false
    | .proj _ _ _ => false
  | .letE t1 v1 b1, e2 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .pi _ _ => false
    | .letE t2 v2 b2 => v2ExprEq t1 t2 && v2ExprEq v1 v2 && v2ExprEq b1 b2
    | .litNat _ => false
    | .proj _ _ _ => false
  | .litNat n1, e2 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .pi _ _ => false
    | .letE _ _ _ => false
    | .litNat n2 => n1 == n2
    | .proj _ _ _ => false
  | .proj i1 f1 s1, e2 =>
    match e2 with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .pi _ _ => false
    | .letE _ _ _ => false
    | .litNat _ => false
    | .proj i2 f2 s2 => (i1 == i2) && (f1 == f2) && v2ExprEq s1 s2

/-- Parse-time 64-bit `ExprInfo` metadata (62-bit free-bvar mask + `over` + `shared`). -/
structure V2ExprInfo where
  bvarMask62 : Nat
  over : Bool
  shared : Bool

def V2_INFO_MASK_BITS : Nat := 62

/-- Constructive bit test for bit `i` of `mask`. -/
def v2HasBit (mask i : Nat) : Bool :=
  (mask / 2 ^ i) % 2 == 1

/-- Constructive bitwise OR on the low `k` bits. -/
def v2MaskOrBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    let bit := if a % 2 == 1 || b % 2 == 1 then 1 else 0
    bit + 2 * v2MaskOrBits k (a / 2) (b / 2)

/-- Compute `(bvarMask62, over)` for a `V2Expr`. -/
def v2ExprInfoCore : V2Expr → Nat × Bool
  | .bvar idx =>
    if Nat.blt idx V2_INFO_MASK_BITS then (2 ^ idx, false) else (0, true)
  | .sort _ => (0, false)
  | .const _ _ => (0, false)
  | .litNat _ => (0, false)
  | .app fn arg =>
    let p1 := v2ExprInfoCore fn
    let p2 := v2ExprInfoCore arg
    (v2MaskOrBits V2_INFO_MASK_BITS p1.1 p2.1, p1.2 || p2.2)
  | .lam dom body =>
    let p1 := v2ExprInfoCore dom
    let p2 := v2ExprInfoCore body
    (v2MaskOrBits V2_INFO_MASK_BITS p1.1 (p2.1 / 2), p1.2 || p2.2)
  | .pi dom body =>
    let p1 := v2ExprInfoCore dom
    let p2 := v2ExprInfoCore body
    (v2MaskOrBits V2_INFO_MASK_BITS p1.1 (p2.1 / 2), p1.2 || p2.2)
  | .letE ty val body =>
    let p1 := v2ExprInfoCore ty
    let p2 := v2ExprInfoCore val
    let p3 := v2ExprInfoCore body
    let m12 := v2MaskOrBits V2_INFO_MASK_BITS p1.1 p2.1
    (v2MaskOrBits V2_INFO_MASK_BITS m12 (p3.1 / 2), p1.2 || p2.2 || p3.2)
  | .proj _ _ s => v2ExprInfoCore s

/-- Compute `V2ExprInfo` from expression `e` and reference count `refCount`. -/
def v2ExprInfoOf (e : V2Expr) (refCount : Nat) : V2ExprInfo :=
  let core := v2ExprInfoCore e
  { bvarMask62 := core.1
    over := core.2
    shared := Nat.ble 2 refCount }

/-- Free-variable-trimmed capture via `mask` (0 axioms). -/
def v2GatherByMask {α : Type} : Nat → List α → List α
  | _, [] => []
  | mask, v :: rest =>
    if mask % 2 == 1 then
      v :: v2GatherByMask (mask / 2) rest
    else
      v2GatherByMask (mask / 2) rest

/-- Construct a 16-byte arena node payload for an expression or value node. -/
def encodeNode16 (tag aux w1 w2 w3 : Nat) : PackedNode16 :=
  { tag := tag, aux := aux, w1 := w1, w2 := w2, w3 := w3 }

/-! ### 3. Flat-Spine Value Domain (`V2Val`) -/

def V2_VAL_SORT : Nat := 0
def V2_VAL_LOCAL : Nat := 1
def V2_VAL_CONST : Nat := 2
def V2_VAL_APP : Nat := 3
def V2_VAL_LAM : Nat := 4
def V2_VAL_PI : Nat := 5
def V2_VAL_PROJ : Nat := 6
def V2_VAL_LIT_NAT : Nat := 7
def V2_VAL_ERASED : Nat := 8

/-- Unified v2 flat-spine NbE value domain (0 axioms, no `mutual`). -/
inductive V2Val where
  | vSort (lvl : V2Level)
  | vLocal (sameDomIdx : Nat) (dom : V2Val)
  | vConst (cid : Nat) (lvls : List V2Level)
  | vApp (head : V2Val) (args : List V2Val)
  | vLam (body : V2Expr) (captured : List V2Val)
  | vPi (dom : V2Val) (body : V2Expr) (captured : List V2Val)
  | vProj (ind fieldIdx : Nat) (structVal : V2Val)
  | vLitNat (n : Nat)
  | vErased

/-- Return the canonical discriminant tag (`0..8`) of a `V2Val`. -/
def v2ValTag : V2Val → Nat
  | .vSort _ => V2_VAL_SORT
  | .vLocal _ _ => V2_VAL_LOCAL
  | .vConst _ _ => V2_VAL_CONST
  | .vApp _ _ => V2_VAL_APP
  | .vLam _ _ => V2_VAL_LAM
  | .vPi _ _ _ => V2_VAL_PI
  | .vProj _ _ _ => V2_VAL_PROJ
  | .vLitNat _ => V2_VAL_LIT_NAT
  | .vErased => V2_VAL_ERASED

/-- Helper for fuel-bounded structural equality on `List V2Val` (0 axioms). -/
def v2ValListEqWith (eqFn : V2Val → V2Val → Bool) : List V2Val → List V2Val → Bool
  | xs, ys =>
    match xs with
    | [] =>
      match ys with
      | [] => true
      | _ :: _ => false
    | x :: xr =>
      match ys with
      | [] => false
      | y :: yr => eqFn x y && v2ValListEqWith eqFn xr yr

/-- Fuel-bounded structural equality on `V2Val` (0 axioms, non-overlapping matches). -/
def v2ValEqFuel : Nat → V2Val → V2Val → Bool
  | 0, _, _ => false
  | f + 1, a, b =>
    match a with
    | .vSort u1 =>
      match b with
      | .vSort u2 => v2LevelEq u1 u2
      | .vLocal _ _ => false
      | .vConst _ _ => false
      | .vApp _ _ => false
      | .vLam _ _ => false
      | .vPi _ _ _ => false
      | .vProj _ _ _ => false
      | .vLitNat _ => false
      | .vErased => false
    | .vLocal i1 d1 =>
      match b with
      | .vSort _ => false
      | .vLocal i2 d2 => (i1 == i2) && v2ValEqFuel f d1 d2
      | .vConst _ _ => false
      | .vApp _ _ => false
      | .vLam _ _ => false
      | .vPi _ _ _ => false
      | .vProj _ _ _ => false
      | .vLitNat _ => false
      | .vErased => false
    | .vConst c1 l1 =>
      match b with
      | .vSort _ => false
      | .vLocal _ _ => false
      | .vConst c2 l2 => (c1 == c2) && v2LevelListEq l1 l2
      | .vApp _ _ => false
      | .vLam _ _ => false
      | .vPi _ _ _ => false
      | .vProj _ _ _ => false
      | .vLitNat _ => false
      | .vErased => false
    | .vApp h1 a1 =>
      match b with
      | .vSort _ => false
      | .vLocal _ _ => false
      | .vConst _ _ => false
      | .vApp h2 a2 => v2ValEqFuel f h1 h2 && v2ValListEqWith (v2ValEqFuel f) a1 a2
      | .vLam _ _ => false
      | .vPi _ _ _ => false
      | .vProj _ _ _ => false
      | .vLitNat _ => false
      | .vErased => false
    | .vLam b1 c1 =>
      match b with
      | .vSort _ => false
      | .vLocal _ _ => false
      | .vConst _ _ => false
      | .vApp _ _ => false
      | .vLam b2 c2 => v2ExprEq b1 b2 && v2ValListEqWith (v2ValEqFuel f) c1 c2
      | .vPi _ _ _ => false
      | .vProj _ _ _ => false
      | .vLitNat _ => false
      | .vErased => false
    | .vPi d1 b1 c1 =>
      match b with
      | .vSort _ => false
      | .vLocal _ _ => false
      | .vConst _ _ => false
      | .vApp _ _ => false
      | .vLam _ _ => false
      | .vPi d2 b2 c2 =>
        v2ValEqFuel f d1 d2 && v2ExprEq b1 b2 && v2ValListEqWith (v2ValEqFuel f) c1 c2
      | .vProj _ _ _ => false
      | .vLitNat _ => false
      | .vErased => false
    | .vProj i1 f1 s1 =>
      match b with
      | .vSort _ => false
      | .vLocal _ _ => false
      | .vConst _ _ => false
      | .vApp _ _ => false
      | .vLam _ _ => false
      | .vPi _ _ _ => false
      | .vProj i2 f2 s2 => (i1 == i2) && (f1 == f2) && v2ValEqFuel f s1 s2
      | .vLitNat _ => false
      | .vErased => false
    | .vLitNat n1 =>
      match b with
      | .vSort _ => false
      | .vLocal _ _ => false
      | .vConst _ _ => false
      | .vApp _ _ => false
      | .vLam _ _ => false
      | .vPi _ _ _ => false
      | .vProj _ _ _ => false
      | .vLitNat n2 => n1 == n2
      | .vErased => false
    | .vErased =>
      match b with
      | .vSort _ => false
      | .vLocal _ _ => false
      | .vConst _ _ => false
      | .vApp _ _ => false
      | .vLam _ _ => false
      | .vPi _ _ _ => false
      | .vProj _ _ _ => false
      | .vLitNat _ => false
      | .vErased => true

/-! ### 4. Proof-Irrelevance Masking (`vErased`) & Structure Eta -/

def V2_PMASK_BITS : Nat := 56

/-- Replace statically masked `Prop` arguments (`pos < 56` and bit `pos` set in `pmask`)
    with the singleton `.vErased` value so `VAL_HT` hash-conses proof-irrelevant terms. -/
def v2MaskPropArgsAux (pmask : Nat) : Nat → List V2Val → List V2Val
  | _, [] => []
  | pos, v :: rest =>
    let masked :=
      if Nat.blt pos V2_PMASK_BITS && v2HasBit pmask pos then
        V2Val.vErased
      else
        v
    masked :: v2MaskPropArgsAux pmask (pos + 1) rest

/-- Apply static `pmask` proof erasure to an argument spine. -/
def v2MaskPropArgs (pmask : Nat) (args : List V2Val) : List V2Val :=
  v2MaskPropArgsAux pmask 0 args

/-- Elimination guard: eliminating `.vErased` in `Proj` or `Rec` is strictly rejected (0 axioms). -/
def v2ErasedElimSafe (v : V2Val) : Bool :=
  match v with
  | .vSort _ => true
  | .vLocal _ _ => true
  | .vConst _ _ => true
  | .vApp _ _ => true
  | .vLam _ _ => true
  | .vPi _ _ _ => true
  | .vProj _ _ _ => true
  | .vLitNat _ => true
  | .vErased => false

/-- Structure metadata registered in the v2 environment. -/
structure V2StructInfo where
  indCid : Nat
  ctorCid : Nat
  numParams : Nat
  numFields : Nat
  isProp : Bool

/-- Constant declaration entry in the v2 environment. -/
structure V2ConstDecl where
  cid : Nat
  ty : V2Expr
  val : Option V2Expr
  isDef : Bool
  pmask : Nat

/-- Committed `omega`-graded v2 kernel environment paired with its segmented arena. -/
structure V2Env where
  decls : List V2ConstDecl
  structs : List V2StructInfo
  arena : SegArena

/-- Empty v2 kernel environment. -/
def V2Env.empty : V2Env :=
  { decls := [], structs := [], arena := SegArena.empty }

/-- Helper for constant declaration lookup by `cid`. -/
def v2LookupDeclAux (cid : Nat) (decls : List V2ConstDecl) : Option V2ConstDecl :=
  match decls with
  | [] => none
  | d :: ds => if d.cid == cid then some d else v2LookupDeclAux cid ds

/-- Look up a constant declaration by `cid`. -/
def V2Env.lookupDecl (env : V2Env) (cid : Nat) : Option V2ConstDecl :=
  v2LookupDeclAux cid env.decls

/-- Helper for structure lookup by constructor `ctorCid`. -/
def v2LookupStructByCtorAux (ctorCid : Nat) (structs : List V2StructInfo) : Option V2StructInfo :=
  match structs with
  | [] => none
  | s :: ss => if s.ctorCid == ctorCid then some s else v2LookupStructByCtorAux ctorCid ss

/-- Look up a structure by its constructor `ctorCid`. -/
def V2Env.lookupStructByCtor (env : V2Env) (ctorCid : Nat) : Option V2StructInfo :=
  v2LookupStructByCtorAux ctorCid env.structs

/-- Helper for structure lookup by inductive `indCid`. -/
def v2LookupStructByIndAux (indCid : Nat) (structs : List V2StructInfo) : Option V2StructInfo :=
  match structs with
  | [] => none
  | s :: ss => if s.indCid == indCid then some s else v2LookupStructByIndAux indCid ss

/-- Look up a structure by its inductive `indCid`. -/
def V2Env.lookupStructByInd (env : V2Env) (indCid : Nat) : Option V2StructInfo :=
  v2LookupStructByIndAux indCid env.structs

/-- Monotonically add a verified declaration and commit the segmented arena snapshot. -/
def V2Env.addDecl (env : V2Env) (d : V2ConstDecl) : V2Env :=
  { decls := env.decls ++ [d]
    structs := env.structs
    arena := env.arena.commitSnapshot }

/-- Check whether `v` is eligible as the neutral/other side of non-Prop structure eta. -/
def v2StructEtaOtherOk (v : V2Val) : Bool :=
  match v with
  | .vLocal _ _ => true
  | .vConst _ _ => true
  | .vApp _ _ => true
  | .vProj _ _ _ => true
  | .vSort _ => false
  | .vLam _ _ => false
  | .vPi _ _ _ => false
  | .vLitNat _ => false
  | .vErased => false

/-- Build the list of `(field_i, vProj ind i other)` obligation pairs for `i = 0 .. count - 1`. -/
def v2StructEtaPairsAux (ind numParams : Nat) (args : List V2Val) (other : V2Val) :
    Nat → Nat → List (V2Val × V2Val)
  | _, 0 => []
  | i, r + 1 =>
    let lhs :=
      match v2ListGet args (numParams + i) with
      | some v => v
      | none => V2Val.vErased
    (lhs, V2Val.vProj ind i other) ::
      v2StructEtaPairsAux ind numParams args other (i + 1) r

/-- Attempt non-Prop structure eta between constructor application `a` and `other`.
    Returns `some pairs` iff `a = vApp (vConst ctor _) args` for a non-Prop structure
    with `args.length == numParams + numFields` and `v2StructEtaOtherOk other = true`. -/
def v2TryStructEta (env : V2Env) (a other : V2Val) : Option (List (V2Val × V2Val)) :=
  if !v2StructEtaOtherOk other then
    none
  else
    match a with
    | .vApp head args =>
      match head with
      | .vConst ctor _ =>
        match env.lookupStructByCtor ctor with
        | some si =>
          if !si.isProp && (args.length == si.numParams + si.numFields) then
            some (v2StructEtaPairsAux si.indCid si.numParams args other 0 si.numFields)
          else
            none
        | none => none
      | .vSort _ => none
      | .vLocal _ _ => none
      | .vApp _ _ => none
      | .vLam _ _ => none
      | .vPi _ _ _ => none
      | .vProj _ _ _ => none
      | .vLitNat _ => none
      | .vErased => none
    | .vSort _ => none
    | .vLocal _ _ => none
    | .vConst _ _ => none
    | .vLam _ _ => none
    | .vPi _ _ _ => none
    | .vProj _ _ _ => none
    | .vLitNat _ => none
    | .vErased => none

/-! ### 5. Unified Fuel-Bounded NbE Engine (`eval`, `apply`, `whnf`, `isDefEq`, `inferType`, `checkDecl`) -/

/-- Count how many open binders in `doms` share the identical domain value `dom`. -/
def v2CountSameDom (fuel : Nat) (dom : V2Val) (doms : List V2Val) : Nat :=
  match doms with
  | [] => 0
  | d :: rest => (if v2ValEqFuel fuel d dom then 1 else 0) + v2CountSameDom fuel dom rest

/-- Type-counted canonical local constructor (`mkLocal`). -/
def v2MkLocal (fuel : Nat) (doms : List V2Val) (dom : V2Val) : V2Val :=
  .vLocal (v2CountSameDom fuel dom doms) dom

/-- Peel a nested `.app` spine into `(head, args)` (0 axioms, non-overlapping match). -/
def v2PeelAppAux : V2Expr → List V2Expr → V2Expr × List V2Expr
  | e, acc =>
    match e with
    | .app f a => v2PeelAppAux f (a :: acc)
    | .bvar i => (.bvar i, acc)
    | .sort u => (.sort u, acc)
    | .const c ls => (.const c ls, acc)
    | .lam d b => (.lam d b, acc)
    | .pi d b => (.pi d b, acc)
    | .letE t v b => (.letE t v b, acc)
    | .litNat n => (.litNat n, acc)
    | .proj i f s => (.proj i f s, acc)

/-- Peel an application spine into `(head, args)` in left-to-right order. -/
def v2PeelApp (e : V2Expr) : V2Expr × List V2Expr :=
  v2PeelAppAux e []

/-- Evaluate a list of argument expressions using evaluator `ev` (0 axioms). -/
def v2EvalArgsWith (ev : V2Expr → Option V2Val) (args : List V2Expr) : Option (List V2Val) :=
  match args with
  | [] => some []
  | a :: rest =>
    match ev a with
    | none => none
    | some av =>
      match v2EvalArgsWith ev rest with
      | none => none
      | some rv => some (av :: rv)

/-- Apply a flat-spine value `fn` to `args` using body evaluator `evBody` (0 axioms). -/
def v2ApplyWith (evBody : List V2Val → V2Expr → Option V2Val) :
    Nat → V2Val → List V2Val → Option V2Val
  | fuel, fn, args =>
    match fuel with
    | 0 =>
      match args with
      | [] => some fn
      | _ :: _ => none
    | f + 1 =>
      match args with
      | [] => some fn
      | a :: rest =>
        match fn with
        | .vLam body cap =>
          match evBody (a :: cap) body with
          | some res => v2ApplyWith evBody f res rest
          | none => none
        | .vApp h oldArgs => some (.vApp h (oldArgs ++ (a :: rest)))
        | .vSort _ => some (.vApp fn (a :: rest))
        | .vLocal _ _ => some (.vApp fn (a :: rest))
        | .vConst _ _ => some (.vApp fn (a :: rest))
        | .vPi _ _ _ => some (.vApp fn (a :: rest))
        | .vProj _ _ _ => some (.vApp fn (a :: rest))
        | .vLitNat _ => some (.vApp fn (a :: rest))
        | .vErased => some (.vApp fn (a :: rest))

/-- Extract structure field `fieldIdx` from `sv` if it is a matching constructor app,
    otherwise return `none` (0 axioms). -/
def v2ProjFieldOpt (si : V2StructInfo) (fieldIdx : Nat) (sv : V2Val) : Option V2Val :=
  match sv with
  | .vApp head args =>
    match head with
    | .vConst ctor _ =>
      if ctor == si.ctorCid then
        v2ListGet args (si.numParams + fieldIdx)
      else
        none
    | .vSort _ => none
    | .vLocal _ _ => none
    | .vApp _ _ => none
    | .vLam _ _ => none
    | .vPi _ _ _ => none
    | .vProj _ _ _ => none
    | .vLitNat _ => none
    | .vErased => none
  | .vSort _ => none
  | .vLocal _ _ => none
  | .vConst _ _ => none
  | .vLam _ _ => none
  | .vPi _ _ _ => none
  | .vProj _ _ _ => none
  | .vLitNat _ => none
  | .vErased => none

/-- Mask `Prop` arguments for non-def constant heads (0 axioms). -/
def v2MaskHeadArgs (env : V2Env) (hv : V2Val) (argVals : List V2Val) : List V2Val :=
  match hv with
  | .vConst cid _ =>
    match env.lookupDecl cid with
    | some decl => if !decl.isDef then v2MaskPropArgs decl.pmask argVals else argVals
    | none => argVals
  | .vSort _ => argVals
  | .vLocal _ _ => argVals
  | .vApp _ _ => argVals
  | .vLam _ _ => argVals
  | .vPi _ _ _ => argVals
  | .vProj _ _ _ => argVals
  | .vLitNat _ => argVals
  | .vErased => argVals

/-- Unified fuel-bounded flat-spine evaluator (0 axioms, non-overlapping matches). -/
def v2Eval : Nat → V2Env → List V2Val → V2Expr → Option V2Val
  | 0, _, _, _ => none
  | f + 1, env, frame, e =>
    match e with
    | .bvar idx => v2ListGet frame idx
    | .sort lvl => some (.vSort lvl)
    | .const cid lvls => some (.vConst cid lvls)
    | .litNat n => some (.vLitNat n)
    | .lam _ body => some (.vLam body frame)
    | .pi dom body =>
      match v2Eval f env frame dom with
      | some domV => some (.vPi domV body frame)
      | none => none
    | .letE _ val body =>
      match v2Eval f env frame val with
      | some valV => v2Eval f env (valV :: frame) body
      | none => none
    | .proj ind fieldIdx sExpr =>
      match v2Eval f env frame sExpr with
      | none => none
      | some sv =>
        if !v2ErasedElimSafe sv then
          none
        else
          match env.lookupStructByInd ind with
          | some si =>
            match v2ProjFieldOpt si fieldIdx sv with
            | some fld => some fld
            | none => some (.vProj ind fieldIdx sv)
          | none => some (.vProj ind fieldIdx sv)
    | .app _ _ =>
      let peeled := v2PeelApp e
      match v2Eval f env frame peeled.1 with
      | none => none
      | some hv =>
        match v2EvalArgsWith (v2Eval f env frame) peeled.2 with
        | none => none
        | some argVals =>
          v2ApplyWith (v2Eval f env) f hv (v2MaskHeadArgs env hv argVals)

/-- Public flat-spine application entry point (0 axioms). -/
def v2Apply (fuel : Nat) (env : V2Env) (fn : V2Val) (args : List V2Val) : Option V2Val :=
  v2ApplyWith (v2Eval fuel env) fuel fn args

/-- Unified fuel-bounded WHNF reduction (delta unfolding + struct projection + erased guard). -/
def v2Whnf : Nat → V2Env → V2Val → Option V2Val
  | 0, _, v => some v
  | f + 1, env, v =>
    match v with
    | .vSort _ => some v
    | .vLocal _ _ => some v
    | .vLam _ _ => some v
    | .vPi _ _ _ => some v
    | .vLitNat _ => some v
    | .vErased => some v
    | .vConst cid _ =>
      match env.lookupDecl cid with
      | some d =>
        match d.val with
        | some body =>
          match v2Eval f env [] body with
          | some uv => v2Whnf f env uv
          | none => none
        | none => some v
      | none => some v
    | .vApp head args =>
      match head with
      | .vConst cid _ =>
        match env.lookupDecl cid with
        | some d =>
          match d.val with
          | some body =>
            match v2Eval f env [] body with
            | some hv =>
              match v2Apply f env hv args with
              | some av => v2Whnf f env av
              | none => none
            | none => none
          | none => some v
        | none => some v
      | .vSort _ => some v
      | .vLocal _ _ => some v
      | .vApp _ _ => some v
      | .vLam _ _ => some v
      | .vPi _ _ _ => some v
      | .vProj _ _ _ => some v
      | .vLitNat _ => some v
      | .vErased => some v
    | .vProj ind fieldIdx sv =>
      match v2Whnf f env sv with
      | none => none
      | some sw =>
        if !v2ErasedElimSafe sw then
          none
        else
          match env.lookupStructByInd ind with
          | some si =>
            match v2ProjFieldOpt si fieldIdx sw with
            | some fld => v2Whnf f env fld
            | none => some (.vProj ind fieldIdx sw)
          | none => some (.vProj ind fieldIdx sw)

/-- Compare two value spines pairwise using `eqFn` (0 axioms). -/
def v2DefEqListWith (eqFn : V2Val → V2Val → Bool) : List V2Val → List V2Val → Bool
  | xs, ys =>
    match xs with
    | [] =>
      match ys with
      | [] => true
      | _ :: _ => false
    | x :: xr =>
      match ys with
      | [] => false
      | y :: yr => eqFn x y && v2DefEqListWith eqFn xr yr

/-- Check a list of `(lhs, rhs)` conversion obligations using `eqFn` (0 axioms). -/
def v2DefEqPairsWith (eqFn : V2Val → V2Val → Bool) (ps : List (V2Val × V2Val)) : Bool :=
  match ps with
  | [] => true
  | p :: rest => eqFn p.1 p.2 && v2DefEqPairsWith eqFn rest

/-- Check lambda-eta conversion between `w1` and `w2` when at least one side is `.vLam`. -/
def v2DefEqLamEta (f : Nat) (env : V2Env) (eqRec : V2Val → V2Val → Bool) (w1 w2 : V2Val) : Bool :=
  let loc := V2Val.vLocal 0 (.vSort .zero)
  match v2Apply f env w1 [loc] with
  | none => false
  | some r1 =>
    match v2Apply f env w2 [loc] with
    | none => false
    | some r2 => eqRec r1 r2

/-- Structural WHNF comparison step for `v2IsDefEq` (0 axioms, non-overlapping matches). -/
def v2DefEqStructStep (f : Nat) (env : V2Env) (eqRec : V2Val → V2Val → Bool)
    (w1 w2 : V2Val) : Bool :=
  match w1 with
  | .vLam _ _ => v2DefEqLamEta f env eqRec w1 w2
  | .vSort u1 =>
    match w2 with
    | .vSort u2 => v2LevelEq u1 u2
    | .vLam _ _ => v2DefEqLamEta f env eqRec w1 w2
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vPi _ _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vErased => false
  | .vApp h1 args1 =>
    match w2 with
    | .vApp h2 args2 => eqRec h1 h2 && v2DefEqListWith eqRec args1 args2
    | .vLam _ _ => v2DefEqLamEta f env eqRec w1 w2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vPi _ _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vErased => false
  | .vProj i1 f1 s1 =>
    match w2 with
    | .vProj i2 f2 s2 => (i1 == i2) && (f1 == f2) && eqRec s1 s2
    | .vLam _ _ => v2DefEqLamEta f env eqRec w1 w2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vPi _ _ _ => false
    | .vLitNat _ => false
    | .vErased => false
  | .vPi d1 b1 c1 =>
    match w2 with
    | .vPi d2 b2 c2 =>
      if eqRec d1 d2 then
        let loc := V2Val.vLocal 0 d1
        match v2Eval f env (loc :: c1) b1 with
        | none => false
        | some r1 =>
          match v2Eval f env (loc :: c2) b2 with
          | none => false
          | some r2 => eqRec r1 r2
      else
        false
    | .vLam _ _ => v2DefEqLamEta f env eqRec w1 w2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vErased => false
  | .vLocal _ _ =>
    match w2 with
    | .vLam _ _ => v2DefEqLamEta f env eqRec w1 w2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vPi _ _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vErased => false
  | .vConst _ _ =>
    match w2 with
    | .vLam _ _ => v2DefEqLamEta f env eqRec w1 w2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vPi _ _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vErased => false
  | .vLitNat _ =>
    match w2 with
    | .vLam _ _ => v2DefEqLamEta f env eqRec w1 w2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vPi _ _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vErased => false
  | .vErased =>
    match w2 with
    | .vLam _ _ => v2DefEqLamEta f env eqRec w1 w2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vPi _ _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vErased => true

/-- Unified fuel-bounded definitional equality (`isDefEq`) with structural congruence,
    `vErased` proof irrelevance, binder/lambda eta, and non-Prop structure eta (0 axioms). -/
def v2IsDefEq : Nat → V2Env → V2Val → V2Val → Bool
  | 0, _, _, _ => false
  | f + 1, env, a, b =>
    if v2ValEqFuel (f + 1) a b then
      true
    else
      match v2Whnf f env a with
      | none => false
      | some w1 =>
        match v2Whnf f env b with
        | none => false
        | some w2 =>
          if v2ValEqFuel (f + 1) w1 w2 then
            true
          else if v2DefEqStructStep f env (v2IsDefEq f env) w1 w2 then
            true
          else
            match v2TryStructEta env w1 w2 with
            | some pairs => v2DefEqPairsWith (v2IsDefEq f env) pairs
            | none =>
              match v2TryStructEta env w2 w1 with
              | some pairs => v2DefEqPairsWith (v2IsDefEq f env) pairs
              | none => false

/-- Extract universe level from a `.vSort` value, or `none` (0 axioms). -/
def v2AsSort (v : V2Val) : Option V2Level :=
  match v with
  | .vSort u => some u
  | .vLocal _ _ => none
  | .vConst _ _ => none
  | .vApp _ _ => none
  | .vLam _ _ => none
  | .vPi _ _ _ => none
  | .vProj _ _ _ => none
  | .vLitNat _ => none
  | .vErased => none

/-- Unified fuel-bounded bidirectional type inference (`v2InferType`, 0 axioms). -/
def v2InferType : Nat → V2Env → List V2Val → List V2Val → V2Expr → Option V2Val
  | 0, _, _, _, _ => none
  | f + 1, env, doms, frame, e =>
    match e with
    | .bvar idx => v2ListGet doms idx
    | .sort lvl => some (.vSort (.succ lvl))
    | .const cid _ =>
      match env.lookupDecl cid with
      | some d => v2Eval f env [] d.ty
      | none => none
    | .pi dom body =>
      match v2InferType f env doms frame dom with
      | none => none
      | some dty =>
        match v2Whnf f env dty with
        | none => none
        | some dw =>
          match v2AsSort dw with
          | none => none
          | some u1 =>
            match v2Eval f env frame dom with
            | none => none
            | some domV =>
              let loc := v2MkLocal f doms domV
              match v2InferType f env (domV :: doms) (loc :: frame) body with
              | none => none
              | some bty =>
                match v2Whnf f env bty with
                | none => none
                | some bw =>
                  match v2AsSort bw with
                  | none => none
                  | some u2 => some (.vSort (v2LevelIMax u1 u2))
    | .lam dom body =>
      match v2InferType f env doms frame dom with
      | none => none
      | some dty =>
        match v2Whnf f env dty with
        | none => none
        | some dw =>
          match v2AsSort dw with
          | none => none
          | some _ =>
            match v2Eval f env frame dom with
            | none => none
            | some domV =>
              let loc := v2MkLocal f doms domV
              match v2InferType f env (domV :: doms) (loc :: frame) body with
              | none => none
              | some _ => some (.vPi domV body frame)
    | .app fn arg =>
      match v2InferType f env doms frame fn with
      | none => none
      | some fty =>
        match v2Whnf f env fty with
        | none => none
        | some fw =>
          match fw with
          | .vPi dom cod cap =>
            match v2InferType f env doms frame arg with
            | none => none
            | some aty =>
              if v2IsDefEq f env aty dom then
                match v2Eval f env frame arg with
                | some av => v2Eval f env (av :: cap) cod
                | none => none
              else
                none
          | .vSort _ => none
          | .vLocal _ _ => none
          | .vConst _ _ => none
          | .vApp _ _ => none
          | .vLam _ _ => none
          | .vProj _ _ _ => none
          | .vLitNat _ => none
          | .vErased => none
    | .letE ty val body =>
      match v2InferType f env doms frame ty with
      | none => none
      | some tty =>
        match v2Whnf f env tty with
        | none => none
        | some tw =>
          match v2AsSort tw with
          | none => none
          | some _ =>
            match v2Eval f env frame ty with
            | none => none
            | some tyV =>
              match v2InferType f env doms frame val with
              | none => none
              | some vty =>
                if v2IsDefEq f env vty tyV then
                  match v2Eval f env frame val with
                  | some valV => v2InferType f env (tyV :: doms) (valV :: frame) body
                  | none => none
                else
                  none
    | .litNat _ => some (.vConst 0 [])
    | .proj _ _ _ => none

/-- Unified v2 declaration checker: verifies `d.ty` is a valid sort and, when
    `d.val = some body`, verifies `inferType(body)` is def-eq to `eval(d.ty)` (0 axioms). -/
def v2CheckDecl (fuel : Nat) (env : V2Env) (d : V2ConstDecl) : Bool :=
  match v2InferType fuel env [] [] d.ty with
  | none => false
  | some tty =>
    match v2Whnf fuel env tty with
    | none => false
    | some tw =>
      match v2AsSort tw with
      | none => false
      | some _ =>
        match d.val with
        | none => true
        | some body =>
          match v2Eval fuel env [] d.ty with
          | none => false
          | some expTy =>
            match v2InferType fuel env [] [] body with
            | none => false
            | some actTy => v2IsDefEq fuel env actTy expTy

/-! ### 6. Pure IR-Emission Descriptor Table (`v2KernelSpecs`) -/

/-- Pure descriptor of a v2 kernel function for `Titanium.Compiler.LinearIR` / `LowerMLIR`. -/
structure V2KernelFuncSpec where
  name : String
  numParams : Nat
  isLinear : Bool
  readsEnv : Bool
  mutatesArena : Bool

/-- Canonical table of v2 unified kernel functions ready for compiled MLIR lowering. -/
def v2KernelSpecs : List V2KernelFuncSpec :=
  [ { name := "tlean_v2_arena_alloc", numParams := 5, isLinear := true, readsEnv := false, mutatesArena := true }
  , { name := "tlean_v2_arena_intern", numParams := 5, isLinear := true, readsEnv := false, mutatesArena := true }
  , { name := "tlean_v2_eval", numParams := 4, isLinear := true, readsEnv := true, mutatesArena := true }
  , { name := "tlean_v2_apply", numParams := 4, isLinear := true, readsEnv := true, mutatesArena := true }
  , { name := "tlean_v2_whnf", numParams := 3, isLinear := true, readsEnv := true, mutatesArena := true }
  , { name := "tlean_v2_is_def_eq", numParams := 4, isLinear := true, readsEnv := true, mutatesArena := true }
  , { name := "tlean_v2_infer_type", numParams := 4, isLinear := true, readsEnv := true, mutatesArena := true }
  , { name := "tlean_v2_check_decl", numParams := 3, isLinear := true, readsEnv := true, mutatesArena := true }
  ]

end Titanium.Kernel.V2
