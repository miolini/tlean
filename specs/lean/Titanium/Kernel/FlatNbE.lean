import Titanium.Kernel.NbE

namespace Titanium.Kernel

/-!
# Wave 14-A + 14-B Persistent-Session Flat-Spine Hash-Consed NbE Specification

Constructive (0-axiom) kernel specification for TitaniumLEAN's persistent-session
flat-spine NbE fast engine:
- Parse-time 64-bit `ExprInfo` word (`bvarMask62`, `INFO_OVER`, `INFO_SHARED`)
- Free-variable-trimmed capture via `gatherByMask`
- 32-byte header + inline `u32 x[n]` flat `Val` domain (`FlatVal`) with flat multi-arg
  `vApp`, zero-env inline closures (`vLam`, `vPi`), zero-eval lambda type (`vPil`),
  type-counted locals (`mkLocal`), constant/eta closure collapse (`evConstant`, `evEta`),
  and singleton `vErased`
- Static proof-argument bitmask (`pmask`, bits `0..55`) and `erasedElimGuard`
- Fast-shape classifier (`FnShape`: `fnArg`, `fnProj`, `fnCtor`, `fnCases`)
- `shared`-gated memoization, 64-bit `EQS` key packing, `Forms[8]` ring buffers,
  bounded `VALS_KEEP` session reset, and accept-only dual wrapper `dualFlatNbECheck`
-/

/-- Number of free-bvar bitmask bits in the parse-time 64-bit `ExprInfo` word. -/
def INFO_MASK_BITS : Nat := 62

/-- Strict upper bound `2^62` for the 62-bit free-bvar bitmask. -/
def INFO_MASK_BOUND : Nat := 4611686018427387904

/-- Bit index 62: `INFO_OVER` (loose bvar `>= 62`). -/
def INFO_OVER_BIT : Nat := 62

/-- Bit index 63: `INFO_SHARED` (`refCount >= 2`, memo gating bit). -/
def INFO_SHARED_BIT : Nat := 63

/-- Arithmetic bit weight `2^62` for `INFO_OVER`. -/
def INFO_OVER_WEIGHT : Nat := 4611686018427387904

/-- Arithmetic bit weight `2^63` for `INFO_SHARED`. -/
def INFO_SHARED_WEIGHT : Nat := 9223372036854775808

/-- Constructive bit test for bit `i` of a natural-number bitmask (0 axioms). -/
def hasMaskBit (mask i : Nat) : Bool :=
  (mask / 2 ^ i) % 2 == 1

/-- Constructive bitwise OR of the low `k` bits of `a` and `b` (0 axioms). -/
def maskUnionBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    let bit := if a % 2 == 1 || b % 2 == 1 then 1 else 0
    bit + 2 * maskUnionBits k (a / 2) (b / 2)

/-- 62-bit free-bvar mask union (0 axioms). -/
def maskUnion62 (a b : Nat) : Nat :=
  maskUnionBits INFO_MASK_BITS a b

/-- Shift a free-bvar mask down by one binder (`bvar (i + 1)` becomes `bvar i`). -/
def maskShiftDown (mask : Nat) : Nat :=
  mask / 2

/-- Constructive bit-subset predicate on the low `k` bits: every bit set in `sub`
    is also set in `sup` (0 axioms). -/
def maskSubsetBits : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, sub, sup =>
    (if sub % 2 == 1 then sup % 2 == 1 else true) &&
      maskSubsetBits k (sub / 2) (sup / 2)

/-- 62-bit mask subset check (0 axioms). -/
def maskSubset62 (sub sup : Nat) : Bool :=
  maskSubsetBits INFO_MASK_BITS sub sup

/-- Constructive popcount over the low `k` bits of `mask` (0 axioms). -/
def popcountBits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, mask => (if mask % 2 == 1 then 1 else 0) + popcountBits k (mask / 2)

/-- Number of set bits in a 62-bit free-bvar mask (0 axioms). -/
def popcount62 (mask : Nat) : Nat :=
  popcountBits INFO_MASK_BITS mask

/-- Compact inline capture slot index for free variable `idx` under `mask`:
    equals the number of set bits strictly below `idx`. -/
def maskSlot (mask idx : Nat) : Nat :=
  popcountBits idx mask

/-- Parse-time 64-bit `ExprInfo` metadata for an expression node. -/
structure ExprInfo where
  bvarMask62 : Nat
  over : Bool
  shared : Bool
  deriving BEq, Repr

/-- Pack `ExprInfo` into a 64-bit unsigned word:
    bits `0..61` = `bvarMask62`, bit `62` = `over`, bit `63` = `shared`. -/
def ExprInfo.pack (info : ExprInfo) : Nat :=
  (info.bvarMask62 % INFO_MASK_BOUND) +
    (if info.over then INFO_OVER_WEIGHT else 0) +
    (if info.shared then INFO_SHARED_WEIGHT else 0)

/-- Unpack a 64-bit `ExprInfo` word back into structured fields. -/
def ExprInfo.unpack (word : Nat) : ExprInfo :=
  { bvarMask62 := word % INFO_MASK_BOUND
    over := (word / INFO_OVER_WEIGHT) % 2 == 1
    shared := (word / INFO_SHARED_WEIGHT) % 2 == 1 }

/-- Compute the `(bvarMask62, over)` pair for an `Expr` (0 axioms). -/
def exprInfoCore : Expr → Nat × Bool
  | .bvar idx =>
    if Nat.blt idx INFO_MASK_BITS then
      (2 ^ idx, false)
    else
      (0, true)
  | .sort _ => (0, false)
  | .const _ _ => (0, false)
  | .lit _ => (0, false)
  | .app fn arg =>
    let (m1, o1) := exprInfoCore fn
    let (m2, o2) := exprInfoCore arg
    (maskUnion62 m1 m2, o1 || o2)
  | .lam ty body =>
    let (mt, ot) := exprInfoCore ty
    let (mb, ob) := exprInfoCore body
    (maskUnion62 mt (maskShiftDown mb), ot || ob)
  | .forallE ty body =>
    let (mt, ot) := exprInfoCore ty
    let (mb, ob) := exprInfoCore body
    (maskUnion62 mt (maskShiftDown mb), ot || ob)
  | .letE ty val body =>
    let (mt, ot) := exprInfoCore ty
    let (mv, ov) := exprInfoCore val
    let (mb, ob) := exprInfoCore body
    (maskUnion62 (maskUnion62 mt mv) (maskShiftDown mb), ot || ov || ob)
  | .proj _ _ e => exprInfoCore e

/-- Compute the parse-time `ExprInfo` word for expression `e` with reference count `refCount`.
    `shared` is set iff `refCount >= 2`. -/
def exprInfoOf (e : Expr) (refCount : Nat) : ExprInfo :=
  let (mask, over) := exprInfoCore e
  { bvarMask62 := mask
    over := over
    shared := Nat.ble 2 refCount }

/-- Extract ONLY the `k = popcount(mask)` values from `frame` whose bit is set in `mask`.
    Eliminates persistent `V_ENV` heap chains by trimming closures to their live free vars. -/
def gatherByMask {α : Type} : Nat → List α → List α
  | _, [] => []
  | mask, v :: rest =>
    if mask % 2 == 1 then
      v :: gatherByMask (mask / 2) rest
    else
      gatherByMask (mask / 2) rest

/-- Polymorphic indexed list lookup (constructive, 0 axioms). -/
def flatListGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => flatListGetOpt xs n

/-- Look up free bvar `idx` directly in a full evaluation frame `frame`. -/
def lookupFull {α : Type} (frame : List α) (idx : Nat) : Option α :=
  flatListGetOpt frame idx

/-- Look up free bvar `idx` in a mask-trimmed inline capture `captured`. -/
def lookupTrimmed {α : Type} (mask : Nat) (captured : List α) (idx : Nat) : Option α :=
  if hasMaskBit mask idx then
    flatListGetOpt captured (maskSlot mask idx)
  else
    none

/-- Substitute free variables from a full frame `frame` at binder depth `depth`. -/
def substFromFrame (frame : List Expr) (depth : Nat) : Expr → Expr
  | .bvar idx =>
    if Nat.blt idx depth then
      .bvar idx
    else
      match lookupFull frame (idx - depth) with
      | some v => Expr.lift depth 0 v
      | none => .bvar idx
  | .sort u => .sort u
  | .const name ls => .const name ls
  | .app fn arg => .app (substFromFrame frame depth fn) (substFromFrame frame depth arg)
  | .lam ty body =>
    .lam (substFromFrame frame depth ty) (substFromFrame frame (depth + 1) body)
  | .forallE ty body =>
    .forallE (substFromFrame frame depth ty) (substFromFrame frame (depth + 1) body)
  | .letE ty val body =>
    .letE (substFromFrame frame depth ty)
      (substFromFrame frame depth val)
      (substFromFrame frame (depth + 1) body)
  | .lit l => .lit l
  | .proj s idx e => .proj s idx (substFromFrame frame depth e)

/-- Substitute free variables from a mask-trimmed capture `(mask, captured)` at binder depth `depth`. -/
def substFromMask (mask : Nat) (captured : List Expr) (depth : Nat) : Expr → Expr
  | .bvar idx =>
    if Nat.blt idx depth then
      .bvar idx
    else
      match lookupTrimmed mask captured (idx - depth) with
      | some v => Expr.lift depth 0 v
      | none => .bvar idx
  | .sort u => .sort u
  | .const name ls => .const name ls
  | .app fn arg =>
    .app (substFromMask mask captured depth fn) (substFromMask mask captured depth arg)
  | .lam ty body =>
    .lam (substFromMask mask captured depth ty)
      (substFromMask mask captured (depth + 1) body)
  | .forallE ty body =>
    .forallE (substFromMask mask captured depth ty)
      (substFromMask mask captured (depth + 1) body)
  | .letE ty val body =>
    .letE (substFromMask mask captured depth ty)
      (substFromMask mask captured depth val)
      (substFromMask mask captured (depth + 1) body)
  | .lit l => .lit l
  | .proj s idx e => .proj s idx (substFromMask mask captured depth e)

/-- Unshift loose bvars strictly above `cutoff` down by 1 (inverse of `Expr.lift 1 cutoff`
    on expressions without loose `bvar cutoff`). -/
def unshiftBVar (cutoff : Nat) : Expr → Expr
  | .bvar idx => if Nat.blt cutoff idx then .bvar (idx - 1) else .bvar idx
  | .sort u => .sort u
  | .const name ls => .const name ls
  | .app fn arg => .app (unshiftBVar cutoff fn) (unshiftBVar cutoff arg)
  | .lam ty body => .lam (unshiftBVar cutoff ty) (unshiftBVar (cutoff + 1) body)
  | .forallE ty body => .forallE (unshiftBVar cutoff ty) (unshiftBVar (cutoff + 1) body)
  | .letE ty val body =>
    .letE (unshiftBVar cutoff ty) (unshiftBVar cutoff val) (unshiftBVar (cutoff + 1) body)
  | .lit l => .lit l
  | .proj s idx e => .proj s idx (unshiftBVar cutoff e)

/-! ### 32-Byte Header + Inline `u32 x[n]` Flat `Val` Domain (`FlatVal`) -/

/-- Fixed 32-byte header size for every hash-consed flat `Val` in `VALS`. -/
def FLAT_VAL_HEADER_BYTES : Nat := 32

/-- Size in bytes of each inline `u32` child slot `x[i]`. -/
def FLAT_VAL_SLOT_BYTES : Nat := 4

/-- Alignment in bytes of every flat `Val` record in `VALS`. -/
def FLAT_VAL_ALIGN_BYTES : Nat := 8

/-- 8-byte aligned byte footprint of a flat `Val` with `arity` inline `u32` slots. -/
def flatValByteSize (arity : Nat) : Nat :=
  ((FLAT_VAL_HEADER_BYTES + arity * FLAT_VAL_SLOT_BYTES + 7) / 8) * 8

/-- 32-bit `ValId` bound (`2^32`). Every valid `ValId` is even so bit 0 is free for `EQS`. -/
def FLAT_VAL_ID_BOUND : Nat := 4294967296

/-- Predicate for a valid even 32-bit `ValId` (`id % 2 == 0` and `id < 2^32`). -/
def isEvenValId (id : Nat) : Bool :=
  id % 2 == 0 && Nat.blt id FLAT_VAL_ID_BOUND

/-- Discriminant tags (`0..10`) for the 11-variant `FlatVal` domain. -/
def FVAL_TAG_SORT : Nat := 0
def FVAL_TAG_LOCAL : Nat := 1
def FVAL_TAG_CONST : Nat := 2
def FVAL_TAG_APP : Nat := 3
def FVAL_TAG_LAM : Nat := 4
def FVAL_TAG_PI : Nat := 5
def FVAL_TAG_PIL : Nat := 6
def FVAL_TAG_PROJ : Nat := 7
def FVAL_TAG_LIT_NAT : Nat := 8
def FVAL_TAG_LIT_STR : Nat := 9
def FVAL_TAG_ERASED : Nat := 10

/-- 11-variant Wave 14-A/14-B flat-spine hash-consed NbE value domain (constructive, 0 axioms).
    - `vApp` stores a flat multi-arg spine (`head` + `args`) as ONE hash-cons entry.
    - `vLam` and `vPi` capture ONLY live free variables inline (`captured`), zero `V_ENV` nodes.
    - `vPil` represents the type of a lambda without evaluating its body.
    - `vLocal` uses type-counted `(sameDomIdx, dom)` for depth-independent sharing.
    - `vErased` is the singleton proof value placed in masked `Prop` argument slots. -/
inductive FlatVal where
  | vSort : Level → FlatVal
  | vLocal : Nat → FlatVal → FlatVal
  | vConst : Nat → List Level → FlatVal
  | vApp : FlatVal → List FlatVal → FlatVal
  | vLam : Expr → List Level → List FlatVal → FlatVal
  | vPi : FlatVal → Expr → List Level → List FlatVal → FlatVal
  | vPil : FlatVal → FlatVal → FlatVal
  | vProj : Nat → Nat → FlatVal → FlatVal
  | vLitNat : Nat → FlatVal
  | vLitStr : List Nat → FlatVal
  | vErased : FlatVal
  deriving Repr

/-- Return the canonical discriminant tag (`0..10`) of a `FlatVal`. -/
def FlatVal.tag : FlatVal → Nat
  | .vSort _ => FVAL_TAG_SORT
  | .vLocal _ _ => FVAL_TAG_LOCAL
  | .vConst _ _ => FVAL_TAG_CONST
  | .vApp _ _ => FVAL_TAG_APP
  | .vLam _ _ _ => FVAL_TAG_LAM
  | .vPi _ _ _ _ => FVAL_TAG_PI
  | .vPil _ _ => FVAL_TAG_PIL
  | .vProj _ _ _ => FVAL_TAG_PROJ
  | .vLitNat _ => FVAL_TAG_LIT_NAT
  | .vLitStr _ => FVAL_TAG_LIT_STR
  | .vErased => FVAL_TAG_ERASED

def listNatBeq (xs ys : List Nat) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xr =>
    match ys with
    | [] => false
    | y :: yr => x == y && listNatBeq xr yr

def listLevelExactBeq (xs ys : List Level) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xr =>
    match ys with
    | [] => false
    | y :: yr => (x == y) && listLevelExactBeq xr yr

/-- Constructive 0-axiom structural equality on `Expr`. -/
def exprExactBeq (e1 e2 : Expr) : Bool :=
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
    | .sort u2 => u1 == u2
    | .bvar _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .const n1 l1 =>
    match e2 with
    | .const n2 l2 => n1 == n2 && listLevelExactBeq l1 l2
    | .bvar _ => false
    | .sort _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .app f1 a1 =>
    match e2 with
    | .app f2 a2 => exprExactBeq f1 f2 && exprExactBeq a1 a2
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .lam t1 b1 =>
    match e2 with
    | .lam t2 b2 => exprExactBeq t1 t2 && exprExactBeq b1 b2
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .forallE t1 b1 =>
    match e2 with
    | .forallE t2 b2 => exprExactBeq t1 t2 && exprExactBeq b1 b2
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .letE t1 v1 b1 =>
    match e2 with
    | .letE t2 v2 b2 => exprExactBeq t1 t2 && exprExactBeq v1 v2 && exprExactBeq b1 b2
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .lit l1 =>
    match e2 with
    | .lit l2 => Literal.eqb l1 l2
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .proj _ _ _ => false
  | .proj s1 i1 t1 =>
    match e2 with
    | .proj s2 i2 t2 => s1 == s2 && i1 == i2 && exprExactBeq t1 t2
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ => false
    | .forallE _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false

mutual
/-- Constructive structural equality on `FlatVal` (0 axioms). -/
def FlatVal.eqb (v1 v2 : FlatVal) : Bool :=
  match v1 with
  | .vSort u1 =>
    match v2 with
    | .vSort u2 => u1 == u2
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vLam _ _ _ => false
    | .vPi _ _ _ _ => false
    | .vPil _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vLitStr _ => false
    | .vErased => false
  | .vLocal i1 d1 =>
    match v2 with
    | .vLocal i2 d2 => i1 == i2 && FlatVal.eqb d1 d2
    | .vSort _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vLam _ _ _ => false
    | .vPi _ _ _ _ => false
    | .vPil _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vLitStr _ => false
    | .vErased => false
  | .vConst c1 l1 =>
    match v2 with
    | .vConst c2 l2 => c1 == c2 && listLevelExactBeq l1 l2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vApp _ _ => false
    | .vLam _ _ _ => false
    | .vPi _ _ _ _ => false
    | .vPil _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vLitStr _ => false
    | .vErased => false
  | .vApp h1 a1 =>
    match v2 with
    | .vApp h2 a2 => FlatVal.eqb h1 h2 && FlatVal.listEqb a1 a2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vLam _ _ _ => false
    | .vPi _ _ _ _ => false
    | .vPil _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vLitStr _ => false
    | .vErased => false
  | .vLam b1 l1 c1 =>
    match v2 with
    | .vLam b2 l2 c2 => exprExactBeq b1 b2 && listLevelExactBeq l1 l2 && FlatVal.listEqb c1 c2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vPi _ _ _ _ => false
    | .vPil _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vLitStr _ => false
    | .vErased => false
  | .vPi d1 b1 l1 c1 =>
    match v2 with
    | .vPi d2 b2 l2 c2 =>
      FlatVal.eqb d1 d2 && exprExactBeq b1 b2 && listLevelExactBeq l1 l2 && FlatVal.listEqb c1 c2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vLam _ _ _ => false
    | .vPil _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vLitStr _ => false
    | .vErased => false
  | .vPil d1 f1 =>
    match v2 with
    | .vPil d2 f2 => FlatVal.eqb d1 d2 && FlatVal.eqb f1 f2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vLam _ _ _ => false
    | .vPi _ _ _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vLitStr _ => false
    | .vErased => false
  | .vProj ind1 i1 s1 =>
    match v2 with
    | .vProj ind2 i2 s2 => ind1 == ind2 && i1 == i2 && FlatVal.eqb s1 s2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vLam _ _ _ => false
    | .vPi _ _ _ _ => false
    | .vPil _ _ => false
    | .vLitNat _ => false
    | .vLitStr _ => false
    | .vErased => false
  | .vLitNat n1 =>
    match v2 with
    | .vLitNat n2 => n1 == n2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vLam _ _ _ => false
    | .vPi _ _ _ _ => false
    | .vPil _ _ => false
    | .vProj _ _ _ => false
    | .vLitStr _ => false
    | .vErased => false
  | .vLitStr s1 =>
    match v2 with
    | .vLitStr s2 => listNatBeq s1 s2
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vLam _ _ _ => false
    | .vPi _ _ _ _ => false
    | .vPil _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vErased => false
  | .vErased =>
    match v2 with
    | .vErased => true
    | .vSort _ => false
    | .vLocal _ _ => false
    | .vConst _ _ => false
    | .vApp _ _ => false
    | .vLam _ _ _ => false
    | .vPi _ _ _ _ => false
    | .vPil _ _ => false
    | .vProj _ _ _ => false
    | .vLitNat _ => false
    | .vLitStr _ => false

/-- Constructive structural equality on `List FlatVal` (0 axioms). -/
def FlatVal.listEqb (xs ys : List FlatVal) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xr =>
    match ys with
    | [] => false
    | y :: yr => FlatVal.eqb x y && FlatVal.listEqb xr yr
end

instance : BEq FlatVal := ⟨FlatVal.eqb⟩

/-- Return true iff `body` does not read `bvar 0` (`!(body.info & 1)` with `!over`). -/
def isConstantBody (body : Expr) : Bool :=
  let info := exprInfoOf body 0
  !info.over && !hasMaskBit info.bvarMask62 0

/-- Canonical non-dependent closure (`evConstant`): when `!(body.info & 1)`, collapses
    to a single canonical constant closure storing `codVal` at inline slot 0. -/
def evConstant (codVal : FlatVal) : FlatVal :=
  .vLam (.bvar 1) [] [codVal]

/-- Apply a constant closure to any argument: always returns its cached `codVal`. -/
def applyConstantClosure (codVal _arg : FlatVal) : FlatVal :=
  codVal

/-- Detect an eta-contractible lambda body `fun x => f x` (`body = .app f (.bvar 0)`
    where `bvar 0` does not occur loose in `f`). Returns `some (unshiftBVar 0 f)`. -/
def etaContractBody (body : Expr) : Option Expr :=
  match body with
  | .app f arg =>
    match arg with
    | .bvar idx =>
      match idx with
      | 0 => if isConstantBody f then some (unshiftBVar 0 f) else none
      | _ + 1 => none
    | .sort _ => none
    | .const _ _ => none
    | .app _ _ => none
    | .lam _ _ => none
    | .forallE _ _ => none
    | .letE _ _ _ => none
    | .lit _ => none
    | .proj _ _ _ => none
  | .bvar _ => none
  | .sort _ => none
  | .const _ _ => none
  | .lam _ _ => none
  | .forallE _ _ => none
  | .letE _ _ _ => none
  | .lit _ => none
  | .proj _ _ _ => none

/-- `evEta`: collapse `fun x => f x` directly to `f` when `!(f.info & 1)`. -/
def evEta (e : Expr) : Expr :=
  match e with
  | .lam _ body =>
    match etaContractBody body with
    | some f => f
    | none => e
  | .bvar _ => e
  | .sort _ => e
  | .const _ _ => e
  | .app _ _ => e
  | .forallE _ _ => e
  | .letE _ _ _ => e
  | .lit _ => e
  | .proj _ _ _ => e

/-- Zero-eval lambda type constructor (`vPil(dom, lam)`): O(1), does not evaluate the body. -/
def mkLamType (dom lam : FlatVal) : FlatVal :=
  .vPil dom lam

/-- Count how many open binders in `openDoms` share the identical domain value `dom`. -/
def countSameDom (dom : FlatVal) : List FlatVal → Nat
  | [] => 0
  | d :: rest => (if FlatVal.eqb d dom then 1 else 0) + countSameDom dom rest

/-- Type-counted local constructor `mkLocal(frame, dom) = vLocal(countSameDom dom frame, dom)`.
    Produces depth-independent canonical `ValId`s across declarations. -/
def mkLocal (openDoms : List FlatVal) (dom : FlatVal) : FlatVal :=
  .vLocal (countSameDom dom openDoms) dom

/-! ### Static Proof-Argument Bitmask (`pmask`) + Singleton `VErased` -/

/-- Number of statically tracked proof-argument positions in `pmask` (`bits 0..55`). -/
def PMASK_ARG_BITS : Nat := 56

/-- Strict upper bound `2^56` for the 56-bit proof-argument mask. -/
def PMASK_ARG_BOUND : Nat := 72057594037927936

/-- Walk outer `forallE` binders up to `PMASK_ARG_BITS` positions and set bit `i`
    whenever `isPropDom` certifies that argument `i` has a `Prop` domain. -/
def makeMaskAux (isPropDom : Expr → Bool) (fuel pos : Nat) (ty : Expr) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    match ty with
    | .forallE dom cod =>
      let rest := makeMaskAux isPropDom fuel' (pos + 1) cod
      if isPropDom dom then rest + 2 ^ pos else rest
    | .bvar _ => 0
    | .sort _ => 0
    | .const _ _ => 0
    | .app _ _ => 0
    | .lam _ _ => 0
    | .letE _ _ _ => 0
    | .lit _ => 0
    | .proj _ _ _ => 0

/-- Compute the static 56-bit proof-argument bitmask `pmask` from a declaration type. -/
def makeMaskFromType (isPropDom : Expr → Bool) (ty : Expr) : Nat :=
  makeMaskAux isPropDom PMASK_ARG_BITS 0 ty

/-- Replace every argument at a position `< 56` marked in `pmask` with singleton `.vErased`. -/
def replacePropArgsAux (pmask : Nat) : Nat → List FlatVal → List FlatVal
  | _, [] => []
  | pos, v :: rest =>
    let v' := if Nat.blt pos PMASK_ARG_BITS && hasMaskBit pmask pos then .vErased else v
    v' :: replacePropArgsAux pmask (pos + 1) rest

/-- Replace statically masked proof arguments in an application spine with `.vErased`. -/
def replacePropArgsWithErased (pmask : Nat) (args : List FlatVal) : List FlatVal :=
  replacePropArgsAux pmask 0 args

/-- Alias for `replacePropArgsWithErased`. -/
def maskPropArgs (pmask : Nat) (args : List FlatVal) : List FlatVal :=
  replacePropArgsWithErased pmask args

/-- Compare two argument spines skipping positions masked by `pmask` (`diff & ~pmask`). -/
def eqArgsMaskedAux (pmask pos : Nat) (xs ys : List FlatVal) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xr =>
    match ys with
    | [] => false
    | y :: yr =>
      let skip := Nat.blt pos PMASK_ARG_BITS && hasMaskBit pmask pos
      (skip || FlatVal.eqb x y) && eqArgsMaskedAux pmask (pos + 1) xr yr

/-- Masked spine equality under `pmask`. -/
def eqArgsMasked (pmask : Nat) (xs ys : List FlatVal) : Bool :=
  eqArgsMaskedAux pmask 0 xs ys

/-- `VErased` elimination guard: eliminating singleton `.vErased` in `Rec` or `Proj`
    MUST return `.fallback` (never `.accept`), delegating to the verified reference kernel. -/
def erasedElimGuard (_kind : NbEElimKind) (scrutinee : FlatVal) : NbEResult :=
  match scrutinee with
  | .vErased => .fallback
  | .vSort _ => .accept
  | .vLocal _ _ => .accept
  | .vConst _ _ => .accept
  | .vApp _ _ => .accept
  | .vLam _ _ _ => .accept
  | .vPi _ _ _ _ => .accept
  | .vPil _ _ => .accept
  | .vProj _ _ _ => .accept
  | .vLitNat _ => .accept
  | .vLitStr _ => .accept

/-! ### Eager Typeclass-Diamond & Fast-Shape Classifier (`FnShape`) -/

/-- Fast-shape classification of definitions (`fn_new`).
    - `fnArg arity argIdx`: `fun x_0 .. x_{arity-1} => x_{argIdx}`
    - `fnProj ind idx arity up`: projection `fun ... s => s.idx`; when `up = true`,
      returns an eta structure and reduces eagerly at eval time to collapse typeclass diamonds
    - `fnCtor ctorId arity`: constructor wrapper enabling `direct_field` extraction
    - `fnCases ind arity`: match / recursor wrapper enabling `cases_step` -/
inductive FnShape where
  | fnNone
  | fnArg : Nat → Nat → FnShape
  | fnProj : Nat → Nat → Nat → Bool → FnShape
  | fnCtor : Nat → Nat → FnShape
  | fnCases : Nat → Nat → FnShape
  deriving BEq, Repr

/-- Wrap `body` in a telescope of lambdas with domains `doms`. -/
def wrapLams : List Expr → Expr → Expr
  | [], body => body
  | d :: ds, body => .lam d (wrapLams ds body)

/-- Peel leading `.lam` binders from `e`, returning `(arity, innerBody)` (structural, 0 axioms). -/
def peelLams : Expr → Nat × Expr
  | .lam _ body =>
    let (k, inner) := peelLams body
    (k + 1, inner)
  | .bvar i => (0, .bvar i)
  | .sort u => (0, .sort u)
  | .const n ls => (0, .const n ls)
  | .app f a => (0, .app f a)
  | .forallE t b => (0, .forallE t b)
  | .letE t v b => (0, .letE t v b)
  | .lit l => (0, .lit l)
  | .proj s i e => (0, .proj s i e)

private def classifyHeadShape (isCtor isCases : Nat → Bool) (arity : Nat) (inner : Expr) : FnShape :=
  match (getAppFnArgs inner).1 with
  | .const cid _ =>
    if isCtor cid then
      .fnCtor cid arity
    else if isCases cid then
      .fnCases cid arity
    else
      .fnNone
  | .bvar _ => .fnNone
  | .sort _ => .fnNone
  | .app _ _ => .fnNone
  | .lam _ _ => .fnNone
  | .forallE _ _ => .fnNone
  | .letE _ _ _ => .fnNone
  | .lit _ => .fnNone
  | .proj _ _ _ => .fnNone

/-- Classify a definition body into `FnShape` (`FN_ARG`, `FN_PROJ`, `FN_CTOR`, `FN_CASES`). -/
def classifyFnShape (isEtaStruct isCtor isCases : Nat → Bool) (body : Expr) : FnShape :=
  let (arity, inner) := peelLams body
  match inner with
  | .bvar idx =>
    if Nat.blt idx arity then
      .fnArg arity (arity - 1 - idx)
    else
      .fnNone
  | .proj ind idx target =>
    match target with
    | .bvar tIdx =>
      match tIdx with
      | 0 =>
        if Nat.blt 0 arity then
          .fnProj ind idx arity (isEtaStruct ind)
        else
          .fnNone
      | _ + 1 => .fnNone
    | .sort _ => .fnNone
    | .const _ _ => .fnNone
    | .app _ _ => .fnNone
    | .lam _ _ => .fnNone
    | .forallE _ _ => .fnNone
    | .letE _ _ _ => .fnNone
    | .lit _ => .fnNone
    | .proj _ _ _ => .fnNone
  | .sort _ => .fnNone
  | .const _ _ => classifyHeadShape isCtor isCases arity inner
  | .app _ _ => classifyHeadShape isCtor isCases arity inner
  | .lam _ _ => .fnNone
  | .forallE _ _ => .fnNone
  | .letE _ _ _ => .fnNone
  | .lit _ => .fnNone

/-- Eager field projection (`field_or_stuck`): extracts field `idx` directly when `structVal`
    is a matching constructor application, otherwise returns the canonical stuck `.vProj`. -/
def fieldOrStuck (numParams ind idx ctorId : Nat) (structVal : FlatVal) : FlatVal :=
  match structVal with
  | .vApp head cargs =>
    match head with
    | .vConst cid _ =>
      if cid == ctorId then
        match flatListGetOpt cargs (numParams + idx) with
        | some fld => fld
        | none => .vProj ind idx structVal
      else
        .vProj ind idx structVal
    | .vSort _ => .vProj ind idx structVal
    | .vLocal _ _ => .vProj ind idx structVal
    | .vApp _ _ => .vProj ind idx structVal
    | .vLam _ _ _ => .vProj ind idx structVal
    | .vPi _ _ _ _ => .vProj ind idx structVal
    | .vPil _ _ => .vProj ind idx structVal
    | .vProj _ _ _ => .vProj ind idx structVal
    | .vLitNat _ => .vProj ind idx structVal
    | .vLitStr _ => .vProj ind idx structVal
    | .vErased => .vProj ind idx structVal
  | .vSort _ => .vProj ind idx structVal
  | .vLocal _ _ => .vProj ind idx structVal
  | .vConst _ _ => .vProj ind idx structVal
  | .vLam _ _ _ => .vProj ind idx structVal
  | .vPi _ _ _ _ => .vProj ind idx structVal
  | .vPil _ _ => .vProj ind idx structVal
  | .vProj _ _ _ => .vProj ind idx structVal
  | .vLitNat _ => .vProj ind idx structVal
  | .vLitStr _ => .vProj ind idx structVal
  | .vErased => .vProj ind idx structVal

/-- Evaluate a classified `FnShape` on a fully-supplied argument spine `args`. -/
def evalFnShape (shape : FnShape) (args : List FlatVal) (numParams ctorId : Nat) : Option FlatVal :=
  match shape with
  | .fnArg arity argIdx =>
    if args.length == arity then flatListGetOpt args argIdx else none
  | .fnProj ind idx arity true =>
    if args.length == arity && Nat.blt 0 arity then
      match flatListGetOpt args (arity - 1) with
      | some sVal => some (fieldOrStuck numParams ind idx ctorId sVal)
      | none => none
    else
      none
  | .fnProj _ _ _ false => none
  | .fnCtor _ _ => none
  | .fnCases _ _ => none
  | .fnNone => none

/-! ### `shared`-Gated Memoization, 64-bit `EQS`, `Forms[8]`, & `VALS_KEEP` Session Reset -/

/-- Memoization key: `(exprId, lv, gatherByMask(frame, info))`. -/
structure MemoKey where
  exprId : Nat
  lv : List Level
  captured : List FlatVal
  deriving Repr

/-- Constructive equality on `MemoKey` (0 axioms). -/
def MemoKey.eqb (k1 k2 : MemoKey) : Bool :=
  k1.exprId == k2.exprId &&
  listLevelExactBeq k1.lv k2.lv &&
  FlatVal.listEqb k1.captured k2.captured

instance : BEq MemoKey := ⟨MemoKey.eqb⟩

/-- Single direct-mapped memo entry storing both `(val, ty)`. -/
structure MemoEntry where
  key : MemoKey
  val : FlatVal
  ty : FlatVal
  deriving Repr

/-- Memoization gate: only expressions with parse-time `shared = true` (`refCount >= 2`)
    and `over = false` participate in memo lookup and store. -/
def memoAllowed (info : ExprInfo) : Bool :=
  info.shared && !info.over

/-- Build a memo key by gathering only the free variables indicated by `info.bvarMask62`. -/
def mkMemoKey (exprId : Nat) (lv : List Level) (info : ExprInfo) (frame : List FlatVal) : MemoKey :=
  { exprId := exprId
    lv := lv
    captured := gatherByMask info.bvarMask62 frame }

/-- Look up `(val, ty)` in `table`, bypassed immediately when `memoAllowed info = false`. -/
def memoLookup (info : ExprInfo) (table : List MemoEntry) (key : MemoKey) :
    Option (FlatVal × FlatVal) :=
  if !memoAllowed info then
    none
  else
    let rec go : List MemoEntry → Option (FlatVal × FlatVal)
      | [] => none
      | entry :: rest =>
        if MemoKey.eqb entry.key key then some (entry.val, entry.ty) else go rest
    go table

/-- Insert `entry` into `table`, acting as a no-op when `memoAllowed info = false`. -/
def memoInsert (info : ExprInfo) (table : List MemoEntry) (entry : MemoEntry) : List MemoEntry :=
  if !memoAllowed info then
    table
  else
    entry :: table

/-- Constructive 64-bit `EQS` key packing for even 32-bit `ValId`s `a`, `b` and boolean
    result bit `res`: arithmetic form equivalent to `((min(a,b) <<< 32) ||| max(a,b)) ||| resBit`. -/
def eqsKey (a b : Nat) (res : Bool) : Nat :=
  let lo := if Nat.ble a b then a else b
  let hi := if Nat.ble a b then b else a
  lo * FLAT_VAL_ID_BOUND + hi + (if res then 1 else 0)

/-- Extract `min(a, b)` from a packed 64-bit `EQS` key. -/
def eqsKeyLo (packed : Nat) : Nat :=
  packed / FLAT_VAL_ID_BOUND

/-- Extract `max(a, b)` (even 32-bit `ValId`) from a packed 64-bit `EQS` key. -/
def eqsKeyHi (packed : Nat) : Nat :=
  (packed % FLAT_VAL_ID_BOUND) - (packed % 2)

/-- Extract the boolean conversion result bit (bit 0) from a packed 64-bit `EQS` key. -/
def eqsKeyRes (packed : Nat) : Bool :=
  packed % 2 == 1

/-- Capacity of the `Forms[8]` unfolding ring buffer. -/
def FORMS_CAP : Nat := 8

/-- Take at most `n` elements from a list (0 axioms). -/
def flatListTake {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: flatListTake n xs

/-- Push a newly unfolded equivalent form into a `Forms[8]` buffer, keeping at most 8 entries. -/
def formsPush {α : Type} (buf : List α) (x : α) : List α :=
  flatListTake FORMS_CAP (x :: buf)

/-- Search for a common equivalent form shared between two `Forms[8]` buffers. -/
def formsCommon {α : Type} (eqb : α → α → Bool) : List α → List α → Option α
  | [], _ => none
  | x :: xs, ys =>
    if ys.any (fun y => eqb x y) then some x else formsCommon eqb xs ys

/-- Persistent session arena budget constants matching Wave 14-A/14-B RSS limits:
    `VALS_KEEP = 2.0 GB`, `VALS_MAX = 2.5 GB`. -/
def VALS_KEEP_BYTES : Nat := 2147483648
def VALS_MAX_BYTES : Nat := 2684354560

/-- Persistent cross-declaration NbE session state. -/
structure SessionState where
  epoch : Nat
  valsTop : Nat
  valsKeep : Nat
  vals : List FlatVal
  valHt : List (Nat × Nat)
  memo : List MemoEntry
  eqs : List Nat
  deriving Repr

/-- Return true iff `valsTop > valsKeep`, triggering a bounded session reset. -/
def needsSessionReset (st : SessionState) : Bool :=
  Nat.blt st.valsKeep st.valsTop

/-- Bounded session reset (`madvise(MADV_DONTNEED)` when `valsTop > VALS_KEEP`):
    atomically wipes `vals`, `valHt`, `memo`, and `eqs` together and increments `epoch`
    so zero stale `ValId`s survive reset. -/
def sessionReset (st : SessionState) : SessionState :=
  if needsSessionReset st then
    { epoch := st.epoch + 1
      valsTop := 0
      valsKeep := st.valsKeep
      vals := []
      valHt := []
      memo := []
      eqs := [] }
  else
    st

/-- Accept-only Wave 14-A/14-B flat-spine NbE fast declaration checker (0 axioms).
    Returns `.accept` only on verified fast-path declarations; returns `.fallback`
    on every other case (never rejects). -/
def flatNbECheckDecl (fuel : Nat) (env : Env) (d : Decl) : NbEResult :=
  nbeCheckDecl fuel env d

/-- Accept-only dual wrapper (`dualFlatNbECheck`):
    `.accept` implies reference kernel validity; `.fallback` delegates to `ref`
    with zero dirty state. -/
def dualFlatNbECheck (fast : Env → Decl → NbEResult) (ref : Env → Decl → Bool)
    (env : Env) (d : Decl) : Bool :=
  match fast env d with
  | .accept => true
  | .fallback => ref env d

end Titanium.Kernel
