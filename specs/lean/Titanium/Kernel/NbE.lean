import Titanium.Kernel.TypeCheck

namespace Titanium.Kernel

/-- Bit-width and strict upper bound for canonical 24-bit NbE value identifiers (`ValId`). -/
def VAL_ID_BITS : Nat := 24
def VAL_ID_BOUND : Nat := 16777216

/-- Direct-mapped local variable depth threshold for `VLVar(depth)`. -/
def NBE_LVAR_DIRECT_LIMIT : Nat := 4096

/-- Constructive tag constants for the 10-variant Wave 12-B NbE value domain. -/
def VAL_TAG_SORT : Nat := 0
def VAL_TAG_LVAR : Nat := 1
def VAL_TAG_CONST : Nat := 2
def VAL_TAG_APP : Nat := 3
def VAL_TAG_PROJ : Nat := 4
def VAL_TAG_LIT_NAT : Nat := 5
def VAL_TAG_LIT_STR : Nat := 6
def VAL_TAG_LAM : Nat := 7
def VAL_TAG_PI : Nat := 8
def VAL_TAG_PROOF : Nat := 9

/-- Return true iff `v` fits in a 24-bit canonical `ValId` (`v < 2^24`). -/
def isValidValId (v : Nat) : Bool :=
  Nat.blt v VAL_ID_BOUND

/-- 10-variant Wave 12-B hash-consed NbE value domain (constructive, 0 axioms).
    Neutral terms (`vSort`, `vLVar`, `vConst`, `vApp`, `vProj`, `vLitNat`, `vLitStr`)
    and proof canonicals (`vProof`) are immediately hash-consed to canonical 24-bit `ValId`s;
    closures (`vLam`, `vPi`) exist only at binders. -/
inductive NbEVal where
  | vSort : Nat → NbEVal
  | vLVar : Nat → NbEVal
  | vConst : Nat → Nat → NbEVal
  | vApp : Nat → Nat → NbEVal
  | vProj : Nat → Nat → Nat → NbEVal
  | vLitNat : Nat → NbEVal
  | vLitStr : Nat → NbEVal
  | vLam : Nat → Nat → Nat → Nat → NbEVal
  | vPi : Nat → Nat → Nat → Nat → NbEVal
  | vProof : Nat → NbEVal
  deriving BEq, Repr

/-- Return the canonical low-byte discriminant tag (`0..9`) for an `NbEVal`. -/
def NbEVal.tag : NbEVal → Nat
  | .vSort _ => VAL_TAG_SORT
  | .vLVar _ => VAL_TAG_LVAR
  | .vConst _ _ => VAL_TAG_CONST
  | .vApp _ _ => VAL_TAG_APP
  | .vProj _ _ _ => VAL_TAG_PROJ
  | .vLitNat _ => VAL_TAG_LIT_NAT
  | .vLitStr _ => VAL_TAG_LIT_STR
  | .vLam _ _ _ _ => VAL_TAG_LAM
  | .vPi _ _ _ _ => VAL_TAG_PI
  | .vProof _ => VAL_TAG_PROOF

/-- Accept-only fast-engine verdict: the NbE engine may ONLY return `accept` or `fallback`,
    never `reject`. Every unsupported, overflow, budget-exhausted, or mismatching case
    delegates from scratch to the verified reference kernel. -/
inductive NbEResult where
  | accept
  | fallback
  deriving BEq, Repr

/-- Elimination sites that inspect the computational structure of a scrutinee. -/
inductive NbEElimKind where
  | recElim
  | projElim
  deriving BEq, Repr

/-- Bidirectional application-argument action for `App f a` against `VPi(domVal, codIe, ...)`.
    Non-dependent binders skip argument evaluation; `Prop` binders canonicalize to `vProof`. -/
inductive NbEArgAction where
  | skipNonDep
  | bindProof : Nat → NbEArgAction
  | evalAndBind
  deriving BEq, Repr

/-- Select the bidirectional argument action for an application argument. -/
def nbeSelectArgAction (codUsesBVar0 domIsProp : Bool) (domVal : Nat) : NbEArgAction :=
  if !codUsesBVar0 then
    .skipNonDep
  else if domIsProp then
    .bindProof domVal
  else
    .evalAndBind

/-- `VProof` elimination guard: eliminating a canonical `vProof` in `Rec` or `Proj`
    MUST return `fallback` (never `accept`), delegating to the verified reference kernel. -/
def nbeElimGuard (_kind : NbEElimKind) (scrutinee : NbEVal) : NbEResult :=
  match scrutinee with
  | .vProof _ => .fallback
  | .vSort _ => .accept
  | .vLVar _ => .accept
  | .vConst _ _ => .accept
  | .vApp _ _ => .accept
  | .vProj _ _ _ => .accept
  | .vLitNat _ => .accept
  | .vLitStr _ => .accept
  | .vLam _ _ _ _ => .accept
  | .vPi _ _ _ _ => .accept

/-- Fail-closed fast-engine guard: any arena overflow, budget exhaustion, `VProof`
    elimination, or conversion mismatch forces `fallback`. -/
def nbeFailClosedGuard (overflow budgetExhausted proofElim mismatch : Bool) : NbEResult :=
  if overflow || budgetExhausted || proofElim || mismatch then
    .fallback
  else
    .accept

/-- 64-bit hash-cons key packing for `VSort(lvlId)`: tag `0` in bits `[0..7]`, `lvlId` in `[8..31]`.
    Constructive 0-axiom arithmetic form equivalent to `VAL_TAG_SORT ||| (lvlId <<< 8)`. -/
def vSortKey (lvlId : Nat) : Nat :=
  VAL_TAG_SORT + lvlId * 256

/-- 64-bit hash-cons key packing for `VLVar(depth)`: tag `1` in bits `[0..7]`, `depth` in `[8..31]`.
    Constructive 0-axiom arithmetic form equivalent to `VAL_TAG_LVAR ||| (depth <<< 8)`. -/
def vLVarKey (depth : Nat) : Nat :=
  VAL_TAG_LVAR + depth * 256

/-- 64-bit hash-cons key packing for `VConst(cid, lvlListId)`:
    tag `2` in `[0..7]`, 24-bit `cid` in `[8..31]`, 24-bit `lvlListId` in `[32..55]`.
    Constructive 0-axiom form equivalent to `VAL_TAG_CONST ||| (cid <<< 8) ||| (lvlListId <<< 32)`. -/
def vConstKey (cid lvlListId : Nat) : Nat :=
  VAL_TAG_CONST + cid * 256 + lvlListId * 4294967296

/-- 64-bit hash-cons key packing for `VApp(fnVal, argVal)`:
    tag `3` in `[0..7]`, 24-bit `fnVal` in `[8..31]`, 24-bit `argVal` in `[32..55]`.
    Constructive 0-axiom form equivalent to `3 ||| (fnVal <<< 8) ||| (argVal <<< 32)`. -/
def vAppKey (fnVal argVal : Nat) : Nat :=
  VAL_TAG_APP + fnVal * 256 + argVal * 4294967296

/-- 64-bit hash-cons key packing for `VProj(cid, idx, structVal)`:
    tag `4` in `[0..7]`, 16-bit `cid` in `[8..23]`, 8-bit `idx` in `[24..31]`,
    24-bit `structVal` in `[32..55]`.
    Constructive 0-axiom form equivalent to
    `VAL_TAG_PROJ ||| (cid <<< 8) ||| (idx <<< 24) ||| (structVal <<< 32)`. -/
def vProjKey (cid idx structVal : Nat) : Nat :=
  VAL_TAG_PROJ + cid * 256 + idx * 16777216 + structVal * 4294967296

/-- Wave 12-B NbE arena layout inside the reserved disjoint 60M-word region
    `[300,000,000 .. 360,000,000)` (`[OFF_CLO_BASE .. OFF_EXP_E_MAP)`). -/
def OFF_NBE_BASE : Nat := 300000000
def OFF_NBE_LIMIT : Nat := 360000000

/-- `V_AOS`: 2M entries x 2 words (32 MB, 16-byte hash-consed values). -/
def V_AOS_CAP : Nat := 2097152
def V_AOS_STRIDE : Nat := 2
def OFF_V_AOS : Nat := OFF_NBE_BASE

/-- `V_HC`: 256K buckets x 2 words (4 MB, epoch-tagged hash-cons table). -/
def V_HC_CAP : Nat := 262144
def V_HC_STRIDE : Nat := 2
def OFF_V_HC : Nat := OFF_V_AOS + V_AOS_CAP * V_AOS_STRIDE

/-- `V_ENV`: 2M entries x 2 words (32 MB, persistent closure environment chains). -/
def V_ENV_CAP : Nat := 2097152
def V_ENV_STRIDE : Nat := 2
def OFF_V_ENV : Nat := OFF_V_HC + V_HC_CAP * V_HC_STRIDE

/-- `V_LVL`: 512K entries x 2 words (8 MB, hash-consed universe levels). -/
def V_LVL_CAP : Nat := 524288
def V_LVL_STRIDE : Nat := 2
def OFF_V_LVL : Nat := OFF_V_ENV + V_ENV_CAP * V_ENV_STRIDE

/-- `V_LVL_MEMO`: 16K entries x 2 words (256 KB, `(lvlIe, lvlEnvId)` memo). -/
def V_LVL_MEMO_CAP : Nat := 16384
def V_LVL_MEMO_STRIDE : Nat := 2
def OFF_V_LVL_MEMO : Nat := OFF_V_LVL + V_LVL_CAP * V_LVL_STRIDE

/-- `NBE_LCTX`: 64K entries x 2 words (1 MB, flat `LCTX_TY`/`LCTX_VAL` stack). -/
def NBE_LCTX_CAP : Nat := 65536
def NBE_LCTX_STRIDE : Nat := 2
def OFF_NBE_LCTX : Nat := OFF_V_LVL_MEMO + V_LVL_MEMO_CAP * V_LVL_MEMO_STRIDE

/-- `NBE_DAG`: 256K entries x 4 words (8 MB, epoch-tagged per-decl DAG memo). -/
def NBE_DAG_CAP : Nat := 262144
def NBE_DAG_STRIDE : Nat := 4
def OFF_NBE_DAG : Nat := OFF_NBE_LCTX + NBE_LCTX_CAP * NBE_LCTX_STRIDE

/-- `V_DEQ_MEMO`: 64K entries x 4 words (2 MB, epoch-tagged value def-eq memo). -/
def V_DEQ_CAP : Nat := 65536
def V_DEQ_STRIDE : Nat := 4
def OFF_V_DEQ_MEMO : Nat := OFF_NBE_DAG + NBE_DAG_CAP * NBE_DAG_STRIDE

/-- Exclusive end word of the Wave 12-B NbE arena (`311,436,032 < 360,000,000`). -/
def OFF_NBE_END : Nat := OFF_V_DEQ_MEMO + V_DEQ_CAP * V_DEQ_STRIDE

/-- Boolean projection of the verified kernel declaration checker `checkDecl`. -/
def refCheckDeclBool (fuel : Nat) (env : Env) (d : Decl) : Bool :=
  match checkDecl fuel env d with
  | .ok _ => true
  | .error _ => false

/-- Constructive declaration header and environment-commit precondition check
    shared by the accept-only NbE fast path. -/
def nbeCheckDeclHeader (env : Env) (d : Decl) : Bool :=
  Level.natListUnique d.levelParams &&
  Expr.levelParamsIn d.levelParams d.type &&
  Expr.constsIn d.deps d.type &&
  !env.contains d.name &&
  !d.deps.contains d.name &&
  d.deps.all (fun (dep : Nat) => env.contains dep) &&
  Nat.blt env.decls.length env.capacity

/-- Accept-only Wave 12-B NbE declaration fast-path specification (0 axioms, constructive).
    Returns `.accept` only when header, scoping, capacity, and fast-path value typing
    are verified; returns `.fallback` on every other case (never rejects). -/
def nbeCheckDecl (fuel : Nat) (env : Env) (d : Decl) : NbEResult :=
  match fuel with
  | 0 => .fallback
  | 1 => .fallback
  | _ + 2 =>
    if !nbeCheckDeclHeader env d then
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

/-- Dual-engine accept-only composition: if the fast NbE engine returns `.accept`,
    accept immediately; otherwise delegate to the verified reference kernel `ref`. -/
def dualCheckDecl (fast : Env → Decl → NbEResult) (ref : Env → Decl → Bool)
    (env : Env) (d : Decl) : Bool :=
  match fast env d with
  | .accept => true
  | .fallback => ref env d

end Titanium.Kernel
