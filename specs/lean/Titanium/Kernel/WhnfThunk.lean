import Titanium.Kernel.Reduce

namespace Titanium.Kernel

/-!
# Wave 13-2: Tagged Lazy Spine Thunks and L2 Scratch WHNF Filter

Constructive (0-axiom) kernel specification for Wave 13-2:
1. 64-bit tagged spine/env word layout: bit 63 (`THUNK_BIT = 2^63`) separates
   canonical `ExprId` words (`bit 63 == 0`) from tagged lazy thunks
   `(1 << 63) | (envHandle << 32) | rawExpr` (`envHandle < 2^31`, `rawExpr < 2^32`).
2. Bump-allocated `WhnfEnvPool` (`envHandle -> { base, len, memoBase }`) holding
   snapshot bindings of `OFF_WORK_C` at lambda-peel time, paired with an in-place
   call-by-need memo slot per thunk entry (`OFF_WENV_MEMO`).
3. Total fuel-bounded `materializeThunk` (resolving a tagged thunk to its canonical
   `Expr` via `Expr.instantiateMany`), `whnfEnvStep` (head reduction under `envHandle`
   for `App`, `BVar`, beta `Lam`, zeta `LetE`, `Proj`, and `Rec` major without
   materializing unused spine arguments), and `l2ScratchWhnfLookup` (routing
   committed `e < WHNF_E_SCRATCH_BASE` to `OFF_STREAM_WH` and transient scratch
   `e >= WHNF_E_SCRATCH_BASE` to a 128K L2-resident cache tagged by `K_SCRATCH_GEN`
   with a `K_WH_TRIPS` poisoning guard).
4. Concrete pairwise-disjoint sub-arena offsets inside the 32M-word slice
   `[300,000,000 .. 332,000,000)`, leaving `[332,000,000 .. 360,000,000)` untouched.
-/

/-! ## 1. Tagged 64-bit Spine/Env Word Encoding -/

/-- Bit 63 tag (`2^63`) separating canonical `ExprId`s (`< 2^63`) from tagged lazy thunks. -/
def THUNK_BIT : Nat := 9223372036854775808

/-- 32-bit upper bound (`2^32`) for `rawExpr` packed into bits `[0..31]`. -/
def THUNK_EXPR_BOUND : Nat := 4294967296

/-- 31-bit upper bound (`2^31`) for `envHandle` packed into bits `[32..62]`. -/
def THUNK_ENV_BOUND : Nat := 2147483648

/-- 64-bit word upper bound (`2^64`). -/
def THUNK_U64_BOUND : Nat := 18446744073709551616

/-- Pack a tagged lazy thunk word: `(1 << 63) | (envHandle << 32) | rawExpr`. -/
def packThunk (envHandle rawExpr : Nat) : Nat :=
  THUNK_BIT + envHandle * THUNK_EXPR_BOUND + rawExpr

/-- True iff bit 63 is set (`w >= 2^63`), identifying a tagged lazy thunk word. -/
def isThunkWord (w : Nat) : Bool :=
  Nat.ble THUNK_BIT w

/-- True iff bit 63 is clear (`w < 2^63`), identifying a canonical `ExprId` word. -/
def isCanonicalWord (w : Nat) : Bool :=
  Nat.blt w THUNK_BIT

/-- Extract `envHandle` (bits `[32..62]`) from a tagged lazy thunk word. -/
def unpackThunkEnv (w : Nat) : Nat :=
  (w - THUNK_BIT) / THUNK_EXPR_BOUND

/-- Extract `rawExpr` (bits `[0..31]`) from a tagged lazy thunk word. -/
def unpackThunkExpr (w : Nat) : Nat :=
  (w - THUNK_BIT) % THUNK_EXPR_BOUND

/-- Decode a tagged lazy thunk word into `(envHandle, rawExpr)`. -/
def unpackThunk (w : Nat) : Nat × Nat :=
  (unpackThunkEnv w, unpackThunkExpr w)

/-! ## 2. Concrete Sub-Arena Layout Inside `[300,000,000 .. 332,000,000)` -/

/-- Start word of the Wave 13-2 `WhnfThunk` 32M-word arena slice. -/
def WHNF_THUNK_ARENA_BASE : Nat := 300000000

/-- Exclusive upper bound of the Wave 13-2 32M-word slice. -/
def WHNF_THUNK_ARENA_LIMIT : Nat := 332000000

/-- Exclusive end of the untouched `[332M .. 360M)` upper region. -/
def WHNF_THUNK_RESERVED_END : Nat := 360000000

/-- Scratch expression frontier matching `KernelLower.E_SCRATCH_BASE`. -/
def WHNF_E_SCRATCH_BASE : Nat := 140000000

/-- 1. `OFF_WENV_VAL`: 12M x 1 word (96 MB), bump-allocated snapshot bindings from `OFF_WORK_C`. -/
def WENV_VAL_CAP : Nat := 12582912
def WENV_VAL_STRIDE : Nat := 1
def OFF_WENV_VAL : Nat := WHNF_THUNK_ARENA_BASE

/-- 2. `OFF_WENV_MEMO`: 12M x 1 word (96 MB), parallel in-place call-by-need memo slot per entry. -/
def WENV_MEMO_CAP : Nat := 12582912
def WENV_MEMO_STRIDE : Nat := 1
def OFF_WENV_MEMO : Nat := OFF_WENV_VAL + WENV_VAL_CAP * WENV_VAL_STRIDE

/-- 3. `OFF_WENV_META`: 1M x 4 words (32 MB), per-`envHandle` descriptor `{ base, len, memoBase, gen }`. -/
def WENV_META_CAP : Nat := 1048576
def WENV_META_STRIDE : Nat := 4
def OFF_WENV_META : Nat := OFF_WENV_MEMO + WENV_MEMO_CAP * WENV_MEMO_STRIDE

/-- 4. `OFF_L2_SCRATCH_WH`: 128K x 4 words (4 MB), L2-resident scratch WHNF cache. -/
def L2_SCRATCH_WH_CAP : Nat := 131072
def L2_SCRATCH_WH_MASK : Nat := 131071
def L2_SCRATCH_WH_STRIDE : Nat := 4
def OFF_L2_SCRATCH_WH : Nat := OFF_WENV_META + WENV_META_CAP * WENV_META_STRIDE

/-- Exclusive end word of all Wave 13-2 sub-arenas (`329,884,416 < 332,000,000`). -/
def OFF_WHNF_THUNK_END : Nat :=
  OFF_L2_SCRATCH_WH + L2_SCRATCH_WH_CAP * L2_SCRATCH_WH_STRIDE

/-! ## 3. Constructive List Helpers (0 Axioms) -/

/-- Constructive 0-indexed list lookup. -/
def thunkListGet {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: rest, n + 1 => thunkListGet rest n

/-- Constructive 0-indexed list update (no-op if index is out of range). -/
def thunkListSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: rest, 0, v => v :: rest
  | x :: rest, n + 1, v => x :: thunkListSet rest n v

/-- Constructive prefix take for any element type. -/
def thunkListTake {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: rest => x :: thunkListTake n rest

/-- Constructive prefix drop for any element type. -/
def thunkListDrop {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _, [] => []
  | n + 1, _ :: rest => thunkListDrop n rest

/-- Contiguous slice `[base .. base + len)` of a list. -/
def thunkListSlice {α : Type} (xs : List α) (base len : Nat) : List α :=
  thunkListTake len (thunkListDrop base xs)

/-- Constructive list map. -/
def thunkListMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: rest => f x :: thunkListMap f rest

/-- Constructive list reversal via accumulator. -/
def thunkListRevAux {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: rest, acc => thunkListRevAux rest (x :: acc)

def thunkListRev {α : Type} (xs : List α) : List α :=
  thunkListRevAux xs []

/-- Constructive `replicate`. -/
def thunkListReplicate {α : Type} : Nat → α → List α
  | 0, _ => []
  | n + 1, v => v :: thunkListReplicate n v

/-! ## 4. Bump-Allocated `WhnfEnvPool` and Call-by-Need Memo Slots -/

/-- A spine or environment slot inside `wh_loop` (`OFF_WORK_D`, `OFF_WORK_C`, `OFF_WENV_VAL`):
    either an already-canonical `Expr` (bit 63 == 0) or a tagged lazy thunk
    `(envHandle, rawExpr)` (bit 63 == 1). -/
inductive ThunkSlot where
  | canonical (e : Expr)
  | thunk (envHandle : Nat) (rawExpr : Expr)
  deriving BEq, Repr

/-- Per-`envHandle` descriptor stored in `OFF_WENV_META`. -/
structure WhnfEnvMeta where
  base : Nat
  len : Nat
  memoBase : Nat
  deriving BEq, Repr

/-- Bump-allocated environment snapshot pool backing `OFF_WENV_VAL`, `OFF_WENV_MEMO`,
    and `OFF_WENV_META`.
    - `vals`: flat snapshot bindings of `OFF_WORK_C` at lambda-peel time.
    - `memos`: parallel in-place call-by-need memo slot for each entry in `vals`
      (`none` = unforced, `some w` = cached canonical WHNF head).
    - `metas`: handle table mapping `envHandle -> { base, len, memoBase }`. -/
structure WhnfEnvPool where
  vals : List ThunkSlot
  memos : List (Option Expr)
  metas : List WhnfEnvMeta
  deriving BEq, Repr

/-- Empty initial pool at start of a declaration or after bump reset. -/
def WhnfEnvPool.empty : WhnfEnvPool :=
  { vals := [], memos := [], metas := [] }

/-- Snapshot the active `OFF_WORK_C` binding vector into the bump-allocated pool,
    allocating fresh parallel unforced memo slots and returning `(pool', envHandle)`. -/
def WhnfEnvPool.snapshot (pool : WhnfEnvPool) (workC : List ThunkSlot) : WhnfEnvPool × Nat :=
  let handle := pool.metas.length
  let metaEntry : WhnfEnvMeta :=
    { base := pool.vals.length
    , len := workC.length
    , memoBase := pool.memos.length
    }
  let pool' : WhnfEnvPool :=
    { vals := pool.vals ++ workC
    , memos := pool.memos ++ thunkListReplicate workC.length none
    , metas := pool.metas ++ [metaEntry]
    }
  (pool', handle)

/-- Look up metadata `{ base, len, memoBase }` for `envHandle`. -/
def WhnfEnvPool.lookupMeta (pool : WhnfEnvPool) (envHandle : Nat) : Option WhnfEnvMeta :=
  thunkListGet pool.metas envHandle

/-- Compute the physical index in `OFF_WENV_VAL` for De Bruijn index `bvarIdx`
    inside a frame (`bvarIdx = 0` is the newest binding at `base + len - 1`). -/
def WhnfEnvMeta.valIndex (m : WhnfEnvMeta) (bvarIdx : Nat) : Option Nat :=
  if Nat.blt bvarIdx m.len then
    some (m.base + (m.len - 1 - bvarIdx))
  else
    none

/-- Compute the physical index in `OFF_WENV_MEMO` for De Bruijn index `bvarIdx`. -/
def WhnfEnvMeta.memoIndex (m : WhnfEnvMeta) (bvarIdx : Nat) : Option Nat :=
  if Nat.blt bvarIdx m.len then
    some (m.memoBase + (m.len - 1 - bvarIdx))
  else
    none

/-- Read the snapshot binding slot for `(envHandle, bvarIdx)`. -/
def WhnfEnvPool.readSlot (pool : WhnfEnvPool) (envHandle bvarIdx : Nat) : Option ThunkSlot :=
  match pool.lookupMeta envHandle with
  | none => none
  | some m =>
    match m.valIndex bvarIdx with
    | none => none
    | some idx => thunkListGet pool.vals idx

/-- Read the raw slice `[base .. base + len)` of bindings for `envHandle` in
    `OFF_WORK_C` order (index `0` = oldest, index `len - 1` = `BVar 0`). -/
def WhnfEnvPool.readEnvSlice (pool : WhnfEnvPool) (envHandle : Nat) : List ThunkSlot :=
  match pool.lookupMeta envHandle with
  | none => []
  | some m => thunkListSlice pool.vals m.base m.len

/-- Read the in-place call-by-need memo slot for `(envHandle, bvarIdx)`. -/
def WhnfEnvPool.readMemo (pool : WhnfEnvPool) (envHandle bvarIdx : Nat) : Option Expr :=
  match pool.lookupMeta envHandle with
  | none => none
  | some m =>
    match m.memoIndex bvarIdx with
    | none => none
    | some idx =>
      match thunkListGet pool.memos idx with
      | some v => v
      | none => none

/-- Update the in-place call-by-need memo slot for `(envHandle, bvarIdx)`.
    Leaves `vals` and `metas` strictly unchanged. -/
def WhnfEnvPool.writeMemo (pool : WhnfEnvPool) (envHandle bvarIdx : Nat)
    (cached : Expr) : WhnfEnvPool :=
  match pool.lookupMeta envHandle with
  | none => pool
  | some m =>
    match m.memoIndex bvarIdx with
    | none => pool
    | some idx =>
      { vals := pool.vals
      , memos := thunkListSet pool.memos idx (some cached)
      , metas := pool.metas
      }

/-! ## 5. Total Fuel-Bounded Materialization (`materializeThunk`) and Call-by-Need Force -/

/-- Resolve a `ThunkSlot` to its canonical `Expr` by recursively resolving
    environment frames and applying `Expr.instantiateMany` (`e_many`).
    Depends only on `pool.vals` and `pool.metas` (never on `pool.memos`). -/
def materializeSlot (pool : WhnfEnvPool) : Nat → ThunkSlot → Expr
  | _, .canonical e => e
  | 0, .thunk _ rawExpr => rawExpr
  | fuel + 1, .thunk envHandle rawExpr =>
    match pool.lookupMeta envHandle with
    | none => rawExpr
    | some m =>
      let slice := thunkListSlice pool.vals m.base m.len
      let matArgs := thunkListMap (materializeSlot pool fuel) (thunkListRev slice)
      Expr.instantiateMany matArgs 0 rawExpr

/-- Total fuel-bounded function resolving a tagged thunk `(envHandle, rawExpr)`
    to its canonical `Expr` via `Expr.instantiateMany` (`e_many`). -/
def materializeThunk (pool : WhnfEnvPool) (fuel envHandle : Nat) (rawExpr : Expr) : Expr :=
  materializeSlot pool fuel (.thunk envHandle rawExpr)

/-- Force a thunk entry `(envHandle, bvarIdx)` in `pool` using call-by-need memoization:
    - On memo hit (`readMemo = some cached`), returns `(cached, pool)` immediately without
      re-reducing.
    - On memo miss, materializes the slot via `materializeSlot`, reduces via `whnf`,
      and writes the result into `OFF_WENV_MEMO` in place iff `tripsDelta == 0`
      (preventing fuel-exhausted memo poisoning). -/
def forcePoolSlot (env : Env) (whFuel matFuel tripsDelta : Nat)
    (pool : WhnfEnvPool) (envHandle bvarIdx : Nat) : Option (Expr × WhnfEnvPool) :=
  match pool.readMemo envHandle bvarIdx with
  | some cached => some (cached, pool)
  | none =>
    match pool.readSlot envHandle bvarIdx with
    | none => none
    | some slot =>
      let mat := materializeSlot pool matFuel slot
      let reduced := whnf whFuel env mat
      let pool' :=
        if tripsDelta == 0 then
          pool.writeMemo envHandle bvarIdx reduced
        else
          pool
      some (reduced, pool')

/-! ## 6. Head Reduction Under `envHandle` (`whnfEnvStep`) -/

/-- Active head-plus-lazy-spine machine state inside `wh_loop` / `seek`.
    - `head`: current raw expression
    - `envHandle`: optional snapshot frame in `WhnfEnvPool` (`none` = canonical/empty env)
    - `spine`: applied arguments in left-to-right order, held as lazy `ThunkSlot`s. -/
structure WhnfEnvState where
  head : Expr
  envHandle : Option Nat
  spine : List ThunkSlot
  deriving BEq, Repr

/-- Wrap a raw expression into a `ThunkSlot` under an optional `envHandle`. -/
def wrapUnderEnv (envHandle : Option Nat) (e : Expr) : ThunkSlot :=
  match envHandle with
  | none => .canonical e
  | some h => .thunk h e

/-- Canonical denotation of `(envHandle, head)`. -/
def denoteHead (pool : WhnfEnvPool) (matFuel : Nat)
    (envHandle : Option Nat) (head : Expr) : Expr :=
  match envHandle with
  | none => head
  | some h => materializeThunk pool matFuel h head

/-- Canonical denotation of a `WhnfEnvState` (materializes head and all surviving spine args). -/
def denoteState (pool : WhnfEnvPool) (matFuel : Nat) (st : WhnfEnvState) : Expr :=
  mkAppList (denoteHead pool matFuel st.envHandle st.head)
    (thunkListMap (materializeSlot pool matFuel) st.spine)

/-- Materialize ONLY the surviving neutral spine arguments when `wh_loop` returns
    a canonical `Expr` to `is_def_eq` / `infer_type`. -/
def materializeSurvivingSpine (pool : WhnfEnvPool) (matFuel : Nat)
    (st : WhnfEnvState) : Expr :=
  denoteState pool matFuel st

/-- Lazy projection over a constructor spine of `ThunkSlot`s: selects ONLY field
    `si.numParams + idx` and discards all other spine arguments without materializing them. -/
def reduceProjLazy (si : StructInfo) (idx : Nat) (ctorName : Nat)
    (ctorSpine : List ThunkSlot) : Option ThunkSlot :=
  if ctorName == si.ctorName && ctorSpine.length == si.numParams + si.fieldTypes.length then
    thunkListGet ctorSpine (si.numParams + idx)
  else
    none

/-- Lazy recursor reduction over a spine of `ThunkSlot`s:
    forces ONLY the major premise at `majorIdx` to WHNF, keeps `prefixSlots` and
    `extraSlots` unmaterialized, and discards all index arguments
    `[numParams + numMotives + numMinors .. majorIdx)` without materializing them. -/
def reduceRecLazy (whnfFn : Expr → Expr) (pool : WhnfEnvPool) (matFuel : Nat)
    (recInfo : RecInfo) (ls : List Level)
    (spine : List ThunkSlot) : Option (Expr × List ThunkSlot) :=
  let majorIdx :=
    recInfo.numParams + recInfo.numMotives + recInfo.numMinors + recInfo.numIndices
  if ls.length == recInfo.levelParams.length then
    match thunkListGet spine majorIdx with
    | none => none
    | some majorSlot =>
      let majorWhnf := whnfFn (materializeSlot pool matFuel majorSlot)
      let (mHead, mArgs) := getAppFnArgs majorWhnf
      match mHead with
      | .const ctorName _ =>
        match findRecRule recInfo.rules ctorName with
        | none => none
        | some rule =>
          if mArgs.length == recInfo.numParams + rule.numFields then
            let prefixSlots :=
              thunkListTake (recInfo.numParams + recInfo.numMotives + recInfo.numMinors) spine
            let fields :=
              thunkListMap ThunkSlot.canonical
                (listTake rule.numFields (listDrop recInfo.numParams mArgs))
            let extraSlots := thunkListDrop (majorIdx + 1) spine
            let rhs := Expr.substLevels recInfo.levelParams ls rule.rhs
            some (rhs, prefixSlots ++ fields ++ extraSlots)
          else
            none
      | .bvar _ => none
      | .sort _ => none
      | .app _ _ => none
      | .lam _ _ => none
      | .forallE _ _ => none
      | .letE _ _ _ => none
      | .lit _ => none
      | .proj _ _ _ => none
  else
    none

/-- Single head reduction step directly under `envHandle` for `App`, `BVar`,
    beta `Lam`, zeta `LetE`, `Proj`, and `Rec` major without materializing
    unused spine arguments. Returns `none` when no head step applies (neutral). -/
def whnfEnvStep (env : Env) (whFuel matFuel tripsDelta : Nat)
    (pool : WhnfEnvPool) (st : WhnfEnvState) : Option (WhnfEnvState × WhnfEnvPool) :=
  match st.head with
  | .app fn arg =>
    let argSlot := wrapUnderEnv st.envHandle arg
    some ({ head := fn, envHandle := st.envHandle, spine := argSlot :: st.spine }, pool)
  | .bvar idx =>
    match st.envHandle with
    | none => none
    | some h =>
      match pool.lookupMeta h with
      | none => none
      | some m =>
        if Nat.blt idx m.len then
          match forcePoolSlot env whFuel matFuel tripsDelta pool h idx with
          | some (cached, pool') =>
            some ({ head := cached, envHandle := none, spine := st.spine }, pool')
          | none => none
        else
          some ({ head := .bvar (idx - m.len), envHandle := none, spine := st.spine }, pool)
  | .lam _ body =>
    match st.spine with
    | [] => none
    | argSlot :: restSpine =>
      let baseBindings :=
        match st.envHandle with
        | none => []
        | some h => pool.readEnvSlice h
      let (pool', h') := pool.snapshot (baseBindings ++ [argSlot])
      some ({ head := body, envHandle := some h', spine := restSpine }, pool')
  | .letE _ val body =>
    let valSlot := wrapUnderEnv st.envHandle val
    let baseBindings :=
      match st.envHandle with
      | none => []
      | some h => pool.readEnvSlice h
    let (pool', h') := pool.snapshot (baseBindings ++ [valSlot])
    some ({ head := body, envHandle := some h', spine := st.spine }, pool')
  | .proj sName idx target =>
    let targetWhnf := whnf whFuel env (denoteHead pool matFuel st.envHandle target)
    match env.findStruct sName with
    | none => none
    | some si =>
      let (tHead, tArgs) := getAppFnArgs targetWhnf
      match tHead with
      | .const cName _ =>
        match reduceProjLazy si idx cName (thunkListMap ThunkSlot.canonical tArgs) with
        | some (.canonical fld) =>
          some ({ head := fld, envHandle := none, spine := st.spine }, pool)
        | some (.thunk h' raw') =>
          some ({ head := raw', envHandle := some h', spine := st.spine }, pool)
        | none => none
      | .bvar _ => none
      | .sort _ => none
      | .app _ _ => none
      | .lam _ _ => none
      | .forallE _ _ => none
      | .letE _ _ _ => none
      | .lit _ => none
      | .proj _ _ _ => none
  | .const fnName ls =>
    match env.findRec fnName with
    | some recInfo =>
      match reduceRecLazy (whnf whFuel env) pool matFuel recInfo ls st.spine with
      | some (rhs, newSpine) =>
        some ({ head := rhs, envHandle := none, spine := newSpine }, pool)
      | none => none
    | none => none
  | .sort _ => none
  | .forallE _ _ => none
  | .lit _ => none

/-! ## 7. L2 Scratch WHNF Cache Filter (`l2ScratchWhnfLookup`) -/

/-- Cache tier routing for WHNF memo probes:
    - committed/shared expressions (`e < WHNF_E_SCRATCH_BASE`) probe `OFF_STREAM_WH`
    - transient scratch expressions (`e >= WHNF_E_SCRATCH_BASE`) probe the 128K
      L2-resident `OFF_L2_SCRATCH_WH` cache. -/
inductive WhnfCacheTier where
  | streamWh
  | l2Scratch
  deriving BEq, Repr

/-- Route an expression ID to its WHNF cache tier. -/
def routeWhnfCache (exprId : Nat) : WhnfCacheTier :=
  if Nat.blt exprId WHNF_E_SCRATCH_BASE then .streamWh else .l2Scratch

/-- Direct-mapped slot index inside the 128K L2 scratch WHNF cache (`0 .. 131071`). -/
def l2ScratchSlotIndex (exprId : Nat) : Nat :=
  exprId % L2_SCRATCH_WH_CAP

/-- Entry stored in `OFF_L2_SCRATCH_WH`.
    - `keyExpr`: transient scratch `ExprId` (`>= WHNF_E_SCRATCH_BASE`)
    - `gen`: `K_SCRATCH_GEN` at store time (`0` = empty)
    - `result`: canonical WHNF `ExprId` (`> 0`, bit 63 == 0)
    - `recordedFuel`: `0` iff reduction completed with zero `K_WH_TRIPS` delta;
      `> 0` denotes a fuel-exhausted/incomplete reduction (never served as complete). -/
structure L2ScratchWhnfEntry where
  keyExpr : Nat
  gen : Nat
  result : Nat
  recordedFuel : Nat
  deriving BEq, Repr

/-- Result of querying the Wave 13-2 WHNF cache filter. -/
inductive L2ScratchWhnfLookupResult where
  | routeStreamWh
  | hitL2 (res : Nat)
  | missL2
  deriving BEq, Repr

/-- Predicate authorizing a complete L2 scratch WHNF cache store:
    must be a transient scratch key, positive canonical result (no tagged thunk),
    active `K_SCRATCH_GEN > 0`, and zero `K_WH_TRIPS` delta (`tripsDelta == 0`). -/
def l2ScratchWhnfCanStore (exprId resultExpr curScratchGen tripsDelta : Nat) : Bool :=
  !Nat.blt exprId WHNF_E_SCRATCH_BASE &&
  Nat.blt 0 resultExpr &&
  isCanonicalWord resultExpr &&
  Nat.blt 0 curScratchGen &&
  tripsDelta == 0

/-- Build a validated complete L2 scratch WHNF entry if and only if
    `l2ScratchWhnfCanStore` permits it; returns `none` on `tripsDelta > 0`,
    stale/zero `curScratchGen`, committed keys, or tagged thunk results. -/
def l2ScratchWhnfStore (exprId resultExpr curScratchGen tripsDelta : Nat) :
    Option L2ScratchWhnfEntry :=
  if l2ScratchWhnfCanStore exprId resultExpr curScratchGen tripsDelta then
    some { keyExpr := exprId
         , gen := curScratchGen
         , result := resultExpr
         , recordedFuel := 0
         }
  else
    none

/-- Predicate validating a complete L2 scratch WHNF cache hit against current
    `K_SCRATCH_GEN`, key match, `recordedFuel == 0` (no poisoning), and
    positive canonical result word. -/
def l2ScratchWhnfEntryValid (entry : L2ScratchWhnfEntry)
    (exprId curScratchGen : Nat) : Bool :=
  Nat.blt 0 curScratchGen &&
  entry.gen == curScratchGen &&
  entry.keyExpr == exprId &&
  entry.recordedFuel == 0 &&
  Nat.blt 0 entry.result &&
  isCanonicalWord entry.result

/-- Query the Wave 13-2 WHNF cache filter:
    - committed `exprId < WHNF_E_SCRATCH_BASE` routes to `OFF_STREAM_WH`
    - transient scratch `exprId >= WHNF_E_SCRATCH_BASE` probes the 128K L2 cache
      guarded by `K_SCRATCH_GEN` and `K_WH_TRIPS` (`recordedFuel == 0`). -/
def l2ScratchWhnfLookup (table : Nat → L2ScratchWhnfEntry)
    (exprId curScratchGen : Nat) : L2ScratchWhnfLookupResult :=
  match routeWhnfCache exprId with
  | .streamWh => .routeStreamWh
  | .l2Scratch =>
    let entry := table (l2ScratchSlotIndex exprId)
    if l2ScratchWhnfEntryValid entry exprId curScratchGen then
      .hitL2 entry.result
    else
      .missL2

end Titanium.Kernel
