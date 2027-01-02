import Titanium.Codegen.KernelLower

namespace Titanium.Codegen

open Titanium.Kernel

/-!
# Wave 14-A Persistent-Session Flat-Spine Hash-Consed NbE Codegen

Typed MLIR lowering of `Titanium.Kernel.FlatNbE` and `specs/tla/FlatNbESafety.tla`:
- Persistent cross-declaration `NbeState` control block stored in `st[K_NBE_STATE_PTR]`.
- 32-byte header + inline `u32 x[arity]` flat `Val` records in demand-paged `VALS`.
- Even 32-bit `ValId` (`valId = 2 * wordIdx`, byte offset `valId * 4`).
- Canonical 32-bit `LvlVal`: bit 31 = `1` for concrete `Nat` levels (`Prop = 0x80000000`),
  bit 31 = `0` for hash-consed symbolic levels (`LParam`, `LSucc`, `LMax`, `LIMax`) in `VALS`.
- Universe-polymorphic `vConst`, `vLam`, `vPi`, `vSort`, and struct `Proj` inference
  with zero mutation to the reference kernel arena (`OFF_U_*`, `OFF_P_*`, `OFF_E_*`).
- Open-addressing epoch-stamped `VAL_HT` hash-consing table.
- Exact 64-bit `EQS` conversion cache (`eqsKey(a, b, res)`).
- Strictly `INFO_SHARED`-gated closed `MEMO` table.
- Free-variable-trimmed closures (`gatherByMask` + `ctpopI64` lookup).
- Type-counted locals (`mkLocal` via `countSameDom`).
- Accept-only dual-engine `tlean_nbe_check_def`: returns `1` on verified acceptance
  (setting `K_CLO_TYPE_SORT_U` only on accept), or `0` on fallback with zero mutation
  to the reference kernel arena.
-/

-- FlatVal discriminant tags (0..10 match Titanium.Kernel.FVAL_TAG_*; 11..15 are level nodes)
private def FVAL_TAG_SORT : Nat := 0
private def FVAL_TAG_LOCAL : Nat := 1
private def FVAL_TAG_CONST : Nat := 2
private def FVAL_TAG_APP : Nat := 3
private def FVAL_TAG_LAM : Nat := 4
private def FVAL_TAG_PI : Nat := 5
private def FVAL_TAG_PIL : Nat := 6
private def FVAL_TAG_PROJ : Nat := 7
private def FVAL_TAG_LIT_NAT : Nat := 8
private def FVAL_TAG_LIT_STR : Nat := 9
private def FVAL_TAG_ERASED : Nat := 10
private def FVAL_TAG_LPARAM : Nat := 11
private def FVAL_TAG_LSUCC : Nat := 12
private def FVAL_TAG_LMAX : Nat := 13
private def FVAL_TAG_LIMAX : Nat := 14
private def FVAL_TAG_LVLLIST : Nat := 15

-- 32-bit LvlVal concrete encoding: bit 31 = 1 -> concrete level k = val & 0x7FFFFFFF
def NBE_LVL_CONCRETE_BIT : Nat := 2147483648
def NBE_LVL_PROP : Nat := 2147483648
def NBE_LVL_TYPE0 : Nat := 2147483649

def NBE_STATE_WORDS : Nat := 32

-- Pointer slots in NbeState (i64 index 0..7)
def NBE_P_VALS : Nat := 0
def NBE_P_VAL_HT : Nat := 1
def NBE_P_MEMO : Nat := 2
def NBE_P_EQS : Nat := 3
def NBE_P_FRAME : Nat := 4
def NBE_P_DOMS : Nat := 5
def NBE_P_SCRATCH : Nat := 6
def NBE_P_CONST_TY : Nat := 7

-- Scalar slots in NbeState (i64 index 8..16)
def NBE_EPOCH : Nat := 8
def NBE_VALS_TOP : Nat := 9
def NBE_SCRATCH_SP : Nat := 10
def NBE_OVERFLOW : Nat := 11
def NBE_ERASED_VID : Nat := 12
def NBE_PROP_VID : Nat := 13
def NBE_TYPE0_VID : Nat := 14
def NBE_STATS_ACCEPT : Nat := 15
def NBE_STATS_FALLBACK : Nat := 16
def NBE_P_PMASK : Nat := 17
def NBE_P_FNSHAPE : Nat := 18
def NBE_LAST_ISPROP : Nat := 19
def NBE_STEPS : Nat := 20
def NBE_CTX_EPOCH : Nat := 21
def NBE_TOP_DEPTH : Nat := 22
def NBE_TOP_EPOCH : Nat := 23
def NBE_BAIL_CODE : Nat := 24

private def NBE_MAX_STEPS : Nat := 512
private def NBE_MAX_FUEL : Nat := 256
private def NBE_CTX_EPOCH_BASE : Nat := 16777216

-- 64-bit packed FnShape layout in NBE_P_FNSHAPE[cid]:
--   bit 63     : DONE flag (1 = classified)
--   bits 0..1  : kind (0 = fnNone, 1 = fnArg, 2 = fnProj)
--   bits 2..9  : arity (1..255)
--   bits 10..21: argIdx (for fnArg) or fieldIdx (for fnProj, 0..4095)
--   bits 22..53: struct inductive cid (for fnProj, < C_CAP)
def NBE_SHAPE_DONE_BIT : Nat := 9223372036854775808
def NBE_SHAPE_KIND_NONE : Nat := 0
def NBE_SHAPE_KIND_ARG : Nat := 1
def NBE_SHAPE_KIND_PROJ : Nat := 2
def NBE_SHAPE_KIND_MASK : Nat := 3
def NBE_SHAPE_ARITY_SHIFT : Nat := 2
def NBE_SHAPE_ARITY_MASK : Nat := 255
def NBE_SHAPE_IDX_SHIFT : Nat := 10
def NBE_SHAPE_IDX_MASK : Nat := 4095
def NBE_SHAPE_IND_SHIFT : Nat := 22

private def NBE_PMASK_DONE_BIT : Nat := 72057594037927936
private def NBE_PMASK_RET_PROP_BIT : Nat := 144115188075855872
private def NBE_PMASK_BITS_MASK : Nat := 72057594037927935
private def NBE_NAT_FAST_LIM : Nat := 1073741824

-- Demand-paged table sizes (powers of 2 for hash tables; L2/L3-resident per worker core)
def NBE_VALS_CAP_UNITS : Nat := 134217728
def NBE_VALS_MAX_VID : Nat := 268435456
def NBE_VALS_KEEP_VID : Nat := 201326592
def NBE_VAL_HT_CAP : Nat := 524288
def NBE_VAL_HT_MASK : Nat := 524287
def NBE_MEMO_CAP : Nat := 65536
def NBE_MEMO_MASK : Nat := 65535
def NBE_EQS_CAP : Nat := 65536
def NBE_EQS_MASK : Nat := 65535
def NBE_FRAME_CAP : Nat := 65536
def NBE_SCRATCH_CAP : Nat := 65536

-- Bit masks for parse-time 64-bit ExprInfo (matching NDJsonLower)
private def NBE_INFO_BVAR_MASK : Nat := 2305843009213693951
private def NBE_INFO_OVER : Nat := 2305843009213693952
private def NBE_INFO_MASK62 : Nat := 4611686018427387903
private def NBE_INFO_SHARED : Nat := 9223372036854775808
private def NBE_U32_MASK : Nat := 4294967295
private def NBE_EQS_KEY_MASK : Nat := 18446744073709551614
private def NBE_HASH_MULT : Nat := 11400714819323198485
private def NBE_HASH_FNV : Nat := 1099511628211

/-! ### Minimal Structured MLIR Builder (`FX`) -/

private abbrev FX := Nat → List MLIRStmt × Reg × Nat

private def fv (name : String) : FX :=
  fun i => ([], Reg.named name, i)

private def fc (n : Nat) : FX :=
  fun i => ([.ops [.constI64 (.tmp i) n]], Reg.tmp i, i + 1)

private def fbin (op : Reg → Reg → Reg → MLIROp) (x y : FX) : FX :=
  fun i =>
    let a := x i
    let b := y a.2.2
    let r := Reg.tmp b.2.2
    (a.1 ++ b.1 ++ [.ops [op r a.2.1 b.2.1]], r, b.2.2 + 1)

private def fadd (x y : FX) : FX := fbin MLIROp.addi64 x y
private def fsub (x y : FX) : FX := fbin MLIROp.subi64 x y
private def fmul (x y : FX) : FX := fbin MLIROp.mulI64 x y
private def fdiv (x y : FX) : FX := fbin MLIROp.divui64 x y
private def frem (x y : FX) : FX := fbin MLIROp.remui64 x y
private def fand (x y : FX) : FX := fbin MLIROp.andi64 x y
private def fior (x y : FX) : FX := fbin MLIROp.ori64 x y
private def fxor (x y : FX) : FX := fbin MLIROp.xori64 x y
private def fshl (x y : FX) : FX := fbin MLIROp.shli64 x y
private def fshr (x y : FX) : FX := fbin MLIROp.shrui64 x y

private def fcmp (p : CmpPred) (x y : FX) : FX :=
  fun i =>
    let a := x i
    let b := y a.2.2
    let n := b.2.2
    (a.1 ++ b.1 ++ [.ops
        [ .cmpi64 (.tmp n) p a.2.1 b.2.1
        , .constI64 (.tmp (n + 1)) 1
        , .constI64 (.tmp (n + 2)) 0
        , .selectI64 (.tmp (n + 3)) (.tmp n) (.tmp (n + 1)) (.tmp (n + 2)) ]],
     Reg.tmp (n + 3), n + 4)

private def feqv (x y : FX) : FX := fcmp .eq x y
private def flt (x y : FX) : FX := fcmp .ult x y
private def fis (x : FX) (n : Nat) : FX := feqv x (fc n)
private def fnot (x : FX) : FX := fis x 0
private def finc (x : FX) : FX := fadd x (fc 1)
private def fdec (x : FX) : FX := fsub x (fc 1)
private def fall (xs : List FX) : FX := xs.foldl fand (fc 1)
private def fany (xs : List FX) : FX := xs.foldl fior (fc 0)

private def fcttz (x : FX) : FX :=
  fun i =>
    let a := x i
    let r := Reg.tmp a.2.2
    (a.1 ++ [.ops [.cttzI64 r a.2.1]], r, a.2.2 + 1)

private def fctpop (x : FX) : FX :=
  fun i =>
    let a := x i
    let r := Reg.tmp a.2.2
    (a.1 ++ [.ops [.ctpopI64 r a.2.1]], r, a.2.2 + 1)

private def fbranch (test yes no : FX) : FX :=
  fun i =>
    let a := test i
    let n := a.2.2
    let y := yes (n + 2)
    let z := no y.2.2
    let r := Reg.tmp z.2.2
    (a.1 ++
       [ .ops [.constI64 (.tmp n) 0, .cmpi64 (.tmp (n + 1)) .ugt a.2.1 (.tmp n)]
       , .ifI64 r (.tmp (n + 1)) y.1 y.2.1 z.1 z.2.1 ],
     r, z.2.2 + 1)

private def fargs (xs : List FX) (start : Nat) : List MLIRStmt × List Reg × Nat :=
  xs.foldl (fun acc x =>
    let a := x acc.2.2
    (acc.1 ++ a.1, acc.2.1 ++ [a.2.1], a.2.2)) ([], [], start)

private def fseq (xs : List FX) : FX :=
  fun i => xs.foldl (fun acc x =>
    let a := x acc.2.2
    (acc.1 ++ a.1, a.2.1, a.2.2)) ([], Reg.named "st", i)

private def fbind (name : String) (x : FX) : FX :=
  fun i =>
    let a := x i
    let t := Reg.tmp a.2.2
    (a.1 ++ [.ops [.constI64 t 0, .addi64 (.named name) a.2.1 t]], Reg.named name, a.2.2 + 1)

private def floop (label : String) (names : List String) (init step : List FX) (out : Nat) : FX :=
  fun i =>
    let a := fargs init i
    let n := a.2.2
    let params := (List.range names.length).map (fun k => Reg.tmp (n + k))
    let next := n + names.length
    let b := fargs step (next + 2)
    (a.1 ++
       [ .whileStmts label a.2.1 params
           [.constI64 (.tmp next) 0, .cmpi64 (.tmp (next + 1)) .ugt (.tmp n) (.tmp next)]
           (.tmp (next + 1)) (names.map Reg.named) b.1 b.2.1 ],
     Reg.proj label out, b.2.2)

private def floopVal (label : String) (idx : Nat) : FX :=
  fun i => ([], Reg.proj label idx, i)

private def fcallNbe (fn : String) (xs : List FX) : FX :=
  fun i =>
    let a := fargs xs i
    let r := Reg.tmp a.2.2
    (a.1 ++ [.ops [.callI64 r fn ([Reg.named "st", Reg.named "nbe"] ++ a.2.1)]], r, a.2.2 + 1)

private def fcallNbeOnly (fn : String) (xs : List FX) : FX :=
  fun i =>
    let a := fargs xs i
    let r := Reg.tmp a.2.2
    (a.1 ++ [.ops [.callI64 r fn ([Reg.named "nbe"] ++ a.2.1)]], r, a.2.2 + 1)

private def fcallSt (fn : String) (xs : List FX) : FX :=
  fun i =>
    let a := fargs xs i
    let r := Reg.tmp a.2.2
    (a.1 ++ [.ops [.callI64 r fn ([Reg.named "st"] ++ a.2.1)]], r, a.2.2 + 1)

-- Read i64 from %st (kernel arena; read-only for 100% multi-core thread safety)
private def stRead (off : Nat) : FX :=
  fun i =>
    ([.ops
      [ .constI64 (.tmp i) off
      , .gepI64 (.tmp (i + 1)) (.named "st") (.tmp i)
      , .loadI64Ptr (.tmp (i + 2)) (.tmp (i + 1)) ]],
     Reg.tmp (i + 2), i + 3)

private def stGetArr (base : Nat) (idx : FX) : FX :=
  fun i =>
    let rx := idx i
    let n := rx.2.2
    (rx.1 ++ [.ops
      [ .constI64 (.tmp n) base
      , .addi64 (.tmp (n + 1)) (.tmp n) rx.2.1
      , .gepI64 (.tmp (n + 2)) (.named "st") (.tmp (n + 1))
      , .loadI64Ptr (.tmp (n + 3)) (.tmp (n + 2)) ]],
     Reg.tmp (n + 3), n + 4)

-- Read committed expression AoS fields from %st
private def eWord (wordOff : Nat) (eid : FX) : FX :=
  fun i =>
    let rx := eid i
    let n := rx.2.2
    (rx.1 ++ [.ops
      [ .constI64 (.tmp n) (OFF_E_AOS + wordOff)
      , .constI64 (.tmp (n + 1)) 2
      , .shli64 (.tmp (n + 2)) rx.2.1 (.tmp (n + 1))
      , .addi64 (.tmp (n + 3)) (.tmp n) (.tmp (n + 2))
      , .gepI64 (.tmp (n + 4)) (.named "st") (.tmp (n + 3))
      , .loadI64Ptr (.tmp (n + 5)) (.tmp (n + 4)) ]],
     Reg.tmp (n + 5), n + 6)

private def eTag (eid : FX) : FX := fand (eWord 0 eid) (fc E_TAG_MASK)
private def eA (eid : FX) : FX := eWord 1 eid
private def eB (eid : FX) : FX := eWord 2 eid
private def eC (eid : FX) : FX := eWord 3 eid

-- Load 64-bit ExprInfo word from st[K_NBE_INFO_PTR][eid] (bounds-guarded against scratch exprs >= E_COMMIT_CAP)
private def eInfo (eid : FX) : FX :=
  fun i =>
    let rx := eid i
    let n := rx.2.2
    (rx.1 ++
      [ .ops
          [ .constI64 (.tmp n) E_COMMIT_CAP
          , .cmpi64 (.tmp (n + 1)) .ult rx.2.1 (.tmp n)
          , .constI64 (.tmp (n + 2)) NBE_INFO_OVER ]
      , .ifI64 (.tmp (n + 8)) (.tmp (n + 1))
          [ .ops
              [ .constI64 (.tmp (n + 3)) K_NBE_INFO_PTR
              , .gepI64 (.tmp (n + 4)) (.named "st") (.tmp (n + 3))
              , .loadPtr (.tmp (n + 5)) (.tmp (n + 4))
              , .gepI64 (.tmp (n + 6)) (.tmp (n + 5)) rx.2.1
              , .loadI64Ptr (.tmp (n + 7)) (.tmp (n + 6)) ] ]
          (.tmp (n + 7))
          [] (.tmp (n + 2)) ],
     Reg.tmp (n + 8), n + 9)

-- Read/write scalar i64 slot in %nbe
private def nbeRead (slot : Nat) : FX :=
  fun i =>
    ([.ops
      [ .constI64 (.tmp i) slot
      , .gepI64 (.tmp (i + 1)) (.named "nbe") (.tmp i)
      , .loadI64Ptr (.tmp (i + 2)) (.tmp (i + 1)) ]],
     Reg.tmp (i + 2), i + 3)

private def nbeWrite (slot : Nat) (val : FX) : FX :=
  fun i =>
    let rv := val i
    let n := rv.2.2
    (rv.1 ++ [.ops
      [ .constI64 (.tmp n) slot
      , .gepI64 (.tmp (n + 1)) (.named "nbe") (.tmp n)
      , .storeI64Ptr rv.2.1 (.tmp (n + 1)) ]],
     rv.2.1, n + 2)

/-- Record the first cold-path bailout reason code (`1..8`) in `nbe[NBE_BAIL_CODE]` and return `0`. -/
private def nbeSetBail (code : Nat) : FX :=
  fbranch (fnot (nbeRead NBE_BAIL_CODE))
    (fseq [nbeWrite NBE_BAIL_CODE (fc code), fc 0])
    (fc 0)

-- Load/store i64 element at index `idx` of pointer buffer stored at nbe[ptrSlot]
private def pLoadI64 (ptrSlot : Nat) (idx : FX) : FX :=
  fun i =>
    let rx := idx i
    let n := rx.2.2
    (rx.1 ++ [.ops
      [ .constI64 (.tmp n) ptrSlot
      , .gepI64 (.tmp (n + 1)) (.named "nbe") (.tmp n)
      , .loadPtr (.tmp (n + 2)) (.tmp (n + 1))
      , .gepI64 (.tmp (n + 3)) (.tmp (n + 2)) rx.2.1
      , .loadI64Ptr (.tmp (n + 4)) (.tmp (n + 3)) ]],
     Reg.tmp (n + 4), n + 5)

private def pStoreI64 (ptrSlot : Nat) (idx val : FX) : FX :=
  fun i =>
    let rx := idx i
    let rv := val rx.2.2
    let n := rv.2.2
    (rx.1 ++ rv.1 ++ [.ops
      [ .constI64 (.tmp n) ptrSlot
      , .gepI64 (.tmp (n + 1)) (.named "nbe") (.tmp n)
      , .loadPtr (.tmp (n + 2)) (.tmp (n + 1))
      , .gepI64 (.tmp (n + 3)) (.tmp (n + 2)) rx.2.1
      , .storeI64Ptr rv.2.1 (.tmp (n + 3)) ]],
     rv.2.1, n + 4)

-- Load/store u32 (zero-extended to i64) element at index `idx` of pointer buffer at nbe[ptrSlot]
private def pLoadU32 (ptrSlot : Nat) (idx : FX) : FX :=
  fun i =>
    let rx := idx i
    let n := rx.2.2
    (rx.1 ++ [.ops
      [ .constI64 (.tmp n) ptrSlot
      , .gepI64 (.tmp (n + 1)) (.named "nbe") (.tmp n)
      , .loadPtr (.tmp (n + 2)) (.tmp (n + 1))
      , .gepI32 (.tmp (n + 3)) (.tmp (n + 2)) rx.2.1
      , .loadI32Ptr (.tmp (n + 4)) (.tmp (n + 3)) ]],
     Reg.tmp (n + 4), n + 5)

private def pStoreU32 (ptrSlot : Nat) (idx val : FX) : FX :=
  fun i =>
    let rx := idx i
    let rv := val rx.2.2
    let n := rv.2.2
    (rx.1 ++ rv.1 ++ [.ops
      [ .constI64 (.tmp n) ptrSlot
      , .gepI64 (.tmp (n + 1)) (.named "nbe") (.tmp n)
      , .loadPtr (.tmp (n + 2)) (.tmp (n + 1))
      , .gepI32 (.tmp (n + 3)) (.tmp (n + 2)) rx.2.1
      , .storeI32Ptr rv.2.1 (.tmp (n + 3)) ]],
     rv.2.1, n + 4)

-- Read FlatVal fields from VALS using even ValId (word index = vid >> 1, u32 index = vid)
private def valW1 (vid : FX) : FX := pLoadI64 NBE_P_VALS (fadd (fshr vid (fc 1)) (fc 1))
private def valW2 (vid : FX) : FX := pLoadI64 NBE_P_VALS (fadd (fshr vid (fc 1)) (fc 2))
private def valW3 (vid : FX) : FX := pLoadI64 NBE_P_VALS (fadd (fshr vid (fc 1)) (fc 3))
private def valTag (vid : FX) : FX := fand (valW1 vid) (fc 255)
private def valArity (vid : FX) : FX := fshr (valW1 vid) (fc 32)
-- Inline u32 slot x[k] starts at byte 32 = u32 offset (vid + 8)
private def valSlot (vid k : FX) : FX := pLoadU32 NBE_P_VALS (fadd (fadd vid (fc 8)) k)

-- Closure packing helpers for vLam / vPi:
--   w2 = (uparams << 32) | bodyId
--   w3 = (lvVid << 32) | domVid   (for vLam, domVid = 0, so lvVid = w3 >> 32)
private def packU32Pair (hi lo : FX) : FX := fior (fshl hi (fc 32)) (fand lo (fc NBE_U32_MASK))
private def cloBody (vid : FX) : FX := fand (valW2 vid) (fc NBE_U32_MASK)
private def cloUParams (vid : FX) : FX := fshr (valW2 vid) (fc 32)
private def cloDom (vid : FX) : FX := fand (valW3 vid) (fc NBE_U32_MASK)
private def cloLvVid (vid : FX) : FX := fshr (valW3 vid) (fc 32)

private def fnNbe (name : String) (args : List String) (body : FX) : MLIRFunc :=
  let a := body 0
  { name := name
    params := [(Reg.named "st", .ptr), (Reg.named "nbe", .ptr)] ++ args.map (fun s => (Reg.named s, .i64))
    retTy := .i64
    ops := []
    stmts := a.1
    retVal := a.2.1 }

private def fnNbeOnly (name : String) (args : List String) (body : FX) : MLIRFunc :=
  let a := body 0
  { name := name
    params := [(Reg.named "nbe", .ptr)] ++ args.map (fun s => (Reg.named s, .i64))
    retTy := .i64
    ops := []
    stmts := a.1
    retVal := a.2.1 }

/-! ### 1. Hash-Consed FlatVal Interning (`VALS` + `VAL_HT`) -/

private def nbeInternFn : MLIRFunc :=
  let tag := fv "tag"
  let a := fv "a"
  let b := fv "b"
  let sbase := fv "sbase"
  let arity := fv "arity"
  let hashStep := fseq
    [ fbind "sv" (pLoadU32 NBE_P_SCRATCH (fadd sbase (fv "hi")))
    , fbind "nh" (fmul (fxor (fv "h") (fadd (fv "sv") (fc 1))) (fc NBE_HASH_FNV))
    , fbind "hi1" (finc (fv "hi"))
    , flt (fv "hi1") arity ]
  let eqSlots := fseq
    [ fbind "x1" (valSlot (fv "cand") (fv "ei"))
    , fbind "x2" (pLoadU32 NBE_P_SCRATCH (fadd sbase (fv "ei")))
    , fbind "same" (feqv (fv "x1") (fv "x2"))
    , fbind "ei1" (finc (fv "ei"))
    , fand (fv "same") (flt (fv "ei1") arity) ]
  let probeStep := fseq
    [ fbind "slot" (fand (fadd (fv "b0") (fv "pi")) (fc NBE_VAL_HT_MASK))
    , fbind "w0" (pLoadI64 NBE_P_VAL_HT (fshl (fv "slot") (fc 1)))
    , fbind "ep" (fshr (fv "w0") (fc 32))
    , fbind "cand" (fand (fv "w0") (fc NBE_U32_MASK))
    , fbind "isEmpty" (fnot (feqv (fv "ep") (fv "curEp")))
    , fbind "hit"
        (fbranch (fv "isEmpty") (fc 0)
          (fbranch (feqv (pLoadI64 NBE_P_VAL_HT (finc (fshl (fv "slot") (fc 1)))) (fv "h64"))
            (fbranch
              (fall [feqv (valW1 (fv "cand")) (fv "w1"),
                     feqv (valW2 (fv "cand")) a,
                     feqv (valW3 (fv "cand")) b])
              (fbranch (flt (fc 0) arity)
                (floop "ieq" ["ego", "ei", "eok"] [fc 1, fc 0, fc 1]
                  [eqSlots, fv "ei1", fv "same"] 2)
                (fc 1))
              (fc 0))
            (fc 0)))
    , fbind "found1" (fbranch (fv "hit") (fv "cand") (fc 0))
    , fbind "insSlot" (fbranch (fand (fv "isEmpty") (fis (fv "ins") NBE_VAL_HT_CAP)) (fv "slot") (fv "ins"))
    , fbind "pi1" (finc (fv "pi"))
    , fall [fnot (fv "hit"), fnot (fv "isEmpty"), flt (fv "pi1") (fc 16)] ]
  let copySlots := fseq
    [ fbind "cv" (pLoadU32 NBE_P_SCRATCH (fadd sbase (fv "ci")))
    , pStoreU32 NBE_P_VALS (fadd (fadd (fv "vid") (fc 8)) (fv "ci")) (fv "cv")
    , fbind "ci1" (finc (fv "ci"))
    , flt (fv "ci1") arity ]
  fnNbeOnly "tlean_nbe_intern" ["tag", "a", "b", "sbase", "arity"]
    (fseq
      [ fbind "w1" (fior (fshl arity (fc 32)) (fand tag (fc 255)))
      , fbind "h0" (fmul (fxor (fmul (fxor (fmul (fxor (fc 14695981039346656037) (fv "w1")) (fc NBE_HASH_FNV)) a) (fc NBE_HASH_FNV)) b) (fc NBE_HASH_FNV))
      , fbind "h64"
          (fbranch (flt (fc 0) arity)
            (floop "ihash" ["go", "hi", "h"] [fc 1, fc 0, fv "h0"]
              [hashStep, fv "hi1", fv "nh"] 2)
            (fv "h0"))
      , fbind "curEp" (nbeRead NBE_EPOCH)
      , fbind "b0" (fand (fshr (fmul (fv "h64") (fc NBE_HASH_MULT)) (fc 45)) (fc NBE_VAL_HT_MASK))
      , fbind "foundRes"
          (floop "iprobe" ["go", "pi", "found", "ins"] [fc 1, fc 0, fc 0, fc NBE_VAL_HT_CAP]
            [probeStep, fv "pi1", fv "found1", fv "insSlot"] 2)
      , fbind "insRes" (floopVal "iprobe" 3)
      , fbranch (flt (fc 0) (fv "foundRes"))
          (fv "foundRes")
          (fseq
            [ fbind "vid" (nbeRead NBE_VALS_TOP)
            , fbind "units" (fadd (fc 4) (fshr (finc arity) (fc 1)))
            , fbind "nextVid" (fadd (fv "vid") (fshl (fv "units") (fc 1)))
            , fbranch (flt (fc NBE_VALS_MAX_VID) (fv "nextVid"))
                (fseq [nbeWrite NBE_OVERFLOW (fc 1), nbeSetBail 3])
                (fseq
                  [ nbeWrite NBE_VALS_TOP (fv "nextVid")
                  , fbind "wBase" (fshr (fv "vid") (fc 1))
                  , pStoreI64 NBE_P_VALS (fv "wBase") (fv "h64")
                  , pStoreI64 NBE_P_VALS (finc (fv "wBase")) (fv "w1")
                  , pStoreI64 NBE_P_VALS (fadd (fv "wBase") (fc 2)) a
                  , pStoreI64 NBE_P_VALS (fadd (fv "wBase") (fc 3)) b
                  , fbranch (flt (fc 0) arity)
                      (floop "icopy" ["go", "ci"] [fc 1, fc 0]
                        [copySlots, fv "ci1"] 0)
                      (fc 0)
                  , fbind "target" (fbranch (flt (fv "insRes") (fc NBE_VAL_HT_CAP)) (fv "insRes") (fv "b0"))
                  , pStoreI64 NBE_P_VAL_HT (fshl (fv "target") (fc 1)) (fior (fshl (fv "curEp") (fc 32)) (fv "vid"))
                  , pStoreI64 NBE_P_VAL_HT (finc (fshl (fv "target") (fc 1))) (fv "h64")
                  , fv "vid" ]) ]) ])

/-! ### 2. Persistent Session Init, Free, and Bounded Reset -/

private def allocBufInto (ptrSlot count elemSize : Nat) : FX :=
  fun i =>
    ([ .ops
        [ .constI64 (.tmp i) count
        , .constI64 (.tmp (i + 1)) elemSize
        , .callExtern (.tmp (i + 2)) "calloc" [.tmp i, .tmp (i + 1)] [.i64, .i64] .ptr
        , .constI64 (.tmp (i + 3)) ptrSlot
        , .gepI64 (.tmp (i + 4)) (.named "nbe") (.tmp (i + 3))
        , .storePtr (.tmp (i + 2)) (.tmp (i + 4))
        , .nullPtr (.tmp (i + 5))
        , .ptrNe (.tmp (i + 6)) (.tmp (i + 2)) (.tmp (i + 5))
        , .constI64 (.tmp (i + 7)) 1
        , .constI64 (.tmp (i + 8)) 0
        , .selectI64 (.tmp (i + 9)) (.tmp (i + 6)) (.tmp (i + 7)) (.tmp (i + 8)) ] ],
     Reg.tmp (i + 9), i + 10)

private def freeBufAt (ptrSlot : Nat) : FX :=
  fun i =>
    ([ .ops
        [ .constI64 (.tmp i) ptrSlot
        , .gepI64 (.tmp (i + 1)) (.named "nbe") (.tmp i)
        , .loadPtr (.tmp (i + 2)) (.tmp (i + 1))
        , .nullPtr (.tmp (i + 3))
        , .ptrNe (.tmp (i + 4)) (.tmp (i + 2)) (.tmp (i + 3))
        , .constI64 (.tmp (i + 5)) 0 ]
     , .ifI64 (.tmp (i + 6)) (.tmp (i + 4))
        [ .ops
            [ .callVoidExtern "free" [.tmp (i + 2)] [.ptr]
            , .storePtr (.tmp (i + 3)) (.tmp (i + 1)) ] ]
        (.tmp (i + 5))
        [] (.tmp (i + 5)) ],
     Reg.tmp (i + 6), i + 7)

private def nbeSeedSingletons : FX :=
  fseq
    [ nbeWrite NBE_VALS_TOP (fc 2)
    , nbeWrite NBE_SCRATCH_SP (fc 0)
    , nbeWrite NBE_OVERFLOW (fc 0)
    , nbeWrite NBE_ERASED_VID (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_ERASED, fc 0, fc 0, fc 0, fc 0])
    , nbeWrite NBE_PROP_VID (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_SORT, fc NBE_LVL_PROP, fc 0, fc 0, fc 0])
    , nbeWrite NBE_TYPE0_VID (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_SORT, fc NBE_LVL_TYPE0, fc 0, fc 0, fc 0])
    , fc 1 ]

private def nbeInitStateFn : MLIRFunc :=
  fnNbeOnly "tlean_nbe_init_tables" []
    (fseq
      [ fbind "ok"
          (fall
            [ allocBufInto NBE_P_VALS NBE_VALS_CAP_UNITS 8
            , allocBufInto NBE_P_VAL_HT (NBE_VAL_HT_CAP * 2) 8
            , allocBufInto NBE_P_MEMO (NBE_MEMO_CAP * 2) 8
            , allocBufInto NBE_P_EQS (NBE_EQS_CAP * 2) 8
            , allocBufInto NBE_P_FRAME NBE_FRAME_CAP 4
            , allocBufInto NBE_P_DOMS NBE_FRAME_CAP 4
            , allocBufInto NBE_P_SCRATCH NBE_SCRATCH_CAP 4
            , allocBufInto NBE_P_CONST_TY C_CAP 8
            , allocBufInto NBE_P_PMASK C_CAP 8
            , allocBufInto NBE_P_FNSHAPE C_CAP 8 ])
      , fbranch (fv "ok")
          (fseq
            [ nbeWrite NBE_EPOCH (fc 1)
            , nbeWrite NBE_CTX_EPOCH (fc NBE_CTX_EPOCH_BASE)
            , nbeWrite NBE_TOP_DEPTH (fc 0)
            , nbeWrite NBE_TOP_EPOCH (fc NBE_CTX_EPOCH_BASE)
            , nbeWrite NBE_STATS_ACCEPT (fc 0)
            , nbeWrite NBE_STATS_FALLBACK (fc 0)
            , nbeSeedSingletons ])
          (fc 0) ])

private def nbeInitFn : MLIRFunc :=
  { name := "tlean_nbe_init"
    params := [(Reg.named "st", .ptr)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (.named "ns_cnt") NBE_STATE_WORDS
          , .constI64 (.named "ns_sz") 8
          , .callExtern (.named "nbe") "calloc" [.named "ns_cnt", .named "ns_sz"] [.i64, .i64] .ptr
          , .constI64 (.named "ns_off") K_NBE_STATE_PTR
          , .gepI64 (.named "ns_slot") (.named "st") (.named "ns_off")
          , .storePtr (.named "nbe") (.named "ns_slot")
          , .nullPtr (.named "ns_null")
          , .ptrNe (.named "ns_ok") (.named "nbe") (.named "ns_null")
          , .constI64 (.named "ns_z") 0 ]
      , .ifI64 (.named "ns_res") (.named "ns_ok")
          [ .ops [ .callI64 (.named "ns_init_ok") "tlean_nbe_init_tables" [.named "nbe"] ] ]
          (.named "ns_init_ok")
          [] (.named "ns_z") ]
    retVal := Reg.named "ns_res" }

private def nbeFreeTablesFn : MLIRFunc :=
  fnNbeOnly "tlean_nbe_free_tables" []
    (fseq
      [ freeBufAt NBE_P_VALS
      , freeBufAt NBE_P_VAL_HT
      , freeBufAt NBE_P_MEMO
      , freeBufAt NBE_P_EQS
      , freeBufAt NBE_P_FRAME
      , freeBufAt NBE_P_DOMS
      , freeBufAt NBE_P_SCRATCH
      , freeBufAt NBE_P_CONST_TY
      , freeBufAt NBE_P_PMASK
      , freeBufAt NBE_P_FNSHAPE
      , fc 0 ])

private def nbeFreeFn : MLIRFunc :=
  { name := "tlean_nbe_free"
    params := [(Reg.named "st", .ptr)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (.named "nf_off") K_NBE_STATE_PTR
          , .gepI64 (.named "nf_slot") (.named "st") (.named "nf_off")
          , .loadPtr (.named "nbe") (.named "nf_slot")
          , .nullPtr (.named "nf_null")
          , .ptrNe (.named "nf_ok") (.named "nbe") (.named "nf_null")
          , .constI64 (.named "nf_z") 0 ]
      , .ifI64 (.named "nf_res") (.named "nf_ok")
          [ .ops
              [ .callI64 (.named "nf_ft") "tlean_nbe_free_tables" [.named "nbe"]
              , .callVoidExtern "free" [.named "nbe"] [.ptr]
              , .storePtr (.named "nf_null") (.named "nf_slot") ] ]
          (.named "nf_z")
          [] (.named "nf_z") ]
    retVal := Reg.named "nf_res" }

/-- Allocate and initialize a standalone thread-local `NbeState` for multi-core workers.
    Does NOT touch `st[K_NBE_STATE_PTR]`; returns `null` on OOM. -/
private def nbeInitLocalFn : MLIRFunc :=
  { name := "tlean_nbe_init_local"
    params := [(Reg.named "st", .ptr)]
    retTy := .ptr
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (.named "wa_cnt") NBE_STATE_WORDS
          , .constI64 (.named "wa_sz") 8
          , .callExtern (.named "nbe") "calloc" [.named "wa_cnt", .named "wa_sz"] [.i64, .i64] .ptr
          , .nullPtr (.named "wa_null")
          , .ptrNe (.named "wa_ok") (.named "nbe") (.named "wa_null")
          , .constI64 (.named "wa_z") 0
          , .constI64 (.named "wa_one") 1 ]
      , .ifI64 (.named "wa_init_ok") (.named "wa_ok")
          [ .ops [ .callI64 (.named "wa_it") "tlean_nbe_init_tables" [.named "nbe"] ]
          , .ops [ .cmpi64 (.named "wa_bad") .eq (.named "wa_it") (.named "wa_z") ]
          , .ifI64 (.named "wa_mark") (.named "wa_bad")
              [ .ops
                  [ .constI64 (.named "wa_ovoff") NBE_OVERFLOW
                  , .gepI64 (.named "wa_ovslot") (.named "nbe") (.named "wa_ovoff")
                  , .storeI64Ptr (.named "wa_one") (.named "wa_ovslot") ] ]
              (.named "wa_z")
              [] (.named "wa_z") ]
          (.named "wa_it")
          [] (.named "wa_z") ]
    retVal := Reg.named "nbe" }

/-- Free a standalone thread-local `NbeState` created by `tlean_nbe_init_local`. -/
private def nbeFreeLocalFn : MLIRFunc :=
  { name := "tlean_nbe_free_local"
    params := [(Reg.named "nbe", .ptr)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .nullPtr (.named "wf_null")
          , .ptrNe (.named "wf_ok") (.named "nbe") (.named "wf_null")
          , .constI64 (.named "wf_z") 0 ]
      , .ifI64 (.named "wf_res") (.named "wf_ok")
          [ .ops
              [ .callI64 (.named "wf_ft") "tlean_nbe_free_tables" [.named "nbe"]
              , .callVoidExtern "free" [.named "nbe"] [.ptr] ] ]
          (.named "wf_z")
          [] (.named "wf_z") ]
    retVal := Reg.named "wf_res" }

private def nbeResetIfNeededFn : MLIRFunc :=
  fnNbeOnly "tlean_nbe_reset_if_needed" []
    (fbranch
      (fany [flt (fc NBE_VALS_KEEP_VID) (nbeRead NBE_VALS_TOP), nbeRead NBE_OVERFLOW])
      (fseq
        [ freeBufAt NBE_P_VALS
        , fbind "ok" (allocBufInto NBE_P_VALS NBE_VALS_CAP_UNITS 8)
        , fbranch (fv "ok")
            (fseq
              [ nbeWrite NBE_EPOCH (finc (nbeRead NBE_EPOCH))
              , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
              , nbeWrite NBE_TOP_EPOCH (nbeRead NBE_CTX_EPOCH)
              , nbeSeedSingletons ])
            (fseq [nbeWrite NBE_OVERFLOW (fc 1), fc 0]) ])
      (fc 1))

/-! ### 3. Exact 64-bit `EQS` Cache & `shared`-Gated `MEMO` -/

private def nbeEqsGetFn : MLIRFunc :=
  let v1 := fv "v1"
  let v2 := fv "v2"
  fnNbeOnly "tlean_nbe_eqs_get" ["v1", "v2"]
    (fseq
      [ fbind "le" (fnot (flt v2 v1))
      , fbind "lo" (fbranch (fv "le") v1 v2)
      , fbind "hi" (fbranch (fv "le") v2 v1)
      , fbind "kbase" (fior (fshl (fv "lo") (fc 32)) (fv "hi"))
      , fbind "idx" (fand (fshr (fmul (fv "kbase") (fc NBE_HASH_MULT)) (fc 48)) (fc NBE_EQS_MASK))
      , fbind "ep" (pLoadI64 NBE_P_EQS (fshl (fv "idx") (fc 1)))
      , fbranch (feqv (fv "ep") (nbeRead NBE_EPOCH))
          (fseq
            [ fbind "packed" (pLoadI64 NBE_P_EQS (finc (fshl (fv "idx") (fc 1))))
            , fbranch (feqv (fand (fv "packed") (fc NBE_EQS_KEY_MASK)) (fv "kbase"))
                (fand (fv "packed") (fc 1))
                (fc 2) ])
          (fc 2) ])

private def nbeEqsPutFn : MLIRFunc :=
  let v1 := fv "v1"
  let v2 := fv "v2"
  let res := fv "res"
  fnNbeOnly "tlean_nbe_eqs_put" ["v1", "v2", "res"]
    (fseq
      [ fbind "le" (fnot (flt v2 v1))
      , fbind "lo" (fbranch (fv "le") v1 v2)
      , fbind "hi" (fbranch (fv "le") v2 v1)
      , fbind "kbase" (fior (fshl (fv "lo") (fc 32)) (fv "hi"))
      , fbind "idx" (fand (fshr (fmul (fv "kbase") (fc NBE_HASH_MULT)) (fc 48)) (fc NBE_EQS_MASK))
      , pStoreI64 NBE_P_EQS (fshl (fv "idx") (fc 1)) (nbeRead NBE_EPOCH)
      , pStoreI64 NBE_P_EQS (finc (fshl (fv "idx") (fc 1))) (fior (fv "kbase") (fand res (fc 1)))
      , res ])

private def nbeMemoGetFn : MLIRFunc :=
  let eid := fv "eid"
  let depth := fv "depth"
  fnNbe "tlean_nbe_memo_get" ["eid", "depth"]
    (fseq
      [ fbind "info" (eInfo eid)
      , fbranch (flt (fc 0) (fand (fv "info") (fc NBE_INFO_SHARED)))
          (fseq
            [ fbind "isClosed" (fnot (fand (fv "info") (fc NBE_INFO_MASK62)))
            , fbranch (fany [fv "isClosed", flt depth (fc NBE_FRAME_CAP)])
                (fseq
                  [ fbind "ep"
                      (fbranch (fv "isClosed")
                        (nbeRead NBE_EPOCH)
                        (fbranch (feqv depth (nbeRead NBE_TOP_DEPTH))
                          (nbeRead NBE_TOP_EPOCH)
                          (nbeRead NBE_CTX_EPOCH)))
                  , fbind "want" (fior (fshl (fv "ep") (fc 32)) eid)
                  , fbind "idx" (fand (fshr (fmul (fv "want") (fc NBE_HASH_MULT)) (fc 48)) (fc NBE_MEMO_MASK))
                  , fbind "w0" (pLoadI64 NBE_P_MEMO (fshl (fv "idx") (fc 1)))
                  , fbranch (feqv (fv "w0") (fv "want"))
                      (pLoadI64 NBE_P_MEMO (finc (fshl (fv "idx") (fc 1))))
                      (fc 0) ])
                (fc 0) ])
          (fc 0) ])

private def nbeMemoPutFn : MLIRFunc :=
  let eid := fv "eid"
  let depth := fv "depth"
  let valVid := fv "valVid"
  let tyVid := fv "tyVid"
  fnNbe "tlean_nbe_memo_put" ["eid", "depth", "valVid", "tyVid"]
    (fseq
      [ fbind "info" (eInfo eid)
      , fbranch (flt (fc 0) (fand (fv "info") (fc NBE_INFO_SHARED)))
          (fseq
            [ fbind "isClosed" (fnot (fand (fv "info") (fc NBE_INFO_MASK62)))
            , fbranch (fany [fv "isClosed", flt depth (fc NBE_FRAME_CAP)])
                (fseq
                  [ fbind "ep"
                      (fbranch (fv "isClosed")
                        (nbeRead NBE_EPOCH)
                        (fbranch (feqv depth (nbeRead NBE_TOP_DEPTH))
                          (nbeRead NBE_TOP_EPOCH)
                          (nbeRead NBE_CTX_EPOCH)))
                  , fbind "want" (fior (fshl (fv "ep") (fc 32)) eid)
                  , fbind "idx" (fand (fshr (fmul (fv "want") (fc NBE_HASH_MULT)) (fc 48)) (fc NBE_MEMO_MASK))
                  , fbind "oldW0" (pLoadI64 NBE_P_MEMO (fshl (fv "idx") (fc 1)))
                  , fbind "oldW1" (fbranch (feqv (fv "oldW0") (fv "want"))
                      (pLoadI64 NBE_P_MEMO (finc (fshl (fv "idx") (fc 1)))) (fc 0))
                  , fbind "nv" (fbranch (flt (fc 0) valVid) valVid (fshr (fv "oldW1") (fc 32)))
                  , fbind "nt" (fbranch (flt (fc 0) tyVid) tyVid (fand (fv "oldW1") (fc NBE_U32_MASK)))
                  , pStoreI64 NBE_P_MEMO (fshl (fv "idx") (fc 1)) (fv "want")
                  , pStoreI64 NBE_P_MEMO (finc (fshl (fv "idx") (fc 1))) (fior (fshl (fv "nv") (fc 32)) (fv "nt"))
                  , fc 1 ])
                (fc 0) ])
          (fc 0) ])

/-! ### 4. Canonical 32-bit Universe Levels (Concrete + Symbolic, Zero Arena Mutation) -/

private def nbeLvlSuccFn : MLIRFunc :=
  let l := fv "l"
  fnNbeOnly "tlean_nbe_lvl_succ" ["l"]
    (fbranch (fnot l) (fc 0)
      (fbranch (fand l (fc NBE_LVL_CONCRETE_BIT))
        (finc l)
        (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LSUCC, l, fc 0, fc 0, fc 0])))

private def nbeLvlMaxFn : MLIRFunc :=
  let a := fv "a"
  let b := fv "b"
  fnNbeOnly "tlean_nbe_lvl_max" ["a", "b"]
    (fbranch (fany [fnot a, fnot b]) (fc 0)
      (fbranch (feqv a b) a
        (fbranch (fis a NBE_LVL_PROP) b
          (fbranch (fis b NBE_LVL_PROP) a
            (fbranch (fand (fand a (fc NBE_LVL_CONCRETE_BIT)) (fand b (fc NBE_LVL_CONCRETE_BIT)))
              (fbranch (flt a b) b a)
              (fseq
                [ fbind "aDom"
                    (fbranch (fnot (fand a (fc NBE_LVL_CONCRETE_BIT)))
                      (fany [fand (fis (valTag a) FVAL_TAG_LSUCC) (feqv (valW2 a) b),
                             fand (fis (valTag a) FVAL_TAG_LMAX) (fany [feqv (valW2 a) b, feqv (valW3 a) b])])
                      (fc 0))
                , fbranch (fv "aDom") a
                    (fseq
                      [ fbind "bDom"
                          (fbranch (fnot (fand b (fc NBE_LVL_CONCRETE_BIT)))
                            (fany [fand (fis (valTag b) FVAL_TAG_LSUCC) (feqv (valW2 b) a),
                                   fand (fis (valTag b) FVAL_TAG_LMAX) (fany [feqv (valW2 b) a, feqv (valW3 b) a])])
                            (fc 0))
                      , fbranch (fv "bDom") b
                          (fseq
                            [ fbind "le" (flt a b)
                            , fbind "lo" (fbranch (fv "le") a b)
                            , fbind "hi" (fbranch (fv "le") b a)
                            , fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LMAX, fv "lo", fv "hi", fc 0, fc 0] ]) ]) ]))))))

/-- Return `1` iff canonical 32-bit `LvlVal` `l` is provably strictly positive (`>= 1`). -/
private def nbeLvlIsNonZeroFn : MLIRFunc :=
  let l := fv "l"
  let fuel := fv "fuel"
  fnNbeOnly "tlean_nbe_lvl_is_nonzero" ["l", "fuel"]
    (fbranch (fany [fnot l, fnot fuel]) (fc 0)
      (fbranch (fand l (fc NBE_LVL_CONCRETE_BIT))
        (flt (fc NBE_LVL_PROP) l)
        (fseq
          [ fbind "ltg" (valTag l)
          , fbranch (fis (fv "ltg") FVAL_TAG_LSUCC) (fc 1)
              (fbranch (fis (fv "ltg") FVAL_TAG_LMAX)
                (fbranch (fcallNbeOnly "tlean_nbe_lvl_is_nonzero" [valW2 l, fdec fuel])
                  (fc 1)
                  (fcallNbeOnly "tlean_nbe_lvl_is_nonzero" [valW3 l, fdec fuel]))
                (fbranch (fis (fv "ltg") FVAL_TAG_LIMAX)
                  (fcallNbeOnly "tlean_nbe_lvl_is_nonzero" [valW3 l, fdec fuel])
                  (fc 0))) ])))

/-- Semantic equality on canonical 32-bit `LvlVal`s (handles commutativity & structural rules). -/
private def nbeLvlEqFn : MLIRFunc :=
  let a := fv "a"
  let b := fv "b"
  let fuel := fv "fuel"
  fnNbeOnly "tlean_nbe_lvl_eq" ["a", "b", "fuel"]
    (fbranch (feqv a b) (fc 1)
      (fbranch (fany [fnot fuel, fand a (fc NBE_LVL_CONCRETE_BIT), fand b (fc NBE_LVL_CONCRETE_BIT)])
        (fc 0)
        (fseq
          [ fbind "ta" (valTag a)
          , fbind "tb" (valTag b)
          , fbranch (fnot (feqv (fv "ta") (fv "tb"))) (fc 0)
              (fbranch (fis (fv "ta") FVAL_TAG_LSUCC)
                (fcallNbeOnly "tlean_nbe_lvl_eq" [valW2 a, valW2 b, fdec fuel])
                (fbranch (fis (fv "ta") FVAL_TAG_LMAX)
                  (fbranch
                    (fand (fcallNbeOnly "tlean_nbe_lvl_eq" [valW2 a, valW2 b, fdec fuel])
                          (fcallNbeOnly "tlean_nbe_lvl_eq" [valW3 a, valW3 b, fdec fuel]))
                    (fc 1)
                    (fand (fcallNbeOnly "tlean_nbe_lvl_eq" [valW2 a, valW3 b, fdec fuel])
                          (fcallNbeOnly "tlean_nbe_lvl_eq" [valW3 a, valW2 b, fdec fuel])))
                  (fbranch (fis (fv "ta") FVAL_TAG_LIMAX)
                    (fand (fcallNbeOnly "tlean_nbe_lvl_eq" [valW2 a, valW2 b, fdec fuel])
                          (fcallNbeOnly "tlean_nbe_lvl_eq" [valW3 a, valW3 b, fdec fuel]))
                    (fc 0)))) ])))

private def nbeLvlIMaxFn : MLIRFunc :=
  let a := fv "a"
  let b := fv "b"
  fnNbeOnly "tlean_nbe_lvl_imax" ["a", "b"]
    (fbranch (fany [fnot a, fnot b]) (fc 0)
      (fbranch (fis b NBE_LVL_PROP) (fc NBE_LVL_PROP)
        (fbranch (fany [fis a NBE_LVL_PROP, feqv a b]) b
          (fbranch (fcallNbeOnly "tlean_nbe_lvl_is_nonzero" [b, fc 16])
            (fcallNbeOnly "tlean_nbe_lvl_max" [a, b])
            (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LIMAX, a, b, fc 0, fc 0])))))

/-- Evaluate kernel universe level `u` under substitution `(uparams, lvVid)` to a 32-bit `LvlVal`.
    Reads `OFF_U_*` / `OFF_P_*` only; zero mutation to kernel arena. -/
private def nbeEvalLevelFn : MLIRFunc :=
  let u := fv "u"
  let uparams := fv "uparams"
  let lvVid := fv "lvVid"
  let fuel := fv "fuel"
  let findParamStep := fseq
    [ fbind "pnm" (stGetArr OFF_P_VAL (fv "up"))
    , fbind "hit" (feqv (fv "pnm") (fv "ua"))
    , fbind "res1" (fbranch (fv "hit") (valSlot lvVid (fv "pi")) (fv "found"))
    , fbind "up1" (stGetArr OFF_P_NEXT (fv "up"))
    , fbind "pi1" (finc (fv "pi"))
    , fall [fnot (fv "hit"), flt (fc 0) (fv "up1"), flt (fv "pi1") (fv "lvAr")] ]
  fnNbe "tlean_nbe_eval_level" ["u", "uparams", "lvVid", "fuel"]
    (fbranch (fnot fuel) (fc 0)
      (fbranch (fnot u) (fc NBE_LVL_PROP)
        (fseq
          [ fbind "tg" (stGetArr OFF_U_TAG u)
          , fbranch (fis (fv "tg") 0) (fc NBE_LVL_PROP)
              (fbranch (fis (fv "tg") 1)
                (fseq
                  [ fbind "a1" (fcallNbe "tlean_nbe_eval_level" [stGetArr OFF_U_A u, uparams, lvVid, fdec fuel])
                  , fcallNbeOnly "tlean_nbe_lvl_succ" [fv "a1"] ])
                (fbranch (fany [fis (fv "tg") 2, fis (fv "tg") 3])
                  (fseq
                    [ fbind "la" (fcallNbe "tlean_nbe_eval_level" [stGetArr OFF_U_A u, uparams, lvVid, fdec fuel])
                    , fbind "lb" (fcallNbe "tlean_nbe_eval_level" [stGetArr OFF_U_B u, uparams, lvVid, fdec fuel])
                    , fbranch (fis (fv "tg") 2)
                        (fcallNbeOnly "tlean_nbe_lvl_max" [fv "la", fv "lb"])
                        (fcallNbeOnly "tlean_nbe_lvl_imax" [fv "la", fv "lb"]) ])
                  (fbranch (fis (fv "tg") 4)
                    (fseq
                      [ fbind "ua" (stGetArr OFF_U_A u)
                      , fbranch (fand (flt (fc 0) uparams) (flt (fc 0) lvVid))
                          (fseq
                            [ fbind "lvAr" (valArity lvVid)
                            , fbind "sub"
                                (floop "ulook" ["go", "up", "pi", "found"]
                                  [flt (fc 0) (fv "lvAr"), uparams, fc 0, fc 0]
                                  [findParamStep, fv "up1", fv "pi1", fv "res1"] 3)
                            , fbranch (fv "sub") (fv "sub")
                                (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LPARAM, fv "ua", fc 0, fc 0, fc 0]) ])
                          (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LPARAM, fv "ua", fc 0, fc 0, fc 0]) ])
                    (fc 0)))) ])))

/-- Evaluate kernel level list `lvHead` into `SCRATCH[sp0 .. sp0 + wantCnt)`.
    Returns `1` iff length equals `wantCnt` and all levels evaluated cleanly. -/
private def nbeEvalLvlListFn : MLIRFunc :=
  let lvHead := fv "lvHead"
  let wantCnt := fv "wantCnt"
  let uparams := fv "uparams"
  let lvVid := fv "lvVid"
  let sp0 := fv "sp0"
  let step := fseq
    [ fbind "uId" (stGetArr OFF_P_VAL (fv "lp"))
    , fbind "lv" (fcallNbe "tlean_nbe_eval_level" [fv "uId", uparams, lvVid, fc 64])
    , fbind "ok1" (fall [flt (fc 0) (fv "lv"), flt (fv "cnt") wantCnt, flt (fadd sp0 (fv "cnt")) (fc NBE_SCRATCH_CAP)])
    , fbranch (fv "ok1")
        (pStoreU32 NBE_P_SCRATCH (fadd sp0 (fv "cnt")) (fv "lv"))
        (fc 0)
    , fbind "lp1" (stGetArr OFF_P_NEXT (fv "lp"))
    , fbind "cnt1" (finc (fv "cnt"))
    , fand (fv "ok1") (flt (fc 0) (fv "lp1")) ]
  fnNbe "tlean_nbe_eval_lvl_list" ["lvHead", "wantCnt", "uparams", "lvVid", "sp0"]
    (fseq
      [ fbind "listOk"
          (floop "elv" ["go", "lp", "cnt", "ok"] [flt (fc 0) lvHead, lvHead, fc 0, fc 1]
            [step, fv "lp1", fv "cnt1", fv "ok1"] 3)
      , fbind "gotCnt" (floopVal "elv" 2)
      , fand (fv "listOk") (feqv (fv "gotCnt") wantCnt) ])

/-! ### 5. Type-Counted Locals (`mkLocal`) and Free-Variable-Trimmed Capture -/

private def nbeMkLocalFn : MLIRFunc :=
  let domVid := fv "domVid"
  let depth := fv "depth"
  let step := fseq
    [ fbind "d" (pLoadU32 NBE_P_DOMS (fv "li"))
    , fbind "ncnt" (fadd (fv "cnt") (feqv (fv "d") domVid))
    , fbind "li1" (finc (fv "li"))
    , flt (fv "li1") depth ]
  fnNbeOnly "tlean_nbe_mk_local" ["domVid", "depth"]
    (fseq
      [ fbind "sameIdx"
          (fbranch (flt (fc 0) depth)
            (floop "mkloc" ["go", "li", "cnt"] [fc 1, fc 0, fc 0]
              [step, fv "li1", fv "ncnt"] 2)
            (fc 0))
      , fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LOCAL, fv "sameIdx", domVid, fc 0, fc 0] ])

private def nbeLookupEnvFn : MLIRFunc :=
  let idx := fv "idx"
  let envVid := fv "envVid"
  let envMask := fv "envMask"
  let lbase := fv "lbase"
  let llen := fv "llen"
  fnNbeOnly "tlean_nbe_lookup_env" ["idx", "envVid", "envMask", "lbase", "llen"]
    (fbranch (flt idx llen)
      (pLoadU32 NBE_P_FRAME (fsub (fadd lbase llen) (finc idx)))
      (fbranch (fnot envVid)
        (fc 0)
        (fseq
          [ fbind "oidx" (fsub idx llen)
          , fbranch (feqv envMask (fc NBE_INFO_OVER))
              (fbranch (flt (fv "oidx") (valArity envVid))
                (valSlot envVid (fv "oidx"))
                (fc 0))
              (fbranch (flt (fv "oidx") (fc 61))
                (fseq
                  [ fbind "bit" (fshl (fc 1) (fv "oidx"))
                  , fbranch (fand envMask (fv "bit"))
                      (fseq
                        [ fbind "slot" (fctpop (fand envMask (fdec (fv "bit"))))
                        , valSlot envVid (fv "slot") ])
                      (fc 0) ])
                (fc 0)) ])))

private def nbeGatherClosureFn : MLIRFunc :=
  let tag := fv "tag"
  let bodyId := fv "bodyId"
  let uparams := fv "uparams"
  let lvVid := fv "lvVid"
  let domVid := fv "domVid"
  let envVid := fv "envVid"
  let envMask := fv "envMask"
  let lbase := fv "lbase"
  let llen := fv "llen"
  let gatherStep := fseq
    [ fbind "b" (fcttz (fv "rem"))
    , fbind "val" (fcallNbeOnly "tlean_nbe_lookup_env" [fv "b", envVid, envMask, lbase, llen])
    , fbind "ok1" (fall [flt (fc 0) (fv "val"), flt (fadd (fv "sp0") (fv "cnt")) (fc NBE_SCRATCH_CAP)])
    , fbranch (fv "ok1")
        (pStoreU32 NBE_P_SCRATCH (fadd (fv "sp0") (fv "cnt")) (fv "val"))
        (fc 0)
    , fbind "rem1" (fand (fv "rem") (fdec (fv "rem")))
    , fbind "cnt1" (finc (fv "cnt"))
    , fand (fv "ok1") (flt (fc 0) (fv "rem1")) ]
  let fullStep := fseq
    [ fbind "fval" (fcallNbeOnly "tlean_nbe_lookup_env" [fv "fi", envVid, envMask, lbase, llen])
    , fbind "fok1" (flt (fc 0) (fv "fval"))
    , fbranch (fv "fok1")
        (pStoreU32 NBE_P_SCRATCH (fadd (fv "fsp0") (fv "fi")) (fv "fval"))
        (fc 0)
    , fbind "fi1" (finc (fv "fi"))
    , fand (fv "fok1") (flt (fv "fi1") (fv "fullLen")) ]
  fnNbe "tlean_nbe_gather_closure" ["tag", "bodyId", "uparams", "lvVid", "domVid", "envVid", "envMask", "lbase", "llen"]
    (fseq
      [ fbind "info" (eInfo bodyId)
      , fbranch (fand (fv "info") (fc NBE_INFO_OVER))
          -- Full-environment capture for 61+ binder bodies (no NBE_INFO_OVER bailout)
          (fbranch (fany [fnot envVid, feqv envMask (fc NBE_INFO_OVER)])
            (fseq
              [ fbind "outerLen" (fbranch envVid (valArity envVid) (fc 0))
              , fbind "fullLen" (fadd llen (fv "outerLen"))
              , fbind "fsp0" (nbeRead NBE_SCRATCH_SP)
              , fbranch (fand (flt (fv "fullLen") (fc 1024))
                              (flt (fadd (fv "fsp0") (fv "fullLen")) (fc NBE_SCRATCH_CAP)))
                  (fseq
                    [ fbind "fOk"
                        (fbranch (flt (fc 0) (fv "fullLen"))
                          (floop "fgath" ["fgo", "fi", "fok"] [fc 1, fc 0, fc 1]
                            [fullStep, fv "fi1", fv "fok1"] 2)
                          (fc 1))
                    , fbranch (fv "fOk")
                        (fcallNbeOnly "tlean_nbe_intern"
                          [tag, packU32Pair uparams bodyId, packU32Pair lvVid domVid, fv "fsp0", fv "fullLen"])
                        (fc 0) ])
                  (fc 0) ])
            (fc 0))
          (fseq
            [ fbind "need" (fshr (fand (fv "info") (fc NBE_INFO_BVAR_MASK)) (fc 1))
            , fbranch (fnot (fv "need"))
                -- Fast-path closed Lam/Pi: zero bit-scan, zero scratch copy
                (fcallNbeOnly "tlean_nbe_intern"
                  [tag, packU32Pair uparams bodyId, packU32Pair lvVid domVid, fc 0, fc 0])
                (fbranch (fnot (fand (fv "need") (fdec (fv "need"))))
                  -- Fast-path 1-free-var Lam/Pi: single cttz lookup, zero while loop
                  (fseq
                    [ fbind "b1" (fcttz (fv "need"))
                    , fbind "v1" (fcallNbeOnly "tlean_nbe_lookup_env" [fv "b1", envVid, envMask, lbase, llen])
                    , fbind "sp1" (nbeRead NBE_SCRATCH_SP)
                    , fbranch (fand (flt (fc 0) (fv "v1")) (flt (fv "sp1") (fc NBE_SCRATCH_CAP)))
                        (fseq
                          [ pStoreU32 NBE_P_SCRATCH (fv "sp1") (fv "v1")
                          , fcallNbeOnly "tlean_nbe_intern"
                              [tag, packU32Pair uparams bodyId, packU32Pair lvVid domVid, fv "sp1", fc 1] ])
                        (fc 0) ])
                  (fseq
                    [ fbind "sp0" (nbeRead NBE_SCRATCH_SP)
                    , fbind "gOk"
                        (floop "gath" ["go", "rem", "cnt", "ok"] [fc 1, fv "need", fc 0, fc 1]
                          [gatherStep, fv "rem1", fv "cnt1", fv "ok1"] 3)
                    , fbind "arity" (floopVal "gath" 2)
                    , fbranch (fv "gOk")
                        (fcallNbeOnly "tlean_nbe_intern"
                          [tag, packU32Pair uparams bodyId, packU32Pair lvVid domVid, fv "sp0", fv "arity"])
                        (fc 0) ])) ]) ])

/-! ### 6. Flat-Spine Evaluation (`eval`, `apply`, `whnf`, `deltaStep`) -/

/-- Lazy `FnShape` classifier (`fnArg` / `fnProj` on non-Prop eta structures), cached in
    `NBE_P_FNSHAPE[cid]`. Only classifies transparent definitions (`OFF_C_DEF == 2`,
    `OFF_C_VAL > 0`, `OFF_C_HEIGHT != 1`). -/
private def nbeGetFnShapeFn : MLIRFunc :=
  let cid := fv "cid"
  let peelLamStep := fseq
    [ fbind "fcur1" (eB (fv "fcur"))
    , fbind "far1" (finc (fv "far"))
    , fand (fis (eTag (fv "fcur1")) 4) (flt (fv "far1") (fc 255)) ]
  fnNbe "tlean_nbe_get_fnshape" ["cid"]
    (fseq
      [ fbind "w" (pLoadI64 NBE_P_FNSHAPE cid)
      , fbranch (fand (fv "w") (fc NBE_SHAPE_DONE_BIT))
          (fv "w")
          (fseq
            [ fbind "cdef" (stGetArr OFF_C_DEF cid)
            , fbind "cval" (stGetArr OFF_C_VAL cid)
            , fbind "chgt" (stGetArr OFF_C_HEIGHT cid)
            , fbind "canCls" (fall [fis (fv "cdef") 2, flt (fc 0) (fv "cval"), fnot (fis (fv "chgt") 1)])
            , fbind "res"
                (fbranch (fv "canCls")
                  (fseq
                    [ fbind "endCur"
                        (floop "fsp" ["fgo", "fcur", "far"]
                          [fis (eTag (fv "cval")) 4, fv "cval", fc 0]
                          [peelLamStep, fv "fcur1", fv "far1"] 1)
                    , fbind "arity" (floopVal "fsp" 2)
                    , fbranch (flt (fc 0) (fv "arity"))
                        (fseq
                          [ fbind "itg" (eTag (fv "endCur"))
                          , fbranch (fis (fv "itg") 0)
                              (fseq
                                [ fbind "bidx" (eA (fv "endCur"))
                                , fbranch (flt (fv "bidx") (fv "arity"))
                                    (fseq
                                      [ fbind "argIdx" (fsub (fdec (fv "arity")) (fv "bidx"))
                                      , fior (fc NBE_SHAPE_DONE_BIT)
                                          (fior (fc NBE_SHAPE_KIND_ARG)
                                            (fior (fshl (fv "arity") (fc NBE_SHAPE_ARITY_SHIFT))
                                              (fshl (fv "argIdx") (fc NBE_SHAPE_IDX_SHIFT)))) ])
                                    (fc NBE_SHAPE_DONE_BIT) ])
                              (fbranch (fis (fv "itg") 9)
                                (fseq
                                  [ fbind "pind" (eA (fv "endCur"))
                                  , fbind "pidx" (eB (fv "endCur"))
                                  , fbind "ptgt" (eC (fv "endCur"))
                                  , fbranch
                                      (fall
                                        [ fis (eTag (fv "ptgt")) 0
                                        , fnot (eA (fv "ptgt"))
                                        , flt (fv "pind") (fc C_CAP)
                                        , flt (fv "pidx") (fc 4096)
                                        , fis (stGetArr OFF_C_STRUCT (fv "pind")) 1
                                        , fnot (stGetArr OFF_C_ISPROP (fv "pind")) ])
                                      (fior (fc NBE_SHAPE_DONE_BIT)
                                        (fior (fc NBE_SHAPE_KIND_PROJ)
                                          (fior (fshl (fv "arity") (fc NBE_SHAPE_ARITY_SHIFT))
                                            (fior (fshl (fv "pidx") (fc NBE_SHAPE_IDX_SHIFT))
                                              (fshl (fv "pind") (fc NBE_SHAPE_IND_SHIFT))))))
                                      (fc NBE_SHAPE_DONE_BIT) ])
                                (fc NBE_SHAPE_DONE_BIT)) ])
                        (fc NBE_SHAPE_DONE_BIT) ])
                  (fc NBE_SHAPE_DONE_BIT))
            , pStoreI64 NBE_P_FNSHAPE cid (fv "res")
            , fv "res" ]) ])

/-- Apply `vConst` `cVid` to `numArgs > 0` values in `SCRATCH[argsBase .. argsBase + numArgs)`,
    reducing `fnArg` and eager eta-structure `fnProj` shapes directly to collapse typeclass diamonds. -/
private def nbeApplyConstFn : MLIRFunc :=
  let cVid := fv "cVid"
  let argsBase := fv "argsBase"
  let numArgs := fv "numArgs"
  let fsp0 := fv "fsp0"
  let fuel := fv "fuel"
  fnNbe "tlean_nbe_apply_const" ["cVid", "argsBase", "numArgs", "fsp0", "fuel"]
    (fseq
      [ fbind "cid" (valW2 cVid)
      , fbind "sh" (fcallNbe "tlean_nbe_get_fnshape" [fv "cid"])
      , fbind "skind" (fand (fv "sh") (fc NBE_SHAPE_KIND_MASK))
      , fbind "sarity" (fand (fshr (fv "sh") (fc NBE_SHAPE_ARITY_SHIFT)) (fc NBE_SHAPE_ARITY_MASK))
      , fbranch (fall [fis (fv "skind") NBE_SHAPE_KIND_ARG, flt (fc 0) (fv "sarity"), fnot (flt numArgs (fv "sarity"))])
          (fseq
            [ fbind "argIdx" (fand (fshr (fv "sh") (fc NBE_SHAPE_IDX_SHIFT)) (fc NBE_SHAPE_IDX_MASK))
            , fbind "picked" (pLoadU32 NBE_P_SCRATCH (fadd argsBase (fv "argIdx")))
            , fbranch (feqv numArgs (fv "sarity"))
                (fv "picked")
                (fcallNbe "tlean_nbe_apply" [fv "picked", fadd argsBase (fv "sarity"), fsub numArgs (fv "sarity"), fsp0, fdec fuel]) ])
          (fbranch (fall [fis (fv "skind") NBE_SHAPE_KIND_PROJ, flt (fc 0) (fv "sarity"), fnot (flt numArgs (fv "sarity"))])
            (fseq
              [ fbind "sVal" (pLoadU32 NBE_P_SCRATCH (fadd argsBase (fdec (fv "sarity"))))
              , fbranch (feqv (fv "sVal") (nbeRead NBE_ERASED_VID))
                  (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_APP, cVid, fc 0, argsBase, numArgs])
                  (fseq
                    [ fbind "pidx" (fand (fshr (fv "sh") (fc NBE_SHAPE_IDX_SHIFT)) (fc NBE_SHAPE_IDX_MASK))
                    , fbind "pind" (fand (fshr (fv "sh") (fc NBE_SHAPE_IND_SHIFT)) (fc NBE_U32_MASK))
                    , fbind "ctor" (stGetArr OFF_C_CTORS (fv "pind"))
                    , fbind "fpos" (fadd (stGetArr OFF_C_IND_NP (fv "pind")) (fv "pidx"))
                    , fbind "projRes"
                        (fbranch (fis (valTag (fv "sVal")) FVAL_TAG_APP)
                          (fbranch (fis (valTag (valW2 (fv "sVal"))) FVAL_TAG_CONST)
                            (fbranch (fand (feqv (valW2 (valW2 (fv "sVal"))) (fv "ctor"))
                                           (flt (fv "fpos") (valArity (fv "sVal"))))
                              (valSlot (fv "sVal") (fv "fpos"))
                              (fcallNbeOnly "tlean_nbe_intern"
                                [fc FVAL_TAG_PROJ, fv "pind", fior (fshl (fv "pidx") (fc 32)) (fv "sVal"), fc 0, fc 0]))
                            (fcallNbeOnly "tlean_nbe_intern"
                              [fc FVAL_TAG_PROJ, fv "pind", fior (fshl (fv "pidx") (fc 32)) (fv "sVal"), fc 0, fc 0]))
                          (fcallNbeOnly "tlean_nbe_intern"
                            [fc FVAL_TAG_PROJ, fv "pind", fior (fshl (fv "pidx") (fc 32)) (fv "sVal"), fc 0, fc 0]))
                    , fbranch (fnot (fv "projRes"))
                        (fc 0)
                        (fbranch (feqv numArgs (fv "sarity"))
                          (fv "projRes")
                          (fcallNbe "tlean_nbe_apply" [fv "projRes", fadd argsBase (fv "sarity"), fsub numArgs (fv "sarity"), fsp0, fdec fuel])) ]) ])
            (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_APP, cVid, fc 0, argsBase, numArgs])) ])

private def nbeApplyFn : MLIRFunc :=
  let fnVid := fv "fnVid"
  let argsBase := fv "argsBase"
  let numArgs := fv "numArgs"
  let fuel := fv "fuel"
  let copyOld := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fv "sp0") (fv "oi")) (valSlot (fv "curRes") (fv "oi"))
    , fbind "oi1" (finc (fv "oi"))
    , flt (fv "oi1") (fv "oldN") ]
  let copyNew := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fadd (fv "sp0") (fv "oldN")) (fv "ni"))
        (pLoadU32 NBE_P_SCRATCH (fadd argsBase (fadd (fv "posRes") (fv "ni"))))
    , fbind "ni1" (finc (fv "ni"))
    , flt (fv "ni1") (fv "rem") ]
  let betaLoop := fseq
    [ fbind "tg" (valTag (fv "cur"))
    , fbind "isLam" (fis (fv "tg") FVAL_TAG_LAM)
    , fbind "nextCur"
        (fbranch (fv "isLam")
          (fseq
            [ fbind "bodyId" (cloBody (fv "cur"))
            , fbind "cup" (cloUParams (fv "cur"))
            , fbind "clv" (cloLvVid (fv "cur"))
            , fbind "bInfo" (eInfo (fv "bodyId"))
            , fbind "bMask"
                (fbranch (fand (fv "bInfo") (fc NBE_INFO_OVER))
                  (fc NBE_INFO_OVER)
                  (fshr (fand (fv "bInfo") (fc NBE_INFO_BVAR_MASK)) (fc 1)))
            , fbind "argV" (pLoadU32 NBE_P_SCRATCH (fadd argsBase (fv "pos")))
            , fbind "fbase" (fv "fsp0")
            , fbranch (flt (fv "fbase") (fc NBE_FRAME_CAP))
                (fseq
                  [ pStoreU32 NBE_P_FRAME (fv "fbase") (fv "argV")
                  , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                  , fcallNbe "tlean_nbe_eval"
                      [fv "bodyId", fv "cup", fv "clv", fv "cur", fv "bMask", fv "fbase", fc 1, fdec fuel] ])
                (fc 0) ])
          (fv "cur"))
    , fbind "pos1" (fbranch (fv "isLam") (finc (fv "pos")) (fv "pos"))
    , fall [fv "isLam", flt (fc 0) (fv "nextCur"), flt (fv "pos1") numArgs] ]
  fnNbe "tlean_nbe_apply" ["fnVid", "argsBase", "numArgs", "fsp0", "fuel"]
    (fbranch (fnot fuel) (nbeSetBail 2)
      (fbranch (fnot numArgs) fnVid
        (fseq
          [ fbind "curRes"
              (floop "beta" ["go", "cur", "pos"] [fc 1, fnVid, fc 0]
                [betaLoop, fv "nextCur", fv "pos1"] 1)
          , fbind "posRes" (floopVal "beta" 2)
          , fbranch (fnot (fv "curRes")) (fc 0)
              (fbranch (feqv (fv "posRes") numArgs)
                (fv "curRes")
                (fseq
                  [ fbind "rem" (fsub numArgs (fv "posRes"))
                  , fbranch (fis (valTag (fv "curRes")) FVAL_TAG_APP)
                      (fseq
                        [ fbind "head" (valW2 (fv "curRes"))
                        , fbind "oldN" (valArity (fv "curRes"))
                        , fbind "tot" (fadd (fv "oldN") (fv "rem"))
                        , fbind "sp0" (nbeRead NBE_SCRATCH_SP)
                        , fbranch (flt (fc NBE_SCRATCH_CAP) (fadd (fv "sp0") (fv "tot")))
                            (fc 0)
                            (fseq
                              [ nbeWrite NBE_SCRATCH_SP (fadd (fv "sp0") (fv "tot"))
                              , fbranch (flt (fc 0) (fv "oldN"))
                                  (floop "acold" ["go", "oi"] [fc 1, fc 0] [copyOld, fv "oi1"] 0)
                                  (fc 0)
                              , floop "acnew" ["go", "ni"] [fc 1, fc 0] [copyNew, fv "ni1"] 0
                              , fbind "res"
                                  (fbranch (fis (valTag (fv "head")) FVAL_TAG_CONST)
                                    (fcallNbe "tlean_nbe_apply_const" [fv "head", fv "sp0", fv "tot", fv "fsp0", fdec fuel])
                                    (fcallNbeOnly "tlean_nbe_intern"
                                      [fc FVAL_TAG_APP, fv "head", fc 0, fv "sp0", fv "tot"]))
                              , nbeWrite NBE_SCRATCH_SP (fv "sp0")
                              , fv "res" ]) ])
                      (fbranch (fis (valTag (fv "curRes")) FVAL_TAG_CONST)
                        (fcallNbe "tlean_nbe_apply_const" [fv "curRes", fadd argsBase (fv "posRes"), fv "rem", fv "fsp0", fdec fuel])
                        (fcallNbeOnly "tlean_nbe_intern"
                          [fc FVAL_TAG_APP, fv "curRes", fc 0, fadd argsBase (fv "posRes"), fv "rem"])) ])) ])))

private def nbeEvalCoreFn : MLIRFunc :=
  let eid := fv "eid"
  let uparams := fv "uparams"
  let lvVid := fv "lvVid"
  let envVid := fv "envVid"
  let envMask := fv "envMask"
  let lbase := fv "lbase"
  let llen := fv "llen"
  let fuel := fv "fuel"
  let peelAppStep := fseq
    [ fbind "aId" (eB (fv "hd"))
    , fbind "ok1" (flt (fadd (fv "sp0") (fv "cnt")) (fc NBE_SCRATCH_CAP))
    , fbranch (fv "ok1")
        (pStoreU32 NBE_P_SCRATCH (fadd (fv "sp0") (fv "cnt")) (fv "aId"))
        (fc 0)
    , fbind "hd1" (eA (fv "hd"))
    , fbind "cnt1" (finc (fv "cnt"))
    , fand (fv "ok1") (fis (eTag (fv "hd1")) 3) ]
  let revEvalStep := fseq
    [ fbind "raId" (pLoadU32 NBE_P_SCRATCH (fadd (fv "sp0") (fsub (fdec (fv "m")) (fv "ri"))))
    , fbind "isMasked" (fand (flt (fv "ri") (fc 56)) (flt (fc 0) (fand (fv "epm") (fshl (fc 1) (fv "ri")))))
    , fbind "av"
        (fbranch (fv "isMasked")
          (nbeRead NBE_ERASED_VID)
          (fcallNbe "tlean_nbe_eval" [fv "raId", uparams, lvVid, envVid, envMask, lbase, llen, fdec fuel]))
    , pStoreU32 NBE_P_SCRATCH (fadd (fv "argBase") (fv "ri")) (fv "av")
    , fbind "ri1" (finc (fv "ri"))
    , fand (flt (fc 0) (fv "av")) (flt (fv "ri1") (fv "m")) ]
  fnNbe "tlean_nbe_eval_core" ["eid", "uparams", "lvVid", "envVid", "envMask", "lbase", "llen", "fuel"]
    (fseq
      [ fbind "stps" (finc (nbeRead NBE_STEPS))
      , nbeWrite NBE_STEPS (fv "stps")
      , fbranch (flt (fc NBE_MAX_STEPS) (fv "stps"))
          (nbeSetBail 1)
          (fseq
            [ fbind "tg" (eTag eid)
      -- 0 = BVar
      , fbranch (fis (fv "tg") 0)
          (fcallNbeOnly "tlean_nbe_lookup_env" [eA eid, envVid, envMask, lbase, llen])
        -- 1 = Sort (concrete + symbolic universe levels)
        (fbranch (fis (fv "tg") 1)
          (fseq
            [ fbind "lvl" (fcallNbe "tlean_nbe_eval_level" [eA eid, uparams, lvVid, fc 64])
            , fbranch (fv "lvl")
                (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_SORT, fv "lvl", fc 0, fc 0, fc 0])
                (fc 0) ])
          -- 2 = Const (monomorphic + universe-polymorphic)
          (fbranch (fis (fv "tg") 2)
            (fseq
              [ fbind "cid" (eA eid)
              , fbind "lv" (eB eid)
              , fbranch (stGetArr OFF_C_DEF (fv "cid"))
                  (fseq
                    [ fbind "np" (stGetArr OFF_C_NPARAMS (fv "cid"))
                    , fbranch (fand (fnot (fv "np")) (fnot (fv "lv")))
                        (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_CONST, fv "cid", fc 0, fc 0, fc 0])
                        (fseq
                          [ fbind "csp0" (nbeRead NBE_SCRATCH_SP)
                          , fbranch (flt (fadd (fv "csp0") (fv "np")) (fc NBE_SCRATCH_CAP))
                              (fseq
                                [ nbeWrite NBE_SCRATCH_SP (fadd (fv "csp0") (fv "np"))
                                , fbind "lvOk" (fcallNbe "tlean_nbe_eval_lvl_list"
                                    [fv "lv", fv "np", uparams, lvVid, fv "csp0"])
                                , fbind "cres"
                                    (fbranch (fv "lvOk")
                                      (fcallNbeOnly "tlean_nbe_intern"
                                        [fc FVAL_TAG_CONST, fv "cid", fc 0, fv "csp0", fv "np"])
                                      (fc 0))
                                , nbeWrite NBE_SCRATCH_SP (fv "csp0")
                                , fv "cres" ])
                              (fc 0) ]) ])
                  (fc 0) ])
            -- 3 = App (flat multi-arg spine)
            (fbranch (fis (fv "tg") 3)
              (fseq
                [ fbind "sp0" (nbeRead NBE_SCRATCH_SP)
                , fbind "peelOk"
                    (floop "epeel" ["go", "hd", "cnt", "ok"] [fc 1, eid, fc 0, fc 1]
                      [peelAppStep, fv "hd1", fv "cnt1", fv "ok1"] 3)
                , fbind "headId" (floopVal "epeel" 1)
                , fbind "m" (floopVal "epeel" 2)
                , fbind "argBase" (fadd (fv "sp0") (fv "m"))
                , fbranch (fall [fv "peelOk", flt (fadd (fv "argBase") (fv "m")) (fc NBE_SCRATCH_CAP)])
                    (fseq
                      [ nbeWrite NBE_SCRATCH_SP (fadd (fv "argBase") (fv "m"))
                      , fbind "fv0" (fcallNbe "tlean_nbe_eval"
                          [fv "headId", uparams, lvVid, envVid, envMask, lbase, llen, fdec fuel])
                      , fbind "epm"
                          (fbranch (flt (fc 0) (fv "fv0"))
                            (fbranch (fis (valTag (fv "fv0")) FVAL_TAG_CONST)
                              (fseq
                                [ fbind "ecid" (valW2 (fv "fv0"))
                                , fbind "edef" (stGetArr OFF_C_DEF (fv "ecid"))
                                , fbind "canMask" (fany [fis (fv "edef") 1, fis (fv "edef") 3])
                                , fbranch (fv "canMask")
                                    (fcallNbe "tlean_nbe_get_pmask" [fv "ecid", fadd lbase llen])
                                    (fc 0) ])
                              (fc 0))
                            (fc 0))
                      , fbind "argsOk"
                          (fbranch (fv "fv0")
                            (floop "eargs" ["go", "ri", "ok"] [fc 1, fc 0, fc 1]
                              [revEvalStep, fv "ri1", flt (fc 0) (fv "av")] 2)
                            (fc 0))
                      , fbind "appRes"
                          (fbranch (fv "argsOk")
                            (fcallNbe "tlean_nbe_apply"
                              [fv "fv0", fv "argBase", fv "m", fadd lbase llen, fdec fuel])
                            (fc 0))
                      , nbeWrite NBE_SCRATCH_SP (fv "sp0")
                      , fv "appRes" ])
                    (fc 0) ])
              -- 4 = Lam (with evEta collapse)
              (fbranch (fis (fv "tg") 4)
                (fseq
                  [ fbind "bod" (eB eid)
                  , fbind "isEta"
                      (fbranch (fis (eTag (fv "bod")) 3)
                        (fbranch (fall [fis (eTag (eB (fv "bod"))) 0, fnot (eA (eB (fv "bod")))])
                          (fnot (fand (eInfo (eA (fv "bod"))) (fc (1 + NBE_INFO_OVER))))
                          (fc 0))
                        (fc 0))
                  , fbranch (fv "isEta")
                      (fseq
                        [ fbind "etaTop" (fadd lbase llen)
                        , fbranch (flt (fv "etaTop") (fc NBE_FRAME_CAP))
                            (fseq
                              [ pStoreU32 NBE_P_FRAME (fv "etaTop") (nbeRead NBE_ERASED_VID)
                              , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                              , fcallNbe "tlean_nbe_eval"
                                  [eA (fv "bod"), uparams, lvVid, envVid, envMask, lbase, finc llen, fdec fuel] ])
                            (fc 0) ])
                      (fcallNbe "tlean_nbe_gather_closure"
                        [fc FVAL_TAG_LAM, fv "bod", uparams, lvVid, fc 0, envVid, envMask, lbase, llen]) ])
                -- 5 = Pi
                (fbranch (fis (fv "tg") 5)
                  (fseq
                    [ fbind "domV" (fcallNbe "tlean_nbe_eval"
                        [eA eid, uparams, lvVid, envVid, envMask, lbase, llen, fdec fuel])
                    , fbranch (fv "domV")
                        (fcallNbe "tlean_nbe_gather_closure"
                          [fc FVAL_TAG_PI, eB eid, uparams, lvVid, fv "domV", envVid, envMask, lbase, llen])
                        (fc 0) ])
                  -- 6 = LetE
                  (fbranch (fis (fv "tg") 6)
                    (fseq
                      [ fbind "valV" (fcallNbe "tlean_nbe_eval"
                          [eB eid, uparams, lvVid, envVid, envMask, lbase, llen, fdec fuel])
                      , fbind "letTop" (fadd lbase llen)
                      , fbranch (fall [flt (fc 0) (fv "valV"), flt (fv "letTop") (fc NBE_FRAME_CAP)])
                          (fseq
                            [ pStoreU32 NBE_P_FRAME (fv "letTop") (fv "valV")
                            , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                            , fcallNbe "tlean_nbe_eval"
                                [eC eid, uparams, lvVid, envVid, envMask, lbase, finc llen, fdec fuel] ])
                          (fc 0) ])
                    -- 9 = Proj (eager fieldOrStuck + erasedElimGuard)
                    (fbranch (fis (fv "tg") 9)
                      (fseq
                        [ fbind "ind" (eA eid)
                        , fbind "pidx" (eB eid)
                        , fbind "sv" (fcallNbe "tlean_nbe_eval"
                            [eC eid, uparams, lvVid, envVid, envMask, lbase, llen, fdec fuel])
                        , fbranch (fnot (fv "sv")) (fc 0)
                            (fbranch (feqv (fv "sv") (nbeRead NBE_ERASED_VID))
                              (fc 0)
                              (fseq
                                [ fbind "ctor" (stGetArr OFF_C_CTORS (fv "ind"))
                                , fbind "np" (stGetArr OFF_C_IND_NP (fv "ind"))
                                , fbind "fpos" (fadd (fv "np") (fv "pidx"))
                                , fbranch (fis (valTag (fv "sv")) FVAL_TAG_APP)
                                    (fbranch (fis (valTag (valW2 (fv "sv"))) FVAL_TAG_CONST)
                                      (fbranch (fand (feqv (valW2 (valW2 (fv "sv"))) (fv "ctor"))
                                                     (flt (fv "fpos") (valArity (fv "sv"))))
                                        (valSlot (fv "sv") (fv "fpos"))
                                        (fcallNbeOnly "tlean_nbe_intern"
                                          [fc FVAL_TAG_PROJ, fv "ind", fior (fshl (fv "pidx") (fc 32)) (fv "sv"), fc 0, fc 0]))
                                      (fcallNbeOnly "tlean_nbe_intern"
                                        [fc FVAL_TAG_PROJ, fv "ind", fior (fshl (fv "pidx") (fc 32)) (fv "sv"), fc 0, fc 0]))
                                    (fcallNbeOnly "tlean_nbe_intern"
                                      [fc FVAL_TAG_PROJ, fv "ind", fior (fshl (fv "pidx") (fc 32)) (fv "sv"), fc 0, fc 0]) ])) ])
                      -- 7 = LitNat, 8 = LitStr, else fallback
                      (fbranch (fand (fis (fv "tg") 7) (flt (fc 0) (stRead K_NAT_CID)))
                        (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LIT_NAT, eA eid, fc 0, fc 0, fc 0])
                        (fbranch (fand (fis (fv "tg") 8) (flt (fc 0) (stRead K_STR_CID)))
                          (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LIT_STR, eid, fc 0, fc 0, fc 0])
                          (fc 0)))))))))) ]) ])

private def nbeEvalFn : MLIRFunc :=
  let eid := fv "eid"
  let uparams := fv "uparams"
  let lvVid := fv "lvVid"
  let envVid := fv "envVid"
  let envMask := fv "envMask"
  let lbase := fv "lbase"
  let llen := fv "llen"
  let fuel := fv "fuel"
  fnNbe "tlean_nbe_eval" ["eid", "uparams", "lvVid", "envVid", "envMask", "lbase", "llen", "fuel"]
    (fbranch (fnot fuel) (nbeSetBail 2)
      (fbranch (fnot (flt eid (fc E_COMMIT_CAP))) (nbeSetBail 8)
        (fseq
          [ fbind "etg0" (eTag eid)
          -- Zero-step BVar fast path (skips eInfo, memo_get, NBE_STEPS, and eval_core)
          , fbranch (fis (fv "etg0") 0)
              (fseq
                [ fbind "ebidx" (eA eid)
                , fbranch (flt (fv "ebidx") llen)
                    (pLoadU32 NBE_P_FRAME (fsub (fadd lbase llen) (finc (fv "ebidx"))))
                    (fcallNbeOnly "tlean_nbe_lookup_env" [fv "ebidx", envVid, envMask, lbase, llen]) ])
              -- Zero-step Sort 0 (Prop) fast path
              (fbranch (fand (fis (fv "etg0") 1) (fnot (eA eid)))
                (nbeRead NBE_PROP_VID)
                (fbranch (fand (fnot uparams) (fnot lvVid))
                  (fseq
                    [ fbind "evalDepth" (fbranch (fand (fnot envVid) (fnot lbase)) llen (fc (NBE_FRAME_CAP + 1)))
                    , fbind "memoW" (fcallNbe "tlean_nbe_memo_get" [eid, fv "evalDepth"])
                    , fbind "mv" (fshr (fv "memoW") (fc 32))
                    , fbranch (fv "mv")
                        (fv "mv")
                        (fseq
                          [ fbind "evalRes" (fcallNbe "tlean_nbe_eval_core"
                              [eid, fc 0, fc 0, envVid, envMask, lbase, llen, fuel])
                          , fbranch (fv "evalRes")
                              (fseq [fcallNbe "tlean_nbe_memo_put" [eid, fv "evalDepth", fv "evalRes", fc 0], fv "evalRes"])
                              (nbeSetBail 8) ]) ])
                  (fseq
                    [ fbind "evPoly" (fcallNbe "tlean_nbe_eval_core" [eid, uparams, lvVid, envVid, envMask, lbase, llen, fuel])
                    , fbranch (fv "evPoly") (fv "evPoly") (nbeSetBail 8) ]))) ])))

private def nbeApplyPiFn : MLIRFunc :=
  let piVid := fv "piVid"
  let argVid := fv "argVid"
  let fsp := fv "fsp"
  let fuel := fv "fuel"
  fnNbe "tlean_nbe_apply_pi" ["piVid", "argVid", "fsp", "fuel"]
    (fbranch (fany [fnot fuel, fnot (flt fsp (fc NBE_FRAME_CAP))]) (fc 0)
      (fbranch (fis (valTag piVid) FVAL_TAG_PIL)
        (valW3 piVid)
        (fseq
          [ fbind "bodyId" (cloBody piVid)
          , fbind "cup" (cloUParams piVid)
          , fbind "clv" (cloLvVid piVid)
          , fbind "bInfo" (eInfo (fv "bodyId"))
          , fbind "bMask"
              (fbranch (fand (fv "bInfo") (fc NBE_INFO_OVER))
                (fc NBE_INFO_OVER)
                (fshr (fand (fv "bInfo") (fc NBE_INFO_BVAR_MASK)) (fc 1)))
          , pStoreU32 NBE_P_FRAME fsp argVid
          , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
          , fcallNbe "tlean_nbe_eval" [fv "bodyId", fv "cup", fv "clv", piVid, fv "bMask", fsp, fc 1, fdec fuel] ])))

/-- Return delta reducibility height of `vid` (`0` = not unfoldable, `1` = opaque, `>= 2` = transparent). -/
private def nbeDeltaHeightFn : MLIRFunc :=
  let vid := fv "vid"
  fnNbe "tlean_nbe_delta_height" ["vid"]
    (fseq
      [ fbind "tg" (valTag vid)
      , fbind "cid"
          (fbranch (fis (fv "tg") FVAL_TAG_CONST)
            (valW2 vid)
            (fbranch (fis (fv "tg") FVAL_TAG_APP)
              (fbranch (fis (valTag (valW2 vid)) FVAL_TAG_CONST)
                (valW2 (valW2 vid))
                (fc 0))
              (fc 0)))
      , fbranch (fnot (fv "cid")) (fc 0)
          (fbranch (stGetArr OFF_C_VAL (fv "cid"))
            (fseq
              [ fbind "h" (stGetArr OFF_C_HEIGHT (fv "cid"))
              , fbranch (fv "h") (fv "h") (fc 2) ])
            (fc 0)) ])

/-- Unfold a monomorphic or universe-polymorphic `vConst` node `cVid` to its evaluated definition value. -/
private def nbeUnfoldConstFn : MLIRFunc :=
  let cVid := fv "cVid"
  let fsp := fv "fsp"
  let fuel := fv "fuel"
  let copyLvls := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fv "sp0") (fv "li")) (valSlot cVid (fv "li"))
    , fbind "li1" (finc (fv "li"))
    , flt (fv "li1") (fv "lar") ]
  fnNbe "tlean_nbe_unfold_const" ["cVid", "fsp", "fuel"]
    (fseq
      [ fbind "cid" (valW2 cVid)
      , fbind "cval" (stGetArr OFF_C_VAL (fv "cid"))
      , fbranch (fnot (fv "cval")) (fc 0)
          (fseq
            [ fbind "lar" (valArity cVid)
            , fbranch (fnot (fv "lar"))
                (fcallNbe "tlean_nbe_eval" [fv "cval", fc 0, fc 0, fc 0, fc 0, fsp, fc 0, fdec fuel])
                (fseq
                  [ fbind "sp0" (nbeRead NBE_SCRATCH_SP)
                  , fbranch (flt (fadd (fv "sp0") (fv "lar")) (fc NBE_SCRATCH_CAP))
                      (fseq
                        [ nbeWrite NBE_SCRATCH_SP (fadd (fv "sp0") (fv "lar"))
                        , floop "uclv" ["go", "li"] [fc 1, fc 0] [copyLvls, fv "li1"] 0
                        , fbind "lvVid" (fcallNbeOnly "tlean_nbe_intern"
                            [fc FVAL_TAG_LVLLIST, fc 0, fc 0, fv "sp0", fv "lar"])
                        , nbeWrite NBE_SCRATCH_SP (fv "sp0")
                        , fbranch (fv "lvVid")
                            (fcallNbe "tlean_nbe_eval"
                              [fv "cval", stGetArr OFF_C_UPARAMS (fv "cid"), fv "lvVid", fc 0, fc 0, fsp, fc 0, fdec fuel])
                            (fc 0) ])
                      (fc 0) ]) ]) ])

private def nbeDeltaStepFn : MLIRFunc :=
  let vid := fv "vid"
  let fsp := fv "fsp"
  let fuel := fv "fuel"
  let copyArgs := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fv "sp0") (fv "di")) (valSlot vid (fv "di"))
    , fbind "di1" (finc (fv "di"))
    , flt (fv "di1") (fv "n") ]
  fnNbe "tlean_nbe_delta_step" ["vid", "fsp", "fuel"]
    (fbranch (fnot fuel) (fc 0)
      (fseq
        [ fbind "tg" (valTag vid)
        , fbranch (fis (fv "tg") FVAL_TAG_CONST)
            (fcallNbe "tlean_nbe_unfold_const" [vid, fsp, fdec fuel])
            (fbranch (fis (fv "tg") FVAL_TAG_APP)
              (fbranch (fis (valTag (valW2 vid)) FVAL_TAG_CONST)
                (fseq
                  [ fbind "n" (valArity vid)
                  , fbind "sp0" (nbeRead NBE_SCRATCH_SP)
                  , fbranch (flt (fadd (fv "sp0") (fv "n")) (fc NBE_SCRATCH_CAP))
                      (fseq
                        [ nbeWrite NBE_SCRATCH_SP (fadd (fv "sp0") (fv "n"))
                        , floop "dcp" ["go", "di"] [fc 1, fc 0] [copyArgs, fv "di1"] 0
                        , fbind "hv" (fcallNbe "tlean_nbe_unfold_const" [valW2 vid, fsp, fdec fuel])
                        , fbind "res"
                            (fbranch (fv "hv")
                              (fcallNbe "tlean_nbe_apply" [fv "hv", fv "sp0", fv "n", fsp, fdec fuel])
                              (fc 0))
                        , nbeWrite NBE_SCRATCH_SP (fv "sp0")
                        , fv "res" ])
                      (fc 0) ])
                (fc 0))
              (fc 0)) ]))

/-- Extract a small concrete `Nat` (`< NBE_NAT_FAST_LIM`) from `vLitNat`, `Nat.zero`,
    or `Nat.succ (vLitNat k)`. Returns `val + 1` on success, `0` if not a small Nat. -/
private def nbeAsNatFn : MLIRFunc :=
  let v := fv "v"
  fnNbe "tlean_nbe_as_nat" ["v"]
    (fbranch (fnot v) (fc 0)
      (fseq
        [ fbind "nt" (valTag v)
        , fbranch (fis (fv "nt") FVAL_TAG_LIT_NAT)
            (fseq
              [ fbind "nv" (valW2 v)
              , fbranch (flt (fv "nv") (fc NBE_NAT_FAST_LIM)) (finc (fv "nv")) (fc 0) ])
            (fbranch (fis (fv "nt") FVAL_TAG_CONST)
              (fbranch (fand (flt (fc 0) (stRead K_NAT_ZERO_CID)) (feqv (valW2 v) (stRead K_NAT_ZERO_CID)))
                (fc 1) (fc 0))
              (fbranch (fis (fv "nt") FVAL_TAG_APP)
                (fbranch (feqv (valArity v) (fc 1))
                  (fbranch (fis (valTag (valW2 v)) FVAL_TAG_CONST)
                    (fbranch (fand (flt (fc 0) (stRead K_NAT_SUCC_CID)) (feqv (valW2 (valW2 v)) (stRead K_NAT_SUCC_CID)))
                      (fseq
                        [ fbind "s0" (valSlot v (fc 0))
                        , fbranch (fis (valTag (fv "s0")) FVAL_TAG_LIT_NAT)
                            (fseq
                              [ fbind "sn" (valW2 (fv "s0"))
                              , fbranch (flt (finc (fv "sn")) (fc NBE_NAT_FAST_LIM)) (fadd (fv "sn") (fc 2)) (fc 0) ])
                            (fc 0) ])
                      (fc 0))
                    (fc 0))
                  (fc 0))
                (fc 0))) ]))

/-- Fast O(1) Nat primitive reduction on two small Nat values (`< 2^30`).
    Supports `add`, `sub`, `mul`, `div`, `mod`, `beq`, `ble`, `land`, `lor`, `xor`.
    Returns `0` if not a reducible Nat primitive application. -/
private def nbeNatStepFn : MLIRFunc :=
  let vid := fv "vid"
  let fsp := fv "fsp"
  let fuel := fv "fuel"
  fnNbe "tlean_nbe_nat_step" ["vid", "fsp", "fuel"]
    (fbranch (fall [fis (valTag vid) FVAL_TAG_APP, feqv (valArity vid) (fc 2), flt (fc 0) fuel])
      (fbranch (fis (valTag (valW2 vid)) FVAL_TAG_CONST)
        (fseq
          [ fbind "cid" (valW2 (valW2 vid))
          , fbind "isAdd" (feqv (fv "cid") (stRead K_NAT_ADD_CID))
          , fbind "isSub" (feqv (fv "cid") (stRead K_NAT_SUB_CID))
          , fbind "isMul" (feqv (fv "cid") (stRead K_NAT_MUL_CID))
          , fbind "isDiv" (feqv (fv "cid") (stRead K_NAT_DIV_CID))
          , fbind "isMod" (feqv (fv "cid") (stRead K_NAT_MOD_CID))
          , fbind "isBeq" (feqv (fv "cid") (stRead K_NAT_BEQ_CID))
          , fbind "isBle" (feqv (fv "cid") (stRead K_NAT_BLE_CID))
          , fbind "isAnd" (feqv (fv "cid") (stRead K_NAT_LAND_CID))
          , fbind "isOr" (feqv (fv "cid") (stRead K_NAT_LOR_CID))
          , fbind "isXor" (feqv (fv "cid") (stRead K_NAT_XOR_CID))
          , fbranch (fany [fv "isAdd", fv "isSub", fv "isMul", fv "isDiv", fv "isMod",
                           fv "isBeq", fv "isBle", fv "isAnd", fv "isOr", fv "isXor"])
              (fseq
                [ fbind "a" (fcallNbe "tlean_nbe_whnf" [valSlot vid (fc 0), fsp, fdec fuel])
                , fbind "b" (fbranch (fv "a") (fcallNbe "tlean_nbe_whnf" [valSlot vid (fc 1), fsp, fdec fuel]) (fc 0))
                , fbind "na1" (fbranch (fv "a") (fcallNbe "tlean_nbe_as_nat" [fv "a"]) (fc 0))
                , fbind "nb1" (fbranch (fv "b") (fcallNbe "tlean_nbe_as_nat" [fv "b"]) (fc 0))
                , fbranch (fand (flt (fc 0) (fv "na1")) (flt (fc 0) (fv "nb1")))
                    (fseq
                      [ fbind "na" (fdec (fv "na1"))
                      , fbind "nb" (fdec (fv "nb1"))
                      , fbranch (fv "isAdd")
                          (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LIT_NAT, fadd (fv "na") (fv "nb"), fc 0, fc 0, fc 0])
                          (fbranch (fv "isSub")
                            (fcallNbeOnly "tlean_nbe_intern"
                              [fc FVAL_TAG_LIT_NAT, fbranch (flt (fv "nb") (fv "na")) (fsub (fv "na") (fv "nb")) (fc 0), fc 0, fc 0, fc 0])
                            (fbranch (fv "isMul")
                              (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LIT_NAT, fmul (fv "na") (fv "nb"), fc 0, fc 0, fc 0])
                              (fbranch (fv "isDiv")
                                (fcallNbeOnly "tlean_nbe_intern"
                                  [fc FVAL_TAG_LIT_NAT, fbranch (fv "nb") (fdiv (fv "na") (fv "nb")) (fc 0), fc 0, fc 0, fc 0])
                                (fbranch (fv "isMod")
                                  (fcallNbeOnly "tlean_nbe_intern"
                                    [fc FVAL_TAG_LIT_NAT, fbranch (fv "nb") (frem (fv "na") (fv "nb")) (fv "na"), fc 0, fc 0, fc 0])
                                  (fbranch (fv "isAnd")
                                    (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LIT_NAT, fand (fv "na") (fv "nb"), fc 0, fc 0, fc 0])
                                    (fbranch (fv "isOr")
                                      (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LIT_NAT, fior (fv "na") (fv "nb"), fc 0, fc 0, fc 0])
                                      (fbranch (fv "isXor")
                                        (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_LIT_NAT, fxor (fv "na") (fv "nb"), fc 0, fc 0, fc 0])
                                        (fbranch (fand (fv "isBeq") (flt (fc 0) (stRead K_BOOL_TRUE_CID)))
                                          (fcallNbeOnly "tlean_nbe_intern"
                                            [fc FVAL_TAG_CONST, fbranch (feqv (fv "na") (fv "nb")) (stRead K_BOOL_TRUE_CID) (stRead K_BOOL_FALSE_CID), fc 0, fc 0, fc 0])
                                          (fbranch (fand (fv "isBle") (flt (fc 0) (stRead K_BOOL_TRUE_CID)))
                                            (fcallNbeOnly "tlean_nbe_intern"
                                              [fc FVAL_TAG_CONST, fbranch (fnot (flt (fv "nb") (fv "na"))) (stRead K_BOOL_TRUE_CID) (stRead K_BOOL_FALSE_CID), fc 0, fc 0, fc 0])
                                            (fc 0)))))))))) ])
                    (fc 0) ])
              (fc 0) ])
        (fc 0))
      (fc 0))

/-- Recursor iota reduction on `vApp(vConst(recCid, lvArgs), args[0..n))`.
    Enforces `erasedElimGuard` (`major == vErased` -> returns `1` sentinel for fallback).
    Returns `0` if not reducible, `1` if `erasedElimGuard` tripped, or even `ValId >= 2` on reduction. -/
private def nbeRecStepFn : MLIRFunc :=
  let vid := fv "vid"
  let fsp := fv "fsp"
  let fuel := fv "fuel"
  let findRule := fseq
    [ fbind "rcid" (stGetArr OFF_P_VAL (fv "rp"))
    , fbind "rp2" (stGetArr OFF_P_NEXT (fv "rp"))
    , fbind "rnf" (stGetArr OFF_P_VAL (fv "rp2"))
    , fbind "rp3" (stGetArr OFF_P_NEXT (fv "rp2"))
    , fbind "rrhs" (stGetArr OFF_P_VAL (fv "rp3"))
    , fbind "rnxt" (stGetArr OFF_P_NEXT (fv "rp3"))
    , fbind "hit" (fand (feqv (fv "rcid") (fv "effCid")) (feqv (fv "effCnt") (fadd (fv "ownP") (fv "rnf"))))
    , fbind "nrhs" (fbranch (fv "hit") (fv "rrhs") (fv "fRhs"))
    , fbind "nnf" (fbranch (fv "hit") (fv "rnf") (fv "fNf"))
    , fand (fnot (fv "hit")) (flt (fc 0) (fv "rnxt")) ]
  let copyLv := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fv "sp0") (fv "li")) (valSlot (fv "hConst") (fv "li"))
    , fbind "li1" (finc (fv "li"))
    , flt (fv "li1") (fv "nLv") ]
  let copyShared := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fv "sp0") (fv "si")) (valSlot vid (fv "si"))
    , fbind "si1" (finc (fv "si"))
    , flt (fv "si1") (fv "shared") ]
  let copyFields := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fadd (fv "sp0") (fv "shared")) (fv "fi"))
        (valSlot (fv "majW") (fadd (fv "ownP") (fv "fi")))
    , fbind "fi1" (finc (fv "fi"))
    , flt (fv "fi1") (fv "fNfRes") ]
  let copyExtra := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fadd (fv "sp0") (fadd (fv "shared") (fv "fNfRes"))) (fv "ei"))
        (valSlot vid (fadd (finc (fv "majPos")) (fv "ei")))
    , fbind "ei1" (finc (fv "ei"))
    , flt (fv "ei1") (fv "extra") ]
  fnNbe "tlean_nbe_rec_step" ["vid", "fsp", "fuel"]
    (fbranch (fand (flt (fc 0) fuel) (fis (valTag vid) FVAL_TAG_APP))
      (fbranch (fis (valTag (valW2 vid)) FVAL_TAG_CONST)
        (fseq
        [ fbind "hConst" (valW2 vid)
        , fbind "recCid" (valW2 (fv "hConst"))
        , fbind "rules" (stGetArr OFF_C_REC_RULES (fv "recCid"))
        , fbranch (fand (fis (stGetArr OFF_C_DEF (fv "recCid")) 5) (flt (fc 0) (fv "rules")))
            (fseq
              [ fbind "np" (stGetArr OFF_C_REC_NP (fv "recCid"))
              , fbind "nmot" (stGetArr OFF_C_REC_NMOT (fv "recCid"))
              , fbind "nmin" (stGetArr OFF_C_REC_NMIN (fv "recCid"))
              , fbind "nidx" (stGetArr OFF_C_REC_NIDX (fv "recCid"))
              , fbind "shared" (fadd (fv "np") (fadd (fv "nmot") (fv "nmin")))
              , fbind "majPos" (fadd (fv "shared") (fv "nidx"))
              , fbind "nArgs" (valArity vid)
              , fbranch (flt (fv "majPos") (fv "nArgs"))
                  (fseq
                    [ fbind "majW" (fcallNbe "tlean_nbe_whnf" [valSlot vid (fv "majPos"), fsp, fdec fuel])
                    , fbranch (fnot (fv "majW")) (fc 0)
                        (fbranch (feqv (fv "majW") (nbeRead NBE_ERASED_VID))
                          (fc 1)
                          (fseq
                            [ fbind "mtg" (valTag (fv "majW"))
                            , fbind "isLitN" (fis (fv "mtg") FVAL_TAG_LIT_NAT)
                            , fbind "litVal" (fbranch (fv "isLitN") (valW2 (fv "majW")) (fc 0))
                            , fbind "isLitZ" (fand (fv "isLitN") (fnot (fv "litVal")))
                            , fbind "isLitS" (fand (fv "isLitN") (flt (fc 0) (fv "litVal")))
                            , fbind "effCid"
                                (fbranch (fis (fv "mtg") FVAL_TAG_CONST) (valW2 (fv "majW"))
                                  (fbranch (fis (fv "mtg") FVAL_TAG_APP)
                                    (fbranch (fis (valTag (valW2 (fv "majW"))) FVAL_TAG_CONST)
                                      (valW2 (valW2 (fv "majW"))) (fc 0))
                                    (fbranch (fv "isLitZ") (stRead K_NAT_ZERO_CID)
                                      (fbranch (fv "isLitS") (stRead K_NAT_SUCC_CID) (fc 0)))))
                            , fbind "effCnt"
                                (fbranch (fis (fv "mtg") FVAL_TAG_APP) (valArity (fv "majW"))
                                  (fbranch (fv "isLitS") (fc 1) (fc 0)))
                            , fbind "majInfo" (stGetArr OFF_REC_MAJOR_PARAMS (fv "recCid"))
                            , fbind "ownP" (fbranch (fv "majInfo") (fdec (fv "majInfo")) (fv "np"))
                            , fbranch (fbranch (flt (fc 0) (fv "effCid")) (fis (stGetArr OFF_C_DEF (fv "effCid")) 4) (fc 0))
                                (fseq
                                  [ fbind "fRhsRes"
                                      (floop "rrule" ["go", "rp", "fRhs", "fNf"]
                                        [fc 1, fv "rules", fc 0, fc 0]
                                        [findRule, fv "rnxt", fv "nrhs", fv "nnf"] 2)
                                  , fbind "fNfRes" (floopVal "rrule" 3)
                                  , fbranch (fv "fRhsRes")
                                      (fseq
                                        [ fbind "nLv" (valArity (fv "hConst"))
                                        , fbind "sp0" (nbeRead NBE_SCRATCH_SP)
                                        , fbind "lvVid"
                                            (fbranch (fnot (fv "nLv")) (fc 0)
                                              (fbranch (flt (fadd (fv "sp0") (fv "nLv")) (fc NBE_SCRATCH_CAP))
                                                (fseq
                                                  [ nbeWrite NBE_SCRATCH_SP (fadd (fv "sp0") (fv "nLv"))
                                                  , floop "rclv" ["go", "li"] [fc 1, fc 0] [copyLv, fv "li1"] 0
                                                  , fbind "lvr" (fcallNbeOnly "tlean_nbe_intern"
                                                      [fc FVAL_TAG_LVLLIST, fc 0, fc 0, fv "sp0", fv "nLv"])
                                                  , nbeWrite NBE_SCRATCH_SP (fv "sp0")
                                                  , fv "lvr" ])
                                                (fc 0)))
                                        , fbind "lvOk" (fany [fnot (fv "nLv"), flt (fc 0) (fv "lvVid")])
                                        , fbind "extra" (fsub (fv "nArgs") (finc (fv "majPos")))
                                        , fbind "tot" (fadd (fv "shared") (fadd (fv "fNfRes") (fv "extra")))
                                        , fbranch (fall [fv "lvOk", flt (fadd (fv "sp0") (fv "tot")) (fc NBE_SCRATCH_CAP)])
                                            (fseq
                                              [ nbeWrite NBE_SCRATCH_SP (fadd (fv "sp0") (fv "tot"))
                                              , fbranch (flt (fc 0) (fv "shared"))
                                                  (floop "rcsh" ["go", "si"] [fc 1, fc 0] [copyShared, fv "si1"] 0)
                                                  (fc 0)
                                              , fbranch (fv "isLitS")
                                                  (fseq
                                                    [ fbind "predV" (fcallNbeOnly "tlean_nbe_intern"
                                                        [fc FVAL_TAG_LIT_NAT, fdec (fv "litVal"), fc 0, fc 0, fc 0])
                                                    , pStoreU32 NBE_P_SCRATCH (fadd (fv "sp0") (fv "shared")) (fv "predV") ])
                                                  (fbranch (flt (fc 0) (fv "fNfRes"))
                                                    (floop "rcfd" ["go", "fi"] [fc 1, fc 0] [copyFields, fv "fi1"] 0)
                                                    (fc 0))
                                              , fbranch (flt (fc 0) (fv "extra"))
                                                  (floop "rcex" ["go", "ei"] [fc 1, fc 0] [copyExtra, fv "ei1"] 0)
                                                  (fc 0)
                                              , fbind "rhsV" (fcallNbe "tlean_nbe_eval"
                                                  [fv "fRhsRes",
                                                   fbranch (fv "nLv") (stGetArr OFF_C_UPARAMS (fv "recCid")) (fc 0),
                                                   fv "lvVid", fc 0, fc 0, fsp, fc 0, fdec fuel])
                                              , fbind "appV"
                                                  (fbranch (fv "rhsV")
                                                    (fcallNbe "tlean_nbe_apply" [fv "rhsV", fv "sp0", fv "tot", fsp, fdec fuel])
                                                    (fc 0))
                                              , nbeWrite NBE_SCRATCH_SP (fv "sp0")
                                              , fv "appV" ])
                                            (fc 0) ])
                                      (fc 0) ])
                          -- K-reduction for Eq.rec when major is stuck and a == b
                          (fbranch (fall [feqv (fv "np") (fc 2), feqv (fv "nmot") (fc 1),
                                          feqv (fv "nmin") (fc 1), feqv (fv "nidx") (fc 1),
                                          flt (fc 0) (stRead K_EQ_CID)])
                            (fseq
                              [ fbind "kRuleCtor" (stGetArr OFF_P_VAL (fv "rules"))
                              , fbind "kRuleOwner" (stGetArr OFF_CTOR_OWNER (fv "kRuleCtor"))
                              , fbranch (fand (feqv (fv "kRuleOwner") (stRead K_EQ_CID))
                                          (fcallNbe "tlean_nbe_eq" [valSlot vid (fc 1), valSlot vid (fc 4), fsp, fdec fuel]))
                                  (fseq
                                    [ fbind "kMinor" (valSlot vid (fc 3))
                                    , fbind "kExtra" (fsub (fv "nArgs") (fc 6))
                                    , fbranch (fnot (fv "kExtra"))
                                        (fv "kMinor")
                                        (fseq
                                          [ fbind "ksp0" (nbeRead NBE_SCRATCH_SP)
                                          , fbranch (flt (fadd (fv "ksp0") (fv "kExtra")) (fc NBE_SCRATCH_CAP))
                                              (fseq
                                                [ nbeWrite NBE_SCRATCH_SP (fadd (fv "ksp0") (fv "kExtra"))
                                                , floop "kcex" ["kgo", "ki"] [fc 1, fc 0]
                                                    [ fseq
                                                        [ pStoreU32 NBE_P_SCRATCH (fadd (fv "ksp0") (fv "ki"))
                                                            (valSlot vid (fadd (fc 6) (fv "ki")))
                                                        , fbind "ki1" (finc (fv "ki"))
                                                        , flt (fv "ki1") (fv "kExtra") ]
                                                    , fv "ki1" ] 0
                                                , fbind "kRes" (fcallNbe "tlean_nbe_apply"
                                                    [fv "kMinor", fv "ksp0", fv "kExtra", fsp, fdec fuel])
                                                , nbeWrite NBE_SCRATCH_SP (fv "ksp0")
                                                , fv "kRes" ])
                                              (fc 0) ]) ])
                                  (fc 0) ])
                            -- Structure-eta on neutral Rec major premise (non-Prop eta structs: Prod/PProd/Sigma/Subtype/Fin/ULift)
                            (fseq
                              [ fbind "stCtor" (stGetArr OFF_P_VAL (fv "rules"))
                              , fbind "stOwner" (stGetArr OFF_CTOR_OWNER (fv "stCtor"))
                              , fbranch
                                  (fall
                                    [ flt (fc 0) (fv "stOwner")
                                    , fis (stGetArr OFF_C_STRUCT (fv "stOwner")) 1
                                    , fnot (stGetArr OFF_C_ISPROP (fv "stOwner"))
                                    , feqv (stGetArr OFF_C_CTORS (fv "stOwner")) (fv "stCtor")
                                    , fnot (fv "nidx") ])
                                  (fseq
                                    [ fbind "stRp2" (stGetArr OFF_P_NEXT (fv "rules"))
                                    , fbind "stNf" (stGetArr OFF_P_VAL (fv "stRp2"))
                                    , fbind "stRp3" (stGetArr OFF_P_NEXT (fv "stRp2"))
                                    , fbind "stRhs" (stGetArr OFF_P_VAL (fv "stRp3"))
                                    , fbind "stNxt" (stGetArr OFF_P_NEXT (fv "stRp3"))
                                    , fbranch (fand (flt (fc 0) (fv "stRhs")) (fnot (fv "stNxt")))
                                        (fseq
                                          [ fbind "snLv" (valArity (fv "hConst"))
                                          , fbind "ssp0" (nbeRead NBE_SCRATCH_SP)
                                          , fbind "slvVid"
                                              (fbranch (fnot (fv "snLv")) (fc 0)
                                                (fbranch (flt (fadd (fv "ssp0") (fv "snLv")) (fc NBE_SCRATCH_CAP))
                                                  (fseq
                                                    [ nbeWrite NBE_SCRATCH_SP (fadd (fv "ssp0") (fv "snLv"))
                                                    , floop "srclv" ["sgo0", "sli"] [fc 1, fc 0]
                                                        [ fseq
                                                            [ pStoreU32 NBE_P_SCRATCH (fadd (fv "ssp0") (fv "sli"))
                                                                (valSlot (fv "hConst") (fv "sli"))
                                                            , fbind "sli1" (finc (fv "sli"))
                                                            , flt (fv "sli1") (fv "snLv") ]
                                                        , fv "sli1" ] 0
                                                    , fbind "slvr" (fcallNbeOnly "tlean_nbe_intern"
                                                        [fc FVAL_TAG_LVLLIST, fc 0, fc 0, fv "ssp0", fv "snLv"])
                                                    , nbeWrite NBE_SCRATCH_SP (fv "ssp0")
                                                    , fv "slvr" ])
                                                  (fc 0)))
                                          , fbind "slvOk" (fany [fnot (fv "snLv"), flt (fc 0) (fv "slvVid")])
                                          , fbind "sextra" (fsub (fv "nArgs") (finc (fv "majPos")))
                                          , fbind "stot" (fadd (fv "shared") (fadd (fv "stNf") (fv "sextra")))
                                          , fbranch (fall [fv "slvOk", flt (fadd (fv "ssp0") (fv "stot")) (fc NBE_SCRATCH_CAP)])
                                              (fseq
                                                [ nbeWrite NBE_SCRATCH_SP (fadd (fv "ssp0") (fv "stot"))
                                                , fbranch (flt (fc 0) (fv "shared"))
                                                    (floop "srcsh" ["sgo1", "ssi"] [fc 1, fc 0]
                                                      [ fseq
                                                          [ pStoreU32 NBE_P_SCRATCH (fadd (fv "ssp0") (fv "ssi"))
                                                              (valSlot vid (fv "ssi"))
                                                          , fbind "ssi1" (finc (fv "ssi"))
                                                          , flt (fv "ssi1") (fv "shared") ]
                                                      , fv "ssi1" ] 0)
                                                    (fc 0)
                                                , fbind "sfOk"
                                                    (fbranch (flt (fc 0) (fv "stNf"))
                                                      (floop "srcfd" ["sgo2", "sfi", "sfok"] [fc 1, fc 0, fc 1]
                                                        [ fseq
                                                            [ fbind "spv" (fcallNbeOnly "tlean_nbe_intern"
                                                                [fc FVAL_TAG_PROJ, fv "stOwner",
                                                                 fior (fshl (fv "sfi") (fc 32)) (fv "majW"), fc 0, fc 0])
                                                            , pStoreU32 NBE_P_SCRATCH (fadd (fadd (fv "ssp0") (fv "shared")) (fv "sfi")) (fv "spv")
                                                            , fbind "sfi1" (finc (fv "sfi"))
                                                            , fand (flt (fc 0) (fv "spv")) (flt (fv "sfi1") (fv "stNf")) ]
                                                        , fv "sfi1", flt (fc 0) (fv "spv") ] 2)
                                                      (fc 1))
                                                , fbranch (flt (fc 0) (fv "sextra"))
                                                    (floop "srcex" ["sgo3", "sei"] [fc 1, fc 0]
                                                      [ fseq
                                                          [ pStoreU32 NBE_P_SCRATCH (fadd (fadd (fv "ssp0") (fadd (fv "shared") (fv "stNf"))) (fv "sei"))
                                                              (valSlot vid (fadd (finc (fv "majPos")) (fv "sei")))
                                                          , fbind "sei1" (finc (fv "sei"))
                                                          , flt (fv "sei1") (fv "sextra") ]
                                                      , fv "sei1" ] 0)
                                                    (fc 0)
                                                , fbind "srhsV"
                                                    (fbranch (fv "sfOk")
                                                      (fcallNbe "tlean_nbe_eval"
                                                        [fv "stRhs",
                                                         fbranch (fv "snLv") (stGetArr OFF_C_UPARAMS (fv "recCid")) (fc 0),
                                                         fv "slvVid", fc 0, fc 0, fsp, fc 0, fdec fuel])
                                                      (fc 0))
                                                , fbind "sappV"
                                                    (fbranch (fv "srhsV")
                                                      (fcallNbe "tlean_nbe_apply" [fv "srhsV", fv "ssp0", fv "stot", fsp, fdec fuel])
                                                      (fc 0))
                                                , nbeWrite NBE_SCRATCH_SP (fv "ssp0")
                                                , fv "sappV" ])
                                              (fc 0) ])
                                        (fc 0) ])
                                  (fc 0) ])) ])) ])
                  (fc 0) ])
            (fc 0) ])
        (fc 0))
      (fc 0))

/-- Lazy exact 56-bit `Prop`-argument bitmask `pmask` for constant `cid`, cached in `NBE_P_PMASK[cid]`.
    Uses `FRAME`/`DOMS` strictly at indices `>= fsp` so active caller locals are untouched. -/
private def nbeGetPmaskFn : MLIRFunc :=
  let cid := fv "cid"
  let fsp := fv "fsp"
  let step := fseq
    [ fbind "domId" (eA (fv "curT"))
    , fbind "curD" (fadd fsp (fv "bi"))
    , fbind "dty" (fcallNbe "tlean_nbe_infer" [fv "domId", fv "curD", fc 256])
    , fbind "dw" (fbranch (fv "dty") (fcallNbe "tlean_nbe_whnf" [fv "dty", fv "curD", fc 256]) (fc 0))
    , fbind "isP" (fbranch (flt (fc 0) (fv "dw")) (fand (fis (valTag (fv "dw")) FVAL_TAG_SORT) (fis (valW2 (fv "dw")) NBE_LVL_PROP)) (fc 0))
    , fbind "nmask" (fbranch (fv "isP") (fior (fv "pm") (fshl (fc 1) (fv "bi"))) (fv "pm"))
    , fbind "domV" (fbranch (flt (fv "curD") (fc NBE_FRAME_CAP))
        (fcallNbe "tlean_nbe_eval" [fv "domId", fc 0, fc 0, fc 0, fc 0, fc 0, fv "curD", fc 256]) (fc 0))
    , fbind "ok1" (flt (fc 0) (fv "domV"))
    , fbranch (fv "ok1")
        (fseq
          [ fbind "loc" (fcallNbeOnly "tlean_nbe_mk_local" [fv "domV", fv "curD"])
          , pStoreU32 NBE_P_FRAME (fv "curD") (fv "loc")
          , pStoreU32 NBE_P_DOMS (fv "curD") (fv "domV")
          , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
          , fc 1 ])
        (fc 0)
    , fbind "nextT" (eB (fv "curT"))
    , fbind "bi1" (finc (fv "bi"))
    , fall [fv "ok1", flt (fv "bi1") (fc 56), fis (eTag (fv "nextT")) 5] ]
  fnNbe "tlean_nbe_get_pmask" ["cid", "fsp"]
    (fseq
      [ fbind "w" (pLoadI64 NBE_P_PMASK cid)
      , fbranch (fand (fv "w") (fc NBE_PMASK_DONE_BIT))
          (fand (fv "w") (fc NBE_PMASK_BITS_MASK))
          (fseq
            [ fbind "ty0" (stGetArr OFF_C_TY cid)
            , fbind "ty0Ok" (fand (flt (fc 0) (fv "ty0")) (flt (fv "ty0") (fc E_COMMIT_CAP)))
            , fbind "res"
                (floop "pmk" ["go", "curT", "bi", "pm"]
                  [fbranch (fv "ty0Ok") (fis (eTag (fv "ty0")) 5) (fc 0), fv "ty0", fc 0, fc 0]
                  [step, fv "nextT", fv "bi1", fv "nmask"] 3)
            , fbind "endT" (floopVal "pmk" 1)
            , fbind "endBi" (floopVal "pmk" 2)
            , fbind "endD" (fadd fsp (fv "endBi"))
            , fbind "retProp"
                (fbranch (fand (flt (fc 0) (fv "endT")) (flt (fv "endT") (fc E_COMMIT_CAP)))
                  (fbranch (fnot (fis (eTag (fv "endT")) 5))
                    (fseq
                      [ fbind "rty" (fcallNbe "tlean_nbe_infer" [fv "endT", fv "endD", fc 256])
                      , fbind "rw" (fbranch (fv "rty") (fcallNbe "tlean_nbe_whnf" [fv "rty", fv "endD", fc 256]) (fc 0))
                      , fbranch (fv "rw")
                          (fbranch (fis (valTag (fv "rw")) FVAL_TAG_SORT)
                            (fcallNbeOnly "tlean_nbe_lvl_eq" [valW2 (fv "rw"), fc NBE_LVL_PROP, fc 16])
                            (fc 0))
                          (fc 0) ])
                    (fc 0))
                  (fc 0))
            , fbind "stored" (fior (fc NBE_PMASK_DONE_BIT)
                (fior (fbranch (fv "retProp") (fc NBE_PMASK_RET_PROP_BIT) (fc 0)) (fv "res")))
            , pStoreI64 NBE_P_PMASK cid (fv "stored")
            , fv "res" ]) ])

/-- Return `1` iff constant `cid`'s type has a `Prop` return sort (i.e. `cid` is a theorem
    or proof constructor/helper whose applications live in `Prop`). -/
private def nbeConstReturnsPropFn : MLIRFunc :=
  let cid := fv "cid"
  let fsp := fv "fsp"
  fnNbe "tlean_nbe_const_returns_prop" ["cid", "fsp"]
    (fseq
      [ fbind "w0" (pLoadI64 NBE_P_PMASK cid)
      , fbind "w1"
          (fbranch (fand (fv "w0") (fc NBE_PMASK_DONE_BIT))
            (fv "w0")
            (fseq
              [ fcallNbe "tlean_nbe_get_pmask" [cid, fsp]
              , pLoadI64 NBE_P_PMASK cid ]))
      , flt (fc 0) (fand (fv "w1") (fc NBE_PMASK_RET_PROP_BIT)) ])

/-- Return `1` iff projection `Proj(ind, pidx, _)` produces a proof term:
    either `ind` is a `Prop` structure (`OFF_C_ISPROP[ind] != 0`) or `pidx`-th field of
    `ind`'s constructor is statically certified `Prop` in `pmask(ctor)` (e.g. `Subtype.property`, `Fin.isLt`). -/
private def nbeProjIsProofFn : MLIRFunc :=
  let ind := fv "ind"
  let pidx := fv "pidx"
  let fsp := fv "fsp"
  fnNbe "tlean_nbe_proj_is_proof" ["ind", "pidx", "fsp"]
    (fbranch (stGetArr OFF_C_ISPROP ind) (fc 1)
      (fseq
        [ fbind "pctor" (stGetArr OFF_C_CTORS ind)
        , fbind "pfpos" (fadd (stGetArr OFF_C_IND_NP ind) pidx)
        , fbranch (fand (flt (fc 0) (fv "pctor")) (flt (fv "pfpos") (fc 56)))
            (fseq
              [ fbind "cpm" (fcallNbe "tlean_nbe_get_pmask" [fv "pctor", fsp])
              , flt (fc 0) (fand (fv "cpm") (fshl (fc 1) (fv "pfpos"))) ])
            (fc 0) ]))

/-- Return `1` iff value `v` is provably a proof term (inhabitant of a `Prop` type).
    Strictly conservative: never returns `1` for `Sort`, `Pi`, `LitNat`, `LitStr`, or `Type`. -/
private def nbeValIsProofFn : MLIRFunc :=
  let v := fv "v"
  let fsp := fv "fsp"
  fnNbe "tlean_nbe_val_is_proof" ["v", "fsp"]
    (fbranch (fnot v) (fc 0)
      (fseq
        [ fbind "ptg" (valTag v)
        , fbranch (fis (fv "ptg") FVAL_TAG_ERASED) (fc 1)
            (fbranch (fis (fv "ptg") FVAL_TAG_LOCAL)
              (fcallNbe "tlean_nbe_is_prop_val" [valW3 v, fsp, fc 16])
              (fbranch (fis (fv "ptg") FVAL_TAG_PROJ)
                (fcallNbe "tlean_nbe_proj_is_proof" [valW2 v, fshr (valW3 v) (fc 32), fsp])
                (fbranch (fis (fv "ptg") FVAL_TAG_CONST)
                  (fseq
                    [ fbind "pcid" (valW2 v)
                    , fbind "pdef" (stGetArr OFF_C_DEF (fv "pcid"))
                    , fbranch (fis (fv "pdef") 4)
                        (stGetArr OFF_C_ISPROP (stGetArr OFF_CTOR_OWNER (fv "pcid")))
                        (fbranch (fany [fis (fv "pdef") 1, fis (fv "pdef") 2, fis (fv "pdef") 5])
                          (fcallNbe "tlean_nbe_const_returns_prop" [fv "pcid", fsp])
                          (fc 0)) ])
                  (fbranch (fis (fv "ptg") FVAL_TAG_APP)
                    (fseq
                      [ fbind "ahd" (valW2 v)
                      , fbind "ahtg" (valTag (fv "ahd"))
                      , fbranch (fis (fv "ahtg") FVAL_TAG_CONST)
                          (fseq
                            [ fbind "acid" (valW2 (fv "ahd"))
                            , fbind "adef" (stGetArr OFF_C_DEF (fv "acid"))
                            , fbranch (fis (fv "adef") 4)
                                (stGetArr OFF_C_ISPROP (stGetArr OFF_CTOR_OWNER (fv "acid")))
                                (fbranch (fany [fis (fv "adef") 1, fis (fv "adef") 2, fis (fv "adef") 5])
                                  (fcallNbe "tlean_nbe_const_returns_prop" [fv "acid", fsp])
                                  (fc 0)) ])
                          (fbranch (fis (fv "ahtg") FVAL_TAG_LOCAL)
                            (fcallNbe "tlean_nbe_is_prop_val" [valW3 (fv "ahd"), fsp, fc 16])
                            (fbranch (fis (fv "ahtg") FVAL_TAG_PROJ)
                              (fcallNbe "tlean_nbe_proj_is_proof" [valW2 (fv "ahd"), fshr (valW3 (fv "ahd")) (fc 32), fsp])
                              (fc 0))) ])
                    (fc 0))))) ]))

/-- Quotient reduction for `Quot.lift` (`arity >= 6`, `minor = args[3]`, `major = args[5]`)
    and `Quot.ind` (`arity >= 5`, `minor = args[3]`, `major = args[4]`):
    when `whnf(major)` is `Quot.mk α r a`, reduces to `apply(minor, [a] ++ extra)`.
    Returns `0` if not reducible, `1` if `erasedElimGuard` tripped, or even `ValId >= 2`. -/
private def nbeQuotStepFn : MLIRFunc :=
  let vid := fv "vid"
  let fsp := fv "fsp"
  let fuel := fv "fuel"
  let copyExtra := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (finc (fv "sp0")) (fv "qi"))
        (valSlot vid (fadd (finc (fv "majPos")) (fv "qi")))
    , fbind "qi1" (finc (fv "qi"))
    , flt (fv "qi1") (fv "extra") ]
  fnNbe "tlean_nbe_quot_step" ["vid", "fsp", "fuel"]
    (fbranch (fand (flt (fc 0) fuel) (fis (valTag vid) FVAL_TAG_APP))
      (fbranch (fis (valTag (valW2 vid)) FVAL_TAG_CONST)
        (fseq
        [ fbind "qcid" (valW2 (valW2 vid))
        , fbind "qlift" (stRead K_QUOT_LIFT_CID)
        , fbind "qind" (stRead K_QUOT_IND_CID)
        , fbind "qmk" (stRead K_QUOT_MK_CID)
        , fbind "nArgs" (valArity vid)
        , fbind "isLift" (fall [flt (fc 0) (fv "qlift"), feqv (fv "qcid") (fv "qlift"), flt (fc 5) (fv "nArgs")])
        , fbind "isInd" (fall [flt (fc 0) (fv "qind"), feqv (fv "qcid") (fv "qind"), flt (fc 4) (fv "nArgs")])
        , fbranch (fand (flt (fc 0) (fv "qmk")) (fany [fv "isLift", fv "isInd"]))
            (fseq
              [ fbind "majPos" (fbranch (fv "isLift") (fc 5) (fc 4))
              , fbind "majW" (fcallNbe "tlean_nbe_whnf" [valSlot vid (fv "majPos"), fsp, fdec fuel])
              , fbranch (fnot (fv "majW")) (fc 0)
                  (fbranch (feqv (fv "majW") (nbeRead NBE_ERASED_VID))
                    (fc 1)
                    (fbranch
                      (fall
                        [ fis (valTag (fv "majW")) FVAL_TAG_APP
                        , feqv (valArity (fv "majW")) (fc 3)
                        , fis (valTag (valW2 (fv "majW"))) FVAL_TAG_CONST
                        , feqv (valW2 (valW2 (fv "majW"))) (fv "qmk") ])
                      (fseq
                        [ fbind "minorV" (valSlot vid (fc 3))
                        , fbind "elemA" (valSlot (fv "majW") (fc 2))
                        , fbind "extra" (fsub (fv "nArgs") (finc (fv "majPos")))
                        , fbind "tot" (finc (fv "extra"))
                        , fbind "sp0" (nbeRead NBE_SCRATCH_SP)
                        , fbranch (flt (fadd (fv "sp0") (fv "tot")) (fc NBE_SCRATCH_CAP))
                            (fseq
                              [ nbeWrite NBE_SCRATCH_SP (fadd (fv "sp0") (fv "tot"))
                              , pStoreU32 NBE_P_SCRATCH (fv "sp0") (fv "elemA")
                              , fbranch (flt (fc 0) (fv "extra"))
                                  (floop "qcex" ["qgo", "qi"] [fc 1, fc 0] [copyExtra, fv "qi1"] 0)
                                  (fc 0)
                              , fbind "qRes" (fcallNbe "tlean_nbe_apply"
                                  [fv "minorV", fv "sp0", fv "tot", fsp, fdec fuel])
                              , nbeWrite NBE_SCRATCH_SP (fv "sp0")
                              , fv "qRes" ])
                            (fc 0) ])
                      (fc 0))) ])
            (fc 0) ])
        (fc 0))
      (fc 0))

private def nbeWhnfFn : MLIRFunc :=
  let vid := fv "vid"
  let fsp := fv "fsp"
  let fuel := fv "fuel"
  let copyAppArgs := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fv "wsp0") (fv "wai")) (valSlot (fv "cur") (fv "wai"))
    , fbind "wai1" (finc (fv "wai"))
    , flt (fv "wai1") (fv "wnArgs") ]
  let step := fseq
    [ fbind "tg" (valTag (fv "cur"))
    , fbind "done0"
        (fany
          [ fis (fv "tg") FVAL_TAG_SORT
          , fis (fv "tg") FVAL_TAG_LOCAL
          , fis (fv "tg") FVAL_TAG_LAM
          , fis (fv "tg") FVAL_TAG_PI
          , fis (fv "tg") FVAL_TAG_PIL
          , fis (fv "tg") FVAL_TAG_LIT_NAT
          , fis (fv "tg") FVAL_TAG_LIT_STR
          , fis (fv "tg") FVAL_TAG_ERASED ])
    , fbind "nextV"
        (fbranch (fv "done0") (fv "cur")
          (fbranch (fis (fv "tg") FVAL_TAG_PROJ)
            (fseq
              [ fbind "ind" (valW2 (fv "cur"))
              , fbind "b" (valW3 (fv "cur"))
              , fbind "pidx" (fshr (fv "b") (fc 32))
              , fbind "sv" (fand (fv "b") (fc NBE_U32_MASK))
              , fbind "sw" (fcallNbe "tlean_nbe_whnf" [fv "sv", fsp, fdec (fv "rem")])
              , fbranch (fany [fnot (fv "sw"), feqv (fv "sw") (nbeRead NBE_ERASED_VID)])
                  (fc 0)
                  (fseq
                    [ fbind "ctor" (stGetArr OFF_C_CTORS (fv "ind"))
                    , fbind "fpos" (fadd (stGetArr OFF_C_IND_NP (fv "ind")) (fv "pidx"))
                    , fbranch (fis (valTag (fv "sw")) FVAL_TAG_APP)
                        (fbranch (fis (valTag (valW2 (fv "sw"))) FVAL_TAG_CONST)
                          (fbranch (fand (feqv (valW2 (valW2 (fv "sw"))) (fv "ctor"))
                                         (flt (fv "fpos") (valArity (fv "sw"))))
                            (valSlot (fv "sw") (fv "fpos"))
                            (fv "cur"))
                          (fv "cur"))
                        (fv "cur") ]) ])
            (fbranch (fis (fv "tg") FVAL_TAG_APP)
              (fseq
                [ fbind "whHead" (valW2 (fv "cur"))
                , fbranch (fis (valTag (fv "whHead")) FVAL_TAG_CONST)
                    (fseq
                      [ fbind "whCid" (valW2 (fv "whHead"))
                      , fbind "whDef" (stGetArr OFF_C_DEF (fv "whCid"))
                      , fbranch (fis (fv "whDef") 5)
                          (fseq
                            [ fbind "recR" (fcallNbe "tlean_nbe_rec_step" [fv "cur", fsp, fdec (fv "rem")])
                            , fbranch (fis (fv "recR") 1)
                                (fc 0)
                                (fbranch (flt (fc 1) (fv "recR")) (fv "recR") (fv "cur")) ])
                          (fseq
                            [ fbind "qlCid" (stRead K_QUOT_LIFT_CID)
                            , fbind "qiCid" (stRead K_QUOT_IND_CID)
                            , fbind "isQuot"
                                (fany
                                  [ fand (flt (fc 0) (fv "qlCid")) (feqv (fv "whCid") (fv "qlCid"))
                                  , fand (flt (fc 0) (fv "qiCid")) (feqv (fv "whCid") (fv "qiCid")) ])
                            , fbranch (fv "isQuot")
                                (fseq
                                  [ fbind "quotR" (fcallNbe "tlean_nbe_quot_step" [fv "cur", fsp, fdec (fv "rem")])
                                  , fbranch (fis (fv "quotR") 1)
                                      (fc 0)
                                      (fbranch (flt (fc 1) (fv "quotR")) (fv "quotR") (fv "cur")) ])
                                (fbranch (flt (fc 1) (fcallNbe "tlean_nbe_delta_height" [fv "cur"]))
                                  (fseq
                                    [ fbind "natR" (fcallNbe "tlean_nbe_nat_step" [fv "cur", fsp, fdec (fv "rem")])
                                    , fbranch (fv "natR")
                                        (fv "natR")
                                        (fcallNbe "tlean_nbe_delta_step" [fv "cur", fsp, fdec (fv "rem")]) ])
                                  (fv "cur")) ]) ])
                    -- Non-const head (e.g. vProj for typeclass methods): whnf head and re-apply args
                    (fbranch (fany [fis (valTag (fv "whHead")) FVAL_TAG_PROJ, fis (valTag (fv "whHead")) FVAL_TAG_APP])
                      (fseq
                        [ fbind "hw" (fcallNbe "tlean_nbe_whnf" [fv "whHead", fsp, fdec (fv "rem")])
                        , fbranch (fnot (fv "hw")) (fc 0)
                            (fbranch (feqv (fv "hw") (fv "whHead"))
                              (fv "cur")
                              (fseq
                                [ fbind "wnArgs" (valArity (fv "cur"))
                                , fbind "wsp0" (nbeRead NBE_SCRATCH_SP)
                                , fbranch (flt (fadd (fv "wsp0") (fv "wnArgs")) (fc NBE_SCRATCH_CAP))
                                    (fseq
                                      [ nbeWrite NBE_SCRATCH_SP (fadd (fv "wsp0") (fv "wnArgs"))
                                      , fbranch (flt (fc 0) (fv "wnArgs"))
                                          (floop "whcp" ["wgo", "wai"] [fc 1, fc 0] [copyAppArgs, fv "wai1"] 0)
                                          (fc 0)
                                      , fbind "wappR" (fcallNbe "tlean_nbe_apply"
                                          [fv "hw", fv "wsp0", fv "wnArgs", fsp, fdec (fv "rem")])
                                      , nbeWrite NBE_SCRATCH_SP (fv "wsp0")
                                      , fv "wappR" ])
                                    (fc 0) ])) ])
                      (fv "cur")) ])
              (fbranch (flt (fc 1) (fcallNbe "tlean_nbe_delta_height" [fv "cur"]))
                (fcallNbe "tlean_nbe_delta_step" [fv "cur", fsp, fdec (fv "rem")])
                (fv "cur")))))
    , fbind "changed" (fand (flt (fc 0) (fv "nextV")) (fnot (feqv (fv "nextV") (fv "cur"))))
    , fbind "rem1" (fdec (fv "rem"))
    , fand (fv "changed") (flt (fc 0) (fv "rem1")) ]
  fnNbe "tlean_nbe_whnf" ["vid", "fsp", "fuel"]
    (fbranch (fnot vid) (fc 0)
      (fbranch (fnot fuel) (nbeSetBail 2)
        (fseq
          [ fbind "wstps" (finc (nbeRead NBE_STEPS))
          , nbeWrite NBE_STEPS (fv "wstps")
          , fbranch (flt (fc NBE_MAX_STEPS) (fv "wstps"))
              (nbeSetBail 1)
              (floop "wh" ["go", "cur", "rem"] [fc 1, vid, fuel]
                [step, fv "nextV", fv "rem1"] 1) ])))

/-! ### 7. Definitional Equality (`tlean_nbe_eq`) -/

/-- Structure eta check: when `ctorApp` is `vApp(vConst(ctor), args)` for a non-Prop eta
    structure `owner` (`OFF_C_STRUCT[owner] == 1`, `OFF_C_ISPROP[owner] == 0`,
    `OFF_C_CTORS[owner] == ctor`, `arity == np + nf`) and `other` is a non-constructor value,
    compare each field `args[np + i]` against `vProj(owner, i, other)`. -/
private def nbeStructEtaEqFn : MLIRFunc :=
  let ctorApp := fv "ctorApp"
  let other := fv "other"
  let fsp := fv "fsp"
  let fuel := fv "fuel"
  let fieldStep := fseq
    [ fbind "pv" (fcallNbeOnly "tlean_nbe_intern"
        [fc FVAL_TAG_PROJ, fv "owner", fior (fshl (fv "si") (fc 32)) other, fc 0, fc 0])
    , fbind "fok"
        (fbranch (fv "pv")
          (fcallNbe "tlean_nbe_eq" [valSlot ctorApp (fadd (fv "np") (fv "si")), fv "pv", fsp, fdec fuel])
          (fc 0))
    , fbind "si1" (finc (fv "si"))
    , fand (fv "fok") (flt (fv "si1") (fv "nf")) ]
  fnNbe "tlean_nbe_struct_eta_eq" ["ctorApp", "other", "fsp", "fuel"]
    (fbranch (flt (fc 0) fuel)
      (fseq
        [ fbind "catg" (valTag ctorApp)
        , fbind "isAppCtor"
            (fbranch (fis (fv "catg") FVAL_TAG_APP)
              (fis (valTag (valW2 ctorApp)) FVAL_TAG_CONST)
              (fc 0))
        , fbind "isBareCtor" (fis (fv "catg") FVAL_TAG_CONST)
        , fbranch (fany [fv "isAppCtor", fv "isBareCtor"])
            (fseq
              [ fbind "ctor" (fbranch (fv "isAppCtor") (valW2 (valW2 ctorApp)) (valW2 ctorApp))
              , fbind "cArity" (fbranch (fv "isAppCtor") (valArity ctorApp) (fc 0))
              , fbind "owner" (stGetArr OFF_CTOR_OWNER (fv "ctor"))
              , fbranch
                  (fall
                    [ fis (stGetArr OFF_C_DEF (fv "ctor")) 4
                    , flt (fc 0) (fv "owner")
                    , fis (stGetArr OFF_C_STRUCT (fv "owner")) 1
                    , fnot (stGetArr OFF_C_ISPROP (fv "owner"))
                    , feqv (stGetArr OFF_C_CTORS (fv "owner")) (fv "ctor") ])
                  (fseq
                    [ fbind "np" (stGetArr OFF_C_IND_NP (fv "owner"))
                    , fbind "nf" (fcallSt "tlean_k_pool_len" [stGetArr OFF_C_SFIELDS (fv "owner")])
                    , fbranch (feqv (fv "cArity") (fadd (fv "np") (fv "nf")))
                        (fseq
                          [ fbind "ot" (valTag other)
                          , fbind "otOk"
                              (fbranch (fany [fis (fv "ot") FVAL_TAG_LOCAL, fis (fv "ot") FVAL_TAG_PROJ])
                                (fc 1)
                                (fbranch (fis (fv "ot") FVAL_TAG_CONST)
                                  (fnot (fis (stGetArr OFF_C_DEF (valW2 other)) 4))
                                  (fbranch (fis (fv "ot") FVAL_TAG_APP)
                                    (fbranch (fis (valTag (valW2 other)) FVAL_TAG_CONST)
                                      (fnot (fis (stGetArr OFF_C_DEF (valW2 (valW2 other))) 4))
                                      (fc 1))
                                    (fc 0))))
                          , fbranch (fv "otOk")
                              (fbranch (fnot (fv "nf"))
                                (fc 1)
                                (floop "seta" ["sgo", "si", "sok"] [fc 1, fc 0, fc 1]
                                  [fieldStep, fv "si1", fv "fok"] 2))
                              (fc 0) ])
                        (fc 0) ])
                  (fc 0) ])
            (fc 0) ])
      (fc 0))

/-- Perform one cheap non-delta reduction step (Proj, Rec, Quot, Nat prim, or vApp(vProj/vApp))
    BEFORE height-guided delta unfolding in `tlean_nbe_eq`, preventing delta-before-rec blowups.
    Returns `0` if no non-delta step applies, `1` if `erasedElimGuard` tripped, or even `ValId >= 2`. -/
private def nbeNonDeltaStepFn : MLIRFunc :=
  let vid := fv "vid"
  let fsp := fv "fsp"
  let fuel := fv "fuel"
  let copyArgs := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fv "nsp0") (fv "nai")) (valSlot vid (fv "nai"))
    , fbind "nai1" (finc (fv "nai"))
    , flt (fv "nai1") (fv "nnArgs") ]
  fnNbe "tlean_nbe_nondelta_step" ["vid", "fsp", "fuel"]
    (fbranch (fany [fnot vid, fnot fuel]) (fc 0)
      (fseq
        [ fbind "ntg" (valTag vid)
        , fbranch (fis (fv "ntg") FVAL_TAG_PROJ)
            (fseq
              [ fbind "nind" (valW2 vid)
              , fbind "nb" (valW3 vid)
              , fbind "npidx" (fshr (fv "nb") (fc 32))
              , fbind "nsv" (fand (fv "nb") (fc NBE_U32_MASK))
              , fbind "nsw" (fcallNbe "tlean_nbe_whnf" [fv "nsv", fsp, fdec fuel])
              , fbranch (fnot (fv "nsw")) (fc 0)
                  (fbranch (feqv (fv "nsw") (nbeRead NBE_ERASED_VID))
                    (fc 1)
                    (fseq
                      [ fbind "nctor" (stGetArr OFF_C_CTORS (fv "nind"))
                      , fbind "nfpos" (fadd (stGetArr OFF_C_IND_NP (fv "nind")) (fv "npidx"))
                      , fbranch (fis (valTag (fv "nsw")) FVAL_TAG_APP)
                          (fbranch (fis (valTag (valW2 (fv "nsw"))) FVAL_TAG_CONST)
                            (fbranch (fand (feqv (valW2 (valW2 (fv "nsw"))) (fv "nctor"))
                                           (flt (fv "nfpos") (valArity (fv "nsw"))))
                              (valSlot (fv "nsw") (fv "nfpos"))
                              (fc 0))
                            (fc 0))
                          (fc 0) ])) ])
            (fbranch (fis (fv "ntg") FVAL_TAG_APP)
              (fseq
                [ fbind "nhd" (valW2 vid)
                , fbranch (fis (valTag (fv "nhd")) FVAL_TAG_CONST)
                    (fseq
                      [ fbind "ncid" (valW2 (fv "nhd"))
                      , fbind "ndef" (stGetArr OFF_C_DEF (fv "ncid"))
                      , fbranch (fis (fv "ndef") 5)
                          (fcallNbe "tlean_nbe_rec_step" [vid, fsp, fdec fuel])
                          (fseq
                            [ fbind "nql" (stRead K_QUOT_LIFT_CID)
                            , fbind "nqi" (stRead K_QUOT_IND_CID)
                            , fbranch (fany [fand (flt (fc 0) (fv "nql")) (feqv (fv "ncid") (fv "nql")),
                                             fand (flt (fc 0) (fv "nqi")) (feqv (fv "ncid") (fv "nqi"))])
                                (fcallNbe "tlean_nbe_quot_step" [vid, fsp, fdec fuel])
                                (fcallNbe "tlean_nbe_nat_step" [vid, fsp, fdec fuel]) ]) ])
                    (fbranch (fany [fis (valTag (fv "nhd")) FVAL_TAG_PROJ, fis (valTag (fv "nhd")) FVAL_TAG_APP])
                      (fseq
                        [ fbind "nhw" (fcallNbe "tlean_nbe_whnf" [fv "nhd", fsp, fdec fuel])
                        , fbranch (fany [fnot (fv "nhw"), feqv (fv "nhw") (fv "nhd")])
                            (fc 0)
                            (fseq
                              [ fbind "nnArgs" (valArity vid)
                              , fbind "nsp0" (nbeRead NBE_SCRATCH_SP)
                              , fbranch (flt (fadd (fv "nsp0") (fv "nnArgs")) (fc NBE_SCRATCH_CAP))
                                  (fseq
                                    [ nbeWrite NBE_SCRATCH_SP (fadd (fv "nsp0") (fv "nnArgs"))
                                    , fbranch (flt (fc 0) (fv "nnArgs"))
                                        (floop "ndcp" ["ndgo", "nai"] [fc 1, fc 0] [copyArgs, fv "nai1"] 0)
                                        (fc 0)
                                    , fbind "nappR" (fcallNbe "tlean_nbe_apply"
                                        [fv "nhw", fv "nsp0", fv "nnArgs", fsp, fdec fuel])
                                    , nbeWrite NBE_SCRATCH_SP (fv "nsp0")
                                    , fv "nappR" ])
                                  (fc 0) ]) ])
                      (fc 0)) ])
              (fc 0)) ]))

private def nbeEqCoreFn : MLIRFunc :=
  let v1 := fv "v1"
  let v2 := fv "v2"
  let fsp := fv "fsp"
  let fuel := fv "fuel"
  let allowPI := fv "allowPI"
  let checkAppArgs := fun (useWh : Bool) (x1 : FX) (x2 : FX) =>
    let va1 := if useWh then "wa1" else "fa1"
    let va2 := if useWh then "wa2" else "fa2"
    let var := if useWh then "war" else "far"
    let vpm := if useWh then "wpm" else "fpm"
    let vai := if useWh then "wai" else "fai"
    let vai1 := if useWh then "wai1" else "fai1"
    let vsk := if useWh then "wsk" else "fsk"
    let vok := if useWh then "wok1" else "fok1"
    let lbl := if useWh then "weqa" else "feqa"
    let lgo := if useWh then "wgo" else "fgo"
    let lok := if useWh then "wok" else "fok"
    let step := fseq
      [ fbind vsk (fand (flt (fv vai) (fc 56)) (flt (fc 0) (fand (fv vpm) (fshl (fc 1) (fv vai)))))
      , fbind vok (fbranch (fv vsk) (fc 1)
          (fcallNbe "tlean_nbe_eq" [valSlot (fv va1) (fv vai), valSlot (fv va2) (fv vai), fsp, fdec fuel]))
      , fbind vai1 (finc (fv vai))
      , fand (fv vok) (flt (fv vai1) (fv var)) ]
    fseq
      [ fbind va1 x1
      , fbind va2 x2
      , fbind var (valArity (fv va1))
      , fbind vpm
          (fbranch (fis (valTag (valW2 (fv va1))) FVAL_TAG_CONST)
            (fcallNbe "tlean_nbe_get_pmask" [valW2 (valW2 (fv va1)), fsp])
            (fc 0))
      , fbranch (feqv (fv var) (valArity (fv va2)))
          (fbranch (flt (fc 0) (fv var))
            (floop lbl [lgo, vai, lok] [fc 1, fc 0, fc 1]
              [step, fv vai1, fv vok] 2)
            (fc 1))
          (fc 0) ]
  let eqUncached := fseq
    -- Early O(1) proof irrelevance BEFORE any unfolding / reduction (slashes eq + steps!)
    [ fbind "earlyPI"
        (fbranch allowPI
          (fbranch (fcallNbe "tlean_nbe_val_is_proof" [v1, fsp])
            (fcallNbe "tlean_nbe_val_is_proof" [v2, fsp])
            (fc 0))
          (fc 0))
    , fbranch (fv "earlyPI")
        (fc 1)
        (fseq
          [ fbind "t1" (valTag v1)
          , fbind "t2" (valTag v2)
          -- Fast structural congruence on identical-head (or semantically equal poly-const head) vApp before delta unfolding
          , fbind "fastHeadEq"
              (fbranch (fall [fis (fv "t1") FVAL_TAG_APP, fis (fv "t2") FVAL_TAG_APP, feqv (valArity v1) (valArity v2)])
                (fbranch (feqv (valW2 v1) (valW2 v2))
                  (fc 1)
                  (fseq
                    [ fbind "fh1" (valW2 v1)
                    , fbind "fh2" (valW2 v2)
                    , fbranch (fand (fis (valTag (fv "fh1")) FVAL_TAG_CONST) (fis (valTag (fv "fh2")) FVAL_TAG_CONST))
                        (fbranch (fand (feqv (valW2 (fv "fh1")) (valW2 (fv "fh2")))
                                       (feqv (valArity (fv "fh1")) (valArity (fv "fh2"))))
                          (fseq
                            [ fbind "flAr" (valArity (fv "fh1"))
                            , fbranch (flt (fc 0) (fv "flAr"))
                                (floop "fleq" ["flgo", "fli", "flok"] [fc 1, fc 0, fc 1]
                                  [ fseq
                                      [ fbind "flSame" (fcallNbeOnly "tlean_nbe_lvl_eq"
                                          [valSlot (fv "fh1") (fv "fli"), valSlot (fv "fh2") (fv "fli"), fc 16])
                                      , fbind "fli1" (finc (fv "fli"))
                                      , fand (fv "flSame") (flt (fv "fli1") (fv "flAr")) ]
                                  , fv "fli1", fv "flSame" ] 2)
                                (fc 1) ])
                          (fc 0))
                        (fc 0) ]))
                (fc 0))
          , fbind "fastCong"
              (fbranch (fv "fastHeadEq")
                (checkAppArgs false v1 v2)
                (fc 0))
    , fbranch (fv "fastCong")
        (fc 1)
        (fseq
          -- Reduce cheap non-delta steps (Proj/Rec/Quot/Nat/vApp(vProj)) BEFORE height-guided delta unfolding
          [ fbind "nd1" (fbranch (fany [fis (fv "t1") FVAL_TAG_PROJ, fis (fv "t1") FVAL_TAG_APP])
              (fcallNbe "tlean_nbe_nondelta_step" [v1, fsp, fdec fuel]) (fc 0))
          , fbranch (fis (fv "nd1") 1) (fc 0)
              (fbranch (flt (fc 1) (fv "nd1"))
                (fcallNbe "tlean_nbe_eq_core" [fv "nd1", v2, fsp, fdec fuel, allowPI])
                (fseq
                  [ fbind "nd2" (fbranch (fany [fis (fv "t2") FVAL_TAG_PROJ, fis (fv "t2") FVAL_TAG_APP])
                      (fcallNbe "tlean_nbe_nondelta_step" [v2, fsp, fdec fuel]) (fc 0))
                  , fbranch (fis (fv "nd2") 1) (fc 0)
                      (fbranch (flt (fc 1) (fv "nd2"))
                        (fcallNbe "tlean_nbe_eq_core" [v1, fv "nd2", fsp, fdec fuel, allowPI])
                        (fseq
                          [ fbind "h1" (fcallNbe "tlean_nbe_delta_height" [v1])
                          , fbind "h2" (fcallNbe "tlean_nbe_delta_height" [v2])
          -- Height-guided delta unfolding (try O(1) Nat prim before unfolding Nat.add/sub/mul/beq/ble)
          , fbranch (fand (flt (fc 1) (fv "h1")) (fnot (flt (fv "h1") (fv "h2"))))
              (fseq
                [ fbind "n1" (fbranch (fis (fv "t1") FVAL_TAG_APP)
                    (fcallNbe "tlean_nbe_nat_step" [v1, fsp, fdec fuel]) (fc 0))
                , fbind "u1" (fbranch (fv "n1") (fv "n1")
                    (fcallNbe "tlean_nbe_delta_step" [v1, fsp, fdec fuel]))
                , fbranch (fv "u1") (fcallNbe "tlean_nbe_eq_core" [fv "u1", v2, fsp, fdec fuel, allowPI]) (fc 0) ])
              (fbranch (flt (fc 1) (fv "h2"))
                (fseq
                  [ fbind "n2" (fbranch (fis (fv "t2") FVAL_TAG_APP)
                      (fcallNbe "tlean_nbe_nat_step" [v2, fsp, fdec fuel]) (fc 0))
                  , fbind "u2" (fbranch (fv "n2") (fv "n2")
                      (fcallNbe "tlean_nbe_delta_step" [v2, fsp, fdec fuel]))
                  , fbranch (fv "u2") (fcallNbe "tlean_nbe_eq_core" [v1, fv "u2", fsp, fdec fuel, allowPI]) (fc 0) ])
                -- Both are in WHNF (or stuck proj / rec / nat prim)
                (fseq
                  [ fbind "w1" (fbranch (fany [fis (fv "t1") FVAL_TAG_PROJ, fis (fv "t1") FVAL_TAG_APP])
                      (fcallNbe "tlean_nbe_whnf" [v1, fsp, fdec fuel]) v1)
                  , fbind "w2" (fbranch (fany [fis (fv "t2") FVAL_TAG_PROJ, fis (fv "t2") FVAL_TAG_APP])
                      (fcallNbe "tlean_nbe_whnf" [v2, fsp, fdec fuel]) v2)
                  , fbranch (fany [fnot (fv "w1"), fnot (fv "w2")]) (fc 0)
                      (fbranch (feqv (fv "w1") (fv "w2")) (fc 1)
                        (fseq
                          [ fbind "wt1" (valTag (fv "w1"))
                          , fbind "wt2" (valTag (fv "w2"))
                          -- vSort (semantic universe level equality)
                          , fbind "structEq"
                              (fbranch (fand (fis (fv "wt1") FVAL_TAG_SORT) (fis (fv "wt2") FVAL_TAG_SORT))
                                (fcallNbeOnly "tlean_nbe_lvl_eq" [valW2 (fv "w1"), valW2 (fv "w2"), fc 16])
                                -- vConst (same cid + semantic level-list equality)
                                (fbranch (fand (fis (fv "wt1") FVAL_TAG_CONST) (fis (fv "wt2") FVAL_TAG_CONST))
                                  (fbranch (fand (feqv (valW2 (fv "w1")) (valW2 (fv "w2")))
                                                 (feqv (valArity (fv "w1")) (valArity (fv "w2"))))
                                    (fseq
                                      [ fbind "clAr" (valArity (fv "w1"))
                                      , fbranch (flt (fc 0) (fv "clAr"))
                                          (floop "cleq" ["clgo", "cli", "clok"] [fc 1, fc 0, fc 1]
                                            [ fseq
                                                [ fbind "clSame" (fcallNbeOnly "tlean_nbe_lvl_eq"
                                                    [valSlot (fv "w1") (fv "cli"), valSlot (fv "w2") (fv "cli"), fc 16])
                                                , fbind "cli1" (finc (fv "cli"))
                                                , fand (fv "clSame") (flt (fv "cli1") (fv "clAr")) ]
                                            , fv "cli1", fv "clSame" ] 2)
                                          (fc 1) ])
                                    (fc 0))
                                  -- vApp (compare heads with allowPI = 0 so un-typed heads never falsely match)
                                  (fbranch (fand (fis (fv "wt1") FVAL_TAG_APP) (fis (fv "wt2") FVAL_TAG_APP))
                                  (fbranch (fcallNbe "tlean_nbe_eq_core" [valW2 (fv "w1"), valW2 (fv "w2"), fsp, fdec fuel, fc 0])
                                    (checkAppArgs true (fv "w1") (fv "w2"))
                                    (fc 0))
                                  -- vPi / vPil
                                  (fbranch (fand (fany [fis (fv "wt1") FVAL_TAG_PI, fis (fv "wt1") FVAL_TAG_PIL])
                                                 (fany [fis (fv "wt2") FVAL_TAG_PI, fis (fv "wt2") FVAL_TAG_PIL]))
                                    (fseq
                                      [ fbind "d1" (fbranch (fis (fv "wt1") FVAL_TAG_PIL) (valW2 (fv "w1")) (cloDom (fv "w1")))
                                      , fbind "d2" (fbranch (fis (fv "wt2") FVAL_TAG_PIL) (valW2 (fv "w2")) (cloDom (fv "w2")))
                                      , fbranch (fand (flt fsp (fc NBE_FRAME_CAP))
                                                  (fcallNbe "tlean_nbe_eq" [fv "d1", fv "d2", fsp, fdec fuel]))
                                          (fseq
                                            [ fbind "loc" (fcallNbeOnly "tlean_nbe_mk_local" [fv "d1", fsp])
                                            , pStoreU32 NBE_P_DOMS fsp (fv "d1")
                                            , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                                            , fbind "c1" (fcallNbe "tlean_nbe_apply_pi" [fv "w1", fv "loc", finc fsp, fdec fuel])
                                            , fbind "c2" (fcallNbe "tlean_nbe_apply_pi" [fv "w2", fv "loc", finc fsp, fdec fuel])
                                            , fbranch (fall [flt (fc 0) (fv "c1"), flt (fc 0) (fv "c2")])
                                                (fcallNbe "tlean_nbe_eq" [fv "c1", fv "c2", finc fsp, fdec fuel])
                                                (fc 0) ])
                                          (fc 0) ])
                                    -- vLam vs vLam / eta (use non-Prop domain Type0 so val_is_proof is never confused)
                                    (fbranch (fany [fis (fv "wt1") FVAL_TAG_LAM, fis (fv "wt2") FVAL_TAG_LAM])
                                      (fbranch (flt fsp (fc NBE_FRAME_CAP))
                                        (fseq
                                          [ fbind "pvid" (nbeRead NBE_TYPE0_VID)
                                          , fbind "loc" (fcallNbeOnly "tlean_nbe_mk_local" [fv "pvid", fsp])
                                          , pStoreU32 NBE_P_DOMS fsp (fv "pvid")
                                          , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                                          , fbind "sp0" (nbeRead NBE_SCRATCH_SP)
                                          , fbranch (flt (fv "sp0") (fc NBE_SCRATCH_CAP))
                                              (fseq
                                                [ nbeWrite NBE_SCRATCH_SP (finc (fv "sp0"))
                                                , pStoreU32 NBE_P_SCRATCH (fv "sp0") (fv "loc")
                                                , fbind "r1" (fcallNbe "tlean_nbe_apply" [fv "w1", fv "sp0", fc 1, finc fsp, fdec fuel])
                                                , fbind "r2" (fcallNbe "tlean_nbe_apply" [fv "w2", fv "sp0", fc 1, finc fsp, fdec fuel])
                                                , nbeWrite NBE_SCRATCH_SP (fv "sp0")
                                                , fbranch (fall [flt (fc 0) (fv "r1"), flt (fc 0) (fv "r2")])
                                                    (fcallNbe "tlean_nbe_eq" [fv "r1", fv "r2", finc fsp, fdec fuel])
                                                    (fc 0) ])
                                              (fc 0) ])
                                        (fc 0))
                                      -- vProj
                                      (fbranch (fand (fis (fv "wt1") FVAL_TAG_PROJ) (fis (fv "wt2") FVAL_TAG_PROJ))
                                        (fbranch (fall [feqv (valW2 (fv "w1")) (valW2 (fv "w2")),
                                                        feqv (fshr (valW3 (fv "w1")) (fc 32)) (fshr (valW3 (fv "w2")) (fc 32))])
                                          (fcallNbe "tlean_nbe_eq"
                                            [fand (valW3 (fv "w1")) (fc NBE_U32_MASK),
                                             fand (valW3 (fv "w2")) (fc NBE_U32_MASK), fsp, fdec fuel])
                                          (fc 0))
                                        -- vLitNat vs Nat.zero / Nat.succ
                                        (fbranch (fis (fv "wt1") FVAL_TAG_LIT_NAT)
                                          (fbranch (fnot (valW2 (fv "w1")))
                                            (fbranch (fis (fv "wt2") FVAL_TAG_CONST) (feqv (valW2 (fv "w2")) (stRead K_NAT_ZERO_CID)) (fc 0))
                                            (fbranch (fand (fis (fv "wt2") FVAL_TAG_APP) (feqv (valArity (fv "w2")) (fc 1)))
                                              (fbranch (fis (valTag (valW2 (fv "w2"))) FVAL_TAG_CONST)
                                                (fbranch (feqv (valW2 (valW2 (fv "w2"))) (stRead K_NAT_SUCC_CID))
                                                  (fseq
                                                    [ fbind "p1" (fcallNbeOnly "tlean_nbe_intern"
                                                        [fc FVAL_TAG_LIT_NAT, fdec (valW2 (fv "w1")), fc 0, fc 0, fc 0])
                                                    , fcallNbe "tlean_nbe_eq" [fv "p1", valSlot (fv "w2") (fc 0), fsp, fdec fuel] ])
                                                  (fc 0))
                                                (fc 0))
                                              (fc 0)))
                                          (fbranch (fis (fv "wt2") FVAL_TAG_LIT_NAT)
                                            (fbranch (fnot (valW2 (fv "w2")))
                                              (fbranch (fis (fv "wt1") FVAL_TAG_CONST) (feqv (valW2 (fv "w1")) (stRead K_NAT_ZERO_CID)) (fc 0))
                                              (fbranch (fand (fis (fv "wt1") FVAL_TAG_APP) (feqv (valArity (fv "w1")) (fc 1)))
                                                (fbranch (fis (valTag (valW2 (fv "w1"))) FVAL_TAG_CONST)
                                                  (fbranch (feqv (valW2 (valW2 (fv "w1"))) (stRead K_NAT_SUCC_CID))
                                                    (fseq
                                                      [ fbind "p2" (fcallNbeOnly "tlean_nbe_intern"
                                                          [fc FVAL_TAG_LIT_NAT, fdec (valW2 (fv "w2")), fc 0, fc 0, fc 0])
                                                      , fcallNbe "tlean_nbe_eq" [valSlot (fv "w1") (fc 0), fv "p2", fsp, fdec fuel] ])
                                                    (fc 0))
                                                  (fc 0))
                                                (fc 0)))
                                            (fbranch (fand (fis (fv "wt1") FVAL_TAG_LIT_STR) (fis (fv "wt2") FVAL_TAG_LIT_STR))
                                              (feqv (eA (valW2 (fv "w1"))) (eA (valW2 (fv "w2"))))
                                              (fc 0))))))))))
                          -- Structure eta + O(1) proof irrelevance fallback
                          , fbranch (fv "structEq")
                              (fc 1)
                              (fbranch (fcallNbe "tlean_nbe_struct_eta_eq" [fv "w1", fv "w2", fsp, fdec fuel])
                                (fc 1)
                                (fbranch (fcallNbe "tlean_nbe_struct_eta_eq" [fv "w2", fv "w1", fsp, fdec fuel])
                                  (fc 1)
                                  (fbranch allowPI
                                    (fbranch (fcallNbe "tlean_nbe_val_is_proof" [fv "w1", fsp])
                                      (fcallNbe "tlean_nbe_val_is_proof" [fv "w2", fsp])
                                      (fc 0))
                                    (fc 0)))) ])) ])) ])) ])) ]) ]) ]
  fnNbe "tlean_nbe_eq_core" ["v1", "v2", "fsp", "fuel", "allowPI"]
    (fbranch (fany [fnot v1, fnot v2]) (fc 0)
      (fbranch (feqv v1 v2) (fc 1)
        (fbranch (fnot fuel) (nbeSetBail 2)
          (fseq
            [ fbind "estps" (finc (nbeRead NBE_STEPS))
            , nbeWrite NBE_STEPS (fv "estps")
            , fbranch (flt (fc NBE_MAX_STEPS) (fv "estps"))
                (nbeSetBail 1)
                (fbranch allowPI
                  (fseq
                    [ fbind "c" (fcallNbeOnly "tlean_nbe_eqs_get" [v1, v2])
                    , fbranch (flt (fv "c") (fc 2))
                        (fv "c")
                        (fseq
                          [ fbind "res" eqUncached
                          , fcallNbeOnly "tlean_nbe_eqs_put" [v1, v2, fv "res"] ]) ])
                  eqUncached) ]))))

private def nbeEqFn : MLIRFunc :=
  fnNbe "tlean_nbe_eq" ["v1", "v2", "fsp", "fuel"]
    (fcallNbe "tlean_nbe_eq_core" [fv "v1", fv "v2", fv "fsp", fv "fuel", fc 1])

/-! ### 8. Bidirectional Type Checking (`infer`, `check`, `check_def`) -/

/-- Return `1` iff value `v` is provably a `Prop` type (local in `Prop`, `Prop` inductive,
    or `vPi` whose codomain is `Prop`, e.g. `Iff.mp` / `Iff.mpr`). -/
private def nbeIsPropValFn : MLIRFunc :=
  let v := fv "v"
  let depth := fv "depth"
  let fuel := fv "fuel"
  fnNbe "tlean_nbe_is_prop_val" ["v", "depth", "fuel"]
    (fbranch (fany [fnot v, fnot fuel]) (fc 0)
      (fseq
        [ fbind "vw" (fcallNbe "tlean_nbe_whnf" [v, depth, fdec fuel])
        , fbranch (fnot (fv "vw")) (fc 0)
            (fseq
              [ fbind "vt" (valTag (fv "vw"))
              , fbranch (fis (fv "vt") FVAL_TAG_LOCAL)
                  (feqv (valW3 (fv "vw")) (nbeRead NBE_PROP_VID))
                  (fbranch (fis (fv "vt") FVAL_TAG_CONST)
                    (fall [stGetArr OFF_C_ISPROP (valW2 (fv "vw")), fnot (stGetArr OFF_C_IND_NP (valW2 (fv "vw")))])
                    (fbranch (fis (fv "vt") FVAL_TAG_APP)
                      (fbranch (fis (valTag (valW2 (fv "vw"))) FVAL_TAG_CONST)
                        (fall [fis (stGetArr OFF_C_DEF (valW2 (valW2 (fv "vw")))) 3,
                               stGetArr OFF_C_ISPROP (valW2 (valW2 (fv "vw"))),
                               feqv (valArity (fv "vw")) (stGetArr OFF_C_IND_NP (valW2 (valW2 (fv "vw"))))])
                        (fc 0))
                      (fbranch (fand (fany [fis (fv "vt") FVAL_TAG_PI, fis (fv "vt") FVAL_TAG_PIL]) (flt depth (fc NBE_FRAME_CAP)))
                        (fseq
                          [ fbind "pdom" (fbranch (fis (fv "vt") FVAL_TAG_PIL) (valW2 (fv "vw")) (cloDom (fv "vw")))
                          , fbind "ploc" (fcallNbeOnly "tlean_nbe_mk_local" [fv "pdom", depth])
                          , pStoreU32 NBE_P_DOMS depth (fv "pdom")
                          , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                          , fbind "pcod" (fcallNbe "tlean_nbe_apply_pi" [fv "vw", fv "ploc", finc depth, fdec fuel])
                          , fcallNbe "tlean_nbe_is_prop_val" [fv "pcod", finc depth, fdec fuel] ])
                        (fc 0)))) ]) ]))

/-- Infer the type of a structure projection `Proj(ind, pidx, s)` under active frame. -/
private def nbeInferProjFn : MLIRFunc :=
  let ind := fv "ind"
  let pidx := fv "pidx"
  let sExpr := fv "sExpr"
  let depth := fv "depth"
  let fuel := fv "fuel"
  let copyLv := fseq
    [ pStoreU32 NBE_P_SCRATCH (fadd (fv "sp0") (fv "li")) (valSlot (fv "hConst") (fv "li"))
    , fbind "li1" (finc (fv "li"))
    , flt (fv "li1") (fv "nLv") ]
  let stepParam := fseq
    [ fbind "cw" (fcallNbe "tlean_nbe_whnf" [fv "cty", depth, fdec fuel])
    , fbind "nextTy"
        (fbranch (fbranch (flt (fc 0) (fv "cw")) (fis (valTag (fv "cw")) FVAL_TAG_PI) (fc 0))
          (fcallNbe "tlean_nbe_apply_pi" [fv "cw", valSlot (fv "sTy") (fv "pi"), depth, fdec fuel])
          (fc 0))
    , fbind "pi1" (finc (fv "pi"))
    , fand (flt (fc 0) (fv "nextTy")) (flt (fv "pi1") (fv "np")) ]
  let stepField := fseq
    [ fbind "fw" (fcallNbe "tlean_nbe_whnf" [fv "fty", depth, fdec fuel])
    , fbind "nextFTy"
        (fbranch (fbranch (flt (fc 0) (fv "fw")) (fis (valTag (fv "fw")) FVAL_TAG_PI) (fc 0))
          (fseq
            [ fbind "pb" (cloBody (fv "fw"))
            , fbind "nonDep" (fnot (fand (eInfo (fv "pb")) (fc (1 + NBE_INFO_OVER))))
            , fbranch (fv "nonDep")
                (fcallNbe "tlean_nbe_apply_pi" [fv "fw", nbeRead NBE_ERASED_VID, depth, fdec fuel])
                (fseq
                  [ fbind "sv" (fcallNbe "tlean_nbe_eval" [sExpr, fc 0, fc 0, fc 0, fc 0, fc 0, depth, fdec fuel])
                  , fbranch (fv "sv")
                      (fseq
                        [ fbind "pv" (fcallNbeOnly "tlean_nbe_intern"
                            [fc FVAL_TAG_PROJ, ind, fior (fshl (fv "fi") (fc 32)) (fv "sv"), fc 0, fc 0])
                        , fbranch (fv "pv")
                            (fcallNbe "tlean_nbe_apply_pi" [fv "fw", fv "pv", depth, fdec fuel])
                            (fc 0) ])
                      (fc 0) ]) ])
          (fc 0))
    , fbind "fi1" (finc (fv "fi"))
    , fand (flt (fc 0) (fv "nextFTy")) (flt (fv "fi1") pidx) ]
  fnNbe "tlean_nbe_infer_proj" ["ind", "pidx", "sExpr", "depth", "fuel"]
    (fbranch (fall [stGetArr OFF_C_STRUCT ind,
                    flt pidx (fcallSt "tlean_k_pool_len" [stGetArr OFF_C_SFIELDS ind]), flt (fc 0) fuel])
      (fseq
        [ fbind "isPropStruct" (stGetArr OFF_C_ISPROP ind)
        , fbind "rawTy" (fcallNbe "tlean_nbe_infer" [sExpr, depth, fdec fuel])
        , fbind "sTy" (fbranch (fv "rawTy") (fcallNbe "tlean_nbe_whnf" [fv "rawTy", depth, fdec fuel]) (fc 0))
        , fbranch (fnot (fv "sTy")) (fc 0)
            (fseq
              [ fbind "np" (stGetArr OFF_C_IND_NP ind)
              , fbind "stg" (valTag (fv "sTy"))
              , fbind "hConst"
                  (fbranch (fand (fnot (fv "np")) (fis (fv "stg") FVAL_TAG_CONST))
                    (fv "sTy")
                    (fbranch (fall [flt (fc 0) (fv "np"), fis (fv "stg") FVAL_TAG_APP,
                                    feqv (valArity (fv "sTy")) (fv "np")])
                      (fbranch (fis (valTag (valW2 (fv "sTy"))) FVAL_TAG_CONST)
                        (valW2 (fv "sTy"))
                        (fc 0))
                      (fc 0)))
              , fbranch (fbranch (flt (fc 0) (fv "hConst")) (feqv (valW2 (fv "hConst")) ind) (fc 0))
                  (fseq
                    [ fbind "ctor" (stGetArr OFF_C_CTORS ind)
                    , fbind "nLv" (valArity (fv "hConst"))
                    , fbind "lvVid"
                        (fbranch (fnot (fv "nLv")) (fc 0)
                          (fseq
                            [ fbind "sp0" (nbeRead NBE_SCRATCH_SP)
                            , fbranch (flt (fadd (fv "sp0") (fv "nLv")) (fc NBE_SCRATCH_CAP))
                                (fseq
                                  [ nbeWrite NBE_SCRATCH_SP (fadd (fv "sp0") (fv "nLv"))
                                  , floop "pclv" ["go", "li"] [fc 1, fc 0] [copyLv, fv "li1"] 0
                                  , fbind "lvRes" (fcallNbeOnly "tlean_nbe_intern"
                                      [fc FVAL_TAG_LVLLIST, fc 0, fc 0, fv "sp0", fv "nLv"])
                                  , nbeWrite NBE_SCRATCH_SP (fv "sp0")
                                  , fv "lvRes" ])
                                (fc 0) ]))
                    , fbind "lvReady" (fany [fnot (fv "nLv"), flt (fc 0) (fv "lvVid")])
                    , fbind "ctorTy"
                        (fbranch (fv "lvReady")
                          (fcallNbe "tlean_nbe_eval"
                            [stGetArr OFF_C_TY (fv "ctor"),
                             fbranch (fv "nLv") (stGetArr OFF_C_UPARAMS (fv "ctor")) (fc 0),
                             fv "lvVid", fc 0, fc 0, fc 0, fc 0, fdec fuel])
                          (fc 0))
                    , fbind "afterP"
                        (fbranch (fv "ctorTy")
                          (floop "ppar" ["go", "pi", "cty"] [flt (fc 0) (fv "np"), fc 0, fv "ctorTy"]
                            [stepParam, fv "pi1", fv "nextTy"] 2)
                          (fc 0))
                    , fbind "atField"
                        (fbranch (fv "afterP")
                          (floop "pfld" ["go", "fi", "fty"] [flt (fc 0) pidx, fc 0, fv "afterP"]
                            [stepField, fv "fi1", fv "nextFTy"] 2)
                          (fc 0))
                    , fbind "finW" (fbranch (fv "atField") (fcallNbe "tlean_nbe_whnf" [fv "atField", depth, fdec fuel]) (fc 0))
                    , fbranch (fbranch (flt (fc 0) (fv "finW")) (fis (valTag (fv "finW")) FVAL_TAG_PI) (fc 0))
                        (fseq
                          [ fbind "fldDom" (cloDom (fv "finW"))
                          , fbranch (fnot (fv "isPropStruct"))
                              (fv "fldDom")
                              -- For Prop structures (And, Iff, etc.), allow projection when field type is Prop
                              (fbranch (fcallNbe "tlean_nbe_is_prop_val" [fv "fldDom", depth, fc 16])
                                (fv "fldDom")
                                (fc 0)) ])
                        (fc 0) ])
                  (fc 0) ]) ])
      (fc 0))

private def nbeInferCoreFn : MLIRFunc :=
  let eid := fv "eid"
  let depth := fv "depth"
  let fuel := fv "fuel"
  let peelStep := fseq
    [ fbind "paId" (eB (fv "hd"))
    , fbind "ok1" (flt (fadd (fv "sp0") (fv "cnt")) (fc NBE_SCRATCH_CAP))
    , fbranch (fv "ok1")
        (pStoreU32 NBE_P_SCRATCH (fadd (fv "sp0") (fv "cnt")) (fv "paId"))
        (fc 0)
    , fbind "hd1" (eA (fv "hd"))
    , fbind "cnt1" (finc (fv "cnt"))
    , fand (fv "ok1") (fis (eTag (fv "hd1")) 3) ]
  let checkArgStep := fseq
    [ fbind "curW" (fcallNbe "tlean_nbe_whnf" [fv "cty", depth, fdec fuel])
    , fbind "isPil" (fbranch (flt (fc 0) (fv "curW")) (fis (valTag (fv "curW")) FVAL_TAG_PIL) (fc 0))
    , fbind "isPi" (fbranch (flt (fc 0) (fv "curW")) (fany [fis (valTag (fv "curW")) FVAL_TAG_PI, fv "isPil"]) (fc 0))
    , fbind "aId" (pLoadU32 NBE_P_SCRATCH (fadd (fv "sp0") (fsub (fdec (fv "m")) (fv "ai"))))
    , fbind "nextTy"
        (fbranch (fv "isPi")
          (fseq
            [ fbind "dom" (fbranch (fv "isPil") (valW2 (fv "curW")) (cloDom (fv "curW")))
            , fbind "argOk" (fcallNbe "tlean_nbe_check" [fv "aId", fv "dom", depth, fdec fuel])
            , fbranch (fv "argOk")
                (fbranch (fv "isPil")
                  (valW3 (fv "curW"))
                  (fseq
                    [ fbind "pBody" (cloBody (fv "curW"))
                    , fbind "pInfo" (eInfo (fv "pBody"))
                    , fbind "nonDep" (fnot (fand (fv "pInfo") (fc (1 + NBE_INFO_OVER))))
                    , fbranch (fv "nonDep")
                        (fcallNbe "tlean_nbe_apply_pi" [fv "curW", nbeRead NBE_ERASED_VID, depth, fdec fuel])
                        (fseq
                          [ fbind "aVal" (fcallNbe "tlean_nbe_eval" [fv "aId", fc 0, fc 0, fc 0, fc 0, fc 0, depth, fdec fuel])
                          , fbranch (fv "aVal")
                              (fcallNbe "tlean_nbe_apply_pi" [fv "curW", fv "aVal", depth, fdec fuel])
                              (fc 0) ]) ]))
                (fc 0) ])
          (fc 0))
    , fbind "ai1" (finc (fv "ai"))
    , fand (flt (fc 0) (fv "nextTy")) (flt (fv "ai1") (fv "m")) ]
  fnNbe "tlean_nbe_infer_core" ["eid", "depth", "fuel"]
    (fseq
      [ fbind "tg" (eTag eid)
      -- 0 = BVar
      , fbranch (fis (fv "tg") 0)
          (fseq
            [ fbind "bidx" (eA eid)
            , fbranch (flt (fv "bidx") depth)
                (pLoadU32 NBE_P_DOMS (fsub depth (finc (fv "bidx"))))
                (fc 0) ])
        -- 1 = Sort (concrete + symbolic)
        (fbranch (fis (fv "tg") 1)
          (fseq
            [ fbind "lvl" (fcallNbe "tlean_nbe_eval_level" [eA eid, fc 0, fc 0, fc 64])
            , fbind "slvl" (fcallNbeOnly "tlean_nbe_lvl_succ" [fv "lvl"])
            , fbranch (fv "slvl")
                (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_SORT, fv "slvl", fc 0, fc 0, fc 0])
                (fc 0) ])
          -- 2 = Const (monomorphic cached + universe-polymorphic)
          (fbranch (fis (fv "tg") 2)
            (fseq
              [ fbind "cid" (eA eid)
              , fbind "lv" (eB eid)
              , fbranch (stGetArr OFF_C_DEF (fv "cid"))
                  (fseq
                    [ fbind "np" (stGetArr OFF_C_NPARAMS (fv "cid"))
                    , fbranch (fand (fnot (fv "np")) (fnot (fv "lv")))
                        (fseq
                          [ fbind "cw" (pLoadI64 NBE_P_CONST_TY (fv "cid"))
                          , fbind "curEp" (nbeRead NBE_EPOCH)
                          , fbranch (feqv (fshr (fv "cw") (fc 32)) (fv "curEp"))
                              (fand (fv "cw") (fc NBE_U32_MASK))
                              (fseq
                                [ fbind "ctyRes" (fcallNbe "tlean_nbe_eval"
                                    [stGetArr OFF_C_TY (fv "cid"), fc 0, fc 0, fc 0, fc 0, fc 0, fc 0, fdec fuel])
                                , fbranch (fv "ctyRes")
                                    (pStoreI64 NBE_P_CONST_TY (fv "cid")
                                      (fior (fshl (fv "curEp") (fc 32)) (fv "ctyRes")))
                                    (fc 0)
                                , fv "ctyRes" ]) ])
                        (fseq
                          [ fbind "csp0" (nbeRead NBE_SCRATCH_SP)
                          , fbranch (flt (fadd (fv "csp0") (fv "np")) (fc NBE_SCRATCH_CAP))
                              (fseq
                                [ nbeWrite NBE_SCRATCH_SP (fadd (fv "csp0") (fv "np"))
                                , fbind "lvOk" (fcallNbe "tlean_nbe_eval_lvl_list"
                                    [fv "lv", fv "np", fc 0, fc 0, fv "csp0"])
                                , fbind "lvVid"
                                    (fbranch (fv "lvOk")
                                      (fcallNbeOnly "tlean_nbe_intern"
                                        [fc FVAL_TAG_LVLLIST, fc 0, fc 0, fv "csp0", fv "np"])
                                      (fc 0))
                                , nbeWrite NBE_SCRATCH_SP (fv "csp0")
                                , fbranch (fv "lvVid")
                                    (fcallNbe "tlean_nbe_eval"
                                      [stGetArr OFF_C_TY (fv "cid"), stGetArr OFF_C_UPARAMS (fv "cid"),
                                       fv "lvVid", fc 0, fc 0, fc 0, fc 0, fdec fuel])
                                    (fc 0) ])
                              (fc 0) ]) ])
                  (fc 0) ])
            -- 3 = App (flat multi-arg spine + bidirectional arg checking)
            (fbranch (fis (fv "tg") 3)
              (fseq
                [ fbind "sp0" (nbeRead NBE_SCRATCH_SP)
                , fbind "peelOk"
                    (floop "ipeel" ["go", "hd", "cnt", "ok"] [fc 1, eid, fc 0, fc 1]
                      [peelStep, fv "hd1", fv "cnt1", fv "ok1"] 3)
                , fbind "headId" (floopVal "ipeel" 1)
                , fbind "m" (floopVal "ipeel" 2)
                , fbranch (fv "peelOk")
                    (fseq
                      [ nbeWrite NBE_SCRATCH_SP (fadd (fv "sp0") (fv "m"))
                      -- Peel ALL leading lambdas in beta-redexes `(fun x1 .. xk => body) a1 .. ak .. am`
                      , fbind "lamOk"
                          (floop "ilam" ["lgo", "lh", "lai", "ldep", "lok"]
                            [fall [fis (eTag (fv "headId")) 4, flt (fc 0) (fv "m"), flt depth (fc NBE_FRAME_CAP)],
                             fv "headId", fc 0, depth, fc 1]
                            [ fseq
                                [ fbind "lDomId" (eA (fv "lh"))
                                , fbind "ldTy" (fcallNbe "tlean_nbe_infer" [fv "lDomId", fv "ldep", fdec fuel])
                                , fbind "ldW" (fbranch (fv "ldTy") (fcallNbe "tlean_nbe_whnf" [fv "ldTy", fv "ldep", fdec fuel]) (fc 0))
                                , fbind "ldSort" (fbranch (flt (fc 0) (fv "ldW")) (fis (valTag (fv "ldW")) FVAL_TAG_SORT) (fc 0))
                                , fbind "lDomV" (fbranch (fv "ldSort")
                                    (fcallNbe "tlean_nbe_eval" [fv "lDomId", fc 0, fc 0, fc 0, fc 0, fc 0, fv "ldep", fdec fuel]) (fc 0))
                                , fbind "laId" (pLoadU32 NBE_P_SCRATCH (fadd (fv "sp0") (fsub (fdec (fv "m")) (fv "lai"))))
                                , fbind "laOk" (fbranch (fv "lDomV")
                                    (fcallNbe "tlean_nbe_check" [fv "laId", fv "lDomV", fv "ldep", fdec fuel]) (fc 0))
                                , fbind "laVal" (fbranch (fv "laOk")
                                    (fcallNbe "tlean_nbe_eval" [fv "laId", fc 0, fc 0, fc 0, fc 0, fc 0, fv "ldep", fdec fuel]) (fc 0))
                                , fbind "lStepOk" (flt (fc 0) (fv "laVal"))
                                , fbranch (fv "lStepOk")
                                    (fseq
                                      [ pStoreU32 NBE_P_FRAME (fv "ldep") (fv "laVal")
                                      , pStoreU32 NBE_P_DOMS (fv "ldep") (fv "lDomV")
                                      , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                                      , fc 1 ])
                                    (fc 0)
                                , fbind "lh1" (fbranch (fv "lStepOk") (eB (fv "lh")) (fv "lh"))
                                , fbind "lai1" (fbranch (fv "lStepOk") (finc (fv "lai")) (fv "lai"))
                                , fbind "ldep1" (fbranch (fv "lStepOk") (finc (fv "ldep")) (fv "ldep"))
                                , fall [fv "lStepOk", fis (eTag (fv "lh1")) 4, flt (fv "lai1") (fv "m"), flt (fv "ldep1") (fc NBE_FRAME_CAP)] ]
                            , fv "lh1", fv "lai1", fv "ldep1", fv "lStepOk" ] 4)
                      , fbind "endHead" (floopVal "ilam" 1)
                      , fbind "startAi" (floopVal "ilam" 2)
                      , fbind "endDep" (floopVal "ilam" 3)
                      , fbind "hty"
                          (fbranch (fv "lamOk")
                            (fcallNbe "tlean_nbe_infer" [fv "endHead", fv "endDep", fdec fuel])
                            (fc 0))
                      , fbind "resTy"
                          (fbranch (fv "hty")
                            (floop "iargs" ["go", "ai", "cty"] [flt (fv "startAi") (fv "m"), fv "startAi", fv "hty"]
                              [checkArgStep, fv "ai1", fv "nextTy"] 2)
                            (fc 0))
                      , nbeWrite NBE_SCRATCH_SP (fv "sp0")
                      , fv "resTy" ])
                    (fc 0) ])
              -- 4 = Lam (non-dependent lambda inference -> vPil(domV, bodyTy))
              (fbranch (fis (fv "tg") 4)
                (fseq
                  [ fbind "lmBod" (eB eid)
                  , fbranch (fand (fnot (fand (eInfo (fv "lmBod")) (fc (1 + NBE_INFO_OVER))))
                                  (flt depth (fc NBE_FRAME_CAP)))
                      (fseq
                        [ fbind "lmDTy" (fcallNbe "tlean_nbe_infer" [eA eid, depth, fdec fuel])
                        , fbind "lmDW" (fbranch (fv "lmDTy") (fcallNbe "tlean_nbe_whnf" [fv "lmDTy", depth, fdec fuel]) (fc 0))
                        , fbranch (fbranch (flt (fc 0) (fv "lmDW")) (fis (valTag (fv "lmDW")) FVAL_TAG_SORT) (fc 0))
                            (fseq
                              [ fbind "lmDomV" (fcallNbe "tlean_nbe_eval" [eA eid, fc 0, fc 0, fc 0, fc 0, fc 0, depth, fdec fuel])
                              , fbranch (fv "lmDomV")
                                  (fseq
                                    [ fbind "lmLoc" (fcallNbeOnly "tlean_nbe_mk_local" [fv "lmDomV", depth])
                                    , pStoreU32 NBE_P_FRAME depth (fv "lmLoc")
                                    , pStoreU32 NBE_P_DOMS depth (fv "lmDomV")
                                    , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                                    , fbind "lmBTy" (fcallNbe "tlean_nbe_infer" [fv "lmBod", finc depth, fdec fuel])
                                    , fbranch (fv "lmBTy")
                                        (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_PIL, fv "lmDomV", fv "lmBTy", fc 0, fc 0])
                                        (fc 0) ])
                                  (fc 0) ])
                            (fc 0) ])
                      (fc 0) ])
              -- 5 = Pi
              (fbranch (fis (fv "tg") 5)
                (fseq
                  [ fbind "dty" (fcallNbe "tlean_nbe_infer" [eA eid, depth, fdec fuel])
                  , fbind "dw" (fbranch (fv "dty") (fcallNbe "tlean_nbe_whnf" [fv "dty", depth, fdec fuel]) (fc 0))
                  , fbranch (fbranch (flt (fc 0) (fv "dw")) (fand (fis (valTag (fv "dw")) FVAL_TAG_SORT) (flt depth (fc NBE_FRAME_CAP))) (fc 0))
                      (fseq
                        [ fbind "u1" (valW2 (fv "dw"))
                        , fbind "domV" (fcallNbe "tlean_nbe_eval" [eA eid, fc 0, fc 0, fc 0, fc 0, fc 0, depth, fdec fuel])
                        , fbranch (fv "domV")
                            (fseq
                              [ fbind "loc" (fcallNbeOnly "tlean_nbe_mk_local" [fv "domV", depth])
                              , pStoreU32 NBE_P_FRAME depth (fv "loc")
                              , pStoreU32 NBE_P_DOMS depth (fv "domV")
                              , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                              , fbind "bty" (fcallNbe "tlean_nbe_infer" [eB eid, finc depth, fdec fuel])
                              , fbind "bw" (fbranch (fv "bty") (fcallNbe "tlean_nbe_whnf" [fv "bty", finc depth, fdec fuel]) (fc 0))
                              , fbranch (fbranch (flt (fc 0) (fv "bw")) (fis (valTag (fv "bw")) FVAL_TAG_SORT) (fc 0))
                                  (fseq
                                    [ fbind "uRes" (fcallNbeOnly "tlean_nbe_lvl_imax" [fv "u1", valW2 (fv "bw")])
                                    , fbranch (fv "uRes")
                                        (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_SORT, fv "uRes", fc 0, fc 0, fc 0])
                                        (fc 0) ])
                                  (fc 0) ])
                            (fc 0) ])
                      (fc 0) ])
                -- 6 = LetE
                (fbranch (fis (fv "tg") 6)
                  (fseq
                    [ fbind "tty" (fcallNbe "tlean_nbe_infer" [eA eid, depth, fdec fuel])
                    , fbind "tw" (fbranch (fv "tty") (fcallNbe "tlean_nbe_whnf" [fv "tty", depth, fdec fuel]) (fc 0))
                    , fbranch (fbranch (flt (fc 0) (fv "tw")) (fand (fis (valTag (fv "tw")) FVAL_TAG_SORT) (flt depth (fc NBE_FRAME_CAP))) (fc 0))
                        (fseq
                          [ fbind "tyV" (fcallNbe "tlean_nbe_eval" [eA eid, fc 0, fc 0, fc 0, fc 0, fc 0, depth, fdec fuel])
                          , fbind "vOk" (fbranch (fv "tyV") (fcallNbe "tlean_nbe_check" [eB eid, fv "tyV", depth, fdec fuel]) (fc 0))
                          , fbranch (fv "vOk")
                              (fseq
                                [ fbind "valV" (fcallNbe "tlean_nbe_eval" [eB eid, fc 0, fc 0, fc 0, fc 0, fc 0, depth, fdec fuel])
                                , fbranch (fv "valV")
                                    (fseq
                                      [ pStoreU32 NBE_P_FRAME depth (fv "valV")
                                      , pStoreU32 NBE_P_DOMS depth (fv "tyV")
                                      , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                                      , fcallNbe "tlean_nbe_infer" [eC eid, finc depth, fdec fuel] ])
                                    (fc 0) ])
                              (fc 0) ])
                        (fc 0) ])
                  -- 9 = Proj, 7 = LitNat, 8 = LitStr
                  (fbranch (fis (fv "tg") 9)
                    (fcallNbe "tlean_nbe_infer_proj" [eA eid, eB eid, eC eid, depth, fdec fuel])
                    (fbranch (fand (fis (fv "tg") 7) (flt (fc 0) (stRead K_NAT_CID)))
                      (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_CONST, stRead K_NAT_CID, fc 0, fc 0, fc 0])
                      (fbranch (fand (fis (fv "tg") 8) (flt (fc 0) (stRead K_STR_CID)))
                        (fcallNbeOnly "tlean_nbe_intern" [fc FVAL_TAG_CONST, stRead K_STR_CID, fc 0, fc 0, fc 0])
                        (fc 0)))))))))) ])

private def nbeInferFn : MLIRFunc :=
  let eid := fv "eid"
  let depth := fv "depth"
  let fuel := fv "fuel"
  fnNbe "tlean_nbe_infer" ["eid", "depth", "fuel"]
    (fbranch (fnot fuel) (nbeSetBail 2)
      (fbranch (fnot (flt eid (fc E_COMMIT_CAP))) (nbeSetBail 4)
        (fseq
          [ fbind "itg0" (eTag eid)
          -- Zero-step BVar fast path (skips eInfo, memo_get, and infer_core)
          , fbranch (fis (fv "itg0") 0)
              (fseq
                [ fbind "ibidx" (eA eid)
                , fbranch (flt (fv "ibidx") depth)
                    (pLoadU32 NBE_P_DOMS (fsub depth (finc (fv "ibidx"))))
                    (nbeSetBail 4) ])
              -- Zero-step Sort 0 (Prop : Type 0) fast path
              (fbranch (fand (fis (fv "itg0") 1) (fnot (eA eid)))
                (nbeRead NBE_TYPE0_VID)
                (fseq
                  [ fbind "memoW" (fcallNbe "tlean_nbe_memo_get" [eid, depth])
                  , fbind "mt" (fand (fv "memoW") (fc NBE_U32_MASK))
                  , fbranch (fv "mt")
                      (fv "mt")
                      (fseq
                        [ fbind "infRes" (fcallNbe "tlean_nbe_infer_core" [eid, depth, fuel])
                        , fbranch (fv "infRes")
                            (fseq [fcallNbe "tlean_nbe_memo_put" [eid, depth, fc 0, fv "infRes"], fv "infRes"])
                            (nbeSetBail 4) ]) ])) ])))

private def nbeCheckFn : MLIRFunc :=
  let eid := fv "eid"
  let expTy := fv "expTy"
  let depth := fv "depth"
  let fuel := fv "fuel"
  fnNbe "tlean_nbe_check" ["eid", "expTy", "depth", "fuel"]
    (fbranch (fnot fuel) (nbeSetBail 2)
      (fbranch (fnot expTy) (nbeSetBail 6)
        (fseq
          [ fbind "tg" (eTag eid)
        -- Bidirectional Lam checking against vPi / vPil
        , fbranch (fis (fv "tg") 4)
            (fseq
              [ fbind "ew" (fcallNbe "tlean_nbe_whnf" [expTy, depth, fdec fuel])
              , fbranch (fbranch (flt (fc 0) (fv "ew")) (fand (fany [fis (valTag (fv "ew")) FVAL_TAG_PI, fis (valTag (fv "ew")) FVAL_TAG_PIL]) (flt depth (fc NBE_FRAME_CAP))) (fc 0))
                  (fseq
                    [ fbind "dty" (fcallNbe "tlean_nbe_infer" [eA eid, depth, fdec fuel])
                    , fbind "dw" (fbranch (fv "dty") (fcallNbe "tlean_nbe_whnf" [fv "dty", depth, fdec fuel]) (fc 0))
                    , fbranch (fbranch (flt (fc 0) (fv "dw")) (fis (valTag (fv "dw")) FVAL_TAG_SORT) (fc 0))
                        (fseq
                          [ fbind "domV" (fcallNbe "tlean_nbe_eval" [eA eid, fc 0, fc 0, fc 0, fc 0, fc 0, depth, fdec fuel])
                          , fbind "pDom" (fbranch (fis (valTag (fv "ew")) FVAL_TAG_PIL) (valW2 (fv "ew")) (cloDom (fv "ew")))
                          , fbranch (fbranch (flt (fc 0) (fv "domV")) (fcallNbe "tlean_nbe_eq" [fv "domV", fv "pDom", depth, fdec fuel]) (fc 0))
                              (fseq
                                [ fbind "loc" (fcallNbeOnly "tlean_nbe_mk_local" [fv "domV", depth])
                                , pStoreU32 NBE_P_FRAME depth (fv "loc")
                                , pStoreU32 NBE_P_DOMS depth (fv "domV")
                                , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                                , fbind "cod" (fcallNbe "tlean_nbe_apply_pi" [fv "ew", fv "loc", finc depth, fdec fuel])
                                , fbranch (fv "cod")
                                    (fcallNbe "tlean_nbe_check" [eB eid, fv "cod", finc depth, fdec fuel])
                                    (fc 0) ])
                              (fc 0) ])
                        (fc 0) ])
                  (fc 0) ])
            -- Bidirectional LetE checking
            (fbranch (fis (fv "tg") 6)
              (fseq
                [ fbind "tty" (fcallNbe "tlean_nbe_infer" [eA eid, depth, fdec fuel])
                , fbind "tw" (fbranch (fv "tty") (fcallNbe "tlean_nbe_whnf" [fv "tty", depth, fdec fuel]) (fc 0))
                , fbranch (fbranch (flt (fc 0) (fv "tw")) (fand (fis (valTag (fv "tw")) FVAL_TAG_SORT) (flt depth (fc NBE_FRAME_CAP))) (fc 0))
                    (fseq
                      [ fbind "tyV" (fcallNbe "tlean_nbe_eval" [eA eid, fc 0, fc 0, fc 0, fc 0, fc 0, depth, fdec fuel])
                      , fbind "vOk" (fbranch (fv "tyV") (fcallNbe "tlean_nbe_check" [eB eid, fv "tyV", depth, fdec fuel]) (fc 0))
                      , fbranch (fv "vOk")
                          (fseq
                            [ fbind "valV" (fcallNbe "tlean_nbe_eval" [eB eid, fc 0, fc 0, fc 0, fc 0, fc 0, depth, fdec fuel])
                            , fbranch (fv "valV")
                                (fseq
                                  [ pStoreU32 NBE_P_FRAME depth (fv "valV")
                                  , pStoreU32 NBE_P_DOMS depth (fv "tyV")
                                  , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
                                  , fcallNbe "tlean_nbe_check" [eC eid, expTy, finc depth, fdec fuel] ])
                                (fc 0) ])
                          (fc 0) ])
                    (fc 0) ])
              -- Default: infer + eq
              (fseq
                [ fbind "act" (fcallNbe "tlean_nbe_infer" [eid, depth, fdec fuel])
                , fbranch (fv "act")
                    (fseq
                      [ fbind "ceq" (fcallNbe "tlean_nbe_eq" [fv "act", expTy, depth, fdec fuel])
                      , fbranch (fv "ceq") (fc 1) (nbeSetBail 5) ])
                    (nbeSetBail 4) ])) ])))

private def nbeCheckDefWorkFn : MLIRFunc :=
  let e1k := fv "e1k"
  let e2k := fv "e2k"
  let fuel := fv "fuel"
  let canPeel := fun (t : FX) (v : FX) (cnt : FX) =>
    fall [fis (eTag t) 5, fis (eTag v) 4, feqv (eA t) (eA v), flt cnt (fc NBE_FRAME_CAP)]
  let peelStep := fseq
    [ fbind "domId" (eA (fv "tc"))
    , fbind "dty" (fcallNbe "tlean_nbe_infer" [fv "domId", fv "cnt", fdec (fv "effFuel")])
    , fbind "dw" (fbranch (fv "dty") (fcallNbe "tlean_nbe_whnf" [fv "dty", fv "cnt", fdec (fv "effFuel")]) (fc 0))
    , fbind "dOk" (fbranch (flt (fc 0) (fv "dw")) (fis (valTag (fv "dw")) FVAL_TAG_SORT) (fc 0))
    , fbind "domV" (fbranch (fv "dOk") (fcallNbe "tlean_nbe_eval" [fv "domId", fc 0, fc 0, fc 0, fc 0, fc 0, fv "cnt", fdec (fv "effFuel")]) (fc 0))
    , fbind "stepOk" (fand (fv "dOk") (flt (fc 0) (fv "domV")))
    , fbranch (fv "stepOk")
        (fseq
          [ fbind "loc" (fcallNbeOnly "tlean_nbe_mk_local" [fv "domV", fv "cnt"])
          , pStoreU32 NBE_P_FRAME (fv "cnt") (fv "loc")
          , pStoreU32 NBE_P_DOMS (fv "cnt") (fv "domV")
          , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
          , fc 1 ])
        (fc 0)
    , fbind "nt" (fbranch (fv "stepOk") (eB (fv "tc")) (fv "tc"))
    , fbind "nv" (fbranch (fv "stepOk") (eB (fv "vc")) (fv "vc"))
    , fbind "nc1" (fbranch (fv "stepOk") (finc (fv "cnt")) (fv "cnt"))
    , fand (fv "stepOk") (canPeel (fv "nt") (fv "nv") (fv "nc1")) ]
  fnNbe "tlean_nbe_check_def_work" ["e1k", "e2k", "fuel"]
    (fseq
      [ fbind "rstOk" (fcallNbeOnly "tlean_nbe_reset_if_needed" [])
      , fbranch (fnot (fv "rstOk"))
          (fc 0)
          (fseq
            [ nbeWrite NBE_SCRATCH_SP (fc 0)
            , nbeWrite NBE_STEPS (fc 0)
            , nbeWrite NBE_BAIL_CODE (fc 0)
            , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
            , nbeWrite NBE_TOP_DEPTH (fc NBE_FRAME_CAP)
            , fbind "effFuel" (fbranch (flt (fc NBE_MAX_FUEL) fuel) (fc NBE_MAX_FUEL) fuel)
            , fbind "peelOk"
                (floop "npeel" ["go", "tc", "vc", "cnt", "ok"]
                  [canPeel e1k e2k (fc 0), e1k, e2k, fc 0, fc 1]
                  [peelStep, fv "nt", fv "nv", fv "nc1", fv "stepOk"] 4)
            , fbind "endT" (floopVal "npeel" 1)
            , fbind "endV" (floopVal "npeel" 2)
            , fbind "endCnt" (floopVal "npeel" 3)
            , nbeWrite NBE_CTX_EPOCH (finc (nbeRead NBE_CTX_EPOCH))
            , nbeWrite NBE_TOP_DEPTH (fv "endCnt")
            , nbeWrite NBE_TOP_EPOCH (nbeRead NBE_CTX_EPOCH)
            , fbind "defOk"
                (fbranch (fv "peelOk")
                  (fseq
                    [ fbind "tty" (fcallNbe "tlean_nbe_infer" [fv "endT", fv "endCnt", fdec (fv "effFuel")])
                    , fbind "tw" (fbranch (fv "tty") (fcallNbe "tlean_nbe_whnf" [fv "tty", fv "endCnt", fdec (fv "effFuel")]) (fc 0))
                    , fbranch (fbranch (flt (fc 0) (fv "tw")) (fis (valTag (fv "tw")) FVAL_TAG_SORT) (fc 0))
                        (fseq
                          [ fbind "remTV" (fcallNbe "tlean_nbe_eval" [fv "endT", fc 0, fc 0, fc 0, fc 0, fc 0, fv "endCnt", fdec (fv "effFuel")])
                          , fbind "vOk" (fbranch (fv "remTV")
                              (fcallNbe "tlean_nbe_check" [fv "endV", fv "remTV", fv "endCnt", fdec (fv "effFuel")])
                              (fc 0))
                          , fbranch (fand (fv "vOk") (fnot (nbeRead NBE_OVERFLOW)))
                              (fseq
                                [ fbind "isProp" (fcallNbeOnly "tlean_nbe_lvl_eq" [valW2 (fv "tw"), fc NBE_LVL_PROP, fc 16])
                                , nbeWrite NBE_LAST_ISPROP (fv "isProp")
                                , nbeWrite NBE_STATS_ACCEPT (finc (nbeRead NBE_STATS_ACCEPT))
                                , fbranch (fv "isProp") (fc 2) (fc 1) ])
                              (fbranch (nbeRead NBE_OVERFLOW) (nbeSetBail 3) (nbeSetBail 6)) ])
                        (nbeSetBail 7) ])
                  (nbeSetBail 6))
            , fbranch (fnot (fv "defOk"))
                (nbeWrite NBE_STATS_FALLBACK (finc (nbeRead NBE_STATS_FALLBACK)))
                (fc 0)
            , fv "defOk" ]) ])

/-- Thread-safe multi-core declaration checker: uses caller-owned thread-local `nbe` state
    with ZERO writes to shared `st` / `Env`. Returns `2` on accept+Prop, `1` on accept+non-Prop, `0` on fallback. -/
private def nbeCheckDefLocalFn : MLIRFunc :=
  { name := "tlean_nbe_check_def_local"
    params := [(Reg.named "st", .ptr), (Reg.named "nbe", .ptr),
               (Reg.named "e1k", .i64), (Reg.named "e2k", .i64), (Reg.named "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (.named "ncl_ioff") K_NBE_INFO_PTR
          , .gepI64 (.named "ncl_islot") (.named "st") (.named "ncl_ioff")
          , .loadPtr (.named "einfo") (.named "ncl_islot")
          , .nullPtr (.named "ncl_null")
          , .ptrNe (.named "ncl_sok") (.named "nbe") (.named "ncl_null")
          , .ptrNe (.named "ncl_iok") (.named "einfo") (.named "ncl_null")
          , .andi1 (.named "ncl_ok") (.named "ncl_sok") (.named "ncl_iok")
          , .constI64 (.named "ncl_z") 0 ]
      , .ifI64 (.named "ncl_res") (.named "ncl_ok")
          [ .ops [ .callI64 (.named "ncl_w") "tlean_nbe_check_def_work"
              [.named "st", .named "nbe", .named "e1k", .named "e2k", .named "fuel"] ] ]
          (.named "ncl_w")
          [] (.named "ncl_z") ]
    retVal := Reg.named "ncl_res" }

/-- Return the first cold-path bailout reason code (`1..8`) from the last `tlean_nbe_check_def_local`. -/
private def nbeLastBailFn : MLIRFunc :=
  fnNbeOnly "tlean_nbe_last_bail" [] (nbeRead NBE_BAIL_CODE)

private def nbeCheckDefFn : MLIRFunc :=
  { name := "tlean_nbe_check_def"
    params := [(Reg.named "st", .ptr), (Reg.named "e1k", .i64), (Reg.named "e2k", .i64), (Reg.named "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (.named "nc_soff") K_NBE_STATE_PTR
          , .gepI64 (.named "nc_sslot") (.named "st") (.named "nc_soff")
          , .loadPtr (.named "nbe") (.named "nc_sslot")
          , .callI64 (.named "nc_raw") "tlean_nbe_check_def_local"
              [.named "st", .named "nbe", .named "e1k", .named "e2k", .named "fuel"]
          , .constI64 (.named "nc_z") 0
          , .constI64 (.named "nc_one") 1
          , .constI64 (.named "nc_two") 2
          , .cmpi64 (.named "nc_acc") .ugt (.named "nc_raw") (.named "nc_z")
          , .selectI64 (.named "nc_res") (.named "nc_acc") (.named "nc_one") (.named "nc_z") ]
      , .ifI64 (.named "nc_wr") (.named "nc_acc")
          [ .ops
              [ .cmpi64 (.named "nc_isprp") .eq (.named "nc_raw") (.named "nc_two")
              , .constI64 (.named "nc_ucap") U_CAP
              , .selectI64 (.named "nc_sortu") (.named "nc_isprp") (.named "nc_z") (.named "nc_ucap")
              , .constI64 (.named "nc_cuoff") K_CLO_TYPE_SORT_U
              , .gepI64 (.named "nc_cuslot") (.named "st") (.named "nc_cuoff")
              , .storeI64Ptr (.named "nc_sortu") (.named "nc_cuslot") ] ]
          (.named "nc_z")
          [] (.named "nc_z") ]
    retVal := Reg.named "nc_res" }

def flatNbELowerFuncs : List MLIRFunc :=
  [ nbeInternFn
  , nbeInitStateFn
  , nbeInitFn
  , nbeFreeTablesFn
  , nbeFreeFn
  , nbeInitLocalFn
  , nbeFreeLocalFn
  , nbeResetIfNeededFn
  , nbeEqsGetFn
  , nbeEqsPutFn
  , nbeMemoGetFn
  , nbeMemoPutFn
  , nbeLvlSuccFn
  , nbeLvlMaxFn
  , nbeLvlIsNonZeroFn
  , nbeLvlEqFn
  , nbeLvlIMaxFn
  , nbeEvalLevelFn
  , nbeEvalLvlListFn
  , nbeMkLocalFn
  , nbeLookupEnvFn
  , nbeGatherClosureFn
  , nbeGetFnShapeFn
  , nbeApplyConstFn
  , nbeApplyFn
  , nbeEvalCoreFn
  , nbeEvalFn
  , nbeApplyPiFn
  , nbeDeltaHeightFn
  , nbeUnfoldConstFn
  , nbeDeltaStepFn
  , nbeAsNatFn
  , nbeNatStepFn
  , nbeRecStepFn
  , nbeGetPmaskFn
  , nbeConstReturnsPropFn
  , nbeProjIsProofFn
  , nbeValIsProofFn
  , nbeQuotStepFn
  , nbeWhnfFn
  , nbeStructEtaEqFn
  , nbeNonDeltaStepFn
  , nbeEqCoreFn
  , nbeEqFn
  , nbeIsPropValFn
  , nbeInferProjFn
  , nbeInferCoreFn
  , nbeInferFn
  , nbeCheckFn
  , nbeCheckDefWorkFn
  , nbeCheckDefLocalFn
  , nbeLastBailFn
  , nbeCheckDefFn
  ]

end Titanium.Codegen
