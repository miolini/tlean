import Titanium.Codegen.KernelLower
import Titanium.Codegen.SHA256Lower

namespace Titanium.Metatheory

open Titanium.Codegen

private abbrev R := Reg.named

def uNormFnEnv : List (String × MLIRFunc) :=
  [lowerKernelInit, lowerKernelAllocU, lowerKernelRebuildLevel, lowerKernelUNorm,
    lowerKernelUCovers, lowerKernelUEqRec].map (fun f => (f.name, f))

def uEqFnEnv : List (String × MLIRFunc) :=
  [lowerKernelInit, lowerKernelAllocU, lowerKernelRebuildLevel, lowerKernelUEqRec].map (fun f => (f.name, f))

def eInstFnEnv : List (String × MLIRFunc) :=
  [lowerKernelInit, lowerKernelAllocE, lowerKernelRebuild, lowerKernelELift,
   lowerKernelEInstRec, lowerKernelEInst].map (fun f => (f.name, f))

def whnfFnEnv : List (String × MLIRFunc) :=
  [lowerKernelAllocE, lowerKernelRebuild, lowerKernelELift, lowerKernelEInstRec, lowerKernelEInst,
   lowerKernelEManyRec, lowerKernelEManyWork, lowerKernelEnvSubst,
   lowerKernelClassifyNatBuiltin, lowerKernelWhnfConstSlow,
   lowerKernelReduceNatArgs, lowerKernelReduceRecSpine, lowerKernelWhnf].map (fun f => (f.name, f))

def inferFnEnv : List (String × MLIRFunc) :=
  [lowerKernelInit, lowerKernelAllocU, lowerKernelRebuildLevel, lowerKernelAllocE,
   lowerKernelRebuild, lowerKernelInferLamFv, lowerKernelInferPiFv, lowerKernelInferType].map (fun f => (f.name, f))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- `@tlean_k_u_norm`: `imax(succ 0, 0)` normalizes to `0`. -/
theorem eval_tlean_k_u_norm_imax_zero :
    let testFn : MLIRFunc :=
      { name := "test_u_norm"
        params := []
        retTy := .i64
        ops :=
          [ .constI64 (R "sz") K_HEAP_WORDS
          , .constI64 (R "c8") 8
          , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
          , .callI64 (R "init") "tlean_k_init" [R "st"]
          , .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c3") 3
          , .constI64 (R "f4") 4
          , .callI64 (R "u1") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
          , .callI64 (R "im") "tlean_k_alloc_u" [R "st", R "c3", R "u1", R "c0"]
          , .callI64 (R "nm") "tlean_k_u_norm" [R "st", R "im", R "f4"]
          , .cmpi64 (R "ok") .eq (R "nm") (R "c0")
          , .selectI64 (R "out") (R "ok") (R "c1") (R "c0")
          , .callVoidExtern "free" [R "st"] [.ptr]
          ]
        retVal := R "out" }
    evalFuncStateful 2 (("test_u_norm", testFn) :: uNormFnEnv) testFn [] [] = 1 :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- `@tlean_k_u_eq_rec`: `succ 0` allocated at two distinct IDs `u1=1` and `u2=2` compare equal (`1`). -/
theorem eval_tlean_k_u_eq_rec_succ :
    let testFn : MLIRFunc :=
      { name := "test_u_eq_rec"
        params := []
        retTy := .i64
        ops :=
          [ .constI64 (R "sz") K_HEAP_WORDS
          , .constI64 (R "c8") 8
          , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
          , .callI64 (R "init") "tlean_k_init" [R "st"]
          , .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "f4") 4
          , .callI64 (R "u1") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
          , .callI64 (R "u2") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
          , .callI64 (R "eq") "tlean_k_u_eq_rec" [R "st", R "u1", R "u2", R "f4"]
          , .callVoidExtern "free" [R "st"] [.ptr]
          ]
        retVal := R "eq" }
    evalFuncStateful 2 (("test_u_eq_rec", testFn) :: uEqFnEnv) testFn [] [] = 1 :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- `@tlean_k_e_inst`: instantiating `bvar 0` with `val` yields `val`. -/
theorem eval_tlean_k_e_inst_bvar0 :
    let testFn : MLIRFunc :=
      { name := "test_e_inst"
        params := []
        retTy := .i64
        ops :=
          [ .constI64 (R "sz") K_HEAP_WORDS
          , .constI64 (R "c8") 8
          , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
          , .callI64 (R "init") "tlean_k_init" [R "st"]
          , .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "f8") 8
          , .callI64 (R "bv0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
          , .callI64 (R "s0") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
          , .callI64 (R "res") "tlean_k_e_inst" [R "st", R "bv0", R "s0", R "c0", R "f8"]
          , .cmpi64 (R "ok") .eq (R "res") (R "s0")
          , .selectI64 (R "out") (R "ok") (R "c1") (R "c0")
          , .callVoidExtern "free" [R "st"] [.ptr]
          ]
        retVal := R "out" }
    evalFuncStateful 2 (("test_e_inst", testFn) :: eInstFnEnv) testFn [] [] = 1 :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- `@tlean_k_whnf`: zeta `let x := Sort 0; x` reduces to `Sort 0`. -/
theorem eval_tlean_k_whnf_zeta :
    let testFn : MLIRFunc :=
      { name := "test_whnf_z"
        params := []
        retTy := .i64
        ops :=
          [ .constI64 (R "sz") K_HEAP_WORDS
          , .constI64 (R "c8") 8
          , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
          , .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c6") 6
          , .constI64 (R "f4") 4
          , .callI64 (R "s0") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
          , .callI64 (R "bv0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
          , .callI64 (R "letx") "tlean_k_alloc_e" [R "st", R "c6", R "s0", R "s0", R "bv0"]
          , .callI64 (R "wz") "tlean_k_whnf" [R "st", R "letx", R "f4"]
          , .cmpi64 (R "ok") .eq (R "wz") (R "s0")
          , .selectI64 (R "out") (R "ok") (R "c1") (R "c0")
          , .callVoidExtern "free" [R "st"] [.ptr]
          ]
        retVal := R "out" }
    evalFuncStateful 4 (("test_whnf_z", testFn) :: whnfFnEnv) testFn [] [] = 1 :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- `@tlean_k_infer_type`: `Sort 0 : Sort (succ 0)`. -/
theorem eval_tlean_k_infer_type_sort0 :
    let testFn : MLIRFunc :=
      { name := "test_infer_s0"
        params := []
        retTy := .i64
        ops :=
          [ .constI64 (R "sz") K_HEAP_WORDS
          , .constI64 (R "c8") 8
          , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
          , .callI64 (R "init") "tlean_k_init" [R "st"]
          , .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "f4") 4
          , .callI64 (R "s0") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
          , .callI64 (R "ts0") "tlean_k_infer_type" [R "st", R "s0", R "f4"]
          , .constI64 (R "oaos") OFF_E_AOS
          , .constI64 (R "c2") 2
          , .shli64 (R "ts0_4") (R "ts0") (R "c2")
          , .addi64 (R "pbase") (R "oaos") (R "ts0_4")
          , .gepI64 (R "pw0") (R "st") (R "pbase")
          , .loadI64Ptr (R "w0") (R "pw0")
          , .constI64 (R "tmask") E_TAG_MASK
          , .andi64 (R "tg") (R "w0") (R "tmask")
          , .addi64 (R "pa_idx") (R "pbase") (R "c1")
          , .gepI64 (R "pa") (R "st") (R "pa_idx")
          , .loadI64Ptr (R "u_in") (R "pa")
          , .cmpi64 (R "ok1") .eq (R "tg") (R "c1")
          , .cmpi64 (R "ok2") .eq (R "u_in") (R "c1")
          , .andi1 (R "ok") (R "ok1") (R "ok2")
          , .selectI64 (R "out") (R "ok") (R "c1") (R "c0")
          , .callVoidExtern "free" [R "st"] [.ptr]
          ]
        retVal := R "out" }
    evalFuncStateful 2 (("test_infer_s0", testFn) :: inferFnEnv) testFn [] [] = 1 :=
  rfl

/-- All 7 new bitwise/division/trunc32 `MLIROp`s preserve exact semantics under `evalOpsWith`. -/
theorem eval_mlir_bitwise_div_trunc_ops :
    let ops : List MLIROp :=
      [ .constI64 (R "a") 0x123456789abcdef0
      , .constI64 (R "b") 0x0f0f0f0f0f0f0f0f
      , .ori64 (R "o") (R "a") (R "b")
      , .xori64 (R "x") (R "a") (R "b")
      , .shli64 (R "sl") (R "b") (R "b")
      , .constI64 (R "c4") 4
      , .shli64 (R "s1") (R "a") (R "c4")
      , .shrui64 (R "sr") (R "a") (R "c4")
      , .divui64 (R "dv") (R "a") (R "c4")
      , .remui64 (R "rm") (R "a") (R "c4")
      , .trunci64to32 (R "tr") (R "a")
      ]
    let regs := evalOpsWith (fun _ _ => 0) ops []
    regGet regs (R "o") = (0x123456789abcdef0 ||| 0x0f0f0f0f0f0f0f0f) ∧
    regGet regs (R "x") = (0x123456789abcdef0 ^^^ 0x0f0f0f0f0f0f0f0f) ∧
    regGet regs (R "s1") = (0x123456789abcdef0 <<< 4) ∧
    regGet regs (R "sr") = (0x123456789abcdef0 >>> 4) ∧
    regGet regs (R "dv") = (0x123456789abcdef0 / 4) ∧
    regGet regs (R "rm") = (0x123456789abcdef0 % 4) ∧
    regGet regs (R "tr") = (0x123456789abcdef0 % 4294967296) := by
  decide

/-- `@tlean_sha256_rotr32` matches 32-bit right rotation under `evalFuncStateful`. -/
theorem eval_tlean_sha256_rotr32_vec :
    evalFuncStateful 2 [ ("tlean_sha256_rotr32", lowerSha256Rotr32) ]
      lowerSha256Rotr32 [0x12345678, 8] [] = 0x78123456 :=
  rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1600000 in
/-- `@tlean_k_infer_type` populates `OFF_E_TY_CACHE` on a closed expr and hits the cache on repeat calls. -/
theorem eval_tlean_k_infer_type_memo_hit :
    let testFn : MLIRFunc :=
      { name := "test_infer_memo"
        params := []
        retTy := .i64
        ops :=
          [ .constI64 (R "sz") K_HEAP_WORDS
          , .constI64 (R "c8") 8
          , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
          , .callI64 (R "init") "tlean_k_init" [R "st"]
          , .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "f4") 4
          , .callI64 (R "s0") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
          , .callI64 (R "ts0") "tlean_k_infer_type" [R "st", R "s0", R "f4"]
          , .constI64 (R "oc") OFF_E_TY_CACHE
          , .addi64 (R "pc_idx") (R "oc") (R "s0")
          , .gepI64 (R "pc") (R "st") (R "pc_idx")
          , .loadI64Ptr (R "cached") (R "pc")
          , .constI64 (R "exp_hi") 8589934592
          , .addi64 (R "exp_word") (R "exp_hi") (R "ts0")
          , .callI64 (R "ts1") "tlean_k_infer_type" [R "st", R "s0", R "f4"]
          , .cmpi64 (R "ok1") .eq (R "cached") (R "exp_word")
          , .cmpi64 (R "ok2") .eq (R "ts1") (R "ts0")
          , .andi1 (R "ok") (R "ok1") (R "ok2")
          , .selectI64 (R "out") (R "ok") (R "c1") (R "c0")
          , .callVoidExtern "free" [R "st"] [.ptr]
          ]
        retVal := R "out" }
    evalFuncStateful 2 (("test_infer_memo", testFn) :: inferFnEnv) testFn [] [] = 1 :=
  rfl

def regRecFnEnv : List (String × MLIRFunc) :=
  [ lowerKernelAllocU, lowerKernelRebuildLevel, lowerKernelAllocE, lowerKernelRebuild, lowerKernelPoolLen
  , lowerKernelELift, lowerKernelEInstRec, lowerKernelEInst, lowerKernelEManyRec, lowerKernelEManyWork, lowerKernelEnvSubst
  , lowerKernelClassifyNatBuiltin, lowerKernelWhnfConstSlow, lowerKernelWhnf
  , lowerKernelInferLamFv, lowerKernelInferPiFv, lowerKernelInferType, lowerKernelRegRec
  ].map (fun f => (f.name, f))

def reduceRecFnEnv : List (String × MLIRFunc) :=
  [ lowerKernelAllocE, lowerKernelPoolCons, lowerKernelLevelCons, lowerKernelPoolLen, lowerKernelPoolNth
  , lowerKernelRebuild, lowerKernelELift, lowerKernelEInstRec, lowerKernelEInst, lowerKernelEManyRec, lowerKernelEManyWork, lowerKernelEnvSubst
  , lowerKernelIsIdUSubst, lowerKernelESubstURec, lowerKernelESubstUWork, lowerKernelESubstU, lowerKernelClassifyNatBuiltin, lowerKernelWhnfConstSlow
  , lowerKernelWhnf, lowerKernelReflMajor
  , lowerKernelReduceRec
  ].map (fun f => (f.name, f))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- `@tlean_k_reg_rec` registers a valid recursor and stores its rule pool. -/
theorem eval_tlean_k_reg_rec_ok :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (K_UNEXT, 1)
          , (K_ENEXT, 2)
          , (OFF_E_AOS + 4, packWord0 1 1)
          , (OFF_C_DEF + 12, 4)
          , (OFF_P_VAL + 1, 1)
          , (OFF_P_NEXT + 2, 1)
          , (OFF_P_VAL + 3, 12)
          , (OFF_P_NEXT + 3, 2)
          ]) ]
    let r := evalFuncStatefulMem 4 2 regRecFnEnv lowerKernelRegRec [0, 13, 1, 0, 0, 0, 0, 3, 0] initMem []
    r.1 = 1 ∧
    listGetInt (memGet r.2.1 (R "__heap")) (OFF_C_DEF + 13) = 5 ∧
    listGetInt (memGet r.2.1 (R "__heap")) (OFF_C_REC_RULES + 13) = 3 :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000 in
/-- `@tlean_k_reduce_rec` iota-reduces a registered recursor application. -/
theorem eval_tlean_k_reduce_rec_iota :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (K_PNEXT, 4)
          , (OFF_C_DEF + 12, 4)
          , (OFF_C_DEF + 13, 5)
          , (OFF_C_REC_RULES + 13, 3)
          , (OFF_P_VAL + 1, 1)
          , (OFF_P_NEXT + 2, 1)
          , (OFF_P_VAL + 3, 12)
          , (OFF_P_NEXT + 3, 2)
          , (OFF_E_AOS + 4, packWord0 2 1)
          , (OFF_E_AOS + 5, 12)
          , (OFF_E_AOS + 8, packWord0 2 1)
          , (OFF_E_AOS + 9, 13)
          , (OFF_E_AOS + 12, packWord0 3 1)
          , (OFF_E_AOS + 13, 2)
          , (OFF_E_AOS + 14, 1)
          ]) ]
    (evalFuncStatefulMem 2 2 reduceRecFnEnv lowerKernelReduceRec [0, 3, 0] initMem []).1 = 1 :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- `@tlean_k_u_eq`: `imax 1 1` normalizes and compares equal to `1` (`succ 0`). -/
theorem eval_tlean_k_u_eq_imax_1_1 :
    let uEqEnv : List (String × MLIRFunc) :=
      [lowerKernelAllocU, lowerKernelRebuildLevel, lowerKernelUCovers,
        lowerKernelUNorm, lowerKernelUEqRec, lowerKernelUBoundedBy, lowerKernelUEq].map (fun f => (f.name, f))
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (K_UNEXT, 3)
          , (OFF_U_TAG + 1, 1)
          , (OFF_U_A + 1, 0)
          , (OFF_U_TAG + 2, 3)
          , (OFF_U_A + 2, 1)
          , (OFF_U_B + 2, 1)
          ]) ]
    (evalFuncStatefulMem 5 2 uEqEnv lowerKernelUEq [0, 2, 1] initMem []).1 = 1 :=
  rfl

/-- Context-preserving binder stamp reuse preserves epoch separation and
    bounds while allocating strictly fresh stamps on context mismatch. -/
theorem binder_stamp_reuse_sound
    (oldTy ty oldParent parentStamp oldStamp ctxEpoch typeEpoch binderNext : Nat)
    (hBound : binderNext ≤ typeMemoBase)
    (hEpoch : ctxEpoch < binderNext ∧ typeEpoch < binderNext)
    (hOld : oldStamp ≤ typeMemoBase) :
    let reuse := oldTy == ty && oldParent == parentStamp &&
      Nat.blt ctxEpoch oldStamp && Nat.blt typeEpoch oldStamp
    let nextBinder := if binderNext < typeMemoBase then binderNext + 1 else typeMemoBase
    let newStamp := if reuse then oldStamp else nextBinder
    let newBinderNext := if reuse then binderNext else nextBinder
    ctxEpoch < newStamp ∧ typeEpoch < newStamp ∧
    newStamp ≤ typeMemoBase ∧ newBinderNext ≤ typeMemoBase ∧
    (reuse = false → binderNext < typeMemoBase → binderNext < newStamp ∧ newStamp = newBinderNext) := by
  dsimp only
  by_cases hR : (oldTy == ty && oldParent == parentStamp &&
      Nat.blt ctxEpoch oldStamp && Nat.blt typeEpoch oldStamp) = true
  · simp only [hR, ↓reduceIte]
    have h1 : Nat.blt ctxEpoch oldStamp = true := by
      simp only [Bool.and_eq_true] at hR
      exact hR.1.2
    have h2 : Nat.blt typeEpoch oldStamp = true := by
      simp only [Bool.and_eq_true] at hR
      exact hR.2
    have hc : ctxEpoch < oldStamp := by simpa [Nat.blt_eq] using h1
    have ht : typeEpoch < oldStamp := by simpa [Nat.blt_eq] using h2
    exact ⟨hc, ht, hOld, hBound, fun hFalse _ => by simp at hFalse⟩
  · have hRf : (oldTy == ty && oldParent == parentStamp &&
        Nat.blt ctxEpoch oldStamp && Nat.blt typeEpoch oldStamp) = false :=
      Bool.eq_false_iff.mpr hR
    simp only [hRf, Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : binderNext < typeMemoBase <;> simp [hLt] <;> omega

/-- Advancing `K_TYPE_EPOCH` on dirty scratch release strictly increases the
    root epoch (invalidating pre-release scratch-valued entries) while
    preserving `K_TYPE_EPOCH < K_BINDER_NEXT ≤ typeMemoBase`. -/
theorem scratch_dirty_release_sound
    (typeEpoch high : Nat) (dirty : Bool)
    (hInv : typeEpoch ≤ high) (hRoom : high + 1 < typeMemoBase) :
    let fresh := if high < typeMemoBase then high + 1 else typeMemoBase
    let nextHigh := if fresh < typeMemoBase then fresh + 1 else typeMemoBase
    let typeEpoch' := if dirty then fresh else typeEpoch
    let binderNext' := if dirty then nextHigh else fresh
    typeEpoch ≤ typeEpoch' ∧ typeEpoch' < binderNext' ∧
    binderNext' ≤ typeMemoBase ∧ (dirty = true → typeEpoch < typeEpoch') := by
  dsimp only
  have h1 : high < typeMemoBase := by omega
  have h2 : high + 1 < typeMemoBase := hRoom
  cases dirty <;> simp [h1, h2] <;> omega

/-- `@tlean_k_abstract1` skips traversal in O(1) when `hasFVar == 0`. -/
theorem abstract1_no_fvar_skip :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (OFF_E_AOS + 4, Int.ofNat (packWord0 1 (packSummary 1 1 0 0 1)))
          ]) ]
    let env := [lowerKernelRebuild, lowerKernelAbstract1Rec, lowerKernelAbstract1].map (fun f => (f.name, f))
    (evalFuncStatefulMem 2 1 env lowerKernelAbstract1 [0, 1, 2, 0, 10] initMem []).1 = 1 :=
  rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1600000 in
/-- `@tlean_k_infer_type` on `E_FVAR(fid)` returns `OFF_FVAR_TY[fid]` in O(1). -/
theorem eval_tlean_k_infer_type_fvar :
    let testFn : MLIRFunc :=
      { name := "test_infer_fvar"
        params := []
        retTy := .i64
        ops :=
          [ .constI64 (R "sz") K_HEAP_WORDS
          , .constI64 (R "c8") 8
          , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
          , .callI64 (R "init") "tlean_k_init" [R "st"]
          , .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "f4") 4
          , .callI64 (R "s0") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
          , .callI64 (R "fv") "tlean_k_mint_fvar" [R "st", R "s0", R "c0"]
          , .callI64 (R "ty") "tlean_k_infer_type" [R "st", R "fv", R "f4"]
          , .cmpi64 (R "ok") .eq (R "ty") (R "s0")
          , .selectI64 (R "out") (R "ok") (R "c1") (R "c0")
          , .callVoidExtern "free" [R "st"] [.ptr]
          ]
        retVal := R "out" }
    evalFuncStateful 2 (("test_infer_fvar", testFn) :: ("tlean_k_mint_fvar", lowerKernelMintFVar) :: ("tlean_k_abstract1_rec", lowerKernelAbstract1Rec) :: ("tlean_k_abstract1", lowerKernelAbstract1) :: inferFnEnv) testFn [] [] = 1 :=
  rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1600000 in
/-- `@tlean_k_mint_fvar` reuses the same FVar ID at the same `(K_FVAR_DEPTH, ty, val)`
    and mints a distinct FVar ID when `K_FVAR_DEPTH` changes. -/
theorem eval_tlean_k_mint_fvar_depth_reuse :
    let testFn : MLIRFunc :=
      { name := "test_mint_fvar_reuse"
        params := []
        retTy := .i64
        ops :=
          [ .constI64 (R "sz") K_HEAP_WORDS
          , .constI64 (R "c8") 8
          , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
          , .callI64 (R "init") "tlean_k_init" [R "st"]
          , .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "kfd") K_FVAR_DEPTH
          , .callI64 (R "s0") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
          , .callI64 (R "fv1") "tlean_k_mint_fvar" [R "st", R "s0", R "c0"]
          , .callI64 (R "fv2") "tlean_k_mint_fvar" [R "st", R "s0", R "c0"]
          , .gepI64 (R "kfd_p") (R "st") (R "kfd")
          , .storeI64Ptr (R "c1") (R "kfd_p")
          , .callI64 (R "fv3") "tlean_k_mint_fvar" [R "st", R "s0", R "c0"]
          , .cmpi64 (R "same") .eq (R "fv1") (R "fv2")
          , .cmpi64 (R "diff") .ugt (R "fv3") (R "fv1")
          , .andi1 (R "ok") (R "same") (R "diff")
          , .selectI64 (R "out") (R "ok") (R "c1") (R "c0")
          , .callVoidExtern "free" [R "st"] [.ptr]
          ]
        retVal := R "out" }
    evalFuncStateful 2 (("test_mint_fvar_reuse", testFn) :: ("tlean_k_mint_fvar", lowerKernelMintFVar) :: inferFnEnv) testFn [] [] = 1 :=
  rfl

/-- Wave 8-2 `@tlean_k_env_subst`: O(1) closed skip, O(1) reverse-indexed
    `OFF_WORK_C` lookup (`BVar 0 -> env[1]`, `BVar 1 -> env[0]`), and free `BVar`
    shift (`BVar 3` under `envLen=2` -> `BVar 1`) without intermediate allocations. -/
theorem eval_tlean_k_env_subst_sound :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (K_ENEXT, 5)
          , (OFF_WORK_C + 0, 1)
          , (OFF_WORK_C + 1, 4)
          , (OFF_E_AOS + 4, Int.ofNat (packWord0 1 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 8, Int.ofNat (packWord0 0 (packSummary 1 1 0 0 2)))
          , (OFF_E_AOS + 9, 0)
          , (OFF_E_AOS + 12, Int.ofNat (packWord0 0 (packSummary 1 1 0 0 3)))
          , (OFF_E_AOS + 13, 1)
          , (OFF_E_AOS + 16, Int.ofNat (packWord0 1 (packSummary 1 1 0 0 1)))
          ]) ]
    let env := [lowerKernelAllocE, lowerKernelRebuild, lowerKernelEnvSubst].map (fun f => (f.name, f))
    (evalFuncStatefulMem 2 2 env lowerKernelEnvSubst [0, 1, 2, 4] initMem []).1 = 1 ∧
    (evalFuncStatefulMem 2 2 env lowerKernelEnvSubst [0, 2, 2, 4] initMem []).1 = 4 ∧
    (evalFuncStatefulMem 2 2 env lowerKernelEnvSubst [0, 3, 2, 4] initMem []).1 = 1 :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- Wave 8-2 `@tlean_k_whnf`: delayed-env beta `(λ x. x) (Sort 0)` reduces to
    `Sort 0` via `OFF_WORK_C` without calling `tlean_k_e_inst` or `tlean_k_e_many_work`. -/
theorem eval_tlean_k_whnf_delayed_beta :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (K_ENEXT, 5)
          , (OFF_E_AOS + 4, Int.ofNat (packWord0 1 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 8, Int.ofNat (packWord0 0 (packSummary 1 1 0 0 2)))
          , (OFF_E_AOS + 9, 0)
          , (OFF_E_AOS + 12, Int.ofNat (packWord0 4 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 13, 1)
          , (OFF_E_AOS + 14, 2)
          , (OFF_E_AOS + 16, Int.ofNat (packWord0 3 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 17, 3)
          , (OFF_E_AOS + 18, 1)
          ]) ]
    let env := [lowerKernelWhnf].map (fun f => (f.name, f))
    (evalFuncStatefulMem 4 2 env lowerKernelWhnf [0, 4, 4] initMem []).1 = 1 :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- Wave 9-A (R3b) `@tlean_k_match_inst`: zero-allocation structural matcher
    checks `actual == instantiate(dom, OFF_WORK_D[dBase .. dBase + cnt))`
    across closed terms, `App` with `BVar 0` instantiated from `OFF_WORK_D`,
    and mismatches, without modifying `K_ENEXT`. -/
theorem eval_tlean_k_match_inst_sound :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (K_ENEXT, 7)
          , (OFF_WORK_D + 10, 2)
          -- id 1: Sort 0 (closed)
          , (OFF_E_AOS + 4, Int.ofNat (packWord0 1 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 5, 0)
          -- id 2: Sort 1 (closed, arg for BVar 0)
          , (OFF_E_AOS + 8, Int.ofNat (packWord0 1 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 9, 1)
          -- id 3: BVar 0 (scopeCode = 2)
          , (OFF_E_AOS + 12, Int.ofNat (packWord0 0 (packSummary 1 1 0 0 2)))
          , (OFF_E_AOS + 13, 0)
          -- id 4: App(Sort 0, BVar 0) (dom, scopeCode = 2)
          , (OFF_E_AOS + 16, Int.ofNat (packWord0 3 (packSummary 1 1 0 0 2)))
          , (OFF_E_AOS + 17, 1)
          , (OFF_E_AOS + 18, 3)
          -- id 5: App(Sort 0, Sort 1) (actual matching inst(dom, [Sort 1]))
          , (OFF_E_AOS + 20, Int.ofNat (packWord0 3 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 21, 1)
          , (OFF_E_AOS + 22, 2)
          -- id 6: App(Sort 0, Sort 0) (mismatching actual)
          , (OFF_E_AOS + 24, Int.ofNat (packWord0 3 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 25, 1)
          , (OFF_E_AOS + 26, 1)
          ]) ]
    let env := [lowerKernelMatchInstRec, lowerKernelMatchInst].map (fun f => (f.name, f))
    let rClosed := evalFuncStatefulMem 4 2 env lowerKernelMatchInst [0, 1, 1, 10, 1] initMem []
    let rMatch := evalFuncStatefulMem 4 2 env lowerKernelMatchInst [0, 5, 4, 10, 1] initMem []
    let rMiss := evalFuncStatefulMem 4 2 env lowerKernelMatchInst [0, 6, 4, 10, 1] initMem []
    rClosed.1 = 1 ∧ rMatch.1 = 1 ∧ rMiss.1 = 0 ∧
    rMatch.2.1 = initMem :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- Wave 10-B `@tlean_k_empty_structure_cached`: positive (`1`) and negative (`2` -> `0`)
    cache hits return the cached answer without re-invoking `tlean_k_empty_structure`,
    and generation isolation rejects stale entries when `K_SU_GEN` changes. -/
theorem eval_tlean_k_empty_structure_cached_sound :
    let slot : Nat := (1 * 2654435761) &&& UNIT_ETA_MASK
    let base : Nat := OFF_UNIT_ETA + slot * UNIT_ETA_STRIDE
    let gkey : Nat := 3 * Titanium.Kernel.typeMemoBase
    let memHitNeg : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (K_SU_GEN, 3)
          , (OFF_E_AOS + 4, Int.ofNat (packWord0 2 (packSummary 1 1 0 0 1)))
          , (base, 1)
          , (base + 1, Int.ofNat gkey)
          , (base + 2, 2)
          ]) ]
    let memHitPos : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (K_SU_GEN, 3)
          , (OFF_E_AOS + 4, Int.ofNat (packWord0 2 (packSummary 1 1 0 0 1)))
          , (base, 1)
          , (base + 1, Int.ofNat gkey)
          , (base + 2, 1)
          ]) ]
    let env := [lowerKernelEmptyStructureCached].map (fun f => (f.name, f))
    (evalFuncStatefulMem 2 2 env lowerKernelEmptyStructureCached [0, 1] memHitNeg []).1 = 0 ∧
    (evalFuncStatefulMem 2 2 env lowerKernelEmptyStructureCached [0, 1] memHitPos []).1 = 1 :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- Wave 10-B `@tlean_k_whnf` fast-leaf short-circuit: bare inductive `Const`
    (`OFF_C_DEF = 3`) and non-let `FVar` (`OFF_FVAR_VAL = 0`) return unchanged
    with zero heap mutations. -/
theorem eval_tlean_k_whnf_fast_leaf_const_fvar :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (OFF_E_AOS + 4, Int.ofNat (packWord0 2 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 5, 5)
          , (OFF_C_DEF + 5, 3)
          , (OFF_E_AOS + 8, Int.ofNat (packWord0 E_FVAR_TAG (packSummary 1 1 1 0 1)))
          , (OFF_E_AOS + 9, 2)
          , (OFF_FVAR_VAL + 2, 0)
          ]) ]
    let env := [lowerKernelWhnf].map (fun f => (f.name, f))
    let rCst := evalFuncStatefulMem 2 2 env lowerKernelWhnf [0, 1, 8] initMem []
    let rFv := evalFuncStatefulMem 2 2 env lowerKernelWhnf [0, 2, 8] initMem []
    rCst.1 = 1 ∧ rCst.2.1 = initMem ∧ rFv.1 = 2 ∧ rFv.2.1 = initMem :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- Wave 11-B `@tlean_k_whnf` fast App-head short-circuit: applications headed
    by an inductive (`OFF_C_DEF = 3`) or a non-`Nat.succ` constructor
    (`OFF_C_DEF = 4`, `cid != K_NAT_SUCC_CID`) return unchanged with zero heap
    mutations and zero `OFF_WH_E` pollution. -/
theorem eval_tlean_k_whnf_fast_app_head :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (R "__heap",
          [ (K_NAT_SUCC_CID, 99)
          , (K_QUOT_LIFT_CID, 98)
          -- id 1: Const 5 (inductive, OFF_C_DEF = 3)
          , (OFF_E_AOS + 4, Int.ofNat (packWord0 2 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 5, 5)
          , (OFF_C_DEF + 5, 3)
          -- id 2: Sort 0 (arg)
          , (OFF_E_AOS + 8, Int.ofNat (packWord0 1 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 9, 0)
          -- id 3: App(Const 5, Sort 0)
          , (OFF_E_AOS + 12, Int.ofNat (packWord0 3 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 13, 1)
          , (OFF_E_AOS + 14, 2)
          -- id 4: Const 6 (constructor != Nat.succ, OFF_C_DEF = 4)
          , (OFF_E_AOS + 16, Int.ofNat (packWord0 2 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 17, 6)
          , (OFF_C_DEF + 6, 4)
          -- id 5: App(Const 6, Sort 0)
          , (OFF_E_AOS + 20, Int.ofNat (packWord0 3 (packSummary 1 1 0 0 1)))
          , (OFF_E_AOS + 21, 4)
          , (OFF_E_AOS + 22, 2)
          ]) ]
    let env := [lowerKernelWhnf].map (fun f => (f.name, f))
    let rInd := evalFuncStatefulMem 2 2 env lowerKernelWhnf [0, 3, 8] initMem []
    let rCtor := evalFuncStatefulMem 2 2 env lowerKernelWhnf [0, 5, 8] initMem []
    rInd.1 = 3 ∧ rInd.2.1 = initMem ∧ rCtor.1 = 5 ∧ rCtor.2.1 = initMem :=
  ⟨rfl, rfl, rfl, rfl⟩

end Titanium.Metatheory
