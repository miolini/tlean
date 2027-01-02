import Titanium.Codegen.MLIR
import Titanium.Kernel.TypeCheck

namespace Titanium.Codegen

open Titanium.Kernel

private abbrev R := Reg.named

/-!
## Heap Layout Constants (`calloc(666000000, 8)` = ~5.3 GB virtual, demand-paged)
-/
def K_ERR : Nat := 0
def K_UNEXT : Nat := 1
def K_ENEXT : Nat := 2
def K_PNEXT : Nat := 3
def K_CNEXT : Nat := 4
def K_QUOT_INIT : Nat := 5
def K_NAT_CID : Nat := 6
def K_STR_CID : Nat := 7
def K_EQ_CID : Nat := 8
def K_QUOT_CID : Nat := 9
def K_QUOT_MK_CID : Nat := 10
def K_QUOT_LIFT_CID : Nat := 11
def K_NAT_ZERO_CID : Nat := 12
def K_NAT_SUCC_CID : Nat := 13
def K_NAT_ADD_CID : Nat := 14
def K_CTX_LEN : Nat := 15
def K_WORK_SP : Nat := 16
def K_BOOL_REC_CID : Nat := 17
def K_BOOL_FALSE_CID : Nat := 18
def K_BOOL_TRUE_CID : Nat := 19
def K_NO_TY_CACHE : Nat := 20
def K_SU_GEN : Nat := 21
def K_ZONK_GEN : Nat := 22
def K_NAT_MUL_CID : Nat := 23
def K_NAT_SUB_CID : Nat := 24
def K_NAT_DIV_CID : Nat := 25
def K_NAT_MOD_CID : Nat := 26
def K_NAT_POW_CID : Nat := 27
def K_NAT_BEQ_CID : Nat := 28
def K_NAT_BLE_CID : Nat := 29
def K_TYPE_EPOCH : Nat := 30
def K_EQ_REFL_CID : Nat := 31
/-- Zero uses the regular heap layout. A stream may restrict direct-mapped
    memoization to a prefix. All tags, fuel and context checks stay in place. -/
def K_EXPORT_MASK : Nat := 32
def K_QUOT_IND_CID : Nat := 33
def K_GROUP : Nat := 34
def K_BINDER_NEXT : Nat := 35
def K_WH_TRIPS : Nat := 36
def K_NAT_SHL_CID : Nat := 37
def K_NAT_SHR_CID : Nat := 38
def K_OCC_VISIT : Nat := 39
def K_NAT_LAND_CID : Nat := 40
def K_NAT_LOR_CID : Nat := 41
def K_NAT_XOR_CID : Nat := 42
def K_LET_EAGER : Nat := 43
def K_LET_TRIAL : Nat := 44
def K_LET_PROOF : Nat := 45
def K_ERR_SRC : Nat := 83600080
def K_SCRATCH_DIRTY : Nat := 83600081
def K_CTX_EPOCH : Nat := 83600082
def K_SPINE_SP : Nat := 83600083
def K_SPINE_TAIL : Nat := 83600084
def K_MANY_ID : Nat := 83600085
def K_UPARAM_BIT_NEXT : Nat := 83600086
def K_COMMITTED_MARK : Nat := 46
def K_FVAR_NEXT : Nat := 47
def K_FVAR_DEPTH : Nat := 48
def K_COMMIT_NEXT : Nat := 49
def K_DEQ_EXHAUST : Nat := 50
def K_CTX_MAX_READ : Nat := 51
def K_CLO_NEXT : Nat := 52
def K_CFRAME_NEXT : Nat := 53
def K_CSLOT_NEXT : Nat := 54
def K_CLVL_NEXT : Nat := 55
def K_LCTX_NEXT : Nat := 56
def K_WSP_SP : Nat := 57
def K_CLO_EPOCH : Nat := 58
def K_CLO_OVERFLOW : Nat := 59
def K_CLO_TYPE_SORT_U : Nat := 60
def K_WENV_VAL_NEXT : Nat := 61
def K_WENV_META_NEXT : Nat := 62
def K_WENV_GEN : Nat := 63
def K_WENV_DEPTH : Nat := 64
def K_WENV_STAMP : Nat := 65
def K_FV_FRAME_SP : Nat := 66
def K_CUR_FV_BASE : Nat := 67
def K_CUR_FV_CNT : Nat := 68
def K_CUR_FV_MKEY : Nat := 69
def K_NBE_INFO_PTR : Nat := 70
def K_NBE_STATE_PTR : Nat := 71
def FV_FRAME_CAP : Nat := 65536
def OFF_FV_FRAME : Nat := 348000000
def BVAR0_CACHE_CAP : Nat := 32768
def BVAR0_CACHE_MASK : Nat := 32767
def OFF_BVAR0_CACHE : Nat := 348100000

/-- Wave 13-2 tagged lazy spine thunk encoding and sub-arena offsets
    matching `Titanium.Kernel.WhnfThunk` inside `[300M .. 329.88M) <= 332M`. -/
def THUNK_BIT : Nat := 9223372036854775808
def THUNK_MAX_CANON : Nat := 9223372036854775807
def THUNK_LOW32_MASK : Nat := 4294967295
def WENV_VAL_CAP : Nat := 12582912
def OFF_WENV_VAL : Nat := 300000000
def OFF_WENV_MEMO : Nat := 312582912
def OFF_WENV_WH_MEMO : Nat := OFF_WENV_MEMO
def WENV_WH_MASK : Nat := 65535
def OFF_WENV_MAT_MEMO : Nat := 313200000
def WENV_MAT_MASK : Nat := 65535
def WENV_META_CAP : Nat := 1048576
def WENV_META_STRIDE : Nat := 4
def OFF_WENV_META : Nat := 325165824
def L2_SCRATCH_WH_CAP : Nat := 131072
def L2_SCRATCH_WH_BUCKETS_MASK : Nat := 65535
def L2_SCRATCH_WH_STRIDE : Nat := 4
def OFF_L2_SCRATCH_WH : Nat := 329360128

def U_CAP : Nat := 33554432
def OFF_U_TAG : Nat := 678000000
def OFF_U_A : Nat := OFF_U_TAG + U_CAP
def OFF_U_B : Nat := OFF_U_A + U_CAP
def OFF_U_DEF : Nat := OFF_U_B + U_CAP

def E_CAP : Nat := 260046848
def E_COMMIT_CAP : Nat := 140000000
def E_SCRATCH_BASE : Nat := 140000000
def ND_SCRATCH_HIGH_WATERMARK : Nat := 1048576
def ND_FVAR_HIGH_WATERMARK : Nat := 262144
def E_AOS_STRIDE : Nat := 4
def E_TAG_BITS : Nat := 16
def E_TAG_MASK : Nat := 65535
def E_DEF_SHIFT : Nat := 16
def E_ALLOC_FLAG : Nat := 65536
def E_FVAR_TAG : Nat := 11
def E_HAS_FVAR_FLAG : Nat := 262144
def E_HAS_UPARAM_FLAG : Nat := 524288
def E_SCOPE_SHIFT : Nat := E_DEF_SHIFT + 4
def OFF_E_AOS : Nat := OFF_U_DEF + U_CAP
def OFF_E_TY_CACHE : Nat := OFF_E_AOS + E_CAP * E_AOS_STRIDE
/-- Legacy field selector tokens for wrapper dispatch into `OFF_E_AOS`.
    No SoA arrays are allocated at these values. -/
def OFF_E_TAG : Nat := OFF_E_AOS
def OFF_E_A : Nat := OFF_E_AOS + 1
def OFF_E_B : Nat := OFF_E_AOS + 2
def OFF_E_C : Nat := OFF_E_AOS + 3
def OFF_E_DEF : Nat := OFF_E_AOS + 4

def packWord0 (tag defSummary : Nat) : Nat :=
  defSummary * 65536 + tag % 65536

def unpackTag (w : Nat) : Nat := w % 65536
def unpackDef (w : Nat) : Nat := w / 65536

def packSummary (alloc constBound hasFVar hasLevelParam scopeCode : Nat) : Nat :=
  alloc % 2 + (constBound % 2) * 2 + (hasFVar % 2) * 4 + (hasLevelParam % 2) * 8 + scopeCode * 16

def unpackAlloc (s : Nat) : Nat := s % 2
def unpackConstBound (s : Nat) : Nat := (s / 2) % 2
def unpackHasFVar (s : Nat) : Nat := (s / 4) % 2
def unpackHasLevelParam (s : Nat) : Nat := (s / 8) % 2
def unpackScopeCode (s : Nat) : Nat := s / 16

def C_CAP : Nat := 2097152
def OFF_C_DEF : Nat := 40000000
def OFF_C_TY : Nat := 42100000
def OFF_C_VAL : Nat := 44200000
def OFF_C_UPARAMS : Nat := 46300000
def OFF_C_NPARAMS : Nat := 48400000
def OFF_C_IND_NP : Nat := 50500000
def OFF_C_CTORS : Nat := 52600000
def OFF_C_STRUCT : Nat := 54700000
def OFF_C_SFIELDS : Nat := 56800000
def OFF_C_ISPROP : Nat := 58900000
def OFF_C_NUMCTORS : Nat := 61000000
/-- Kind 2 never carries an inductive constructor count. Keep checked
    legacy theorem payloads separate from definition metadata. -/
def OFF_CHECKED_THEOREM : Nat := OFF_C_NUMCTORS
def OFF_C_REC_NP : Nat := 63100000
def OFF_C_REC_NMOT : Nat := 65200000
def OFF_C_REC_NMIN : Nat := 67300000
def OFF_C_REC_NIDX : Nat := 69400000
def OFF_C_REC_RULES : Nat := 71500000

/-- Disjoint declaration kinds share columns. The type header owns
    the group and variance slots. Only constructor IDs carry an owner
    and ordinal. A recursor holds its private pending rules and the
    parameter count of its major until publication. -/
def OFF_IND_GROUP : Nat := OFF_C_REC_NIDX
def OFF_IND_POSITIVE : Nat := OFF_C_REC_NMOT
def OFF_CTOR_OWNER : Nat := OFF_C_CTORS
def OFF_CTOR_INDEX : Nat := OFF_C_REC_NMIN
def OFF_REC_PENDING : Nat := OFF_C_SFIELDS
def OFF_REC_MAJOR_PARAMS : Nat := OFF_C_IND_NP

def P_CAP : Nat := 67108864
def OFF_P_VAL : Nat := 500000000
def OFF_P_NEXT : Nat := 567108864

def OCC_CAP : Nat := 4096
def OFF_OCC_VISIT : Nat := 74000000
def OFF_OCC_NODE : Nat := OFF_OCC_VISIT + OCC_CAP
def OFF_OCC_FUEL : Nat := OFF_OCC_NODE + OCC_CAP
def OFF_C_NAT_BUILTIN : Nat := 74100000

def MANY_MEMO_BUCKETS : Nat := 524288
def MANY_MEMO_BUCKET_MASK : Nat := 524287
def MANY_MEMO_BUCKET_WORDS : Nat := 4
def OFF_MANY_MEMO : Nat := 96000000

def UNIT_ETA_CAP : Nat := 4096
def UNIT_ETA_MASK : Nat := 4095
def UNIT_ETA_STRIDE : Nat := 3
def OFF_UNIT_ETA : Nat := 77210000

def CANON_BVAR_CAP : Nat := 64
def OFF_CANON_BVAR : Nat := 77300000
def CANON_SORT_CAP : Nat := 4
def OFF_CANON_SORT : Nat := 77300064

def CTX_CAP : Nat := streamBinderDepth
def OFF_CTX_TY : Nat := 77587712
def OFF_CTX_STAMP : Nat := 77662000
def OFF_CTX_PARENT : Nat := 77670200
def BINDER_MEMO_CAP : Nat := 4096
def BINDER_MEMO_MASK : Nat := 4095
def BINDER_MEMO_STRIDE : Nat := 3
def OFF_BINDER_MEMO : Nat := 77680000

def WORK_CAP : Nat := 16384
def OFF_WORK_A : Nat := 77595904
def OFF_WORK_B : Nat := 77612288
def OFF_WORK_C : Nat := 77628672
def OFF_WORK_D : Nat := 77645056

def K_SCRATCH_BASE : Nat := 77700000

def DEQ_CAP : Nat := 2097152
def DEQ_MASK : Nat := 2097151
def OFF_DEQ_E1 : Nat := 30000000
def OFF_DEQ_E2 : Nat := OFF_DEQ_E1 + DEQ_CAP
def OFF_DEQ_CLEN : Nat := OFF_DEQ_E2 + DEQ_CAP
def OFF_DEQ_RES : Nat := OFF_DEQ_CLEN + DEQ_CAP

def SU_CAP : Nat := 4194304
def SU_MASK : Nat := 4194303
def OFF_SU_E : Nat := 278500000
def OFF_SU_UP : Nat := OFF_SU_E + 1
def OFF_SU_LV : Nat := OFF_SU_E + 2
def OFF_SU_GEN : Nat := OFF_SU_E + 3
def OFF_SU_RES : Nat := OFF_SU_E + 4

/-- ReducibilityHints height encoding (`OFF_C_HEIGHT`, size `C_CAP`):
    `0` = non-def / unannotated legacy export, `1` = `opaque`,
    `min (d + 2) 999999999` = `regular d`, `1000000000` = `abbrev`. -/
def HINT_ABBREV_HEIGHT : Nat := 1000000000
def OFF_C_HEIGHT : Nat := 129000000

/-- Parse-time 64-bit `uParamMask` tables inside `[131.2M .. 278M) < 300M < OFF_EXP_E_MAP`:
    bits `0..62` map the first 63 universe parameter names injectively; bit `63`
    (`UPARAM_OVERFLOW_BIT`) forces exact fallback to `tlean_nd_scope_slow`. -/
def OFF_U_PARAM_BIT : Nat := 131200000
def U_UMASK_CAP : Nat := 4194304
def OFF_U_UMASK : Nat := 133400000
def OFF_E_UMASK : Nat := 138000000
def UPARAM_OVERFLOW_BIT : Nat := 9223372036854775808
def UPARAM_VALID_MASK : Nat := 9223372036854775807

/-- Wave 11-B / Wave 12 zero-allocation closure checker arenas inside
    `[300M .. 346.66M) < OFF_EXP_E_MAP (360M)`, leaving `K_HEAP_WORDS` unchanged. -/
def OFF_CLO_BASE : Nat := 300000000
def CLO_CAP : Nat := 4194304
def CLO_STRIDE : Nat := 4
def OFF_CLO_AOS : Nat := OFF_CLO_BASE
def CFRAME_CAP : Nat := 2097152
def CFRAME_STRIDE : Nat := 4
def OFF_CFRAME_AOS : Nat := OFF_CLO_AOS + CLO_CAP * CLO_STRIDE
def CSLOT_CAP : Nat := 8388608
def OFF_CSLOT : Nat := OFF_CFRAME_AOS + CFRAME_CAP * CFRAME_STRIDE
def CLVL_CAP : Nat := 524288
def CLVL_STRIDE : Nat := 2
def OFF_CLVL_AOS : Nat := OFF_CSLOT + CSLOT_CAP
def CLVL_MEMO_CAP : Nat := 131072
def CLVL_MEMO_MASK : Nat := 131071
def CLVL_MEMO_STRIDE : Nat := 2
def OFF_CLVL_MEMO : Nat := OFF_CLVL_AOS + CLVL_CAP * CLVL_STRIDE
def LCTX_CAP : Nat := 262144
def LCTX_STRIDE : Nat := 4
def OFF_LCTX_AOS : Nat := OFF_CLVL_MEMO + CLVL_MEMO_CAP * CLVL_MEMO_STRIDE
def WSP_CAP : Nat := 262144
def OFF_WSP : Nat := OFF_LCTX_AOS + LCTX_CAP * LCTX_STRIDE
def CDAG_CAP : Nat := 262144
def CDAG_MASK : Nat := 262143
def CDAG_STRIDE : Nat := 4
def OFF_CDAG_MEMO : Nat := OFF_WSP + WSP_CAP
def CDEQ_CAP : Nat := 262144
def CDEQ_MASK : Nat := 262143
def CDEQ_STRIDE : Nat := 4
def OFF_CDEQ_MEMO : Nat := OFF_CDAG_MEMO + CDAG_CAP * CDAG_STRIDE
def OFF_CMAT : Nat := OFF_CDEQ_MEMO + CDEQ_CAP * CDEQ_STRIDE
def CWHNF_CAP : Nat := 65536
def CWHNF_MASK : Nat := 65535
def CWHNF_STRIDE : Nat := 2
def OFF_CWHNF_MEMO : Nat := OFF_CMAT + CLO_CAP
def CPROJ_CAP : Nat := 65536
def CPROJ_MASK : Nat := 65535
def CPROJ_STRIDE : Nat := 4
def OFF_CPROJ_MEMO : Nat := OFF_CWHNF_MEMO + CWHNF_CAP * CWHNF_STRIDE
def CSUBST_CAP : Nat := 65536
def CSUBST_MASK : Nat := 65535
def CSUBST_STRIDE : Nat := 4
def OFF_CSUBST_MEMO : Nat := OFF_CPROJ_MEMO + CPROJ_CAP * CPROJ_STRIDE
def OFF_CLO_END : Nat := OFF_CSUBST_MEMO + CSUBST_CAP * CSUBST_STRIDE

def LOCAL_SLOT_BASE : Nat := 1073741824

def CLO_EXPR : Nat := 0
def CLO_PI : Nat := 1
def CLO_SORT : Nat := 2
def CLO_CONST : Nat := 3
def CLO_PROJ : Nat := 4
def CLO_LVAR : Nat := 5

def EI_CAP : Nat := 1048576
def EI_MASK : Nat := 1048575

/-- Slot selection is independent of the subsequent full key comparison.
    The same subexpression at different traversal depths can have different fuel. -/
def TRANSFORM_FUEL_MIX : Nat := 2246822519

/-- Structural word xor for the slot specification. -/
def transformXor : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y =>
    (x % 2 + y % 2) % 2 + 2 * transformXor k (x / 2) (y / 2)

def transformSlot (base fuel capacity : Nat) : Nat :=
  transformXor 64 base (fuel * TRANSFORM_FUEL_MIX) % capacity

def OFF_REBUILD : Nat := 106000000
def REBUILD_CAP : Nat := 16777216
def REBUILD_BUCKETS : Nat := 8388608
def REBUILD_BUCKETS_SMALL : Nat := 262144
def REBUILD_BUCKETS_MED : Nat := 524288
def REBUILD_BUCKET_MASK_SMALL : Nat := 262143
def REBUILD_BUCKET_MASK_MED : Nat := 524287
def REBUILD_BUCKET_MASK_LARGE : Nat := 8388607
def REBUILD_BUCKET_MASK : Nat := 262143
def OFF_LEVEL_CELL : Nat := 670000000
def LEVEL_CELL_CAP : Nat := 1048576
def EL_CAP : Nat := 262144
def EL_MASK : Nat := 262143
def OFF_EL_E : Nat := 672000000
def OFF_EL_CUT : Nat := OFF_EL_E + 1
def OFF_EL_DEL : Nat := OFF_EL_E + 2
def OFF_EL_GEN : Nat := OFF_EL_E + 3
def OFF_EL_RES : Nat := OFF_EL_E + 4

def IF_CAP : Nat := 262144
def IF_MASK : Nat := 262143
def OFF_IF_E : Nat := 675000000
def OFF_IF_GEN : Nat := OFF_IF_E + 1
def OFF_IF_RES : Nat := OFF_IF_E + 2

def ZK_CAP : Nat := 262144
def ZK_MASK : Nat := 262143
def OFF_ZK_E : Nat := 676000000
def OFF_ZK_NL : Nat := 676262144
def OFF_ZK_GEN : Nat := 676524288
def OFF_ZK_RES : Nat := 676786432

def OFF_LEVEL_REBUILD : Nat := OFF_E_TY_CACHE + E_CAP
def LEVEL_REBUILD_CAP : Nat := 65536
def OFF_STRING_EDGE : Nat := OFF_LEVEL_REBUILD + LEVEL_REBUILD_CAP
def STRING_EDGE_CAP : Nat := 16777216
def WH_CAP : Nat := 1048576
def WH_STREAM_CAP : Nat := 16777216
def WH_MASK : Nat := WH_CAP - 1
def OFF_WH_E : Nat := OFF_STRING_EDGE + STRING_EDGE_CAP
def OFF_WH_GEN : Nat := OFF_WH_E + 1
def OFF_WH_RES : Nat := OFF_WH_E + 2
def FVAR_CAP : Nat := 4194304
def OFF_FVAR_TY : Nat := OFF_WH_E + WH_CAP * resultWords
def OFF_FVAR_VAL : Nat := OFF_FVAR_TY + FVAR_CAP
def FVAR_MEMO_CAP : Nat := 524288
def FVAR_MEMO_MASK : Nat := FVAR_MEMO_CAP - 1
def FVAR_MEMO_STRIDE : Nat := 5
def OFF_FVAR_MEMO : Nat := OFF_FVAR_VAL + FVAR_CAP
def OFF_EI_E : Nat := 100000000
def OFF_EI_VAL : Nat := OFF_EI_E + 1
def OFF_EI_IDX : Nat := OFF_EI_E + 2
def OFF_EI_GEN : Nat := OFF_EI_E + 3
def OFF_EI_RES : Nat := OFF_EI_E + 4
def K_HEAP_WORDS : Nat := OFF_FVAR_MEMO + FVAR_MEMO_CAP * FVAR_MEMO_STRIDE

/-- The arithmetic suffix and the second row array exist only in the
    export allocation. The layout theorem checks their boundary. -/
def OFF_STREAM_WH : Nat :=
  K_HEAP_WORDS + (limbLimit + 1) * 6 + limbRunSlots * 2 + 1 + magIndexSlots + magPayloadWords

private def stLoadConst (dst : Reg) (off : Nat) (tid : Nat) : List MLIROp :=
  [ .constI64 (.tmp tid) off
  , .gepI64 (.tmp (tid + 1)) (R "st") (.tmp tid)
  , .loadI64Ptr dst (.tmp (tid + 1))
  ]

/-- Use the same depth for streamed types, values and recursor headers. -/
def lowerInferenceDepth (legacy : Reg) : List MLIROp :=
  stLoadConst (R "streamMask") K_EXPORT_MASK 9010 ++
  [ .cmpi64 (R "inStream") .ugt (R "streamMask") (R "c0")
  , .constI64 (R "termDepth") streamTermDepth
  , .selectI64 (R "inferFuel") (R "inStream") (R "termDepth") legacy ]

private def stStoreConst (off : Nat) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (.tmp tid) off
  , .gepI64 (.tmp (tid + 1)) (R "st") (.tmp tid)
  , .storeI64Ptr val (.tmp (tid + 1))
  ]

private def stLoadExprWord (dst : Reg) (wordOff : Nat) (idx : Reg) (tid : Nat) : List MLIROp :=
  let m := 8000000 + tid * 16
  [ .constI64 (.tmp m) OFF_E_AOS
  , .gepI64 (.tmp (m + 5)) (R "st") (.tmp m)
  , .constI64 (.tmp (m + 1)) 2
  , .shli64 (.tmp (m + 2)) idx (.tmp (m + 1))
  , .gepI64 (.tmp (m + 3)) (.tmp (m + 5)) (.tmp (m + 2))
  ] ++
  (if wordOff == 0 then
    [ .loadI64Ptr dst (.tmp (m + 3)) ]
  else
    [ .constI64 (.tmp (m + 6)) wordOff
    , .gepI64 (.tmp (m + 4)) (.tmp (m + 3)) (.tmp (m + 6))
    , .loadI64Ptr dst (.tmp (m + 4)) ])

private def stStoreExprWord (wordOff : Nat) (idx val : Reg) (tid : Nat) : List MLIROp :=
  let m := 8000000 + tid * 16
  [ .constI64 (.tmp m) OFF_E_AOS
  , .gepI64 (.tmp (m + 5)) (R "st") (.tmp m)
  , .constI64 (.tmp (m + 1)) 2
  , .shli64 (.tmp (m + 2)) idx (.tmp (m + 1))
  , .gepI64 (.tmp (m + 3)) (.tmp (m + 5)) (.tmp (m + 2))
  ] ++
  (if wordOff == 0 then
    [ .storeI64Ptr val (.tmp (m + 3)) ]
  else
    [ .constI64 (.tmp (m + 6)) wordOff
    , .gepI64 (.tmp (m + 4)) (.tmp (m + 3)) (.tmp (m + 6))
    , .storeI64Ptr val (.tmp (m + 4)) ])

private def stRowPtr (dst : Reg) (baseOff : Nat) (idx : Reg) (tid : Nat) : List MLIROp :=
  let m := 9000000 + tid * 16
  [ .constI64 (.tmp m) baseOff
  , .gepI64 (.tmp (m + 1)) (R "st") (.tmp m)
  , .gepI64 dst (.tmp (m + 1)) idx
  ]

private def stLoadRowWord (dst ptr : Reg) (wordOff : Nat) (tid : Nat) : List MLIROp :=
  let m := 9000000 + tid * 16 + 4
  if wordOff == 0 then
    [ .loadI64Ptr dst ptr ]
  else
    [ .constI64 (.tmp m) wordOff
    , .gepI64 (.tmp (m + 1)) ptr (.tmp m)
    , .loadI64Ptr dst (.tmp (m + 1))
    ]

private def stStoreRowWord (ptr : Reg) (wordOff : Nat) (val : Reg) (tid : Nat) : List MLIROp :=
  let m := 9000000 + tid * 16 + 8
  if wordOff == 0 then
    [ .storeI64Ptr val ptr ]
  else
    [ .constI64 (.tmp m) wordOff
    , .gepI64 (.tmp (m + 1)) ptr (.tmp m)
    , .storeI64Ptr val (.tmp (m + 1))
    ]

private def stLoadArr (dst : Reg) (baseOff : Nat) (idx : Reg) (tid : Nat) : List MLIROp :=
  if baseOff == OFF_E_TAG then
    let m := 8000000 + tid * 16 + 8
    stLoadExprWord (.tmp m) 0 idx tid ++
    [ .constI64 (.tmp (m + 1)) E_TAG_MASK
    , .andi64 dst (.tmp m) (.tmp (m + 1))
    ]
  else if baseOff == OFF_E_A then
    stLoadExprWord dst 1 idx tid
  else if baseOff == OFF_E_B then
    stLoadExprWord dst 2 idx tid
  else if baseOff == OFF_E_C then
    stLoadExprWord dst 3 idx tid
  else if baseOff == OFF_E_DEF then
    let m := 8000000 + tid * 16 + 8
    stLoadExprWord (.tmp m) 0 idx tid ++
    [ .constI64 (.tmp (m + 1)) E_DEF_SHIFT
    , .shrui64 dst (.tmp m) (.tmp (m + 1))
    ]
  else
    [ .constI64 (.tmp tid) baseOff
    , .addi64 (.tmp (tid + 1)) (.tmp tid) idx
    , .gepI64 (.tmp (tid + 2)) (R "st") (.tmp (tid + 1))
    , .loadI64Ptr dst (.tmp (tid + 2))
    ]

private def stStoreArr (baseOff : Nat) (idx val : Reg) (tid : Nat) : List MLIROp :=
  if baseOff == OFF_E_A then
    stStoreExprWord 1 idx val tid
  else if baseOff == OFF_E_B then
    stStoreExprWord 2 idx val tid
  else if baseOff == OFF_E_C then
    stStoreExprWord 3 idx val tid
  else
    [ .constI64 (.tmp tid) baseOff
    , .addi64 (.tmp (tid + 1)) (.tmp tid) idx
    , .gepI64 (.tmp (tid + 2)) (R "st") (.tmp (tid + 1))
    , .storeI64Ptr val (.tmp (tid + 2))
    ]

private def stLoadStride (dst : Reg) (baseOff stride wordOff : Nat) (idx : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (.tmp tid) (baseOff + wordOff)
  , .constI64 (.tmp (tid + 1)) stride
  , .mulI64 (.tmp (tid + 2)) idx (.tmp (tid + 1))
  , .addi64 (.tmp (tid + 3)) (.tmp tid) (.tmp (tid + 2))
  , .gepI64 (.tmp (tid + 4)) (R "st") (.tmp (tid + 3))
  , .loadI64Ptr dst (.tmp (tid + 4))
  ]

private def stStoreStride (baseOff stride wordOff : Nat) (idx val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (.tmp tid) (baseOff + wordOff)
  , .constI64 (.tmp (tid + 1)) stride
  , .mulI64 (.tmp (tid + 2)) idx (.tmp (tid + 1))
  , .addi64 (.tmp (tid + 3)) (.tmp tid) (.tmp (tid + 2))
  , .gepI64 (.tmp (tid + 4)) (R "st") (.tmp (tid + 3))
  , .storeI64Ptr val (.tmp (tid + 4))
  ]

/-- Monotonically raise `K_CTX_MAX_READ` to `max(K_CTX_MAX_READ, need)` so
    enclosing `tlean_k_is_def_eq` calls know the exact prefix of `OFF_CTX_TY`
    they depended on. -/
private def raiseCtxMaxRead (need : Reg) (tid : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (tid + i)
  stLoadConst (r 0) K_CTX_MAX_READ (tid + 4) ++
  [ .cmpi64 (r 1) .ugt need (r 0)
  , .selectI64 (r 2) (r 1) need (r 0) ] ++
  stStoreConst K_CTX_MAX_READ (r 2) (tid + 8)

/-- Every installed binder gets a stamp uniquely identifying `(parentStamp, ty)`
    via `OFF_BINDER_MEMO`. Alternating sibling binders at the same depth reuse
    their exact canonical stamp without invalidating DEQ/type caches. At
    saturation (`>= typeMemoBase`), all descendant contexts stay saturated and
    use the uncached path. -/
private def pushKernelBinder (slot ty : Reg) (tid : Nat) : List MLIROp :=
  let m := 100000 + tid * 160
  let p (i : Nat) := Reg.tmp (m + i)
  stLoadConst (p 3) K_CTX_EPOCH (m + 50) ++
  stLoadConst (p 4) K_TYPE_EPOCH (m + 54) ++
  stLoadConst (p 5) K_BINDER_NEXT (m + 58) ++
  [ .constI64 (p 6) 0, .constI64 (p 7) 1, .constI64 (p 8) typeMemoBase
  , .cmpi64 (p 9) .eq slot (p 6)
  , .subi64 (p 10) slot (p 7)
  , .selectI64 (p 11) (p 9) (p 6) (p 10) ] ++
  stLoadArr (p 12) OFF_CTX_STAMP (p 11) (m + 62) ++
  [ .selectI64 (p 13) (p 9) (p 6) (p 12)
  , .constI64 (p 26) 2654435761
  , .constI64 (p 27) 40503
  , .constI64 (p 28) BINDER_MEMO_MASK
  , .mulI64 (p 29) (p 13) (p 26)
  , .mulI64 (p 30) ty (p 27)
  , .xori64 (p 31) (p 29) (p 30)
  , .andi64 (p 32) (p 31) (p 28) ] ++
  stLoadStride (p 1) OFF_BINDER_MEMO BINDER_MEMO_STRIDE 0 (p 32) (m + 70) ++
  stLoadStride (p 0) OFF_BINDER_MEMO BINDER_MEMO_STRIDE 1 (p 32) (m + 76) ++
  stLoadStride (p 2) OFF_BINDER_MEMO BINDER_MEMO_STRIDE 2 (p 32) (m + 82) ++
  [ .cmpi64 (p 14) .eq (p 0) ty
  , .cmpi64 (p 15) .eq (p 1) (p 13)
  , .cmpi64 (p 16) .ugt (p 2) (p 3)
  , .cmpi64 (p 17) .ugt (p 2) (p 4)
  , .cmpi64 (p 33) .ult (p 2) (p 8)
  , .cmpi64 (p 35) .ult (p 13) (p 8)
  , .andi1 (p 18) (p 14) (p 15)
  , .andi1 (p 19) (p 16) (p 17)
  , .andi1 (p 34) (p 18) (p 19)
  , .andi1 (p 36) (p 34) (p 33)
  , .andi1 (p 20) (p 36) (p 35)
  , .cmpi64 (p 21) .ult (p 5) (p 8)
  , .andi1 (p 37) (p 21) (p 35)
  , .addi64 (p 22) (p 5) (p 7)
  , .selectI64 (p 23) (p 37) (p 22) (p 8)
  , .selectI64 (p 24) (p 20) (p 2) (p 23)
  , .selectI64 (p 38) (p 37) (p 22) (p 5)
  , .selectI64 (p 25) (p 20) (p 5) (p 38) ] ++
  stStoreArr OFF_CTX_TY slot ty (m + 90) ++
  stStoreArr OFF_CTX_PARENT slot (p 13) (m + 94) ++
  stStoreArr OFF_CTX_STAMP slot (p 24) (m + 98) ++
  stStoreConst K_BINDER_NEXT (p 25) (m + 102) ++
  stStoreStride OFF_BINDER_MEMO BINDER_MEMO_STRIDE 0 (p 32) (p 13) (m + 110) ++
  stStoreStride OFF_BINDER_MEMO BINDER_MEMO_STRIDE 1 (p 32) ty (m + 116) ++
  stStoreStride OFF_BINDER_MEMO BINDER_MEMO_STRIDE 2 (p 32) (p 24) (m + 122)

/-- Open one temporary binder for a conversion test. The caller
    restores the saved depth after the nested comparison. -/
private def lowerKernelOpenBinder : MLIRFunc :=
  { name := "tlean_k_open_binder"
    params := [(R "st", .ptr), (R "dom", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          (stLoadConst (R "idx") K_CTX_LEN 10 ++
           [ .constI64 (R "zero") 0, .constI64 (R "one") 1, .constI64 (R "cap") CTX_CAP
           , .cmpi64 (R "fits") .ult (R "idx") (R "cap") ])
      , .ifI64 (R "result") (R "fits")
          [ .ops
              (pushKernelBinder (R "idx") (R "dom") 20 ++
               [ .addi64 (R "new") (R "idx") (R "one") ] ++
               stStoreConst K_CTX_LEN (R "new") 30) ]
          (R "one") [] (R "zero") ]
    retVal := R "result" }

/-- Install or update a binder type at `slot < CTX_CAP`, updating
    `OFF_CTX_TY`, `OFF_CTX_PARENT`, and `OFF_CTX_STAMP` via `pushKernelBinder`
    so surface-mode open contexts participate safely in DEQ and type caching. -/
private def lowerKernelSetBinder : MLIRFunc :=
  { name := "tlean_k_set_binder"
    params := [(R "st", .ptr), (R "slot", .i64), (R "dom", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "zero") 0, .constI64 (R "one") 1, .constI64 (R "cap") CTX_CAP
          , .cmpi64 (R "fits") .ult (R "slot") (R "cap") ]
      , .ifI64 (R "result") (R "fits")
          [ .ops (pushKernelBinder (R "slot") (R "dom") 20) ]
          (R "one") [] (R "zero") ]
    retVal := R "result" }

/-- Root comparisons use stamp zero. Non-empty contexts require an active
    binder stamp strictly above `K_CTX_EPOCH` and below `typeMemoBase`.
    No overflow, uninitialized slot, or post-release stamp can authorize reuse. -/
private def readBinderStamp (depth stamp usable : Reg) (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  [ .constI64 (r 0) 0, .constI64 (r 1) 1, .constI64 (r 2) CTX_CAP
  , .subi64 (r 3) depth (r 1)
  , .cmpi64 (r 4) .ult (r 3) (r 2)
  , .selectI64 (r 5) (r 4) (r 3) (r 0) ] ++
  stLoadArr (r 6) OFF_CTX_STAMP (r 5) (n+7) ++
  stLoadConst (r 11) K_CTX_EPOCH (n+12) ++
  [ .constI64 (r 16) typeMemoBase
  , .cmpi64 (r 17) .eq depth (r 0), .cmpi64 (r 18) .ugt (r 6) (r 11)
  , .cmpi64 (r 19) .ult (r 6) (r 16), .cmpi64 (r 20) .ugt (r 6) (r 0)
  , .andi1 (r 21) (r 4) (r 20), .andi1 (r 22) (r 18) (r 19)
  , .andi1 (r 23) (r 21) (r 22), .ori1 usable (r 17) (r 23)
  , .selectI64 stamp (r 17) (r 0) (r 6) ]

/-- Initialize fresh kernel state header (`unext=1`, `enext=1`, `pnext=1`, `cnext=1`, `u_def[0]=1`). -/
def lowerKernelInit : MLIRFunc :=
  { name := "tlean_k_init"
    params := [(R "st", .ptr)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "ucap_init") U_CAP
           ] ++
           stStoreConst K_ERR (R "c0") 10 ++
           stStoreConst K_EQ_REFL_CID (R "c0") 85 ++
           stStoreConst K_UNEXT (R "c1") 20 ++
           stStoreConst K_ENEXT (R "c1") 30 ++
           stStoreConst K_COMMIT_NEXT (R "c1") 35 ++
           stStoreConst K_PNEXT (R "c1") 40 ++
           stStoreConst K_CNEXT (R "c1") 50 ++
           stStoreConst K_CTX_LEN (R "c0") 60 ++
           stStoreConst K_SU_GEN (R "c2") 80 ++
           stStoreConst K_ZONK_GEN (R "c1") 90 ++
           stStoreConst K_LET_EAGER (R "c0") 110 ++
           stStoreConst K_LET_TRIAL (R "c0") 120 ++
           stStoreConst K_COMMITTED_MARK (R "c0") 130 ++
           stStoreConst K_TYPE_EPOCH (R "c2") 140 ++
           stStoreConst K_BINDER_NEXT (R "c2") 150 ++
           stStoreConst K_CTX_EPOCH (R "c2") 160 ++
           stStoreConst K_SPINE_SP (R "c0") 170 ++
           stStoreConst K_SPINE_TAIL (R "c0") 175 ++
           stStoreConst K_MANY_ID (R "c0") 180 ++
           stStoreConst K_FVAR_NEXT (R "c1") 185 ++
           stStoreConst K_FVAR_DEPTH (R "c0") 190 ++
           stStoreConst K_DEQ_EXHAUST (R "c0") 195 ++
           stStoreConst K_CTX_MAX_READ (R "c0") 198 ++
           stStoreConst K_CLO_NEXT (R "c1") 200 ++
           stStoreConst K_CFRAME_NEXT (R "c1") 205 ++
           stStoreConst K_CSLOT_NEXT (R "c0") 210 ++
           stStoreConst K_CLVL_NEXT (R "c1") 215 ++
           stStoreConst K_LCTX_NEXT (R "c1") 220 ++
           stStoreConst K_WSP_SP (R "c0") 225 ++
           stStoreConst K_CLO_EPOCH (R "c1") 230 ++
           stStoreConst K_CLO_OVERFLOW (R "c0") 235 ++
           stStoreConst K_CLO_TYPE_SORT_U (R "ucap_init") 240 ++
           stStoreConst K_WENV_VAL_NEXT (R "c0") 245 ++
           stStoreConst K_WENV_META_NEXT (R "c1") 250 ++
           stStoreConst K_WENV_GEN (R "c1") 255 ++
           stStoreConst K_WENV_DEPTH (R "c0") 260 ++
           stStoreConst K_WENV_STAMP (R "c1") 265 ++
           stStoreConst K_FV_FRAME_SP (R "c0") 270 ++
           stStoreConst K_CUR_FV_BASE (R "c0") 275 ++
           stStoreConst K_CUR_FV_CNT (R "c0") 280 ++
           stStoreConst K_CUR_FV_MKEY (R "c0") 285 ++
           stStoreArr OFF_U_DEF (R "c0") (R "c1") 70)
      ]
    retVal := R "c1"
  }

/-- Allocate a universe level node `(tag, a, b)` in `%st`; sets `K_ERR=1` and returns `0` on overflow.
    Bit 0 of `OFF_U_DEF[id]` records allocation (`1`); bit 1 records `uHasParam` (`2`). -/
def lowerKernelAllocU : MLIRFunc :=
  { name := "tlean_k_alloc_u"
    params := [(R "st", .ptr), (R "tag", .i64), (R "a", .i64), (R "b", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "ucap") U_CAP
           ] ++
           stLoadConst (R "id") K_UNEXT 10 ++
           [ .cmpi64 (R "ok") .ult (R "id") (R "ucap") ])
      , .ifI64 (R "res") (R "ok")
          [ .ops
              ([ .addi64 (R "nxt") (R "id") (R "c1")
               , .cmpi64 (R "ua_lt") .ult (R "a") (R "id")
               , .cmpi64 (R "ua_pos") .ugt (R "a") (R "c0")
               , .andi1 (R "ua_ok") (R "ua_lt") (R "ua_pos")
               , .selectI64 (R "ua_sl") (R "ua_ok") (R "a") (R "c0")
               , .cmpi64 (R "ub_lt") .ult (R "b") (R "id")
               , .cmpi64 (R "ub_pos") .ugt (R "b") (R "c0")
               , .andi1 (R "ub_ok") (R "ub_lt") (R "ub_pos")
               , .selectI64 (R "ub_sl") (R "ub_ok") (R "b") (R "c0") ] ++
               stLoadArr (R "ua_def") OFF_U_DEF (R "ua_sl") 100 ++
               stLoadArr (R "ub_def") OFF_U_DEF (R "ub_sl") 110 ++
               [ .andi64 (R "ua_hp") (R "ua_def") (R "c2")
               , .andi64 (R "ub_hp") (R "ub_def") (R "c2")
               , .ori64 (R "uab_hp") (R "ua_hp") (R "ub_hp")
               , .cmpi64 (R "u_is_s") .eq (R "tag") (R "c1")
               , .cmpi64 (R "u_is_m") .eq (R "tag") (R "c2")
               , .cmpi64 (R "u_is_im") .eq (R "tag") (R "c3")
               , .cmpi64 (R "u_is_p") .eq (R "tag") (R "c4")
               , .ori1 (R "u_is_bin") (R "u_is_m") (R "u_is_im")
               , .selectI64 (R "u_hp0") (R "u_is_p") (R "c2") (R "c0")
               , .selectI64 (R "u_hp1") (R "u_is_s") (R "ua_hp") (R "u_hp0")
               , .selectI64 (R "u_hp") (R "u_is_bin") (R "uab_hp") (R "u_hp1")
               , .ori64 (R "u_def_v") (R "c1") (R "u_hp") ] ++
               stStoreConst K_UNEXT (R "nxt") 20 ++
               stStoreArr OFF_U_TAG (R "id") (R "tag") 30 ++
               stStoreArr OFF_U_A (R "id") (R "a") 40 ++
               stStoreArr OFF_U_B (R "id") (R "b") 50 ++
               stStoreArr OFF_U_DEF (R "id") (R "u_def_v") 60 ++
               [ .constI64 (R "um_cap") U_UMASK_CAP
               , .cmpi64 (R "um_in") .ult (R "id") (R "um_cap")
               , .cmpi64 (R "um_hp") .ugt (R "u_hp") (R "c0")
               , .andi1 (R "do_um") (R "um_in") (R "um_hp") ])
          , .ifI64 (R "um_done") (R "do_um")
              [ .ifI64 (R "um_val") (R "u_is_p")
                  [ .ops
                      [ .constI64 (R "um_ccap") C_CAP
                      , .constI64 (R "um_ovf") UPARAM_OVERFLOW_BIT
                      , .cmpi64 (R "um_ain") .ult (R "a") (R "um_ccap") ]
                  , .ifI64 (R "um_pv") (R "um_ain")
                      [ .ops
                          (stLoadArr (R "um_cur") OFF_U_PARAM_BIT (R "a") 120 ++
                           [ .cmpi64 (R "um_set") .ugt (R "um_cur") (R "c0") ])
                      , .ifI64 (R "um_pout") (R "um_set")
                          [] (R "um_cur")
                          [ .ops
                              (stLoadConst (R "um_cnt") K_UPARAM_BIT_NEXT 130 ++
                               [ .constI64 (R "c63_u") 63
                               , .cmpi64 (R "um_room") .ult (R "um_cnt") (R "c63_u")
                               , .shli64 (R "um_bit") (R "c1") (R "um_cnt")
                               , .selectI64 (R "um_new") (R "um_room") (R "um_bit") (R "um_ovf")
                               , .addi64 (R "um_cnt1") (R "um_cnt") (R "c1")
                               , .selectI64 (R "um_ncnt") (R "um_room") (R "um_cnt1") (R "um_cnt") ] ++
                               stStoreConst K_UPARAM_BIT_NEXT (R "um_ncnt") 140 ++
                               stStoreArr OFF_U_PARAM_BIT (R "a") (R "um_new") 150) ]
                          (R "um_new") ]
                      (R "um_pout") [] (R "um_ovf") ]
                  (R "um_pv")
                  [ .ops
                      ([ .constI64 (R "um_ovf2") UPARAM_OVERFLOW_BIT
                       , .cmpi64 (R "uma_in") .ult (R "ua_sl") (R "um_cap")
                       , .selectI64 (R "uma_sl") (R "uma_in") (R "ua_sl") (R "c0")
                       , .cmpi64 (R "umb_in") .ult (R "ub_sl") (R "um_cap")
                       , .selectI64 (R "umb_sl") (R "umb_in") (R "ub_sl") (R "c0") ] ++
                       stLoadArr (R "uma_r") OFF_U_UMASK (R "uma_sl") 160 ++
                       stLoadArr (R "umb_r") OFF_U_UMASK (R "umb_sl") 170 ++
                       [ .selectI64 (R "uma_v") (R "uma_in") (R "uma_r") (R "um_ovf2")
                       , .selectI64 (R "umb_v") (R "umb_in") (R "umb_r") (R "um_ovf2")
                       , .ori64 (R "umab_v") (R "uma_v") (R "umb_v")
                       , .selectI64 (R "um_nonp") (R "u_is_bin") (R "umab_v") (R "uma_v") ]) ]
                  (R "um_nonp")
              , .ops (stStoreArr OFF_U_UMASK (R "id") (R "um_val") 180) ]
              (R "c0") [] (R "c0")
          ]
          (R "id")
          [ .ops
              ([ .constI64 (R "esrc") 1 ] ++
               stStoreConst K_ERR_SRC (R "esrc") 75 ++
               stStoreConst K_ERR (R "c1") 70) ]
          (R "c0")
      ]
    retVal := R "res"
  }

/-- The four low summary bits record allocation, the constant certificate,
    hasFVar, and hasLevelParam. The remaining 44 bits give the scope code.
    An unused word decodes to zero for all five fields. -/
def readScopeCode (e dst : Reg) (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  stLoadExprWord (r 0) 0 e (n + 1) ++
  [ .constI64 (r 5) E_SCOPE_SHIFT, .shrui64 dst (r 0) (r 5) ]

def readConstBound (e dst : Reg) (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  stLoadExprWord (r 0) 0 e (n + 1) ++
  [ .constI64 (r 5) (E_DEF_SHIFT + 1), .shrui64 (r 6) (r 0) (r 5)
  , .constI64 (r 7) 1, .andi64 dst (r 6) (r 7) ]

def readHasFVar (e dst : Reg) (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  stLoadExprWord (r 0) 0 e (n + 1) ++
  [ .constI64 (r 5) (E_DEF_SHIFT + 2), .shrui64 (r 6) (r 0) (r 5)
  , .constI64 (r 7) 1, .andi64 dst (r 6) (r 7) ]

def readHasLevelParam (e dst : Reg) (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  stLoadExprWord (r 0) 0 e (n + 1) ++
  [ .constI64 (r 5) (E_DEF_SHIFT + 3), .shrui64 (r 6) (r 0) (r 5)
  , .constI64 (r 7) 1, .andi64 dst (r 6) (r 7) ]

/-- Only earlier arena entries supply child summaries. This also guards
    payloads of literals and constants, which are not expression IDs.
    Fused into a single `word0` load per child. -/
private def childScopeCode (child dst below hasFv hasLp : Reg) (n m p q : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  [ .cmpi64 (r 0) .ult child (R "id"), .cmpi64 (r 1) .ugt child (R "c0")
  , .andi1 (r 2) (r 0) (r 1)
  , .selectI64 (r 3) (r 2) child (R "c0") ] ++
  stLoadExprWord (r 4) 0 (r 3) (n + 5) ++
  [ .constI64 (r 6) E_SCOPE_SHIFT, .shrui64 (r 7) (r 4) (r 6)
  , .constI64 (r 8) (E_DEF_SHIFT + 1), .shrui64 (r 9) (r 4) (r 8)
  , .constI64 (r 10) 1, .andi64 (.tmp (m + 10)) (r 9) (r 10)
  , .constI64 (r 11) (E_DEF_SHIFT + 2), .shrui64 (r 12) (r 4) (r 11)
  , .andi64 (.tmp (p + 10)) (r 12) (r 10)
  , .constI64 (r 13) (E_DEF_SHIFT + 3), .shrui64 (r 14) (r 4) (r 13)
  , .andi64 (.tmp (q + 10)) (r 14) (r 10)
  , .selectI64 dst (r 2) (r 7) (R "c0")
  , .selectI64 below (r 2) (.tmp (m + 10)) (R "c0")
  , .selectI64 hasFv (r 2) (.tmp (p + 10)) (R "c0")
  , .selectI64 hasLp (r 2) (.tmp (q + 10)) (R "c0") ]

private def joinScopeCodes (a b dst : Reg) (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  [ .cmpi64 (r 0) .eq a (R "c0"), .cmpi64 (r 1) .eq b (R "c0")
  , .ori1 (r 2) (r 0) (r 1), .cmpi64 (r 3) .ult a b
  , .selectI64 (r 4) (r 3) b a
  , .selectI64 dst (r 2) (R "c0") (r 4) ]

/-- Lower Literal.natTag for scope, type inference and equality. Word
    arithmetic continues to require tag 7 and never consumes an index. -/
def wideNatTag : Nat := 10

def lowerNatTag (tag seven dest : Reg) (i : Nat) : List MLIROp :=
  [ .constI64 (.tmp i) wideNatTag
  , .cmpi64 (.tmp (i+1)) .eq tag seven
  , .cmpi64 (.tmp (i+2)) .eq tag (.tmp i)
  , .ori1 dest (.tmp (i+1)) (.tmp (i+2)) ]

/-- Lower Expr.scopeCode and summary flags (`constBound`, `hasFVar`, `hasLevelParam`)
    at the expression allocation sites. Binder domains and let values remain in the
    parent scope. `constLp` is precomputed for `Const` nodes with non-empty level pools. -/
private def allocateScopeCode : List MLIROp :=
  childScopeCode (R "a") (R "ac") (R "aBelow") (R "aFv") (R "aLp") 100 210 310 410 ++
  childScopeCode (R "b") (R "bc") (R "bBelow") (R "bFv") (R "bLp") 120 230 330 430 ++
  childScopeCode (R "c") (R "cc") (R "cBelow") (R "cFv") (R "cLp") 140 250 350 450 ++
  [ .constI64 (R "two") 2, .constI64 (R "three") 3
  , .constI64 (R "four") 4, .constI64 (R "five") 5
  , .constI64 (R "six") 6, .constI64 (R "seven") 7
  , .constI64 (R "eight") 8, .constI64 (R "nine") 9, .constI64 (R "fvarTag") E_FVAR_TAG
  , .constI64 (R "bound") 4294967294
  , .constI64 (R "uCapE") U_CAP
  , .cmpi64 (R "var") .eq (R "tag") (R "c0")
  , .cmpi64 (R "sort") .eq (R "tag") (R "c1")
  , .cmpi64 (R "const") .eq (R "tag") (R "two")
  , .cmpi64 (R "app") .eq (R "tag") (R "three")
  , .cmpi64 (R "lam") .eq (R "tag") (R "four")
  , .cmpi64 (R "pi") .eq (R "tag") (R "five")
  , .cmpi64 (R "let") .eq (R "tag") (R "six") ] ++
  lowerNatTag (R "tag") (R "seven") (R "nat") 16000 ++
  [ .cmpi64 (R "str") .eq (R "tag") (R "eight")
  , .cmpi64 (R "proj") .eq (R "tag") (R "nine")
  , .cmpi64 (R "fvar") .eq (R "tag") (R "fvarTag")
  , .ori1 (R "head") (R "sort") (R "const")
  , .ori1 (R "lit") (R "nat") (R "str")
  , .ori1 (R "leaf0") (R "head") (R "lit")
  , .ori1 (R "leaf") (R "leaf0") (R "fvar")
  , .ori1 (R "binder") (R "lam") (R "pi")
  , .cmpi64 (R "small") .ult (R "a") (R "bound")
  , .addi64 (R "plus") (R "a") (R "two")
  , .selectI64 (R "varCode") (R "small") (R "plus") (R "c0")
  , .selectI64 (R "body") (R "let") (R "cc") (R "bc")
  , .cmpi64 (R "loose") .ugt (R "body") (R "c1")
  , .subi64 (R "less") (R "body") (R "c1")
  , .selectI64 (R "under") (R "loose") (R "less") (R "body") ] ++
  joinScopeCodes (R "ac") (R "bc") (R "pair") 160 ++
  [ .selectI64 (R "domain") (R "let") (R "pair") (R "ac")
  , .ori1 (R "abstract") (R "binder") (R "let") ] ++
  joinScopeCodes (R "domain") (R "under") (R "nested") 170 ++
  [ .selectI64 (R "leafCode") (R "leaf") (R "c1") (R "c0")
  , .selectI64 (R "atomic") (R "var") (R "varCode") (R "leafCode")
  , .selectI64 (R "plain") (R "proj") (R "cc") (R "atomic")
  , .selectI64 (R "composite") (R "app") (R "pair") (R "plain")
  , .selectI64 (R "code") (R "abstract") (R "nested") (R "composite") ] ++
  [ .cmpi64 (R "sortInU") .ult (R "a") (R "uCapE")
  , .selectI64 (R "sortUSl") (R "sortInU") (R "a") (R "c0") ] ++
  stLoadArr (R "sortUDef") OFF_U_DEF (R "sortUSl") 470 ++
  [ .shrui64 (R "sortUSh") (R "sortUDef") (R "c1")
  , .andi64 (R "sortULp0") (R "sortUSh") (R "c1")
  , .selectI64 (R "sortHasLp") (R "sortInU") (R "sortULp0") (R "c0")
  , .constI64 (R "constCap") C_CAP
  , .cmpi64 (R "inTable") .ult (R "a") (R "constCap")
  , .selectI64 (R "smallName") (R "inTable") (R "c1") (R "c0")
  , .ori1 (R "value") (R "var") (R "sort")
  , .ori1 (R "hasNoName0") (R "value") (R "lit")
  , .ori1 (R "hasNoName") (R "hasNoName0") (R "fvar")
  , .selectI64 (R "trivial") (R "hasNoName") (R "c1") (R "c0")
  , .selectI64 (R "leafBelow") (R "const") (R "smallName") (R "trivial")
  , .andi64 (R "projected") (R "smallName") (R "cBelow")
  , .selectI64 (R "either") (R "proj") (R "projected") (R "leafBelow")
  , .andi64 (R "abBelow") (R "aBelow") (R "bBelow")
  , .andi64 (R "abcBelow") (R "abBelow") (R "cBelow")
  , .ori1 (R "both") (R "app") (R "binder")
  , .selectI64 (R "pairBelow") (R "both") (R "abBelow") (R "either")
  , .selectI64 (R "below") (R "let") (R "abcBelow") (R "pairBelow")
  , .ori64 (R "abFv") (R "aFv") (R "bFv")
  , .ori64 (R "abcFv") (R "abFv") (R "cFv")
  , .selectI64 (R "fvLeaf") (R "fvar") (R "c1") (R "c0")
  , .selectI64 (R "fvPair") (R "both") (R "abFv") (R "fvLeaf")
  , .selectI64 (R "fvLet") (R "let") (R "abcFv") (R "fvPair")
  , .selectI64 (R "hasFv") (R "proj") (R "cFv") (R "fvLet")
  , .ori64 (R "abLp") (R "aLp") (R "bLp")
  , .ori64 (R "abcLp") (R "abLp") (R "cLp")
  , .selectI64 (R "lpSort") (R "sort") (R "sortHasLp") (R "c0")
  , .selectI64 (R "lpConst") (R "const") (R "constLp") (R "lpSort")
  , .selectI64 (R "lpPair") (R "both") (R "abLp") (R "lpConst")
  , .selectI64 (R "lpLet") (R "let") (R "abcLp") (R "lpPair")
  , .selectI64 (R "hasLp") (R "proj") (R "cLp") (R "lpLet")
  , .shli64 (R "hi") (R "code") (R "four")
  , .shli64 (R "lpBit") (R "hasLp") (R "three")
  , .shli64 (R "fvBit") (R "hasFv") (R "two")
  , .shli64 (R "cert") (R "below") (R "c1")
  , .addi64 (R "flags0") (R "fvBit") (R "cert")
  , .addi64 (R "flags1") (R "lpBit") (R "flags0")
  , .addi64 (R "flags") (R "flags1") (R "c1")
  , .addi64 (R "summary") (R "hi") (R "flags")
  , .constI64 (R "defShift") E_DEF_SHIFT
  , .constI64 (R "tagMask") E_TAG_MASK
  , .shli64 (R "defHi") (R "summary") (R "defShift")
  , .andi64 (R "tagLo") (R "tag") (R "tagMask")
  , .ori64 (R "word0") (R "defHi") (R "tagLo") ] ++
  stStoreExprWord 0 (R "id") (R "word0") 280

/-- Test the premise of scopePreserves before entering either recursive
    walk. Unknown codes, invalid slots and large cutoffs use the normal path.
    Saves `e_word0` loaded from `slot = select inRange e 0` so callers in the
    non-base-case branch (`e < E_CAP`) extract `tag` without a second load. -/
private def scopeUnchanged (cutoff : Reg) : List MLIROp :=
  stLoadConst (R "frontier") K_ENEXT 5000 ++
  [ .constI64 (R "scopeCap") E_CAP
  , .cmpi64 (R "allocated") .ult (R "e") (R "frontier")
  , .cmpi64 (R "inRange") .ult (R "e") (R "scopeCap")
  , .andi1 (R "validSlot") (R "allocated") (R "inRange")
  , .selectI64 (R "slot") (R "inRange") (R "e") (R "c0") ] ++
  stLoadExprWord (R "e_word0") 0 (R "slot") 5010 ++
  [ .constI64 (R "scopeShift") E_SCOPE_SHIFT
  , .shrui64 (R "scope") (R "e_word0") (R "scopeShift")
  , .cmpi64 (R "known") .ugt (R "scope") (R "c0")
  , .cmpi64 (R "scopeCut") .ult cutoff (R "radix")
  , .andi1 (R "safeCut") (R "known") (R "scopeCut")
  , .addi64 (R "nextCut") cutoff (R "c1")
  , .addi64 (R "scopeLimit") (R "nextCut") (R "c1")
  , .cmpi64 (R "fits") .ult (R "scope") (R "scopeLimit")
  , .andi1 (R "covered") (R "safeCut") (R "fits")
  , .andi1 (R "unchanged") (R "covered") (R "validSlot")
  , .ori1 (R "ret_e") (R "baseCase") (R "unchanged") ]

/-- The application case reads two child summaries. Both indices must
    satisfy the same arena bounds as in the general constructor. -/
private def allocateAppScope : List MLIROp :=
  childScopeCode (R "a") (R "funScope") (R "funBelow") (R "funFv") (R "funLp") 17100 17120 17310 17410 ++
  childScopeCode (R "b") (R "argScope") (R "argBelow") (R "argFv") (R "argLp") 17140 17160 17330 17430 ++
  joinScopeCodes (R "funScope") (R "argScope") (R "appScope") 17180 ++
  [ .constI64 (R "appFour") 4
  , .constI64 (R "appThree") 3
  , .constI64 (R "appTwo") 2
  , .andi64 (R "appBelow") (R "funBelow") (R "argBelow")
  , .ori64 (R "appFv") (R "funFv") (R "argFv")
  , .ori64 (R "appLp") (R "funLp") (R "argLp")
  , .shli64 (R "appHigh") (R "appScope") (R "appFour")
  , .shli64 (R "appLpBit") (R "appLp") (R "appThree")
  , .shli64 (R "appFvBit") (R "appFv") (R "appTwo")
  , .shli64 (R "appCert") (R "appBelow") (R "c1")
  , .addi64 (R "appFlags0") (R "appFvBit") (R "appCert")
  , .addi64 (R "appFlags1") (R "appLpBit") (R "appFlags0")
  , .addi64 (R "appFlags") (R "appFlags1") (R "c1")
  , .addi64 (R "appSummary") (R "appHigh") (R "appFlags")
  , .constI64 (R "appDefShift") E_DEF_SHIFT
  , .constI64 (R "appTagMask") E_TAG_MASK
  , .shli64 (R "appDefHi") (R "appSummary") (R "appDefShift")
  , .andi64 (R "appTagLo") (R "tag") (R "appTagMask")
  , .ori64 (R "appWord0") (R "appDefHi") (R "appTagLo") ] ++
  stStoreExprWord 0 (R "id") (R "appWord0") 17200

/-- Shared expression node population (`words 1..3` + `word0` summary flags)
    for both scratch (`tlean_k_alloc_e`, `trackUMask = false`) and committed
    (`tlean_k_alloc_commit_e`, `trackUMask = true`) allocators. -/
private def lowerAllocEBody (trackUMask : Bool) : List MLIRStmt :=
  [ .ops
      (stStoreExprWord 1 (R "id") (R "a") 40 ++
       stStoreExprWord 2 (R "id") (R "b") 50 ++
       stStoreExprWord 3 (R "id") (R "c") 60 ++
       [ .constI64 (R "appTag") 3, .cmpi64 (R "isApp") .eq (R "tag") (R "appTag") ])
  , .ifI64 (R "published") (R "isApp")
      ([ .ops allocateAppScope ] ++
       (if trackUMask then
          [ .ops [ .cmpi64 (R "appHasLp") .ugt (R "appLp") (R "c0") ]
          , .ifI64 (R "appUmDone") (R "appHasLp")
              [ .ops
                  ([ .constI64 (R "umECapA") E_COMMIT_CAP
                   , .constI64 (R "umOvfA") UPARAM_OVERFLOW_BIT
                   , .cmpi64 (R "umAIn") .ult (R "a") (R "umECapA")
                   , .cmpi64 (R "umBIn") .ult (R "b") (R "umECapA")
                   , .selectI64 (R "umASl") (R "umAIn") (R "a") (R "c0")
                   , .selectI64 (R "umBSl") (R "umBIn") (R "b") (R "c0") ] ++
                   stLoadArr (R "umAR") OFF_E_UMASK (R "umASl") 17220 ++
                   stLoadArr (R "umBR") OFF_E_UMASK (R "umBSl") 17230 ++
                   [ .selectI64 (R "umAV") (R "umAIn") (R "umAR") (R "umOvfA")
                   , .selectI64 (R "umBV") (R "umBIn") (R "umBR") (R "umOvfA")
                   , .ori64 (R "umAppV") (R "umAV") (R "umBV") ] ++
                   stStoreArr OFF_E_UMASK (R "id") (R "umAppV") 17240) ]
              (R "c0") [] (R "c0") ]
        else [])) (R "id")
      ([ .ops
          [ .constI64 (R "constTag2") 2
          , .cmpi64 (R "isConstAlloc") .eq (R "tag") (R "constTag2")
          , .cmpi64 (R "constHasLvls") .ugt (R "b") (R "c0")
          , .andi1 (R "walkConstU") (R "isConstAlloc") (R "constHasLvls") ] ] ++
       (if trackUMask then
          [ .ifI64 (R "constUM") (R "walkConstU")
              [ .ops
                  [ .constI64 (R "uCapC") U_CAP
                  , .constI64 (R "uMCapC") U_UMASK_CAP
                  , .constI64 (R "uOvfC") UPARAM_OVERFLOW_BIT
                  , .constI64 (R "pCapC") P_CAP
                  , .constI64 (R "c2C") 2 ]
              , .whileI64 "clu" [R "b", R "c0"]
                  [R "cpl", R "cum"]
                  [ .cmpi64 (R "cp_pos") .ugt (R "cpl") (R "c0")
                  , .cmpi64 (R "cp_lt") .ult (R "cpl") (R "pCapC")
                  , .andi1 (R "cp_go") (R "cp_pos") (R "cp_lt") ]
                  (R "cp_go")
                  [R "bcpl", R "bcum"]
                  (stLoadArr (R "cpv") OFF_P_VAL (R "bcpl") 510 ++
                   stLoadArr (R "cpn") OFF_P_NEXT (R "bcpl") 520 ++
                   [ .cmpi64 (R "cpv_lt") .ult (R "cpv") (R "uCapC")
                   , .selectI64 (R "cpv_sl") (R "cpv_lt") (R "cpv") (R "c0") ] ++
                   stLoadArr (R "cpud") OFF_U_DEF (R "cpv_sl") 530 ++
                   [ .andi64 (R "cpbit") (R "cpud") (R "c2C")
                   , .cmpi64 (R "cphit0") .ugt (R "cpbit") (R "c0")
                   , .andi1 (R "cphit") (R "cpv_lt") (R "cphit0")
                   , .cmpi64 (R "cpv_mlt") .ult (R "cpv") (R "uMCapC")
                   , .selectI64 (R "cpv_msl") (R "cpv_mlt") (R "cpv") (R "c0") ] ++
                   stLoadArr (R "cpum_r") OFF_U_UMASK (R "cpv_msl") 540 ++
                   [ .selectI64 (R "cpum_v0") (R "cpv_mlt") (R "cpum_r") (R "uOvfC")
                   , .selectI64 (R "cpum_v") (R "cphit") (R "cpum_v0") (R "c0")
                   , .ori64 (R "ncum") (R "bcum") (R "cpum_v") ])
                  [R "cpn", R "ncum"]
              ]
              (.proj "clu" 1) [] (R "c0")
          , .ops
              [ .cmpi64 (R "constLp_b") .ugt (R "constUM") (R "c0")
              , .selectI64 (R "constLp") (R "constLp_b") (R "c1") (R "c0") ]
          , .ops allocateScopeCode
          , .ops [ .cmpi64 (R "doEUm") .ugt (R "hasLp") (R "c0") ]
          , .ifI64 (R "eUmDone") (R "doEUm")
              [ .ops
                  ([ .constI64 (R "umECapG") E_COMMIT_CAP
                   , .constI64 (R "umUCapG") U_UMASK_CAP
                   , .constI64 (R "umOvfG") UPARAM_OVERFLOW_BIT
                   , .cmpi64 (R "umGAIn") .ult (R "a") (R "umECapG")
                   , .cmpi64 (R "umGBIn") .ult (R "b") (R "umECapG")
                   , .cmpi64 (R "umGCIn") .ult (R "c") (R "umECapG")
                   , .cmpi64 (R "umGUIn") .ult (R "a") (R "umUCapG")
                   , .selectI64 (R "umGASl") (R "umGAIn") (R "a") (R "c0")
                   , .selectI64 (R "umGBSl") (R "umGBIn") (R "b") (R "c0")
                   , .selectI64 (R "umGCSl") (R "umGCIn") (R "c") (R "c0")
                   , .selectI64 (R "umGUSl") (R "umGUIn") (R "a") (R "c0") ] ++
                   stLoadArr (R "umGAR") OFF_E_UMASK (R "umGASl") 17250 ++
                   stLoadArr (R "umGBR") OFF_E_UMASK (R "umGBSl") 17260 ++
                   stLoadArr (R "umGCR") OFF_E_UMASK (R "umGCSl") 17270 ++
                   stLoadArr (R "umGUR") OFF_U_UMASK (R "umGUSl") 17280 ++
                   [ .selectI64 (R "umGAV") (R "umGAIn") (R "umGAR") (R "umOvfG")
                   , .selectI64 (R "umGBV") (R "umGBIn") (R "umGBR") (R "umOvfG")
                   , .selectI64 (R "umGCV") (R "umGCIn") (R "umGCR") (R "umOvfG")
                   , .selectI64 (R "umGUV") (R "umGUIn") (R "umGUR") (R "umOvfG")
                   , .ori64 (R "umGAB") (R "umGAV") (R "umGBV")
                   , .ori64 (R "umGABC") (R "umGAB") (R "umGCV")
                   , .selectI64 (R "umG0") (R "sort") (R "umGUV") (R "c0")
                   , .selectI64 (R "umG1") (R "const") (R "constUM") (R "umG0")
                   , .selectI64 (R "umG2") (R "both") (R "umGAB") (R "umG1")
                   , .selectI64 (R "umG3") (R "let") (R "umGABC") (R "umG2")
                   , .selectI64 (R "umGF") (R "proj") (R "umGCV") (R "umG3") ] ++
                   stStoreArr OFF_E_UMASK (R "id") (R "umGF") 17290) ]
              (R "c0") [] (R "c0") ]
        else
          [ .ifI64 (R "constLp") (R "walkConstU")
              [ .ops [ .constI64 (R "uCapC") U_CAP, .constI64 (R "pCapC") P_CAP, .constI64 (R "c2C") 2 ]
              , .whileI64 "clu" [R "b", R "c0"]
                  [R "cpl", R "chp"]
                  [ .cmpi64 (R "cp_pos") .ugt (R "cpl") (R "c0")
                  , .cmpi64 (R "cp_lt") .ult (R "cpl") (R "pCapC")
                  , .cmpi64 (R "chp0") .eq (R "chp") (R "c0")
                  , .andi1 (R "cp_v") (R "cp_pos") (R "cp_lt")
                  , .andi1 (R "cp_go") (R "cp_v") (R "chp0") ]
                  (R "cp_go")
                  [R "bcpl", R "bchp"]
                  (stLoadArr (R "cpv") OFF_P_VAL (R "bcpl") 510 ++
                   stLoadArr (R "cpn") OFF_P_NEXT (R "bcpl") 520 ++
                   [ .cmpi64 (R "cpv_lt") .ult (R "cpv") (R "uCapC")
                   , .selectI64 (R "cpv_sl") (R "cpv_lt") (R "cpv") (R "c0") ] ++
                   stLoadArr (R "cpud") OFF_U_DEF (R "cpv_sl") 530 ++
                   [ .andi64 (R "cpbit") (R "cpud") (R "c2C")
                   , .cmpi64 (R "cphit0") .ugt (R "cpbit") (R "c0")
                   , .andi1 (R "cphit") (R "cpv_lt") (R "cphit0")
                   , .selectI64 (R "nchp") (R "cphit") (R "c1") (R "bchp") ])
                  [R "cpn", R "nchp"]
              ]
              (.proj "clu" 1) [] (R "c0")
          , .ops allocateScopeCode ])) (R "id")
  ]

/-- Allocate a scratch (or non-stream) expression node `(tag, a, b, c)` in `%st`;
    sets `K_ERR=1` and returns `0` on overflow. -/
def lowerKernelAllocE : MLIRFunc :=
  { name := "tlean_k_alloc_e"
    params := [(R "st", .ptr), (R "tag", .i64), (R "a", .i64), (R "b", .i64), (R "c", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "ecap") E_CAP
           ] ++
           stLoadConst (R "id") K_ENEXT 10 ++
           [ .cmpi64 (R "ok") .ult (R "id") (R "ecap") ])
      , .ifI64 (R "res") (R "ok")
          ([ .ops
              ([ .addi64 (R "nxt") (R "id") (R "c1") ] ++
               stStoreConst K_ENEXT (R "nxt") 20) ] ++
           lowerAllocEBody false)
          (R "published")
          [ .ops
              ([ .constI64 (R "esrc") 2 ] ++
               stStoreConst K_ERR_SRC (R "esrc") 85 ++
               stStoreConst K_ERR (R "c1") 80) ]
          (R "c0")
      ]
    retVal := R "res"
  }

/-- Allocate a committed expression node `(tag, a, b, c)` in `[1 .. E_COMMIT_CAP)`
    when streaming (`K_EXPORT_MASK > 0`), or fall back to `tlean_k_alloc_e` in
    non-stream modes (`K_EXPORT_MASK == 0`). Monotonic `K_COMMIT_NEXT` is never rewound. -/
def lowerKernelAllocCommitE : MLIRFunc :=
  { name := "tlean_k_alloc_commit_e"
    params := [(R "st", .ptr), (R "tag", .i64), (R "a", .i64), (R "b", .i64), (R "c", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "ccap") E_COMMIT_CAP
           ] ++
           stLoadConst (R "smask") K_EXPORT_MASK 5 ++
           [ .cmpi64 (R "isStream") .ugt (R "smask") (R "c0") ])
      , .ifI64 (R "res") (R "isStream")
          [ .ops
              (stLoadConst (R "id") K_COMMIT_NEXT 10 ++
               [ .cmpi64 (R "ok") .ult (R "id") (R "ccap") ])
          , .ifI64 (R "cres") (R "ok")
              ([ .ops
                  ([ .addi64 (R "nxt") (R "id") (R "c1") ] ++
                   stStoreConst K_COMMIT_NEXT (R "nxt") 20) ] ++
               lowerAllocEBody true)
              (R "published")
              [ .ops
                  ([ .constI64 (R "esrc") 2 ] ++
                   stStoreConst K_ERR_SRC (R "esrc") 85 ++
                   stStoreConst K_ERR (R "c1") 80) ]
              (R "c0")
          ]
          (R "cres")
          [ .ops [ .callI64 (R "fres") "tlean_k_alloc_e" [R "st", R "tag", R "a", R "b", R "c"] ] ]
          (R "fres")
      ]
    retVal := R "res"
  }

/-- Each candidate is checked independently, including after a
    rewind. Invalid indices are mapped to the unused zero slot before
    loading fields. The match flag is the last temporary (`n + 21`).
    Hoists base pointer `eptr` for contiguous `ldp` loads. -/
private def rebuildMatch (id : Reg) (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  [ .cmpi64 (r 0) .ugt id (R "zero")
  , .cmpi64 (r 1) .ult id (R "liveEnd")
  , .andi1 (r 4) (r 0) (r 1)
  , .selectI64 (r 5) (r 4) id (R "zero")
  , .constI64 (r 31) 2
  , .shli64 (r 32) (r 5) (r 31)
  , .gepI64 (r 34) (R "aosBase") (r 32)
  , .loadI64Ptr (r 6) (r 34)
  , .gepI64 (r 36) (r 34) (R "one")
  , .loadI64Ptr (r 8) (r 36)
  , .gepI64 (r 38) (r 34) (r 31)
  , .loadI64Ptr (r 9) (r 38)
  , .constI64 (r 39) 3
  , .gepI64 (r 41) (r 34) (r 39)
  , .loadI64Ptr (r 10) (r 41)
  , .constI64 (r 42) (E_ALLOC_FLAG + E_TAG_MASK)
  , .constI64 (r 43) E_ALLOC_FLAG
  , .andi64 (r 7) (r 6) (r 42)
  , .ori64 (r 11) (R "tag") (r 43)
  , .cmpi64 (r 13) .eq (r 7) (r 11)
  , .cmpi64 (r 14) .eq (r 8) (R "a")
  , .cmpi64 (r 15) .eq (r 9) (R "b")
  , .cmpi64 (r 16) .eq (r 10) (R "c")
  , .andi1 (r 17) (r 13) (r 14)
  , .andi1 (r 18) (r 15) (r 16)
  , .andi1 (r 20) (r 17) (r 18)
  , .andi1 (r 21) (r 4) (r 20) ]

/-- Inlined `App` (`tag == 3`) allocation fast-path inside `tlean_k_rebuild`,
    combining child summary bits in place (`constBound` at bit 17, `hasFVar` at
    bit 18, `hasLevelParam` at bit 19, `scopeCode` in bits 20..63) using the
    zeroed slot `0` invariant. -/
private def inlineRebuildAppAlloc (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  [ .addi64 (r 0) (R "end") (R "one") ] ++
  stStoreConst K_ENEXT (r 0) (n + 60) ++
  [ .constI64 (r 39) 2
  , .constI64 (r 38) 3
  , .cmpi64 (r 1) .ult (R "a") (R "end")
  , .selectI64 (r 4) (r 1) (R "a") (R "zero")
  , .shli64 (r 41) (r 4) (r 39)
  , .gepI64 (r 42) (R "aosBase") (r 41)
  , .loadI64Ptr (r 5) (r 42)
  , .cmpi64 (r 6) .ult (R "b") (R "end")
  , .selectI64 (r 9) (r 6) (R "b") (R "zero")
  , .shli64 (r 43) (r 9) (r 39)
  , .gepI64 (r 44) (R "aosBase") (r 43)
  , .loadI64Ptr (r 10) (r 44)
  , .constI64 (r 11) 18446744073708503040
  , .constI64 (r 12) 131072
  , .constI64 (r 13) (E_HAS_FVAR_FLAG + E_HAS_UPARAM_FLAG)
  , .constI64 (r 14) (E_ALLOC_FLAG + 3)
  , .andi64 (r 19) (r 5) (r 11)
  , .andi64 (r 27) (r 10) (r 11)
  , .cmpi64 (r 30) .eq (r 19) (R "zero")
  , .cmpi64 (r 31) .eq (r 27) (R "zero")
  , .ori1 (r 32) (r 30) (r 31)
  , .cmpi64 (r 33) .ult (r 19) (r 27)
  , .selectI64 (r 34) (r 33) (r 27) (r 19)
  , .selectI64 (r 35) (r 32) (R "zero") (r 34)
  , .andi64 (r 20) (r 5) (r 10)
  , .andi64 (r 36) (r 20) (r 12)
  , .ori64 (r 21) (r 5) (r 10)
  , .andi64 (r 37) (r 21) (r 13)
  , .ori64 (r 45) (r 35) (r 14)
  , .ori64 (r 46) (r 45) (r 36)
  , .ori64 (r 48) (r 46) (r 37)
  , .shli64 (r 50) (R "end") (r 39)
  , .gepI64 (r 52) (R "aosBase") (r 50)
  , .storeI64Ptr (r 48) (r 52)
  , .gepI64 (r 53) (r 52) (R "one")
  , .storeI64Ptr (R "a") (r 53)
  , .gepI64 (r 54) (r 52) (r 39)
  , .storeI64Ptr (R "b") (r 54)
  , .gepI64 (r 55) (r 52) (r 38)
  , .storeI64Ptr (R "c") (r 55) ]

/-- Inlined `Lam`/`Pi` (`tag == 4 || tag == 5`) allocation fast-path inside
    `tlean_k_rebuild`, combining child summary bits in place (`constBound` at bit 17,
    `hasFVar` at bit 18, `hasLevelParam` at bit 19, `scopeCode = joinScope sA (under sB)`
    in bits 20..63) using the zeroed slot `0` invariant. -/
private def inlineRebuildBinderAlloc (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  [ .addi64 (r 0) (R "end") (R "one") ] ++
  stStoreConst K_ENEXT (r 0) (n + 60) ++
  [ .constI64 (r 39) 2
  , .constI64 (r 38) 3
  , .cmpi64 (r 1) .ult (R "a") (R "end")
  , .selectI64 (r 4) (r 1) (R "a") (R "zero")
  , .shli64 (r 41) (r 4) (r 39)
  , .gepI64 (r 42) (R "aosBase") (r 41)
  , .loadI64Ptr (r 5) (r 42)
  , .cmpi64 (r 6) .ult (R "b") (R "end")
  , .selectI64 (r 9) (r 6) (R "b") (R "zero")
  , .shli64 (r 43) (r 9) (r 39)
  , .gepI64 (r 44) (R "aosBase") (r 43)
  , .loadI64Ptr (r 10) (r 44)
  , .constI64 (r 11) 18446744073708503040
  , .constI64 (r 12) 131072
  , .constI64 (r 13) (E_HAS_FVAR_FLAG + E_HAS_UPARAM_FLAG)
  , .constI64 (r 15) E_ALLOC_FLAG
  , .ori64 (r 14) (R "tag") (r 15)
  , .constI64 (r 16) 1048576
  , .andi64 (r 19) (r 5) (r 11)
  , .andi64 (r 22) (r 10) (r 11)
  , .cmpi64 (r 23) .ugt (r 22) (r 16)
  , .subi64 (r 24) (r 22) (r 16)
  , .selectI64 (r 27) (r 23) (r 24) (r 22)
  , .cmpi64 (r 30) .eq (r 19) (R "zero")
  , .cmpi64 (r 31) .eq (r 27) (R "zero")
  , .ori1 (r 32) (r 30) (r 31)
  , .cmpi64 (r 33) .ult (r 19) (r 27)
  , .selectI64 (r 34) (r 33) (r 27) (r 19)
  , .selectI64 (r 35) (r 32) (R "zero") (r 34)
  , .andi64 (r 20) (r 5) (r 10)
  , .andi64 (r 36) (r 20) (r 12)
  , .ori64 (r 21) (r 5) (r 10)
  , .andi64 (r 37) (r 21) (r 13)
  , .ori64 (r 45) (r 35) (r 14)
  , .ori64 (r 46) (r 45) (r 36)
  , .ori64 (r 48) (r 46) (r 37)
  , .shli64 (r 50) (R "end") (r 39)
  , .gepI64 (r 52) (R "aosBase") (r 50)
  , .storeI64Ptr (r 48) (r 52)
  , .gepI64 (r 53) (r 52) (R "one")
  , .storeI64Ptr (R "a") (r 53)
  , .gepI64 (r 54) (r 52) (r 39)
  , .storeI64Ptr (R "b") (r 54)
  , .gepI64 (r 55) (r 52) (r 38)
  , .storeI64Ptr (R "c") (r 55) ]

/-- Inlined canonical `BVar(0..63)` or `Sort(0..3)` allocation inside
    `tlean_k_rebuild` (precondition: `end < E_CAP`), keeping the `tag < 2`
    branch call-free so LLVM shrink-wraps callee-saved spills off the hot path. -/
private def inlineRebuildCanonAlloc (word0Reg : Reg) (canonOff : Nat) (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  [ .addi64 (r 0) (R "end") (R "one") ] ++
  stStoreConst K_ENEXT (r 0) (n + 10) ++
  [ .constI64 (r 1) 2
  , .constI64 (r 2) 3
  , .shli64 (r 3) (R "end") (r 1)
  , .gepI64 (r 4) (R "aosBase") (r 3)
  , .storeI64Ptr word0Reg (r 4)
  , .gepI64 (r 5) (r 4) (R "one")
  , .storeI64Ptr (R "a") (r 5)
  , .gepI64 (r 6) (r 4) (r 1)
  , .storeI64Ptr (R "zero") (r 6)
  , .gepI64 (r 7) (r 4) (r 2)
  , .storeI64Ptr (R "zero") (r 7) ] ++
  stStoreArr canonOff (R "a") (R "end") (n + 20)

/-- Wave 9-A ultra-fast 2-way expression builder:
    - `App` (3) takes the hottest specialized 2-way path directly: parallel
      2-mul xxHash64-prime hash, adaptive 256K/2M 2-way buckets, in-place
      36-bit tag masking (zero shifts), 3-word AoS match (skipping `word3`),
      lazy `way1` load, and call-free inlined `App` allocation on miss.
    - `Lam` (4), `Pi` (5), `Const` (2), `Let` (6), `Proj` (9) take a fast 2-way
      path with parallel hash, in-place tag mask, and call-free inlined
      `Lam`/`Pi` allocation on miss.
    - `BVar(0..63)` and `Sort(0..3)` keep the O(1) L1 canonical cache.
    - `NatLit` (7) and other rare tags retain the legacy 2-way `OFF_REBUILD` path. -/
def lowerKernelRebuild : MLIRFunc :=
  { name := "tlean_k_rebuild"
    params := [(R "st", .ptr), (R "tag", .i64), (R "a", .i64), (R "b", .i64), (R "c", .i64)]
    retTy := .i64
    ops := []
    retVal := R "result"
    stmts :=
      [ .ops
          (stLoadConst (R "end") K_ENEXT 20 ++
           [ .constI64 (R "zero") 0, .constI64 (R "one") 1, .constI64 (R "two") 2
           , .constI64 (R "three") 3, .constI64 (R "four") 4, .constI64 (R "five") 5
           , .constI64 (R "six") 6, .constI64 (R "nine") 9
           , .constI64 (R "cap") E_CAP
           , .cmpi64 (R "endLtCap") .ult (R "end") (R "cap")
           , .selectI64 (R "liveEnd") (R "endLtCap") (R "end") (R "cap")
           , .constI64 (R "offAos") OFF_E_AOS
           , .gepI64 (R "aosBase") (R "st") (R "offAos")
           , .cmpi64 (R "isAppTag") .eq (R "tag") (R "three")
           , .cmpi64 (R "appCZ") .eq (R "c") (R "zero")
           , .andi1 (R "isAppFast") (R "isAppTag") (R "appCZ") ])
      , .ifI64 (R "result") (R "isAppFast")
          [ .ops
              [ .constI64 (R "aThrAbs") (E_SCRATCH_BASE + 1048576)
              , .constI64 (R "aBktS") REBUILD_BUCKET_MASK_SMALL
              , .constI64 (R "aBktL") REBUILD_BUCKET_MASK_LARGE
              , .cmpi64 (R "aSmall") .ult (R "end") (R "aThrAbs")
              , .selectI64 (R "aMask") (R "aSmall") (R "aBktS") (R "aBktL")
              , .constI64 (R "am1") 11400714819323198485
              , .constI64 (R "am2") 14029467366897019727
              , .constI64 (R "aShMix") 29
              , .constI64 (R "aTagMask") 18446744073441116160
              , .constI64 (R "aIdMask") 268435455
              , .constI64 (R "aRebBase") OFF_REBUILD
              , .mulI64 (R "ah1") (R "a") (R "am1")
              , .mulI64 (R "ah2") (R "b") (R "am2")
              , .xori64 (R "ah") (R "ah1") (R "ah2")
              , .shrui64 (R "ahHi") (R "ah") (R "aShMix")
              , .andi64 (R "abkt") (R "ahHi") (R "aMask")
              , .shli64 (R "aslot0") (R "abkt") (R "one")
              , .gepI64 (R "aRebPtr") (R "st") (R "aRebBase")
              , .gepI64 (R "abptr") (R "aRebPtr") (R "aslot0")
              , .loadI64Ptr (R "away0") (R "abptr")
              , .andi64 (R "atagHi") (R "ah") (R "aTagMask")
              , .andi64 (R "aw0Tag") (R "away0") (R "aTagMask")
              , .andi64 (R "aw0Id") (R "away0") (R "aIdMask")
              , .cmpi64 (R "aSame0") .eq (R "aw0Tag") (R "atagHi")
              , .cmpi64 (R "aLive0") .ult (R "aw0Id") (R "liveEnd")
              , .andi1 (R "aCand0") (R "aSame0") (R "aLive0") ]
          , .ifI64 (R "appHit0") (R "aCand0")
              [ .ops
                  [ .shli64 (R "aeOff0") (R "aw0Id") (R "two")
                  , .gepI64 (R "aePtr0") (R "aosBase") (R "aeOff0")
                  , .loadI64Ptr (R "aeW00") (R "aePtr0")
                  , .gepI64 (R "aeP01") (R "aePtr0") (R "one")
                  , .loadI64Ptr (R "aeW01") (R "aeP01")
                  , .gepI64 (R "aeP02") (R "aePtr0") (R "two")
                  , .loadI64Ptr (R "aeW02") (R "aeP02")
                  , .constI64 (R "aeM0") (E_ALLOC_FLAG + E_TAG_MASK)
                  , .constI64 (R "aeExp0") (E_ALLOC_FLAG + 3)
                  , .andi64 (R "aeT00") (R "aeW00") (R "aeM0")
                  , .cmpi64 (R "aeOk00") .eq (R "aeT00") (R "aeExp0")
                  , .cmpi64 (R "aeOk01") .eq (R "aeW01") (R "a")
                  , .cmpi64 (R "aeOk02") .eq (R "aeW02") (R "b")
                  , .andi1 (R "aeOk0ab") (R "aeOk00") (R "aeOk01")
                  , .andi1 (R "aeMatch0") (R "aeOk0ab") (R "aeOk02")
                  , .selectI64 (R "aeHit0") (R "aeMatch0") (R "aw0Id") (R "zero") ] ]
              (R "aeHit0") [] (R "zero")
          , .ops [ .cmpi64 (R "appDidHit0") .ugt (R "appHit0") (R "zero") ]
          , .ifI64 (R "appFastRes") (R "appDidHit0")
              [] (R "appHit0")
              [ .ops
                  [ .gepI64 (R "abptr1") (R "abptr") (R "one")
                  , .loadI64Ptr (R "away1") (R "abptr1")
                  , .andi64 (R "aw1Tag") (R "away1") (R "aTagMask")
                  , .andi64 (R "aw1Id") (R "away1") (R "aIdMask")
                  , .cmpi64 (R "aSame1") .eq (R "aw1Tag") (R "atagHi")
                  , .cmpi64 (R "aLive1") .ult (R "aw1Id") (R "liveEnd")
                  , .andi1 (R "aCand1") (R "aSame1") (R "aLive1") ]
              , .ifI64 (R "appHit1") (R "aCand1")
                  [ .ops
                      [ .shli64 (R "aeOff1") (R "aw1Id") (R "two")
                      , .gepI64 (R "aePtr1") (R "aosBase") (R "aeOff1")
                      , .loadI64Ptr (R "aeW10") (R "aePtr1")
                      , .gepI64 (R "aeP11") (R "aePtr1") (R "one")
                      , .loadI64Ptr (R "aeW11") (R "aeP11")
                      , .gepI64 (R "aeP12") (R "aePtr1") (R "two")
                      , .loadI64Ptr (R "aeW12") (R "aeP12")
                      , .constI64 (R "aeM1") (E_ALLOC_FLAG + E_TAG_MASK)
                      , .constI64 (R "aeExp1") (E_ALLOC_FLAG + 3)
                      , .andi64 (R "aeT10") (R "aeW10") (R "aeM1")
                      , .cmpi64 (R "aeOk10") .eq (R "aeT10") (R "aeExp1")
                      , .cmpi64 (R "aeOk11") .eq (R "aeW11") (R "a")
                      , .cmpi64 (R "aeOk12") .eq (R "aeW12") (R "b")
                      , .andi1 (R "aeOk1ab") (R "aeOk10") (R "aeOk11")
                      , .andi1 (R "aeMatch1") (R "aeOk1ab") (R "aeOk12")
                      , .selectI64 (R "aeHit1") (R "aeMatch1") (R "aw1Id") (R "zero") ] ]
                  (R "aeHit1") [] (R "zero")
              , .ops [ .cmpi64 (R "appDidHit1") .ugt (R "appHit1") (R "zero") ]
              , .ifI64 (R "appRes1") (R "appDidHit1")
                  [] (R "appHit1")
                  [ .ifI64 (R "appNewId") (R "endLtCap")
                      [ .ops (inlineRebuildAppAlloc 400) ] (R "end")
                      [ .ops [ .callI64 (R "appOobId") "tlean_k_alloc_e" [R "st", R "tag", R "a", R "b", R "c"] ] ]
                      (R "appOobId")
                  , .ops
                      [ .ori64 (R "aNewWay") (R "atagHi") (R "appNewId")
                      , .storeI64Ptr (R "aNewWay") (R "abptr")
                      , .storeI64Ptr (R "away0") (R "abptr1") ] ]
                  (R "appNewId") ]
              (R "appRes1") ]
          (R "appFastRes")
          [ .ops
              [ .cmpi64 (R "isLamFast") .eq (R "tag") (R "four")
              , .cmpi64 (R "isPiFast") .eq (R "tag") (R "five")
              , .cmpi64 (R "isCstFast") .eq (R "tag") (R "two")
              , .cmpi64 (R "isLetFast") .eq (R "tag") (R "six")
              , .cmpi64 (R "isPrjFast") .eq (R "tag") (R "nine")
              , .ori1 (R "isBndFast") (R "isLamFast") (R "isPiFast")
              , .ori1 (R "isOthFast0") (R "isCstFast") (R "isLetFast")
              , .ori1 (R "isOthFast") (R "isOthFast0") (R "isPrjFast")
              , .ori1 (R "is2WayFast") (R "isBndFast") (R "isOthFast") ]
          , .ifI64 (R "resNonApp") (R "is2WayFast")
              [ .ops
                  [ .constI64 (R "bThrAbs") (E_SCRATCH_BASE + 1048576)
                  , .constI64 (R "bBktS") REBUILD_BUCKET_MASK_SMALL
                  , .constI64 (R "bBktL") REBUILD_BUCKET_MASK_LARGE
                  , .cmpi64 (R "bSmall") .ult (R "end") (R "bThrAbs")
                  , .selectI64 (R "bMask") (R "bSmall") (R "bBktS") (R "bBktL")
                  , .constI64 (R "bm1") 11400714819323198485
                  , .constI64 (R "bm2") 14029467366897019727
                  , .constI64 (R "bm3") 1609587929392839161
                  , .constI64 (R "bShMix") 29
                  , .constI64 (R "bTagMask") 18446744073441116160
                  , .constI64 (R "bIdMask") 268435455
                  , .constI64 (R "bRebBase") OFF_REBUILD
                  , .mulI64 (R "bh1") (R "a") (R "bm1")
                  , .mulI64 (R "bh2") (R "b") (R "bm2")
                  , .shli64 (R "bcSh") (R "c") (R "four")
                  , .xori64 (R "bct") (R "bcSh") (R "tag")
                  , .mulI64 (R "bh3") (R "bct") (R "bm3")
                  , .xori64 (R "bh12") (R "bh1") (R "bh2")
                  , .xori64 (R "bh") (R "bh12") (R "bh3")
                  , .shrui64 (R "bhHi") (R "bh") (R "bShMix")
                  , .andi64 (R "bbkt") (R "bhHi") (R "bMask")
                  , .shli64 (R "bslot0") (R "bbkt") (R "one")
                  , .gepI64 (R "bRebPtr") (R "st") (R "bRebBase")
                  , .gepI64 (R "bbptr") (R "bRebPtr") (R "bslot0")
                  , .loadI64Ptr (R "bway0") (R "bbptr")
                  , .andi64 (R "btagHi") (R "bh") (R "bTagMask")
                  , .andi64 (R "bw0Tag") (R "bway0") (R "bTagMask")
                  , .andi64 (R "bw0Id") (R "bway0") (R "bIdMask")
                  , .cmpi64 (R "bSame0") .eq (R "bw0Tag") (R "btagHi")
                  , .cmpi64 (R "bLive0") .ult (R "bw0Id") (R "liveEnd")
                  , .andi1 (R "bCand0") (R "bSame0") (R "bLive0") ]
              , .ifI64 (R "twoHit0") (R "bCand0")
                  [ .ops
                      [ .shli64 (R "beOff0") (R "bw0Id") (R "two")
                      , .gepI64 (R "bePtr0") (R "aosBase") (R "beOff0")
                      , .loadI64Ptr (R "beW00") (R "bePtr0")
                      , .gepI64 (R "beP01") (R "bePtr0") (R "one")
                      , .loadI64Ptr (R "beW01") (R "beP01")
                      , .gepI64 (R "beP02") (R "bePtr0") (R "two")
                      , .loadI64Ptr (R "beW02") (R "beP02")
                      , .gepI64 (R "beP03") (R "bePtr0") (R "three")
                      , .loadI64Ptr (R "beW03") (R "beP03")
                      , .constI64 (R "beM0") (E_ALLOC_FLAG + E_TAG_MASK)
                      , .constI64 (R "beAl0") E_ALLOC_FLAG
                      , .andi64 (R "beT00") (R "beW00") (R "beM0")
                      , .ori64 (R "beExp0") (R "tag") (R "beAl0")
                      , .cmpi64 (R "beOk00") .eq (R "beT00") (R "beExp0")
                      , .cmpi64 (R "beOk01") .eq (R "beW01") (R "a")
                      , .cmpi64 (R "beOk02") .eq (R "beW02") (R "b")
                      , .cmpi64 (R "beOk03") .eq (R "beW03") (R "c")
                      , .andi1 (R "beOk0ab") (R "beOk00") (R "beOk01")
                      , .andi1 (R "beOk0cd") (R "beOk02") (R "beOk03")
                      , .andi1 (R "beMatch0") (R "beOk0ab") (R "beOk0cd")
                      , .selectI64 (R "beHit0") (R "beMatch0") (R "bw0Id") (R "zero") ] ]
                  (R "beHit0") [] (R "zero")
              , .ops [ .cmpi64 (R "twoDidHit0") .ugt (R "twoHit0") (R "zero") ]
              , .ifI64 (R "twoWayRes") (R "twoDidHit0")
                  [] (R "twoHit0")
                  [ .ops
                      [ .gepI64 (R "bbptr1") (R "bbptr") (R "one")
                      , .loadI64Ptr (R "bway1") (R "bbptr1")
                      , .andi64 (R "bw1Tag") (R "bway1") (R "bTagMask")
                      , .andi64 (R "bw1Id") (R "bway1") (R "bIdMask")
                      , .cmpi64 (R "bSame1") .eq (R "bw1Tag") (R "btagHi")
                      , .cmpi64 (R "bLive1") .ult (R "bw1Id") (R "liveEnd")
                      , .andi1 (R "bCand1") (R "bSame1") (R "bLive1") ]
                  , .ifI64 (R "twoHit1") (R "bCand1")
                      [ .ops
                          [ .shli64 (R "beOff1") (R "bw1Id") (R "two")
                          , .gepI64 (R "bePtr1") (R "aosBase") (R "beOff1")
                          , .loadI64Ptr (R "beW10") (R "bePtr1")
                          , .gepI64 (R "beP11") (R "bePtr1") (R "one")
                          , .loadI64Ptr (R "beW11") (R "beP11")
                          , .gepI64 (R "beP12") (R "bePtr1") (R "two")
                          , .loadI64Ptr (R "beW12") (R "beP12")
                          , .gepI64 (R "beP13") (R "bePtr1") (R "three")
                          , .loadI64Ptr (R "beW13") (R "beP13")
                          , .constI64 (R "beM1") (E_ALLOC_FLAG + E_TAG_MASK)
                          , .constI64 (R "beAl1") E_ALLOC_FLAG
                          , .andi64 (R "beT10") (R "beW10") (R "beM1")
                          , .ori64 (R "beExp1") (R "tag") (R "beAl1")
                          , .cmpi64 (R "beOk10") .eq (R "beT10") (R "beExp1")
                          , .cmpi64 (R "beOk11") .eq (R "beW11") (R "a")
                          , .cmpi64 (R "beOk12") .eq (R "beW12") (R "b")
                          , .cmpi64 (R "beOk13") .eq (R "beW13") (R "c")
                          , .andi1 (R "beOk1ab") (R "beOk10") (R "beOk11")
                          , .andi1 (R "beOk1cd") (R "beOk12") (R "beOk13")
                          , .andi1 (R "beMatch1") (R "beOk1ab") (R "beOk1cd")
                          , .selectI64 (R "beHit1") (R "beMatch1") (R "bw1Id") (R "zero") ] ]
                      (R "beHit1") [] (R "zero")
                  , .ops [ .cmpi64 (R "twoDidHit1") .ugt (R "twoHit1") (R "zero") ]
                  , .ifI64 (R "twoRes1") (R "twoDidHit1")
                      [] (R "twoHit1")
                      [ .ops [ .andi1 (R "canInlineBnd") (R "isBndFast") (R "endLtCap") ]
                      , .ifI64 (R "twoNewId") (R "canInlineBnd")
                          [ .ops (inlineRebuildBinderAlloc 460) ] (R "end")
                          [ .ops [ .callI64 (R "twoAllocId") "tlean_k_alloc_e" [R "st", R "tag", R "a", R "b", R "c"] ] ]
                          (R "twoAllocId")
                      , .ops
                          [ .ori64 (R "bNewWay") (R "btagHi") (R "twoNewId")
                          , .storeI64Ptr (R "bNewWay") (R "bbptr")
                          , .storeI64Ptr (R "bway0") (R "bbptr1") ] ]
                      (R "twoNewId") ]
                  (R "twoRes1") ]
              (R "twoWayRes")
              [ .ops [ .cmpi64 (R "isLowTag") .ult (R "tag") (R "two") ]
              , .ifI64 (R "canonId") (R "isLowTag")
                  [ .ops
                      [ .constI64 (R "bvCap") CANON_BVAR_CAP
                      , .constI64 (R "sortCap") CANON_SORT_CAP
                      , .ori64 (R "bcOr") (R "b") (R "c")
                      , .cmpi64 (R "bcz") .eq (R "bcOr") (R "zero")
                      , .cmpi64 (R "isBvTag") .eq (R "tag") (R "zero")
                      , .cmpi64 (R "isBvRng") .ult (R "a") (R "bvCap")
                      , .andi1 (R "isCanBv0") (R "isBvTag") (R "isBvRng")
                      , .andi1 (R "isCanBv") (R "isCanBv0") (R "bcz")
                      , .cmpi64 (R "isSortTag") .eq (R "tag") (R "one")
                      , .cmpi64 (R "isSortRng") .ult (R "a") (R "sortCap")
                      , .andi1 (R "isCanSort0") (R "isSortTag") (R "isSortRng")
                      , .andi1 (R "isCanSort") (R "isCanSort0") (R "bcz") ]
                  , .ifI64 (R "lowRes") (R "isCanBv")
                      [ .ops (stLoadArr (R "bvCid") OFF_CANON_BVAR (R "a") 40 ++ rebuildMatch (R "bvCid") 100)
                      , .ifI64 (R "bvRes") (.tmp 121)
                          [] (R "bvCid")
                          [ .ifI64 (R "bvAllocRes") (R "endLtCap")
                              [ .ops
                                  ([ .addi64 (R "bvCode") (R "a") (R "two")
                                   , .constI64 (R "bvSh") E_SCOPE_SHIFT
                                   , .shli64 (R "bvHi") (R "bvCode") (R "bvSh")
                                   , .constI64 (R "bvFlags") 196608
                                   , .ori64 (R "bvW0") (R "bvHi") (R "bvFlags") ] ++
                                   inlineRebuildCanonAlloc (R "bvW0") OFF_CANON_BVAR 550) ]
                              (R "end") [] (R "zero") ]
                          (R "bvAllocRes")
                      ]
                      (R "bvRes")
                      [ .ifI64 (R "lowRes2") (R "isCanSort")
                          [ .ops (stLoadArr (R "stCid") OFF_CANON_SORT (R "a") 50 ++ rebuildMatch (R "stCid") 150)
                          , .ifI64 (R "stRes") (.tmp 171)
                              [] (R "stCid")
                              [ .ifI64 (R "stAllocRes") (R "endLtCap")
                                  [ .ops
                                      (stLoadArr (R "stUDef") OFF_U_DEF (R "a") 55 ++
                                       [ .andi64 (R "stUBit") (R "stUDef") (R "two")
                                       , .constI64 (R "stUSh") 18
                                       , .shli64 (R "stLp") (R "stUBit") (R "stUSh")
                                       , .constI64 (R "stW0Base") 1245185
                                       , .ori64 (R "stW0") (R "stW0Base") (R "stLp") ] ++
                                       inlineRebuildCanonAlloc (R "stW0") OFF_CANON_SORT 500) ]
                                  (R "end") [] (R "zero") ]
                              (R "stAllocRes")
                          ]
                          (R "stRes") [] (R "zero")
                      ]
                      (R "lowRes2")
                  ]
                  (R "lowRes") [] (R "zero")
              , .ops [ .cmpi64 (R "hasCanon") .ugt (R "canonId") (R "zero") ]
              , .ifI64 (R "resSlow") (R "hasCanon")
                  [] (R "canonId")
                  [ .ops
                      ([ .constI64 (R "rebBaseScr") E_SCRATCH_BASE
                       , .cmpi64 (R "inScrArena") .ult (R "end") (R "rebBaseScr")
                       , .subi64 (R "scrDiff") (R "end") (R "rebBaseScr")
                       , .selectI64 (R "scrLive") (R "inScrArena") (R "end") (R "scrDiff")
                       , .constI64 (R "thrLarge") 1048576
                       , .constI64 (R "bktSmall") REBUILD_BUCKET_MASK_SMALL
                       , .constI64 (R "bktLarge") REBUILD_BUCKET_MASK_LARGE
                       , .cmpi64 (R "isSmallScr") .ult (R "scrLive") (R "thrLarge")
                       , .selectI64 (R "bktFull") (R "isSmallScr") (R "bktSmall") (R "bktLarge")
                       , .constI64 (R "memo_base") K_EXPORT_MASK
                       , .gepI64 (R "memo_addr") (R "st") (R "memo_base")
                       , .loadI64Ptr (R "memo_limit") (R "memo_addr")
                       , .cmpi64 (R "stream") .ugt (R "memo_limit") (R "zero")
                       , .cmpi64 (R "small") .ult (R "memo_limit") (R "bktFull")
                       , .andi1 (R "short") (R "stream") (R "small")
                       , .andi64 (R "shortMask") (R "memo_limit") (R "bktFull")
                       , .selectI64 (R "mask") (R "short") (R "shortMask") (R "bktFull")
                       , .constI64 (R "prime") 2654435761
                       , .constI64 (R "mix64") 11400714819323198485
                       , .mulI64 (R "x") (R "a") (R "prime")
                       , .xori64 (R "y") (R "x") (R "b")
                       , .mulI64 (R "z") (R "y") (R "prime")
                       , .xori64 (R "w") (R "z") (R "c")
                       , .xori64 (R "key0") (R "w") (R "tag")
                       , .mulI64 (R "hash") (R "key0") (R "mix64")
                       , .andi64 (R "bucket") (R "hash") (R "mask")
                       , .shli64 (R "slot0") (R "bucket") (R "one")
                       , .constI64 (R "rebBase") OFF_REBUILD
                       , .gepI64 (R "rebPtr") (R "st") (R "rebBase")
                       , .gepI64 (R "bptr") (R "rebPtr") (R "slot0")
                       , .loadI64Ptr (R "way0") (R "bptr")
                       , .constI64 (R "fieldBits") 28
                       , .constI64 (R "idMask") 268435455
                       , .shrui64 (R "tag36") (R "hash") (R "fieldBits")
                       , .shrui64 (R "w0Tag") (R "way0") (R "fieldBits")
                       , .andi64 (R "w0Id") (R "way0") (R "idMask")
                       , .cmpi64 (R "sameTag0") .eq (R "w0Tag") (R "tag36")
                       , .cmpi64 (R "pos0") .ugt (R "w0Id") (R "zero")
                       , .andi1 (R "hasCur") (R "sameTag0") (R "pos0") ])
                  , .ifI64 (R "curOk") (R "hasCur")
                      [ .ops (rebuildMatch (R "w0Id") 200)
                      , .ops [ .selectI64 (R "curMatch") (.tmp 221) (R "one") (R "zero") ] ]
                      (R "curMatch") [] (R "zero")
                  , .ops [ .cmpi64 (R "hitCur") .eq (R "curOk") (R "one") ]
                  , .ifI64 (R "hashRes") (R "hitCur") [] (R "w0Id")
                      [ .ops
                          [ .gepI64 (R "bptr1") (R "bptr") (R "one")
                          , .loadI64Ptr (R "way1") (R "bptr1")
                          , .shrui64 (R "w1Tag") (R "way1") (R "fieldBits")
                          , .andi64 (R "w1Id") (R "way1") (R "idMask")
                          , .cmpi64 (R "sameTag1") .eq (R "w1Tag") (R "tag36")
                          , .cmpi64 (R "pos1") .ugt (R "w1Id") (R "zero")
                          , .andi1 (R "hasPrev") (R "sameTag1") (R "pos1") ]
                      , .ifI64 (R "prevOk") (R "hasPrev")
                          [ .ops (rebuildMatch (R "w1Id") 300)
                          , .ops [ .selectI64 (R "prevMatch") (.tmp 321) (R "one") (R "zero") ] ]
                          (R "prevMatch") [] (R "zero")
                      , .ops [ .cmpi64 (R "hitPrev") .eq (R "prevOk") (R "one") ]
                      , .ifI64 (R "fallback") (R "hitPrev") [] (R "w1Id")
                          [ .ops
                              [ .callI64 (R "allocId") "tlean_k_alloc_e" [R "st", R "tag", R "a", R "b", R "c"]
                              , .shli64 (R "tagHi") (R "tag36") (R "fieldBits")
                              , .ori64 (R "newWay") (R "tagHi") (R "allocId")
                              , .storeI64Ptr (R "newWay") (R "bptr")
                              , .storeI64Ptr (R "way0") (R "bptr1") ] ]
                          (R "allocId")
                      ]
                      (R "fallback")
                  ]
                  (R "hashRes")
              ]
              (R "resSlow")
          ]
          (R "resNonApp")
      ]
  }

def lowerKernelRebuildLevel : MLIRFunc :=
  { name := "tlean_k_rebuild_level"
    params := [(R "st", .ptr), (R "tag", .i64), (R "a", .i64), (R "b", .i64)]
    retTy := .i64
    ops := []
    retVal := R "result"
    stmts :=
      [ .ops
          ([ .constI64 (R "zero") 0, .constI64 (R "one") 1
           , .constI64 (R "cap") U_CAP, .constI64 (R "memo_full") (LEVEL_REBUILD_CAP - 1)
           , .constI64 (R "memo_base") K_EXPORT_MASK
           , .gepI64 (R "memo_addr") (R "st") (R "memo_base")
           , .loadI64Ptr (R "memo_limit") (R "memo_addr")
           , .constI64 (R "memo_zero") 0
           , .cmpi64 (R "memo_fixed") .eq (R "memo_limit") (R "memo_zero")
           , .andi64 (R "memo_prefix") (R "memo_limit") (R "memo_full")
           , .selectI64 (R "mask") (R "memo_fixed") (R "memo_full") (R "memo_prefix")
           , .constI64 (R "prime") 2654435761
           , .mulI64 (R "x") (R "a") (R "prime")
           , .xori64 (R "y") (R "x") (R "b")
           , .mulI64 (R "z") (R "y") (R "prime")
           , .xori64 (R "key") (R "z") (R "tag")
           , .andi64 (R "slot") (R "key") (R "mask") ] ++
           stLoadArr (R "id") OFF_LEVEL_REBUILD (R "slot") 10 ++
           stLoadConst (R "end") K_UNEXT 20 ++
           [ .cmpi64 (R "positive") .ugt (R "id") (R "zero")
           , .cmpi64 (R "prior") .ult (R "id") (R "end")
           , .cmpi64 (R "inRange") .ult (R "id") (R "cap")
           , .andi1 (R "live") (R "positive") (R "prior")
           , .andi1 (R "valid") (R "live") (R "inRange")
           , .selectI64 (R "safe") (R "valid") (R "id") (R "zero") ] ++
           stLoadArr (R "defined") OFF_U_DEF (R "safe") 30 ++
           stLoadArr (R "t0") OFF_U_TAG (R "safe") 40 ++
           stLoadArr (R "a0") OFF_U_A (R "safe") 50 ++
           stLoadArr (R "b0") OFF_U_B (R "safe") 60 ++
           [ .andi64 (R "defBit") (R "defined") (R "one")
           , .cmpi64 (R "set") .eq (R "defBit") (R "one")
           , .cmpi64 (R "t1") .eq (R "t0") (R "tag")
           , .cmpi64 (R "a1") .eq (R "a0") (R "a")
           , .cmpi64 (R "b1") .eq (R "b0") (R "b")
           , .andi1 (R "ta") (R "t1") (R "a1")
           , .andi1 (R "active") (R "valid") (R "set")
           , .andi1 (R "same") (R "ta") (R "b1")
           , .andi1 (R "hit") (R "active") (R "same") ])
      , .ifI64 (R "result") (R "hit") [] (R "id")
          [ .ops
              ([ .callI64 (R "newId") "tlean_k_alloc_u" [R "st", R "tag", R "a", R "b"] ] ++
               stStoreArr OFF_LEVEL_REBUILD (R "slot") (R "newId") 80) ]
          (R "newId")
      ]
  }
/-- Cons `(val, next)` onto the pool allocator; returns `cell_id` or `0` on overflow. -/
def lowerKernelPoolCons : MLIRFunc :=
  { name := "tlean_k_pool_cons"
    params := [(R "st", .ptr), (R "val", .i64), (R "next", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "pcap") P_CAP
           ] ++
           stLoadConst (R "id") K_PNEXT 10 ++
           [ .cmpi64 (R "ok") .ult (R "id") (R "pcap") ])
      , .ifI64 (R "res") (R "ok")
          [ .ops
              ([ .addi64 (R "nxt") (R "id") (R "c1") ] ++
               stStoreConst K_PNEXT (R "nxt") 20 ++
               stStoreArr OFF_P_VAL (R "id") (R "val") 30 ++
               stStoreArr OFF_P_NEXT (R "id") (R "next") 40)
          ]
          (R "id")
          [ .ops
              ([ .constI64 (R "esrc") 3 ] ++
               stStoreConst K_ERR_SRC (R "esrc") 55 ++
               stStoreConst K_ERR (R "c1") 50) ]
          (R "c0")
      ]
    retVal := R "res"
  }

/-- A 2-way bucket holds two candidate pool addresses. Check each against
    the current frontier and both immutable fields before returning it. -/
def lowerKernelLevelCons : MLIRFunc :=
  { name := "tlean_k_level_cons"
    params := [(R "st", .ptr), (R "val", .i64), (R "next", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "zero") 0
           , .constI64 (R "one") 1
           , .constI64 (R "capacity") P_CAP
           , .constI64 (R "memo_full") (LEVEL_CELL_CAP - 1)
           , .constI64 (R "memo_base") K_EXPORT_MASK
           , .gepI64 (R "memo_addr") (R "st") (R "memo_base")
           , .loadI64Ptr (R "memo_limit") (R "memo_addr")
           , .constI64 (R "memo_zero") 0
           , .cmpi64 (R "memo_fixed") .eq (R "memo_limit") (R "memo_zero")
           , .andi64 (R "memo_prefix") (R "memo_limit") (R "memo_full")
           , .selectI64 (R "mask") (R "memo_fixed") (R "memo_full") (R "memo_prefix")
           , .shrui64 (R "mask2") (R "mask") (R "one")
           , .constI64 (R "prime") 2654435761
           , .mulI64 (R "scaled") (R "val") (R "prime")
           , .xori64 (R "hash") (R "scaled") (R "next")
           , .andi64 (R "bucket") (R "hash") (R "mask2")
           , .shli64 (R "slot0") (R "bucket") (R "one")
           , .addi64 (R "slot1") (R "slot0") (R "one") ] ++
           stLoadArr (R "id0") OFF_LEVEL_CELL (R "slot0") 10 ++
           stLoadConst (R "limit") K_PNEXT 20 ++
           [ .cmpi64 (R "present0") .ugt (R "id0") (R "zero")
           , .cmpi64 (R "prior0") .ult (R "id0") (R "limit")
           , .cmpi64 (R "small0") .ult (R "id0") (R "capacity")
           , .andi1 (R "live0") (R "present0") (R "prior0")
           , .andi1 (R "valid0") (R "live0") (R "small0")
           , .selectI64 (R "safe0") (R "valid0") (R "id0") (R "zero") ] ++
           stLoadArr (R "v0") OFF_P_VAL (R "safe0") 30 ++
           stLoadArr (R "t0") OFF_P_NEXT (R "safe0") 40 ++
           [ .cmpi64 (R "headMatch0") .eq (R "v0") (R "val")
           , .cmpi64 (R "tailMatch0") .eq (R "t0") (R "next")
           , .andi1 (R "same0") (R "headMatch0") (R "tailMatch0")
           , .andi1 (R "hit0") (R "valid0") (R "same0") ])
      , .ifI64 (R "result") (R "hit0") [] (R "id0")
          [ .ops
              (stLoadArr (R "id1") OFF_LEVEL_CELL (R "slot1") 60 ++
               [ .cmpi64 (R "present1") .ugt (R "id1") (R "zero")
               , .cmpi64 (R "prior1") .ult (R "id1") (R "limit")
               , .cmpi64 (R "small1") .ult (R "id1") (R "capacity")
               , .andi1 (R "live1") (R "present1") (R "prior1")
               , .andi1 (R "valid1") (R "live1") (R "small1")
               , .selectI64 (R "safe1") (R "valid1") (R "id1") (R "zero") ] ++
               stLoadArr (R "v1") OFF_P_VAL (R "safe1") 70 ++
               stLoadArr (R "t1") OFF_P_NEXT (R "safe1") 80 ++
               [ .cmpi64 (R "headMatch1") .eq (R "v1") (R "val")
               , .cmpi64 (R "tailMatch1") .eq (R "t1") (R "next")
               , .andi1 (R "same1") (R "headMatch1") (R "tailMatch1")
               , .andi1 (R "hit1") (R "valid1") (R "same1") ])
          , .ifI64 (R "res1") (R "hit1") [] (R "id1")
              [ .ops
                  ([ .callI64 (R "fresh") "tlean_k_pool_cons" [R "st", R "val", R "next"] ] ++
                   stStoreArr OFF_LEVEL_CELL (R "slot0") (R "fresh") 50 ++
                   stStoreArr OFF_LEVEL_CELL (R "slot1") (R "id0") 90) ]
              (R "fresh")
          ]
          (R "res1") ]
    retVal := R "result"
  }

/-- Mint a closed free variable `E_FVAR(fid)` with `OFF_FVAR_TY[fid] = ty` and `OFF_FVAR_VAL[fid] = val`. -/
def lowerKernelMintFVar : MLIRFunc :=
  { name := "tlean_k_mint_fvar"
    params := [(R "st", .ptr), (R "ty", .i64), (R "val", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "fvarTag") E_FVAR_TAG
           , .constI64 (R "fcap") FVAR_CAP
           , .constI64 (R "fmmask") FVAR_MEMO_MASK
           , .constI64 (R "fh1") 2654435761
           , .constI64 (R "fh2") 40503
           , .constI64 (R "fh3") 65537
           ] ++
           stLoadConst (R "depth") K_FVAR_DEPTH 5 ++
           stLoadConst (R "raw_fgen") K_SU_GEN 7 ++
           stLoadConst (R "fid") K_FVAR_NEXT 10 ++
           [ .cmpi64 (R "fg_is_z") .eq (R "raw_fgen") (R "c0")
           , .selectI64 (R "fgen") (R "fg_is_z") (R "c1") (R "raw_fgen")
           , .mulI64 (R "fm1") (R "depth") (R "fh1")
           , .mulI64 (R "fm2") (R "ty") (R "fh2")
           , .mulI64 (R "fm3") (R "val") (R "fh3")
           , .xori64 (R "fx1") (R "fm1") (R "fm2")
           , .xori64 (R "fx2") (R "fx1") (R "fm3")
           , .andi64 (R "fslot") (R "fx2") (R "fmmask")
           ] ++
           stLoadStride (R "fcd") OFF_FVAR_MEMO FVAR_MEMO_STRIDE 0 (R "fslot") 110 ++
           stLoadStride (R "fcty") OFF_FVAR_MEMO FVAR_MEMO_STRIDE 1 (R "fslot") 120 ++
           stLoadStride (R "fcval") OFF_FVAR_MEMO FVAR_MEMO_STRIDE 2 (R "fslot") 130 ++
           stLoadStride (R "fcgen") OFF_FVAR_MEMO FVAR_MEMO_STRIDE 3 (R "fslot") 140 ++
           stLoadStride (R "fcres") OFF_FVAR_MEMO FVAR_MEMO_STRIDE 4 (R "fslot") 150 ++
           [ .cmpi64 (R "fg_nz") .ugt (R "fgen") (R "c0")
           , .cmpi64 (R "fh_g") .eq (R "fcgen") (R "fgen")
           , .cmpi64 (R "fh_d") .eq (R "fcd") (R "depth")
           , .cmpi64 (R "fh_t") .eq (R "fcty") (R "ty")
           , .cmpi64 (R "fh_v") .eq (R "fcval") (R "val")
           , .cmpi64 (R "fh_r") .ugt (R "fcres") (R "c0")
           , .andi1 (R "fa1") (R "fg_nz") (R "fh_g")
           , .andi1 (R "fa2") (R "fh_d") (R "fh_t")
           , .andi1 (R "fa3") (R "fh_v") (R "fh_r")
           , .andi1 (R "fa12") (R "fa1") (R "fa2")
           , .andi1 (R "fhit") (R "fa12") (R "fa3")
           , .cmpi64 (R "fid_pos") .ugt (R "fid") (R "c0")
           , .cmpi64 (R "fid_cap") .ult (R "fid") (R "fcap")
           , .andi1 (R "ok") (R "fid_pos") (R "fid_cap") ])
      , .ifI64 (R "res") (R "fhit")
          [] (R "fcres")
          [ .ifI64 (R "mint_res") (R "ok")
              [ .ops
                  ([ .addi64 (R "nxt") (R "fid") (R "c1") ] ++
                   stStoreConst K_FVAR_NEXT (R "nxt") 20 ++
                   stStoreArr OFF_FVAR_TY (R "fid") (R "ty") 30 ++
                   stStoreArr OFF_FVAR_VAL (R "fid") (R "val") 40 ++
                   [ .callI64 (R "fv") "tlean_k_alloc_e" [R "st", R "fvarTag", R "fid", R "c0", R "c0"] ] ++
                   stStoreStride OFF_FVAR_MEMO FVAR_MEMO_STRIDE 0 (R "fslot") (R "depth") 160 ++
                   stStoreStride OFF_FVAR_MEMO FVAR_MEMO_STRIDE 1 (R "fslot") (R "ty") 170 ++
                   stStoreStride OFF_FVAR_MEMO FVAR_MEMO_STRIDE 2 (R "fslot") (R "val") 180 ++
                   stStoreStride OFF_FVAR_MEMO FVAR_MEMO_STRIDE 3 (R "fslot") (R "fgen") 190 ++
                   stStoreStride OFF_FVAR_MEMO FVAR_MEMO_STRIDE 4 (R "fslot") (R "fv") 200)
              ]
              (R "fv")
              [ .ops
                  ([ .constI64 (R "esrc") 9 ] ++
                   stStoreConst K_ERR_SRC (R "esrc") 50 ++
                   stStoreConst K_ERR (R "c1") 60) ]
              (R "c0")
          ] (R "mint_res")
      ]
    retVal := R "res"
  }

/-- Inline `hasFVar == 0`, `ch == fv`, and other-`FVar` fast-path before recursing in `tlean_k_abstract1`. -/
private def inlineChildAbstract1 (ch cut resReg : Reg) (tid : Nat) : List MLIRStmt :=
  let r (i : Nat) := Reg.tmp (tid + i)
  [ .ops
      [ .cmpi64 (r 0) .eq ch (R "fv")
      , .cmpi64 (r 1) .ugt (R "f1") (R "c0")
      , .andi1 (r 2) (r 0) (r 1) ]
  , .ifI64 resReg (r 2)
      [ .ops [ .callI64 (r 3) "tlean_k_rebuild" [R "st", R "c0", cut, R "c0", R "c0"] ] ]
      (r 3)
      [ .ops
          ([ .cmpi64 (r 4) .ugt ch (R "c0")
           , .cmpi64 (r 5) .ult ch (R "ecap_a")
           , .andi1 (r 6) (r 4) (r 5)
           , .andi1 (r 7) (r 6) (r 1)
           , .selectI64 (r 8) (r 7) ch (R "c0") ] ++
           stLoadExprWord (r 9) 0 (r 8) (tid + 20) ++
           [ .constI64 (r 10) E_HAS_FVAR_FLAG
           , .constI64 (r 11) E_TAG_MASK
           , .constI64 (r 12) E_FVAR_TAG
           , .andi64 (r 17) (r 9) (r 10)
           , .andi64 (r 18) (r 9) (r 11)
           , .cmpi64 (r 13) .eq (r 17) (R "c0")
           , .cmpi64 (r 19) .eq (r 18) (r 12)
           , .ori1 (r 20) (r 13) (r 19)
           , .andi1 (r 14) (r 7) (r 20) ])
      , .ifI64 (r 15) (r 14)
          [] ch
          [ .ifI64 (r 16) (r 7)
              [ .ops [ .callI64 (r 21) "tlean_k_abstract1_rec"
                  [R "st", ch, R "fv", cut, R "f1", r 9, R "absKey", R "imask", R "ei_gen"] ] ]
              (r 21)
              [ .ops [ .callI64 (r 22) "tlean_k_abstract1" [R "st", ch, R "fv", cut, R "f1"] ] ]
              (r 22) ]
          (r 16)
      ]
      (r 15)
  ]

/-- Shared cache-probe + recursive body of `tlean_k_abstract1` and `tlean_k_abstract1_rec`. -/
private def lowerAbstract1Core : List MLIRStmt :=
  [ .ops
      ([ .constI64 (R "ih1") 2654435761
       , .constI64 (R "ih2") 40503
       , .constI64 (R "ih3") 65537
       , .mulI64 (R "im1") (R "e") (R "ih1")
       , .mulI64 (R "im2") (R "absKey") (R "ih2")
       , .mulI64 (R "im3") (R "idx") (R "ih3")
       , .xori64 (R "ix1") (R "im1") (R "im2")
       , .xori64 (R "ix2") (R "ix1") (R "im3")
       , .andi64 (R "islot") (R "ix2") (R "imask")
       , .constI64 (R "memoRowWidth") transformWords
       , .mulI64 (R "memoRowIndex") (R "islot") (R "memoRowWidth") ] ++
       stRowPtr (R "ei_ptr") OFF_EI_E (R "memoRowIndex") 210 ++
       stLoadRowWord (R "ice") (R "ei_ptr") 0 211 ++
       stLoadRowWord (R "icv") (R "ei_ptr") 1 212 ++
       stLoadRowWord (R "ici") (R "ei_ptr") 2 213 ++
       stLoadRowWord (R "icgn") (R "ei_ptr") 3 214 ++
       stLoadRowWord (R "icrs") (R "ei_ptr") 4 215 ++
       [ .cmpi64 (R "ig_nz") .ugt (R "ei_gen") (R "c0")
       , .cmpi64 (R "ih_g") .eq (R "icgn") (R "ei_gen")
       , .cmpi64 (R "ih_e") .eq (R "ice") (R "e")
       , .cmpi64 (R "ih_v") .eq (R "icv") (R "absKey")
       , .cmpi64 (R "ih_i") .eq (R "ici") (R "idx")
       , .cmpi64 (R "ih_r") .ugt (R "icrs") (R "c0")
       , .andi1 (R "ia2") (R "ih_g") (R "ih_e")
       , .andi1 (R "ia3") (R "ih_v") (R "ih_i")
       , .andi1 (R "ia4") (R "ia2") (R "ia3")
       , .andi1 (R "ia5") (R "ia4") (R "ih_r")
       , .andi1 (R "ei_hit") (R "ig_nz") (R "ia5") ])
  , .ifI64 (R "icache") (R "ei_hit")
      [] (R "icrs")
      [ .ops
          ([ .subi64 (R "f1") (R "fuel") (R "c1")
           , .constI64 (R "tmask_a1") E_TAG_MASK
           , .andi64 (R "tg") (R "e_word0") (R "tmask_a1") ] ++
           stLoadArr (R "a") OFF_E_A (R "e") 40 ++
           stLoadArr (R "b") OFF_E_B (R "e") 50 ++
           [ .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
           , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
           , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
           , .ori1 (R "is_bnd") (R "is_lam") (R "is_pi")
           , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
           , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9") ])
      , .ifI64 (R "r_app") (R "is_app")
          (inlineChildAbstract1 (R "a") (R "idx") (R "na") 1000 ++
           inlineChildAbstract1 (R "b") (R "idx") (R "nb") 1050 ++
           [ .ops
              [ .cmpi64 (R "ae") .eq (R "na") (R "a")
              , .cmpi64 (R "be") .eq (R "nb") (R "b")
              , .andi1 (R "same_ab") (R "ae") (R "be") ]
           , .ifI64 (R "napp") (R "same_ab")
              [] (R "e")
              [ .ops [ .callI64 (R "napp_a") "tlean_k_rebuild" [R "st", R "c3", R "na", R "nb", R "c0"] ] ]
              (R "napp_a") ])
          (R "napp")
          [ .ops
              ([ .addi64 (R "idx1") (R "idx") (R "c1") ] ++
               stLoadArr (R "c") OFF_E_C (R "e") 60)
          , .ifI64 (R "r_bnd") (R "is_bnd")
              (inlineChildAbstract1 (R "a") (R "idx") (R "na") 1100 ++
               inlineChildAbstract1 (R "b") (R "idx1") (R "nb") 1150 ++
               [ .ops
                  [ .cmpi64 (R "ae") .eq (R "na") (R "a")
                  , .cmpi64 (R "be") .eq (R "nb") (R "b")
                  , .andi1 (R "same_ab") (R "ae") (R "be") ]
               , .ifI64 (R "nbnd") (R "same_ab")
                  [] (R "e")
                  [ .ops [ .callI64 (R "nbnd_a") "tlean_k_rebuild" [R "st", R "tg", R "na", R "nb", R "c"] ] ]
                  (R "nbnd_a") ])
              (R "nbnd")
              [ .ifI64 (R "r_let") (R "is_let")
                  (inlineChildAbstract1 (R "a") (R "idx") (R "na") 1200 ++
                   inlineChildAbstract1 (R "b") (R "idx") (R "nb") 1250 ++
                   inlineChildAbstract1 (R "c") (R "idx1") (R "nc") 1300 ++
                   [ .ops
                      [ .cmpi64 (R "ae") .eq (R "na") (R "a")
                      , .cmpi64 (R "be") .eq (R "nb") (R "b")
                      , .cmpi64 (R "ce") .eq (R "nc") (R "c")
                      , .andi1 (R "same_ab") (R "ae") (R "be")
                      , .andi1 (R "same_abc") (R "same_ab") (R "ce") ]
                   , .ifI64 (R "nlet") (R "same_abc")
                      [] (R "e")
                      [ .ops [ .callI64 (R "nlet_a") "tlean_k_rebuild" [R "st", R "c6", R "na", R "nb", R "nc"] ] ]
                      (R "nlet_a") ])
                  (R "nlet")
                  [ .ifI64 (R "r_proj") (R "is_proj")
                      (inlineChildAbstract1 (R "c") (R "idx") (R "nc") 1350 ++
                       [ .ops [ .cmpi64 (R "ce") .eq (R "nc") (R "c") ]
                       , .ifI64 (R "nprj") (R "ce")
                          [] (R "e")
                          [ .ops [ .callI64 (R "nprj_a") "tlean_k_rebuild" [R "st", R "c9", R "a", R "b", R "nc"] ] ]
                          (R "nprj_a") ])
                      (R "nprj") [] (R "e") ]
                  (R "r_proj") ]
              (R "r_let") ]
          (R "r_bnd")
      , .ops
          (stLoadConst (R "ei_kerr") K_ERR 260 ++
           [ .cmpi64 (R "icomp_ok") .ugt (R "r_app") (R "c0")
           , .cmpi64 (R "ike_0") .eq (R "ei_kerr") (R "c0")
           , .andi1 (R "ist1") (R "ig_nz") (R "icomp_ok")
           , .andi1 (R "ido_st") (R "ist1") (R "ike_0") ])
      , .ifI64 (R "icache_miss") (R "ido_st")
          [ .ops
              (stStoreRowWord (R "ei_ptr") 0 (R "e") 270 ++
               stStoreRowWord (R "ei_ptr") 1 (R "absKey") 271 ++
               stStoreRowWord (R "ei_ptr") 2 (R "idx") 272 ++
               stStoreRowWord (R "ei_ptr") 3 (R "ei_gen") 273 ++
               stStoreRowWord (R "ei_ptr") 4 (R "r_app") 274) ]
          (R "r_app") [] (R "r_app") ]
      (R "icache_miss") ]

/-- Specialized fast recursive worker for `tlean_k_abstract1` carrying `e_word0`,
    `absKey`, `imask`, and `ei_gen` in registers (verified `0 < e < E_CAP`, `fuel > 0`,
    `hasFVar != 0`, `e != fv`, `tag != E_FVAR_TAG`). -/
def lowerKernelAbstract1Rec : MLIRFunc :=
  { name := "tlean_k_abstract1_rec"
    params := [(R "st", .ptr), (R "e", .i64), (R "fv", .i64), (R "idx", .i64),
               (R "fuel", .i64), (R "e_word0", .i64), (R "absKey", .i64),
               (R "imask", .i64), (R "ei_gen", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .constI64 (R "ecap_a") E_CAP ] ] ++
      lowerAbstract1Core
    retVal := R "icache"
  }

/-- Abstract closed free variable `fv` to `BVar(idx)` in `e`; O(1) skip when `hasFVar(e) == 0`. -/
def lowerKernelAbstract1 : MLIRFunc :=
  { name := "tlean_k_abstract1"
    params := [(R "st", .ptr), (R "e", .i64), (R "fv", .i64), (R "idx", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .cmpi64 (R "has_f") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "ez") .ugt (R "e") (R "c0")
          , .constI64 (R "ecap_a") E_CAP
          , .cmpi64 (R "e_inb") .ult (R "e") (R "ecap_a")
          , .andi1 (R "go0") (R "has_f") (R "ez")
          , .andi1 (R "go") (R "go0") (R "e_inb") ]
      , .ifI64 (R "res") (R "go")
          [ .ops [ .cmpi64 (R "hit_fv") .eq (R "e") (R "fv") ]
          , .ifI64 (R "r_hit") (R "hit_fv")
              [ .ops [ .callI64 (R "bv") "tlean_k_rebuild" [R "st", R "c0", R "idx", R "c0", R "c0"] ] ]
              (R "bv")
              [ .ops
                  (stLoadExprWord (R "e_word0") 0 (R "e") 20 ++
                   [ .constI64 (R "fvMask_a1") E_HAS_FVAR_FLAG
                   , .constI64 (R "tm_a1") E_TAG_MASK
                   , .constI64 (R "fvt_a1") E_FVAR_TAG
                   , .andi64 (R "hasFv") (R "e_word0") (R "fvMask_a1")
                   , .andi64 (R "tg_a1") (R "e_word0") (R "tm_a1")
                   , .cmpi64 (R "no_fv0") .eq (R "hasFv") (R "c0")
                   , .cmpi64 (R "is_ofv") .eq (R "tg_a1") (R "fvt_a1")
                   , .ori1 (R "no_fv") (R "no_fv0") (R "is_ofv") ])
              , .ifI64 (R "r_skip") (R "no_fv")
                  [] (R "e")
                  ([ .ops
                      ([ .constI64 (R "absTag") 2305843009213693952
                       , .addi64 (R "absKey") (R "absTag") (R "fv")
                       , .constI64 (R "memo_full") EI_MASK
                       , .constI64 (R "memo_base") K_EXPORT_MASK
                       , .gepI64 (R "memo_addr") (R "st") (R "memo_base")
                       , .loadI64Ptr (R "memo_limit") (R "memo_addr")
                       , .constI64 (R "memo_zero") 0
                       , .cmpi64 (R "memo_fixed") .eq (R "memo_limit") (R "memo_zero")
                       , .andi64 (R "memo_prefix") (R "memo_limit") (R "memo_full")
                       , .selectI64 (R "imask") (R "memo_fixed") (R "memo_full") (R "memo_prefix") ] ++
                       stLoadConst (R "ei_gen") K_SU_GEN 200) ] ++
                   lowerAbstract1Core)
                  (R "icache")
              ] (R "r_skip")
          ] (R "r_hit")
          [] (R "e")
      ]
    retVal := R "res"
  }

/-- Compute the 4-word 2-way bucket offset `(bucket <<< 2)` in `OFF_MANY_MEMO`
    (524,288 buckets x 2 ways x 2 words = 2,097,152 words = 16 MB). -/
private def manyMemoBucketSlot (eReg idxReg slotReg : Reg) (tid : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (tid + i)
  [ .constI64 (r 0) 2654435761
  , .constI64 (r 1) 40503
  , .constI64 (r 2) 16
  , .constI64 (r 3) MANY_MEMO_BUCKET_MASK
  , .constI64 (r 10) 2
  , .mulI64 (r 4) eReg (r 0)
  , .mulI64 (r 5) idxReg (r 1)
  , .xori64 (r 6) (r 4) (r 5)
  , .shrui64 (r 7) (r 6) (r 2)
  , .xori64 (r 8) (r 6) (r 7)
  , .andi64 (r 9) (r 8) (r 3)
  , .shli64 slotReg (r 9) (r 10) ]

/-- Probe 2-way `OFF_MANY_MEMO` at precomputed `slotReg = bucket <<< 2`.
    Both ways (4 words = 32 bytes) live in a single 64-byte cache line. -/
private def manyMemoProbeSlot (eReg idxReg keyReg slotReg dstReg : Reg) (tid : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (tid + i)
  [ .constI64 (r 11) OFF_MANY_MEMO
  , .gepI64 (r 12) (R "st") (r 11)
  , .gepI64 (r 13) (r 12) slotReg
  , .gepI64 (r 14) (r 13) (R "c1")
  , .constI64 (r 15) 2
  , .constI64 (r 16) 3
  , .gepI64 (r 33) (r 13) (r 15)
  , .gepI64 (r 34) (r 13) (r 16)
  , .loadI64Ptr (r 17) (r 13)
  , .loadI64Ptr (r 18) (r 14)
  , .loadI64Ptr (r 35) (r 33)
  , .loadI64Ptr (r 36) (r 34)
  , .constI64 (r 21) 56
  , .constI64 (r 22) 28
  , .constI64 (r 23) 0xFF0000000FFFFFFF
  , .constI64 (r 24) 0x0FFFFFFF
  , .shli64 (r 25) idxReg (r 21)
  , .ori64 (r 26) (r 25) eReg
  , .andi64 (r 27) (r 17) (r 23)
  , .cmpi64 (r 28) .eq (r 18) keyReg
  , .cmpi64 (r 29) .eq (r 27) (r 26)
  , .andi1 (r 30) (r 28) (r 29)
  , .andi64 (r 37) (r 35) (r 23)
  , .cmpi64 (r 38) .eq (r 36) keyReg
  , .cmpi64 (r 39) .eq (r 37) (r 26)
  , .andi1 (r 40) (r 38) (r 39)
  , .shrui64 (r 31) (r 17) (r 22)
  , .andi64 (r 32) (r 31) (r 24)
  , .shrui64 (r 41) (r 35) (r 22)
  , .andi64 (r 42) (r 41) (r 24)
  , .selectI64 (r 43) (r 40) (r 42) (R "c0")
  , .selectI64 dstReg (r 30) (r 32) (r 43)
  ]

/-- Insert into way0 of 2-way `OFF_MANY_MEMO` at precomputed `slotReg = bucket <<< 2`,
    shifting prior way0 into way1 (branchless MRU/LRU in the same cache line). -/
private def manyMemoStoreSlot (eReg idxReg keyReg resReg slotReg : Reg) (tid : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (tid + i)
  [ .constI64 (r 11) OFF_MANY_MEMO
  , .gepI64 (r 12) (R "st") (r 11)
  , .gepI64 (r 13) (r 12) slotReg
  , .gepI64 (r 14) (r 13) (R "c1")
  , .constI64 (r 15) 2
  , .constI64 (r 16) 3
  , .gepI64 (r 33) (r 13) (r 15)
  , .gepI64 (r 34) (r 13) (r 16)
  , .loadI64Ptr (r 17) (r 13)
  , .loadI64Ptr (r 18) (r 14)
  , .constI64 (r 19) 56
  , .constI64 (r 20) 28
  , .shli64 (r 21) idxReg (r 19)
  , .shli64 (r 22) resReg (r 20)
  , .ori64 (r 23) (r 21) (r 22)
  , .ori64 (r 24) (r 23) eReg
  , .storeI64Ptr (r 17) (r 33)
  , .storeI64Ptr (r 18) (r 34)
  , .storeI64Ptr (r 24) (r 13)
  , .storeI64Ptr keyReg (r 14)
  ]

/-- Probe the 16 MB 2-way packed `OFF_MANY_MEMO` table
    (`524,288` buckets x 2 ways x 2 words: `(idx<<<56 | res<<<28 | e, key)`).
    Precondition: `idxReg < 256` and `eReg < 2^28`. -/
private def manyMemoProbe (eReg idxReg keyReg dstReg : Reg) (tid : Nat) : List MLIROp :=
  manyMemoBucketSlot eReg idxReg (.tmp (tid + 58)) tid ++
  manyMemoProbeSlot eReg idxReg keyReg (.tmp (tid + 58)) dstReg tid

/-- Insert into way0 of the 2-way packed `OFF_MANY_MEMO` bucket and shift the
    previous way0 entry into way1 (MRU/LRU). Precondition: `idxReg < 256`,
    `eReg < 2^28`, `resReg < 2^28`. -/
private def manyMemoStore (eReg idxReg keyReg resReg : Reg) (tid : Nat) : List MLIROp :=
  manyMemoBucketSlot eReg idxReg (.tmp (tid + 58)) tid ++
  manyMemoStoreSlot eReg idxReg keyReg resReg (.tmp (tid + 58)) tid

/-- Inline `hasFVar == 0` fast-path before recursing in `tlean_k_abstract_many`. -/
private def inlineChildAbstractMany (ch cut resReg : Reg) (tid : Nat) : List MLIRStmt :=
  let r (i : Nat) := Reg.tmp (tid + i)
  [ .ops
      ([ .cmpi64 (r 0) .ugt (R "f1") (R "c0")
       , .cmpi64 (r 1) .ugt ch (R "c0")
       , .cmpi64 (r 2) .ult ch (R "ecap_a")
       , .andi1 (r 3) (r 1) (r 2)
       , .andi1 (r 4) (r 3) (r 0)
       , .selectI64 (r 5) (r 4) ch (R "c0") ] ++
       stLoadExprWord (r 6) 0 (r 5) (tid + 20) ++
       [ .constI64 (r 7) E_HAS_FVAR_FLAG
       , .andi64 (r 9) (r 6) (r 7)
       , .cmpi64 (r 10) .eq (r 9) (R "c0")
       , .andi1 (r 11) (r 4) (r 10) ])
  , .ifI64 resReg (r 11)
      [] ch
      [ .ops
          [ .constI64 (r 13) E_TAG_MASK
          , .andi64 (r 14) (r 6) (r 13)
          , .cmpi64 (r 15) .eq (r 14) (R "fvarTag_am")
          , .selectI64 (r 16) (r 15) (R "c0") (R "c1")
          , .cmpi64 (r 17) .eq (r 16) (R "c1")
          , .andi1 (r 18) (r 4) (r 17) ]
      , .ifI64 (r 12) (r 18)
          [ .ops [ .callI64 (r 19) "tlean_k_abstract_many_rec"
              [R "st", ch, R "count", cut, R "f1", R "useKey", r 6] ] ]
          (r 19)
          [ .ops [ .callI64 (r 25) "tlean_k_abstract_many" [R "st", ch, R "count", cut, R "f1", R "useKey"] ] ]
          (r 25) ]
      (r 12)
  ]

/-- Specialized fast recursive worker for `tlean_k_abstract_many` when the caller
    (`inlineChildAbstractMany`) has verified `0 < e < E_CAP`, `fuel > 0`, `count > 0`,
    `useKey > 0`, `hasFVar(e_word0) != 0`, and `tag != E_FVAR_TAG`.
    Probes 1-way `OFF_MANY_MEMO` BEFORE loading `OFF_E_A[e]`/`OFF_E_B[e]`. -/
def lowerKernelAbstractManyRec : MLIRFunc :=
  { name := "tlean_k_abstract_many_rec"
    params := [(R "st", .ptr), (R "e", .i64), (R "count", .i64), (R "idx", .i64),
               (R "fuel", .i64), (R "useKey", .i64), (R "e_word0", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .constI64 (R "fvarTag_am") E_FVAR_TAG
          , .constI64 (R "ecap_a") E_CAP
          , .constI64 (R "mmIdxCap") 256
          , .cmpi64 (R "doProbe") .ult (R "idx") (R "mmIdxCap") ]
      , .ifI64 (R "mm_slot") (R "doProbe")
          [ .ops (manyMemoBucketSlot (R "e") (R "idx") (R "mm_s_v") 170) ]
          (R "mm_s_v") [] (R "c0")
      , .ifI64 (R "probeRes") (R "doProbe")
          [ .ops (manyMemoProbeSlot (R "e") (R "idx") (R "useKey") (R "mm_slot") (R "pout") 200) ]
          (R "pout") [] (R "c0")
      , .ops [ .cmpi64 (R "ei_hit") .ugt (R "probeRes") (R "c0") ]
      , .ifI64 (R "res") (R "ei_hit")
          [] (R "probeRes")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1")
               , .constI64 (R "tmask_am") E_TAG_MASK
               , .andi64 (R "tg") (R "e_word0") (R "tmask_am") ] ++
               stLoadArr (R "a") OFF_E_A (R "e") 40 ++
               stLoadArr (R "b") OFF_E_B (R "e") 50 ++
               [ .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
               , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
               , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
               , .ori1 (R "is_bnd") (R "is_lam") (R "is_pi")
               , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
               , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9") ])
          , .ifI64 (R "r_app") (R "is_app")
              (inlineChildAbstractMany (R "a") (R "idx") (R "na") 1000 ++
               inlineChildAbstractMany (R "b") (R "idx") (R "nb") 1050 ++
               [ .ops
                  [ .cmpi64 (R "ae") .eq (R "na") (R "a")
                  , .cmpi64 (R "be") .eq (R "nb") (R "b")
                  , .andi1 (R "same_ab") (R "ae") (R "be") ]
               , .ifI64 (R "napp") (R "same_ab")
                  [] (R "e")
                  [ .ops [ .callI64 (R "napp_a") "tlean_k_rebuild" [R "st", R "c3", R "na", R "nb", R "c0"] ] ]
                  (R "napp_a") ])
              (R "napp")
              [ .ops
                  ([ .addi64 (R "idx1") (R "idx") (R "c1") ] ++
                   stLoadArr (R "c") OFF_E_C (R "e") 60)
              , .ifI64 (R "r_bnd") (R "is_bnd")
                  (inlineChildAbstractMany (R "a") (R "idx") (R "na") 1100 ++
                   inlineChildAbstractMany (R "b") (R "idx1") (R "nb") 1150 ++
                   [ .ops
                      [ .cmpi64 (R "ae") .eq (R "na") (R "a")
                      , .cmpi64 (R "be") .eq (R "nb") (R "b")
                      , .andi1 (R "same_ab") (R "ae") (R "be") ]
                   , .ifI64 (R "nbnd") (R "same_ab")
                      [] (R "e")
                      [ .ops [ .callI64 (R "nbnd_a") "tlean_k_rebuild" [R "st", R "tg", R "na", R "nb", R "c"] ] ]
                      (R "nbnd_a") ])
                  (R "nbnd")
                  [ .ifI64 (R "r_let") (R "is_let")
                      (inlineChildAbstractMany (R "a") (R "idx") (R "na") 1200 ++
                       inlineChildAbstractMany (R "b") (R "idx") (R "nb") 1250 ++
                       inlineChildAbstractMany (R "c") (R "idx1") (R "nc") 1300 ++
                       [ .ops
                          [ .cmpi64 (R "ae") .eq (R "na") (R "a")
                          , .cmpi64 (R "be") .eq (R "nb") (R "b")
                          , .cmpi64 (R "ce") .eq (R "nc") (R "c")
                          , .andi1 (R "same_ab") (R "ae") (R "be")
                          , .andi1 (R "same_abc") (R "same_ab") (R "ce") ]
                       , .ifI64 (R "nlet") (R "same_abc")
                          [] (R "e")
                          [ .ops [ .callI64 (R "nlet_a") "tlean_k_rebuild" [R "st", R "c6", R "na", R "nb", R "nc"] ] ]
                          (R "nlet_a") ])
                      (R "nlet")
                      [ .ifI64 (R "r_proj") (R "is_proj")
                          (inlineChildAbstractMany (R "c") (R "idx") (R "nc") 1350 ++
                           [ .ops [ .cmpi64 (R "ce") .eq (R "nc") (R "c") ]
                           , .ifI64 (R "nprj") (R "ce")
                              [] (R "e")
                              [ .ops [ .callI64 (R "nprj_a") "tlean_k_rebuild" [R "st", R "c9", R "a", R "b", R "nc"] ] ]
                              (R "nprj_a") ])
                          (R "nprj") [] (R "e") ]
                      (R "r_proj") ]
                  (R "r_let") ]
              (R "r_bnd")
          , .ifI64 (R "icache_miss") (R "doProbe")
              [ .ops
                  (stLoadConst (R "ei_kerr") K_ERR 260 ++
                   [ .cmpi64 (R "icomp_ok") .ugt (R "r_app") (R "c0")
                   , .cmpi64 (R "icomp_inb") .ult (R "r_app") (R "ecap_a")
                   , .cmpi64 (R "ike_0") .eq (R "ei_kerr") (R "c0")
                   , .andi1 (R "ido_st0") (R "icomp_ok") (R "icomp_inb")
                   , .andi1 (R "ido_st") (R "ido_st0") (R "ike_0") ])
              , .ifI64 (R "icache_st") (R "ido_st")
                  [ .ops (manyMemoStoreSlot (R "e") (R "idx") (R "useKey") (R "r_app") (R "mm_slot") 270) ]
                  (R "r_app") [] (R "r_app") ]
              (R "icache_st") [] (R "r_app") ]
          (R "icache_miss")
      ]
    retVal := R "res"
  }

/-- Batch-abstract `count` closed free variables stored in `OFF_WORK_A[0 .. count-1]`
    (where `OFF_WORK_A[count - 1]` maps to `bvar idx`) in `e`; O(1) skip when `hasFVar(e) == 0`.
    Uses dedicated 256 KB L2-resident `OFF_MANY_MEMO` and skips table probe/store at root (`mkey == 0`). -/
def lowerKernelAbstractMany : MLIRFunc :=
  { name := "tlean_k_abstract_many"
    params := [(R "st", .ptr), (R "e", .i64), (R "count", .i64), (R "idx", .i64), (R "fuel", .i64), (R "mkey", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .constI64 (R "fvarTag_am") E_FVAR_TAG
          , .constI64 (R "amTermD") streamTermDepth
          , .constI64 (R "amScopeD") streamScopeDepth
          , .cmpi64 (R "am_r0") .eq (R "mkey") (R "c0")
          , .cmpi64 (R "am_td") .eq (R "fuel") (R "amTermD")
          , .andi1 (R "am_lift_f") (R "am_r0") (R "am_td")
          , .selectI64 (R "effFuel") (R "am_lift_f") (R "amScopeD") (R "fuel")
          , .cmpi64 (R "has_f") .ugt (R "effFuel") (R "c0")
          , .cmpi64 (R "ez") .ugt (R "e") (R "c0")
          , .cmpi64 (R "cz") .ugt (R "count") (R "c0")
          , .constI64 (R "ecap_a") E_CAP
          , .cmpi64 (R "e_inb") .ult (R "e") (R "ecap_a")
          , .andi1 (R "go0") (R "has_f") (R "ez")
          , .andi1 (R "go1") (R "go0") (R "cz")
          , .andi1 (R "go") (R "go1") (R "e_inb") ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              (stLoadExprWord (R "e_word0") 0 (R "e") 20 ++
               [ .constI64 (R "fvShift_am") (E_DEF_SHIFT + 2)
               , .shrui64 (R "fvBits_am") (R "e_word0") (R "fvShift_am")
               , .andi64 (R "hasFv") (R "fvBits_am") (R "c1")
               , .cmpi64 (R "no_fv") .eq (R "hasFv") (R "c0") ])
          , .ifI64 (R "r_skip") (R "no_fv")
              [] (R "e")
              [ .ops
                  [ .constI64 (R "tmask_am") E_TAG_MASK
                  , .andi64 (R "tg") (R "e_word0") (R "tmask_am")
                  , .cmpi64 (R "is_fvar") .eq (R "tg") (R "fvarTag_am") ]
              , .ifI64 (R "r_fvar") (R "is_fvar")
                  [ .whileStmts "abs_scan" [R "c0", R "c0"]
                      [R "si", R "hit_bv"]
                      [ .cmpi64 (R "s_lt") .ult (R "si") (R "count")
                      , .cmpi64 (R "s_nh") .eq (R "hit_bv") (R "c0")
                      , .andi1 (R "s_go") (R "s_lt") (R "s_nh") ]
                      (R "s_go")
                      [R "bsi", R "bhit"]
                      [ .ops
                          (stLoadArr (R "sfv") OFF_WORK_A (R "bsi") 2500 ++
                           [ .cmpi64 (R "seq") .eq (R "e") (R "sfv")
                           , .subi64 (R "cm1_s") (R "count") (R "c1")
                           , .subi64 (R "rel_s") (R "cm1_s") (R "bsi")
                           , .addi64 (R "bvi_s") (R "idx") (R "rel_s")
                           , .addi64 (R "bvi_p1") (R "bvi_s") (R "c1")
                           , .selectI64 (R "nhit") (R "seq") (R "bvi_p1") (R "bhit")
                           , .addi64 (R "bsi1") (R "bsi") (R "c1") ]) ]
                      [R "bsi1", R "nhit"]
                  , .ops [ .cmpi64 (R "did_hit") .ugt (.proj "abs_scan" 1) (R "c0") ]
                  , .ifI64 (R "r_bv_hit") (R "did_hit")
                      [ .ops
                          [ .subi64 (R "bvi_f") (.proj "abs_scan" 1) (R "c1")
                          , .callI64 (R "bv") "tlean_k_rebuild" [R "st", R "c0", R "bvi_f", R "c0", R "c0"] ] ]
                      (R "bv") [] (R "e")
                  ] (R "r_bv_hit")
                  [ .ops [ .cmpi64 (R "mk_z") .eq (R "mkey") (R "c0") ]
                  , .ifI64 (R "useKey") (R "mk_z")
                      [ .ops
                          (stLoadConst (R "mid") K_MANY_ID 190 ++
                           [ .addi64 (R "mid1") (R "mid") (R "c1")
                           , .constI64 (R "absManyTag") 6917529027641081856
                           , .addi64 (R "nmk") (R "absManyTag") (R "mid1") ] ++
                           stStoreConst K_MANY_ID (R "mid1") 195) ]
                      (R "nmk") [] (R "mkey")
                  , .ops
                      [ .constI64 (R "mmIdxCap") 256
                      , .cmpi64 (R "mmIdxOk") .ult (R "idx") (R "mmIdxCap")
                      , .cmpi64 (R "mk_nz") .ugt (R "mkey") (R "c0")
                      , .andi1 (R "doProbe") (R "mk_nz") (R "mmIdxOk") ]
                  , .ifI64 (R "probeRes") (R "doProbe")
                      [ .ops (manyMemoProbe (R "e") (R "idx") (R "useKey") (R "pout") 200) ]
                      (R "pout") [] (R "c0")
                  , .ops [ .cmpi64 (R "ei_hit") .ugt (R "probeRes") (R "c0") ]
                  , .ifI64 (R "icache") (R "ei_hit")
                      [] (R "probeRes")
                      [ .ops
                          ([ .subi64 (R "f1") (R "effFuel") (R "c1")
                           , .addi64 (R "idx1") (R "idx") (R "c1") ] ++
                           stLoadArr (R "a") OFF_E_A (R "e") 40 ++
                           stLoadArr (R "b") OFF_E_B (R "e") 50 ++
                           [ .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
                           , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
                           , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
                           , .ori1 (R "is_bnd") (R "is_lam") (R "is_pi")
                           , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
                           , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9") ])
                      , .ifI64 (R "r_app") (R "is_app")
                          (inlineChildAbstractMany (R "a") (R "idx") (R "na") 1000 ++
                           inlineChildAbstractMany (R "b") (R "idx") (R "nb") 1050 ++
                           [ .ops
                              [ .cmpi64 (R "ae") .eq (R "na") (R "a")
                              , .cmpi64 (R "be") .eq (R "nb") (R "b")
                              , .andi1 (R "same_ab") (R "ae") (R "be") ]
                           , .ifI64 (R "napp") (R "same_ab")
                              [] (R "e")
                              [ .ops [ .callI64 (R "napp_a") "tlean_k_rebuild" [R "st", R "c3", R "na", R "nb", R "c0"] ] ]
                              (R "napp_a") ])
                          (R "napp")
                          [ .ops (stLoadArr (R "c") OFF_E_C (R "e") 60)
                          , .ifI64 (R "r_bnd") (R "is_bnd")
                              (inlineChildAbstractMany (R "a") (R "idx") (R "na") 1100 ++
                               inlineChildAbstractMany (R "b") (R "idx1") (R "nb") 1150 ++
                               [ .ops
                                  [ .cmpi64 (R "ae") .eq (R "na") (R "a")
                                  , .cmpi64 (R "be") .eq (R "nb") (R "b")
                                  , .andi1 (R "same_ab") (R "ae") (R "be") ]
                               , .ifI64 (R "nbnd") (R "same_ab")
                                  [] (R "e")
                                  [ .ops [ .callI64 (R "nbnd_a") "tlean_k_rebuild" [R "st", R "tg", R "na", R "nb", R "c"] ] ]
                                  (R "nbnd_a") ])
                              (R "nbnd")
                              [ .ifI64 (R "r_let") (R "is_let")
                                  (inlineChildAbstractMany (R "a") (R "idx") (R "na") 1200 ++
                                   inlineChildAbstractMany (R "b") (R "idx") (R "nb") 1250 ++
                                   inlineChildAbstractMany (R "c") (R "idx1") (R "nc") 1300 ++
                                   [ .ops
                                      [ .cmpi64 (R "ae") .eq (R "na") (R "a")
                                      , .cmpi64 (R "be") .eq (R "nb") (R "b")
                                      , .cmpi64 (R "ce") .eq (R "nc") (R "c")
                                      , .andi1 (R "same_ab") (R "ae") (R "be")
                                      , .andi1 (R "same_abc") (R "same_ab") (R "ce") ]
                                   , .ifI64 (R "nlet") (R "same_abc")
                                      [] (R "e")
                                      [ .ops [ .callI64 (R "nlet_a") "tlean_k_rebuild" [R "st", R "c6", R "na", R "nb", R "nc"] ] ]
                                      (R "nlet_a") ])
                                  (R "nlet")
                                  [ .ifI64 (R "r_proj") (R "is_proj")
                                      (inlineChildAbstractMany (R "c") (R "idx") (R "nc") 1350 ++
                                       [ .ops [ .cmpi64 (R "ce") .eq (R "nc") (R "c") ]
                                       , .ifI64 (R "nprj") (R "ce")
                                          [] (R "e")
                                          [ .ops [ .callI64 (R "nprj_a") "tlean_k_rebuild" [R "st", R "c9", R "a", R "b", R "nc"] ] ]
                                          (R "nprj_a") ])
                                      (R "nprj")
                                      [] (R "e")
                                  ] (R "r_proj")
                              ] (R "r_let")
                          ] (R "r_bnd")
                      , .ifI64 (R "icache_miss") (R "doProbe")
                          [ .ops
                              (stLoadConst (R "ei_kerr") K_ERR 260 ++
                               [ .constI64 (R "mmECap") E_CAP
                               , .cmpi64 (R "icomp_ok") .ugt (R "r_app") (R "c0")
                               , .cmpi64 (R "icomp_inb") .ult (R "r_app") (R "mmECap")
                               , .cmpi64 (R "ike_0") .eq (R "ei_kerr") (R "c0")
                               , .andi1 (R "ido_st0") (R "icomp_ok") (R "icomp_inb")
                               , .andi1 (R "ido_st") (R "ido_st0") (R "ike_0") ])
                          , .ifI64 (R "icache_st") (R "ido_st")
                              [ .ops (manyMemoStore (R "e") (R "idx") (R "useKey") (R "r_app") 270) ]
                              (R "r_app") [] (R "r_app")
                          ]
                          (R "icache_st") [] (R "r_app")
                      ] (R "icache_miss")
                  ] (R "icache")
              ] (R "r_fvar")
          ] (R "r_skip")
          [] (R "e")
      ]
    retVal := R "res"
  }

/-- Compute length of a pool list. -/
def lowerKernelPoolLen : MLIRFunc :=
  { name := "tlean_k_pool_len"
    params := [(R "st", .ptr), (R "pool", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "pcap") P_CAP ]
      , .whileI64 "pl" [R "pool", R "c0"]
          [R "cp", R "clen"]
          [ .cmpi64 (R "gt0") .ugt (R "cp") (R "c0")
          , .cmpi64 (R "ltcap") .ult (R "cp") (R "pcap")
          , .andi1 (R "go") (R "gt0") (R "ltcap")
          ]
          (R "go")
          [R "bp", R "blen"]
          (stLoadArr (R "nxt") OFF_P_NEXT (R "bp") 10 ++
           [ .addi64 (R "blen1") (R "blen") (R "c1") ])
          [R "nxt", R "blen1"]
      ]
    retVal := .proj "pl" 1
  }

/-- Return `idx`-th element of a pool list, or `0` if out of bounds. -/
def lowerKernelPoolNth : MLIRFunc :=
  { name := "tlean_k_pool_nth"
    params := [(R "st", .ptr), (R "pool", .i64), (R "idx", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "pcap") P_CAP ]
      , .whileI64 "pn" [R "pool", R "idx", R "c0"]
          [R "cp", R "ci", R "cfound"]
          [ .cmpi64 (R "gt0") .ugt (R "cp") (R "c0")
          , .cmpi64 (R "ltcap") .ult (R "cp") (R "pcap")
          , .cmpi64 (R "nf") .eq (R "cfound") (R "c0")
          , .andi1 (R "go1") (R "gt0") (R "ltcap")
          , .andi1 (R "go") (R "go1") (R "nf")
          ]
          (R "go")
          [R "bp", R "bi", R "bfound"]
          (stLoadArr (R "val") OFF_P_VAL (R "bp") 10 ++
           stLoadArr (R "nxt") OFF_P_NEXT (R "bp") 20 ++
           [ .cmpi64 (R "is0") .eq (R "bi") (R "c0")
           , .selectI64 (R "out_f") (R "is0") (R "c1") (R "c0")
           , .selectI64 (R "out_p") (R "is0") (R "val") (R "nxt")
           , .subi64 (R "bi1") (R "bi") (R "c1")
           , .selectI64 (R "out_i") (R "is0") (R "c0") (R "bi1")
           ])
          [R "out_p", R "out_i", R "out_f"]
      , .ops
          [ .cmpi64 (R "ok") .eq (.proj "pn" 2) (R "c1")
          , .selectI64 (R "res") (R "ok") (.proj "pn" 0) (R "c0")
          ]
      ]
    retVal := R "res"
  }

/-- Check if universe level `u` is semantically zero (`zero` or `imax(_, zero)` or `max(zero, zero)`). -/
def lowerKernelUIsZero : MLIRFunc :=
  { name := "tlean_k_u_is_zero"
    params := [(R "st", .ptr), (R "u", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .cmpi64 (R "has_f") .ugt (R "fuel") (R "c0")
          ]
      , .ifI64 (R "res") (R "has_f")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1")
               , .cmpi64 (R "is0") .eq (R "u") (R "c0")
               ] ++
               stLoadArr (R "utg") OFF_U_TAG (R "u") 10 ++
               stLoadArr (R "ua") OFF_U_A (R "u") 20 ++
               stLoadArr (R "ub") OFF_U_B (R "u") 30 ++
               [ .cmpi64 (R "tg0") .eq (R "utg") (R "c0")
               , .ori1 (R "z0") (R "is0") (R "tg0")
               , .cmpi64 (R "tg2") .eq (R "utg") (R "c2")
               , .cmpi64 (R "tg3") .eq (R "utg") (R "c3")
               ])
          , .ifI64 (R "z_non0") (R "z0")
              []
              (R "c1")
              [ .ifI64 (R "z_max") (R "tg2")
                  [ .ops
                      [ .callI64 (R "za") "tlean_k_u_is_zero" [R "st", R "ua", R "f1"]
                      , .callI64 (R "zb") "tlean_k_u_is_zero" [R "st", R "ub", R "f1"]
                      , .cmpi64 (R "za1") .eq (R "za") (R "c1")
                      , .cmpi64 (R "zb1") .eq (R "zb") (R "c1")
                      , .andi1 (R "zab") (R "za1") (R "zb1")
                      , .selectI64 (R "zmax_v") (R "zab") (R "c1") (R "c0")
                      ]
                  ]
                  (R "zmax_v")
                  [ .ifI64 (R "z_imax") (R "tg3")
                      [ .ops [ .callI64 (R "zib") "tlean_k_u_is_zero" [R "st", R "ub", R "f1"] ] ]
                      (R "zib")
                      []
                      (R "c0")
                  ]
                  (R "z_imax")
              ]
              (R "z_max")
          ]
          (R "z_non0")
          []
          (R "c0")
      ]
    retVal := R "res"
  }

/-- Substitute universe parameter `u` using `(uparams, lvls)` pools (`fuel` bounded).
    Skips in O(1) when `OFF_U_DEF[u]` bit 1 (`uHasParam`) is 0, and skips
    `tlean_k_rebuild_level` whenever children are unchanged. -/
def lowerKernelUSubst : MLIRFunc :=
  { name := "tlean_k_u_subst"
    params := [(R "st", .ptr), (R "u", .i64), (R "uparams", .i64), (R "lvls", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "ucap") U_CAP
           , .cmpi64 (R "has_f") .ugt (R "fuel") (R "c0")
           , .cmpi64 (R "nz_u") .ugt (R "u") (R "c0")
           , .cmpi64 (R "in_u") .ult (R "u") (R "ucap")
           , .andi1 (R "go0") (R "has_f") (R "nz_u")
           , .andi1 (R "go1") (R "go0") (R "in_u")
           , .selectI64 (R "u_sl") (R "go1") (R "u") (R "c0") ] ++
           stLoadArr (R "u_def") OFF_U_DEF (R "u_sl") 5 ++
           [ .andi64 (R "u_hp") (R "u_def") (R "c2")
           , .cmpi64 (R "has_up") .ugt (R "u_hp") (R "c0")
           , .andi1 (R "go") (R "go1") (R "has_up") ])
      , .ifI64 (R "res") (R "go")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1") ] ++
               stLoadArr (R "utg") OFF_U_TAG (R "u") 10 ++
               stLoadArr (R "ua") OFF_U_A (R "u") 20 ++
               [ .cmpi64 (R "is_param") .eq (R "utg") (R "c4") ])
          , .ifI64 (R "r_p") (R "is_param")
              [ .ops
                  [ .cmpi64 (R "up0_pos") .ugt (R "uparams") (R "c0")
                  , .cmpi64 (R "lp0_pos") .ugt (R "lvls") (R "c0")
                  , .andi1 (R "has_pair0") (R "up0_pos") (R "lp0_pos") ]
              , .ifI64 (R "rp_res") (R "has_pair0")
                  [ .ops
                      (stLoadArr (R "pnm0") OFF_P_VAL (R "uparams") 400 ++
                       [ .cmpi64 (R "hit0") .eq (R "pnm0") (R "ua") ])
                  , .ifI64 (R "rp_hit0") (R "hit0")
                      [ .ops (stLoadArr (R "lval0") OFF_P_VAL (R "lvls") 410) ]
                      (R "lval0")
                      [ .ops
                          (stLoadArr (R "pnxt0") OFF_P_NEXT (R "uparams") 420 ++
                           [ .cmpi64 (R "has_more") .ugt (R "pnxt0") (R "c0") ])
                      , .ifI64 (R "rp_more") (R "has_more")
                          [ .ops (stLoadArr (R "lnxt0") OFF_P_NEXT (R "lvls") 430)
                          , .whileI64 "lp" [R "pnxt0", R "lnxt0", R "u", R "c0"]
                              [R "up", R "lp_v", R "out", R "done"]
                              [ .cmpi64 (R "up_pos") .ugt (R "up") (R "c0")
                              , .cmpi64 (R "lp_pos") .ugt (R "lp_v") (R "c0")
                              , .cmpi64 (R "ndone") .eq (R "done") (R "c0")
                              , .andi1 (R "lgo1") (R "up_pos") (R "lp_pos")
                              , .andi1 (R "lgo") (R "lgo1") (R "ndone")
                              ]
                              (R "lgo")
                              [R "bup", R "blp", R "bout", R "bdone"]
                              (stLoadArr (R "pnm") OFF_P_VAL (R "bup") 40 ++
                               stLoadArr (R "pnxt") OFF_P_NEXT (R "bup") 50 ++
                               stLoadArr (R "lval") OFF_P_VAL (R "blp") 60 ++
                               stLoadArr (R "lnxt") OFF_P_NEXT (R "blp") 70 ++
                               [ .cmpi64 (R "hit") .eq (R "pnm") (R "ua")
                               , .selectI64 (R "nout") (R "hit") (R "lval") (R "bout")
                               , .selectI64 (R "ndone_v") (R "hit") (R "c1") (R "c0")
                               ])
                              [R "pnxt", R "lnxt", R "nout", R "ndone_v"]
                          ]
                          (.proj "lp" 2)
                          []
                          (R "u")
                      ]
                      (R "rp_more")
                  ]
                  (R "rp_hit0")
                  []
                  (R "u")
              ]
              (R "rp_res")
              [ .ops [ .cmpi64 (R "is_succ") .eq (R "utg") (R "c1") ]
              , .ifI64 (R "r_s") (R "is_succ")
                  [ .ops
                      [ .callI64 (R "sa") "tlean_k_u_subst" [R "st", R "ua", R "uparams", R "lvls", R "f1"]
                      , .cmpi64 (R "sa_eq") .eq (R "sa") (R "ua") ]
                  , .ifI64 (R "rs") (R "sa_eq") [] (R "u")
                      [ .ops [ .callI64 (R "rs_new") "tlean_k_rebuild_level" [R "st", R "c1", R "sa", R "c0"] ] ]
                      (R "rs_new")
                  ]
                  (R "rs")
                  [ .ops
                      (stLoadArr (R "ub") OFF_U_B (R "u") 30 ++
                       [ .cmpi64 (R "is_max") .eq (R "utg") (R "c2")
                       , .cmpi64 (R "is_imax") .eq (R "utg") (R "c3") ])
                  , .ifI64 (R "r_m") (R "is_max")
                      [ .ops
                          [ .callI64 (R "ma") "tlean_k_u_subst" [R "st", R "ua", R "uparams", R "lvls", R "f1"]
                          , .callI64 (R "mb") "tlean_k_u_subst" [R "st", R "ub", R "uparams", R "lvls", R "f1"]
                          , .cmpi64 (R "ma_eq") .eq (R "ma") (R "ua")
                          , .cmpi64 (R "mb_eq") .eq (R "mb") (R "ub")
                          , .andi1 (R "m_eq") (R "ma_eq") (R "mb_eq") ]
                      , .ifI64 (R "rm") (R "m_eq") [] (R "u")
                          [ .ops [ .callI64 (R "rm_new") "tlean_k_rebuild_level" [R "st", R "c2", R "ma", R "mb"] ] ]
                          (R "rm_new")
                      ]
                      (R "rm")
                      [ .ifI64 (R "r_im") (R "is_imax")
                          [ .ops
                              [ .callI64 (R "ima") "tlean_k_u_subst" [R "st", R "ua", R "uparams", R "lvls", R "f1"]
                              , .callI64 (R "imb") "tlean_k_u_subst" [R "st", R "ub", R "uparams", R "lvls", R "f1"]
                              , .cmpi64 (R "ima_eq") .eq (R "ima") (R "ua")
                              , .cmpi64 (R "imb_eq") .eq (R "imb") (R "ub")
                              , .andi1 (R "im_eq") (R "ima_eq") (R "imb_eq") ]
                          , .ifI64 (R "rim") (R "im_eq") [] (R "u")
                              [ .ops [ .callI64 (R "rim_new") "tlean_k_rebuild_level" [R "st", R "c3", R "ima", R "imb"] ] ]
                              (R "rim_new")
                          ]
                          (R "rim")
                          []
                          (R "u")
                      ]
                      (R "r_im")
                  ]
                  (R "r_m")
              ]
              (R "r_s")
          ]
          (R "r_p")
          []
          (R "u")
      ]
    retVal := R "res"
  }

/-- A successful `Level.covers` witness implies a valuation bound. Failure
    to find a witness leaves both summands in the normal form. -/
def lowerKernelUCovers : MLIRFunc :=
  { name := "tlean_k_u_covers"
    params := [(R "st", .ptr), (R "upper", .i64), (R "x", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
          , .cmpi64 (R "zero") .eq (R "x") (R "c0")
          , .cmpi64 (R "same") .eq (R "x") (R "upper")
          , .ori1 (R "trivial") (R "zero") (R "same")
          , .cmpi64 (R "more") .ugt (R "fuel") (R "c0") ]
      , .ifI64 (R "res") (R "trivial") [] (R "c1")
          [ .ifI64 (R "attempt") (R "more")
              [ .ops
                  ([ .subi64 (R "f1") (R "fuel") (R "c1")
                   , .callI64 (R "eq") "tlean_k_u_eq_rec" [R "st", R "upper", R "x", R "fuel"]
                   , .cmpi64 (R "yes") .eq (R "eq") (R "c1") ] ++
                   stLoadArr (R "tag") OFF_U_TAG (R "upper") 10 ++
                   stLoadArr (R "a") OFF_U_A (R "upper") 20 ++
                   stLoadArr (R "b") OFF_U_B (R "upper") 30 ++
                   [ .cmpi64 (R "succ") .eq (R "tag") (R "c1")
                   , .cmpi64 (R "max") .eq (R "tag") (R "c2")
                   , .ori1 (R "step") (R "succ") (R "max") ])
              , .ifI64 (R "answer") (R "yes") [] (R "c1")
                  [ .ifI64 (R "nested") (R "step")
                      [ .ops
                          (stLoadArr (R "xtag") OFF_U_TAG (R "x") 40 ++
                           stLoadArr (R "xa") OFF_U_A (R "x") 50 ++
                           [ .cmpi64 (R "xs") .eq (R "xtag") (R "c1")
                           , .andi1 (R "cancel") (R "succ") (R "xs")
                           , .selectI64 (R "lower") (R "cancel") (R "xa") (R "x")
                           , .callI64 (R "left") "tlean_k_u_covers" [R "st", R "a", R "lower", R "f1"]
                           , .cmpi64 (R "miss") .eq (R "left") (R "c0")
                           , .andi1 (R "checkB") (R "max") (R "miss") ])
                      , .ifI64 (R "side") (R "checkB")
                          [ .ops [ .callI64 (R "right") "tlean_k_u_covers"
                              [R "st", R "b", R "x", R "f1"] ] ]
                          (R "right") [] (R "left") ]
                      (R "side") [] (R "c0") ]
                  (R "nested") ]
              (R "answer") [] (R "c0") ]
          (R "attempt") ]
    retVal := R "res"
  }

/-- Normalize universe level `u` (`imax(_, 0)=0`, `max(0, x)=x`, `max(x, 0)=x`, `max(x, x)=x`, `imax(x, succ y)=max(x, succ y)`). -/
def lowerKernelUNorm : MLIRFunc :=
  { name := "tlean_k_u_norm"
    params := [(R "st", .ptr), (R "u", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .cmpi64 (R "has_f") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "nz_u") .ugt (R "u") (R "c0")
          , .andi1 (R "go") (R "has_f") (R "nz_u")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1") ] ++
               stLoadArr (R "utg") OFF_U_TAG (R "u") 10 ++
               stLoadArr (R "ua") OFF_U_A (R "u") 20 ++
               stLoadArr (R "ub") OFF_U_B (R "u") 30 ++
               [ .cmpi64 (R "is_succ") .eq (R "utg") (R "c1")
               , .cmpi64 (R "is_max") .eq (R "utg") (R "c2")
               , .cmpi64 (R "is_imax") .eq (R "utg") (R "c3")
               ])
          , .ifI64 (R "r_s") (R "is_succ")
              [ .ops
                  [ .callI64 (R "na") "tlean_k_u_norm" [R "st", R "ua", R "f1"]
                  , .callI64 (R "rs") "tlean_k_u_push" [R "st", R "na", R "f1"]
                  ]
              ]
              (R "rs")
              [ .ifI64 (R "r_m") (R "is_max")
                  [ .ops
                      [ .callI64 (R "ma") "tlean_k_u_norm" [R "st", R "ua", R "f1"]
                      , .callI64 (R "mb") "tlean_k_u_norm" [R "st", R "ub", R "f1"]
                      , .callI64 (R "ba") "tlean_k_u_covers" [R "st", R "mb", R "ma", R "f1"]
                      , .callI64 (R "ab") "tlean_k_u_covers" [R "st", R "ma", R "mb", R "f1"]
                      , .cmpi64 (R "ret_mb") .eq (R "ba") (R "c1")
                      , .cmpi64 (R "ret_ma") .eq (R "ab") (R "c1")
                      ]
                  , .ifI64 (R "rm") (R "ret_mb")
                      []
                      (R "mb")
                      [ .ifI64 (R "rm2") (R "ret_ma")
                          []
                          (R "ma")
                          [ .ops [ .callI64 (R "rmk") "tlean_k_rebuild_level" [R "st", R "c2", R "ma", R "mb"] ] ]
                          (R "rmk")
                      ]
                      (R "rm2")
                  ]
                  (R "rm")
                  [ .ifI64 (R "r_im") (R "is_imax")
                      [ .ops
                          [ .callI64 (R "imb") "tlean_k_u_norm" [R "st", R "ub", R "f1"]
                          , .cmpi64 (R "imb0") .eq (R "imb") (R "c0")
                          ]
                      , .ifI64 (R "rim") (R "imb0")
                          []
                          (R "imb")
                          [ .ops
                              ([ .callI64 (R "ima") "tlean_k_u_norm" [R "st", R "ua", R "f1"]
                               , .callI64 (R "cover") "tlean_k_u_covers" [R "st", R "imb", R "ima", R "f1"] ] ++
                               stLoadArr (R "imaTag") OFF_U_TAG (R "ima") 90 ++
                               stLoadArr (R "imaValue") OFF_U_A (R "ima") 100 ++
                               [ .cmpi64 (R "isCovered") .eq (R "cover") (R "c1")
                               , .cmpi64 (R "lhsSucc") .eq (R "imaTag") (R "c1")
                               , .cmpi64 (R "lhsZero") .eq (R "imaValue") (R "c0")
                               , .andi1 (R "lhsOne") (R "lhsSucc") (R "lhsZero")
                               , .ori1 (R "covered") (R "isCovered") (R "lhsOne") ])
                          , .ifI64 (R "rim2") (R "covered")
                              []
                              (R "imb")
                              [ .ops
                                  [ .callI64 (R "oneU") "tlean_k_rebuild_level" [R "st", R "c1", R "c0", R "c0"]
                                  , .callI64 (R "geOne") "tlean_k_u_covers" [R "st", R "imb", R "oneU", R "f1"]
                                  , .cmpi64 (R "b_positive") .eq (R "geOne") (R "c1") ]
                              , .ifI64 (R "rim3") (R "b_positive")
                                  [ .ops
                                      [ .callI64 (R "tmp_max") "tlean_k_rebuild_level" [R "st", R "c2", R "ima", R "imb"]
                                      , .callI64 (R "rim_norm") "tlean_k_u_norm" [R "st", R "tmp_max", R "f1"]
                                      ]
                                  ]
                                  (R "rim_norm")
                                  [ .ops [ .callI64 (R "rimk2") "tlean_k_rebuild_level" [R "st", R "c3", R "ima", R "imb"] ] ]
                                  (R "rimk2")
                              ]
                              (R "rim3")
                          ]
                          (R "rim2")
                      ]
                      (R "rim")
                      []
                      (R "u")
                  ]
                  (R "r_im")
              ]
              (R "r_m")
          ]
          (R "r_s")
          []
          (R "u")
      ]
    retVal := R "res"
  }

/-- Structural + commutative-`max` equality on normalized universe levels. -/
def lowerKernelUEqRec : MLIRFunc :=
  { name := "tlean_k_u_eq_rec"
    params := [(R "st", .ptr), (R "u1", .i64), (R "u2", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .cmpi64 (R "same") .eq (R "u1") (R "u2")
          ]
      , .ifI64 (R "res") (R "same")
          []
          (R "c1")
          [ .ops [ .cmpi64 (R "has_f") .ugt (R "fuel") (R "c0") ]
          , .ifI64 (R "r2") (R "has_f")
              [ .ops
                  ([ .subi64 (R "f1") (R "fuel") (R "c1") ] ++
                   stLoadArr (R "t1") OFF_U_TAG (R "u1") 10 ++
                   stLoadArr (R "a1") OFF_U_A (R "u1") 20 ++
                   stLoadArr (R "b1") OFF_U_B (R "u1") 30 ++
                   stLoadArr (R "t2") OFF_U_TAG (R "u2") 40 ++
                   stLoadArr (R "a2") OFF_U_A (R "u2") 50 ++
                   stLoadArr (R "b2") OFF_U_B (R "u2") 60 ++
                   [ .cmpi64 (R "teq") .eq (R "t1") (R "t2") ])
              , .ifI64 (R "r3") (R "teq")
                  [ .ops
                      [ .cmpi64 (R "is0") .eq (R "t1") (R "c0")
                      , .cmpi64 (R "is1") .eq (R "t1") (R "c1")
                      , .cmpi64 (R "is2") .eq (R "t1") (R "c2")
                      , .cmpi64 (R "is3") .eq (R "t1") (R "c3")
                      , .cmpi64 (R "aeq") .eq (R "a1") (R "a2")
                      ]
                  , .ifI64 (R "r4") (R "is0")
                      []
                      (R "c1")
                      [ .ifI64 (R "r5") (R "is1")
                          [ .ops [ .callI64 (R "rs") "tlean_k_u_eq_rec" [R "st", R "a1", R "a2", R "f1"] ] ]
                          (R "rs")
                          [ .ifI64 (R "r6") (R "is2")
                              [ .ops
                                  [ .callI64 (R "eq_aa") "tlean_k_u_eq_rec" [R "st", R "a1", R "a2", R "f1"]
                                  , .callI64 (R "eq_bb") "tlean_k_u_eq_rec" [R "st", R "b1", R "b2", R "f1"]
                                  , .andi64 (R "eq_dir") (R "eq_aa") (R "eq_bb")
                                  , .callI64 (R "eq_ab") "tlean_k_u_eq_rec" [R "st", R "a1", R "b2", R "f1"]
                                  , .callI64 (R "eq_ba") "tlean_k_u_eq_rec" [R "st", R "b1", R "a2", R "f1"]
                                  , .andi64 (R "eq_swap") (R "eq_ab") (R "eq_ba")
                                  , .cmpi64 (R "d1") .eq (R "eq_dir") (R "c1")
                                  , .cmpi64 (R "s1") .eq (R "eq_swap") (R "c1")
                                  , .ori1 (R "both") (R "d1") (R "s1")
                                  , .selectI64 (R "rm") (R "both") (R "c1") (R "c0")
                                  ]
                              ]
                              (R "rm")
                              [ .ifI64 (R "r7") (R "is3")
                                  [ .ops
                                      [ .callI64 (R "ieq_a") "tlean_k_u_eq_rec" [R "st", R "a1", R "a2", R "f1"]
                                      , .callI64 (R "ieq_b") "tlean_k_u_eq_rec" [R "st", R "b1", R "b2", R "f1"]
                                      , .andi64 (R "rim") (R "ieq_a") (R "ieq_b")
                                      ]
                                  ]
                                  (R "rim")
                                  [ .ops [ .selectI64 (R "rp") (R "aeq") (R "c1") (R "c0") ] ]
                                  (R "rp")
                              ]
                              (R "r7")
                          ]
                          (R "r6")
                      ]
                      (R "r5")
                  ]
                  (R "r4")
                  []
                  (R "c0")
              ]
              (R "r3")
              []
              (R "c0")
          ]
          (R "r2")
      ]
    retVal := R "res"
  }

/-- Lower Level.boundedBy. A maximum on the left requires both bounds.
    The recursive cases consume fuel, and exhaustion cannot establish a bound. -/
def lowerKernelUBoundedBy : MLIRFunc :=
  { name := "tlean_k_u_bounded_by"
    params := [(R "st", .ptr), (R "x", .i64), (R "upper", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
          , .cmpi64 (R "more") .ugt (R "fuel") (R "c0") ]
      , .ifI64 (R "answer") (R "more")
          [ .ops
              ([ .subi64 (R "f") (R "fuel") (R "c1") ] ++
               stLoadArr (R "tag") OFF_U_TAG (R "x") 10 ++
               stLoadArr (R "a") OFF_U_A (R "x") 20 ++
               [ .cmpi64 (R "max") .eq (R "tag") (R "c2") ])
          , .ifI64 (R "step") (R "max")
              [ .ops
                  [ .callI64 (R "left") "tlean_k_u_bounded_by" [R "st", R "a", R "upper", R "f"]
                  , .cmpi64 (R "ok") .eq (R "left") (R "c1") ]
              , .ifI64 (R "both") (R "ok")
                  [ .ops
                      (stLoadArr (R "b") OFF_U_B (R "x") 30 ++
                       [ .callI64 (R "right") "tlean_k_u_bounded_by" [R "st", R "b", R "upper", R "f"] ]) ]
                  (R "right") [] (R "c0") ]
              (R "both")
              [ .ops
                  (stLoadArr (R "tag2") OFF_U_TAG (R "upper") 40 ++
                   [ .cmpi64 (R "sa") .eq (R "tag") (R "c1")
                   , .cmpi64 (R "sb") .eq (R "tag2") (R "c1")
                   , .andi1 (R "cancel") (R "sa") (R "sb") ])
              , .ifI64 (R "atom") (R "cancel")
                  [ .ops
                      (stLoadArr (R "pred") OFF_U_A (R "upper") 50 ++
                       [ .callI64 (R "smaller") "tlean_k_u_bounded_by" [R "st", R "a", R "pred", R "f"] ]) ]
                  (R "smaller")
                  [ .ops
                      [ .constI64 (R "imax") 3
                      , .cmpi64 (R "ia") .eq (R "tag") (R "imax")
                      , .cmpi64 (R "ib") .eq (R "tag2") (R "imax")
                      , .andi1 (R "align") (R "ia") (R "ib") ]
                  , .ifI64 (R "aligned") (R "align")
                      [ .ops
                          (stLoadArr (R "lhs") OFF_U_A (R "upper") 60 ++
                           [ .callI64 (R "dom") "tlean_k_u_bounded_by" [R "st", R "a", R "lhs", R "f"]
                           , .cmpi64 (R "bound") .eq (R "dom") (R "c1") ])
                      , .ifI64 (R "parts") (R "bound")
                          [ .ops
                              (stLoadArr (R "tail") OFF_U_B (R "x") 70 ++
                               stLoadArr (R "rhs") OFF_U_B (R "upper") 80 ++
                               [ .callI64 (R "cod") "tlean_k_u_bounded_by" [R "st", R "tail", R "rhs", R "f"] ]) ]
                          (R "cod") [] (R "c0") ]
                      (R "parts")
                      [ .ops [ .callI64 (R "leaf") "tlean_k_u_covers" [R "st", R "upper", R "x", R "fuel"] ] ]
                      (R "leaf") ]
                  (R "aligned") ]
              (R "atom") ]
          (R "step") [] (R "c0") ]
    retVal := R "answer"
  }

/-- Normalize, try structural equality, then check both valuation bounds. -/
def guardLimit : Nat := 16

def lowerKernelUEq : MLIRFunc :=
  { name := "tlean_k_u_eq"
    params := [(R "st", .ptr), (R "u1", .i64), (R "u2", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "budget") 128, .constI64 (R "one") 1, .constI64 (R "zero") 0
          , .constI64 (R "cases") guardLimit
          , .cmpi64 (R "identical") .eq (R "u1") (R "u2") ]
      , .ifI64 (R "answer") (R "identical") [] (R "one")
        [ .ops
          [ .callI64 (R "n1") "tlean_k_u_norm" [R "st", R "u1", R "budget"]
          , .callI64 (R "n2") "tlean_k_u_norm" [R "st", R "u2", R "budget"]
          , .callI64 (R "eq") "tlean_k_u_eq_rec" [R "st", R "n1", R "n2", R "budget"]
          , .cmpi64 (R "same") .eq (R "eq") (R "one") ]
      , .ifI64 (R "result") (R "same") [] (R "one")
          [ .ops
              [ .callI64 (R "ab") "tlean_k_u_cases_le" [R "st", R "n1", R "n2", R "cases"]
              , .cmpi64 (R "le") .eq (R "ab") (R "one") ]
          , .ifI64 (R "twoWay") (R "le")
              [ .ops [ .callI64 (R "ba") "tlean_k_u_cases_le" [R "st", R "n2", R "n1", R "cases"] ] ]
              (R "ba") [] (R "zero") ]
          (R "twoWay")
        ]
        (R "result")
      ]
    retVal := R "answer"
  }

/-- Exhaustion without evidence of identity is a sticky failure. -/
private def finishTransform (reason : Reg) (srcId : Nat := 4) : List MLIRStmt :=
  [ .ifI64 (R "finished") reason [] (R "e")
      [ .ops
          ([ .constI64 (R "esrc") srcId ] ++
           stStoreConst K_ERR_SRC (R "esrc") 5095 ++
           stStoreConst K_ERR (R "c1") 5090) ] (R "c0") ]

/-- Select way 0 or way 1 for 2-way set-associative cache replacement.
    A slot is live if its generation matches either `gen` or `permGen`. -/
private def twoWayRowSelect (gen permGen cg0 cr0 cg1 cr1 row0 row1 tieKey dst : Reg) (n : Nat) : List MLIROp :=
  let r (i : Nat) := Reg.tmp (n + i)
  [ .constI64 (r 0) 0
  , .constI64 (r 1) 1
  , .cmpi64 (r 2) .eq cg0 gen
  , .cmpi64 (r 15) .eq cg0 permGen
  , .ori1 (r 16) (r 2) (r 15)
  , .cmpi64 (r 3) .ugt cr0 (r 0)
  , .andi1 (r 4) (r 16) (r 3)
  , .cmpi64 (r 5) .eq cg1 gen
  , .cmpi64 (r 17) .eq cg1 permGen
  , .ori1 (r 18) (r 5) (r 17)
  , .cmpi64 (r 6) .ugt cr1 (r 0)
  , .andi1 (r 7) (r 18) (r 6)
  , .andi1 (r 8) (r 4) (r 7)
  , .selectI64 (r 9) (r 4) (r 0) (r 1)
  , .cmpi64 (r 10) .eq (r 9) (r 1)
  , .andi64 (r 11) tieKey (r 1)
  , .cmpi64 (r 12) .eq (r 11) (r 0)
  , .andi1 (r 13) (r 8) (r 12)
  , .ori1 (r 14) (r 10) (r 13)
  , .selectI64 dst (r 14) row0 row1
  ]

/-- Lift De Bruijn indices `>= cutoff` by `delta` in expression `e`. -/
def lowerKernelELift : MLIRFunc :=
  { name := "tlean_k_e_lift"
    params := [(R "st", .ptr), (R "e", .i64), (R "cutoff", .i64), (R "delta", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .cmpi64 (R "dz") .eq (R "delta") (R "c0")
          , .cmpi64 (R "f0") .eq (R "fuel") (R "c0")
          , .cmpi64 (R "ez") .eq (R "e") (R "c0")
          , .constI64 (R "ecap_m1") (E_CAP - 1)
          , .cmpi64 (R "e_oob") .ugt (R "e") (R "ecap_m1")
          , .ori1 (R "ret_e1") (R "dz") (R "f0")
          , .ori1 (R "baseCase0") (R "ret_e1") (R "ez")
          , .ori1 (R "baseCase") (R "baseCase0") (R "e_oob")
          , .constI64 (R "radix") 4294967296
          ] ++ scopeUnchanged (R "cutoff") ++
           [ .ori1 (R "noChange") (R "ez") (R "unchanged")
           , .ori1 (R "noWork") (R "noChange") (R "dz") ])
      , .ifI64 (R "res") (R "ret_e")
          (finishTransform (R "noWork") 4)
          (R "finished")
          [ .ops
              ([ .constI64 (R "lh1") 2654435761
               , .constI64 (R "lh2") 40503
               , .constI64 (R "lh3") 65537
               , .constI64 (R "memo_full") EL_MASK
               , .constI64 (R "memo_base") K_EXPORT_MASK
               , .gepI64 (R "memo_addr") (R "st") (R "memo_base")
               , .loadI64Ptr (R "memo_limit") (R "memo_addr")
               , .constI64 (R "memo_zero") 0
               , .cmpi64 (R "memo_fixed") .eq (R "memo_limit") (R "memo_zero")
               , .andi64 (R "memo_prefix") (R "memo_limit") (R "memo_full")
               , .selectI64 (R "lmask") (R "memo_fixed") (R "memo_full") (R "memo_prefix")
               , .mulI64 (R "lm1") (R "e") (R "lh1")
               , .mulI64 (R "lm2") (R "cutoff") (R "lh2")
               , .mulI64 (R "lm3") (R "delta") (R "lh3")
               , .xori64 (R "lx1") (R "lm1") (R "lm2")
               , .xori64 (R "lx2") (R "lx1") (R "lm3")
               , .andi64 (R "lslot") (R "lx2") (R "lmask")
               ] ++
               stLoadConst (R "el_gen") K_SU_GEN 200 ++
               [ .constI64 (R "memoRowWidth") transformWords
               , .mulI64 (R "memoRowIndex") (R "lslot") (R "memoRowWidth") ] ++
               stLoadArr (R "lce") OFF_EL_E (R "memoRowIndex") 210 ++
               stLoadArr (R "lcc") OFF_EL_CUT (R "memoRowIndex") 220 ++
               stLoadArr (R "lcd") OFF_EL_DEL (R "memoRowIndex") 230 ++
               stLoadArr (R "lcgn") OFF_EL_GEN (R "memoRowIndex") 240 ++
               stLoadArr (R "lcrs") OFF_EL_RES (R "memoRowIndex") 250 ++
               [ .cmpi64 (R "lg_nz") .ugt (R "el_gen") (R "c0")
               , .cmpi64 (R "lh_g_cur") .eq (R "lcgn") (R "el_gen")
               , .cmpi64 (R "lh_g_perm") .eq (R "lcgn") (R "c1")
               , .ori1 (R "lh_g") (R "lh_g_cur") (R "lh_g_perm")
               , .cmpi64 (R "lh_e") .eq (R "lce") (R "e")
               , .cmpi64 (R "lh_c") .eq (R "lcc") (R "cutoff")
               , .cmpi64 (R "lh_d") .eq (R "lcd") (R "delta")
               , .cmpi64 (R "lh_r") .ugt (R "lcrs") (R "c0")
               , .andi1 (R "la2") (R "lh_g") (R "lh_e")
               , .andi1 (R "la3") (R "lh_c") (R "lh_d")
               , .andi1 (R "la4") (R "la2") (R "la3")
               , .andi1 (R "la5") (R "la4") (R "lh_r")
               , .andi1 (R "el_hit") (R "lg_nz") (R "la5")
               ])
          , .ifI64 (R "lcache") (R "el_hit")
              [] (R "lcrs")
              [ .ops
                  ([ .subi64 (R "f1") (R "fuel") (R "c1")
                   , .addi64 (R "cut1") (R "cutoff") (R "c1")
                   , .constI64 (R "tmask_el") E_TAG_MASK
                   , .andi64 (R "tg") (R "e_word0") (R "tmask_el")
               ] ++
               stLoadArr (R "a") OFF_E_A (R "e") 20 ++
               stLoadArr (R "b") OFF_E_B (R "e") 30 ++
               stLoadArr (R "c") OFF_E_C (R "e") 40 ++
               [ .cmpi64 (R "is_bv") .eq (R "tg") (R "c0")
               , .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
               , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
               , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
               , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
               , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9")
               , .ori1 (R "is_bnd") (R "is_lam") (R "is_pi")
               ])
          , .ifI64 (R "r_bv") (R "is_bv")
              [ .ops [ .cmpi64 (R "lt_cut") .ult (R "a") (R "cutoff") ]
              , .ifI64 (R "r_bvl") (R "lt_cut")
                  []
                  (R "e")
                  [ .ops
                      [ .addi64 (R "a_sh") (R "a") (R "delta")
                      , .callI64 (R "nbv") "tlean_k_rebuild" [R "st", R "c0", R "a_sh", R "c0", R "c0"]
                      ]
                  ]
                  (R "nbv")
              ]
              (R "r_bvl")
              [ .ifI64 (R "r_app") (R "is_app")
                  [ .ops
                      [ .callI64 (R "lf") "tlean_k_e_lift" [R "st", R "a", R "cutoff", R "delta", R "f1"]
                      , .callI64 (R "la") "tlean_k_e_lift" [R "st", R "b", R "cutoff", R "delta", R "f1"]
                      , .cmpi64 (R "lf_eq") .eq (R "lf") (R "a")
                      , .cmpi64 (R "la_eq") .eq (R "la") (R "b")
                      , .andi1 (R "app_same") (R "lf_eq") (R "la_eq")
                      ]
                  , .ifI64 (R "napp") (R "app_same")
                      [] (R "e")
                      [ .ops [ .callI64 (R "napp_a") "tlean_k_rebuild" [R "st", R "c3", R "lf", R "la", R "c0"] ] ]
                      (R "napp_a")
                  ]
                  (R "napp")
                  [ .ifI64 (R "r_bnd") (R "is_bnd")
                      [ .ops
                          [ .callI64 (R "ld") "tlean_k_e_lift" [R "st", R "a", R "cutoff", R "delta", R "f1"]
                          , .callI64 (R "lb") "tlean_k_e_lift" [R "st", R "b", R "cut1", R "delta", R "f1"]
                          , .cmpi64 (R "ld_eq") .eq (R "ld") (R "a")
                          , .cmpi64 (R "lb_eq") .eq (R "lb") (R "b")
                          , .andi1 (R "bnd_same") (R "ld_eq") (R "lb_eq")
                          ]
                      , .ifI64 (R "nbnd") (R "bnd_same")
                          [] (R "e")
                          [ .ops [ .callI64 (R "nbnd_a") "tlean_k_rebuild" [R "st", R "tg", R "ld", R "lb", R "c"] ] ]
                          (R "nbnd_a")
                      ]
                      (R "nbnd")
                      [ .ifI64 (R "r_let") (R "is_let")
                          [ .ops
                              [ .callI64 (R "lty") "tlean_k_e_lift" [R "st", R "a", R "cutoff", R "delta", R "f1"]
                              , .callI64 (R "lv") "tlean_k_e_lift" [R "st", R "b", R "cutoff", R "delta", R "f1"]
                              , .callI64 (R "lbo") "tlean_k_e_lift" [R "st", R "c", R "cut1", R "delta", R "f1"]
                              , .cmpi64 (R "lty_eq") .eq (R "lty") (R "a")
                              , .cmpi64 (R "lv_eq") .eq (R "lv") (R "b")
                              , .cmpi64 (R "lbo_eq") .eq (R "lbo") (R "c")
                              , .andi1 (R "ltv_eq") (R "lty_eq") (R "lv_eq")
                              , .andi1 (R "let_same") (R "ltv_eq") (R "lbo_eq")
                              ]
                          , .ifI64 (R "nlet") (R "let_same")
                              [] (R "e")
                              [ .ops [ .callI64 (R "nlet_a") "tlean_k_rebuild" [R "st", R "c6", R "lty", R "lv", R "lbo"] ] ]
                              (R "nlet_a")
                          ]
                          (R "nlet")
                          [ .ifI64 (R "r_proj") (R "is_proj")
                              [ .ops
                                  [ .callI64 (R "ls") "tlean_k_e_lift" [R "st", R "c", R "cutoff", R "delta", R "f1"]
                                  , .cmpi64 (R "ls_eq") .eq (R "ls") (R "c")
                                  ]
                              , .ifI64 (R "nprj") (R "ls_eq")
                                  [] (R "e")
                                  [ .ops [ .callI64 (R "nprj_a") "tlean_k_rebuild" [R "st", R "c9", R "a", R "b", R "ls"] ] ]
                                  (R "nprj_a")
                              ]
                              (R "nprj")
                              []
                              (R "e")
                          ]
                          (R "r_proj")
                      ]
                      (R "r_let")
                  ]
                  (R "r_bnd")
              ]
              (R "r_app")
          , .ops
              (stLoadConst (R "el_kerr") K_ERR 260 ++
               stLoadConst (R "el_cm") K_COMMITTED_MARK 265 ++
               [ .cmpi64 (R "lcomp_ok") .ugt (R "r_bv") (R "c0")
               , .cmpi64 (R "lke_0") .eq (R "el_kerr") (R "c0")
               , .andi1 (R "lst1") (R "lg_nz") (R "lcomp_ok")
               , .andi1 (R "ldo_st") (R "lst1") (R "lke_0")
               , .cmpi64 (R "el_e_lt") .ult (R "e") (R "el_cm")
               , .cmpi64 (R "el_r_lt") .ult (R "r_bv") (R "el_cm")
               , .andi1 (R "el_er_lt") (R "el_e_lt") (R "el_r_lt")
               ] ++
               readHasFVar (R "e") (R "el_e_fv") 2610 ++
               readHasFVar (R "r_bv") (R "el_r_fv") 2620 ++
               [ .cmpi64 (R "el_e_nfv") .eq (R "el_e_fv") (R "c0")
               , .cmpi64 (R "el_r_nfv") .eq (R "el_r_fv") (R "c0")
               , .andi1 (R "el_nfv") (R "el_e_nfv") (R "el_r_nfv")
               , .andi1 (R "el_perm") (R "el_er_lt") (R "el_nfv")
               , .selectI64 (R "el_st_gen") (R "el_perm") (R "c1") (R "el_gen")
               ])
          , .ifI64 (R "lcache_miss") (R "ldo_st")
              [ .ops
                  (stStoreArr OFF_EL_E (R "memoRowIndex") (R "e") 270 ++
                   stStoreArr OFF_EL_CUT (R "memoRowIndex") (R "cutoff") 280 ++
                   stStoreArr OFF_EL_DEL (R "memoRowIndex") (R "delta") 290 ++
                   stStoreArr OFF_EL_GEN (R "memoRowIndex") (R "el_st_gen") 300 ++
                   stStoreArr OFF_EL_RES (R "memoRowIndex") (R "r_bv") 310)
              ]
              (R "r_bv")
              []
              (R "r_bv")
          ]
          (R "lcache_miss")
          ]
          (R "lcache")
      ]
    retVal := R "res"
  }

/-- Lean inline child `scopeCode` (`== 1` or `< cut + 2`) and zero-depth `BVar`
    fast-path before recursing in `tlean_k_e_inst` / `tlean_k_e_many`.
    Keeps register pressure and stack frames minimal by avoiding embedded calls. -/
private def inlineChildEInstMode (many : Bool) (ch cut resReg : Reg) (tid : Nat) : List MLIRStmt :=
  let self := if many then "tlean_k_e_many" else "tlean_k_e_inst"
  let extra := if many then [R "count"] else []
  let r (i : Nat) := Reg.tmp (tid + i)
  [ .ops
      ([ .cmpi64 (r 0) .ugt ch (R "c0")
       , .cmpi64 (r 1) .ult ch (R "frontier")
       , .cmpi64 (r 2) .ult ch (R "scopeCap")
       , .andi1 (r 3) (r 0) (r 1)
       , .andi1 (r 4) (r 3) (r 2)
       , .selectI64 (r 5) (r 4) ch (R "c0") ] ++
       stLoadExprWord (r 6) 0 (r 5) (tid + 40) ++
       [ .constI64 (r 7) E_SCOPE_SHIFT
       , .shrui64 (r 8) (r 6) (r 7)
       , .cmpi64 (r 9) .ugt (r 8) (R "c0")
       , .cmpi64 (r 10) .ult cut (R "radix")
       , .andi1 (r 11) (r 9) (r 10)
       , .addi64 (r 12) cut (R "c1")
       , .addi64 (r 13) (r 12) (R "c1")
       , .cmpi64 (r 14) .ult (r 8) (r 13)
       , .andi1 (r 15) (r 11) (r 14)
       , .andi1 (r 16) (r 4) (r 15) ])
  , .ifI64 resReg (r 16)
      [] ch
      (if many then
        [ .ops [ .callI64 (r 17) self ([R "st", ch, R "val", cut, R "f1"] ++ extra) ] ]
      else
        [ .ops
            [ .constI64 (r 18) E_TAG_MASK
            , .andi64 (r 19) (r 6) (r 18)
            , .cmpi64 (r 20) .eq (r 19) (R "c0")
            , .cmpi64 (r 21) .ugt (R "f1") (R "c0")
            , .cmpi64 (r 27) .eq cut (R "c0")
            , .ori1 (r 28) (r 27) (R "val_cl_inst")
            , .andi1 (r 22) (r 4) (r 20)
            , .andi1 (r 23) (r 22) (r 21)
            , .andi1 (r 29) (r 23) (r 28) ]
        , .ifI64 (r 17) (r 29)
            [ .ops
                (stLoadArr (r 24) OFF_E_A ch (tid + 50) ++
                 [ .cmpi64 (r 25) .eq (r 24) cut ])
            , .ifI64 (r 26) (r 25)
                [] (R "val")
                [ .ops [ .callI64 (r 35) self [R "st", ch, R "val", cut, R "f1"] ] ]
                (r 35)
            ] (r 26)
            [ .ops
                [ .cmpi64 (r 37) .ugt (r 19) (R "c0")
                , .andi1 (r 38) (r 4) (r 21)
                , .andi1 (r 39) (r 38) (r 37) ]
            , .ifI64 (r 36) (r 39)
                [ .ops [ .callI64 (r 45) "tlean_k_e_inst_rec"
                    [R "st", ch, R "val", cut, R "f1", r 6, R "frontier", R "val_cl_i64", R "imask", R "ei_gen"] ] ]
                (r 45)
                [ .ops [ .callI64 (r 46) self [R "st", ch, R "val", cut, R "f1"] ] ]
                (r 46) ]
            (r 36)
        ])
      (r 17)
  ]

/-- Specialized fast recursive worker for `tlean_k_e_inst` when the caller
    (`inlineChildEInstMode false`) has verified: `0 < e < frontier`, `e < E_CAP`,
    `fuel > 0`, `tag != 0`, and `e` is not unchanged at `idx`.
    Carries `e_word0`, `frontier`, `val_cl_i64`, `imask`, `ei_gen` in registers
    and probes `OFF_EI_E` BEFORE loading `OFF_E_A[e]`/`OFF_E_B[e]`. -/
def lowerKernelEInstRec : MLIRFunc :=
  { name := "tlean_k_e_inst_rec"
    params := [(R "st", .ptr), (R "e", .i64), (R "val", .i64), (R "idx", .i64),
               (R "fuel", .i64), (R "e_word0", .i64), (R "frontier", .i64),
               (R "val_cl_i64", .i64), (R "imask", .i64), (R "ei_gen", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "c6") 6
           , .constI64 (R "c9") 9
           , .constI64 (R "radix") 4294967296
           , .constI64 (R "scopeCap") E_CAP
           , .constI64 (R "ih1") 2654435761
           , .constI64 (R "ih2") 40503
           , .constI64 (R "ih3") 65537
           , .mulI64 (R "im1") (R "e") (R "ih1")
           , .mulI64 (R "im2") (R "val") (R "ih2")
           , .mulI64 (R "im3") (R "idx") (R "ih3")
           , .xori64 (R "ix1") (R "im1") (R "im2")
           , .xori64 (R "ix2") (R "ix1") (R "im3")
           , .andi64 (R "islot") (R "ix2") (R "imask")
           , .constI64 (R "memoRowWidth") transformWords
           , .mulI64 (R "memoRowIndex") (R "islot") (R "memoRowWidth") ] ++
           stRowPtr (R "ei_ptr") OFF_EI_E (R "memoRowIndex") 210 ++
           stLoadRowWord (R "ice") (R "ei_ptr") 0 211 ++
           stLoadRowWord (R "icv") (R "ei_ptr") 1 212 ++
           stLoadRowWord (R "ici") (R "ei_ptr") 2 213 ++
           stLoadRowWord (R "icgn") (R "ei_ptr") 3 214 ++
           stLoadRowWord (R "icrs") (R "ei_ptr") 4 215 ++
           [ .cmpi64 (R "ig_nz") .ugt (R "ei_gen") (R "c0")
           , .cmpi64 (R "ih_g_cur") .eq (R "icgn") (R "ei_gen")
           , .cmpi64 (R "ih_g_perm") .eq (R "icgn") (R "c1")
           , .ori1 (R "ih_g") (R "ih_g_cur") (R "ih_g_perm")
           , .cmpi64 (R "ih_e") .eq (R "ice") (R "e")
           , .cmpi64 (R "ih_v") .eq (R "icv") (R "val")
           , .cmpi64 (R "ih_i") .eq (R "ici") (R "idx")
           , .cmpi64 (R "ih_r") .ugt (R "icrs") (R "c0")
           , .andi1 (R "ia2") (R "ih_g") (R "ih_e")
           , .andi1 (R "ia3") (R "ih_v") (R "ih_i")
           , .andi1 (R "ia4") (R "ia2") (R "ia3")
           , .andi1 (R "ia5") (R "ia4") (R "ih_r")
           , .andi1 (R "ei_hit") (R "ig_nz") (R "ia5") ])
      , .ifI64 (R "res") (R "ei_hit")
          [] (R "icrs")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1")
               , .constI64 (R "tmask_ei") E_TAG_MASK
               , .andi64 (R "tg") (R "e_word0") (R "tmask_ei")
               , .cmpi64 (R "val_cl_inst") .eq (R "val_cl_i64") (R "c1") ] ++
               stLoadArr (R "a") OFF_E_A (R "e") 20 ++
               stLoadArr (R "b") OFF_E_B (R "e") 30 ++
               [ .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
               , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
               , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
               , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
               , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9")
               , .ori1 (R "is_bnd") (R "is_lam") (R "is_pi") ])
          , .ifI64 (R "r_app") (R "is_app")
              (inlineChildEInstMode false (R "a") (R "idx") (R "ifn") 1000 ++
               inlineChildEInstMode false (R "b") (R "idx") (R "iarg") 1100 ++
               [ .ops
                  [ .cmpi64 (R "ifn_eq") .eq (R "ifn") (R "a")
                  , .cmpi64 (R "iarg_eq") .eq (R "iarg") (R "b")
                  , .andi1 (R "app_same") (R "ifn_eq") (R "iarg_eq") ]
               , .ifI64 (R "napp") (R "app_same")
                  [] (R "e")
                  [ .ops [ .callI64 (R "napp_a") "tlean_k_rebuild" [R "st", R "c3", R "ifn", R "iarg", R "c0"] ] ]
                  (R "napp_a") ])
              (R "napp")
              [ .ops
                  ([ .addi64 (R "idx1") (R "idx") (R "c1") ] ++
                   stLoadArr (R "c") OFF_E_C (R "e") 40)
              , .ifI64 (R "r_bnd") (R "is_bnd")
                  (inlineChildEInstMode false (R "a") (R "idx") (R "idom") 1200 ++
                   inlineChildEInstMode false (R "b") (R "idx1") (R "ibod") 1300 ++
                   [ .ops
                      [ .cmpi64 (R "idom_eq") .eq (R "idom") (R "a")
                      , .cmpi64 (R "ibod_eq") .eq (R "ibod") (R "b")
                      , .andi1 (R "bnd_same") (R "idom_eq") (R "ibod_eq") ]
                   , .ifI64 (R "nbnd") (R "bnd_same")
                      [] (R "e")
                      [ .ops [ .callI64 (R "nbnd_a") "tlean_k_rebuild" [R "st", R "tg", R "idom", R "ibod", R "c"] ] ]
                      (R "nbnd_a") ])
                  (R "nbnd")
                  [ .ifI64 (R "r_let") (R "is_let")
                      (inlineChildEInstMode false (R "a") (R "idx") (R "ity") 1400 ++
                       inlineChildEInstMode false (R "b") (R "idx") (R "iv") 1500 ++
                       inlineChildEInstMode false (R "c") (R "idx1") (R "ibo") 1600 ++
                       [ .ops
                          [ .cmpi64 (R "ity_eq") .eq (R "ity") (R "a")
                          , .cmpi64 (R "iv_eq") .eq (R "iv") (R "b")
                          , .cmpi64 (R "ibo_eq") .eq (R "ibo") (R "c")
                          , .andi1 (R "itv_eq") (R "ity_eq") (R "iv_eq")
                          , .andi1 (R "let_same") (R "itv_eq") (R "ibo_eq") ]
                       , .ifI64 (R "nlet") (R "let_same")
                          [] (R "e")
                          [ .ops [ .callI64 (R "nlet_a") "tlean_k_rebuild" [R "st", R "c6", R "ity", R "iv", R "ibo"] ] ]
                          (R "nlet_a") ])
                      (R "nlet")
                      [ .ifI64 (R "r_proj") (R "is_proj")
                          (inlineChildEInstMode false (R "c") (R "idx") (R "is") 1700 ++
                           [ .ops [ .cmpi64 (R "is_eq") .eq (R "is") (R "c") ]
                           , .ifI64 (R "nprj") (R "is_eq")
                              [] (R "e")
                              [ .ops [ .callI64 (R "nprj_a") "tlean_k_rebuild" [R "st", R "c9", R "a", R "b", R "is"] ] ]
                              (R "nprj_a") ])
                          (R "nprj") [] (R "e")
                      ] (R "r_proj")
                  ] (R "r_let")
              ] (R "r_bnd")
          , .ops
              (stLoadConst (R "ei_kerr") K_ERR 260 ++
               [ .cmpi64 (R "icomp_ok") .ugt (R "r_app") (R "c0")
               , .cmpi64 (R "ike_0") .eq (R "ei_kerr") (R "c0")
               , .andi1 (R "ist1") (R "ig_nz") (R "icomp_ok")
               , .andi1 (R "ido_st") (R "ist1") (R "ike_0") ])
          , .ifI64 (R "icache_miss") (R "ido_st")
              [ .ops
                  (stLoadConst (R "ei_cm") K_COMMITTED_MARK 265 ++
                   [ .cmpi64 (R "ei_e_lt") .ult (R "e") (R "ei_cm")
                   , .cmpi64 (R "ei_v_lt") .ult (R "val") (R "ei_cm")
                   , .cmpi64 (R "ei_r_lt") .ult (R "r_app") (R "ei_cm")
                   , .andi1 (R "ei_ev_lt") (R "ei_e_lt") (R "ei_v_lt")
                   , .andi1 (R "ei_evr_lt") (R "ei_ev_lt") (R "ei_r_lt") ])
              , .ifI64 (R "ei_st_gen") (R "ei_evr_lt")
                  [ .ops
                      ([ .constI64 (R "ei_fv_m") E_HAS_FVAR_FLAG
                       , .andi64 (R "ei_e_fv") (R "e_word0") (R "ei_fv_m") ] ++
                       readHasFVar (R "val") (R "ei_v_fv") 2620 ++
                       readHasFVar (R "r_app") (R "ei_r_fv") 2630 ++
                       [ .cmpi64 (R "ei_e_nfv") .eq (R "ei_e_fv") (R "c0")
                       , .cmpi64 (R "ei_v_nfv") .eq (R "ei_v_fv") (R "c0")
                       , .cmpi64 (R "ei_r_nfv") .eq (R "ei_r_fv") (R "c0")
                       , .andi1 (R "ei_ev_nfv") (R "ei_e_nfv") (R "ei_v_nfv")
                       , .andi1 (R "ei_nfv") (R "ei_ev_nfv") (R "ei_r_nfv")
                       , .selectI64 (R "ei_g_p") (R "ei_nfv") (R "c1") (R "ei_gen") ]) ]
                  (R "ei_g_p") [] (R "ei_gen")
              , .ops
                  (stStoreRowWord (R "ei_ptr") 0 (R "e") 270 ++
                   stStoreRowWord (R "ei_ptr") 1 (R "val") 271 ++
                   stStoreRowWord (R "ei_ptr") 2 (R "idx") 272 ++
                   stStoreRowWord (R "ei_ptr") 3 (R "ei_st_gen") 273 ++
                   stStoreRowWord (R "ei_ptr") 4 (R "r_app") 274) ]
              (R "r_app") [] (R "r_app")
          ] (R "icache_miss")
      ]
    retVal := R "res"
  }

/-- The multi-argument walk uses the same recursion through applications,
    binders, lets and projections. Its root and length share one injective
    cache key distinct from every single-argument value ID. -/
private def lowerKernelEInstMode (many : Bool) : MLIRFunc :=
  let self := if many then "tlean_k_e_many" else "tlean_k_e_inst"
  let params := if many then [(R "count", MLIRType.i64)] else []
  let key := if many then R "spineKey" else R "val"
  let pack : List MLIROp := if many then
    [ .constI64 (R "stride") 268435473
    , .mulI64 (R "block") (R "count") (R "stride")
    , .addi64 (R "spineKey") (R "block") (R "val") ] else []
  let valClosedOps : List MLIROp := if many then [] else
    [ .cmpi64 (R "v_pos_i") .ugt (R "val") (R "c0")
    , .cmpi64 (R "v_ltf_i") .ult (R "val") (R "frontier")
    , .cmpi64 (R "v_ltc_i") .ult (R "val") (R "scopeCap")
    , .andi1 (R "v_ok0_i") (R "v_pos_i") (R "v_ltf_i")
    , .andi1 (R "v_ok_i") (R "v_ok0_i") (R "v_ltc_i")
    , .selectI64 (R "v_slot_i") (R "v_ok_i") (R "val") (R "c0") ] ++
    readScopeCode (R "v_slot_i") (R "v_sc_i") 5100 ++
    [ .cmpi64 (R "v_sc1_i") .eq (R "v_sc_i") (R "c1")
    , .andi1 (R "val_cl_inst") (R "v_ok_i") (R "v_sc1_i")
    , .selectI64 (R "val_cl_i64") (R "val_cl_inst") (R "c1") (R "c0") ]
  let variableCase : List MLIRStmt := if many then
    [ .ops [ .callI64 (R "r_hit") "tlean_k_spine_var"
        [R "st", R "e", R "a", R "val", R "idx", R "count", R "f1"] ] ] else
    [ .ops [ .cmpi64 (R "eq_idx") .eq (R "a") (R "idx") ]
    , .ifI64 (R "r_hit") (R "eq_idx")
        [ .ops
            [ .cmpi64 (R "idx_z_v") .eq (R "idx") (R "c0")
            , .ori1 (R "skip_lift_v") (R "idx_z_v") (R "val_cl_inst") ]
        , .ifI64 (R "lval_sel") (R "skip_lift_v")
            [] (R "val")
            [ .ops [ .callI64 (R "lval") "tlean_k_e_lift" [R "st", R "val", R "c0", R "idx", R "f1"] ] ]
            (R "lval")
        ]
        (R "lval_sel")
        [ .ops [ .cmpi64 (R "gt_idx") .ugt (R "a") (R "idx") ]
        , .ifI64 (R "r_gt") (R "gt_idx")
            [ .ops
                [ .subi64 (R "a1") (R "a") (R "c1")
                , .callI64 (R "nbv") "tlean_k_rebuild" [R "st", R "c0", R "a1", R "c0", R "c0"]
                ]
            ]
            (R "nbv")
            []
            (R "e")
        ]
        (R "r_gt")
    ]
  { name := self
    params := [(R "st", .ptr), (R "e", .i64), (R "val", .i64), (R "idx", .i64), (R "fuel", .i64)] ++ params
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .constI64 (R "radix") 4294967296
          , .cmpi64 (R "f0") .eq (R "fuel") (R "c0")
          , .cmpi64 (R "ez") .eq (R "e") (R "c0")
          , .constI64 (R "ecap_m1") (E_CAP - 1)
          , .cmpi64 (R "e_oob") .ugt (R "e") (R "ecap_m1")
          , .ori1 (R "baseCase0") (R "f0") (R "ez")
          , .ori1 (R "baseCase") (R "baseCase0") (R "e_oob")
          ] ++ scopeUnchanged (R "idx") ++
           [ .ori1 (R "noChange") (R "ez") (R "unchanged") ])
      , .ifI64 (R "res") (R "ret_e")
          (finishTransform (R "noChange") 5)
          (R "finished")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1")
               , .constI64 (R "tmask_ei") E_TAG_MASK
               , .andi64 (R "tg") (R "e_word0") (R "tmask_ei") ] ++
               valClosedOps ++
               [ .cmpi64 (R "is_bv") .eq (R "tg") (R "c0") ])
          , .ifI64 (R "resolved") (R "is_bv")
              ([ .ops (stLoadArr (R "a") OFF_E_A (R "e") 20) ] ++ variableCase)
              (R "r_hit")
          [ .ops
              (pack ++ [ .constI64 (R "ih1") 2654435761
               , .constI64 (R "ih2") 40503
               , .constI64 (R "ih3") 65537
               , .constI64 (R "memo_full") EI_MASK
               , .constI64 (R "memo_base") K_EXPORT_MASK
               , .gepI64 (R "memo_addr") (R "st") (R "memo_base")
               , .loadI64Ptr (R "memo_limit") (R "memo_addr")
               , .constI64 (R "memo_zero") 0
               , .cmpi64 (R "memo_fixed") .eq (R "memo_limit") (R "memo_zero")
               , .andi64 (R "memo_prefix") (R "memo_limit") (R "memo_full")
               , .selectI64 (R "imask") (R "memo_fixed") (R "memo_full") (R "memo_prefix")
               , .mulI64 (R "im1") (R "e") (R "ih1")
               , .mulI64 (R "im2") key (R "ih2")
               , .mulI64 (R "im3") (R "idx") (R "ih3")
               , .xori64 (R "ix1") (R "im1") (R "im2")
               , .xori64 (R "ix2") (R "ix1") (R "im3")
               , .andi64 (R "islot") (R "ix2") (R "imask")
               ] ++
               stLoadConst (R "ei_gen") K_SU_GEN 200 ++
               [ .constI64 (R "memoRowWidth") transformWords
               , .mulI64 (R "memoRowIndex") (R "islot") (R "memoRowWidth") ] ++
               stRowPtr (R "ei_ptr") OFF_EI_E (R "memoRowIndex") 210 ++
               stLoadRowWord (R "ice") (R "ei_ptr") 0 211 ++
               stLoadRowWord (R "icv") (R "ei_ptr") 1 212 ++
               stLoadRowWord (R "ici") (R "ei_ptr") 2 213 ++
               stLoadRowWord (R "icgn") (R "ei_ptr") 3 214 ++
               stLoadRowWord (R "icrs") (R "ei_ptr") 4 215 ++
               [ .cmpi64 (R "ig_nz") .ugt (R "ei_gen") (R "c0")
               , .cmpi64 (R "ih_g_cur") .eq (R "icgn") (R "ei_gen")
               , .cmpi64 (R "ih_g_perm") .eq (R "icgn") (R "c1")
               , .ori1 (R "ih_g") (R "ih_g_cur") (R "ih_g_perm")
               , .cmpi64 (R "ih_e") .eq (R "ice") (R "e")
               , .cmpi64 (R "ih_v") .eq (R "icv") key
               , .cmpi64 (R "ih_i") .eq (R "ici") (R "idx")
               , .cmpi64 (R "ih_r") .ugt (R "icrs") (R "c0")
               , .andi1 (R "ia2") (R "ih_g") (R "ih_e")
               , .andi1 (R "ia3") (R "ih_v") (R "ih_i")
               , .andi1 (R "ia4") (R "ia2") (R "ia3")
               , .andi1 (R "ia5") (R "ia4") (R "ih_r")
               , .andi1 (R "ei_hit") (R "ig_nz") (R "ia5")
               ])
          , .ifI64 (R "icache") (R "ei_hit")
              [] (R "icrs")
              [ .ops
                  ([ .addi64 (R "idx1") (R "idx") (R "c1") ] ++
               stLoadArr (R "a") OFF_E_A (R "e") 25 ++
               stLoadArr (R "b") OFF_E_B (R "e") 30 ++
               stLoadArr (R "c") OFF_E_C (R "e") 40 ++
               [ .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
               , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
               , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
               , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
               , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9")
               , .ori1 (R "is_bnd") (R "is_lam") (R "is_pi")
               ])
          , .ifI64 (R "r_app") (R "is_app")
                  (inlineChildEInstMode many (R "a") (R "idx") (R "ifn") 1000 ++
                   inlineChildEInstMode many (R "b") (R "idx") (R "iarg") 1100 ++
                   [ .ops
                      [ .cmpi64 (R "ifn_eq") .eq (R "ifn") (R "a")
                      , .cmpi64 (R "iarg_eq") .eq (R "iarg") (R "b")
                      , .andi1 (R "app_same") (R "ifn_eq") (R "iarg_eq")
                      ]
                   , .ifI64 (R "napp") (R "app_same")
                      [] (R "e")
                      [ .ops [ .callI64 (R "napp_a") "tlean_k_rebuild" [R "st", R "c3", R "ifn", R "iarg", R "c0"] ] ]
                      (R "napp_a") ])
                  (R "napp")
                  [ .ifI64 (R "r_bnd") (R "is_bnd")
                      (inlineChildEInstMode many (R "a") (R "idx") (R "idom") 1200 ++
                       inlineChildEInstMode many (R "b") (R "idx1") (R "ibod") 1300 ++
                       [ .ops
                          [ .cmpi64 (R "idom_eq") .eq (R "idom") (R "a")
                          , .cmpi64 (R "ibod_eq") .eq (R "ibod") (R "b")
                          , .andi1 (R "bnd_same") (R "idom_eq") (R "ibod_eq")
                          ]
                       , .ifI64 (R "nbnd") (R "bnd_same")
                          [] (R "e")
                          [ .ops [ .callI64 (R "nbnd_a") "tlean_k_rebuild" [R "st", R "tg", R "idom", R "ibod", R "c"] ] ]
                          (R "nbnd_a") ])
                      (R "nbnd")
                      [ .ifI64 (R "r_let") (R "is_let")
                          (inlineChildEInstMode many (R "a") (R "idx") (R "ity") 1400 ++
                           inlineChildEInstMode many (R "b") (R "idx") (R "iv") 1500 ++
                           inlineChildEInstMode many (R "c") (R "idx1") (R "ibo") 1600 ++
                           [ .ops
                              [ .cmpi64 (R "ity_eq") .eq (R "ity") (R "a")
                              , .cmpi64 (R "iv_eq") .eq (R "iv") (R "b")
                              , .cmpi64 (R "ibo_eq") .eq (R "ibo") (R "c")
                              , .andi1 (R "itv_eq") (R "ity_eq") (R "iv_eq")
                              , .andi1 (R "let_same") (R "itv_eq") (R "ibo_eq")
                              ]
                           , .ifI64 (R "nlet") (R "let_same")
                              [] (R "e")
                              [ .ops [ .callI64 (R "nlet_a") "tlean_k_rebuild" [R "st", R "c6", R "ity", R "iv", R "ibo"] ] ]
                              (R "nlet_a") ])
                          (R "nlet")
                          [ .ifI64 (R "r_proj") (R "is_proj")
                              (inlineChildEInstMode many (R "c") (R "idx") (R "is") 1700 ++
                               [ .ops [ .cmpi64 (R "is_eq") .eq (R "is") (R "c") ]
                               , .ifI64 (R "nprj") (R "is_eq")
                                  [] (R "e")
                                  [ .ops [ .callI64 (R "nprj_a") "tlean_k_rebuild" [R "st", R "c9", R "a", R "b", R "is"] ] ]
                                  (R "nprj_a") ])
                              (R "nprj")
                              []
                              (R "e")
                          ]
                          (R "r_proj")
                      ]
                      (R "r_let")
                  ]
                  (R "r_bnd")
          , .ops
              (stLoadConst (R "ei_kerr") K_ERR 260 ++
               [ .cmpi64 (R "icomp_ok") .ugt (R "r_app") (R "c0")
               , .cmpi64 (R "ike_0") .eq (R "ei_kerr") (R "c0")
               , .andi1 (R "ist1") (R "ig_nz") (R "icomp_ok")
               , .andi1 (R "ido_st") (R "ist1") (R "ike_0") ])
          , .ifI64 (R "icache_miss") (R "ido_st")
              [ .ops
                  (stLoadConst (R "ei_cm") K_COMMITTED_MARK 265 ++
                   [ .cmpi64 (R "ei_e_lt") .ult (R "e") (R "ei_cm")
                   , .cmpi64 (R "ei_v_lt") .ult (R "val") (R "ei_cm")
                   , .cmpi64 (R "ei_r_lt") .ult (R "r_app") (R "ei_cm")
                   , .andi1 (R "ei_ev_lt") (R "ei_e_lt") (R "ei_v_lt")
                   , .andi1 (R "ei_evr_lt") (R "ei_ev_lt") (R "ei_r_lt") ])
              , .ifI64 (R "ei_st_gen") (R "ei_evr_lt")
                  [ .ops
                      ([ .constI64 (R "ei_fv_m") E_HAS_FVAR_FLAG
                       , .andi64 (R "ei_e_fv") (R "e_word0") (R "ei_fv_m") ] ++
                       readHasFVar (R "val") (R "ei_v_fv") 2620 ++
                       readHasFVar (R "r_app") (R "ei_r_fv") 2630 ++
                       [ .cmpi64 (R "ei_e_nfv") .eq (R "ei_e_fv") (R "c0")
                       , .cmpi64 (R "ei_v_nfv") .eq (R "ei_v_fv") (R "c0")
                       , .cmpi64 (R "ei_r_nfv") .eq (R "ei_r_fv") (R "c0")
                       , .andi1 (R "ei_ev_nfv") (R "ei_e_nfv") (R "ei_v_nfv")
                       , .andi1 (R "ei_nfv") (R "ei_ev_nfv") (R "ei_r_nfv")
                       , .selectI64 (R "ei_g_p") (R "ei_nfv") (R "c1") (R "ei_gen") ]) ]
                  (R "ei_g_p") [] (R "ei_gen")
              , .ops
                  (stStoreRowWord (R "ei_ptr") 0 (R "e") 270 ++
                   stStoreRowWord (R "ei_ptr") 1 key 271 ++
                   stStoreRowWord (R "ei_ptr") 2 (R "idx") 272 ++
                   stStoreRowWord (R "ei_ptr") 3 (R "ei_st_gen") 273 ++
                   stStoreRowWord (R "ei_ptr") 4 (R "r_app") 274)
              ]
              (R "r_app")
              []
              (R "r_app")
          ]
          (R "icache_miss")
          ]
          (R "icache")
          ]
          (R "resolved")
      ]
    retVal := R "res"
  }

def lowerKernelEInst : MLIRFunc := lowerKernelEInstMode false
def lowerKernelEMany : MLIRFunc := lowerKernelEInstMode true

/-- Classify whether constant `cid` (`< C_CAP`) is a Nat builtin and cache
    a single tag bit in `OFF_C_NAT_BUILTIN[cid]`.
    Encoding: 1/2 = non-builtin/builtin (export=0), 3/4 = non-builtin/builtin (export>0). -/
def lowerKernelClassifyNatBuiltin : MLIRFunc :=
  { name := "tlean_k_classify_nat_builtin"
    params := [(R "st", .ptr), (R "cid", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
           , .constI64 (R "c3") 3, .constI64 (R "c4") 4 ] ++
           stLoadConst (R "np_sub_cid") K_NAT_SUB_CID 7200 ++
           stLoadConst (R "np_div_cid") K_NAT_DIV_CID 7210 ++
           stLoadConst (R "np_mod_cid") K_NAT_MOD_CID 7220 ++
           stLoadConst (R "np_pow_cid") K_NAT_POW_CID 7230 ++
           stLoadConst (R "np_beq_cid") K_NAT_BEQ_CID 7240 ++
           stLoadConst (R "np_ble_cid") K_NAT_BLE_CID 7250 ++
           stLoadConst (R "np_export") K_EXPORT_MASK 7420 ++
           stLoadConst (R "np_add_cid") K_NAT_ADD_CID 7423 ++
           stLoadConst (R "np_mul_cid") K_NAT_MUL_CID 7426 ++
           stLoadConst (R "np_shl_cid") K_NAT_SHL_CID 9100 ++
           stLoadConst (R "np_shr_cid") K_NAT_SHR_CID 9110 ++
           stLoadConst (R "np_land_cid") K_NAT_LAND_CID 9140 ++
           stLoadConst (R "np_lor_cid") K_NAT_LOR_CID 9150 ++
           stLoadConst (R "np_xor_cid") K_NAT_XOR_CID 9160 ++
           [ .cmpi64 (R "np_anz") .ugt (R "cid") (R "c0")
           , .cmpi64 (R "np_m0") .eq (R "cid") (R "np_sub_cid")
           , .cmpi64 (R "np_m1") .eq (R "cid") (R "np_div_cid")
           , .cmpi64 (R "np_m2") .eq (R "cid") (R "np_mod_cid")
           , .cmpi64 (R "np_m3") .eq (R "cid") (R "np_pow_cid")
           , .cmpi64 (R "np_m4") .eq (R "cid") (R "np_beq_cid")
           , .cmpi64 (R "np_m5") .eq (R "cid") (R "np_ble_cid")
           , .ori1 (R "np_01") (R "np_m0") (R "np_m1")
           , .ori1 (R "np_23") (R "np_m2") (R "np_m3")
           , .ori1 (R "np_45") (R "np_m4") (R "np_m5")
           , .ori1 (R "np_03") (R "np_01") (R "np_23")
           , .ori1 (R "np_orig") (R "np_03") (R "np_45")
           , .cmpi64 (R "np_nd") .ugt (R "np_export") (R "c0")
           , .cmpi64 (R "np_add") .eq (R "cid") (R "np_add_cid")
           , .cmpi64 (R "np_mul") .eq (R "cid") (R "np_mul_cid")
           , .ori1 (R "np_arith") (R "np_add") (R "np_mul")
           , .andi1 (R "np_fast") (R "np_nd") (R "np_arith")
           , .cmpi64 (R "np_shl") .eq (R "cid") (R "np_shl_cid")
           , .cmpi64 (R "np_shr") .eq (R "cid") (R "np_shr_cid")
           , .ori1 (R "np_shift") (R "np_shl") (R "np_shr")
           , .ori1 (R "np_normal_op") (R "np_orig") (R "np_fast")
           , .cmpi64 (R "np_land") .eq (R "cid") (R "np_land_cid")
           , .cmpi64 (R "np_lor") .eq (R "cid") (R "np_lor_cid")
           , .cmpi64 (R "np_xor") .eq (R "cid") (R "np_xor_cid")
           , .ori1 (R "np_and_or") (R "np_land") (R "np_lor")
           , .ori1 (R "np_bits") (R "np_and_or") (R "np_xor")
           , .ori1 (R "np_with_shift") (R "np_normal_op") (R "np_shift")
           , .ori1 (R "np_any") (R "np_with_shift") (R "np_bits")
           , .andi1 (R "is_np") (R "np_anz") (R "np_any")
           , .selectI64 (R "baseTag") (R "is_np") (R "c2") (R "c1")
           , .selectI64 (R "expTag") (R "is_np") (R "c4") (R "c3")
           , .selectI64 (R "tag") (R "np_nd") (R "expTag") (R "baseTag")
           , .selectI64 (R "res") (R "is_np") (R "c1") (R "c0") ] ++
           stStoreArr OFF_C_NAT_BUILTIN (R "cid") (R "tag") 7500)
      ]
    retVal := R "res"
  }

/-- Lean inline child `scopeCode` (`== 1` or `< cut + 2`) and closed-subst `BVar`
    fast-path (handling both `cut == 0` and `cut > 0` whenever the replacement in
    `OFF_WORK_A` is closed, e.g. all FVars) before recursing in `tlean_k_e_many_work`.
    Avoids embedded `e_lift`/`rebuild` calls to keep register pressure and stack frames small. -/
private def inlineChildEManyWork (ch cut resReg : Reg) (tid : Nat) : List MLIRStmt :=
  let r (i : Nat) := Reg.tmp (tid + i)
  [ .ops
      ([ .cmpi64 (r 0) .ugt ch (R "c0")
       , .cmpi64 (r 1) .ult ch (R "frontier")
       , .cmpi64 (r 2) .ult ch (R "scopeCap")
       , .andi1 (r 3) (r 0) (r 1)
       , .andi1 (r 4) (r 3) (r 2)
       , .selectI64 (r 5) (r 4) ch (R "c0") ] ++
       stLoadExprWord (r 6) 0 (r 5) (tid + 50) ++
       [ .constI64 (r 7) E_SCOPE_SHIFT
       , .shrui64 (r 8) (r 6) (r 7)
       , .cmpi64 (r 9) .ugt (r 8) (R "c0")
       , .cmpi64 (r 10) .ult cut (R "radix")
       , .andi1 (r 11) (r 9) (r 10)
       , .addi64 (r 13) cut (R "c2")
       , .cmpi64 (r 14) .ult (r 8) (r 13)
       , .andi1 (r 15) (r 11) (r 14)
       , .andi1 (r 16) (r 4) (r 15) ])
  , .ifI64 resReg (r 16)
      [] ch
      [ .ops
          [ .constI64 (r 17) E_TAG_MASK
          , .andi64 (r 18) (r 6) (r 17)
          , .cmpi64 (r 19) .eq (r 18) (R "c0")
          , .cmpi64 (r 20) .ugt (R "f1") (R "c0")
          , .andi1 (r 22) (r 4) (r 19)
          , .andi1 (r 24) (r 22) (r 20) ]
      , .ifI64 (r 25) (r 24)
          [ .ops
              (stLoadArr (r 26) OFF_E_A ch (tid + 60) ++
               [ .cmpi64 (r 21) .ult (r 26) cut ])
          , .ifI64 (r 28) (r 21)
              [] ch
              [ .ops
                  [ .subi64 (r 23) (r 26) cut
                  , .cmpi64 (r 27) .ult (r 23) (R "count") ]
              , .ifI64 (r 33) (r 27)
                  [ .ops
                      ([ .subi64 (r 29) (R "count") (R "c1")
                       , .subi64 (r 30) (r 29) (r 23) ] ++
                       stLoadArr (r 31) OFF_WORK_A (r 30) (tid + 70) ++
                       [ .cmpi64 (r 34) .eq cut (R "c0") ])
                  , .ifI64 (r 35) (r 34)
                      [] (r 31)
                      [ .ops
                          ([ .cmpi64 (r 36) .ugt (r 31) (R "c0")
                           , .cmpi64 (r 37) .ult (r 31) (R "scopeCap")
                           , .andi1 (r 38) (r 36) (r 37)
                           , .selectI64 (r 39) (r 38) (r 31) (R "c0") ] ++
                           readScopeCode (r 39) (r 40) (tid + 80) ++
                           [ .cmpi64 (r 41) .eq (r 40) (R "c1")
                           , .andi1 (r 42) (r 38) (r 41) ])
                      , .ifI64 (r 43) (r 42)
                          [] (r 31)
                          [ .ops [ .callI64 (r 44) "tlean_k_e_many_work" [R "st", ch, R "count", cut, R "f1", R "useKey"] ] ]
                          (r 44)
                      ] (r 43)
                  ] (r 35)
                  [ .ops [ .callI64 (r 32) "tlean_k_e_many_work" [R "st", ch, R "count", cut, R "f1", R "useKey"] ] ]
                  (r 32)
              ] (r 33)
          ] (r 28)
          [ .ops
              [ .cmpi64 (r 45) .ugt (r 18) (R "c0")
              , .andi1 (r 46) (r 4) (r 20)
              , .andi1 (r 48) (r 46) (r 45) ]
          , .ifI64 (r 47) (r 48)
              [ .ops [ .callI64 (r 49) "tlean_k_e_many_rec" [R "st", ch, R "count", cut, R "f1", R "useKey", r 6, R "frontier"] ] ]
              (r 49)
              [ .ops [ .callI64 (r 90) "tlean_k_e_many_work" [R "st", ch, R "count", cut, R "f1", R "useKey"] ] ]
              (r 90) ]
          (r 47)
      ]
      (r 25)
  ]

/-- Specialized fast recursive worker for `tlean_k_e_many_work` when the caller
    (`inlineChildEManyWork`) has already verified: `0 < e < frontier`, `e < E_CAP`,
    `fuel > 0`, `count > 0`, `useKey > 0`, `tag != 0`, and `e` is not unchanged at `idx`.
    Probes 1-way `OFF_MANY_MEMO` BEFORE loading `OFF_E_A[e]`/`OFF_E_B[e]`. -/
def lowerKernelEManyRec : MLIRFunc :=
  { name := "tlean_k_e_many_rec"
    params := [(R "st", .ptr), (R "e", .i64), (R "count", .i64), (R "idx", .i64),
               (R "fuel", .i64), (R "useKey", .i64), (R "e_word0", .i64), (R "frontier", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "c6") 6
           , .constI64 (R "c9") 9
           , .constI64 (R "radix") 4294967296
           , .constI64 (R "scopeCap") E_CAP
           , .constI64 (R "mmIdxCap") 256
           , .cmpi64 (R "doProbe") .ult (R "idx") (R "mmIdxCap") ] ++
           manyMemoBucketSlot (R "e") (R "idx") (R "mm_slot") 170)
      , .ifI64 (R "probeRes") (R "doProbe")
          [ .ops (manyMemoProbeSlot (R "e") (R "idx") (R "useKey") (R "mm_slot") (R "pout") 200) ]
          (R "pout") [] (R "c0")
      , .ops [ .cmpi64 (R "ei_hit") .ugt (R "probeRes") (R "c0") ]
      , .ifI64 (R "res") (R "ei_hit")
          [] (R "probeRes")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1")
               , .constI64 (R "tmask_mw") E_TAG_MASK
               , .andi64 (R "tg") (R "e_word0") (R "tmask_mw") ] ++
               stLoadArr (R "a") OFF_E_A (R "e") 20 ++
               stLoadArr (R "b") OFF_E_B (R "e") 30 ++
               [ .cmpi64 (R "is_app") .eq (R "tg") (R "c3") ])
          , .ifI64 (R "r_app") (R "is_app")
              (inlineChildEManyWork (R "a") (R "idx") (R "ifn") 1000 ++
               inlineChildEManyWork (R "b") (R "idx") (R "iarg") 1100 ++
               [ .ops
                  [ .cmpi64 (R "ifn_eq") .eq (R "ifn") (R "a")
                  , .cmpi64 (R "iarg_eq") .eq (R "iarg") (R "b")
                  , .andi1 (R "app_same") (R "ifn_eq") (R "iarg_eq") ]
               , .ifI64 (R "napp") (R "app_same")
                  [] (R "e")
                  [ .ops [ .callI64 (R "napp_a") "tlean_k_rebuild" [R "st", R "c3", R "ifn", R "iarg", R "c0"] ] ]
                  (R "napp_a") ])
              (R "napp")
              [ .ops
                  ([ .addi64 (R "idx1") (R "idx") (R "c1")
                   , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
                   , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
                   , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
                   , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9")
                   , .ori1 (R "is_bnd") (R "is_lam") (R "is_pi") ] ++
                   stLoadArr (R "c") OFF_E_C (R "e") 40)
              , .ifI64 (R "r_bnd") (R "is_bnd")
                  (inlineChildEManyWork (R "a") (R "idx") (R "idom") 1200 ++
                   inlineChildEManyWork (R "b") (R "idx1") (R "ibod") 1300 ++
                   [ .ops
                      [ .cmpi64 (R "idom_eq") .eq (R "idom") (R "a")
                      , .cmpi64 (R "ibod_eq") .eq (R "ibod") (R "b")
                      , .andi1 (R "bnd_same") (R "idom_eq") (R "ibod_eq") ]
                   , .ifI64 (R "nbnd") (R "bnd_same")
                      [] (R "e")
                      [ .ops [ .callI64 (R "nbnd_a") "tlean_k_rebuild" [R "st", R "tg", R "idom", R "ibod", R "c"] ] ]
                      (R "nbnd_a") ])
                  (R "nbnd")
                  [ .ifI64 (R "r_let") (R "is_let")
                      (inlineChildEManyWork (R "a") (R "idx") (R "ity") 1400 ++
                       inlineChildEManyWork (R "b") (R "idx") (R "iv") 1500 ++
                       inlineChildEManyWork (R "c") (R "idx1") (R "ibo") 1600 ++
                       [ .ops
                          [ .cmpi64 (R "ity_eq") .eq (R "ity") (R "a")
                          , .cmpi64 (R "iv_eq") .eq (R "iv") (R "b")
                          , .cmpi64 (R "ibo_eq") .eq (R "ibo") (R "c")
                          , .andi1 (R "itv_eq") (R "ity_eq") (R "iv_eq")
                          , .andi1 (R "let_same") (R "itv_eq") (R "ibo_eq") ]
                       , .ifI64 (R "nlet") (R "let_same")
                          [] (R "e")
                          [ .ops [ .callI64 (R "nlet_a") "tlean_k_rebuild" [R "st", R "c6", R "ity", R "iv", R "ibo"] ] ]
                          (R "nlet_a") ])
                      (R "nlet")
                      [ .ifI64 (R "r_proj") (R "is_proj")
                          (inlineChildEManyWork (R "c") (R "idx") (R "is") 1700 ++
                           [ .ops [ .cmpi64 (R "is_eq") .eq (R "is") (R "c") ]
                           , .ifI64 (R "nprj") (R "is_eq")
                              [] (R "e")
                              [ .ops [ .callI64 (R "nprj_a") "tlean_k_rebuild" [R "st", R "c9", R "a", R "b", R "is"] ] ]
                              (R "nprj_a") ])
                          (R "nprj") [] (R "e")
                      ] (R "r_proj")
                  ] (R "r_let")
              ] (R "r_bnd")
          , .ifI64 (R "icache_miss") (R "doProbe")
              [ .ops
                  (stLoadConst (R "ei_kerr") K_ERR 260 ++
                   [ .cmpi64 (R "icomp_ok") .ugt (R "r_app") (R "c0")
                   , .cmpi64 (R "icomp_inb") .ult (R "r_app") (R "scopeCap")
                   , .cmpi64 (R "ike_0") .eq (R "ei_kerr") (R "c0")
                   , .andi1 (R "ido_st0") (R "icomp_ok") (R "icomp_inb")
                   , .andi1 (R "ido_st") (R "ido_st0") (R "ike_0") ])
              , .ifI64 (R "icache_st") (R "ido_st")
                  [ .ops (manyMemoStoreSlot (R "e") (R "idx") (R "useKey") (R "r_app") (R "mm_slot") 270) ]
                  (R "r_app") [] (R "r_app")
              ]
              (R "icache_st") [] (R "r_app")
          ] (R "icache_miss")
      ]
    retVal := R "res"
  }

/-- Batch-substitute `count` expressions stored in `OFF_WORK_A[0 .. count-1]`
    (where `OFF_WORK_A[count - 1]` corresponds to `bvar 0`) into `e` at binder `depth`
    in a single pass, skipping closed subterms in O(1).
    Uses dedicated 1 MB L2-resident `OFF_MANY_MEMO` and skips hash/probe/store at root (`mkey == 0`). -/
def lowerKernelEManyWork : MLIRFunc :=
  { name := "tlean_k_e_many_work"
    params := [(R "st", .ptr), (R "e", .i64), (R "count", .i64), (R "idx", .i64), (R "fuel", .i64), (R "mkey", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "c6") 6
           , .constI64 (R "c9") 9
           , .constI64 (R "radix") 4294967296
           , .constI64 (R "mwTermD") streamTermDepth
           , .constI64 (R "mwScopeD") streamScopeDepth
           , .cmpi64 (R "mw_r0") .eq (R "mkey") (R "c0")
           , .cmpi64 (R "mw_td") .eq (R "fuel") (R "mwTermD")
           , .andi1 (R "mw_lift_f") (R "mw_r0") (R "mw_td")
           , .selectI64 (R "effFuel") (R "mw_lift_f") (R "mwScopeD") (R "fuel")
           , .cmpi64 (R "f0") .eq (R "effFuel") (R "c0")
           , .cmpi64 (R "ez") .eq (R "e") (R "c0")
           , .cmpi64 (R "cz") .eq (R "count") (R "c0")
           , .constI64 (R "ecap_m1") (E_CAP - 1)
           , .cmpi64 (R "e_oob") .ugt (R "e") (R "ecap_m1")
           , .ori1 (R "ec_z") (R "ez") (R "cz")
           , .ori1 (R "baseCase0") (R "f0") (R "ec_z")
           , .ori1 (R "baseCase") (R "baseCase0") (R "e_oob")
           ] ++ scopeUnchanged (R "idx") ++
           [ .ori1 (R "noChange") (R "ec_z") (R "unchanged") ])
      , .ifI64 (R "res") (R "ret_e")
          (finishTransform (R "noChange") 6)
          (R "finished")
          [ .ops
              [ .subi64 (R "f1") (R "effFuel") (R "c1")
              , .constI64 (R "tmask_mw") E_TAG_MASK
              , .andi64 (R "tg") (R "e_word0") (R "tmask_mw")
              , .cmpi64 (R "is_bv") .eq (R "tg") (R "c0") ]
          , .ifI64 (R "resolved") (R "is_bv")
              [ .ops
                  (stLoadArr (R "a") OFF_E_A (R "e") 20 ++
                   [ .cmpi64 (R "lt_idx") .ult (R "a") (R "idx") ])
              , .ifI64 (R "bv_res") (R "lt_idx")
                  [] (R "e")
                  [ .ops
                      [ .subi64 (R "rel") (R "a") (R "idx")
                      , .cmpi64 (R "in_range") .ult (R "rel") (R "count") ]
                  , .ifI64 (R "bv_in") (R "in_range")
                      [ .ops
                          ([ .subi64 (R "cm1") (R "count") (R "c1")
                           , .subi64 (R "wslot") (R "cm1") (R "rel") ] ++
                           stLoadArr (R "wval") OFF_WORK_A (R "wslot") 50 ++
                           [ .cmpi64 (R "wv_pos") .ugt (R "wval") (R "c0")
                           , .cmpi64 (R "wv_inb") .ult (R "wval") (R "scopeCap")
                           , .andi1 (R "wv_ok") (R "wv_pos") (R "wv_inb")
                           , .selectI64 (R "wv_slot") (R "wv_ok") (R "wval") (R "c0") ] ++
                           readScopeCode (R "wv_slot") (R "wval_sc") 55 ++
                           [ .cmpi64 (R "dz") .eq (R "idx") (R "c0")
                           , .cmpi64 (R "wval_cl0") .eq (R "wval_sc") (R "c1")
                           , .andi1 (R "wval_cl") (R "wv_ok") (R "wval_cl0")
                           , .ori1 (R "bv_skip_lift") (R "dz") (R "wval_cl") ])
                      , .ifI64 (R "bv_lifted") (R "bv_skip_lift")
                          [] (R "wval")
                          [ .ops [ .callI64 (R "lval") "tlean_k_e_lift" [R "st", R "wval", R "c0", R "idx", R "f1"] ] ]
                          (R "lval")
                      ] (R "bv_lifted")
                      [ .ops
                          [ .subi64 (R "a1") (R "a") (R "count")
                          , .callI64 (R "nbv") "tlean_k_rebuild" [R "st", R "c0", R "a1", R "c0", R "c0"] ] ]
                      (R "nbv")
                  ] (R "bv_in")
              ] (R "bv_res")
              [ .ops [ .cmpi64 (R "mk_z") .eq (R "mkey") (R "c0") ]
              , .ifI64 (R "useKey") (R "mk_z")
                  [ .ops
                      (stLoadConst (R "mid") K_MANY_ID 190 ++
                       [ .addi64 (R "mid1") (R "mid") (R "c1")
                       , .constI64 (R "mtag") 4611686018427387904
                       , .addi64 (R "nmk") (R "mtag") (R "mid1") ] ++
                       stStoreConst K_MANY_ID (R "mid1") 195) ]
                  (R "nmk") [] (R "mkey")
              , .ops
                  [ .constI64 (R "mmIdxCap") 256
                  , .cmpi64 (R "mmIdxOk") .ult (R "idx") (R "mmIdxCap")
                  , .cmpi64 (R "mk_nz") .ugt (R "mkey") (R "c0")
                  , .andi1 (R "doProbe") (R "mk_nz") (R "mmIdxOk") ]
              , .ifI64 (R "mm_slot") (R "doProbe")
                  [ .ops (manyMemoBucketSlot (R "e") (R "idx") (R "mm_s_v") 170) ]
                  (R "mm_s_v") [] (R "c0")
              , .ifI64 (R "probeRes") (R "doProbe")
                  [ .ops (manyMemoProbeSlot (R "e") (R "idx") (R "useKey") (R "mm_slot") (R "pout") 200) ]
                  (R "pout") [] (R "c0")
              , .ops [ .cmpi64 (R "ei_hit") .ugt (R "probeRes") (R "c0") ]
              , .ifI64 (R "icache") (R "ei_hit")
                  [] (R "probeRes")
                  [ .ops
                      (stLoadArr (R "a") OFF_E_A (R "e") 25 ++
                       stLoadArr (R "b") OFF_E_B (R "e") 30 ++
                       [ .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
                       , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
                       , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
                       , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
                       , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9")
                       , .ori1 (R "is_bnd") (R "is_lam") (R "is_pi") ])
                  , .ifI64 (R "r_app") (R "is_app")
                      (inlineChildEManyWork (R "a") (R "idx") (R "ifn") 1000 ++
                       inlineChildEManyWork (R "b") (R "idx") (R "iarg") 1100 ++
                       [ .ops
                          [ .cmpi64 (R "ifn_eq") .eq (R "ifn") (R "a")
                          , .cmpi64 (R "iarg_eq") .eq (R "iarg") (R "b")
                          , .andi1 (R "app_same") (R "ifn_eq") (R "iarg_eq") ]
                       , .ifI64 (R "napp") (R "app_same")
                          [] (R "e")
                          [ .ops [ .callI64 (R "napp_a") "tlean_k_rebuild" [R "st", R "c3", R "ifn", R "iarg", R "c0"] ] ]
                          (R "napp_a") ])
                      (R "napp")
                      [ .ops
                          ([ .addi64 (R "idx1") (R "idx") (R "c1") ] ++
                           stLoadArr (R "c") OFF_E_C (R "e") 40)
                      , .ifI64 (R "r_bnd") (R "is_bnd")
                          (inlineChildEManyWork (R "a") (R "idx") (R "idom") 1200 ++
                           inlineChildEManyWork (R "b") (R "idx1") (R "ibod") 1300 ++
                           [ .ops
                              [ .cmpi64 (R "idom_eq") .eq (R "idom") (R "a")
                              , .cmpi64 (R "ibod_eq") .eq (R "ibod") (R "b")
                              , .andi1 (R "bnd_same") (R "idom_eq") (R "ibod_eq") ]
                           , .ifI64 (R "nbnd") (R "bnd_same")
                              [] (R "e")
                              [ .ops [ .callI64 (R "nbnd_a") "tlean_k_rebuild" [R "st", R "tg", R "idom", R "ibod", R "c"] ] ]
                              (R "nbnd_a") ])
                          (R "nbnd")
                          [ .ifI64 (R "r_let") (R "is_let")
                              (inlineChildEManyWork (R "a") (R "idx") (R "ity") 1400 ++
                               inlineChildEManyWork (R "b") (R "idx") (R "iv") 1500 ++
                               inlineChildEManyWork (R "c") (R "idx1") (R "ibo") 1600 ++
                               [ .ops
                                  [ .cmpi64 (R "ity_eq") .eq (R "ity") (R "a")
                                  , .cmpi64 (R "iv_eq") .eq (R "iv") (R "b")
                                  , .cmpi64 (R "ibo_eq") .eq (R "ibo") (R "c")
                                  , .andi1 (R "itv_eq") (R "ity_eq") (R "iv_eq")
                                  , .andi1 (R "let_same") (R "itv_eq") (R "ibo_eq") ]
                               , .ifI64 (R "nlet") (R "let_same")
                                  [] (R "e")
                                  [ .ops [ .callI64 (R "nlet_a") "tlean_k_rebuild" [R "st", R "c6", R "ity", R "iv", R "ibo"] ] ]
                                  (R "nlet_a") ])
                              (R "nlet")
                              [ .ifI64 (R "r_proj") (R "is_proj")
                                  (inlineChildEManyWork (R "c") (R "idx") (R "is") 1700 ++
                                   [ .ops [ .cmpi64 (R "is_eq") .eq (R "is") (R "c") ]
                                   , .ifI64 (R "nprj") (R "is_eq")
                                      [] (R "e")
                                      [ .ops [ .callI64 (R "nprj_a") "tlean_k_rebuild" [R "st", R "c9", R "a", R "b", R "is"] ] ]
                                      (R "nprj_a") ])
                                  (R "nprj") [] (R "e")
                              ] (R "r_proj")
                          ] (R "r_let")
                      ] (R "r_bnd")
                  , .ifI64 (R "icache_miss") (R "doProbe")
                      [ .ops
                          (stLoadConst (R "ei_kerr") K_ERR 260 ++
                           [ .constI64 (R "mmECap") E_CAP
                           , .cmpi64 (R "icomp_ok") .ugt (R "r_app") (R "c0")
                           , .cmpi64 (R "icomp_inb") .ult (R "r_app") (R "mmECap")
                           , .cmpi64 (R "ike_0") .eq (R "ei_kerr") (R "c0")
                           , .andi1 (R "ido_st0") (R "icomp_ok") (R "icomp_inb")
                           , .andi1 (R "ido_st") (R "ido_st0") (R "ike_0") ])
                      , .ifI64 (R "icache_st") (R "ido_st")
                          [ .ops (manyMemoStoreSlot (R "e") (R "idx") (R "useKey") (R "r_app") (R "mm_slot") 270) ]
                          (R "r_app") [] (R "r_app")
                      ]
                      (R "icache_st") [] (R "r_app")
                  ] (R "icache_miss")
              ] (R "icache")
          ] (R "resolved")
      ]
    retVal := R "res"
  }

/-- Wave 9-A (R3b): Zero-allocation structural matcher verifying whether
    `actual == instantiate(dom, OFF_WORK_D[dBase .. dBase + cnt), depth)`
    under a strict linear node-visit budget (`remBudget > 0` on match, `0` on
    mismatch or budget exhaustion). Never allocates expressions or mutates heap. -/
def lowerKernelMatchInstRec : MLIRFunc :=
  { name := "tlean_k_match_inst_rec"
    params := [(R "st", .ptr), (R "actual", .i64), (R "dom", .i64),
               (R "dBase", .i64), (R "cnt", .i64), (R "depth", .i64), (R "budget", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
          , .constI64 (R "c3") 3, .constI64 (R "c4") 4, .constI64 (R "c5") 5
          , .constI64 (R "c6") 6, .constI64 (R "c7") 7, .constI64 (R "c8") 8
          , .constI64 (R "c9") 9, .constI64 (R "c10") wideNatTag, .constI64 (R "c11") E_FVAR_TAG
          , .constI64 (R "ecap") E_CAP
          , .constI64 (R "wcap") WORK_CAP
          , .constI64 (R "radix") 4294967296
          , .constI64 (R "tmask") E_TAG_MASK
          , .constI64 (R "scShift") E_SCOPE_SHIFT
          , .cmpi64 (R "a_pos") .ugt (R "actual") (R "c0")
          , .cmpi64 (R "d_pos") .ugt (R "dom") (R "c0")
          , .cmpi64 (R "a_lt") .ult (R "actual") (R "ecap")
          , .cmpi64 (R "d_lt") .ult (R "dom") (R "ecap")
          , .cmpi64 (R "b_pos") .ugt (R "budget") (R "c0")
          , .andi1 (R "ok0") (R "a_pos") (R "d_pos")
          , .andi1 (R "ok1") (R "a_lt") (R "d_lt")
          , .andi1 (R "ok2") (R "ok0") (R "ok1")
          , .andi1 (R "valid") (R "ok2") (R "b_pos") ]
      , .ifI64 (R "res") (R "valid")
          [ .ops
              (stLoadExprWord (R "dw0") 0 (R "dom") 10 ++
               [ .shrui64 (R "dsc") (R "dw0") (R "scShift")
               , .cmpi64 (R "cnt_z") .eq (R "cnt") (R "c0")
               , .cmpi64 (R "dsc_p") .ugt (R "dsc") (R "c0")
               , .cmpi64 (R "dep_ok") .ult (R "depth") (R "radix")
               , .addi64 (R "dep2") (R "depth") (R "c2")
               , .cmpi64 (R "dsc_lt") .ult (R "dsc") (R "dep2")
               , .andi1 (R "sc_u0") (R "dsc_p") (R "dep_ok")
               , .andi1 (R "sc_u") (R "sc_u0") (R "dsc_lt")
               , .ori1 (R "unch") (R "cnt_z") (R "sc_u")
               , .cmpi64 (R "same_ptr") .eq (R "actual") (R "dom")
               , .andi1 (R "fast_hit") (R "unch") (R "same_ptr") ])
          , .ifI64 (R "r_in") (R "fast_hit")
              [] (R "budget")
              [ .ops
                  [ .andi64 (R "dtg") (R "dw0") (R "tmask")
                  , .subi64 (R "b1") (R "budget") (R "c1")
                  , .addi64 (R "dep1") (R "depth") (R "c1")
                  , .cmpi64 (R "d_is_bv") .eq (R "dtg") (R "c0") ]
              , .ifI64 (R "r_bv") (R "d_is_bv")
                  [ .ops
                      (stLoadExprWord (R "dk") 1 (R "dom") 20 ++
                       [ .cmpi64 (R "k_lt_d") .ult (R "dk") (R "depth") ])
                  , .ifI64 (R "bv_r") (R "k_lt_d")
                      [ .ifI64 (R "bv_lt_r") (R "same_ptr")
                          [] (R "budget")
                          [ .ops
                              (stLoadExprWord (R "aw0_lt") 0 (R "actual") 25 ++
                               stLoadExprWord (R "aa_lt") 1 (R "actual") 26 ++
                               [ .andi64 (R "atg_lt") (R "aw0_lt") (R "tmask")
                               , .cmpi64 (R "at0_lt") .eq (R "atg_lt") (R "c0")
                               , .cmpi64 (R "ak_lt") .eq (R "aa_lt") (R "dk")
                               , .andi1 (R "am_lt") (R "at0_lt") (R "ak_lt")
                               , .selectI64 (R "aout_lt") (R "am_lt") (R "budget") (R "c0") ]) ]
                          (R "aout_lt") ]
                      (R "bv_lt_r")
                      [ .ops
                          [ .subi64 (R "rel") (R "dk") (R "depth")
                          , .cmpi64 (R "in_cnt") .ult (R "rel") (R "cnt") ]
                      , .ifI64 (R "bv_ge") (R "in_cnt")
                          [ .ops
                              [ .addi64 (R "slot") (R "dBase") (R "rel")
                              , .cmpi64 (R "slot_ok") .ult (R "slot") (R "wcap") ]
                          , .ifI64 (R "bv_sl") (R "slot_ok")
                              [ .ops
                                  (stLoadArr (R "arg_raw") OFF_WORK_D (R "slot") 30 ++
                                   [ .constI64 (R "th_max_mi") THUNK_MAX_CANON
                                   , .cmpi64 (R "arg_is_th") .ugt (R "arg_raw") (R "th_max_mi") ])
                              , .ifI64 (R "arg") (R "arg_is_th")
                                  [ .ops [ .callI64 (R "arg_mat") "tlean_k_materialize_spine_arg" [R "st", R "slot"] ] ]
                                  (R "arg_mat") [] (R "arg_raw")
                              , .ops
                                  [ .cmpi64 (R "arg_pos") .ugt (R "arg") (R "c0")
                                  , .cmpi64 (R "arg_lt") .ult (R "arg") (R "ecap")
                                  , .andi1 (R "arg_ok") (R "arg_pos") (R "arg_lt") ]
                              , .ifI64 (R "bv_arg") (R "arg_ok")
                                  [ .ops [ .cmpi64 (R "dep_z") .eq (R "depth") (R "c0") ]
                                  , .ifI64 (R "lift_ok") (R "dep_z")
                                      [] (R "c1")
                                      [ .ops
                                          (stLoadExprWord (R "arg_w0") 0 (R "arg") 35 ++
                                           [ .shrui64 (R "arg_sc") (R "arg_w0") (R "scShift")
                                           , .cmpi64 (R "arg_cl") .eq (R "arg_sc") (R "c1")
                                           , .selectI64 (R "arg_cl_i") (R "arg_cl") (R "c1") (R "c0") ]) ]
                                      (R "arg_cl_i")
                                  , .ops [ .cmpi64 (R "can_cmp") .eq (R "lift_ok") (R "c1") ]
                                  , .ifI64 (R "bv_cmp") (R "can_cmp")
                                      [ .ops [ .cmpi64 (R "eq_arg") .eq (R "actual") (R "arg") ]
                                      , .ifI64 (R "bv_eq") (R "eq_arg")
                                          [] (R "budget")
                                          [ .ops [ .callI64 (R "bv_sub") "tlean_k_match_inst_rec"
                                              [R "st", R "actual", R "arg", R "dBase", R "c0", R "c0", R "b1"] ] ]
                                          (R "bv_sub") ]
                                      (R "bv_eq") [] (R "c0") ]
                                  (R "bv_cmp") [] (R "c0") ]
                              (R "bv_arg") [] (R "c0") ]
                          (R "bv_sl")
                          [ .ops
                              ([ .subi64 (R "sh_k") (R "dk") (R "cnt") ] ++
                               stLoadExprWord (R "aw0_hi") 0 (R "actual") 40 ++
                               stLoadExprWord (R "aa_hi") 1 (R "actual") 41 ++
                               [ .andi64 (R "atg_hi") (R "aw0_hi") (R "tmask")
                               , .cmpi64 (R "at0_hi") .eq (R "atg_hi") (R "c0")
                               , .cmpi64 (R "ak_hi") .eq (R "aa_hi") (R "sh_k")
                               , .andi1 (R "am_hi") (R "at0_hi") (R "ak_hi")
                               , .selectI64 (R "aout_hi") (R "am_hi") (R "budget") (R "c0") ]) ]
                          (R "aout_hi") ]
                      (R "bv_ge") ]
                  (R "bv_r")
                  [ .ops
                      (stLoadExprWord (R "aw0") 0 (R "actual") 50 ++
                       [ .andi64 (R "atg") (R "aw0") (R "tmask")
                       , .cmpi64 (R "tg_eq") .eq (R "atg") (R "dtg") ])
                  , .ifI64 (R "r_nonbv") (R "tg_eq")
                      [ .ops
                          (stLoadExprWord (R "da") 1 (R "dom") 55 ++
                           stLoadExprWord (R "aa") 1 (R "actual") 56 ++
                           [ .cmpi64 (R "is_app") .eq (R "dtg") (R "c3")
                           , .cmpi64 (R "is_cst") .eq (R "dtg") (R "c2")
                           , .cmpi64 (R "is_srt") .eq (R "dtg") (R "c1")
                           , .cmpi64 (R "is_nat") .eq (R "dtg") (R "c7")
                           , .cmpi64 (R "is_fv") .eq (R "dtg") (R "c11")
                           , .ori1 (R "is_sn") (R "is_srt") (R "is_nat")
                           , .ori1 (R "is_atom") (R "is_sn") (R "is_fv")
                           , .cmpi64 (R "is_lam") .eq (R "dtg") (R "c4")
                           , .cmpi64 (R "is_pi") .eq (R "dtg") (R "c5")
                           , .ori1 (R "is_bnd") (R "is_lam") (R "is_pi")
                           , .cmpi64 (R "is_prj") .eq (R "dtg") (R "c9")
                           , .cmpi64 (R "is_let") .eq (R "dtg") (R "c6")
                           , .cmpi64 (R "is_str") .eq (R "dtg") (R "c8")
                           , .cmpi64 (R "is_wnat") .eq (R "dtg") (R "c10")
                           , .ori1 (R "is_lit3") (R "is_str") (R "is_wnat") ])
                      , .ifI64 (R "r_app") (R "is_app")
                          [ .ops
                              [ .callI64 (R "m_fn") "tlean_k_match_inst_rec"
                                  [R "st", R "aa", R "da", R "dBase", R "cnt", R "depth", R "b1"]
                              , .cmpi64 (R "m_fn_ok") .ugt (R "m_fn") (R "c0") ]
                          , .ifI64 (R "r_app2") (R "m_fn_ok")
                              [ .ops
                                  (stLoadExprWord (R "db_ap") 2 (R "dom") 60 ++
                                   stLoadExprWord (R "ab_ap") 2 (R "actual") 61 ++
                                   [ .callI64 (R "m_arg") "tlean_k_match_inst_rec"
                                       [R "st", R "ab_ap", R "db_ap", R "dBase", R "cnt", R "depth", R "m_fn"] ]) ]
                              (R "m_arg") [] (R "c0") ]
                          (R "r_app2")
                          [ .ifI64 (R "r_cst") (R "is_cst")
                              [ .ops
                                  (stLoadExprWord (R "db_cs") 2 (R "dom") 65 ++
                                   stLoadExprWord (R "ab_cs") 2 (R "actual") 66 ++
                                   [ .cmpi64 (R "cs_a") .eq (R "aa") (R "da")
                                   , .cmpi64 (R "cs_b") .eq (R "ab_cs") (R "db_cs")
                                   , .andi1 (R "cs_ok") (R "cs_a") (R "cs_b")
                                   , .selectI64 (R "cs_out") (R "cs_ok") (R "budget") (R "c0") ]) ]
                              (R "cs_out")
                              [ .ifI64 (R "r_atom") (R "is_atom")
                                  [ .ops
                                      [ .cmpi64 (R "at_a") .eq (R "aa") (R "da")
                                      , .selectI64 (R "at_out") (R "at_a") (R "budget") (R "c0") ] ]
                                  (R "at_out")
                                  [ .ifI64 (R "r_bnd") (R "is_bnd")
                                      [ .ops
                                          [ .callI64 (R "m_dom") "tlean_k_match_inst_rec"
                                              [R "st", R "aa", R "da", R "dBase", R "cnt", R "depth", R "b1"]
                                          , .cmpi64 (R "m_dom_ok") .ugt (R "m_dom") (R "c0") ]
                                      , .ifI64 (R "r_bnd2") (R "m_dom_ok")
                                          [ .ops
                                              (stLoadExprWord (R "db_bn") 2 (R "dom") 70 ++
                                               stLoadExprWord (R "ab_bn") 2 (R "actual") 71 ++
                                               [ .callI64 (R "m_bod") "tlean_k_match_inst_rec"
                                                   [R "st", R "ab_bn", R "db_bn", R "dBase", R "cnt", R "dep1", R "m_dom"] ]) ]
                                          (R "m_bod") [] (R "c0") ]
                                      (R "r_bnd2")
                                      [ .ifI64 (R "r_prj") (R "is_prj")
                                          [ .ops
                                              (stLoadExprWord (R "db_pj") 2 (R "dom") 75 ++
                                               stLoadExprWord (R "ab_pj") 2 (R "actual") 76 ++
                                               [ .cmpi64 (R "pj_a") .eq (R "aa") (R "da")
                                               , .cmpi64 (R "pj_b") .eq (R "ab_pj") (R "db_pj")
                                               , .andi1 (R "pj_ab") (R "pj_a") (R "pj_b") ])
                                          , .ifI64 (R "r_prj2") (R "pj_ab")
                                              [ .ops
                                                  (stLoadExprWord (R "dc_pj") 3 (R "dom") 77 ++
                                                   stLoadExprWord (R "ac_pj") 3 (R "actual") 78 ++
                                                   [ .callI64 (R "m_pj") "tlean_k_match_inst_rec"
                                                       [R "st", R "ac_pj", R "dc_pj", R "dBase", R "cnt", R "depth", R "b1"] ]) ]
                                              (R "m_pj") [] (R "c0") ]
                                          (R "r_prj2")
                                          [ .ifI64 (R "r_let") (R "is_let")
                                              [ .ops
                                                  [ .callI64 (R "m_lty") "tlean_k_match_inst_rec"
                                                      [R "st", R "aa", R "da", R "dBase", R "cnt", R "depth", R "b1"]
                                                  , .cmpi64 (R "m_lty_ok") .ugt (R "m_lty") (R "c0") ]
                                              , .ifI64 (R "r_let2") (R "m_lty_ok")
                                                  [ .ops
                                                      (stLoadExprWord (R "db_lt") 2 (R "dom") 80 ++
                                                       stLoadExprWord (R "ab_lt") 2 (R "actual") 81 ++
                                                       [ .callI64 (R "m_lv") "tlean_k_match_inst_rec"
                                                           [R "st", R "ab_lt", R "db_lt", R "dBase", R "cnt", R "depth", R "m_lty"]
                                                       , .cmpi64 (R "m_lv_ok") .ugt (R "m_lv") (R "c0") ])
                                                  , .ifI64 (R "r_let3") (R "m_lv_ok")
                                                      [ .ops
                                                          (stLoadExprWord (R "dc_lt") 3 (R "dom") 82 ++
                                                           stLoadExprWord (R "ac_lt") 3 (R "actual") 83 ++
                                                           [ .callI64 (R "m_lbo") "tlean_k_match_inst_rec"
                                                               [R "st", R "ac_lt", R "dc_lt", R "dBase", R "cnt", R "dep1", R "m_lv"] ]) ]
                                                      (R "m_lbo") [] (R "c0") ]
                                                  (R "r_let3") [] (R "c0") ]
                                              (R "r_let2")
                                              [ .ifI64 (R "r_lit3") (R "is_lit3")
                                                  [ .ops
                                                      (stLoadExprWord (R "db_l3") 2 (R "dom") 85 ++
                                                       stLoadExprWord (R "ab_l3") 2 (R "actual") 86 ++
                                                       stLoadExprWord (R "dc_l3") 3 (R "dom") 87 ++
                                                       stLoadExprWord (R "ac_l3") 3 (R "actual") 88 ++
                                                       [ .cmpi64 (R "l3_a") .eq (R "aa") (R "da")
                                                       , .cmpi64 (R "l3_b") .eq (R "ab_l3") (R "db_l3")
                                                       , .cmpi64 (R "l3_c") .eq (R "ac_l3") (R "dc_l3")
                                                       , .andi1 (R "l3_ab") (R "l3_a") (R "l3_b")
                                                       , .andi1 (R "l3_ok") (R "l3_ab") (R "l3_c")
                                                       , .selectI64 (R "l3_out") (R "l3_ok") (R "budget") (R "c0") ]) ]
                                                  (R "l3_out") [] (R "c0") ]
                                              (R "r_lit3") ]
                                          (R "r_let") ]
                                      (R "r_prj") ]
                                  (R "r_bnd") ]
                              (R "r_atom") ]
                          (R "r_cst") ]
                      (R "r_app") [] (R "c0") ]
                  (R "r_nonbv") ]
              (R "r_bv") ]
          (R "r_in") [] (R "c0") ]
    retVal := R "res"
  }

/-- Wave 9-A (R3b): Zero-allocation structural check `actual == instantiate(dom, OFF_WORK_D[dBase .. dBase + cnt))`.
    Returns `1` on exact structural match within 256 node visits, `0` otherwise so callers
    fall back to `kDischargeWork` + `tlean_k_is_def_eq`. -/
def lowerKernelMatchInst : MLIRFunc :=
  { name := "tlean_k_match_inst"
    params := [(R "st", .ptr), (R "actual", .i64), (R "dom", .i64), (R "dBase", .i64), (R "cnt", .i64)]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .constI64 (R "c1") 1
      , .constI64 (R "cBudget") 256
      , .callI64 (R "rem") "tlean_k_match_inst_rec"
          [R "st", R "actual", R "dom", R "dBase", R "cnt", R "c0", R "cBudget"]
      , .cmpi64 (R "ok") .ugt (R "rem") (R "c0")
      , .selectI64 (R "res") (R "ok") (R "c1") (R "c0") ]
    retVal := R "res"
  }

/-- Check whether universe substitution `(uparams, lvls)` maps every bound
    parameter name `pnm` to `Level.param pnm` (the identity substitution). -/
def lowerKernelIsIdUSubst : MLIRFunc :=
  { name := "tlean_k_is_id_usubst"
    params := [(R "st", .ptr), (R "uparams", .i64), (R "lvls", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c4") 4
          , .constI64 (R "cFuel") 1024
          , .constI64 (R "ucap") U_CAP
          , .constI64 (R "pcap") P_CAP ]
      , .whileI64 "idu" [R "uparams", R "lvls", R "c1", R "cFuel"]
          [R "up", R "lp", R "ok", R "rem"]
          [ .cmpi64 (R "up_p") .ugt (R "up") (R "c0")
          , .cmpi64 (R "lp_p") .ugt (R "lp") (R "c0")
          , .cmpi64 (R "up_lt") .ult (R "up") (R "pcap")
          , .cmpi64 (R "lp_lt") .ult (R "lp") (R "pcap")
          , .cmpi64 (R "ok1") .eq (R "ok") (R "c1")
          , .cmpi64 (R "rem_p") .ugt (R "rem") (R "c0")
          , .andi1 (R "g0") (R "up_p") (R "lp_p")
          , .andi1 (R "g1") (R "up_lt") (R "lp_lt")
          , .andi1 (R "g2") (R "ok1") (R "rem_p")
          , .andi1 (R "g01") (R "g0") (R "g1")
          , .andi1 (R "go") (R "g01") (R "g2") ]
          (R "go")
          [R "bup", R "blp", R "bok", R "brem"]
          (stLoadArr (R "pnm") OFF_P_VAL (R "bup") 10 ++
           stLoadArr (R "pnxt") OFF_P_NEXT (R "bup") 20 ++
           stLoadArr (R "lval") OFF_P_VAL (R "blp") 30 ++
           stLoadArr (R "lnxt") OFF_P_NEXT (R "blp") 40 ++
           [ .cmpi64 (R "lv_lt") .ult (R "lval") (R "ucap")
           , .selectI64 (R "lv_sl") (R "lv_lt") (R "lval") (R "c0") ] ++
           stLoadArr (R "ltg") OFF_U_TAG (R "lv_sl") 50 ++
           stLoadArr (R "la") OFF_U_A (R "lv_sl") 60 ++
           [ .cmpi64 (R "is_p") .eq (R "ltg") (R "c4")
           , .cmpi64 (R "same_n") .eq (R "la") (R "pnm")
           , .andi1 (R "m0") (R "lv_lt") (R "is_p")
           , .andi1 (R "m1") (R "m0") (R "same_n")
           , .selectI64 (R "nok") (R "m1") (R "c1") (R "c0")
           , .subi64 (R "nrem") (R "brem") (R "c1") ])
          [R "pnxt", R "lnxt", R "nok", R "nrem"]
      , .ops
          [ .cmpi64 (R "exhaust") .eq (.proj "idu" 3) (R "c0")
          , .cmpi64 (R "up_rem") .ugt (.proj "idu" 0) (R "c0")
          , .cmpi64 (R "lp_rem") .ugt (.proj "idu" 1) (R "c0")
          , .andi1 (R "both_rem") (R "up_rem") (R "lp_rem")
          , .andi1 (R "bail") (R "exhaust") (R "both_rem")
          , .selectI64 (R "res") (R "bail") (R "c0") (.proj "idu" 2) ]
      ]
    retVal := R "res"
  }

/-- Inline `hasLevelParam == 0` fast-skip (single `word0` load) before recursing
    into `tlean_k_e_subst_u_work`. -/
private def inlineChildESubstU (ch resReg : Reg) (tid : Nat) : List MLIRStmt :=
  let r (i : Nat) := Reg.tmp (tid + i)
  [ .ops
      ([ .cmpi64 (r 0) .ugt (R "f1") (R "c0")
       , .cmpi64 (r 1) .ugt ch (R "c0")
       , .cmpi64 (r 20) .ult ch (R "ecap_su")
       , .andi1 (r 21) (r 0) (r 1)
       , .andi1 (r 2) (r 21) (r 20)
       , .selectI64 (r 3) (r 2) ch (R "c0") ] ++
       stLoadExprWord (r 4) 0 (r 3) (tid + 25) ++
       [ .constI64 (r 5) E_HAS_UPARAM_FLAG
       , .andi64 (r 6) (r 4) (r 5)
       , .cmpi64 (r 7) .eq (r 6) (R "c0")
       , .andi1 (r 18) (r 2) (r 7) ])
  , .ifI64 resReg (r 18)
      [] ch
      [ .ifI64 (r 19) (r 2)
          [ .ops [ .callI64 (r 22) "tlean_k_e_subst_u_rec"
              [R "st", ch, R "uparams", R "lvls", R "f1", r 4, R "smask2", R "su_gen"] ] ]
          (r 22)
          [ .ops [ .callI64 (r 23) "tlean_k_e_subst_u_work" [R "st", ch, R "uparams", R "lvls", R "f1"] ] ]
          (r 23) ]
      (r 19)
  ]

/-- Shared body of `tlean_k_e_subst_u_work` and `tlean_k_e_subst_u_rec`:
    lazy way-1 probe in `OFF_SU_E`, lazy `OFF_E_C[e]`, and guarded `readHasFVar`
    on store (only when `e < K_COMMITTED_MARK && res < K_COMMITTED_MARK`). -/
private def lowerESubstUCore : List MLIRStmt :=
  [ .ops
      ([ .constI64 (R "sh1") 2654435761
       , .constI64 (R "sh2") 40503
       , .constI64 (R "sh3") 65537
       , .mulI64 (R "sm1") (R "e") (R "sh1")
       , .mulI64 (R "sm2") (R "uparams") (R "sh2")
       , .mulI64 (R "sm3") (R "lvls") (R "sh3")
       , .xori64 (R "sx1") (R "sm1") (R "sm2")
       , .xori64 (R "sx2") (R "sx1") (R "sm3")
       , .andi64 (R "sbucket") (R "sx2") (R "smask2")
       , .shli64 (R "sslot0") (R "sbucket") (R "c1")
       , .constI64 (R "memoRowWidth") transformWords
       , .mulI64 (R "srow0") (R "sslot0") (R "memoRowWidth")
       , .addi64 (R "srow1") (R "srow0") (R "memoRowWidth") ] ++
       stRowPtr (R "su_p0") OFF_SU_E (R "srow0") 210 ++
       stLoadRowWord (R "sce0") (R "su_p0") 0 211 ++
       stLoadRowWord (R "scup0") (R "su_p0") 1 212 ++
       stLoadRowWord (R "sclv0") (R "su_p0") 2 213 ++
       stLoadRowWord (R "scgn0") (R "su_p0") 3 214 ++
       stLoadRowWord (R "scrs0") (R "su_p0") 4 215 ++
       [ .cmpi64 (R "sg_nz") .ugt (R "su_gen") (R "c0")
       , .cmpi64 (R "sh_g0_cur") .eq (R "scgn0") (R "su_gen")
       , .cmpi64 (R "sh_g0_perm") .eq (R "scgn0") (R "c1")
       , .ori1 (R "sh_g0") (R "sh_g0_cur") (R "sh_g0_perm")
       , .cmpi64 (R "sh_e0") .eq (R "sce0") (R "e")
       , .cmpi64 (R "sh_u0") .eq (R "scup0") (R "uparams")
       , .cmpi64 (R "sh_l0") .eq (R "sclv0") (R "lvls")
       , .cmpi64 (R "sh_r0") .ugt (R "scrs0") (R "c0")
       , .andi1 (R "sa20") (R "sh_g0") (R "sh_e0")
       , .andi1 (R "sa30") (R "sh_u0") (R "sh_l0")
       , .andi1 (R "sa40") (R "sa20") (R "sa30")
       , .andi1 (R "sa50") (R "sa40") (R "sh_r0")
       , .andi1 (R "su_hit0") (R "sg_nz") (R "sa50") ])
  , .ifI64 (R "rcache") (R "su_hit0")
      [] (R "scrs0")
      [ .ops
          ([ .gepI64 (R "su_p1") (R "su_p0") (R "memoRowWidth") ] ++
           stLoadRowWord (R "sce1") (R "su_p1") 0 221 ++
           stLoadRowWord (R "scup1") (R "su_p1") 1 222 ++
           stLoadRowWord (R "sclv1") (R "su_p1") 2 223 ++
           stLoadRowWord (R "scgn1") (R "su_p1") 3 224 ++
           stLoadRowWord (R "scrs1") (R "su_p1") 4 225 ++
           [ .cmpi64 (R "sh_g1_cur") .eq (R "scgn1") (R "su_gen")
           , .cmpi64 (R "sh_g1_perm") .eq (R "scgn1") (R "c1")
           , .ori1 (R "sh_g1") (R "sh_g1_cur") (R "sh_g1_perm")
           , .cmpi64 (R "sh_e1") .eq (R "sce1") (R "e")
           , .cmpi64 (R "sh_u1") .eq (R "scup1") (R "uparams")
           , .cmpi64 (R "sh_l1") .eq (R "sclv1") (R "lvls")
           , .cmpi64 (R "sh_r1") .ugt (R "scrs1") (R "c0")
           , .andi1 (R "sa21") (R "sh_g1") (R "sh_e1")
           , .andi1 (R "sa31") (R "sh_u1") (R "sh_l1")
           , .andi1 (R "sa41") (R "sa21") (R "sa31")
           , .andi1 (R "sa51") (R "sa41") (R "sh_r1")
           , .andi1 (R "su_hit1") (R "sg_nz") (R "sa51") ])
      , .ifI64 (R "rcache1") (R "su_hit1")
          [] (R "scrs1")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1")
               , .constI64 (R "su_tmask") E_TAG_MASK
               , .andi64 (R "tg") (R "e_word0") (R "su_tmask") ] ++
               stLoadArr (R "a") OFF_E_A (R "e") 20 ++
               stLoadArr (R "b") OFF_E_B (R "e") 30 ++
               [ .cmpi64 (R "is_sort") .eq (R "tg") (R "c1")
               , .cmpi64 (R "is_const") .eq (R "tg") (R "c2")
               , .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
               , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
               , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
               , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
               , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9")
               , .ori1 (R "is_bnd") (R "is_lam") (R "is_pi") ])
          , .ifI64 (R "r_sort") (R "is_sort")
              [ .ops
                  [ .callI64 (R "su") "tlean_k_u_subst" [R "st", R "a", R "uparams", R "lvls", R "f32"]
                  , .cmpi64 (R "su_eq") .eq (R "su") (R "a") ]
              , .ifI64 (R "rs_s") (R "su_eq")
                  [] (R "e")
                  [ .ops [ .callI64 (R "nsort") "tlean_k_rebuild" [R "st", R "c1", R "su", R "c0", R "c0"] ] ]
                  (R "nsort") ]
              (R "rs_s")
              [ .ifI64 (R "r_const") (R "is_const")
                  [ .ops [ .cmpi64 (R "b_eq0") .eq (R "b") (R "c0") ]
                  , .ifI64 (R "rc_z") (R "b_eq0")
                      [] (R "e")
                      [ .ops
                          (stLoadArr (R "cp_v0") OFF_P_VAL (R "b") 450 ++
                           stLoadArr (R "cp_n0") OFF_P_NEXT (R "b") 460 ++
                           [ .cmpi64 (R "cp_single") .eq (R "cp_n0") (R "c0") ])
                      , .ifI64 (R "rc_one") (R "cp_single")
                          [ .ops
                              [ .callI64 (R "sv0") "tlean_k_u_subst" [R "st", R "cp_v0", R "uparams", R "lvls", R "f32"]
                              , .cmpi64 (R "sv0_eq") .eq (R "sv0") (R "cp_v0") ]
                          , .ifI64 (R "rc_one_res") (R "sv0_eq")
                              [] (R "e")
                              [ .ops
                                  (stLoadArr (R "lv_v0") OFF_P_VAL (R "lvls") 470 ++
                                   stLoadArr (R "lv_n0") OFF_P_NEXT (R "lvls") 480 ++
                                   [ .cmpi64 (R "lv_n0z") .eq (R "lv_n0") (R "c0")
                                   , .cmpi64 (R "lv_eq0") .eq (R "lv_v0") (R "sv0")
                                   , .andi1 (R "lv_reuse") (R "lv_n0z") (R "lv_eq0") ])
                              , .ifI64 (R "nl0") (R "lv_reuse")
                                  [] (R "lvls")
                                  [ .ops [ .callI64 (R "nl0_c") "tlean_k_level_cons" [R "st", R "sv0", R "c0"] ] ]
                                  (R "nl0_c")
                              , .ops [ .callI64 (R "nc0") "tlean_k_rebuild" [R "st", R "c2", R "a", R "nl0", R "c0"] ] ]
                              (R "nc0") ]
                          (R "rc_one_res")
                          [ .ops [ .constI64 (R "c0p") 0, .constI64 (R "wcap") WORK_CAP ]
                          , .whileI64 "cp" [R "b", R "c0p", R "c0p"]
                              [R "pl", R "sp", R "chg"]
                              [ .cmpi64 (R "p_pos") .ugt (R "pl") (R "c0")
                              , .cmpi64 (R "sp_lt") .ult (R "sp") (R "wcap")
                              , .andi1 (R "go_cp") (R "p_pos") (R "sp_lt") ]
                              (R "go_cp")
                              [R "bpl", R "bsp", R "bchg"]
                              (stLoadArr (R "pv") OFF_P_VAL (R "bpl") 50 ++
                               stLoadArr (R "pn") OFF_P_NEXT (R "bpl") 60 ++
                               [ .callI64 (R "sv") "tlean_k_u_subst" [R "st", R "pv", R "uparams", R "lvls", R "f32"]
                               , .cmpi64 (R "sv_eq") .eq (R "sv") (R "pv")
                               , .selectI64 (R "nchg") (R "sv_eq") (R "bchg") (R "c1") ] ++
                               stStoreArr OFF_WORK_B (R "bsp") (R "sv") 70 ++
                               [ .addi64 (R "bsp1") (R "bsp") (R "c1") ])
                              [R "pn", R "bsp1", R "nchg"]
                          , .ops [ .cmpi64 (R "no_chg") .eq (.proj "cp" 2) (R "c0") ]
                          , .ifI64 (R "rc_nc") (R "no_chg")
                              [] (R "e")
                              [ .whileI64 "bd" [(.proj "cp" 1), R "c0p"]
                                  [R "bi", R "acc"]
                                  [ .cmpi64 (R "bi_pos") .ugt (R "bi") (R "c0") ]
                                  (R "bi_pos")
                                  [R "bbi", R "bacc"]
                                  ([ .subi64 (R "bbi1") (R "bbi") (R "c1") ] ++
                                   stLoadArr (R "wv") OFF_WORK_B (R "bbi1") 80 ++
                                   [ .callI64 (R "nacc") "tlean_k_level_cons" [R "st", R "wv", R "bacc"] ])
                                  [R "bbi1", R "nacc"]
                              , .ops [ .callI64 (R "nconst") "tlean_k_rebuild" [R "st", R "c2", R "a", (.proj "bd" 1), R "c0"] ] ]
                              (R "nconst") ]
                          (R "rc_nc") ]
                      (R "rc_one") ]
                  (R "rc_z")
                  [ .ifI64 (R "r_app") (R "is_app")
                      (inlineChildESubstU (R "a") (R "sf") 1000 ++
                       inlineChildESubstU (R "b") (R "sa") 1100 ++
                       [ .ops
                          [ .cmpi64 (R "sf_eq") .eq (R "sf") (R "a")
                          , .cmpi64 (R "sa_eq") .eq (R "sa") (R "b")
                          , .andi1 (R "app_same") (R "sf_eq") (R "sa_eq") ]
                       , .ifI64 (R "napp") (R "app_same")
                          [] (R "e")
                          [ .ops [ .callI64 (R "napp_a") "tlean_k_rebuild" [R "st", R "c3", R "sf", R "sa", R "c0"] ] ]
                          (R "napp_a") ])
                      (R "napp")
                      [ .ops (stLoadArr (R "c") OFF_E_C (R "e") 40)
                      , .ifI64 (R "r_bnd") (R "is_bnd")
                          (inlineChildESubstU (R "a") (R "sd") 1200 ++
                           inlineChildESubstU (R "b") (R "sb") 1300 ++
                           [ .ops
                              [ .cmpi64 (R "sd_eq") .eq (R "sd") (R "a")
                              , .cmpi64 (R "sb_eq") .eq (R "sb") (R "b")
                              , .andi1 (R "bnd_same") (R "sd_eq") (R "sb_eq") ]
                           , .ifI64 (R "nbnd") (R "bnd_same")
                              [] (R "e")
                              [ .ops [ .callI64 (R "nbnd_a") "tlean_k_rebuild" [R "st", R "tg", R "sd", R "sb", R "c"] ] ]
                              (R "nbnd_a") ])
                          (R "nbnd")
                          [ .ifI64 (R "r_let") (R "is_let")
                              (inlineChildESubstU (R "a") (R "sty") 1400 ++
                               inlineChildESubstU (R "b") (R "sv2") 1500 ++
                               inlineChildESubstU (R "c") (R "sbo") 1600 ++
                               [ .ops
                                  [ .cmpi64 (R "sty_eq") .eq (R "sty") (R "a")
                                  , .cmpi64 (R "sv2_eq") .eq (R "sv2") (R "b")
                                  , .cmpi64 (R "sbo_eq") .eq (R "sbo") (R "c")
                                  , .andi1 (R "stv_eq") (R "sty_eq") (R "sv2_eq")
                                  , .andi1 (R "let_same") (R "stv_eq") (R "sbo_eq") ]
                               , .ifI64 (R "nlet") (R "let_same")
                                  [] (R "e")
                                  [ .ops [ .callI64 (R "nlet_a") "tlean_k_rebuild" [R "st", R "c6", R "sty", R "sv2", R "sbo"] ] ]
                                  (R "nlet_a") ])
                              (R "nlet")
                              [ .ifI64 (R "r_proj") (R "is_proj")
                                  (inlineChildESubstU (R "c") (R "ss") 1700 ++
                                   [ .ops [ .cmpi64 (R "ss_eq") .eq (R "ss") (R "c") ]
                                   , .ifI64 (R "nprj") (R "ss_eq")
                                      [] (R "e")
                                      [ .ops [ .callI64 (R "nprj_a") "tlean_k_rebuild" [R "st", R "c9", R "a", R "b", R "ss"] ] ]
                                      (R "nprj_a") ])
                                  (R "nprj") [] (R "e") ]
                              (R "r_proj") ]
                          (R "r_let") ]
                      (R "r_bnd") ]
                  (R "r_app") ]
              (R "r_const")
          , .ops
              (stLoadConst (R "su_kerr") K_ERR 260 ++
               [ .cmpi64 (R "comp_ok") .ugt (R "r_sort") (R "c0")
               , .cmpi64 (R "ke_0") .eq (R "su_kerr") (R "c0")
               , .andi1 (R "st1") (R "sg_nz") (R "comp_ok")
               , .andi1 (R "do_st") (R "st1") (R "ke_0") ])
          , .ifI64 (R "rcache_miss") (R "do_st")
              [ .ops
                  (stLoadConst (R "su_cm") K_COMMITTED_MARK 265 ++
                   [ .cmpi64 (R "su_e_lt") .ult (R "e") (R "su_cm")
                   , .cmpi64 (R "su_r_lt") .ult (R "r_sort") (R "su_cm")
                   , .andi1 (R "su_er_lt") (R "su_e_lt") (R "su_r_lt") ])
              , .ifI64 (R "su_st_gen") (R "su_er_lt")
                  [ .ops
                      ([ .constI64 (R "su_fv_m") E_HAS_FVAR_FLAG
                       , .andi64 (R "su_e_fv") (R "e_word0") (R "su_fv_m") ] ++
                       readHasFVar (R "r_sort") (R "su_r_fv") 2620 ++
                       [ .cmpi64 (R "su_e_nfv") .eq (R "su_e_fv") (R "c0")
                       , .cmpi64 (R "su_r_nfv") .eq (R "su_r_fv") (R "c0")
                       , .andi1 (R "su_nfv") (R "su_e_nfv") (R "su_r_nfv")
                       , .selectI64 (R "su_g_p") (R "su_nfv") (R "c1") (R "su_gen") ]) ]
                  (R "su_g_p") [] (R "su_gen")
              , .ops
                  (twoWayRowSelect (R "su_gen") (R "c1") (R "scgn0") (R "scrs0") (R "scgn1") (R "scrs1")
                     (R "srow0") (R "srow1") (R "e") (R "sstoreRow") 370 ++
                   stRowPtr (R "su_ps") OFF_SU_E (R "sstoreRow") 270 ++
                   stStoreRowWord (R "su_ps") 0 (R "e") 271 ++
                   stStoreRowWord (R "su_ps") 1 (R "uparams") 272 ++
                   stStoreRowWord (R "su_ps") 2 (R "lvls") 273 ++
                   stStoreRowWord (R "su_ps") 3 (R "su_st_gen") 274 ++
                   stStoreRowWord (R "su_ps") 4 (R "r_sort") 275) ]
              (R "r_sort") [] (R "r_sort") ]
          (R "rcache_miss") ]
      (R "rcache1") ]

/-- Specialized fast recursive worker for `tlean_k_e_subst_u_work` when the caller
    (`inlineChildESubstU`) has verified `fuel > 0`, `0 < e < E_CAP`, `uparams != 0`,
    and `hasLevelParam(e_word0) != 0`. Carries `e_word0`, `smask2`, `su_gen` in registers. -/
def lowerKernelESubstURec : MLIRFunc :=
  { name := "tlean_k_e_subst_u_rec"
    params := [(R "st", .ptr), (R "e", .i64), (R "uparams", .i64), (R "lvls", .i64),
               (R "fuel", .i64), (R "e_word0", .i64), (R "smask2", .i64), (R "su_gen", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .constI64 (R "f32") 32
          , .constI64 (R "ecap_su") E_CAP ] ] ++
      lowerESubstUCore
    retVal := R "rcache"
  }

/-- Recursive universe-substitution worker (assumes non-identity substitution). -/
def lowerKernelESubstUWork : MLIRFunc :=
  { name := "tlean_k_e_subst_u_work"
    params := [(R "st", .ptr), (R "e", .i64), (R "uparams", .i64), (R "lvls", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .constI64 (R "f32") 32
          , .constI64 (R "ecap_su") E_CAP
          , .cmpi64 (R "up0") .eq (R "uparams") (R "c0")
          , .cmpi64 (R "f0") .eq (R "fuel") (R "c0")
          , .cmpi64 (R "ez") .eq (R "e") (R "c0")
          , .ori1 (R "ret_e1") (R "up0") (R "f0")
          , .ori1 (R "ret_e") (R "ret_e1") (R "ez")
          , .ori1 (R "noWork") (R "up0") (R "ez") ]
      , .ifI64 (R "res") (R "ret_e")
          (finishTransform (R "noWork") 7)
          (R "finished")
          [ .ops
              ([ .cmpi64 (R "su_inb") .ult (R "e") (R "ecap_su")
               , .selectI64 (R "su_sl") (R "su_inb") (R "e") (R "c0") ] ++
               stLoadExprWord (R "e_word0") 0 (R "su_sl") 10 ++
               [ .constI64 (R "su_lp_mask") E_HAS_UPARAM_FLAG
               , .andi64 (R "su_lp_bit") (R "e_word0") (R "su_lp_mask")
               , .cmpi64 (R "su_no_lp") .eq (R "su_lp_bit") (R "c0")
               , .andi1 (R "su_fast_skip") (R "su_inb") (R "su_no_lp") ])
          , .ifI64 (R "su_skip_res") (R "su_fast_skip")
              [] (R "e")
              ([ .ops
                  ([ .constI64 (R "memo_full") SU_MASK
                   , .constI64 (R "memo_base") K_EXPORT_MASK
                   , .gepI64 (R "memo_addr") (R "st") (R "memo_base")
                   , .loadI64Ptr (R "memo_limit") (R "memo_addr")
                   , .constI64 (R "memo_zero") 0
                   , .cmpi64 (R "memo_fixed") .eq (R "memo_limit") (R "memo_zero")
                   , .andi64 (R "memo_prefix") (R "memo_limit") (R "memo_full")
                   , .selectI64 (R "smask") (R "memo_fixed") (R "memo_full") (R "memo_prefix")
                   , .shrui64 (R "smask2") (R "smask") (R "c1") ] ++
                   stLoadConst (R "su_gen") K_SU_GEN 200) ] ++
               lowerESubstUCore)
              (R "rcache")
          ]
          (R "su_skip_res")
      ]
    retVal := R "res"
  }

/-- Substitute universe level pool `lvls` for `uparams` throughout expression `e`.
    Performs O(1) `hasLevelParam == 0` skip and O(1) identity-substitution root
    skip (`tlean_k_is_id_usubst`) before calling `tlean_k_e_subst_u_work`. -/
def lowerKernelESubstU : MLIRFunc :=
  { name := "tlean_k_e_subst_u"
    params := [(R "st", .ptr), (R "e", .i64), (R "uparams", .i64), (R "lvls", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "ecap_su") E_CAP
          , .cmpi64 (R "up0") .eq (R "uparams") (R "c0")
          , .cmpi64 (R "f0") .eq (R "fuel") (R "c0")
          , .cmpi64 (R "ez") .eq (R "e") (R "c0")
          , .ori1 (R "ret_e1") (R "up0") (R "f0")
          , .ori1 (R "ret_e") (R "ret_e1") (R "ez")
          , .ori1 (R "noWork") (R "up0") (R "ez") ]
      , .ifI64 (R "res") (R "ret_e")
          (finishTransform (R "noWork") 7)
          (R "finished")
          [ .ops
              ([ .cmpi64 (R "su_inb") .ult (R "e") (R "ecap_su")
               , .selectI64 (R "su_sl") (R "su_inb") (R "e") (R "c0") ] ++
               stLoadExprWord (R "e_w0") 0 (R "su_sl") 10 ++
               [ .constI64 (R "su_lpm") E_HAS_UPARAM_FLAG
               , .andi64 (R "su_lpb") (R "e_w0") (R "su_lpm")
               , .cmpi64 (R "su_nolp") .eq (R "su_lpb") (R "c0")
               , .andi1 (R "su_skip") (R "su_inb") (R "su_nolp") ])
          , .ifI64 (R "r_lp") (R "su_skip")
              [] (R "e")
              [ .ops
                  [ .callI64 (R "is_id") "tlean_k_is_id_usubst" [R "st", R "uparams", R "lvls"]
                  , .cmpi64 (R "id1") .eq (R "is_id") (R "c1") ]
              , .ifI64 (R "r_id") (R "id1")
                  [] (R "e")
                  [ .ops [ .callI64 (R "rw") "tlean_k_e_subst_u_work" [R "st", R "e", R "uparams", R "lvls", R "fuel"] ] ]
                  (R "rw")
              ]
              (R "r_id")
          ]
          (R "r_lp")
      ]
    retVal := R "res"
  }

/-- Wave 13-2: Snapshot `OFF_WORK_C[0 .. envLen - 1]` into bump-allocated
    `WhnfEnvPool` (`OFF_WENV_VAL` + `OFF_WENV_META`). Returns 1-based `envHandle`
    on success, or `0` on pool capacity exhaustion (triggering eager fallback). -/
def lowerKernelWenvSnapshot : MLIRFunc :=
  { name := "tlean_k_wenv_snapshot"
    params := [(R "st", .ptr), (R "envLen", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
           , .constI64 (R "vcap") WENV_VAL_CAP
           , .constI64 (R "mcap") WENV_META_CAP ] ++
           stLoadConst (R "vnext") K_WENV_VAL_NEXT 10 ++
           stLoadConst (R "mnext") K_WENV_META_NEXT 20 ++
           stLoadConst (R "wstamp0") K_WENV_STAMP 30 ++
           [ .addi64 (R "vend") (R "vnext") (R "envLen")
           , .addi64 (R "wstamp1") (R "wstamp0") (R "c1")
           , .cmpi64 (R "mpos") .ugt (R "mnext") (R "c0")
           , .cmpi64 (R "mlt") .ult (R "mnext") (R "mcap")
           , .cmpi64 (R "vgt") .ugt (R "vend") (R "vcap")
           , .selectI64 (R "vok_i") (R "vgt") (R "c0") (R "c1")
           , .cmpi64 (R "vok") .eq (R "vok_i") (R "c1")
           , .andi1 (R "mok") (R "mpos") (R "mlt")
           , .andi1 (R "fits") (R "mok") (R "vok") ])
      , .ifI64 (R "res") (R "fits")
          [ .whileI64 "ws_cp" [R "c0"]
              [R "i"]
              [ .cmpi64 (R "ilt") .ult (R "i") (R "envLen") ]
              (R "ilt")
              [R "bi"]
              (stLoadArr (R "bv") OFF_WORK_C (R "bi") 40 ++
               [ .addi64 (R "bdst") (R "vnext") (R "bi") ] ++
               stStoreArr OFF_WENV_VAL (R "bdst") (R "bv") 50 ++
               [ .addi64 (R "bi1") (R "bi") (R "c1") ])
              [R "bi1"]
          , .ops
              ([ .shli64 (R "moff") (R "mnext") (R "c2")
               , .addi64 (R "mnext1") (R "mnext") (R "c1") ] ++
               stRowPtr (R "mp") OFF_WENV_META (R "moff") 60 ++
               stStoreRowWord (R "mp") 0 (R "vnext") 61 ++
               stStoreRowWord (R "mp") 1 (R "envLen") 62 ++
               stStoreRowWord (R "mp") 2 (R "c0") 63 ++
               stStoreRowWord (R "mp") 3 (R "wstamp1") 64 ++
               stStoreConst K_WENV_VAL_NEXT (R "vend") 70 ++
               stStoreConst K_WENV_META_NEXT (R "mnext1") 80 ++
               stStoreConst K_WENV_STAMP (R "wstamp1") 85) ]
          (R "mnext") [] (R "c0")
      ]
  }

/-- Wave 13-2: Resolve raw expression `raw` under snapshot handle `h` into a
    `ThunkSlot`: returns `raw` directly if closed (`scopeCode == 1`), looks up
    or shifts `BVar` in O(1), or wraps as `THUNK_BIT | (h << 32) | raw`.
    Never touches `OFF_WORK_A`. -/
def lowerKernelWenvWrap : MLIRFunc :=
  { name := "tlean_k_wenv_wrap"
    params := [(R "st", .ptr), (R "h", .i64), (R "raw", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
          , .constI64 (R "c32") 32
          , .constI64 (R "ecap") E_CAP
          , .constI64 (R "tmask") E_TAG_MASK
          , .constI64 (R "sshift") E_SCOPE_SHIFT
          , .constI64 (R "tbit") THUNK_BIT
          , .cmpi64 (R "rpos") .ugt (R "raw") (R "c0")
          , .cmpi64 (R "rlt") .ult (R "raw") (R "ecap")
          , .andi1 (R "rok") (R "rpos") (R "rlt")
          , .selectI64 (R "rsl") (R "rok") (R "raw") (R "c0") ]
      , .ifI64 (R "res") (R "rok")
          [ .ops
              (stLoadExprWord (R "w0") 0 (R "rsl") 10 ++
               [ .shrui64 (R "sc") (R "w0") (R "sshift")
               , .andi64 (R "tg") (R "w0") (R "tmask")
               , .cmpi64 (R "is_cl") .eq (R "sc") (R "c1") ])
          , .ifI64 (R "r_cl") (R "is_cl")
              [] (R "raw")
              [ .ops [ .cmpi64 (R "is_bv") .eq (R "tg") (R "c0") ]
              , .ifI64 (R "r_bv") (R "is_bv")
                  [ .ops
                      ([ .shli64 (R "moff") (R "h") (R "c2") ] ++
                       stRowPtr (R "mp") OFF_WENV_META (R "moff") 20 ++
                       stLoadRowWord (R "base") (R "mp") 0 21 ++
                       stLoadRowWord (R "len") (R "mp") 1 22 ++
                       stLoadArr (R "bvi") OFF_E_A (R "rsl") 30 ++
                       [ .cmpi64 (R "in_env") .ult (R "bvi") (R "len") ])
                  , .ifI64 (R "bv_v") (R "in_env")
                      [ .ops
                          ([ .subi64 (R "lm1") (R "len") (R "c1")
                           , .subi64 (R "rel") (R "lm1") (R "bvi")
                           , .addi64 (R "vidx") (R "base") (R "rel") ] ++
                           stLoadArr (R "ev") OFF_WENV_VAL (R "vidx") 40) ]
                      (R "ev")
                      [ .ops
                          [ .subi64 (R "bsh") (R "bvi") (R "len")
                          , .callI64 (R "nbv") "tlean_k_rebuild" [R "st", R "c0", R "bsh", R "c0", R "c0"] ] ]
                      (R "nbv") ]
                  (R "bv_v")
                  [ .ops
                      [ .shli64 (R "hhi") (R "h") (R "c32")
                      , .ori64 (R "t0") (R "tbit") (R "hhi")
                      , .ori64 (R "t1") (R "t0") (R "raw") ] ]
                  (R "t1") ]
              (R "r_bv") ]
          (R "r_cl") [] (R "raw")
      ]
  }

/-- Wave 13-2: Top-level `wh_loop` pool compaction & reset (`K_WENV_DEPTH == 1`).
    Materializes all live tagged thunks in `OFF_WORK_D[sp0 .. sp0 + cnt - 1]` and
    `OFF_WORK_C[0 .. envLen - 1]` in-place, then resets the bump pool to empty and
    bumps `K_WENV_GEN`. Guarantees zero pool exhaustion on arbitrarily long WHNF runs. -/
def lowerKernelWenvCompactReset : MLIRFunc :=
  { name := "tlean_k_wenv_compact_reset"
    params := [(R "st", .ptr), (R "sp0", .i64), (R "cnt", .i64), (R "envLen", .i64)]
    retTy := .i64
    ops := []
    retVal := R "c0"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1
          , .constI64 (R "maxCanon") THUNK_MAX_CANON
          , .constI64 (R "termDepth") streamTermDepth ]
      , .whileStmts "wcr_d" [R "c0"]
          [R "di"]
          [ .cmpi64 (R "dlt") .ult (R "di") (R "cnt") ]
          (R "dlt")
          [R "bdi"]
          [ .ops
              ([ .addi64 (R "dsl") (R "sp0") (R "bdi") ] ++
               stLoadArr (R "dv") OFF_WORK_D (R "dsl") 10 ++
               [ .cmpi64 (R "dth") .ugt (R "dv") (R "maxCanon") ])
          , .ifI64 (R "d_done") (R "dth")
              [ .ops
                  ([ .callI64 (R "dm") "tlean_k_materialize_thunk" [R "st", R "dv", R "termDepth"] ] ++
                   stStoreArr OFF_WORK_D (R "dsl") (R "dm") 15) ]
              (R "c0") [] (R "c0")
          , .ops [ .addi64 (R "bdi1") (R "bdi") (R "c1") ] ]
          [R "bdi1"]
      , .whileStmts "wcr_c" [R "c0"]
          [R "ci"]
          [ .cmpi64 (R "clt") .ult (R "ci") (R "envLen") ]
          (R "clt")
          [R "bci"]
          [ .ops
              (stLoadArr (R "cv") OFF_WORK_C (R "bci") 25 ++
               [ .cmpi64 (R "cth") .ugt (R "cv") (R "maxCanon") ])
          , .ifI64 (R "c_done") (R "cth")
              [ .ops
                  ([ .callI64 (R "cm") "tlean_k_materialize_thunk" [R "st", R "cv", R "termDepth"] ] ++
                   stStoreArr OFF_WORK_C (R "bci") (R "cm") 30) ]
              (R "c0") [] (R "c0")
          , .ops [ .addi64 (R "bci1") (R "bci") (R "c1") ] ]
          [R "bci1"]
      , .ops
          (stLoadConst (R "g0") K_WENV_GEN 40 ++
           [ .addi64 (R "g1") (R "g0") (R "c1") ] ++
           stStoreConst K_WENV_VAL_NEXT (R "c0") 45 ++
           stStoreConst K_WENV_META_NEXT (R "c1") 50 ++
           stStoreConst K_WENV_GEN (R "g1") 60)
      ]
  }

/-- Wave 13-2: Unpack a `ThunkSlot` into a `wh_loop` step word `(envLen << 32) | (rawExpr + 1)`.
    If `slot` is canonical (`bit 63 == 0`), returns `slot + 1` with `envLen = 0`.
    If `slot` is a tagged thunk `(h, rawE)`, loads `OFF_WENV_VAL[base .. base + len)` into
    `OFF_WORK_C[0 .. len)` and returns `(len << 32) | (rawE + 1)`. -/
def lowerKernelWenvUnpack : MLIRFunc :=
  { name := "tlean_k_wenv_unpack"
    params := [(R "st", .ptr), (R "slot", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
          , .constI64 (R "c32") 32
          , .constI64 (R "tbit") THUNK_BIT
          , .constI64 (R "maxCanon") THUNK_MAX_CANON
          , .constI64 (R "low32") THUNK_LOW32_MASK
          , .cmpi64 (R "is_th") .ugt (R "slot") (R "maxCanon") ]
      , .ifI64 (R "res") (R "is_th")
          [ .ops
              ([ .subi64 (R "tp") (R "slot") (R "tbit")
               , .shrui64 (R "h") (R "tp") (R "c32")
               , .andi64 (R "raw") (R "slot") (R "low32")
               , .shli64 (R "moff") (R "h") (R "c2") ] ++
               stRowPtr (R "mp") OFF_WENV_META (R "moff") 10 ++
               stLoadRowWord (R "base") (R "mp") 0 11 ++
               stLoadRowWord (R "len") (R "mp") 1 12)
          , .whileI64 "wu_cp" [R "c0"]
              [R "i"]
              [ .cmpi64 (R "ilt") .ult (R "i") (R "len") ]
              (R "ilt")
              [R "bi"]
              ([ .addi64 (R "bsrc") (R "base") (R "bi") ] ++
               stLoadArr (R "bv") OFF_WENV_VAL (R "bsrc") 20 ++
               stStoreArr OFF_WORK_C (R "bi") (R "bv") 30 ++
               [ .addi64 (R "bi1") (R "bi") (R "c1") ])
              [R "bi1"]
          , .ops
              [ .shli64 (R "len_hi") (R "len") (R "c32")
              , .addi64 (R "raw_p1") (R "raw") (R "c1")
              , .ori64 (R "pk") (R "len_hi") (R "raw_p1") ] ]
          (R "pk")
          [ .ops [ .addi64 (R "canon_p1") (R "slot") (R "c1") ] ]
          (R "canon_p1")
      ]
  }

/-- Wave 13-2: Restore `OFF_WORK_C[0 .. len - 1]` from snapshot handle `h`. -/
def lowerKernelWenvRestore : MLIRFunc :=
  { name := "tlean_k_wenv_restore"
    params := [(R "st", .ptr), (R "h", .i64)]
    retTy := .i64
    ops := []
    retVal := R "c0"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
           , .shli64 (R "moff") (R "h") (R "c2") ] ++
           stRowPtr (R "mp") OFF_WENV_META (R "moff") 10 ++
           stLoadRowWord (R "base") (R "mp") 0 11 ++
           stLoadRowWord (R "len") (R "mp") 1 12)
      , .whileI64 "wr_cp" [R "c0"]
          [R "i"]
          [ .cmpi64 (R "ilt") .ult (R "i") (R "len") ]
          (R "ilt")
          [R "bi"]
          ([ .addi64 (R "bsrc") (R "base") (R "bi") ] ++
           stLoadArr (R "bv") OFF_WENV_VAL (R "bsrc") 20 ++
           stStoreArr OFF_WORK_C (R "bi") (R "bv") 30 ++
           [ .addi64 (R "bi1") (R "bi") (R "c1") ])
          [R "bi1"]
      ]
  }

/-- Wave 13-2: Total fuel-bounded, re-entrant, memoized materialization of a
    tagged thunk word `(THUNK_BIT | (h << 32) | rawE)` to a canonical `ExprId`.
    Materializes nested environment thunks in-place inside `OFF_WENV_VAL` before
    touching `OFF_WORK_A`, and caches results in `OFF_WENV_MAT_MEMO`. -/
def lowerKernelMaterializeThunk : MLIRFunc :=
  { name := "tlean_k_materialize_thunk"
    params := [(R "st", .ptr), (R "word", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
          , .constI64 (R "c3") 3, .constI64 (R "c16") 16, .constI64 (R "c32") 32
          , .constI64 (R "tbit") THUNK_BIT
          , .constI64 (R "maxCanon") THUNK_MAX_CANON
          , .constI64 (R "low32") THUNK_LOW32_MASK
          , .constI64 (R "ecapM1") (E_CAP - 1)
          , .constI64 (R "tmask") E_TAG_MASK
          , .constI64 (R "sshift") E_SCOPE_SHIFT
          , .cmpi64 (R "is_canon") .ult (R "word") (R "tbit") ]
      , .ifI64 (R "res") (R "is_canon")
          [] (R "word")
          [ .ops
              [ .andi64 (R "raw") (R "word") (R "low32")
              , .cmpi64 (R "f0") .eq (R "fuel") (R "c0")
              , .cmpi64 (R "rz") .eq (R "raw") (R "c0")
              , .cmpi64 (R "r_oob") .ugt (R "raw") (R "ecapM1")
              , .ori1 (R "stop0") (R "f0") (R "rz")
              , .ori1 (R "stop1") (R "stop0") (R "r_oob") ]
          , .ifI64 (R "r_ok") (R "stop1")
              [] (R "raw")
              [ .ops
                  (stLoadExprWord (R "w0") 0 (R "raw") 10 ++
                   [ .andi64 (R "tg") (R "w0") (R "tmask")
                   , .shrui64 (R "sc") (R "w0") (R "sshift")
                   , .cmpi64 (R "is_cl") .eq (R "sc") (R "c1") ])
              , .ifI64 (R "r_cl") (R "is_cl")
                  [] (R "raw")
                  [ .ops
                      ([ .subi64 (R "tp") (R "word") (R "tbit")
                       , .shrui64 (R "h") (R "tp") (R "c32")
                       , .constI64 (R "hmult") 2654435761
                       , .constI64 (R "mmask") WENV_MAT_MASK
                       , .mulI64 (R "hm0") (R "h") (R "hmult")
                       , .xori64 (R "hm1") (R "hm0") (R "raw")
                       , .shrui64 (R "rsh") (R "raw") (R "c16")
                       , .xori64 (R "hm2") (R "hm1") (R "rsh")
                       , .andi64 (R "mbkt") (R "hm2") (R "mmask")
                       , .constI64 (R "c6") 6
                       , .mulI64 (R "mrow0") (R "mbkt") (R "c6")
                       , .addi64 (R "mrow1") (R "mrow0") (R "c3")
                       , .shli64 (R "moff") (R "h") (R "c2") ] ++
                       stRowPtr (R "metaP") OFF_WENV_META (R "moff") 30 ++
                       stLoadRowWord (R "wgen") (R "metaP") 3 34 ++
                       stRowPtr (R "mp0") OFF_WENV_MAT_MEMO (R "mrow0") 22 ++
                       stLoadRowWord (R "mk0") (R "mp0") 0 23 ++
                       stLoadRowWord (R "mg0") (R "mp0") 1 24 ++
                       stLoadRowWord (R "mv0") (R "mp0") 2 25 ++
                       stRowPtr (R "mp1") OFF_WENV_MAT_MEMO (R "mrow1") 26 ++
                       stLoadRowWord (R "mk1") (R "mp1") 0 27 ++
                       stLoadRowWord (R "mg1") (R "mp1") 1 28 ++
                       stLoadRowWord (R "mv1") (R "mp1") 2 29 ++
                       [ .cmpi64 (R "wg_pos") .ugt (R "wgen") (R "c0")
                       , .cmpi64 (R "mkeq0") .eq (R "mk0") (R "word")
                       , .cmpi64 (R "mgeq0") .eq (R "mg0") (R "wgen")
                       , .cmpi64 (R "mvpos0") .ugt (R "mv0") (R "c0")
                       , .andi1 (R "mh0a") (R "mkeq0") (R "mgeq0")
                       , .andi1 (R "mh0b") (R "mh0a") (R "mvpos0")
                       , .andi1 (R "mhit0") (R "mh0b") (R "wg_pos")
                       , .cmpi64 (R "mkeq1") .eq (R "mk1") (R "word")
                       , .cmpi64 (R "mgeq1") .eq (R "mg1") (R "wgen")
                       , .cmpi64 (R "mvpos1") .ugt (R "mv1") (R "c0")
                       , .andi1 (R "mh1a") (R "mkeq1") (R "mgeq1")
                       , .andi1 (R "mh1b") (R "mh1a") (R "mvpos1")
                       , .andi1 (R "mhit1") (R "mh1b") (R "wg_pos")
                       , .ori1 (R "mhit") (R "mhit0") (R "mhit1")
                       , .selectI64 (R "mhitv") (R "mhit0") (R "mv0") (R "mv1") ])
                  , .ifI64 (R "r_memo") (R "mhit")
                      [] (R "mhitv")
                      [ .ops
                          ([ .subi64 (R "fm1") (R "fuel") (R "c1") ] ++
                           stLoadRowWord (R "base") (R "metaP") 0 31 ++
                           stLoadRowWord (R "len") (R "metaP") 1 32 ++
                           stLoadRowWord (R "mkey0") (R "metaP") 2 33 ++
                           [ .cmpi64 (R "lenz") .eq (R "len") (R "c0") ])
                      , .ifI64 (R "r_comp") (R "lenz")
                          [] (R "raw")
                          [ .ops [ .cmpi64 (R "is_bv") .eq (R "tg") (R "c0") ]
                          , .ifI64 (R "r_bv") (R "is_bv")
                              [ .ops
                                  (stLoadArr (R "bvi") OFF_E_A (R "raw") 40 ++
                                   [ .cmpi64 (R "in_env") .ult (R "bvi") (R "len") ])
                              , .ifI64 (R "bv_out") (R "in_env")
                                  [ .ops
                                      ([ .subi64 (R "lm1") (R "len") (R "c1")
                                       , .subi64 (R "rel") (R "lm1") (R "bvi")
                                       , .addi64 (R "vidx") (R "base") (R "rel") ] ++
                                       stLoadArr (R "vslot") OFF_WENV_VAL (R "vidx") 42 ++
                                       [ .cmpi64 (R "vs_th") .ugt (R "vslot") (R "maxCanon") ])
                                  , .ifI64 (R "bv_mat") (R "vs_th")
                                      [ .ops
                                          ([ .callI64 (R "bv_m") "tlean_k_materialize_thunk" [R "st", R "vslot", R "fm1"] ] ++
                                           stStoreArr OFF_WENV_VAL (R "vidx") (R "bv_m") 46) ]
                                      (R "bv_m") [] (R "vslot") ]
                                  (R "bv_mat")
                                  [ .ops
                                      [ .subi64 (R "bsh") (R "bvi") (R "len")
                                      , .callI64 (R "nbv") "tlean_k_rebuild" [R "st", R "c0", R "bsh", R "c0", R "c0"] ] ]
                                  (R "nbv") ]
                              (R "bv_out")
                              [ .ops
                                  [ .cmpi64 (R "len1") .eq (R "len") (R "c1")
                                  , .cmpi64 (R "sc2") .eq (R "sc") (R "c2")
                                  , .ori1 (R "use1") (R "len1") (R "sc2") ]
                              , .ifI64 (R "r_sub") (R "use1")
                                  [ .ops
                                      ([ .subi64 (R "last_rel") (R "len") (R "c1")
                                       , .addi64 (R "last_idx") (R "base") (R "last_rel") ] ++
                                       stLoadArr (R "v0raw") OFF_WENV_VAL (R "last_idx") 50 ++
                                       [ .cmpi64 (R "v0_th") .ugt (R "v0raw") (R "maxCanon") ])
                                  , .ifI64 (R "v0_mat") (R "v0_th")
                                      [ .ops
                                          ([ .callI64 (R "v0_m") "tlean_k_materialize_thunk" [R "st", R "v0raw", R "fm1"] ] ++
                                           stStoreArr OFF_WENV_VAL (R "last_idx") (R "v0_m") 54) ]
                                      (R "v0_m") [] (R "v0raw")
                                  , .ops [ .callI64 (R "s1") "tlean_k_e_inst" [R "st", R "raw", R "v0_mat", R "c0", R "fuel"] ] ]
                                  (R "s1")
                                  [ .ops
                                      [ .cmpi64 (R "sc_gt1") .ugt (R "sc") (R "c1")
                                      , .subi64 (R "need0") (R "sc") (R "c1")
                                      , .cmpi64 (R "need_lt") .ult (R "need0") (R "len")
                                      , .andi1 (R "use_trim") (R "sc_gt1") (R "need_lt")
                                      , .selectI64 (R "eff_len") (R "use_trim") (R "need0") (R "len")
                                      , .subi64 (R "eff_off") (R "len") (R "eff_len")
                                      , .addi64 (R "eff_base") (R "base") (R "eff_off")
                                      , .cmpi64 (R "mkey_z") .eq (R "mkey0") (R "c0")
                                      , .ori1 (R "need_mat_env") (R "use_trim") (R "mkey_z") ]
                                  , .ifI64 (R "mkey_use") (R "need_mat_env")
                                      [ .whileStmts "mt_env_mat" [R "c0"]
                                          [R "mi"]
                                          [ .cmpi64 (R "mi_lt") .ult (R "mi") (R "eff_len") ]
                                          (R "mi_lt")
                                          [R "bmi"]
                                          [ .ops
                                              ([ .addi64 (R "bvidx") (R "eff_base") (R "bmi") ] ++
                                               stLoadArr (R "bval") OFF_WENV_VAL (R "bvidx") 60 ++
                                               [ .cmpi64 (R "bv_is_th") .ugt (R "bval") (R "maxCanon") ])
                                          , .ifI64 (R "bm_done") (R "bv_is_th")
                                              [ .ops
                                                  ([ .callI64 (R "bvm") "tlean_k_materialize_thunk" [R "st", R "bval", R "fm1"] ] ++
                                                   stStoreArr OFF_WENV_VAL (R "bvidx") (R "bvm") 64) ]
                                              (R "c0") [] (R "c0")
                                          , .ops [ .addi64 (R "bmi1") (R "bmi") (R "c1") ] ]
                                          [R "bmi1"]
                                      , .ops
                                          (stLoadConst (R "mk_err") K_ERR 68 ++
                                           [ .cmpi64 (R "mk_e0") .eq (R "mk_err") (R "c0") ])
                                      , .ifI64 (R "mk_new") (R "mk_e0")
                                          [ .ops
                                              (stLoadConst (R "smid") K_MANY_ID 70 ++
                                               [ .addi64 (R "smid1") (R "smid") (R "c1")
                                               , .constI64 (R "smtag") 4611686018427387904
                                               , .addi64 (R "snmk") (R "smtag") (R "smid1") ] ++
                                               stStoreConst K_MANY_ID (R "smid1") 74)
                                          , .ifI64 (R "mk_wr") (R "use_trim")
                                              [] (R "snmk")
                                              [ .ops (stStoreRowWord (R "metaP") 2 (R "snmk") 69) ]
                                              (R "snmk") ]
                                          (R "mk_wr") [] (R "c0") ]
                                      (R "mk_new") [] (R "mkey0")
                                  , .whileI64 "mt_cp_a" [R "c0"]
                                      [R "ci"]
                                      [ .cmpi64 (R "ci_lt") .ult (R "ci") (R "eff_len") ]
                                      (R "ci_lt")
                                      [R "bci"]
                                      ([ .addi64 (R "bcsrc") (R "eff_base") (R "bci") ] ++
                                       stLoadArr (R "bcv") OFF_WENV_VAL (R "bcsrc") 78 ++
                                       stStoreArr OFF_WORK_A (R "bci") (R "bcv") 82 ++
                                       [ .addi64 (R "bci1") (R "bci") (R "c1") ])
                                      [R "bci1"]
                                  , .ops
                                      [ .callI64 (R "sn") "tlean_k_e_many_work"
                                          [R "st", R "raw", R "eff_len", R "c0", R "fuel", R "mkey_use"] ] ]
                                  (R "sn") ]
                              (R "r_sub") ]
                          (R "r_bv")
                      , .ops
                          (stLoadConst (R "st_err") K_ERR 88 ++
                           [ .cmpi64 (R "st_e0") .eq (R "st_err") (R "c0")
                           , .cmpi64 (R "st_pos") .ugt (R "r_comp") (R "c0")
                           , .cmpi64 (R "st_can") .ult (R "r_comp") (R "tbit")
                           , .andi1 (R "st_ok0") (R "st_e0") (R "st_pos")
                           , .andi1 (R "st_ok1") (R "st_ok0") (R "st_can")
                           , .andi1 (R "st_ok") (R "st_ok1") (R "wg_pos") ])
                      , .ifI64 (R "r_st") (R "st_ok")
                          [ .ops
                              ([ .cmpi64 (R "m0_live") .eq (R "mg0") (R "wgen")
                               , .cmpi64 (R "m1_live") .eq (R "mg1") (R "wgen")
                               , .andi64 (R "mtie") (R "raw") (R "c1")
                               , .cmpi64 (R "mtie0") .eq (R "mtie") (R "c0")
                               , .selectI64 (R "m_both") (R "mtie0") (R "mrow0") (R "mrow1")
                               , .selectI64 (R "m_pick1") (R "m1_live") (R "m_both") (R "mrow1")
                               , .selectI64 (R "m_row") (R "m0_live") (R "m_pick1") (R "mrow0") ] ++
                               stRowPtr (R "mps") OFF_WENV_MAT_MEMO (R "m_row") 84 ++
                               stStoreRowWord (R "mps") 0 (R "word") 85 ++
                               stStoreRowWord (R "mps") 1 (R "wgen") 86 ++
                               stStoreRowWord (R "mps") 2 (R "r_comp") 87) ]
                          (R "r_comp") [] (R "r_comp") ]
                      (R "r_st") ]
                  (R "r_memo") ]
              (R "r_cl") ]
          (R "r_ok")
      ]
  }

/-- Cold constant-head reducer for `tlean_k_whnf` / `tlean_k_seek`: handles
    `Nat.succ`, Nat binary builtins, `Bool.rec`, `Quot.lift`/`Quot.ind`, and
    legacy/non-export fallback so `tlean_k_whnf` keeps a small stack frame. -/
def lowerKernelWhnfConstSlow : MLIRFunc :=
  { name := "tlean_k_whnf_const_slow"
    params :=
      [ (R "st", .ptr), (R "a", .i64), (R "b", .i64), (R "cd", .i64)
      , (R "sp0", .i64), (R "argc", .i64), (R "f1", .i64), (R "held", .i64) ]
    retTy := .i64
    ops := []
    retVal := R "st_nsucc"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
           , .constI64 (R "c3") 3, .constI64 (R "c4") 4, .constI64 (R "c5") 5
           , .constI64 (R "c7") 7, .constI64 (R "ccap_wc") C_CAP
           , .constI64 (R "maxCanon_cs") THUNK_MAX_CANON
           , .constI64 (R "termDepth") streamTermDepth
           , .addi64 (R "sp1") (R "sp0") (R "argc")
           , .cmpi64 (R "hcnt_pos") .ugt (R "argc") (R "c0") ] ++
           stLoadConst (R "expMask_cs") K_EXPORT_MASK 9020 ++
           [ .cmpi64 (R "litStream") .ugt (R "expMask_cs") (R "c0")
           , .cmpi64 (R "memo_fixed") .eq (R "expMask_cs") (R "c0") ] ++
           stLoadArr (R "cval") OFF_C_VAL (R "a") 60 ++
           stLoadArr (R "cup") OFF_C_UPARAMS (R "a") 70 ++
           stLoadConst (R "nsucc_cid") K_NAT_SUCC_CID 900 ++
           stLoadConst (R "np_sub_cid") K_NAT_SUB_CID 7200 ++
           stLoadConst (R "np_div_cid") K_NAT_DIV_CID 7210 ++
           stLoadConst (R "np_mod_cid") K_NAT_MOD_CID 7220 ++
           stLoadConst (R "np_pow_cid") K_NAT_POW_CID 7230 ++
           stLoadConst (R "np_beq_cid") K_NAT_BEQ_CID 7240 ++
           stLoadConst (R "np_ble_cid") K_NAT_BLE_CID 7250 ++
           stLoadConst (R "np_add_cid") K_NAT_ADD_CID 7423 ++
           stLoadConst (R "np_mul_cid") K_NAT_MUL_CID 7426 ++
           stLoadConst (R "np_shl_cid") K_NAT_SHL_CID 9100 ++
           stLoadConst (R "np_shr_cid") K_NAT_SHR_CID 9110 ++
           stLoadConst (R "np_land_cid") K_NAT_LAND_CID 9140 ++
           stLoadConst (R "np_lor_cid") K_NAT_LOR_CID 9150 ++
           stLoadConst (R "np_xor_cid") K_NAT_XOR_CID 9160 ++
           [ .cmpi64 (R "ns_nz") .ugt (R "nsucc_cid") (R "c0")
           , .cmpi64 (R "ns_eq") .eq (R "a") (R "nsucc_cid")
           , .andi1 (R "is_nsucc0") (R "ns_nz") (R "ns_eq")
           , .andi1 (R "is_nsucc") (R "is_nsucc0") (R "hcnt_pos")
           , .cmpi64 (R "is_rec0") .eq (R "cd") (R "c5")
           , .andi1 (R "is_rec") (R "is_rec0") (R "hcnt_pos")
           , .cmpi64 (R "hcnt_ge2") .ugt (R "argc") (R "c1")
           , .cmpi64 (R "np_anz") .ugt (R "a") (R "c0")
           , .cmpi64 (R "np_m0") .eq (R "a") (R "np_sub_cid")
           , .cmpi64 (R "np_m1") .eq (R "a") (R "np_div_cid")
           , .cmpi64 (R "np_m2") .eq (R "a") (R "np_mod_cid")
           , .cmpi64 (R "np_m3") .eq (R "a") (R "np_pow_cid")
           , .cmpi64 (R "np_m4") .eq (R "a") (R "np_beq_cid")
           , .cmpi64 (R "np_m5") .eq (R "a") (R "np_ble_cid")
           , .ori1 (R "np_01") (R "np_m0") (R "np_m1")
           , .ori1 (R "np_23") (R "np_m2") (R "np_m3")
           , .ori1 (R "np_45") (R "np_m4") (R "np_m5")
           , .ori1 (R "np_03") (R "np_01") (R "np_23")
           , .ori1 (R "np_orig") (R "np_03") (R "np_45")
           , .cmpi64 (R "np_add") .eq (R "a") (R "np_add_cid")
           , .cmpi64 (R "np_mul") .eq (R "a") (R "np_mul_cid")
           , .ori1 (R "np_arith") (R "np_add") (R "np_mul")
           , .andi1 (R "np_fast") (R "litStream") (R "np_arith")
           , .cmpi64 (R "np_shl") .eq (R "a") (R "np_shl_cid")
           , .cmpi64 (R "np_shr") .eq (R "a") (R "np_shr_cid")
           , .ori1 (R "np_shift") (R "np_shl") (R "np_shr")
           , .ori1 (R "np_normal_op") (R "np_orig") (R "np_fast")
           , .cmpi64 (R "np_land") .eq (R "a") (R "np_land_cid")
           , .cmpi64 (R "np_lor") .eq (R "a") (R "np_lor_cid")
           , .cmpi64 (R "np_xor") .eq (R "a") (R "np_xor_cid")
           , .ori1 (R "np_and_or") (R "np_land") (R "np_lor")
           , .ori1 (R "np_bits") (R "np_and_or") (R "np_xor")
           , .ori1 (R "np_with_shift") (R "np_normal_op") (R "np_shift")
           , .ori1 (R "np_any") (R "np_with_shift") (R "np_bits")
           , .andi1 (R "is_np") (R "np_anz") (R "np_any")
           , .andi1 (R "is_nat_bin") (R "is_np") (R "hcnt_ge2")
           , .cmpi64 (R "na_nz") .ugt (R "np_add_cid") (R "c0")
           , .cmpi64 (R "nm_nz") .ugt (R "np_mul_cid") (R "c0")
           , .andi1 (R "adding") (R "na_nz") (R "np_add")
           , .andi1 (R "multiplying") (R "nm_nz") (R "np_mul")
           , .ori1 (R "binaryNat") (R "adding") (R "multiplying")
           , .andi1 (R "is_nadd") (R "binaryNat") (R "hcnt_ge2")
           , .selectI64 (R "is_np_i") (R "is_np") (R "c1") (R "c0")
           , .cmpi64 (R "not_np") .eq (R "is_np_i") (R "c0")
           , .cmpi64 (R "defKind") .eq (R "cd") (R "c2")
           , .cmpi64 (R "defBody") .ugt (R "cval") (R "c0")
           , .andi1 (R "is_defn") (R "defKind") (R "defBody")
           , .cmpi64 (R "matchesHeld") .eq (R "a") (R "held")
           , .cmpi64 (R "holdAll") .eq (R "held") (R "ccap_wc")
           , .cmpi64 (R "holdHMode") .ugt (R "held") (R "ccap_wc")
           , .selectI64 (R "h_sl_cs") (R "holdHMode") (R "a") (R "c0") ] ++
           stLoadArr (R "h_val_cs") OFF_C_HEIGHT (R "h_sl_cs") 7460 ++
           [ .subi64 (R "h_lim_cs") (R "held") (R "ccap_wc")
           , .cmpi64 (R "h_le_cs") .ult (R "h_val_cs") (R "h_lim_cs")
           , .andi1 (R "holdHeight") (R "holdHMode") (R "h_le_cs")
           , .ori1 (R "holdName0") (R "matchesHeld") (R "holdAll")
           , .ori1 (R "holdName") (R "holdName0") (R "holdHeight")
           , .andi1 (R "holdHere") (R "np_anz") (R "holdName")
           , .selectI64 (R "sameHeld") (R "holdHere") (R "c1") (R "c0")
           , .cmpi64 (R "pastHeld") .eq (R "sameHeld") (R "c0")
           , .andi1 (R "use_def") (R "is_defn") (R "pastHeld")
           , .andi1 (R "do_unfold_c") (R "use_def") (R "not_np")
           ])
      , .ifI64 (R "st_nsucc") (R "is_nsucc")
          [ .ops
              ([ .subi64 (R "ns_slot") (R "sp1") (R "c1") ] ++
               stLoadArr (R "ns_arg") OFF_WORK_D (R "ns_slot") 17400 ++
               [ .cmpi64 (R "ns_arg_th") .ugt (R "ns_arg") (R "maxCanon_cs") ])
          , .ifI64 (R "ns_arg_can") (R "ns_arg_th")
              [ .ops [ .callI64 (R "ns_am") "tlean_k_materialize_thunk" [R "st", R "ns_arg", R "termDepth"] ] ]
              (R "ns_am") [] (R "ns_arg")
          , .ops [ .callI64 (R "ns_bw") "tlean_k_whnf" [R "st", R "ns_arg_can", R "f1"] ]
          , .ops
              (stLoadArr (R "ns_btg") OFF_E_TAG (R "ns_bw") 910 ++
               stLoadArr (R "ns_bva") OFF_E_A (R "ns_bw") 920 ++
               [ .cmpi64 (R "litSucc") .eq (R "ns_btg") (R "c7")
               , .constI64 (R "succLimit") 18446744073709551615
               , .cmpi64 (R "succFits") .ult (R "ns_bva") (R "succLimit")
               , .andi1 (R "ns_blit") (R "litSucc") (R "succFits") ])
          , .ifI64 (R "ns_res") (R "ns_blit")
              [ .ops
                  [ .addi64 (R "ns_p1") (R "ns_bva") (R "c1")
                  , .callI64 (R "ns_lit") "tlean_k_rebuild" [R "st", R "c7", R "ns_p1", R "c0", R "c0"] ] ]
              (R "ns_lit")
              [ .ops [ .callI64 (R "ns_wide") "tlean_k_wide_op" [R "st", R "nsucc_cid", R "ns_bw", R "c0"] ] ]
              (R "ns_wide")
          , .ops
              ([ .cmpi64 (R "ns_ok") .ugt (R "ns_res") (R "c0")
               , .subi64 (R "ns_cnt") (R "argc") (R "c1")
               , .selectI64 (R "ns_next_cnt") (R "ns_ok") (R "ns_cnt") (R "argc")
               , .addi64 (R "ns_p1_step") (R "ns_res") (R "c1")
               , .selectI64 (R "ns_next_cur") (R "ns_ok") (R "ns_p1_step") (R "c0")
               , .addi64 (R "ns_sp") (R "sp0") (R "ns_next_cnt") ] ++
               stStoreConst K_SPINE_SP (R "ns_sp") 17410)
          ] (R "ns_next_cur")
          [ .ifI64 (R "st_rec") (R "is_rec")
              [ .ops
                  [ .callI64 (R "rec_res") "tlean_k_reduce_rec_spine"
                      [R "st", R "a", R "b", R "sp0", R "argc", R "f1"]
                  , .cmpi64 (R "rec_ok") .ugt (R "rec_res") (R "c0")
                  , .addi64 (R "rec_p1") (R "rec_res") (R "c1")
                  , .selectI64 (R "rec_step") (R "rec_ok") (R "rec_p1") (R "c0") ] ]
              (R "rec_step")
              [ .ifI64 (R "st_natbin") (R "is_nat_bin")
                  [ .ops
                      ([ .subi64 (R "nb_s0") (R "sp1") (R "c1")
                       , .subi64 (R "nb_s1") (R "sp1") (R "c2") ] ++
                       stLoadArr (R "nb_arg0_raw") OFF_WORK_D (R "nb_s0") 17540 ++
                       stLoadArr (R "nb_arg1_raw") OFF_WORK_D (R "nb_s1") 17550 ++
                       [ .cmpi64 (R "nb_a0_th") .ugt (R "nb_arg0_raw") (R "maxCanon_cs")
                       , .cmpi64 (R "nb_a1_th") .ugt (R "nb_arg1_raw") (R "maxCanon_cs") ])
                  , .ifI64 (R "nb_arg0") (R "nb_a0_th")
                      [ .ops [ .callI64 (R "nb_arg0_m") "tlean_k_materialize_thunk" [R "st", R "nb_arg0_raw", R "termDepth"] ] ]
                      (R "nb_arg0_m") [] (R "nb_arg0_raw")
                  , .ifI64 (R "nb_arg1") (R "nb_a1_th")
                      [ .ops [ .callI64 (R "nb_arg1_m") "tlean_k_materialize_thunk" [R "st", R "nb_arg1_raw", R "termDepth"] ] ]
                      (R "nb_arg1_m") [] (R "nb_arg1_raw")
                  , .ops
                      (stLoadArr (R "nb_tg0") OFF_E_TAG (R "nb_arg0") 17630 ++
                       stLoadArr (R "nb_tg1") OFF_E_TAG (R "nb_arg1") 17640 ++
                       [ .cmpi64 (R "nb_l0") .eq (R "nb_tg0") (R "c7")
                       , .cmpi64 (R "nb_l1") .eq (R "nb_tg1") (R "c7")
                       , .andi1 (R "nb_both_lit") (R "nb_l0") (R "nb_l1") ] ++
                       stLoadConst (R "nb_start") K_WH_TRIPS 9045)
                  , .ifI64 (R "nb_red") (R "holdHere")
                      [] (R "c0")
                      [ .ifI64 (R "nb_special") (R "np_m2")
                          [ .ops [ .callI64 (R "mod_power") "tlean_k_power_remainder"
                              [R "st", R "nb_arg0", R "nb_arg1", R "f1"] ] ]
                          (R "mod_power") [] (R "c0")
                      , .ops [ .cmpi64 (R "nb_pow_ok") .ugt (R "nb_special") (R "c0") ]
                      , .ifI64 (R "nb_normal") (R "nb_pow_ok") [] (R "nb_special")
                          [ .ifI64 (R "nat_result") (R "np_shift")
                              [ .ops [ .selectI64 (R "left_shift") (R "np_shl") (R "c1") (R "c0")
                                     , .callI64 (R "shifted") "tlean_k_shift"
                                         [R "st", R "c0", R "nb_arg0", R "nb_arg1", R "left_shift", R "f1"] ] ]
                              (R "shifted")
                              [ .ifI64 (R "other_nat") (R "np_bits")
                                  [ .ops [ .callI64 (R "bits_nat") "tlean_k_bit_op"
                                      [R "st", R "a", R "nb_arg0", R "nb_arg1", R "f1"] ] ]
                                  (R "bits_nat")
                                  [ .ops [ .callI64 (R "normal_nat") "tlean_k_reduce_nat_args" [R "st", R "a", R "nb_arg0", R "nb_arg1", R "f1"] ] ]
                                  (R "normal_nat") ]
                              (R "other_nat") ]
                          (R "nat_result") ]
                      (R "nb_normal")
                  , .ops
                      [ .constI64 (R "stuck_id") 18446744073709551615
                      , .cmpi64 (R "nb_is_retain") .eq (R "nb_red") (R "stuck_id")
                      , .cmpi64 (R "nb_is_zero") .eq (R "nb_red") (R "c0")
                      , .cmpi64 (R "nb_nz_ok") .ugt (R "nb_red") (R "c0")
                      , .selectI64 (R "nb_step_i") (R "nb_is_retain") (R "c0") (R "c1")
                      , .cmpi64 (R "nb_not_retain") .eq (R "nb_step_i") (R "c1")
                      , .andi1 (R "nb_red_ok") (R "nb_nz_ok") (R "nb_not_retain")
                      , .andi1 (R "nb_is_stuck") (R "nb_is_zero") (R "pastHeld") ]
                  , .ifI64 (R "st_nb_out") (R "nb_red_ok")
                      [ .ops
                          ([ .subi64 (R "nb_cnt") (R "argc") (R "c2")
                           , .addi64 (R "nb_sp") (R "sp0") (R "nb_cnt")
                           , .addi64 (R "nb_red_p1") (R "nb_red") (R "c1") ] ++
                           stStoreConst K_SPINE_SP (R "nb_sp") 17560) ]
                      (R "nb_red_p1")
                      [ .ifI64 (R "st_nb_stuck") (R "nb_is_stuck")
                          [ .ops
                              (stLoadConst (R "nb_end") K_WH_TRIPS 9050 ++
                               readScopeCode (R "nb_arg0") (R "nb_sc0") 9060 ++
                               readScopeCode (R "nb_arg1") (R "nb_sc1") 9075 ++
                               readHasFVar (R "nb_arg0") (R "nb_hf0") 9200 ++
                               readHasFVar (R "nb_arg1") (R "nb_hf1") 9210 ++
                               [ .subi64 (R "nb_d0") (R "nb_sc0") (R "c1")
                               , .subi64 (R "nb_d1") (R "nb_sc1") (R "c1")
                               , .cmpi64 (R "nb_o0") .ugt (R "nb_d0") (R "c0")
                               , .cmpi64 (R "nb_o1") .ugt (R "nb_d1") (R "c0")
                               , .cmpi64 (R "nb_fv0") .ugt (R "nb_hf0") (R "c0")
                               , .cmpi64 (R "nb_fv1") .ugt (R "nb_hf1") (R "c0")
                               , .ori1 (R "nb_open0") (R "nb_o0") (R "nb_o1")
                               , .ori1 (R "nb_open1") (R "nb_fv0") (R "nb_fv1")
                               , .ori1 (R "np_add_cmp") (R "np_add") (R "np_45")
                               , .andi1 (R "nb_open_add") (R "np_add_cmp") (R "nb_open1")
                               , .ori1 (R "nb_open") (R "nb_open0") (R "nb_open_add")
                               , .cmpi64 (R "nb_stable") .eq (R "nb_start") (R "nb_end")
                               , .ori1 (R "nb_fallback") (R "memo_fixed") (R "nb_open")
                               , .ori1 (R "nb_allowed") (R "nb_fallback") (R "nb_stable")
                               , .andi1 (R "nb_can_unf") (R "use_def") (R "nb_allowed") ])
                          , .ifI64 (R "st_nb_unf") (R "nb_can_unf")
                              [ .ops
                                  [ .callI64 (R "nb_sub") "tlean_k_e_subst_u" [R "st", R "cval", R "cup", R "b", R "termDepth"]
                                  , .addi64 (R "nb_sub_p1") (R "nb_sub") (R "c1") ] ]
                              (R "nb_sub_p1") [] (R "c0")
                          ] (R "st_nb_unf") [] (R "c0")
                      ] (R "st_nb_stuck")
                  ] (R "st_nb_out")
                  [ .ifI64 (R "st_nadd") (R "is_nadd")
                      [ .ops
                          ([ .subi64 (R "na_s0") (R "sp1") (R "c1")
                           , .subi64 (R "na_s1") (R "sp1") (R "c2") ] ++
                           stLoadArr (R "na_arg0") OFF_WORK_D (R "na_s0") 17430 ++
                           stLoadArr (R "na_arg1") OFF_WORK_D (R "na_s1") 17440 ++
                           [ .cmpi64 (R "na_a0_th") .ugt (R "na_arg0") (R "maxCanon_cs")
                           , .cmpi64 (R "na_a1_th") .ugt (R "na_arg1") (R "maxCanon_cs") ])
                      , .ifI64 (R "na_a0_can") (R "na_a0_th")
                          [ .ops [ .callI64 (R "na_a0_m") "tlean_k_materialize_thunk" [R "st", R "na_arg0", R "termDepth"] ] ]
                          (R "na_a0_m") [] (R "na_arg0")
                      , .ifI64 (R "na_a1_can") (R "na_a1_th")
                          [ .ops [ .callI64 (R "na_a1_m") "tlean_k_materialize_thunk" [R "st", R "na_arg1", R "termDepth"] ] ]
                          (R "na_a1_m") [] (R "na_arg1")
                      , .ops
                          [ .callI64 (R "na_aw") "tlean_k_whnf" [R "st", R "na_a0_can", R "f1"]
                          , .callI64 (R "na_bw") "tlean_k_whnf" [R "st", R "na_a1_can", R "f1"] ]
                      , .ops
                          (stLoadArr (R "na_atg") OFF_E_TAG (R "na_aw") 940 ++
                           stLoadArr (R "na_ava") OFF_E_A (R "na_aw") 950 ++
                           stLoadArr (R "na_btg") OFF_E_TAG (R "na_bw") 960 ++
                           stLoadArr (R "na_bva") OFF_E_A (R "na_bw") 970 ++
                           [ .cmpi64 (R "na_alit") .eq (R "na_atg") (R "c7")
                           , .cmpi64 (R "na_blit") .eq (R "na_btg") (R "c7")
                           , .andi1 (R "bothLits") (R "na_alit") (R "na_blit")
                           , .constI64 (R "maxWord") 18446744073709551615
                           , .cmpi64 (R "bZero") .eq (R "na_bva") (R "c0")
                           , .selectI64 (R "divisor") (R "bZero") (R "c1") (R "na_bva")
                           , .divui64 (R "mulBound") (R "maxWord") (R "divisor")
                           , .subi64 (R "addBound") (R "maxWord") (R "na_bva")
                           , .selectI64 (R "bound") (R "multiplying") (R "mulBound") (R "addBound")
                           , .cmpi64 (R "tooLarge") .ugt (R "na_ava") (R "bound")
                           , .selectI64 (R "overflow") (R "tooLarge") (R "c1") (R "c0")
                           , .cmpi64 (R "fits") .eq (R "overflow") (R "c0")
                           , .andi1 (R "na_both") (R "bothLits") (R "fits") ])
                      , .ifI64 (R "na_res") (R "na_both")
                          [ .ops
                              [ .addi64 (R "natSum") (R "na_ava") (R "na_bva")
                              , .mulI64 (R "natProduct") (R "na_ava") (R "na_bva")
                              , .selectI64 (R "na_sum") (R "multiplying") (R "natProduct") (R "natSum")
                              , .callI64 (R "na_lit") "tlean_k_rebuild" [R "st", R "c7", R "na_sum", R "c0", R "c0"] ] ]
                          (R "na_lit")
                          [ .ops
                              [ .cmpi64 (R "na_zero") .eq (R "na_bva") (R "c0")
                              , .cmpi64 (R "na_one") .eq (R "na_bva") (R "c1")
                              , .selectI64 (R "na_isLit") (R "na_alit") (R "c1") (R "c0")
                              , .cmpi64 (R "na_symbolic") .eq (R "na_isLit") (R "c0")
                              , .andi1 (R "na_lhs") (R "adding") (R "na_symbolic")
                              , .andi1 (R "na_step") (R "na_lhs") (R "na_blit")
                              , .cmpi64 (R "na_enabled") .ugt (R "nsucc_cid") (R "c0")
                              , .andi1 (R "na_ok") (R "na_step") (R "na_enabled") ]
                          , .ifI64 (R "na_open") (R "na_ok")
                              [ .ifI64 (R "na_zres") (R "na_zero")
                                  [] (R "na_aw")
                                  [ .ifI64 (R "na_1res") (R "na_one")
                                      [ .ops
                                          [ .callI64 (R "na_succ") "tlean_k_rebuild" [R "st", R "c2", R "nsucc_cid", R "c0", R "c0"]
                                          , .callI64 (R "na_res1") "tlean_k_rebuild" [R "st", R "c3", R "na_succ", R "na_aw", R "c0"] ] ]
                                      (R "na_res1")
                                      [ .ops
                                          [ .subi64 (R "na_bm1") (R "na_bva") (R "c1")
                                          , .callI64 (R "na_lm1") "tlean_k_rebuild" [R "st", R "c7", R "na_bm1", R "c0", R "c0"]
                                          , .callI64 (R "na_ac") "tlean_k_rebuild" [R "st", R "c2", R "np_add_cid", R "c0", R "c0"]
                                          , .callI64 (R "na_a1") "tlean_k_rebuild" [R "st", R "c3", R "na_ac", R "na_aw", R "c0"]
                                          , .callI64 (R "na_a2") "tlean_k_rebuild" [R "st", R "c3", R "na_a1", R "na_lm1", R "c0"]
                                          , .callI64 (R "na_sc") "tlean_k_rebuild" [R "st", R "c2", R "nsucc_cid", R "c0", R "c0"]
                                          , .callI64 (R "na_resk") "tlean_k_rebuild" [R "st", R "c3", R "na_sc", R "na_a2", R "c0"] ] ]
                                      (R "na_resk")
                                  ] (R "na_1res")
                              ] (R "na_zres") [] (R "c0")
                          ] (R "na_open")
                      , .ops
                          ([ .cmpi64 (R "na_rok") .ugt (R "na_res") (R "c0")
                           , .subi64 (R "na_cnt") (R "argc") (R "c2")
                           , .selectI64 (R "na_ncnt") (R "na_rok") (R "na_cnt") (R "argc")
                           , .addi64 (R "na_p1") (R "na_res") (R "c1")
                           , .selectI64 (R "na_ncur") (R "na_rok") (R "na_p1") (R "c0")
                           , .addi64 (R "na_sp") (R "sp0") (R "na_ncnt") ] ++
                           stStoreConst K_SPINE_SP (R "na_sp") 17450)
                      ] (R "na_ncur")
                      [ .ops
                          (stLoadConst (R "brec_cid") K_BOOL_REC_CID 980 ++
                           stLoadConst (R "qind_cid") K_QUOT_IND_CID 7450 ++
                           stLoadConst (R "qlift_cid") K_QUOT_LIFT_CID 110 ++
                           stLoadConst (R "qmk_cid") K_QUOT_MK_CID 120 ++
                           [ .constI64 (R "c4_k") 4, .constI64 (R "c5_k") 5, .constI64 (R "c6_k") 6
                           , .cmpi64 (R "hcnt_ge4") .ugt (R "argc") (R "c3")
                           , .cmpi64 (R "hcnt_ge5") .ugt (R "argc") (R "c4_k")
                           , .cmpi64 (R "hcnt_ge6") .ugt (R "argc") (R "c5_k")
                           , .cmpi64 (R "brec_nz") .ugt (R "brec_cid") (R "c0")
                           , .cmpi64 (R "brec_eq") .eq (R "a") (R "brec_cid")
                           , .andi1 (R "br1") (R "brec_nz") (R "brec_eq")
                           , .andi1 (R "is_brec") (R "br1") (R "hcnt_ge4")
                           , .cmpi64 (R "ql_nz") .ugt (R "qlift_cid") (R "c0")
                           , .cmpi64 (R "ql_eq") .eq (R "a") (R "qlift_cid")
                           , .andi1 (R "ql1") (R "ql_nz") (R "ql_eq")
                           , .andi1 (R "is_qlift") (R "ql1") (R "hcnt_ge6")
                           , .cmpi64 (R "qi_nz") .ugt (R "qind_cid") (R "c0")
                           , .cmpi64 (R "qi_eq") .eq (R "a") (R "qind_cid")
                           , .andi1 (R "qi1") (R "qi_nz") (R "qi_eq")
                           , .andi1 (R "is_qind") (R "qi1") (R "hcnt_ge5")
                           , .ori1 (R "quot_elim") (R "is_qlift") (R "is_qind") ])
                      , .ifI64 (R "st_brec") (R "is_brec")
                          [ .ops
                              ([ .subi64 (R "br_s1") (R "sp1") (R "c2")
                               , .subi64 (R "br_s2") (R "sp1") (R "c3")
                               , .subi64 (R "br_s3") (R "sp1") (R "c4_k") ] ++
                               stLoadArr (R "br_f") OFF_WORK_D (R "br_s1") 17460 ++
                               stLoadArr (R "br_t") OFF_WORK_D (R "br_s2") 17470 ++
                               stLoadArr (R "br_m") OFF_WORK_D (R "br_s3") 17480 ++
                               [ .cmpi64 (R "br_m_th") .ugt (R "br_m") (R "maxCanon_cs") ])
                          , .ifI64 (R "br_m_can") (R "br_m_th")
                              [ .ops [ .callI64 (R "br_m_m") "tlean_k_materialize_thunk" [R "st", R "br_m", R "termDepth"] ] ]
                              (R "br_m_m") [] (R "br_m")
                          , .ops [ .callI64 (R "bcw") "tlean_k_whnf" [R "st", R "br_m_can", R "f1"] ]
                          , .ops
                              (stLoadArr (R "bc_tg") OFF_E_TAG (R "bcw") 990 ++
                               stLoadArr (R "bc_a") OFF_E_A (R "bcw") 1000 ++
                               stLoadConst (R "bf_cid") K_BOOL_FALSE_CID 1010 ++
                               stLoadConst (R "bt_cid") K_BOOL_TRUE_CID 1020 ++
                               [ .cmpi64 (R "bc_is_c") .eq (R "bc_tg") (R "c2")
                               , .cmpi64 (R "bc_eq_f") .eq (R "bc_a") (R "bf_cid")
                               , .cmpi64 (R "bc_eq_t") .eq (R "bc_a") (R "bt_cid")
                               , .andi1 (R "is_bf") (R "bc_is_c") (R "bc_eq_f")
                               , .andi1 (R "is_bt") (R "bc_is_c") (R "bc_eq_t")
                               , .ori1 (R "br_hit") (R "is_bf") (R "is_bt")
                               , .selectI64 (R "br_val") (R "is_bf") (R "br_f") (R "br_t")
                               , .subi64 (R "br_cnt") (R "argc") (R "c4_k")
                               , .selectI64 (R "br_ncnt") (R "br_hit") (R "br_cnt") (R "argc")
                               , .addi64 (R "br_sp") (R "sp0") (R "br_ncnt") ] ++
                               stStoreConst K_SPINE_SP (R "br_sp") 17490)
                          , .ifI64 (R "br_ncur") (R "br_hit")
                              [ .ops [ .cmpi64 (R "br_v_th") .ugt (R "br_val") (R "maxCanon_cs") ]
                              , .ifI64 (R "br_step") (R "br_v_th")
                                  [ .ops [ .callI64 (R "br_unp") "tlean_k_wenv_unpack" [R "st", R "br_val"] ] ]
                                  (R "br_unp")
                                  [ .ops [ .addi64 (R "br_p1") (R "br_val") (R "c1") ] ]
                                  (R "br_p1") ]
                              (R "br_step") [] (R "c0")
                          ] (R "br_ncur")
                          [ .ifI64 (R "st_quot") (R "quot_elim")
                              [ .ops
                                  ([ .selectI64 (R "q_pop") (R "is_qind") (R "c5_k") (R "c6_k")
                                   , .subi64 (R "q_min_s") (R "sp1") (R "c4_k")
                                   , .subi64 (R "q_maj_s") (R "sp1") (R "q_pop") ] ++
                                   stLoadArr (R "q_minor") OFF_WORK_D (R "q_min_s") 17570 ++
                                   stLoadArr (R "q_maj") OFF_WORK_D (R "q_maj_s") 17580 ++
                                   [ .cmpi64 (R "q_maj_th") .ugt (R "q_maj") (R "maxCanon_cs") ])
                              , .ifI64 (R "q_maj_can") (R "q_maj_th")
                                  [ .ops [ .callI64 (R "q_maj_m") "tlean_k_materialize_thunk" [R "st", R "q_maj", R "termDepth"] ] ]
                                  (R "q_maj_m") [] (R "q_maj")
                              , .ops [ .callI64 (R "majw") "tlean_k_whnf" [R "st", R "q_maj_can", R "f1"] ]
                              , .ops
                                  (stLoadArr (R "m_tg") OFF_E_TAG (R "majw") 270 ++
                                   stLoadArr (R "m_a") OFF_E_A (R "majw") 280 ++
                                   stLoadArr (R "m_b") OFF_E_B (R "majw") 290 ++
                                   [ .cmpi64 (R "m_is_app") .eq (R "m_tg") (R "c3")
                                   , .selectI64 (R "safe_ma") (R "m_is_app") (R "m_a") (R "c0") ] ++
                                   stLoadArr (R "ma_tg") OFF_E_TAG (R "safe_ma") 300 ++
                                   stLoadArr (R "ma_a") OFF_E_A (R "safe_ma") 310 ++
                                   [ .cmpi64 (R "ma_is_app") .eq (R "ma_tg") (R "c3")
                                   , .selectI64 (R "safe_ma2") (R "ma_is_app") (R "ma_a") (R "c0") ] ++
                                   stLoadArr (R "ma2_tg") OFF_E_TAG (R "safe_ma2") 320 ++
                                   stLoadArr (R "ma2_a") OFF_E_A (R "safe_ma2") 330 ++
                                   [ .cmpi64 (R "ma2_is_app") .eq (R "ma2_tg") (R "c3")
                                   , .selectI64 (R "safe_ma3") (R "ma2_is_app") (R "ma2_a") (R "c0") ] ++
                                   stLoadArr (R "ma3_tg") OFF_E_TAG (R "safe_ma3") 340 ++
                                   stLoadArr (R "ma3_a") OFF_E_A (R "safe_ma3") 350 ++
                                   [ .cmpi64 (R "ma3_cst") .eq (R "ma3_tg") (R "c2")
                                   , .cmpi64 (R "ma3_qmk") .eq (R "ma3_a") (R "qmk_cid")
                                   , .andi1 (R "qm1") (R "m_is_app") (R "ma_is_app")
                                   , .andi1 (R "qm2") (R "ma2_is_app") (R "ma3_cst")
                                   , .andi1 (R "qm12") (R "qm1") (R "qm2")
                                   , .andi1 (R "is_qmk") (R "qm12") (R "ma3_qmk")
                                   , .subi64 (R "q_m1") (R "q_pop") (R "c1")
                                   , .subi64 (R "q_cnt") (R "argc") (R "q_m1")
                                   , .subi64 (R "q_dst") (R "q_cnt") (R "c1")
                                   , .addi64 (R "q_slot") (R "sp0") (R "q_dst")
                                   , .addi64 (R "q_sp") (R "sp0") (R "q_cnt") ])
                              , .ifI64 (R "st_qmk") (R "is_qmk")
                                  [ .ops
                                      (stStoreArr OFF_WORK_D (R "q_slot") (R "m_b") 17590 ++
                                       stStoreConst K_SPINE_SP (R "q_sp") 17600 ++
                                       [ .cmpi64 (R "q_min_th") .ugt (R "q_minor") (R "maxCanon_cs") ])
                                  , .ifI64 (R "q_step") (R "q_min_th")
                                      [ .ops [ .callI64 (R "q_unp") "tlean_k_wenv_unpack" [R "st", R "q_minor"] ] ]
                                      (R "q_unp")
                                      [ .ops [ .addi64 (R "q_min_p1") (R "q_minor") (R "c1") ] ]
                                      (R "q_min_p1") ]
                                  (R "q_step") [] (R "c0")
                              ] (R "st_qmk")
                              [ .ifI64 (R "st_def") (R "do_unfold_c")
                                  [ .ops
                                      [ .callI64 (R "dsub") "tlean_k_e_subst_u" [R "st", R "cval", R "cup", R "b", R "termDepth"]
                                      , .addi64 (R "dsub_p1") (R "dsub") (R "c1") ] ]
                                  (R "dsub_p1") [] (R "c0")
                              ] (R "st_def")
                          ] (R "st_quot")
                      ] (R "st_brec")
                  ] (R "st_nadd")
              ] (R "st_natbin")
          ] (R "st_rec")
      ]
  }

/-- Materialize expression `e` under the Wave 8-2 delayed local environment
    stored in `OFF_WORK_C[0 .. envLen - 1]` (where `OFF_WORK_C[envLen - 1]`
    corresponds to `BVar 0`, ..., `OFF_WORK_C[0]` corresponds to `BVar (envLen - 1)`).
    Handles closed (`scopeCode == 1`), `BVar`, single-binding (`envLen == 1` or
    `scopeCode == 2`), and general batch substitution via `tlean_k_e_many_work`.
    Kept out-of-line so `tlean_k_whnf` maintains a small stack frame. -/
def lowerKernelEnvSubst : MLIRFunc :=
  { name := "tlean_k_env_subst"
    params := [(R "st", .ptr), (R "e", .i64), (R "envLen", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "ecap") E_CAP
          , .constI64 (R "maxCanon_es") THUNK_MAX_CANON
          , .cmpi64 (R "ez") .eq (R "e") (R "c0")
          , .cmpi64 (R "elz") .eq (R "envLen") (R "c0")
          , .ori1 (R "noop") (R "ez") (R "elz") ]
      , .ifI64 (R "res") (R "noop")
          [] (R "e")
          [ .ops
              ([ .cmpi64 (R "e_ok") .ult (R "e") (R "ecap")
               , .selectI64 (R "e_slot") (R "e_ok") (R "e") (R "c0") ] ++
               stLoadExprWord (R "w0") 0 (R "e_slot") 10 ++
               [ .constI64 (R "tmask") E_TAG_MASK
               , .constI64 (R "sshift") E_SCOPE_SHIFT
               , .andi64 (R "tg") (R "w0") (R "tmask")
               , .shrui64 (R "sc") (R "w0") (R "sshift")
               , .cmpi64 (R "sc1") .eq (R "sc") (R "c1")
               , .andi1 (R "is_closed") (R "e_ok") (R "sc1") ])
          , .ifI64 (R "r_cl") (R "is_closed")
              [] (R "e")
              [ .ops
                  [ .cmpi64 (R "is_bv0") .eq (R "tg") (R "c0")
                  , .andi1 (R "is_bv") (R "e_ok") (R "is_bv0") ]
              , .ifI64 (R "r_bv") (R "is_bv")
                  [ .ops
                      (stLoadArr (R "bvi") OFF_E_A (R "e_slot") 20 ++
                       [ .cmpi64 (R "in_env") .ult (R "bvi") (R "envLen") ])
                  , .ifI64 (R "bv_out") (R "in_env")
                      [ .ops
                          ([ .subi64 (R "em1") (R "envLen") (R "c1")
                           , .subi64 (R "eslot") (R "em1") (R "bvi") ] ++
                           stLoadArr (R "eval") OFF_WORK_C (R "eslot") 30 ++
                           [ .cmpi64 (R "eval_th") .ugt (R "eval") (R "maxCanon_es") ])
                      , .ifI64 (R "eval_out") (R "eval_th")
                          [ .ops [ .callI64 (R "eval_m") "tlean_k_materialize_thunk" [R "st", R "eval", R "fuel"] ] ]
                          (R "eval_m") [] (R "eval") ]
                      (R "eval_out")
                      [ .ops
                          [ .subi64 (R "bvi_sh") (R "bvi") (R "envLen")
                          , .callI64 (R "nbv") "tlean_k_rebuild" [R "st", R "c0", R "bvi_sh", R "c0", R "c0"] ] ]
                      (R "nbv")
                  ]
                  (R "bv_out")
                  [ .ops
                      [ .cmpi64 (R "el1") .eq (R "envLen") (R "c1")
                      , .cmpi64 (R "sc20") .eq (R "sc") (R "c2")
                      , .andi1 (R "sc2") (R "e_ok") (R "sc20")
                      , .ori1 (R "use_one") (R "el1") (R "sc2") ]
                  , .ifI64 (R "r_sub") (R "use_one")
                      [ .ops
                          ([ .subi64 (R "last_i") (R "envLen") (R "c1") ] ++
                           stLoadArr (R "v0_raw") OFF_WORK_C (R "last_i") 40 ++
                           [ .cmpi64 (R "v0_th") .ugt (R "v0_raw") (R "maxCanon_es") ])
                      , .ifI64 (R "v0") (R "v0_th")
                          [ .ops [ .callI64 (R "v0_m") "tlean_k_materialize_thunk" [R "st", R "v0_raw", R "fuel"] ] ]
                          (R "v0_m") [] (R "v0_raw")
                      , .ops
                          [ .callI64 (R "s1") "tlean_k_e_inst" [R "st", R "e", R "v0", R "c0", R "fuel"] ] ]
                      (R "s1")
                      [ .ops
                          [ .cmpi64 (R "es_sc1") .ugt (R "sc") (R "c1")
                          , .andi1 (R "es_sck") (R "e_ok") (R "es_sc1")
                          , .subi64 (R "es_need0") (R "sc") (R "c1")
                          , .cmpi64 (R "es_nlt") .ult (R "es_need0") (R "envLen")
                          , .andi1 (R "es_trim") (R "es_sck") (R "es_nlt")
                          , .selectI64 (R "es_len") (R "es_trim") (R "es_need0") (R "envLen")
                          , .subi64 (R "es_off") (R "envLen") (R "es_len") ]
                      , .whileStmts "env_mat" [R "es_off"]
                          [R "emi"]
                          [ .cmpi64 (R "emi_lt") .ult (R "emi") (R "envLen") ]
                          (R "emi_lt")
                          [R "bemi"]
                          [ .ops
                              (stLoadArr (R "emv") OFF_WORK_C (R "bemi") 42 ++
                               [ .cmpi64 (R "emv_th") .ugt (R "emv") (R "maxCanon_es") ])
                          , .ifI64 (R "em_done") (R "emv_th")
                              [ .ops
                                  ([ .callI64 (R "emv_m") "tlean_k_materialize_thunk" [R "st", R "emv", R "fuel"] ] ++
                                   stStoreArr OFF_WORK_C (R "bemi") (R "emv_m") 46) ]
                              (R "c0") [] (R "c0")
                          , .ops [ .addi64 (R "bemi1") (R "bemi") (R "c1") ] ]
                          [R "bemi1"]
                      , .whileI64 "env_cp" [R "c0"]
                          [R "ci"]
                          [ .cmpi64 (R "ci_lt") .ult (R "ci") (R "es_len") ]
                          (R "ci_lt")
                          [R "bci"]
                          ([ .addi64 (R "bsrc") (R "es_off") (R "bci") ] ++
                           stLoadArr (R "cv") OFF_WORK_C (R "bsrc") 50 ++
                           stStoreArr OFF_WORK_A (R "bci") (R "cv") 60 ++
                           [ .addi64 (R "bci1") (R "bci") (R "c1") ])
                          [R "bci1"]
                      , .ops
                          [ .callI64 (R "sn") "tlean_k_e_many_work"
                              [R "st", R "e", R "es_len", R "c0", R "fuel", R "c0"] ] ]
                      (R "sn")
                  ]
                  (R "r_sub")
              ]
              (R "r_bv")
          ]
          (R "r_cl")
      ]
  }

/-- Wrap the core `wh_loop` in `OFF_WH_E` 2-way lazy lookup/store for
    `tlean_k_whnf`, or skip caching completely for `tlean_k_seek` (`seek = true`). -/
private def wrapWhnfCache (seek : Bool) (cache : Reg) (core : List MLIRStmt) : List MLIRStmt :=
  if seek then
    [ .ops
        (stLoadConst (R "memo_limit_eff") K_EXPORT_MASK 1042 ++
         [ .constI64 (R "lowBits") (typeMemoBase - 1) ]) ] ++
    core
  else
    [ .ops
        ([ .cmpi64 (R "w_can_c") .eq cache (R "c1")
         , .constI64 (R "whShort") 2047
         , .constI64 (R "whMid") 8191
         , .constI64 (R "memo_full") WH_MASK
         , .constI64 (R "memo_base") K_EXPORT_MASK
         , .gepI64 (R "memo_addr") (R "st") (R "memo_base")
         , .loadI64Ptr (R "memo_limit") (R "memo_addr")
         , .constI64 (R "streamMaskMax") (WH_STREAM_CAP - 1)
         , .cmpi64 (R "exp_nz") .ugt (R "memo_limit") (R "c0")
         , .cmpi64 (R "exp_lt") .ult (R "memo_limit") (R "streamMaskMax")
         , .andi1 (R "exp_0") (R "exp_nz") (R "exp_lt") ])
    , .ifI64 (R "memo_limit_eff") (R "exp_0")
        [ .ops
            (stLoadConst (R "enext_exp") K_ENEXT 1045 ++
             [ .constI64 (R "expThresh") 65536
             , .constI64 (R "scrBaseW") E_SCRATCH_BASE
             , .cmpi64 (R "enext_in_scr") .ult (R "enext_exp") (R "scrBaseW")
             , .subi64 (R "enext_scr_diff") (R "enext_exp") (R "scrBaseW")
             , .selectI64 (R "enext_live") (R "enext_in_scr") (R "enext_exp") (R "enext_scr_diff")
             , .cmpi64 (R "exp_ge") .ult (R "enext_live") (R "expThresh")
             , .selectI64 (R "exp_ge_i") (R "exp_ge") (R "c0") (R "c1")
             , .cmpi64 (R "exp_big") .eq (R "exp_ge_i") (R "c1")
             , .selectI64 (R "m_exp_v") (R "exp_big") (R "streamMaskMax") (R "memo_limit") ] ++
             stStoreConst K_EXPORT_MASK (R "m_exp_v") 1048) ]
        (R "m_exp_v") [] (R "memo_limit")
    , .ops
        ([ .cmpi64 (R "memo_fixed") .eq (R "memo_limit_eff") (R "c0")
         , .cmpi64 (R "memo_stream") .ugt (R "memo_limit_eff") (R "c0")
         , .constI64 (R "scrBaseM1") (E_SCRATCH_BASE - 1)
         , .constI64 (R "scrL2End") (E_SCRATCH_BASE + L2_SCRATCH_WH_CAP)
         , .cmpi64 (R "e_is_scr0") .ugt (R "e") (R "scrBaseM1")
         , .cmpi64 (R "e_lt_l2") .ult (R "e") (R "scrL2End")
         , .andi1 (R "e_in_l2") (R "e_is_scr0") (R "e_lt_l2")
         , .andi1 (R "use_l2_scr") (R "memo_stream") (R "e_in_l2")
         , .cmpi64 (R "isShort") .eq (R "memo_limit_eff") (R "whShort")
         , .cmpi64 (R "isMid") .eq (R "memo_limit_eff") (R "whMid")
         , .ori1 (R "smallTable") (R "isShort") (R "isMid")
         , .selectI64 (R "maxMask") (R "memo_fixed") (R "memo_full") (R "streamMaskMax")
         , .selectI64 (R "wmask") (R "smallTable") (R "memo_limit_eff") (R "maxMask")
         , .shrui64 (R "wmask2") (R "wmask") (R "c1")
         , .andi64 (R "wbucket") (R "e") (R "wmask2")
         , .shli64 (R "wslot0") (R "wbucket") (R "c1") ] ++
         stLoadConst (R "whStart") K_WH_TRIPS 9020 ++
         stLoadConst (R "whDexStart") K_DEQ_EXHAUST 9025 ++
         stLoadConst (R "wh_gen") K_SU_GEN 1050 ++
         [ .constI64 (R "memoRowWidth") resultWords
         , .constI64 (R "l2RowWidth") L2_SCRATCH_WH_STRIDE
         , .constI64 (R "offWhE") OFF_WH_E
         , .constI64 (R "offStreamWh") OFF_STREAM_WH
         , .constI64 (R "offL2Scr") OFF_L2_SCRATCH_WH
         , .constI64 (R "l2BktMask") L2_SCRATCH_WH_BUCKETS_MASK
         , .mulI64 (R "rowDelta0") (R "wslot0") (R "memoRowWidth")
         , .selectI64 (R "streamAbsBase") (R "memo_fixed") (R "offWhE") (R "offStreamWh")
         , .addi64 (R "streamAbs0") (R "streamAbsBase") (R "rowDelta0")
         , .andi64 (R "l2Bkt") (R "e") (R "l2BktMask")
         , .shli64 (R "l2Delta0") (R "l2Bkt") (R "c3")
         , .addi64 (R "l2Abs0") (R "offL2Scr") (R "l2Delta0")
         , .selectI64 (R "memoRowIndex0") (R "use_l2_scr") (R "l2Abs0") (R "streamAbs0")
         , .selectI64 (R "rowWidthEff") (R "use_l2_scr") (R "l2RowWidth") (R "memoRowWidth")
         , .addi64 (R "memoRowIndex1") (R "memoRowIndex0") (R "rowWidthEff")
         , .gepI64 (R "wh_p0") (R "st") (R "memoRowIndex0") ] ++
         stLoadRowWord (R "wce0") (R "wh_p0") 0 1061 ++
         stLoadRowWord (R "wcgn0") (R "wh_p0") 1 1062 ++
         stLoadRowWord (R "wTagged0") (R "wh_p0") 2 1063 ++
         [ .cmpi64 (R "wg_nz") .ugt (R "wh_gen") (R "c0")
         , .constI64 (R "lowBits") (typeMemoBase - 1)
         , .selectI64 (R "not_l2_i") (R "use_l2_scr") (R "c0") (R "c1")
         , .cmpi64 (R "not_l2_scr") .eq (R "not_l2_i") (R "c1")
         , .andi1 (R "wa1") (R "w_can_c") (R "wg_nz")
         , .cmpi64 (R "wh_g0_cur") .eq (R "wcgn0") (R "wh_gen")
         , .cmpi64 (R "wh_g0_perm0") .eq (R "wcgn0") (R "c1")
         , .andi1 (R "wh_g0_perm") (R "wh_g0_perm0") (R "not_l2_scr")
         , .ori1 (R "wh_g0") (R "wh_g0_cur") (R "wh_g0_perm")
         , .cmpi64 (R "wh_e0") .eq (R "wce0") (R "e")
         , .andi64 (R "wcrs0") (R "wTagged0") (R "lowBits")
         , .shrui64 (R "recorded0") (R "wTagged0") (R "f32")
         , .cmpi64 (R "whole0") .eq (R "recorded0") (R "c0")
         , .cmpi64 (R "equalFuel0") .eq (R "recorded0") (R "fuel")
         , .ori1 (R "permits0") (R "whole0") (R "equalFuel0")
         , .cmpi64 (R "whPos0") .ugt (R "wcrs0") (R "c0")
         , .andi1 (R "wh_r0") (R "whPos0") (R "permits0")
         , .andi1 (R "wa20") (R "wh_g0") (R "wh_e0")
         , .andi1 (R "wa30") (R "wa1") (R "wa20")
         , .andi1 (R "wh_hit0") (R "wa30") (R "wh_r0") ])
    , .ifI64 (R "wcache") (R "wh_hit0")
        [ .ifI64 (R "reuse0") (R "whole0")
            [] (R "wcrs0")
            [ .ops
                ([ .constI64 (R "whMax0") typeMemoBase
                 , .cmpi64 (R "canMark0") .ult (R "whStart") (R "whMax0")
                 , .addi64 (R "oneMore0") (R "whStart") (R "c1")
                 , .selectI64 (R "mark0") (R "canMark0") (R "oneMore0") (R "whStart") ] ++
                 stStoreConst K_WH_TRIPS (R "mark0") 9042) ] (R "wcrs0") ]
        (R "reuse0")
        [ .ops
            ([ .gepI64 (R "wh_p1") (R "wh_p0") (R "rowWidthEff") ] ++
             stLoadRowWord (R "wce1") (R "wh_p1") 0 2061 ++
             stLoadRowWord (R "wcgn1") (R "wh_p1") 1 2062 ++
             stLoadRowWord (R "wTagged1") (R "wh_p1") 2 2063 ++
             [ .cmpi64 (R "wh_g1_cur") .eq (R "wcgn1") (R "wh_gen")
             , .cmpi64 (R "wh_g1_perm0") .eq (R "wcgn1") (R "c1")
             , .andi1 (R "wh_g1_perm") (R "wh_g1_perm0") (R "not_l2_scr")
             , .ori1 (R "wh_g1") (R "wh_g1_cur") (R "wh_g1_perm")
             , .cmpi64 (R "wh_e1") .eq (R "wce1") (R "e")
             , .andi64 (R "wcrs1") (R "wTagged1") (R "lowBits")
             , .shrui64 (R "recorded1") (R "wTagged1") (R "f32")
             , .cmpi64 (R "whole1") .eq (R "recorded1") (R "c0")
             , .cmpi64 (R "equalFuel1") .eq (R "recorded1") (R "fuel")
             , .ori1 (R "permits1") (R "whole1") (R "equalFuel1")
             , .cmpi64 (R "whPos1") .ugt (R "wcrs1") (R "c0")
             , .andi1 (R "wh_r1") (R "whPos1") (R "permits1")
             , .andi1 (R "wa21") (R "wh_g1") (R "wh_e1")
             , .andi1 (R "wa31") (R "wa1") (R "wa21")
             , .andi1 (R "wh_hit1") (R "wa31") (R "wh_r1") ])
        , .ifI64 (R "wcache1") (R "wh_hit1")
            [ .ifI64 (R "reuse1") (R "whole1")
                [] (R "wcrs1")
                [ .ops
                    ([ .constI64 (R "whMax") typeMemoBase
                     , .cmpi64 (R "canMark") .ult (R "whStart") (R "whMax")
                     , .addi64 (R "oneMore") (R "whStart") (R "c1")
                     , .selectI64 (R "mark") (R "canMark") (R "oneMore") (R "whStart") ] ++
                     stStoreConst K_WH_TRIPS (R "mark") 9040) ] (R "wcrs1") ]
            (R "reuse1")
            (core ++
             [ .ops
                 (stLoadConst (R "wh_kerr") K_ERR 1090 ++
                  stLoadConst (R "whFinish") K_WH_TRIPS 9030 ++
                  stLoadConst (R "whDexFinish") K_DEQ_EXHAUST 9035 ++
                  [ .constI64 (R "whLimit") typeMemoBase
                  , .constI64 (R "wh_tbit") THUNK_BIT
                  , .cmpi64 (R "within") .ult (R "whStart") (R "whLimit")
                  , .cmpi64 (R "stable") .eq (R "whStart") (R "whFinish")
                  , .cmpi64 (R "dexStable") .eq (R "whDexStart") (R "whDexFinish")
                  , .andi1 (R "tripsAndDex") (R "stable") (R "dexStable")
                  , .andi1 (R "complete") (R "within") (R "tripsAndDex")
                  , .cmpi64 (R "wcomp_ok") .ugt (R "r_let") (R "c0")
                  , .cmpi64 (R "wcomp_can") .ult (R "r_let") (R "wh_tbit")
                  , .cmpi64 (R "wke_0") .eq (R "wh_kerr") (R "c0")
                  , .andi1 (R "wst0") (R "wa1") (R "wcomp_ok")
                  , .andi1 (R "wst1") (R "wst0") (R "wcomp_can")
                  , .andi1 (R "cleanStore") (R "wst1") (R "wke_0")
                  , .cmpi64 (R "fuelFits") .ult (R "fuel") (R "whLimit")
                  , .ori1 (R "l2DexOk") (R "not_l2_scr") (R "dexStable")
                  , .andi1 (R "wdo_st0") (R "cleanStore") (R "fuelFits")
                  , .andi1 (R "wdo_st") (R "wdo_st0") (R "l2DexOk")
                  , .selectI64 (R "tagBudget") (R "complete") (R "c0") (R "fuel")
                  , .shli64 (R "highBudget") (R "tagBudget") (R "f32")
                  , .addi64 (R "packedHead") (R "highBudget") (R "r_let") ])
             , .ifI64 (R "wcache_miss") (R "wdo_st")
                 [ .ops
                     (stLoadConst (R "wh_cm") K_COMMITTED_MARK 2190 ++
                      [ .cmpi64 (R "wh_e_lt") .ult (R "e") (R "wh_cm")
                      , .cmpi64 (R "wh_r_lt") .ult (R "r_let") (R "wh_cm")
                      , .andi1 (R "wh_er_lt") (R "wh_e_lt") (R "wh_r_lt") ])
                 , .ifI64 (R "wh_st_gen") (R "wh_er_lt")
                     [ .ops
                         (readHasFVar (R "e") (R "wh_e_fv") 2210 ++
                          readHasFVar (R "r_let") (R "wh_r_fv") 2220 ++
                          [ .cmpi64 (R "wh_e_nfv") .eq (R "wh_e_fv") (R "c0")
                          , .cmpi64 (R "wh_r_nfv") .eq (R "wh_r_fv") (R "c0")
                          , .andi1 (R "wh_nfv") (R "wh_e_nfv") (R "wh_r_nfv")
                          , .selectI64 (R "wh_g_p") (R "wh_nfv") (R "c1") (R "wh_gen") ]) ]
                     (R "wh_g_p") [] (R "wh_gen")
                 , .ops
                     ([ .andi1 (R "wh_same0") (R "wh_g0") (R "wh_e0")
                      , .andi1 (R "wh_same1") (R "wh_g1") (R "wh_e1") ] ++
                      twoWayRowSelect (R "wh_gen") (R "c1") (R "wcgn0") (R "wcrs0") (R "wcgn1") (R "wcrs1")
                        (R "memoRowIndex0") (R "memoRowIndex1") (R "e") (R "wstoreRow_tw") 2090 ++
                      [ .selectI64 (R "wstoreRow_1") (R "wh_same1") (R "memoRowIndex1") (R "wstoreRow_tw")
                      , .selectI64 (R "wstoreRow") (R "wh_same0") (R "memoRowIndex0") (R "wstoreRow_1")
                      , .gepI64 (R "wh_ps") (R "st") (R "wstoreRow") ] ++
                      stStoreRowWord (R "wh_ps") 0 (R "e") 1101 ++
                      stStoreRowWord (R "wh_ps") 1 (R "wh_st_gen") 1102 ++
                      stStoreRowWord (R "wh_ps") 2 (R "packedHead") 1103) ]
                 (R "r_let") [] (R "r_let") ])
            (R "wcache_miss") ]
        (R "wcache1") ]

/-- Wave 13-2: Extract field `targetIdx` from a canonical constructor application `e`.
    Returns the field `ExprId` (`> 0`) if `e` is `App* (Const cid) args` with
    `OFF_C_DEF[cid] == 4` and `args.length > targetIdx`, else `0`. -/
def lowerKernelExtractCtorField : MLIRFunc :=
  { name := "tlean_k_extract_ctor_field"
    params := [(R "st", .ptr), (R "e", .i64), (R "targetIdx", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
          , .constI64 (R "c3") 3, .constI64 (R "c4") 4, .constI64 (R "c64") 64
          , .constI64 (R "ccap") C_CAP
          , .constI64 (R "ecap") E_CAP ]
      , .whileI64 "ecf_sp" [R "e", R "c0"]
          [R "cur", R "cnt"]
          ([ .cmpi64 (R "cpos") .ugt (R "cur") (R "c0")
           , .cmpi64 (R "clt") .ult (R "cur") (R "ecap")
           , .andi1 (R "cok") (R "cpos") (R "clt")
           , .selectI64 (R "csl") (R "cok") (R "cur") (R "c0") ] ++
           stLoadArr (R "ctg") OFF_E_TAG (R "csl") 10 ++
           [ .cmpi64 (R "cis_app") .eq (R "ctg") (R "c3")
           , .cmpi64 (R "cnt_ok") .ult (R "cnt") (R "c64")
           , .andi1 (R "g0") (R "cok") (R "cis_app")
           , .andi1 (R "sp_go") (R "g0") (R "cnt_ok") ])
          (R "sp_go")
          [R "bcur", R "bcnt"]
          (stLoadArr (R "bfn") OFF_E_A (R "bcur") 20 ++
           stLoadArr (R "barg") OFF_E_B (R "bcur") 30 ++
           stStoreArr OFF_WORK_A (R "bcnt") (R "barg") 40 ++
           [ .addi64 (R "bcnt1") (R "bcnt") (R "c1") ])
          [R "bfn", R "bcnt1"]
      , .ops
          ([ .cmpi64 (R "has_arg") .ugt (.proj "ecf_sp" 1) (R "targetIdx")
           , .cmpi64 (R "hpos") .ugt (.proj "ecf_sp" 0) (R "c0")
           , .cmpi64 (R "hlt") .ult (.proj "ecf_sp" 0) (R "ecap")
           , .andi1 (R "hok") (R "hpos") (R "hlt")
           , .selectI64 (R "hsl") (R "hok") (.proj "ecf_sp" 0) (R "c0") ] ++
           stLoadArr (R "hdtg") OFF_E_TAG (R "hsl") 50 ++
           stLoadArr (R "hdcid") OFF_E_A (R "hsl") 60 ++
           [ .cmpi64 (R "hd_cst") .eq (R "hdtg") (R "c2")
           , .cmpi64 (R "hdc_in") .ult (R "hdcid") (R "ccap")
           , .andi1 (R "hdc_ok0") (R "hok") (R "hd_cst")
           , .andi1 (R "hdc_ok") (R "hdc_ok0") (R "hdc_in") ])
      , .ifI64 (R "hdcd") (R "hdc_ok")
          [ .ops (stLoadArr (R "hdcd_l") OFF_C_DEF (R "hdcid") 70) ]
          (R "hdcd_l") [] (R "c0")
      , .ops
          [ .cmpi64 (R "hd_ctor") .eq (R "hdcd") (R "c4")
          , .andi1 (R "prj_ok") (R "has_arg") (R "hd_ctor") ]
      , .ifI64 (R "res") (R "prj_ok")
          [ .ops
              ([ .subi64 (R "rm1") (.proj "ecf_sp" 1) (R "c1")
               , .subi64 (R "ridx") (R "rm1") (R "targetIdx") ] ++
               stLoadArr (R "fval") OFF_WORK_A (R "ridx") 80) ]
          (R "fval") [] (R "c0")
      ]
  }

/-- Wave 13-2: Project field `targetIdx` from a `ThunkSlot` (canonical or tagged thunk).
    If `slot` is a tagged thunk `(h, App* (Const ctor) args)` headed by a non-`Nat.succ`
    constructor, extracts the target field directly via `tlean_k_wenv_wrap` without
    materializing the constructor or any other field. Otherwise materializes on demand
    and reduces canonically through `tlean_k_whnf` (preserving L2/stream WHNF caching). -/
def lowerKernelProjThunk : MLIRFunc :=
  { name := "tlean_k_proj_thunk"
    params := [(R "st", .ptr), (R "slot", .i64), (R "targetIdx", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
          , .constI64 (R "c3") 3, .constI64 (R "c4") 4, .constI64 (R "c32") 32
          , .constI64 (R "c64") 64
          , .constI64 (R "ccap") C_CAP, .constI64 (R "ecap") E_CAP
          , .constI64 (R "tbit") THUNK_BIT
          , .constI64 (R "maxCanon") THUNK_MAX_CANON
          , .constI64 (R "low32") THUNK_LOW32_MASK
          , .constI64 (R "termDepth") streamTermDepth
          , .cmpi64 (R "is_th") .ugt (R "slot") (R "maxCanon") ]
      , .ifI64 (R "res") (R "is_th")
          [ .ops
              [ .subi64 (R "tp") (R "slot") (R "tbit")
              , .shrui64 (R "h") (R "tp") (R "c32")
              , .andi64 (R "raw") (R "slot") (R "low32") ]
          , .whileI64 "pt_sp" [R "raw", R "c0"]
              [R "cur", R "cnt"]
              ([ .cmpi64 (R "cpos") .ugt (R "cur") (R "c0")
               , .cmpi64 (R "clt") .ult (R "cur") (R "ecap")
               , .andi1 (R "cok") (R "cpos") (R "clt")
               , .selectI64 (R "csl") (R "cok") (R "cur") (R "c0") ] ++
               stLoadArr (R "ctg") OFF_E_TAG (R "csl") 10 ++
               [ .cmpi64 (R "cis_app") .eq (R "ctg") (R "c3")
               , .cmpi64 (R "cnt_ok") .ult (R "cnt") (R "c64")
               , .andi1 (R "g0") (R "cok") (R "cis_app")
               , .andi1 (R "sp_go") (R "g0") (R "cnt_ok") ])
              (R "sp_go")
              [R "bcur", R "bcnt"]
              (stLoadArr (R "bfn") OFF_E_A (R "bcur") 20 ++
               stLoadArr (R "barg") OFF_E_B (R "bcur") 30 ++
               stStoreArr OFF_WORK_A (R "bcnt") (R "barg") 40 ++
               [ .addi64 (R "bcnt1") (R "bcnt") (R "c1") ])
              [R "bfn", R "bcnt1"]
          , .ops
              ([ .cmpi64 (R "hpos") .ugt (.proj "pt_sp" 0) (R "c0")
               , .cmpi64 (R "hlt") .ult (.proj "pt_sp" 0) (R "ecap")
               , .andi1 (R "hok") (R "hpos") (R "hlt")
               , .selectI64 (R "hsl") (R "hok") (.proj "pt_sp" 0) (R "c0") ] ++
               stLoadArr (R "hdtg") OFF_E_TAG (R "hsl") 50 ++
               stLoadArr (R "hdcid") OFF_E_A (R "hsl") 60 ++
               stLoadConst (R "nsucc") K_NAT_SUCC_CID 65 ++
               [ .cmpi64 (R "hd_cst") .eq (R "hdtg") (R "c2")
               , .cmpi64 (R "hdc_in") .ult (R "hdcid") (R "ccap")
               , .andi1 (R "hc0") (R "hok") (R "hd_cst")
               , .andi1 (R "hc_ok") (R "hc0") (R "hdc_in")
               , .selectI64 (R "cid_sl") (R "hc_ok") (R "hdcid") (R "c0") ] ++
               stLoadArr (R "hdcd") OFF_C_DEF (R "cid_sl") 70 ++
               [ .cmpi64 (R "is_ctor") .eq (R "hdcd") (R "c4")
               , .cmpi64 (R "is_ns") .eq (R "hdcid") (R "nsucc")
               , .selectI64 (R "nns_i") (R "is_ns") (R "c0") (R "c1")
               , .cmpi64 (R "not_ns") .eq (R "nns_i") (R "c1")
               , .andi1 (R "dc0") (R "hc_ok") (R "is_ctor")
               , .andi1 (R "direct_ctor") (R "dc0") (R "not_ns") ])
          , .ifI64 (R "th_out") (R "direct_ctor")
              [ .ops [ .cmpi64 (R "has_f") .ugt (.proj "pt_sp" 1) (R "targetIdx") ]
              , .ifI64 (R "dc_fld") (R "has_f")
                  [ .ops
                      ([ .subi64 (R "rm1") (.proj "pt_sp" 1) (R "c1")
                       , .subi64 (R "ridx") (R "rm1") (R "targetIdx") ] ++
                       stLoadArr (R "rf") OFF_WORK_A (R "ridx") 80 ++
                       [ .callI64 (R "wf") "tlean_k_wenv_wrap" [R "st", R "h", R "rf"] ]) ]
                  (R "wf") [] (R "c0") ]
              (R "dc_fld")
              [ .ops
                  [ .callI64 (R "msl") "tlean_k_materialize_thunk" [R "st", R "slot", R "termDepth"]
                  , .callI64 (R "mw") "tlean_k_whnf" [R "st", R "msl", R "fuel"]
                  , .callI64 (R "mf") "tlean_k_extract_ctor_field" [R "st", R "mw", R "targetIdx"] ] ]
              (R "mf") ]
          (R "th_out")
          [ .ops
              [ .callI64 (R "cw") "tlean_k_whnf" [R "st", R "slot", R "fuel"]
              , .callI64 (R "cf") "tlean_k_extract_ctor_field" [R "st", R "cw", R "targetIdx"] ] ]
          (R "cf")
      ]
  }

/-- Shared Wave 13-2 `wh_loop` body supporting tagged lazy spine thunks in
    `OFF_WORK_D` and `OFF_WORK_C` backed by `WhnfEnvPool` (`OFF_WENV_VAL`/`OFF_WENV_META`).
    Used by `tlean_k_whnf`, `tlean_k_seek`, and `tlean_k_whnf_lazy_core`. -/
private def whLoopStmts (seek : Bool) (topCompact : Bool) (held initCur initEnv initChg : Reg) : List MLIRStmt :=
  [ .whileStmts "wh_loop" [initCur, R "c0", initEnv, R "wh_fuel", initChg, R "c1"]
      [R "wcur", R "wcnt", R "wenv", R "wfuel", R "wchg", R "wgo"]
      [ .cmpi64 (R "wh_go") .eq (R "wgo") (R "c1") ]
      (R "wh_go")
      [R "bcur", R "bargc", R "benv", R "bfuel", R "bchg", R "bgo"]
      ((if topCompact then
        [ .ops
            (stLoadConst (R "tc_mn") K_WENV_META_NEXT 17960 ++
             stLoadConst (R "tc_vn") K_WENV_VAL_NEXT 17964 ++
             [ .constI64 (R "tc_mlim") 786432
             , .constI64 (R "tc_vlim") 9437184
             , .constI64 (R "tc_hlim") 4096
             , .cmpi64 (R "tc_mhi") .ugt (R "tc_mn") (R "tc_mlim")
             , .cmpi64 (R "tc_vhi") .ugt (R "tc_vn") (R "tc_vlim")
             , .ori1 (R "tc_hot0") (R "tc_mhi") (R "tc_vhi")
             , .andi1 (R "tc_do_cmp") (R "wdepth_is0") (R "tc_hot0") ])
        , .ifI64 (R "tc_res") (R "tc_do_cmp")
            [ .ops [ .callI64 (R "tc_c") "tlean_k_wenv_compact_reset" [R "st", R "sp0", R "bargc", R "benv"] ] ]
            (R "c0")
            [ .ops
                [ .cmpi64 (R "tc_c0") .eq (R "bargc") (R "c0")
                , .cmpi64 (R "tc_e0") .eq (R "benv") (R "c0")
                , .cmpi64 (R "tc_mh") .ugt (R "tc_mn") (R "tc_hlim")
                , .andi1 (R "tc_z0") (R "tc_c0") (R "tc_e0")
                , .andi1 (R "tc_z1") (R "tc_z0") (R "tc_mh")
                , .andi1 (R "tc_do_hyg") (R "wdepth_is0") (R "tc_z1") ]
            , .ifI64 (R "tc_hres") (R "tc_do_hyg")
                [ .ops
                    (stLoadConst (R "tc_g0") K_WENV_GEN 17968 ++
                     [ .addi64 (R "tc_g1") (R "tc_g0") (R "c1") ] ++
                     stStoreConst K_WENV_VAL_NEXT (R "c0") 17972 ++
                     stStoreConst K_WENV_META_NEXT (R "c1") 17976 ++
                     stStoreConst K_WENV_GEN (R "tc_g1") 17984) ]
                (R "c0") [] (R "c0") ]
            (R "c0") ]
       else
        []) ++
      [ .whileStmts "sp_env" [R "bcur", R "bargc", R "benv", R "c0", R "c1"]
          [R "se_cur", R "se_cnt", R "se_env", R "se_eh", R "se_go"]
          [ .cmpi64 (R "se_g1") .eq (R "se_go") (R "c1")
          , .cmpi64 (R "se_ep") .ugt (R "se_env") (R "c0")
          , .cmpi64 (R "se_cp") .ugt (R "se_cur") (R "c0")
          , .cmpi64 (R "se_clt") .ult (R "se_cur") (R "ecap_w")
          , .andi1 (R "se_a0") (R "se_g1") (R "se_ep")
          , .andi1 (R "se_a1") (R "se_cp") (R "se_clt")
          , .andi1 (R "se_run") (R "se_a0") (R "se_a1") ]
          (R "se_run")
          [R "bse_cur", R "bse_cnt", R "bse_env", R "bse_eh", R "bse_go"]
          [ .ops
              (stLoadExprWord (R "se_w0") 0 (R "bse_cur") 17700 ++
               stLoadArr (R "se_a") OFF_E_A (R "bse_cur") 17702 ++
               stLoadArr (R "se_b") OFF_E_B (R "bse_cur") 17704 ++
               [ .shrui64 (R "se_sc") (R "se_w0") (R "sshift_w")
               , .andi64 (R "se_tg") (R "se_w0") (R "tmask_w")
               , .cmpi64 (R "se_cl") .eq (R "se_sc") (R "c1")
               , .cmpi64 (R "se_isapp0") .eq (R "se_tg") (R "c3")
               , .addi64 (R "se_sp0") (R "sp0") (R "bse_cnt")
               , .cmpi64 (R "se_room0") .ult (R "se_sp0") (R "wcap")
               , .andi1 (R "se_app_ok0") (R "se_isapp0") (R "se_room0")
               , .selectI64 (R "se_cl_i") (R "se_cl") (R "c0") (R "c1")
               , .cmpi64 (R "se_ncl") .eq (R "se_cl_i") (R "c1")
               , .andi1 (R "se_pre_app") (R "se_ncl") (R "se_app_ok0")
               , .cmpi64 (R "sa_pos") .ugt (R "se_b") (R "c0")
               , .cmpi64 (R "sa_lt") .ult (R "se_b") (R "ecap_w")
               , .andi1 (R "sa_ok0") (R "sa_pos") (R "sa_lt")
               , .andi1 (R "sa_ok") (R "se_pre_app") (R "sa_ok0")
               , .selectI64 (R "sa_sl") (R "sa_ok") (R "se_b") (R "c0") ] ++
               stLoadExprWord (R "sa_w0") 0 (R "sa_sl") 17706 ++
               [ .shrui64 (R "sa_sc") (R "sa_w0") (R "sshift_w")
               , .andi64 (R "sa_tg") (R "sa_w0") (R "tmask_w")
               , .cmpi64 (R "sa_cl0") .eq (R "sa_sc") (R "c1")
               , .andi1 (R "sa_cl") (R "sa_ok") (R "sa_cl0")
               , .cmpi64 (R "sa_sc20") .eq (R "sa_sc") (R "c2")
               , .andi1 (R "sa_sc2") (R "sa_ok") (R "sa_sc20")
               , .cmpi64 (R "sa_bv0") .eq (R "sa_tg") (R "c0")
               , .andi1 (R "sa_bv") (R "sa_ok") (R "sa_bv0")
               , .ori1 (R "pm_sk") (R "sa_cl") (R "sa_bv")
               , .selectI64 (R "pm_sk_i") (R "pm_sk") (R "c0") (R "c1")
               , .cmpi64 (R "pm_need0") .eq (R "pm_sk_i") (R "c1")
               , .cmpi64 (R "pm_eh0") .eq (R "bse_eh") (R "c0")
               , .andi1 (R "pm_need1") (R "pm_need0") (R "pm_eh0")
               , .andi1 (R "pm_init_eh") (R "se_pre_app") (R "pm_need1") ])
          , .ifI64 (R "nse_eh") (R "pm_init_eh")
              [ .ops
                  [ .callI64 (R "snap_h") "tlean_k_wenv_snapshot" [R "st", R "bse_env"]
                  , .cmpi64 (R "snap_ok") .ugt (R "snap_h") (R "c0") ]
              , .ifI64 (R "snap_or_mk") (R "snap_ok")
                  [] (R "snap_h")
                  [ .whileStmts "sp_fb_mat" [R "c0"]
                      [R "fmi"]
                      [ .cmpi64 (R "fmi_lt") .ult (R "fmi") (R "bse_env") ]
                      (R "fmi_lt")
                      [R "bfmi"]
                      [ .ops
                          (stLoadArr (R "fmv") OFF_WORK_C (R "bfmi") 17800 ++
                           [ .cmpi64 (R "fmv_th") .ugt (R "fmv") (R "maxCanon_w") ])
                      , .ifI64 (R "fm_v") (R "fmv_th")
                          [ .ops
                              ([ .callI64 (R "fm_m") "tlean_k_materialize_thunk" [R "st", R "fmv", R "termDepth"] ] ++
                               stStoreArr OFF_WORK_C (R "bfmi") (R "fm_m") 17806) ]
                          (R "fm_m") [] (R "fmv")
                      , .ops
                          (stStoreArr OFF_WORK_A (R "bfmi") (R "fm_v") 17812 ++
                           [ .addi64 (R "bfmi1") (R "bfmi") (R "c1") ]) ]
                      [R "bfmi1"]
                  , .ops
                      (stLoadConst (R "smid") K_MANY_ID 17820 ++
                       [ .addi64 (R "smid1") (R "smid") (R "c1")
                       , .constI64 (R "smtag") 4611686018427387904
                       , .addi64 (R "snmk") (R "smtag") (R "smid1") ] ++
                       stStoreConst K_MANY_ID (R "smid1") 17830) ]
                  (R "snmk") ]
              (R "snap_or_mk") [] (R "bse_eh")
          , .ifI64 (R "se_pk") (R "se_cl")
              [ .ops [ .constI64 (R "se_z0") 0 ] ] (R "se_z0")
              [ .ops [ .cmpi64 (R "se_isbv") .eq (R "se_tg") (R "c0") ]
              , .ifI64 (R "se_bv_pk") (R "se_isbv")
                  [ .ops [ .cmpi64 (R "se_in") .ult (R "se_a") (R "bse_env") ]
                  , .ifI64 (R "se_bv_res") (R "se_in")
                      [ .ops
                          ([ .subi64 (R "se_em1") (R "bse_env") (R "c1")
                           , .subi64 (R "se_esl") (R "se_em1") (R "se_a") ] ++
                           stLoadArr (R "se_ev") OFF_WORK_C (R "se_esl") 17720 ++
                           [ .cmpi64 (R "se_ev_th") .ugt (R "se_ev") (R "maxCanon_w")
                           , .addi64 (R "se_ev_p1") (R "se_ev") (R "c1")
                           , .selectI64 (R "se_bv_in_pk") (R "se_ev_th") (R "se_ev") (R "se_ev_p1") ]) ]
                      (R "se_bv_in_pk")
                      [ .ops
                          [ .subi64 (R "se_bsh") (R "se_a") (R "bse_env")
                          , .callI64 (R "se_nbv") "tlean_k_rebuild" [R "st", R "c0", R "se_bsh", R "c0", R "c0"]
                          , .addi64 (R "se_nbv_p1") (R "se_nbv") (R "c1") ] ]
                      (R "se_nbv_p1") ]
                  (R "se_bv_res")
                  [ .ifI64 (R "se_app_pk") (R "se_app_ok0")
                      [ .ifI64 (R "se_marg") (R "sa_cl")
                          [] (R "se_b")
                          [ .ifI64 (R "se_marg_nb") (R "sa_bv")
                              [ .ops
                                  (stLoadArr (R "sa_i") OFF_E_A (R "sa_sl") 17760 ++
                                   [ .cmpi64 (R "sa_in") .ult (R "sa_i") (R "bse_env") ])
                              , .ifI64 (R "se_marg_bv") (R "sa_in")
                                  [ .ops
                                      ([ .subi64 (R "sa_em1") (R "bse_env") (R "c1")
                                       , .subi64 (R "sa_esl") (R "sa_em1") (R "sa_i") ] ++
                                       stLoadArr (R "sa_ev") OFF_WORK_C (R "sa_esl") 17770) ]
                                  (R "sa_ev")
                                  [ .ops
                                      [ .subi64 (R "sa_sh") (R "sa_i") (R "bse_env")
                                      , .callI64 (R "sa_sub0") "tlean_k_rebuild"
                                          [R "st", R "c0", R "sa_sh", R "c0", R "c0"] ] ]
                                  (R "sa_sub0") ]
                              (R "se_marg_bv")
                              [ .ops
                                  [ .constI64 (R "mcap_se") WENV_META_CAP
                                  , .cmpi64 (R "se_eh_pos") .ugt (R "nse_eh") (R "c0")
                                  , .cmpi64 (R "se_eh_lt") .ult (R "nse_eh") (R "mcap_se")
                                  , .andi1 (R "se_eh_ish") (R "se_eh_pos") (R "se_eh_lt") ]
                              , .ifI64 (R "se_marg_th") (R "se_eh_ish")
                                  [ .ops
                                      [ .shli64 (R "sa_hhi") (R "nse_eh") (R "f32")
                                      , .ori64 (R "sa_t0") (R "tbit_w") (R "sa_hhi")
                                      , .ori64 (R "sa_t1") (R "sa_t0") (R "se_b") ] ]
                                  (R "sa_t1")
                                  [ .ops
                                      [ .cmpi64 (R "sa_e1") .eq (R "bse_env") (R "c1")
                                      , .ori1 (R "sa_use1") (R "sa_e1") (R "sa_sc2") ]
                                  , .ifI64 (R "se_marg_fb") (R "sa_use1")
                                      [ .ops
                                          ([ .subi64 (R "sa_last") (R "bse_env") (R "c1") ] ++
                                           stLoadArr (R "sa_v0") OFF_WORK_A (R "sa_last") 17840 ++
                                           [ .callI64 (R "sa_sub1") "tlean_k_e_inst"
                                               [R "st", R "se_b", R "sa_v0", R "c0", R "termDepth"] ]) ]
                                      (R "sa_sub1")
                                      [ .ops
                                          [ .callI64 (R "sa_subN") "tlean_k_e_many_work"
                                              [R "st", R "se_b", R "bse_env", R "c0", R "termDepth", R "nse_eh"] ] ]
                                      (R "sa_subN") ]
                                  (R "se_marg_fb") ]
                              (R "se_marg_th") ]
                          (R "se_marg_nb")
                      , .ops
                          (stStoreArr OFF_WORK_D (R "se_sp0") (R "se_marg") 17780 ++
                           [ .constI64 (R "se_app_bit") 4294967296
                           , .ori64 (R "se_app_ret") (R "se_a") (R "se_app_bit") ]) ]
                      (R "se_app_ret")
                      [ .ops [ .constI64 (R "se_stop_v") 8589934592 ] ]
                      (R "se_stop_v") ]
                  (R "se_app_pk") ]
              (R "se_bv_pk")
          , .ops
              [ .cmpi64 (R "se_is_th") .ugt (R "se_pk") (R "maxCanon_w")
              , .subi64 (R "se_th_p") (R "se_pk") (R "tbit_w")
              , .shrui64 (R "se_th_h") (R "se_th_p") (R "f32")
              , .andi64 (R "se_th_raw") (R "se_pk") (R "low32_w") ]
          , .ifI64 (R "se_th_len") (R "se_is_th")
              [ .ops
                  ([ .shli64 (R "se_moff") (R "se_th_h") (R "c2") ] ++
                   stRowPtr (R "se_mp") OFF_WENV_META (R "se_moff") 17920 ++
                   stLoadRowWord (R "se_tbase") (R "se_mp") 0 17921 ++
                   stLoadRowWord (R "se_tlen") (R "se_mp") 1 17922)
              , .whileI64 "se_th_cp" [R "c0"]
                  [R "tci"]
                  [ .cmpi64 (R "tci_lt") .ult (R "tci") (R "se_tlen") ]
                  (R "tci_lt")
                  [R "btci"]
                  ([ .addi64 (R "bt_src") (R "se_tbase") (R "btci") ] ++
                   stLoadArr (R "bt_v") OFF_WENV_VAL (R "bt_src") 17920 ++
                   stStoreArr OFF_WORK_C (R "btci") (R "bt_v") 17925 ++
                   [ .addi64 (R "btci1") (R "btci") (R "c1") ])
                  [R "btci1"] ]
              (R "se_tlen") [] (R "c0")
          , .ops
              [ .shrui64 (R "se_kind") (R "se_pk") (R "f32")
              , .andi64 (R "se_pay") (R "se_pk") (R "lowBits")
              , .cmpi64 (R "se_k0") .eq (R "se_kind") (R "c0")
              , .cmpi64 (R "se_k1") .eq (R "se_kind") (R "c1")
              , .cmpi64 (R "se_p0") .eq (R "se_pay") (R "c0")
              , .subi64 (R "se_bv_c") (R "se_pay") (R "c1")
              , .selectI64 (R "se_c_k0") (R "se_p0") (R "bse_cur") (R "se_bv_c")
              , .selectI64 (R "se_c_01") (R "se_k1") (R "se_pay") (R "se_c_k0")
              , .ori1 (R "se_is01") (R "se_k0") (R "se_k1")
              , .selectI64 (R "nse_cur0") (R "se_is01") (R "se_c_01") (R "bse_cur")
              , .addi64 (R "bse_cnt1") (R "bse_cnt") (R "c1")
              , .selectI64 (R "nse_cnt0") (R "se_k1") (R "bse_cnt1") (R "bse_cnt")
              , .selectI64 (R "nse_env0") (R "se_k0") (R "c0") (R "bse_env")
              , .selectI64 (R "nse_go0") (R "se_k1") (R "c1") (R "c0")
              , .selectI64 (R "nse_cur") (R "se_is_th") (R "se_th_raw") (R "nse_cur0")
              , .selectI64 (R "nse_cnt") (R "se_is_th") (R "bse_cnt") (R "nse_cnt0")
              , .selectI64 (R "nse_env") (R "se_is_th") (R "se_th_len") (R "nse_env0")
              , .selectI64 (R "nse_eh_out") (R "se_is_th") (R "se_th_h") (R "nse_eh")
              , .selectI64 (R "nse_go") (R "se_is_th") (R "c1") (R "nse_go0") ]
          ]
          [R "nse_cur", R "nse_cnt", R "nse_env", R "nse_eh_out", R "nse_go"]
      , .whileI64 "sp_u" [.proj "sp_env" 0, .proj "sp_env" 1]
          [R "u_cur", R "u_cnt"]
          (stLoadArr (R "u_tg") OFF_E_TAG (R "u_cur") 17210 ++
           [ .cmpi64 (R "u_env0") .eq (.proj "sp_env" 2) (R "c0")
           , .cmpi64 (R "u_is") .eq (R "u_tg") (R "c3")
           , .addi64 (R "u_sp") (R "sp0") (R "u_cnt")
           , .cmpi64 (R "u_lt") .ult (R "u_sp") (R "wcap")
           , .andi1 (R "u_go0") (R "u_is") (R "u_lt")
           , .andi1 (R "u_go") (R "u_env0") (R "u_go0") ])
          (R "u_go")
          [R "bu_cur", R "bu_cnt"]
          (stLoadArr (R "bu_fn") OFF_E_A (R "bu_cur") 17220 ++
           stLoadArr (R "bu_arg") OFF_E_B (R "bu_cur") 17230 ++
           [ .addi64 (R "bu_sp") (R "sp0") (R "bu_cnt") ] ++
           stStoreArr OFF_WORK_D (R "bu_sp") (R "bu_arg") 17240 ++
           [ .addi64 (R "bu_cnt1") (R "bu_cnt") (R "c1") ])
          [R "bu_fn", R "bu_cnt1"]
      , .ops
          ([ .addi64 (R "sp1") (R "sp0") (.proj "sp_u" 1) ] ++
           stStoreConst K_SPINE_SP (R "sp1") 17520 ++
           [ .cmpi64 (R "bc_z") .eq (.proj "sp_u" 0) (R "c0")
           , .cmpi64 (R "bf_z") .eq (R "bfuel") (R "c0")
           , .ori1 (R "stop_now") (R "bc_z") (R "bf_z")
           , .subi64 (R "f1_raw") (R "bfuel") (R "c1")
           , .cmpi64 (R "f1_lt") .ult (R "f1_raw") (R "fuel_m1")
           , .selectI64 (R "f1") (R "f1_lt") (R "f1_raw") (R "fuel_m1")
           , .subi64 (R "f1_loop") (R "bfuel") (R "c1") ])
      , .ifI64 (R "wh_step") (R "stop_now")
          [ .ops
              (stLoadConst (R "trips_l") K_WH_TRIPS 17250 ++
               [ .constI64 (R "tripCap_l") typeMemoBase
               , .cmpi64 (R "canTrip_l") .ult (R "trips_l") (R "tripCap_l")
               , .andi1 (R "depleted_l") (R "canTrip_l") (R "bf_z")
               , .addi64 (R "tripInc_l") (R "trips_l") (R "c1")
               , .selectI64 (R "tripNext_l") (R "depleted_l") (R "tripInc_l") (R "trips_l") ] ++
               stStoreConst K_WH_TRIPS (R "tripNext_l") 17530)
          ] (R "c0")
          [ .ops
              (stLoadArr (R "tg") OFF_E_TAG (.proj "sp_u" 0) 10 ++
               stLoadArr (R "a") OFF_E_A (.proj "sp_u" 0) 20 ++
               stLoadArr (R "b") OFF_E_B (.proj "sp_u" 0) 30 ++
               stLoadArr (R "c") OFF_E_C (.proj "sp_u" 0) 40 ++
               [ .cmpi64 (R "hcnt_pos") .ugt (.proj "sp_u" 1) (R "c0")
               , .constI64 (R "fvarTag_w") E_FVAR_TAG
               , .cmpi64 (R "is_lam_h") .eq (R "tg") (R "c4")
               , .andi1 (R "do_beta") (R "is_lam_h") (R "hcnt_pos")
               , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
               , .cmpi64 (R "is_const") .eq (R "tg") (R "c2")
               , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9")
               , .cmpi64 (R "is_fvar_h") .eq (R "tg") (R "fvarTag_w")
               , .cmpi64 (R "stringLike") .eq (R "tg") (R "litTag")
               , .cmpi64 (R "litTyped") .ugt (R "b") (R "c0")
               , .andi1 (R "encoded") (R "stringLike") (R "litTyped")
               , .andi1 (R "openLit") (R "encoded") (R "litStream")
               ])
          , .ifI64 (R "st_beta") (R "do_beta")
              [ .whileI64 "lam_env" [.proj "sp_u" 0, .proj "sp_u" 1, .proj "sp_env" 2]
                  [R "lm_cur", R "lm_cnt", R "lm_env"]
                  (stLoadArr (R "lm_tg") OFF_E_TAG (R "lm_cur") 17260 ++
                   [ .cmpi64 (R "lm_is") .eq (R "lm_tg") (R "c4")
                   , .cmpi64 (R "lm_cp") .ugt (R "lm_cnt") (R "c0")
                   , .cmpi64 (R "lm_room") .ult (R "lm_env") (R "wcap")
                   , .andi1 (R "lm_g0") (R "lm_is") (R "lm_cp")
                   , .andi1 (R "lm_go") (R "lm_g0") (R "lm_room") ])
                  (R "lm_go")
                  [R "blm_cur", R "blm_cnt", R "blm_env"]
                  ([ .subi64 (R "blm_cnt1") (R "blm_cnt") (R "c1")
                   , .addi64 (R "blm_slot") (R "sp0") (R "blm_cnt1") ] ++
                   stLoadArr (R "blm_arg") OFF_WORK_D (R "blm_slot") 17270 ++
                   stStoreArr OFF_WORK_C (R "blm_env") (R "blm_arg") 17280 ++
                   stLoadArr (R "blm_bod") OFF_E_B (R "blm_cur") 17290 ++
                   [ .addi64 (R "blm_env1") (R "blm_env") (R "c1") ])
                  [R "blm_bod", R "blm_cnt1", R "blm_env1"]
              , .ops
                  [ .cmpi64 (R "lm_peeled") .ugt (.proj "lam_env" 2) (.proj "sp_env" 2) ]
              , .ifI64 (R "beta_step") (R "lm_peeled")
                  [ .ops
                      ([ .addi64 (R "sp_b") (R "sp0") (.proj "lam_env" 1) ] ++
                       stStoreConst K_SPINE_SP (R "sp_b") 17310 ++
                       [ .shli64 (R "benv_hi") (.proj "lam_env" 2) (R "f32")
                       , .addi64 (R "bbody_p1") (.proj "lam_env" 0) (R "c1")
                       , .ori64 (R "beta_pk") (R "benv_hi") (R "bbody_p1") ]) ]
                  (R "beta_pk")
                  [ .ops
                      [ .callI64 (R "bmat") "tlean_k_env_subst"
                          [R "st", .proj "sp_u" 0, .proj "sp_env" 2, R "termDepth"]
                      , .addi64 (R "bmat_p1") (R "bmat") (R "c1") ] ]
                  (R "bmat_p1")
              ] (R "beta_step")
              [ .ifI64 (R "st_let") (R "is_let")
                  [ .whileStmts "let_env" [.proj "sp_u" 0, .proj "sp_env" 2, R "c1"]
                      [R "lt_cur", R "lt_env", R "lt_go"]
                      (stLoadArr (R "lt_tg") OFF_E_TAG (R "lt_cur") 17110 ++
                       [ .cmpi64 (R "lt_g1") .eq (R "lt_go") (R "c1")
                       , .cmpi64 (R "lt_is") .eq (R "lt_tg") (R "c6")
                       , .cmpi64 (R "lt_room") .ult (R "lt_env") (R "wcap")
                       , .andi1 (R "lt_a0") (R "lt_g1") (R "lt_is")
                       , .andi1 (R "lt_run") (R "lt_a0") (R "lt_room") ])
                      (R "lt_run")
                      [R "blt_cur", R "blt_env", R "blt_go"]
                      [ .ops
                          (stLoadArr (R "blt_val") OFF_E_B (R "blt_cur") 17120 ++
                           stLoadArr (R "blt_bod") OFF_E_C (R "blt_cur") 17130 ++
                           [ .cmpi64 (R "blt_bp") .ugt (R "blt_bod") (R "c0")
                           , .cmpi64 (R "blt_blt") .ult (R "blt_bod") (R "ecap_w")
                           , .andi1 (R "blt_bok") (R "blt_bp") (R "blt_blt")
                           , .selectI64 (R "blt_bsl") (R "blt_bok") (R "blt_bod") (R "c0") ] ++
                           readScopeCode (R "blt_bsl") (R "blt_bsc") 17140 ++
                           [ .cmpi64 (R "blt_bcl0") .eq (R "blt_bsc") (R "c1")
                           , .andi1 (R "blt_bcl") (R "blt_bok") (R "blt_bcl0") ])
                      , .ifI64 (R "blt_nenv") (R "blt_bcl")
                          [] (R "c0")
                          [ .ops
                              ([ .cmpi64 (R "blt_ez") .eq (R "blt_env") (R "c0")
                               , .cmpi64 (R "blt_vp") .ugt (R "blt_val") (R "c0")
                               , .cmpi64 (R "blt_vlt") .ult (R "blt_val") (R "ecap_w")
                               , .andi1 (R "blt_vok") (R "blt_vp") (R "blt_vlt")
                               , .selectI64 (R "blt_vsl") (R "blt_vok") (R "blt_val") (R "c0") ] ++
                               stLoadExprWord (R "blt_vw0") 0 (R "blt_vsl") 17150 ++
                               [ .shrui64 (R "blt_vsc") (R "blt_vw0") (R "sshift_w")
                               , .andi64 (R "blt_vtg") (R "blt_vw0") (R "tmask_w")
                               , .cmpi64 (R "blt_vcl0") .eq (R "blt_vsc") (R "c1")
                               , .andi1 (R "blt_vcl") (R "blt_vok") (R "blt_vcl0")
                               , .cmpi64 (R "blt_vbv0") .eq (R "blt_vtg") (R "c0")
                               , .andi1 (R "blt_vbv") (R "blt_vok") (R "blt_vbv0")
                               , .ori1 (R "blt_vskip") (R "blt_ez") (R "blt_vcl") ])
                          , .ifI64 (R "blt_mv") (R "blt_vskip")
                              [] (R "blt_val")
                              [ .ifI64 (R "blt_mv_nb") (R "blt_vbv")
                                  [ .ops
                                      (stLoadArr (R "blt_vi") OFF_E_A (R "blt_vsl") 17930 ++
                                       [ .cmpi64 (R "blt_vin") .ult (R "blt_vi") (R "blt_env") ])
                                  , .ifI64 (R "blt_bv_v") (R "blt_vin")
                                      [ .ops
                                          ([ .subi64 (R "blt_em1") (R "blt_env") (R "c1")
                                           , .subi64 (R "blt_esl") (R "blt_em1") (R "blt_vi") ] ++
                                           stLoadArr (R "blt_ev") OFF_WORK_C (R "blt_esl") 17932) ]
                                      (R "blt_ev")
                                      [ .ops
                                          [ .subi64 (R "blt_vsh") (R "blt_vi") (R "blt_env")
                                          , .callI64 (R "blt_nbv") "tlean_k_rebuild" [R "st", R "c0", R "blt_vsh", R "c0", R "c0"] ] ]
                                      (R "blt_nbv") ]
                                  (R "blt_bv_v")
                                  [ .ops
                                      [ .callI64 (R "blt_sub") "tlean_k_env_subst"
                                          [R "st", R "blt_val", R "blt_env", R "termDepth"] ] ]
                                  (R "blt_sub") ]
                              (R "blt_mv_nb")
                          , .ops
                              (stStoreArr OFF_WORK_C (R "blt_env") (R "blt_mv") 17160 ++
                               [ .addi64 (R "blt_env1") (R "blt_env") (R "c1") ]) ]
                          (R "blt_env1")
                      , .ops
                          [ .selectI64 (R "nlt_go") (R "blt_bcl") (R "c0") (R "c1") ] ]
                      [R "blt_bod", R "blt_nenv", R "nlt_go"]
                  , .ops
                      [ .cmpi64 (R "lt_same") .eq (.proj "let_env" 0) (.proj "sp_u" 0) ]
                  , .ifI64 (R "let_step") (R "lt_same")
                      [ .ops
                          [ .callI64 (R "lmat") "tlean_k_env_subst"
                              [R "st", .proj "sp_u" 0, .proj "sp_env" 2, R "termDepth"]
                          , .addi64 (R "lmat_p1") (R "lmat") (R "c1") ] ]
                      (R "lmat_p1")
                      [ .ops
                          [ .shli64 (R "lenv_hi") (.proj "let_env" 1) (R "f32")
                          , .addi64 (R "zbody_p1") (.proj "let_env" 0) (R "c1")
                          , .ori64 (R "let_pk") (R "lenv_hi") (R "zbody_p1") ] ]
                      (R "let_pk")
                  ] (R "let_step")
                  [ .ifI64 (R "st_const") (R "is_const")
                      [ .ops
                          [ .constI64 (R "ccap_wc") C_CAP
                          , .cmpi64 (R "a_in_wc") .ult (R "a") (R "ccap_wc")
                          ]
                      , .ifI64 (R "st_cin") (R "a_in_wc")
                          [ .ops
                              (stLoadArr (R "cd") OFF_C_DEF (R "a") 50 ++
                               [ .cmpi64 (R "cd_is3") .eq (R "cd") (R "c3")
                               , .cmpi64 (R "cd_is5") .eq (R "cd") (R "c5")
                               , .cmpi64 (R "cd_is4") .eq (R "cd") (R "c4")
                               , .cmpi64 (R "cd_is1") .eq (R "cd") (R "c1")
                               , .cmpi64 (R "cd_is2") .eq (R "cd") (R "c2")
                               , .cmpi64 (R "hcnt_lt4") .ult (.proj "sp_u" 1) (R "c4")
                               , .andi1 (R "ax_short") (R "cd_is1") (R "hcnt_lt4")
                               , .ori1 (R "const_done0") (R "cd_is3") (R "ax_short") ])
                          , .ifI64 (R "st_cd_fast") (R "const_done0")
                              [] (R "c0")
                              [ .ifI64 (R "st_cd_rec") (R "cd_is5")
                                  [ .ifI64 (R "st_rec_f") (R "hcnt_pos")
                                      [ .ops
                                          [ .callI64 (R "rec_res_f") "tlean_k_reduce_rec_spine"
                                              [R "st", R "a", R "b", R "sp0", .proj "sp_u" 1, R "f1"]
                                          , .cmpi64 (R "rec_ok_f") .ugt (R "rec_res_f") (R "c0")
                                          , .addi64 (R "rec_p1_f") (R "rec_res_f") (R "c1")
                                          , .selectI64 (R "rec_step_f") (R "rec_ok_f") (R "rec_p1_f") (R "c0") ] ]
                                      (R "rec_step_f") [] (R "c0")
                                  ] (R "st_rec_f")
                                  [ .ifI64 (R "st_cd_ctor") (R "cd_is4")
                                      [ .ifI64 (R "st_ctor_h") (R "hcnt_pos")
                                          [ .ops
                                              (stLoadConst (R "nsucc_cid_c") K_NAT_SUCC_CID 901 ++
                                               [ .cmpi64 (R "ns_nz_c") .ugt (R "nsucc_cid_c") (R "c0")
                                               , .cmpi64 (R "ns_eq_c") .eq (R "a") (R "nsucc_cid_c")
                                               , .andi1 (R "is_nsucc_c") (R "ns_nz_c") (R "ns_eq_c") ])
                                          , .ifI64 (R "st_ns_c") (R "is_nsucc_c")
                                              [ .ops
                                                  [ .callI64 (R "ns_slow_c") "tlean_k_whnf_const_slow"
                                                      [R "st", R "a", R "b", R "cd", R "sp0", .proj "sp_u" 1, R "f1", held] ] ]
                                              (R "ns_slow_c") [] (R "c0")
                                          ] (R "st_ns_c") [] (R "c0")
                                      ] (R "st_ctor_h")
                                      [ .ops
                                          [ .andi1 (R "def_exp") (R "cd_is2") (R "litStream") ]
                                      , .ifI64 (R "fast_non_nb") (R "def_exp")
                                          [ .ops
                                              (stLoadArr (R "nb_tag") OFF_C_NAT_BUILTIN (R "a") 7510 ++
                                               [ .cmpi64 (R "nb_is3") .eq (R "nb_tag") (R "c3") ])
                                          , .ifI64 (R "nb_fast_chk") (R "nb_is3")
                                              [] (R "c1")
                                              [ .ops
                                                  (stLoadConst (R "nb_notc") K_NO_TY_CACHE 7520 ++
                                                   [ .cmpi64 (R "nb_is0") .eq (R "nb_tag") (R "c0")
                                                   , .cmpi64 (R "nb_tc0") .eq (R "nb_notc") (R "c0")
                                                   , .andi1 (R "nb_do_cls") (R "nb_is0") (R "nb_tc0") ])
                                              , .ifI64 (R "nb_cls_res") (R "nb_do_cls")
                                                  [ .ops
                                                      [ .callI64 (R "nb_cls_v") "tlean_k_classify_nat_builtin" [R "st", R "a"]
                                                      , .cmpi64 (R "nb_cls_non") .eq (R "nb_cls_v") (R "c0")
                                                      , .selectI64 (R "nb_cls_o") (R "nb_cls_non") (R "c1") (R "c0") ] ]
                                                  (R "nb_cls_o") [] (R "c0")
                                              ] (R "nb_cls_res")
                                          ] (R "nb_fast_chk") [] (R "c0")
                                      , .ops [ .cmpi64 (R "do_fast_def") .eq (R "fast_non_nb") (R "c1") ]
                                      , .ifI64 (R "st_cd_def_or_slow") (R "do_fast_def")
                                          [ .ops
                                              (stLoadArr (R "cval_f") OFF_C_VAL (R "a") 61 ++
                                               stLoadArr (R "cup_f") OFF_C_UPARAMS (R "a") 71 ++
                                               (if seek then
                                                 [ .cmpi64 (R "f_hmode") .ugt held (R "ccap_wc")
                                                 , .selectI64 (R "f_hsl") (R "f_hmode") (R "a") (R "c0") ] ++
                                                 stLoadArr (R "f_hval") OFF_C_HEIGHT (R "f_hsl") 7535 ++
                                                 [ .subi64 (R "f_hlim") held (R "ccap_wc")
                                                 , .cmpi64 (R "f_hle") .ult (R "f_hval") (R "f_hlim")
                                                 , .andi1 (R "f_hhold") (R "f_hmode") (R "f_hle") ]
                                               else
                                                 [ .cmpi64 (R "f_hhold") .ugt (R "c0") (R "c0") ]) ++
                                               [ .cmpi64 (R "f_anz") .ugt (R "a") (R "c0")
                                               , .cmpi64 (R "f_body") .ugt (R "cval_f") (R "c0")
                                               , .cmpi64 (R "f_mh") .eq (R "a") held
                                               , .cmpi64 (R "f_ha") .eq held (R "ccap_wc")
                                               , .ori1 (R "f_hn0") (R "f_mh") (R "f_ha")
                                               , .ori1 (R "f_hn") (R "f_hn0") (R "f_hhold")
                                               , .andi1 (R "f_hh") (R "f_anz") (R "f_hn")
                                               , .selectI64 (R "f_sh") (R "f_hh") (R "c1") (R "c0")
                                               , .cmpi64 (R "f_ph") .eq (R "f_sh") (R "c0")
                                               , .andi1 (R "f_unf") (R "f_body") (R "f_ph") ])
                                          , .ifI64 (R "st_fdef") (R "f_unf")
                                              [ .whileI64 "df_lam" [R "cval_f", .proj "sp_u" 1, R "c0"]
                                                  [R "dfl_cur", R "dfl_cnt", R "dfl_env"]
                                                  (stLoadArr (R "dfl_tg") OFF_E_TAG (R "dfl_cur") 17560 ++
                                                   [ .cmpi64 (R "dfl_is") .eq (R "dfl_tg") (R "c4")
                                                   , .cmpi64 (R "dfl_cp") .ugt (R "dfl_cnt") (R "c0")
                                                   , .cmpi64 (R "dfl_rm") .ult (R "dfl_env") (R "wcap")
                                                   , .andi1 (R "dfl_g0") (R "dfl_is") (R "dfl_cp")
                                                   , .andi1 (R "dfl_go") (R "dfl_g0") (R "dfl_rm") ])
                                                  (R "dfl_go")
                                                  [R "bdfl_cur", R "bdfl_cnt", R "bdfl_env"]
                                                  ([ .subi64 (R "bdfl_cnt1") (R "bdfl_cnt") (R "c1")
                                                   , .addi64 (R "bdfl_slot") (R "sp0") (R "bdfl_cnt1") ] ++
                                                   stLoadArr (R "bdfl_arg") OFF_WORK_D (R "bdfl_slot") 17570 ++
                                                   stStoreArr OFF_WORK_C (R "bdfl_env") (R "bdfl_arg") 17580 ++
                                                   stLoadArr (R "bdfl_bod") OFF_E_B (R "bdfl_cur") 17590 ++
                                                   [ .addi64 (R "bdfl_env1") (R "bdfl_env") (R "c1") ])
                                                  [R "bdfl_bod", R "bdfl_cnt1", R "bdfl_env1"]
                                              , .ops
                                                  ([ .addi64 (R "dfl_sp") (R "sp0") (.proj "df_lam" 1) ] ++
                                                   stStoreConst K_SPINE_SP (R "dfl_sp") 17595 ++
                                                   [ .cmpi64 (R "dfl_has_u") .ugt (R "b") (R "c0")
                                                   , .cmpi64 (R "dfl_has_up") .ugt (R "cup_f") (R "c0")
                                                   , .andi1 (R "dfl_do_su") (R "dfl_has_u") (R "dfl_has_up") ])
                                              , .ifI64 (R "dsub_f") (R "dfl_do_su")
                                                  [ .ops [ .callI64 (R "dsub_fc") "tlean_k_e_subst_u" [R "st", .proj "df_lam" 0, R "cup_f", R "b", R "termDepth"] ] ]
                                                  (R "dsub_fc") [] (.proj "df_lam" 0)
                                              , .ops
                                                  [ .shli64 (R "dfl_env_hi") (.proj "df_lam" 2) (R "f32")
                                                  , .addi64 (R "dsub_fp1") (R "dsub_f") (R "c1")
                                                  , .ori64 (R "dsub_pk") (R "dfl_env_hi") (R "dsub_fp1") ] ]
                                              (R "dsub_pk") [] (R "c0")
                                          ] (R "st_fdef")
                                          [ .ops
                                              [ .callI64 (R "const_slow_res") "tlean_k_whnf_const_slow"
                                                  [R "st", R "a", R "b", R "cd", R "sp0", .proj "sp_u" 1, R "f1", held] ] ]
                                          (R "const_slow_res")
                                      ] (R "st_cd_def_or_slow")
                                  ] (R "st_cd_ctor")
                              ] (R "st_cd_rec")
                          ] (R "st_cd_fast")
                          [] (R "c0")
                      ] (R "st_cin")
                      [ .ifI64 (R "st_proj") (R "is_proj")
                          [ .ops
                              ([ .constI64 (R "ccap_wp") C_CAP
                               , .cmpi64 (R "pa_in") .ult (R "a") (R "ccap_wp")
                               , .selectI64 (R "pa_sl") (R "pa_in") (R "a") (R "c0") ] ++
                               stLoadArr (R "ind_np") OFF_C_IND_NP (R "pa_sl") 360 ++
                               [ .addi64 (R "target_idx") (R "ind_np") (R "b")
                               , .addi64 (R "proj_mode") (R "target_idx") (R "c2")
                               , .cmpi64 (R "prj_has_env") .ugt (.proj "sp_env" 2) (R "c0") ])
                          , .ifI64 (R "st_proj_env") (R "prj_has_env")
                              [ .ops
                                  (stLoadConst (R "ctxLen_pe") K_CTX_LEN 17936 ++
                                   [ .constI64 (R "c128_pe") 128
                                   , .cmpi64 (R "pe_cnt1") .eq (.proj "sp_u" 1) (R "c1")
                                   , .cmpi64 (R "pe_ctx0") .eq (R "ctxLen_pe") (R "c0")
                                   , .cmpi64 (R "pe_f128") .ugt (R "bfuel") (R "c128_pe")
                                   , .andi1 (R "pe_t1") (R "litStream") (R "pe_cnt1")
                                   , .andi1 (R "pe_t2") (R "pe_ctx0") (R "pe_f128")
                                   , .andi1 (R "pe_tail_cand") (R "pe_t1") (R "pe_t2")
                                   , .cmpi64 (R "pc_pos") .ugt (R "c") (R "c0")
                                   , .cmpi64 (R "pc_lt") .ult (R "c") (R "ecap_w")
                                   , .andi1 (R "pc_ok") (R "pc_pos") (R "pc_lt")
                                   , .selectI64 (R "pc_sl") (R "pc_ok") (R "c") (R "c0") ] ++
                                   stLoadExprWord (R "pc_w0") 0 (R "pc_sl") 17940 ++
                                   [ .shrui64 (R "pc_sc") (R "pc_w0") (R "sshift_w")
                                   , .andi64 (R "pc_tg") (R "pc_w0") (R "tmask_w")
                                   , .cmpi64 (R "pc_cl0") .eq (R "pc_sc") (R "c1")
                                   , .andi1 (R "pc_cl") (R "pc_ok") (R "pc_cl0")
                                   , .cmpi64 (R "pc_bv0") .eq (R "pc_tg") (R "c0")
                                   , .andi1 (R "pc_bv") (R "pc_ok") (R "pc_bv0") ])
                              , .ifI64 (R "pc_bv_slot") (R "pc_bv")
                                  [ .ops
                                      (stLoadArr (R "pc_bvi") OFF_E_A (R "pc_sl") 17945 ++
                                       [ .cmpi64 (R "pc_bvin") .ult (R "pc_bvi") (.proj "sp_env" 2) ])
                                  , .ifI64 (R "pc_bv_lu") (R "pc_bvin")
                                      [ .ops
                                          ([ .subi64 (R "pc_em1") (.proj "sp_env" 2) (R "c1")
                                           , .subi64 (R "pc_esl") (R "pc_em1") (R "pc_bvi") ] ++
                                           stLoadArr (R "pc_ev") OFF_WORK_C (R "pc_esl") 17950) ]
                                      (R "pc_ev") [] (R "c0") ]
                                  (R "pc_bv_lu") [] (R "c0")
                              , .ops
                                  [ .cmpi64 (R "pc_bv_free0") .eq (R "pc_bv_slot") (R "c0")
                                  , .andi1 (R "pc_bv_free") (R "pc_bv") (R "pc_bv_free0") ]
                              , .ifI64 (R "prj_env_notfree") (R "pc_bv_free")
                                  [] (R "c0")
                                  [ .ifI64 (R "ph") (R "pe_tail_cand")
                                      [] (R "c0")
                                      [ .ops [ .callI64 (R "ph_s") "tlean_k_wenv_snapshot" [R "st", .proj "sp_env" 2] ] ]
                                      (R "ph_s")
                                  , .ops [ .cmpi64 (R "ph_ok") .ugt (R "ph") (R "c0") ]
                                  , .ifI64 (R "prj_env_step") (R "ph_ok")
                                      [ .ops
                                          [ .shli64 (R "ph_hi") (R "ph") (R "f32")
                                          , .ori64 (R "pt0") (R "tbit_w") (R "ph_hi")
                                          , .ori64 (R "pt1") (R "pt0") (R "c")
                                          , .selectI64 (R "p_t0") (R "pc_cl") (R "c") (R "pt1")
                                          , .selectI64 (R "p_target") (R "pc_bv") (R "pc_bv_slot") (R "p_t0")
                                          , .cmpi64 (R "pt_is_th") .ugt (R "p_target") (R "maxCanon_w") ]
                                      , .ifI64 (R "pfld_e") (R "pt_is_th")
                                          [ .ops [ .callI64 (R "pfld_th_v") "tlean_k_proj_thunk" [R "st", R "p_target", R "target_idx", R "f1"] ] ]
                                          (R "pfld_th_v")
                                          [ .ops
                                              [ .callI64 (R "pe_cw") "tlean_k_whnf" [R "st", R "p_target", R "f1"]
                                              , .callI64 (R "pfld_can_v") "tlean_k_extract_ctor_field" [R "st", R "pe_cw", R "target_idx"] ] ]
                                          (R "pfld_can_v")
                                      , .ops [ .cmpi64 (R "pfld_e_ok") .ugt (R "pfld_e") (R "c0") ]
                                      , .ifI64 (R "pe_res") (R "pfld_e_ok")
                                          [ .ops [ .cmpi64 (R "pe_th") .ugt (R "pfld_e") (R "maxCanon_w") ]
                                          , .ifI64 (R "pe_pk") (R "pe_th")
                                              [ .ops [ .callI64 (R "pe_unp") "tlean_k_wenv_unpack" [R "st", R "pfld_e"] ] ]
                                              (R "pe_unp")
                                              [ .ops [ .addi64 (R "pe_p1") (R "pfld_e") (R "c1") ] ]
                                              (R "pe_p1") ]
                                          (R "pe_pk")
                                          [ .ops [ .callI64 (R "pe_rst") "tlean_k_wenv_restore" [R "st", R "ph"] ] ]
                                          (R "c0") ]
                                      (R "pe_res")
                                      [ .ops
                                          [ .callI64 (R "pc_mat") "tlean_k_env_subst"
                                              [R "st", R "c", .proj "sp_env" 2, R "termDepth"]
                                          , .cmpi64 (R "pc_same") .eq (R "pc_mat") (R "c") ]
                                      , .ifI64 (R "prj_hd") (R "pc_same")
                                          [] (.proj "sp_u" 0)
                                          [ .ops
                                              [ .callI64 (R "prj_nb") "tlean_k_rebuild"
                                                  [R "st", R "c9", R "a", R "b", R "pc_mat"] ] ]
                                          (R "prj_nb")
                                      , .ops [ .addi64 (R "prj_hd_p1") (R "prj_hd") (R "c1") ] ]
                                      (R "prj_hd_p1") ]
                                  (R "prj_env_step") ]
                              (R "prj_env_notfree")
                              [ .ops
                                  (stLoadConst (R "ctxLen_p") K_CTX_LEN 17610 ++
                                   [ .constI64 (R "c128_p") 128
                                   , .cmpi64 (R "cnt_1") .eq (.proj "sp_u" 1) (R "c1")
                                   , .cmpi64 (R "ctx_0") .eq (R "ctxLen_p") (R "c0")
                                   , .cmpi64 (R "f_128") .ugt (R "bfuel") (R "c128_p")
                                   , .andi1 (R "tr1") (R "litStream") (R "cnt_1")
                                   , .andi1 (R "tr2") (R "ctx_0") (R "f_128")
                                   , .andi1 (R "try_tail") (R "tr1") (R "tr2")
                                   ])
                              , .ifI64 (R "tail_res") (R "try_tail")
                                  [ .ops
                                      (stLoadArr (R "tr_arg_raw") OFF_WORK_D (R "sp0") 17500 ++
                                       stLoadArr (R "tr_ctg") OFF_E_TAG (R "c") 17503 ++
                                       [ .cmpi64 (R "tr_c_app") .eq (R "tr_ctg") (R "c3")
                                       , .cmpi64 (R "tr_arg_th") .ugt (R "tr_arg_raw") (R "maxCanon_w") ])
                                  , .ifI64 (R "tr_v_ok") (R "tr_c_app")
                                      [ .ifI64 (R "tr_arg") (R "tr_arg_th")
                                          [ .ops
                                              ([ .callI64 (R "tr_am") "tlean_k_materialize_thunk" [R "st", R "tr_arg_raw", R "termDepth"] ] ++
                                               stStoreArr OFF_WORK_D (R "sp0") (R "tr_am") 17506) ]
                                          (R "tr_am") [] (R "tr_arg_raw")
                                      , .ops [ .callI64 (R "tr_v") "tlean_k_tail_run" [R "st", .proj "sp_u" 0, R "tr_arg", R "bfuel", held] ] ]
                                      (R "tr_v") [] (R "c0") ]
                                  (R "tr_v_ok") [] (R "c0")
                              , .ops [ .cmpi64 (R "tail_hit") .ugt (R "tail_res") (R "c0") ]
                              , .ifI64 (R "st_tail") (R "tail_hit")
                                  [ .ops (stStoreConst K_SPINE_TAIL (R "tail_res") 17510) ] (R "c0")
                                  [ .ops
                                      [ .callI64 (R "cw_p") "tlean_k_whnf" [R "st", R "c", R "f1"]
                                      , .callI64 (R "pfld") "tlean_k_extract_ctor_field" [R "st", R "cw_p", R "target_idx"]
                                      , .cmpi64 (R "pfld_ok") .ugt (R "pfld") (R "c0")
                                      , .addi64 (R "pfld_p1") (R "pfld") (R "c1")
                                      , .selectI64 (R "st_prj") (R "pfld_ok") (R "pfld_p1") (R "c0") ]
                                  ] (R "st_prj")
                              ] (R "st_tail")
                          ] (R "st_proj_env")
                          [ .ifI64 (R "st_lit") (R "openLit")
                              [ .ops [ .addi64 (R "a_p1") (R "a") (R "c1") ] ] (R "a_p1")
                              [ .ifI64 (R "st_fvar") (R "is_fvar_h")
                                  [ .ops
                                      ([ .constI64 (R "fcap_w") FVAR_CAP
                                       , .cmpi64 (R "fv_pos") .ugt (R "a") (R "c0")
                                       , .cmpi64 (R "fv_cap") .ult (R "a") (R "fcap_w")
                                       , .andi1 (R "fv_in") (R "fv_pos") (R "fv_cap")
                                       , .selectI64 (R "fv_idx") (R "fv_in") (R "a") (R "c0")
                                       ] ++
                                       stLoadArr (R "fv_val") OFF_FVAR_VAL (R "fv_idx") 17490 ++
                                       [ .cmpi64 (R "fv_nz") .ugt (R "fv_val") (R "c0")
                                       , .andi1 (R "fv_unfold") (R "fv_in") (R "fv_nz")
                                       , .addi64 (R "fv_p1") (R "fv_val") (R "c1")
                                       , .selectI64 (R "fv_next") (R "fv_unfold") (R "fv_p1") (R "c0") ])
                                  ] (R "fv_next") [] (R "c0")
                              ] (R "st_fvar")
                          ] (R "st_lit")
                      ] (R "st_proj")
                  ] (R "st_const")
              ] (R "st_let")
          ] (R "st_beta")
      , .ops
          (stLoadConst (R "next_sp") K_SPINE_SP 17320 ++
           [ .cmpi64 (R "step_cont") .ugt (R "wh_step") (R "c0")
           , .andi64 (R "step_lo") (R "wh_step") (R "lowBits")
           , .subi64 (R "step_cur") (R "step_lo") (R "c1")
           , .shrui64 (R "step_env") (R "wh_step") (R "f32")
           , .subi64 (R "next_cnt") (R "next_sp") (R "sp0")
           , .selectI64 (R "y_cur") (R "step_cont") (R "step_cur") (.proj "sp_u" 0)
           , .selectI64 (R "y_cnt") (R "step_cont") (R "next_cnt") (.proj "sp_u" 1)
           , .selectI64 (R "y_env") (R "step_cont") (R "step_env") (.proj "sp_env" 2)
           , .selectI64 (R "y_fuel") (R "step_cont") (R "f1_loop") (R "bfuel")
           , .selectI64 (R "y_chg") (R "step_cont") (R "c1") (R "bchg")
           , .selectI64 (R "y_go") (R "step_cont") (R "c1") (R "c0")
           ])
      ])
      [R "y_cur", R "y_cnt", R "y_env", R "y_fuel", R "y_chg", R "y_go"] ]

/-- Weak-head normal form (`beta`, `zeta`, `delta`, `.proj`, `Quot.lift`/`Quot.mk`, `Nat` literals)
    with Wave 13-2 tagged lazy spine thunks in `OFF_WORK_D`/`OFF_WORK_C` and L2 scratch WHNF filter. -/
private def lowerKernelWhnfMode (seek : Bool) : MLIRFunc :=
  let self := if seek then "tlean_k_seek" else "tlean_k_whnf"
  let params := if seek then [(R "held", MLIRType.i64)] else []
  let cache := if seek then R "c0" else R "c1"
  let held := if seek then R "held" else R "c0"
  { name := self
    params := [(R "st", .ptr), (R "e", .i64), (R "fuel", .i64)] ++ params
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c7") 7
          , .constI64 (R "c9") 9
          , .constI64 (R "if_c16") 16
          , .constI64 (R "f32") 32
          , .constI64 (R "termDepth") streamTermDepth
          , .cmpi64 (R "f0") .eq (R "fuel") (R "c0")
          , .cmpi64 (R "ez") .eq (R "e") (R "c0")
          , .ori1 (R "ret_e") (R "f0") (R "ez")
          ]
      , .ifI64 (R "res") (R "ret_e")
          [ .ops
              (stLoadConst (R "trips") K_WH_TRIPS 9000 ++
               [ .constI64 (R "tripCap") typeMemoBase
               , .cmpi64 (R "canTrip") .ult (R "trips") (R "tripCap")
               , .andi1 (R "depleted") (R "canTrip") (R "f0")
               , .addi64 (R "tripInc") (R "trips") (R "c1")
               , .selectI64 (R "tripNext") (R "depleted") (R "tripInc") (R "trips") ] ++
               stStoreConst K_WH_TRIPS (R "tripNext") 9010) ]
          (R "e")
          [ .ops
              (stLoadArr (R "fastTg") OFF_E_TAG (R "e") 5 ++
               lowerNatTag (R "fastTg") (R "c7") (R "fastNat") 16010 ++
               [ .constI64 (R "fastFvTag") E_FVAR_TAG
               , .cmpi64 (R "fastBv") .eq (R "fastTg") (R "c0")
               , .cmpi64 (R "fastSort") .eq (R "fastTg") (R "c1")
               , .cmpi64 (R "fastLam") .eq (R "fastTg") (R "c4")
               , .cmpi64 (R "fastPi") .eq (R "fastTg") (R "c5")
               , .cmpi64 (R "fastCst") .eq (R "fastTg") (R "c2")
               , .cmpi64 (R "fastFv") .eq (R "fastTg") (R "fastFvTag")
               , .ori1 (R "fast01") (R "fastBv") (R "fastSort")
               , .ori1 (R "fast45") (R "fastLam") (R "fastPi")
               , .ori1 (R "fast0145") (R "fast01") (R "fast45")
               , .ori1 (R "fastLeaf0") (R "fast0145") (R "fastNat") ])
          , .ifI64 (R "whnfLeafRes") (R "fastLeaf0") [] (R "e")
              [ .ops [ .ori1 (R "fastCF") (R "fastCst") (R "fastFv") ]
              , .ifI64 (R "fastCFSkip") (R "fastCF")
                  [ .ops (stLoadArr (R "fastA") OFF_E_A (R "e") 6)
                  , .ifI64 (R "fastCFRes") (R "fastCst")
                      [ .ops
                          [ .constI64 (R "fastCCap") C_CAP
                          , .cmpi64 (R "fastCIn") .ult (R "fastA") (R "fastCCap") ]
                      , .ifI64 (R "fastCOut") (R "fastCIn")
                          [ .ops
                              (stLoadArr (R "fastCd") OFF_C_DEF (R "fastA") 7 ++
                               stLoadArr (R "fastCv") OFF_C_VAL (R "fastA") 16090 ++
                               [ .cmpi64 (R "fastIsDef0") .eq (R "fastCd") (R "c2")
                               , .cmpi64 (R "fastHasVal") .ugt (R "fastCv") (R "c0")
                               , .andi1 (R "fastIsDef") (R "fastIsDef0") (R "fastHasVal")
                               , .selectI64 (R "fastCVal") (R "fastIsDef") (R "c0") (R "c1") ]) ]
                          (R "fastCVal") [] (R "c1") ]
                      (R "fastCOut")
                      [ .ops
                          [ .constI64 (R "fastFCap") FVAR_CAP
                          , .cmpi64 (R "fastFPos") .ugt (R "fastA") (R "c0")
                          , .cmpi64 (R "fastFIn0") .ult (R "fastA") (R "fastFCap")
                          , .andi1 (R "fastFIn") (R "fastFPos") (R "fastFIn0") ]
                      , .ifI64 (R "fastFOut") (R "fastFIn")
                          [ .ops
                              (stLoadArr (R "fastFVal") OFF_FVAR_VAL (R "fastA") 8 ++
                               [ .cmpi64 (R "fastFHas") .ugt (R "fastFVal") (R "c0")
                               , .selectI64 (R "fastFRet") (R "fastFHas") (R "c0") (R "c1") ]) ]
                          (R "fastFRet") [] (R "c1") ]
                      (R "fastFOut") ]
                  (R "fastCFRes") [] (R "c0")
              , .ops [ .cmpi64 (R "fastLeaf2") .eq (R "fastCFSkip") (R "c1") ]
              , .ifI64 (R "whnfLeaf2") (R "fastLeaf2") [] (R "e")
                  [ .ops [ .cmpi64 (R "fastIsApp") .eq (R "fastTg") (R "c3") ]
                  , .ifI64 (R "fastAppSkip") (R "fastIsApp")
                      [ .whileI64 "fast_app_hd" [R "e"]
                          [R "fah_cur"]
                          ([ .constI64 (R "fah_ecap") E_CAP
                           , .cmpi64 (R "fah_pos") .ugt (R "fah_cur") (R "c0")
                           , .cmpi64 (R "fah_lt") .ult (R "fah_cur") (R "fah_ecap")
                           , .andi1 (R "fah_in") (R "fah_pos") (R "fah_lt")
                           , .selectI64 (R "fah_sl") (R "fah_in") (R "fah_cur") (R "c0") ] ++
                           stLoadArr (R "fah_tg") OFF_E_TAG (R "fah_sl") 16020 ++
                           [ .cmpi64 (R "fah_app") .eq (R "fah_tg") (R "c3")
                           , .andi1 (R "fah_go") (R "fah_in") (R "fah_app") ])
                          (R "fah_go")
                          [R "bfah_cur"]
                          (stLoadArr (R "bfah_fn") OFF_E_A (R "bfah_cur") 16025)
                          [R "bfah_fn"]
                      , .ops
                          (stLoadArr (R "fah_htg") OFF_E_TAG (.proj "fast_app_hd" 0) 16030 ++
                           lowerNatTag (R "fah_htg") (R "c7") (R "fah_hnat") 16035 ++
                           [ .cmpi64 (R "fah_hbv") .eq (R "fah_htg") (R "c0")
                           , .cmpi64 (R "fah_hsrt") .eq (R "fah_htg") (R "c1")
                           , .cmpi64 (R "fah_hpi") .eq (R "fah_htg") (R "c5")
                           , .cmpi64 (R "fah_hcst") .eq (R "fah_htg") (R "c2")
                           , .cmpi64 (R "fah_hfv") .eq (R "fah_htg") (R "fastFvTag")
                           , .ori1 (R "fah_h01") (R "fah_hbv") (R "fah_hsrt")
                           , .ori1 (R "fah_h015") (R "fah_h01") (R "fah_hpi")
                           , .ori1 (R "fah_hleaf") (R "fah_h015") (R "fah_hnat") ])
                      , .ifI64 (R "fah_res") (R "fah_hleaf") [] (R "c1")
                          [ .ifI64 (R "fah_cst_r") (R "fah_hcst")
                              [ .ops
                                  (stLoadArr (R "fah_cid") OFF_E_A (.proj "fast_app_hd" 0) 16040 ++
                                   [ .constI64 (R "fah_ccap") C_CAP
                                   , .cmpi64 (R "fah_cin") .ult (R "fah_cid") (R "fah_ccap") ])
                              , .ifI64 (R "fah_cin_r") (R "fah_cin")
                                  [ .ops
                                      (stLoadArr (R "fah_cd") OFF_C_DEF (R "fah_cid") 16045 ++
                                       stLoadArr (R "fah_cval") OFF_C_VAL (R "fah_cid") 16095 ++
                                       stLoadConst (R "fah_ql") K_QUOT_LIFT_CID 16050 ++
                                       stLoadConst (R "fah_ns") K_NAT_SUCC_CID 16055 ++
                                       [ .cmpi64 (R "fah_is2_0") .eq (R "fah_cd") (R "c2")
                                       , .cmpi64 (R "fah_hasv") .ugt (R "fah_cval") (R "c0")
                                       , .andi1 (R "fah_is2") (R "fah_is2_0") (R "fah_hasv")
                                       , .cmpi64 (R "fah_is5") .eq (R "fah_cd") (R "c5")
                                       , .cmpi64 (R "fah_isq") .eq (R "fah_cid") (R "fah_ql")
                                       , .cmpi64 (R "fah_isn") .eq (R "fah_cid") (R "fah_ns")
                                       , .ori1 (R "fah_r0") (R "fah_is2") (R "fah_is5")
                                       , .ori1 (R "fah_r1") (R "fah_isq") (R "fah_isn")
                                       , .ori1 (R "fah_red") (R "fah_r0") (R "fah_r1")
                                       , .selectI64 (R "fah_cv") (R "fah_red") (R "c0") (R "c1") ]) ]
                                  (R "fah_cv") [] (R "c1") ]
                              (R "fah_cin_r")
                              [ .ifI64 (R "fah_fv_r") (R "fah_hfv")
                                  [ .ops
                                      (stLoadArr (R "fah_fid") OFF_E_A (.proj "fast_app_hd" 0) 16060 ++
                                       [ .constI64 (R "fah_fcap") FVAR_CAP
                                       , .cmpi64 (R "fah_fpos") .ugt (R "fah_fid") (R "c0")
                                       , .cmpi64 (R "fah_flt") .ult (R "fah_fid") (R "fah_fcap")
                                       , .andi1 (R "fah_fin") (R "fah_fpos") (R "fah_flt") ])
                                  , .ifI64 (R "fah_fin_r") (R "fah_fin")
                                      [ .ops
                                          (stLoadArr (R "fah_fval") OFF_FVAR_VAL (R "fah_fid") 16065 ++
                                           [ .cmpi64 (R "fah_fhas") .ugt (R "fah_fval") (R "c0")
                                           , .selectI64 (R "fah_fv") (R "fah_fhas") (R "c0") (R "c1") ]) ]
                                      (R "fah_fv") [] (R "c1") ]
                                  (R "fah_fin_r") [] (R "c0") ]
                              (R "fah_fv_r") ]
                          (R "fah_cst_r") ]
                      (R "fah_res") [] (R "c0")
                  , .ops [ .cmpi64 (R "fastAppDone") .eq (R "fastAppSkip") (R "c1") ]
                  , .ifI64 (R "whnfAppDone") (R "fastAppDone") [] (R "e")
                  (wrapWhnfCache seek cache
                      ([ .ops
                          (stLoadConst (R "sp0") K_SPINE_SP 17200 ++
                           stLoadConst (R "wdepth0") K_WENV_DEPTH 17900 ++
                           [ .constI64 (R "wcap") WORK_CAP
                           , .constI64 (R "ecap_w") E_CAP
                           , .constI64 (R "tmask_w") E_TAG_MASK
                           , .constI64 (R "sshift_w") E_SCOPE_SHIFT
                           , .constI64 (R "tbit_w") THUNK_BIT
                           , .constI64 (R "maxCanon_w") THUNK_MAX_CANON
                           , .constI64 (R "low32_w") THUNK_LOW32_MASK
                           , .constI64 (R "litTag") 8
                           , .subi64 (R "fuel_m1") (R "fuel") (R "c1")
                           , .constI64 (R "c2047") 2047
                           , .cmpi64 (R "big_fuel") .ugt (R "fuel") (R "c2047")
                           , .shli64 (R "fuel_x2") (R "fuel") (R "c1")
                           , .shli64 (R "fuel_x4") (R "fuel") (R "c2")
                           , .selectI64 (R "wh_fuel") (R "big_fuel") (R "fuel_x4") (R "fuel_x2")
                           , .cmpi64 (R "litStream") .ugt (R "memo_limit_eff") (R "c0")
                           , .cmpi64 (R "wdepth_is0") .eq (R "wdepth0") (R "c0")
                           , .addi64 (R "wdepth1") (R "wdepth0") (R "c1")
                           ] ++
                           stStoreConst K_SPINE_TAIL (R "c0") 17205 ++
                           stStoreConst K_WENV_DEPTH (R "wdepth1") 17902)
                      , .ifI64 (R "wenv_rst") (R "wdepth_is0")
                          [ .ops
                              (stLoadConst (R "wgen0") K_WENV_GEN 17904 ++
                               [ .addi64 (R "wgen1") (R "wgen0") (R "c1") ] ++
                               stStoreConst K_WENV_VAL_NEXT (R "c0") 17906 ++
                               stStoreConst K_WENV_META_NEXT (R "c1") 17908 ++
                               stStoreConst K_WENV_GEN (R "wgen1") 17910) ]
                          (R "c0") [] (R "c0")
                      , .ops
                          (stLoadConst (R "w_vSave") K_WENV_VAL_NEXT 17914 ++
                           stLoadConst (R "w_mSave") K_WENV_META_NEXT 17916) ] ++
                      whLoopStmts seek true held (R "e") (R "c0") (R "c0") ++
                      [ .ops (stStoreConst K_SPINE_SP (R "sp0") 17340 ++
                              stLoadConst (R "tail_out") K_SPINE_TAIL 17345 ++
                              stStoreConst K_SPINE_TAIL (R "c0") 17348 ++
                              [ .cmpi64 (R "has_tail") .ugt (R "tail_out") (R "c0")
                              , .cmpi64 (R "any_chg") .eq (.proj "wh_loop" 4) (R "c0") ])
                      , .ifI64 (R "r_let") (R "has_tail")
                          [] (R "tail_out")
                          [ .ifI64 (R "r_let_nt") (R "any_chg")
                              [] (R "e")
                              [ .ops [ .cmpi64 (R "has_fenv") .ugt (.proj "wh_loop" 2) (R "c0") ]
                              , .ifI64 (R "wh_head_mat") (R "has_fenv")
                                  [ .ops
                                      [ .callI64 (R "wh_hsub") "tlean_k_env_subst"
                                          [R "st", .proj "wh_loop" 0, .proj "wh_loop" 2, R "termDepth"] ] ]
                                  (R "wh_hsub") [] (.proj "wh_loop" 0)
                              , .whileStmts "wh_reb" [.proj "wh_loop" 1, R "wh_head_mat"]
                                  [R "rb_i", R "rb_acc"]
                                  [ .cmpi64 (R "rb_gt") .ugt (R "rb_i") (R "c0") ]
                                  (R "rb_gt")
                                  [R "brb_i", R "brb_acc"]
                                  [ .ops
                                      ([ .subi64 (R "brb_im1") (R "brb_i") (R "c1")
                                       , .addi64 (R "brb_sp") (R "sp0") (R "brb_im1") ] ++
                                       stLoadArr (R "brb_arg_raw") OFF_WORK_D (R "brb_sp") 17330 ++
                                       [ .cmpi64 (R "brb_is_th") .ugt (R "brb_arg_raw") (R "maxCanon_w") ])
                                  , .ifI64 (R "brb_arg") (R "brb_is_th")
                                      [ .ops [ .callI64 (R "brb_m") "tlean_k_materialize_thunk" [R "st", R "brb_arg_raw", R "termDepth"] ] ]
                                      (R "brb_m") [] (R "brb_arg_raw")
                                  , .ops
                                      [ .callI64 (R "brb_nacc") "tlean_k_rebuild" [R "st", R "c3", R "brb_acc", R "brb_arg", R "c0"] ] ]
                                  [R "brb_im1", R "brb_nacc"]
                              ]
                              (.proj "wh_reb" 1)
                          ]
                          (R "r_let_nt")
                      , .ops
                          (stStoreConst K_WENV_VAL_NEXT (R "w_vSave") 17924 ++
                           stStoreConst K_WENV_META_NEXT (R "w_mSave") 17928 ++
                           stStoreConst K_WENV_DEPTH (R "wdepth0") 17912) ]))
                (if seek then R "r_let" else R "wcache") ]
              (R "whnfAppDone") ]
              (R "whnfLeaf2")
      ]
      (R "whnfLeafRes")
    ]
    retVal := R "res"
  }

def lowerKernelWhnf : MLIRFunc := lowerKernelWhnfMode false

def lowerKernelSeek : MLIRFunc := lowerKernelWhnfMode true

/-- Try structure eta: `ctorSide =?= otherSide` when `ctorSide` is a full
    constructor application of a non-Prop 1-constructor structure `S`
    (with 0 indices) matching the inferred type of `otherSide`. -/
def lowerKernelTryStructEta : MLIRFunc :=
  { name := "tlean_k_try_struct_eta"
    params := [(R "st", .ptr), (R "ctorSide", .i64), (R "otherSide", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c9") 9
          , .constI64 (R "c64") 64
          , .constI64 (R "c128") 128
          , .constI64 (R "ccap") C_CAP
          ]
      , .whileI64 "csp" [R "ctorSide", R "c0"]
          [R "ce", R "cn"]
          (stLoadArr (R "ctg") OFF_E_TAG (R "ce") 10 ++
           [ .cmpi64 (R "c_app") .eq (R "ctg") (R "c3")
           , .cmpi64 (R "c_lt") .ult (R "cn") (R "c64")
           , .andi1 (R "c_go") (R "c_app") (R "c_lt")
           ])
          (R "c_go")
          [R "bce", R "bcn"]
          (stLoadArr (R "bcfn") OFF_E_A (R "bce") 20 ++
           [ .addi64 (R "bcn1") (R "bcn") (R "c1") ])
          [R "bcfn", R "bcn1"]
      , .ops
          ([ .addi64 (R "chd") (.proj "csp" 0) (R "c0")
           , .addi64 (R "nargs") (.proj "csp" 1) (R "c0")
           ] ++
           stLoadArr (R "chd_tg") OFF_E_TAG (R "chd") 30 ++
           stLoadArr (R "ccid") OFF_E_A (R "chd") 40 ++
           stLoadArr (R "clvls") OFF_E_B (R "chd") 50 ++
           [ .cmpi64 (R "ch_cst") .eq (R "chd_tg") (R "c2")
           , .cmpi64 (R "ch_cap") .ult (R "ccid") (R "ccap")
           , .andi1 (R "ch_ok") (R "ch_cst") (R "ch_cap")
           , .selectI64 (R "sccid") (R "ch_ok") (R "ccid") (R "c0")
           ] ++
           stLoadArr (R "cdef") OFF_C_DEF (R "sccid") 60 ++
           [ .cmpi64 (R "is_ctor") .eq (R "cdef") (R "c4")
           , .andi1 (R "ctor_ok") (R "ch_ok") (R "is_ctor")
           ])
      , .ifI64 (R "res") (R "ctor_ok")
          [ .ops (stLoadArr (R "cty") OFF_C_TY (R "sccid") 160)
          , .whileI64 "cpi" [R "cty", R "c0"]
              [R "pe", R "pn"]
              (stLoadArr (R "ptg") OFF_E_TAG (R "pe") 170 ++
               [ .cmpi64 (R "p_pi") .eq (R "ptg") (R "c5")
               , .cmpi64 (R "p_lt") .ult (R "pn") (R "c128")
               , .andi1 (R "p_go") (R "p_pi") (R "p_lt")
               ])
              (R "p_go")
              [R "bpe", R "bpn"]
              (stLoadArr (R "bpcod") OFF_E_B (R "bpe") 180 ++
               [ .addi64 (R "bpn1") (R "bpn") (R "c1") ])
              [R "bpcod", R "bpn1"]
          , .whileI64 "crt" [(.proj "cpi" 0), R "c0"]
              [R "re", R "rn"]
              (stLoadArr (R "rtg") OFF_E_TAG (R "re") 190 ++
               [ .cmpi64 (R "r_app") .eq (R "rtg") (R "c3")
               , .cmpi64 (R "r_lt") .ult (R "rn") (R "c128")
               , .andi1 (R "r_go") (R "r_app") (R "r_lt")
               ])
              (R "r_go")
              [R "bre", R "brn"]
              (stLoadArr (R "brfn") OFF_E_A (R "bre") 200 ++
               [ .addi64 (R "brn1") (R "brn") (R "c1") ])
              [R "brfn", R "brn1"]
          , .ops
              (stLoadArr (R "rhd_tg") OFF_E_TAG (.proj "crt" 0) 210 ++
               stLoadArr (R "scid") OFF_E_A (.proj "crt" 0) 220 ++
               [ .cmpi64 (R "r_cst") .eq (R "rhd_tg") (R "c2")
               , .cmpi64 (R "r_cap") .ult (R "scid") (R "ccap")
               , .andi1 (R "r_ok") (R "r_cst") (R "r_cap")
               , .selectI64 (R "sscid") (R "r_ok") (R "scid") (R "c0")
               ] ++
               stLoadArr (R "is_st") OFF_C_STRUCT (R "sscid") 120 ++
               stLoadArr (R "eta_ctor") OFF_C_CTORS (R "sscid") 7800 ++
               stLoadConst (R "eta_stream") K_EXPORT_MASK 7810 ++
               stLoadArr (R "is_prp") OFF_C_ISPROP (R "sscid") 130 ++
               stLoadArr (R "np") OFF_C_IND_NP (R "sscid") 140 ++
               stLoadArr (R "sfp") OFF_C_SFIELDS (R "sscid") 150 ++
               stLoadArr (R "os_tg") OFF_E_TAG (R "otherSide") 225 ++
               [ .callI64 (R "nf") "tlean_k_pool_len" [R "st", R "sfp"]
               , .addi64 (R "tot") (R "np") (R "nf")
               , .cmpi64 (R "proj_st") .eq (R "is_st") (R "c1")
               , .cmpi64 (R "eta_legacy") .eq (R "eta_stream") (R "c0")
               , .cmpi64 (R "eta_cert") .eq (R "eta_ctor") (R "sccid")
               , .ori1 (R "eta_allowed") (R "eta_legacy") (R "eta_cert")
               , .andi1 (R "st1") (R "proj_st") (R "eta_allowed")
               , .cmpi64 (R "prp0") .eq (R "is_prp") (R "c0")
               , .cmpi64 (R "c_tot") .eq (R "nargs") (R "tot")
               , .cmpi64 (R "os_srt") .eq (R "os_tg") (R "c1")
               , .cmpi64 (R "os_lam") .eq (R "os_tg") (R "c4")
               , .cmpi64 (R "os_pi") .eq (R "os_tg") (R "c5")
               , .ori1 (R "os_sl") (R "os_srt") (R "os_lam")
               , .ori1 (R "os_bad") (R "os_sl") (R "os_pi")
               , .selectI64 (R "os_not_slp") (R "os_bad") (R "c0") (R "c1")
               , .cmpi64 (R "os_ok0") .eq (R "os_not_slp") (R "c1")
               , .andi1 (R "k1") (R "r_ok") (R "st1")
               , .andi1 (R "k2") (R "prp0") (R "c_tot")
               , .andi1 (R "k3") (R "k1") (R "k2")
               , .andi1 (R "st_pre") (R "k3") (R "os_ok0")
               ])
          , .ifI64 (R "r_st") (R "st_pre")
              [ .whileI64 "ocsp" [R "otherSide", R "c0"]
                  [R "oce", R "ocn"]
                  (stLoadArr (R "octg") OFF_E_TAG (R "oce") 330 ++
                   [ .cmpi64 (R "oc_app") .eq (R "octg") (R "c3")
                   , .cmpi64 (R "oc_lt") .ult (R "ocn") (R "c64")
                   , .andi1 (R "oc_go") (R "oc_app") (R "oc_lt")
                   ])
                  (R "oc_go")
                  [R "boce", R "bocn"]
                  (stLoadArr (R "bocfn") OFF_E_A (R "boce") 340 ++
                   [ .addi64 (R "bocn1") (R "bocn") (R "c1") ])
                  [R "bocfn", R "bocn1"]
              , .ops
                  (stLoadArr (R "ochd_tg") OFF_E_TAG (.proj "ocsp" 0) 350 ++
                   stLoadArr (R "ochd_cid") OFF_E_A (.proj "ocsp" 0) 360 ++
                   [ .cmpi64 (R "oc_cst") .eq (R "ochd_tg") (R "c2")
                   , .cmpi64 (R "oc_same") .eq (R "ochd_cid") (R "ccid")
                   , .andi1 (R "both_ctor") (R "oc_cst") (R "oc_same")
                   , .selectI64 (R "not_bc_i") (R "both_ctor") (R "c0") (R "c1")
                   , .cmpi64 (R "not_bc") .eq (R "not_bc_i") (R "c1")
                   ])
              , .ifI64 (R "r_nbc") (R "not_bc")
                  [ .ops
                      [ .callI64 (R "oty") "tlean_k_infer_type_fast" [R "st", R "otherSide", R "c64"]
                      , .cmpi64 (R "oty_ok") .ugt (R "oty") (R "c0")
                      ]
                  , .ifI64 (R "r_oty") (R "oty_ok")
                      [ .ops [ .callI64 (R "otw") "tlean_k_whnf" [R "st", R "oty", R "c64"] ]
                      , .whileI64 "osp" [R "otw", R "c0"]
                          [R "oe", R "on"]
                          (stLoadArr (R "otg") OFF_E_TAG (R "oe") 70 ++
                           [ .cmpi64 (R "o_app") .eq (R "otg") (R "c3")
                           , .cmpi64 (R "o_lt") .ult (R "on") (R "c64")
                           , .andi1 (R "o_go") (R "o_app") (R "o_lt")
                           ])
                          (R "o_go")
                          [R "boe", R "bon"]
                          (stLoadArr (R "bofn") OFF_E_A (R "boe") 80 ++
                           [ .addi64 (R "bon1") (R "bon") (R "c1") ])
                          [R "bofn", R "bon1"]
                      , .ops
                          ([ .addi64 (R "ohd") (.proj "osp" 0) (R "c0")
                           , .addi64 (R "onargs") (.proj "osp" 1) (R "c0")
                           ] ++
                           stLoadArr (R "ohd_tg") OFF_E_TAG (R "ohd") 90 ++
                           stLoadArr (R "ohd_cid") OFF_E_A (R "ohd") 100 ++
                           stLoadArr (R "olvls") OFF_E_B (R "ohd") 110 ++
                           [ .cmpi64 (R "oh_cst") .eq (R "ohd_tg") (R "c2")
                           , .cmpi64 (R "oh_scid") .eq (R "ohd_cid") (R "scid")
                           , .cmpi64 (R "o_np") .eq (R "onargs") (R "np")
                           , .andi1 (R "oh_12") (R "oh_cst") (R "oh_scid")
                           , .andi1 (R "cmatch") (R "oh_12") (R "o_np")
                           ])
                      , .ifI64 (R "r_cm") (R "cmatch")
                      [ .whileI64 "ul" [R "clvls", R "olvls", R "c1"]
                          [R "up1", R "up2", R "uok"]
                          [ .cmpi64 (R "u1_nz") .ugt (R "up1") (R "c0")
                          , .cmpi64 (R "u2_nz") .ugt (R "up2") (R "c0")
                          , .cmpi64 (R "uok1") .eq (R "uok") (R "c1")
                          , .andi1 (R "u12") (R "u1_nz") (R "u2_nz")
                          , .andi1 (R "u_go") (R "u12") (R "uok1")
                          ]
                          (R "u_go")
                          [R "bup1", R "bup2", R "buok"]
                          (stLoadArr (R "uv1") OFF_P_VAL (R "bup1") 230 ++
                           stLoadArr (R "un1") OFF_P_NEXT (R "bup1") 240 ++
                           stLoadArr (R "uv2") OFF_P_VAL (R "bup2") 250 ++
                           stLoadArr (R "un2") OFF_P_NEXT (R "bup2") 260 ++
                           [ .callI64 (R "ueq") "tlean_k_u_eq" [R "st", R "uv1", R "uv2"] ])
                          [R "un1", R "un2", R "ueq"]
                      , .ops
                          [ .cmpi64 (R "ul_e1") .eq (.proj "ul" 0) (R "c0")
                          , .cmpi64 (R "ul_e2") .eq (.proj "ul" 1) (R "c0")
                          , .cmpi64 (R "ul_ok1") .eq (.proj "ul" 2) (R "c1")
                          , .andi1 (R "ul_e12") (R "ul_e1") (R "ul_e2")
                          , .andi1 (R "ul_ok") (R "ul_e12") (R "ul_ok1")
                          ]
                      , .ifI64 (R "r_ul") (R "ul_ok")
                          [ .whileI64 "fld" [R "ctorSide", R "nf", R "c1"]
                              [R "cur_c", R "rem", R "fok"]
                              [ .cmpi64 (R "rem_nz") .ugt (R "rem") (R "c0")
                              , .cmpi64 (R "fok1") .eq (R "fok") (R "c1")
                              , .andi1 (R "fld_go") (R "rem_nz") (R "fok1")
                              ]
                              (R "fld_go")
                              [R "bcur", R "brem", R "bfok"]
                              ([ .subi64 (R "fi") (R "brem") (R "c1") ] ++
                               stLoadArr (R "nxt_c") OFF_E_A (R "bcur") 270 ++
                               stLoadArr (R "farg") OFF_E_B (R "bcur") 280 ++
                               [ .callI64 (R "pe_fld") "tlean_k_rebuild" [R "st", R "c9", R "scid", R "fi", R "otherSide"]
                               , .callI64 (R "feq") "tlean_k_is_def_eq" [R "st", R "farg", R "pe_fld", R "fuel"]
                               ])
                              [R "nxt_c", R "fi", R "feq"]
                          , .ops [ .cmpi64 (R "fld_ok") .eq (.proj "fld" 2) (R "c1") ]
                          , .ifI64 (R "r_fld") (R "fld_ok")
                              [ .whileI64 "prm" [(.proj "fld" 0), R "otw", R "np", R "c1"]
                                  [R "pc", R "po", R "prem", R "pok"]
                                  [ .cmpi64 (R "prem_nz") .ugt (R "prem") (R "c0")
                                  , .cmpi64 (R "pok1") .eq (R "pok") (R "c1")
                                  , .andi1 (R "prm_go") (R "prem_nz") (R "pok1")
                                  ]
                                  (R "prm_go")
                                  [R "bpc", R "bpo", R "bprem", R "bpok"]
                                  (stLoadArr (R "npc") OFF_E_A (R "bpc") 290 ++
                                   stLoadArr (R "ac") OFF_E_B (R "bpc") 300 ++
                                   stLoadArr (R "npo") OFF_E_A (R "bpo") 310 ++
                                   stLoadArr (R "ao") OFF_E_B (R "bpo") 320 ++
                                   [ .callI64 (R "peq") "tlean_k_is_def_eq" [R "st", R "ac", R "ao", R "fuel"]
                                   , .subi64 (R "prem1") (R "bprem") (R "c1")
                                   ])
                                  [R "npc", R "npo", R "prem1", R "peq"]
                              ]
                              (.proj "prm" 3)
                              []
                              (R "c0")
                          ]
                          (R "r_fld")
                          []
                          (R "c0")
                      ]
                      (R "r_ul")
                      []
                      (R "c0")
                  ]
                  (R "r_cm")
                  []
                  (R "c0")
              ]
              (R "r_oty")
              []
              (R "c0")
          ]
          (R "r_nbc")
          []
          (R "c0")
      ]
      (R "r_st")
      []
      (R "c0")
      ]
    retVal := R "res"
  }

/-- Charge one unit per visited node, including repeated visits to shared
    children. Zero means the optional conversion step must not run. -/
def lowerKernelDeltaBudget : MLIRFunc :=
  { name := "tlean_k_delta_budget"
  , params := [(R "st", .ptr), (R "expr", .i64), (R "fuel", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops
          [ .constI64 (R "zero") 0, .constI64 (R "one") 1
          , .cmpi64 (R "room") .ugt (R "fuel") (R "one")
          , .cmpi64 (R "present") .ugt (R "expr") (R "zero")
          , .andi1 (R "visit") (R "room") (R "present") ]
      , .ifI64 (R "result") (R "visit")
          [ .ops
              (stLoadArr (R "tag") OFF_E_TAG (R "expr") 10 ++
               stLoadArr (R "a") OFF_E_A (R "expr") 20 ++
               stLoadArr (R "b") OFF_E_B (R "expr") 30 ++
               stLoadArr (R "c") OFF_E_C (R "expr") 40 ++
               [ .constI64 (R "two") 2, .constI64 (R "six") 6
               , .constI64 (R "seven") 7, .constI64 (R "nine") 9
               , .cmpi64 (R "lo") .ugt (R "tag") (R "two")
               , .cmpi64 (R "hi") .ult (R "tag") (R "seven")
               , .andi1 (R "pair") (R "lo") (R "hi")
               , .cmpi64 (R "let") .eq (R "tag") (R "six")
               , .cmpi64 (R "proj") .eq (R "tag") (R "nine")
               , .ori1 (R "last") (R "let") (R "proj")
               , .subi64 (R "pred") (R "fuel") (R "one") ])
          , .ifI64 (R "rest") (R "pair")
              [ .ops
                  [ .callI64 (R "x") "tlean_k_delta_budget" [R "st", R "a", R "pred"]
                  , .callI64 (R "y") "tlean_k_delta_budget" [R "st", R "b", R "x"] ] ]
              (R "y") [] (R "pred")
          , .ifI64 (R "end") (R "last")
              [ .ops [ .callI64 (R "z") "tlean_k_delta_budget" [R "st", R "c", R "rest"] ] ]
              (R "z") [] (R "rest")
          ] (R "end") [] (R "zero")
      ]
  }

/-- Inspect a constant application without reducing its arguments. -/
def lowerKernelAppHead : MLIRFunc :=
  { name := "tlean_k_app_head"
  , params := [(R "st", .ptr), (R "expr", .i64)]
  , retTy := .i64, ops := [], retVal := R "head"
  , stmts :=
      [ .ops [ .constI64 (R "zero") 0, .constI64 (R "one") 1
             , .constI64 (R "const") 2, .constI64 (R "app") 3
             , .constI64 (R "limit") 32 ]
      , .whileI64 "spine" [R "expr", R "zero"]
          [R "cur", R "depth"]
          (stLoadArr (R "tag") OFF_E_TAG (R "cur") 10 ++
           [ .cmpi64 (R "applied") .eq (R "tag") (R "app")
           , .cmpi64 (R "room") .ult (R "depth") (R "limit")
           , .andi1 (R "go") (R "applied") (R "room") ])
          (R "go") [R "term", R "n"]
          (stLoadArr (R "prev") OFF_E_A (R "term") 20 ++
           [ .addi64 (R "next") (R "n") (R "one") ])
          [R "prev", R "next"]
      , .ops
          (stLoadArr (R "ht") OFF_E_TAG (.proj "spine" 0) 30 ++
           stLoadArr (R "hc") OFF_E_A (.proj "spine" 0) 40 ++
           [ .constI64 (R "cap") C_CAP
           , .cmpi64 (R "named") .eq (R "ht") (R "const")
           , .cmpi64 (R "valid") .ult (R "hc") (R "cap")
           , .andi1 (R "ok") (R "named") (R "valid")
           , .selectI64 (R "head") (R "ok") (R "hc") (R "zero") ])
      ]
  }

/-- Unfold a transparent head once and instantiate its lambda prefix.
    A failed or incomplete traversal returns zero to request ordinary conversion. -/
def lowerKernelDeltaApp : MLIRFunc :=
  { name := "tlean_k_delta_app"
  , params := [(R "st", .ptr), (R "expr", .i64), (R "fuel", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops
          (stLoadArr (R "tag") OFF_E_TAG (R "expr") 10 ++
           stLoadArr (R "a") OFF_E_A (R "expr") 20 ++
           stLoadArr (R "b") OFF_E_B (R "expr") 30 ++
           [ .constI64 (R "zero") 0, .constI64 (R "one") 1
           , .constI64 (R "two") 2, .constI64 (R "three") 3, .constI64 (R "four") 4
           , .constI64 (R "cap") C_CAP, .constI64 (R "budget") streamTermDepth
           , .constI64 (R "bound") 160
           , .cmpi64 (R "room") .ugt (R "fuel") (R "zero")
           , .cmpi64 (R "app") .eq (R "tag") (R "three")
           , .andi1 (R "step") (R "app") (R "room") ])
      , .ifI64 (R "result") (R "step")
          [ .ops
              ([ .subi64 (R "next") (R "fuel") (R "one")
               , .callI64 (R "fn") "tlean_k_delta_app" [R "st", R "a", R "next"] ] ++
               stLoadArr (R "ft") OFF_E_TAG (R "fn") 40 ++
               stLoadArr (R "body") OFF_E_B (R "fn") 50 ++
               [ .cmpi64 (R "lambda") .eq (R "ft") (R "four") ])
          , .ifI64 (R "argSize") (R "lambda")
              [ .ops [ .callI64 (R "measured") "tlean_k_delta_budget"
                           [R "st", R "b", R "bound"] ] ] (R "measured") [] (R "zero")
          , .ops [ .cmpi64 (R "canBeta") .ugt (R "argSize") (R "zero") ]
          , .ifI64 (R "beta") (R "canBeta")
              [ .ops [ .callI64 (R "inst") "tlean_k_e_inst" [R "st", R "body", R "b", R "zero", R "budget"] ] ]
              (R "inst") [] (R "zero")
          ] (R "beta")
          [ .ops
              [ .cmpi64 (R "constant") .eq (R "tag") (R "two")
              , .cmpi64 (R "inRange") .ult (R "a") (R "cap")
              , .andi1 (R "inspect") (R "constant") (R "inRange") ]
          , .ifI64 (R "delta") (R "inspect")
              [ .ops
                  (stLoadArr (R "kind") OFF_C_DEF (R "a") 60 ++
                   stLoadArr (R "value") OFF_C_VAL (R "a") 70 ++
                   stLoadArr (R "params") OFF_C_UPARAMS (R "a") 80 ++
                   [ .cmpi64 (R "defKind") .eq (R "kind") (R "two")
                   , .cmpi64 (R "defBody") .ugt (R "value") (R "zero")
                   , .andi1 (R "transparent") (R "defKind") (R "defBody")
                   , .callI64 (R "arity") "tlean_k_pool_len" [R "st", R "params"]
                   , .callI64 (R "provided") "tlean_k_pool_len" [R "st", R "b"]
                   , .cmpi64 (R "sameArity") .eq (R "provided") (R "arity")
                   , .andi1 (R "valid") (R "transparent") (R "sameArity")
                   , .selectI64 (R "safe") (R "valid") (R "value") (R "zero")
                   , .callI64 (R "remaining") "tlean_k_delta_budget" [R "st", R "safe", R "bound"]
                   , .cmpi64 (R "canOpen") .ugt (R "remaining") (R "zero") ])
              , .ifI64 (R "open") (R "canOpen")
                  [ .ops [ .callI64 (R "sub") "tlean_k_e_subst_u" [R "st", R "value", R "params", R "b", R "budget"] ] ]
                  (R "sub") [] (R "zero")
              ] (R "open") [] (R "zero")
          ] (R "delta")
      ]
  }

/-- Outlined height-ordered lazy delta handler for `tlean_k_is_def_eq` when
    two `App` expressions have distinct non-zero constant heads. Keeping this
    outlined keeps `_tlean_k_is_def_eq`'s stack frame small for 20K-deep proofs.
    Uses height-bounded `tlean_k_seek` (O(1) stack, delayed env, zero
    `delta_budget` walks) when `OFF_C_HEIGHT` separates the two heads, avoiding
    redundant `tlean_k_meet` re-seeks when progress was already made. -/
def lowerKernelHeightDelta : MLIRFunc :=
  { name := "tlean_k_height_delta"
    params :=
      [ (R "st", .ptr), (R "e1", .i64), (R "e2", .i64)
      , (R "leftHead", .i64), (R "rightHead", .i64), (R "f1", .i64), (R "isStream", .i64) ]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "f32") 32
           , .constI64 (R "f96") 96
           , .constI64 (R "ccap") C_CAP
           , .cmpi64 (R "lh_lt") .ult (R "leftHead") (R "ccap")
           , .cmpi64 (R "rh_lt") .ult (R "rightHead") (R "ccap")
           , .selectI64 (R "lh_sl") (R "lh_lt") (R "leftHead") (R "c0")
           , .selectI64 (R "rh_sl") (R "rh_lt") (R "rightHead") (R "c0") ] ++
           stLoadArr (R "hL_r") OFF_C_HEIGHT (R "lh_sl") 10 ++
           stLoadArr (R "hR_r") OFF_C_HEIGHT (R "rh_sl") 20 ++
           [ .selectI64 (R "hL") (R "lh_lt") (R "hL_r") (R "c0")
           , .selectI64 (R "hR") (R "rh_lt") (R "hR_r") (R "c0")
           , .cmpi64 (R "hL_gt") .ugt (R "hL") (R "hR")
           , .cmpi64 (R "h_eq") .eq (R "hL") (R "hR")
           , .cmpi64 (R "cid_gt") .ugt (R "leftHead") (R "rightHead")
           , .andi1 (R "h_tie") (R "h_eq") (R "cid_gt")
           , .ori1 (R "leftNew") (R "hL_gt") (R "h_tie")
           , .selectI64 (R "source") (R "leftNew") (R "e1") (R "e2")
           , .selectI64 (R "target") (R "leftNew") (R "e2") (R "e1")
           , .selectI64 (R "older") (R "leftNew") (R "rightHead") (R "leftHead")
           , .selectI64 (R "newer") (R "leftNew") (R "leftHead") (R "rightHead")
           , .selectI64 (R "hNew") (R "leftNew") (R "hL") (R "hR")
           , .selectI64 (R "hOld") (R "leftNew") (R "hR") (R "hL")
           , .cmpi64 (R "hStrict") .ugt (R "hNew") (R "hOld")
           , .cmpi64 (R "hOldPos") .ugt (R "hOld") (R "c0")
           , .cmpi64 (R "strm") .ugt (R "isStream") (R "c0")
           , .andi1 (R "hBothDef") (R "hStrict") (R "hOldPos")
           , .andi1 (R "useHSeek") (R "hBothDef") (R "strm") ])
      , .ifI64 (R "res") (R "useHSeek")
          [ .ops
              [ .addi64 (R "h_cut0") (R "ccap") (R "c1")
              , .addi64 (R "h_cut") (R "h_cut0") (R "hOld")
              , .callI64 (R "h_op") "tlean_k_seek" [R "st", R "source", R "f96", R "h_cut"]
              , .cmpi64 (R "hop_eq_t") .eq (R "h_op") (R "target") ]
          , .ifI64 (R "h_hit0") (R "hop_eq_t")
              [] (R "c1")
              [ .ops
                  [ .callI64 (R "h_nh") "tlean_k_app_head" [R "st", R "h_op"]
                  , .cmpi64 (R "h_al") .eq (R "h_nh") (R "older") ]
              , .ifI64 (R "h_res") (R "h_al")
                  [ .ops [ .callI64 (R "h_eq1") "tlean_k_is_def_eq" [R "st", R "h_op", R "target", R "f1"] ] ]
                  (R "h_eq1")
                  [ .ops
                      ([ .cmpi64 (R "hop_same") .eq (R "h_op") (R "source")
                       , .cmpi64 (R "hnh_p") .ugt (R "h_nh") (R "c0")
                       , .cmpi64 (R "hnh_lt") .ult (R "h_nh") (R "ccap")
                       , .cmpi64 (R "hold_p") .ugt (R "hOld") (R "c0")
                       , .selectI64 (R "hop_chg_i") (R "hop_same") (R "c0") (R "c1")
                       , .cmpi64 (R "hop_chg") .eq (R "hop_chg_i") (R "c1")
                       , .andi1 (R "hm0") (R "hnh_p") (R "hnh_lt")
                       , .andi1 (R "hm1") (R "hop_chg") (R "hold_p")
                       , .andi1 (R "hm_ok") (R "hm0") (R "hm1")
                       , .selectI64 (R "hnh_sl") (R "hm_ok") (R "h_nh") (R "c0") ] ++
                       stLoadArr (R "hMid") OFF_C_HEIGHT (R "hnh_sl") 30 ++
                       [ .cmpi64 (R "hmid_pos") .ugt (R "hMid") (R "c0")
                       , .cmpi64 (R "hmid_lt") .ult (R "hMid") (R "hOld")
                       , .andi1 (R "hmid_rng") (R "hmid_pos") (R "hmid_lt")
                       , .andi1 (R "tryMid") (R "hm_ok") (R "hmid_rng") ])
                  , .ifI64 (R "mid_res") (R "tryMid")
                      [ .ops
                          [ .callI64 (R "t_op") "tlean_k_seek" [R "st", R "target", R "f96", R "h_nh"]
                          , .cmpi64 (R "top_eq") .eq (R "t_op") (R "h_op") ]
                      , .ifI64 (R "m_hit0") (R "top_eq")
                          [] (R "c1")
                          [ .ops
                              [ .callI64 (R "t_nh") "tlean_k_app_head" [R "st", R "t_op"]
                              , .cmpi64 (R "m_al") .eq (R "t_nh") (R "h_nh") ]
                          , .ifI64 (R "m_eq_r") (R "m_al")
                              [ .ops [ .callI64 (R "m_eq") "tlean_k_is_def_eq" [R "st", R "h_op", R "t_op", R "f1"] ] ]
                              (R "m_eq") [] (R "c0") ]
                          (R "m_eq_r") ]
                      (R "m_hit0")
                      [ .ifI64 (R "h_fb") (R "hop_same")
                          [ .ops [ .callI64 (R "h_meet") "tlean_k_meet"
                              [R "st", R "source", R "target", R "newer", R "older", R "f1"] ] ]
                          (R "h_meet") [] (R "c0") ]
                      (R "h_fb") ]
                  (R "mid_res") ]
              (R "h_res") ]
          (R "h_hit0")
          [ .ops
              [ .callI64 (R "opened") "tlean_k_delta_app" [R "st", R "source", R "f32"]
              , .callI64 (R "newHead") "tlean_k_app_head" [R "st", R "opened"]
              , .cmpi64 (R "aligned") .eq (R "newHead") (R "older") ]
          , .ifI64 (R "retry_leg") (R "aligned")
              [ .ops [ .callI64 (R "eqOpened") "tlean_k_is_def_eq" [R "st", R "opened", R "target", R "f1"] ] ]
              (R "eqOpened")
              [ .ifI64 (R "tryMeet") (R "strm")
                  [ .ops [ .callI64 (R "meet") "tlean_k_meet"
                      [R "st", R "source", R "target", R "newer", R "older", R "f1"] ] ]
                  (R "meet") [] (R "c0") ]
              (R "tryMeet") ]
          (R "retry_leg")
      ]
  }

/-- Match a registered nullary constant or the registered unary
    constructor. The caller selects the function of an application
    before loading its tag, identifier and universe list. -/
def lowerLiteralConstructor : List MLIROp :=
  [ .cmpi64 (R "numberZero") .eq (R "nat_v") (R "c0")
  , .cmpi64 (R "numberConst") .eq (R "otherTag") (R "c2")
  , .cmpi64 (R "numberApp") .eq (R "otherTag") (R "c3")
  , .cmpi64 (R "ctorHead") .eq (R "numberHeadTag") (R "c2")
  , .cmpi64 (R "ctorLive") .ugt (R "numberId") (R "c0")
  , .cmpi64 (R "ctorMono") .eq (R "numberUs") (R "c0")
  , .cmpi64 (R "ctorZero") .eq (R "numberId") (R "nzc")
  , .cmpi64 (R "ctorSucc") .eq (R "numberId") (R "nsc")
  , .andi1 (R "ctorNamed") (R "ctorLive") (R "ctorMono")
  , .andi1 (R "nullary") (R "numberConst") (R "ctorZero")
  , .andi1 (R "unaryHead") (R "numberApp") (R "ctorHead")
  , .andi1 (R "unary") (R "unaryHead") (R "ctorSucc")
  , .andi1 (R "zeroOK") (R "ctorNamed") (R "nullary")
  , .andi1 (R "succOK") (R "ctorNamed") (R "unary")
  , .selectI64 (R "zCode") (R "zeroOK") (R "c1") (R "c0")
  , .selectI64 (R "sCode") (R "succOK") (R "c2") (R "c0")
  , .selectI64 (R "numCode") (R "numberZero") (R "zCode") (R "sCode") ]

/-- Generation- and context-keyed positive/negative cache wrapper for
    `tlean_k_empty_structure(st, ty, 64)`. Prevents O(n * d) re-unfolding on
    repeated failing unit-like eta checks at the same type (e.g. `T d`), while
    strictly isolating scratch generations (`K_SU_GEN`), pending mutual groups
    (`K_GROUP == 0`), and open contexts (`OFF_CTX_STAMP`). -/
def lowerKernelEmptyStructureCached : MLIRFunc :=
  { name := "tlean_k_empty_structure_cached"
    params := [(R "st", .ptr), (R "ty", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "f64") 64
           , .constI64 (R "ecap") E_CAP
           , .constI64 (R "radix") typeMemoBase
           , .constI64 (R "h1") 2654435761
           , .constI64 (R "umask") UNIT_ETA_MASK ] ++
           stLoadConst (R "suGen") K_SU_GEN 10 ++
           stLoadConst (R "ntc") K_NO_TY_CACHE 14 ++
           stLoadConst (R "grp") K_GROUP 18 ++
           stLoadConst (R "ltrial") K_LET_TRIAL 22 ++
           stLoadConst (R "clen") K_CTX_LEN 26 ++
           readBinderStamp (R "clen") (R "curStamp") (R "ctxOk") 30 ++
           [ .cmpi64 (R "ty_pos") .ugt (R "ty") (R "c0")
           , .cmpi64 (R "ty_inb") .ult (R "ty") (R "ecap")
           , .andi1 (R "ty_ok") (R "ty_pos") (R "ty_inb")
           , .selectI64 (R "ty_sl") (R "ty_ok") (R "ty") (R "c0") ] ++
           readScopeCode (R "ty_sl") (R "ty_sc") 60 ++
           [ .cmpi64 (R "is_cl") .eq (R "ty_sc") (R "c1")
           , .cmpi64 (R "g_pos") .ugt (R "suGen") (R "c0")
           , .cmpi64 (R "g_lt") .ult (R "suGen") (R "radix")
           , .cmpi64 (R "ntc0") .eq (R "ntc") (R "c0")
           , .cmpi64 (R "grp0") .eq (R "grp") (R "c0")
           , .cmpi64 (R "lt0") .eq (R "ltrial") (R "c0")
           , .andi1 (R "ok0") (R "ty_ok") (R "g_pos")
           , .andi1 (R "ok1") (R "g_lt") (R "ntc0")
           , .andi1 (R "ok2") (R "grp0") (R "lt0")
           , .andi1 (R "ok3") (R "ok0") (R "ok1")
           , .andi1 (R "ok4") (R "ok3") (R "ok2")
           , .ori1 (R "sc_ok") (R "is_cl") (R "ctxOk")
           , .andi1 (R "can_c") (R "ok4") (R "sc_ok")
           , .selectI64 (R "cst") (R "is_cl") (R "c0") (R "curStamp")
           , .mulI64 (R "ghi") (R "suGen") (R "radix")
           , .addi64 (R "gkey") (R "ghi") (R "cst")
           , .mulI64 (R "hm") (R "ty") (R "h1")
           , .andi64 (R "slot") (R "hm") (R "umask") ] ++
           stLoadStride (R "ce") OFF_UNIT_ETA UNIT_ETA_STRIDE 0 (R "slot") 80 ++
           stLoadStride (R "cg") OFF_UNIT_ETA UNIT_ETA_STRIDE 1 (R "slot") 90 ++
           stLoadStride (R "cr") OFF_UNIT_ETA UNIT_ETA_STRIDE 2 (R "slot") 100 ++
           [ .cmpi64 (R "he") .eq (R "ce") (R "ty")
           , .cmpi64 (R "hg") .eq (R "cg") (R "gkey")
           , .cmpi64 (R "hr") .ugt (R "cr") (R "c0")
           , .andi1 (R "h0") (R "can_c") (R "he")
           , .andi1 (R "h1_b") (R "hg") (R "hr")
           , .andi1 (R "hit") (R "h0") (R "h1_b") ])
      , .ifI64 (R "res") (R "hit")
          [ .ops
              [ .selectI64 (R "not_cl_i") (R "is_cl") (R "c0") (R "c1")
              , .cmpi64 (R "not_cl") .eq (R "not_cl_i") (R "c1")
              , .cmpi64 (R "cl_pos") .ugt (R "clen") (R "c0")
              , .andi1 (R "do_rm") (R "not_cl") (R "cl_pos") ]
          , .ifI64 (R "rm_d") (R "do_rm")
              [ .ops (raiseCtxMaxRead (R "clen") 110) ]
              (R "c1") [] (R "c0")
          , .ops
              [ .cmpi64 (R "is_yes") .eq (R "cr") (R "c1")
              , .selectI64 (R "h_out") (R "is_yes") (R "c1") (R "c0") ] ]
          (R "h_out")
          [ .ops
              ([ .callI64 (R "raw") "tlean_k_empty_structure" [R "st", R "ty", R "f64"] ] ++
               stLoadConst (R "kerr") K_ERR 130 ++
               [ .cmpi64 (R "ke0") .eq (R "kerr") (R "c0")
               , .andi1 (R "do_st") (R "can_c") (R "ke0") ])
          , .ifI64 (R "st_d") (R "do_st")
              [ .ops
                  ([ .cmpi64 (R "r1") .eq (R "raw") (R "c1")
                   , .selectI64 (R "code") (R "r1") (R "c1") (R "c2") ] ++
                   stStoreStride OFF_UNIT_ETA UNIT_ETA_STRIDE 0 (R "slot") (R "ty") 140 ++
                   stStoreStride OFF_UNIT_ETA UNIT_ETA_STRIDE 1 (R "slot") (R "gkey") 150 ++
                   stStoreStride OFF_UNIT_ETA UNIT_ETA_STRIDE 2 (R "slot") (R "code") 160) ]
              (R "raw") [] (R "raw") ]
          (R "st_d")
      ]
    retVal := R "res"
  }

/-- Iterative congruence check for left-nested chains of the same binary constant
    `op` (`App (App op x_i) y_i`). Runs in O(1) stack space and O(1) fuel so
    20,000-term left-nested chains (e.g. `Nat.add`) do not exhaust `streamTermDepth`
    or overflow an 8 MiB stack (`ulimit -s 8192`). Positive fast-path only: returns
    `1` only when every right operand and the base pair are definitionally equal,
    otherwise `0` so `tlean_k_is_def_eq` falls back to normal conversion. -/
def lowerKernelDeqBinChain : MLIRFunc :=
  { name := "tlean_k_deq_bin_chain"
    params := [(R "st", .ptr), (R "e1", .i64), (R "e2", .i64), (R "op", .i64), (R "f1", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c3") 3
          , .constI64 (R "ecap") E_CAP
          , .constI64 (R "maxSteps") 65536 ]
      , .whileStmts "bin_ch" [R "e1", R "e2", R "c1", R "c0"]
          [R "cur1", R "cur2", R "ok", R "steps"]
          (stLoadConst (R "ke") K_ERR 10 ++
           [ .cmpi64 (R "ok1") .eq (R "ok") (R "c1")
           , .cmpi64 (R "ke0") .eq (R "ke") (R "c0")
           , .cmpi64 (R "neq") .eq (R "cur1") (R "cur2")
           , .selectI64 (R "dif_i") (R "neq") (R "c0") (R "c1")
           , .cmpi64 (R "dif") .eq (R "dif_i") (R "c1")
           , .cmpi64 (R "st_lt") .ult (R "steps") (R "maxSteps")
           , .cmpi64 (R "p1") .ugt (R "cur1") (R "c0")
           , .cmpi64 (R "b1") .ult (R "cur1") (R "ecap")
           , .cmpi64 (R "p2") .ugt (R "cur2") (R "c0")
           , .cmpi64 (R "b2") .ult (R "cur2") (R "ecap")
           , .andi1 (R "in1") (R "p1") (R "b1")
           , .andi1 (R "in2") (R "p2") (R "b2")
           , .andi1 (R "in12") (R "in1") (R "in2")
           , .andi1 (R "g0") (R "ok1") (R "ke0")
           , .andi1 (R "g1") (R "dif") (R "st_lt")
           , .andi1 (R "g2") (R "g0") (R "g1")
           , .andi1 (R "g3") (R "g2") (R "in12")
           , .selectI64 (R "s1") (R "g3") (R "cur1") (R "c0")
           , .selectI64 (R "s2") (R "g3") (R "cur2") (R "c0") ] ++
           stLoadArr (R "tg1") OFF_E_TAG (R "s1") 20 ++
           stLoadArr (R "tg2") OFF_E_TAG (R "s2") 25 ++
           stLoadArr (R "fn1") OFF_E_A (R "s1") 30 ++
           stLoadArr (R "fn2") OFF_E_A (R "s2") 35 ++
           [ .cmpi64 (R "ap1") .eq (R "tg1") (R "c3")
           , .cmpi64 (R "ap2") .eq (R "tg2") (R "c3")
           , .andi1 (R "ap12") (R "ap1") (R "ap2")
           , .andi1 (R "g4") (R "g3") (R "ap12")
           , .cmpi64 (R "fp1") .ugt (R "fn1") (R "c0")
           , .cmpi64 (R "fb1") .ult (R "fn1") (R "ecap")
           , .cmpi64 (R "fp2") .ugt (R "fn2") (R "c0")
           , .cmpi64 (R "fb2") .ult (R "fn2") (R "ecap")
           , .andi1 (R "fin1") (R "fp1") (R "fb1")
           , .andi1 (R "fin2") (R "fp2") (R "fb2")
           , .andi1 (R "fin12") (R "fin1") (R "fin2")
           , .andi1 (R "g5") (R "g4") (R "fin12")
           , .selectI64 (R "sf1") (R "g5") (R "fn1") (R "c0")
           , .selectI64 (R "sf2") (R "g5") (R "fn2") (R "c0") ] ++
           stLoadArr (R "ftg1") OFF_E_TAG (R "sf1") 40 ++
           stLoadArr (R "ftg2") OFF_E_TAG (R "sf2") 45 ++
           stLoadArr (R "op1") OFF_E_A (R "sf1") 50 ++
           stLoadArr (R "op2") OFF_E_A (R "sf2") 55 ++
           [ .cmpi64 (R "fap1") .eq (R "ftg1") (R "c3")
           , .cmpi64 (R "fap2") .eq (R "ftg2") (R "c3")
           , .cmpi64 (R "om1") .eq (R "op1") (R "op")
           , .cmpi64 (R "om2") .eq (R "op2") (R "op")
           , .andi1 (R "fap12") (R "fap1") (R "fap2")
           , .andi1 (R "om12") (R "om1") (R "om2")
           , .andi1 (R "g6") (R "fap12") (R "om12")
           , .andi1 (R "go") (R "g5") (R "g6") ])
          (R "go")
          [R "bcur1", R "bcur2", R "bok", R "bsteps"]
          [ .ops
              (stLoadArr (R "bfn1") OFF_E_A (R "bcur1") 60 ++
               stLoadArr (R "by1") OFF_E_B (R "bcur1") 65 ++
               stLoadArr (R "bfn2") OFF_E_A (R "bcur2") 70 ++
               stLoadArr (R "by2") OFF_E_B (R "bcur2") 75 ++
               stLoadArr (R "bx1") OFF_E_B (R "bfn1") 80 ++
               stLoadArr (R "bx2") OFF_E_B (R "bfn2") 85 ++
               [ .cmpi64 (R "yeq_id") .eq (R "by1") (R "by2") ])
          , .ifI64 (R "yeq") (R "yeq_id")
              [] (R "c1")
              [ .ops [ .callI64 (R "yeq_c") "tlean_k_is_def_eq" [R "st", R "by1", R "by2", R "f1"] ] ]
              (R "yeq_c")
          , .ops
              [ .cmpi64 (R "yok") .eq (R "yeq") (R "c1")
              , .selectI64 (R "nc1") (R "yok") (R "bx1") (R "bcur1")
              , .selectI64 (R "nc2") (R "yok") (R "bx2") (R "bcur2")
              , .addi64 (R "nsteps") (R "bsteps") (R "c1") ] ]
          [R "nc1", R "nc2", R "yeq", R "nsteps"]
      , .ops [ .cmpi64 (R "done_ok") .eq (.proj "bin_ch" 2) (R "c1") ]
      , .ifI64 (R "res") (R "done_ok")
          [ .ops [ .cmpi64 (R "end_eq") .eq (.proj "bin_ch" 0) (.proj "bin_ch" 1) ]
          , .ifI64 (R "base_res") (R "end_eq")
              [] (R "c1")
              [ .ops [ .callI64 (R "base_c") "tlean_k_is_def_eq" [R "st", .proj "bin_ch" 0, .proj "bin_ch" 1, R "f1"] ] ]
              (R "base_c") ]
          (R "base_res") [] (R "c0")
      ]
    retVal := R "res"
  }

/-- Check whether `w1` and `w2` are definitionally equal by proof irrelevance
    (both inhabit the same `Prop` or empty structure). -/
def lowerKernelIsProofEq : MLIRFunc :=
  { name := "tlean_k_is_proof_eq"
    params := [(R "st", .ptr), (R "w1", .i64), (R "w2", .i64), (R "f1", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
          , .constI64 (R "c3") 3, .constI64 (R "c5") 5, .constI64 (R "c7") 7
          , .constI64 (R "c8") 8, .constI64 (R "f32") 32, .constI64 (R "f64") 64 ]
      , .whileI64 "pihd" [R "w1", R "c0"]
          [R "ph_e", R "ph_n"]
          (stLoadArr (R "ph_tg") OFF_E_TAG (R "ph_e") 720 ++
           [ .cmpi64 (R "ph_app") .eq (R "ph_tg") (R "c3")
           , .cmpi64 (R "ph_lt") .ult (R "ph_n") (R "f64")
           , .andi1 (R "ph_go") (R "ph_app") (R "ph_lt") ])
          (R "ph_go")
          [R "bph_e", R "bph_n"]
          (stLoadArr (R "bph_fn") OFF_E_A (R "bph_e") 730 ++
           [ .addi64 (R "bph_n1") (R "bph_n") (R "c1") ])
          [R "bph_fn", R "bph_n1"]
      , .ops
          ([ .constI64 (R "ccap_pi") C_CAP ] ++
           stLoadArr (R "h1_tg") OFF_E_TAG (.proj "pihd" 0) 740 ++
           stLoadArr (R "h1_a") OFF_E_A (.proj "pihd" 0) 750 ++
           [ .cmpi64 (R "h1_t1") .eq (R "h1_tg") (R "c1")
           , .cmpi64 (R "h1_t5") .eq (R "h1_tg") (R "c5")
           , .cmpi64 (R "h1_t7") .eq (R "h1_tg") (R "c7")
           , .cmpi64 (R "h1_t8") .eq (R "h1_tg") (R "c8")
           , .ori1 (R "np_15") (R "h1_t1") (R "h1_t5")
           , .ori1 (R "np_78") (R "h1_t7") (R "h1_t8")
           , .ori1 (R "not_prf_tg") (R "np_15") (R "np_78")
           , .cmpi64 (R "h1_isc") .eq (R "h1_tg") (R "c2")
           , .cmpi64 (R "h1_ltc") .ult (R "h1_a") (R "ccap_pi")
           , .andi1 (R "h1_in_c") (R "h1_isc") (R "h1_ltc")
           , .selectI64 (R "h1_sc") (R "h1_in_c") (R "h1_a") (R "c0") ] ++
           stLoadArr (R "h1_def") OFF_C_DEF (R "h1_sc") 760 ++
           [ .cmpi64 (R "h1_ind") .eq (R "h1_def") (R "c3")
           , .selectI64 (R "h1_mv_i") (R "h1_ltc") (R "c0") (R "c1")
           , .cmpi64 (R "h1_mv") .eq (R "h1_mv_i") (R "c1")
           , .ori1 (R "h1_bad") (R "h1_mv") (R "h1_ind")
           , .andi1 (R "not_prf_c") (R "h1_isc") (R "h1_bad")
           , .ori1 (R "not_prf") (R "not_prf_tg") (R "not_prf_c")
           , .selectI64 (R "can_prf_i") (R "not_prf") (R "c0") (R "c1")
           , .cmpi64 (R "can_prf") .eq (R "can_prf_i") (R "c1") ] ++
           stLoadConst (R "pi_kerr_saved") K_ERR 765)
      , .ifI64 (R "res_raw") (R "can_prf")
          [ .ops
              [ .callI64 (R "ty1") "tlean_k_infer_type_fast" [R "st", R "w1", R "f1"]
              , .cmpi64 (R "ty1p") .ugt (R "ty1") (R "c0") ]
          , .ifI64 (R "r_pir") (R "ty1p")
              [ .ops
                  ([ .callI64 (R "s1") "tlean_k_infer_type_fast" [R "st", R "ty1", R "f1"]
                   , .callI64 (R "s1w") "tlean_k_whnf" [R "st", R "s1", R "f64"] ] ++
                   stLoadArr (R "s1tg") OFF_E_TAG (R "s1w") 250 ++
                   stLoadArr (R "s1a") OFF_E_A (R "s1w") 260 ++
                   [ .cmpi64 (R "s1p") .ugt (R "s1") (R "c0")
                   , .cmpi64 (R "s1_srt") .eq (R "s1tg") (R "c1")
                   , .callI64 (R "s1_z") "tlean_k_u_is_zero" [R "st", R "s1a", R "f32"]
                   , .cmpi64 (R "s1_z1") .eq (R "s1_z") (R "c1")
                   , .andi1 (R "in_prop0") (R "s1p") (R "s1_srt")
                   , .andi1 (R "in_prop") (R "in_prop0") (R "s1_z1") ])
              , .ifI64 (R "unique") (R "in_prop")
                  [] (R "c1")
                  [ .ifI64 (R "check_empty") (R "in_prop0")
                      [ .ops [ .callI64 (R "is_empty") "tlean_k_empty_structure_cached" [R "st", R "ty1"] ] ]
                      (R "is_empty") [] (R "c0") ]
                  (R "check_empty")
              , .ops [ .cmpi64 (R "unique_ok") .eq (R "unique") (R "c1") ]
              , .ifI64 (R "r_pir2") (R "unique_ok")
                  [ .ops
                      [ .callI64 (R "ty2") "tlean_k_infer_type_fast" [R "st", R "w2", R "f1"]
                      , .cmpi64 (R "ty2p") .ugt (R "ty2") (R "c0") ]
                  , .ifI64 (R "r_pir3") (R "ty2p")
                      [ .ops [ .callI64 (R "teq_p") "tlean_k_is_def_eq" [R "st", R "ty1", R "ty2", R "f1"] ] ]
                      (R "teq_p") [] (R "c0") ]
                  (R "r_pir3") [] (R "c0") ]
              (R "r_pir2") [] (R "c0") ]
          (R "r_pir") [] (R "c0")
      , .ops [ .cmpi64 (R "res_ok") .eq (R "res_raw") (R "c1") ]
      , .ifI64 (R "res") (R "res_ok")
          [] (R "c1")
          [ .ops (stStoreConst K_ERR (R "pi_kerr_saved") 770) ]
          (R "c0")
      ]
    retVal := R "res"
  }

/-- FVar-mode binder definitional equality (`Lam`/`Pi`) with O(1) non-dependent fast-path
    and telescope-batched `e_many_work` opening (shared `useKey`, `dom1 == dom2` skip,
    `count == 1 || scopeCode == 2` dispatch). Extracted into its own function so
    `tlean_k_is_def_eq` keeps a small stack frame on deep structural recursion. -/
def lowerKernelDeqBinderFv : MLIRFunc :=
  let tidBase : Nat := 2000
  let tagReg := R "tagReg"
  let domReg := R "domReg"
  let b1Reg := R "b1Reg"
  let b2Reg := R "b2Reg"
  let r (k : Nat) := Reg.tmp (tidBase + 300 + k)
  let telName := "deq_tel"
  let cpaName := "deq_cpa"
  let resReg := R "deq_res"
  { name := "tlean_k_deq_binder_fv"
    params := [(R "st", .ptr), (tagReg, .i64), (domReg, .i64), (b1Reg, .i64), (b2Reg, .i64), (R "f1", .i64)]
    retTy := .i64
    ops := []
    retVal := resReg
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "termDepth") streamScopeDepth
          , .cmpi64 (R "deq_same_b") .eq b1Reg b2Reg ]
      , .ifI64 resReg (R "deq_same_b")
          [] (R "c1")
          [ .ops
              (readScopeCode b1Reg (r 0) tidBase ++
               readScopeCode b2Reg (r 1) (tidBase + 10) ++
               [ .cmpi64 (r 2) .eq (r 0) (R "c1")
               , .cmpi64 (r 3) .eq (r 1) (R "c1")
               , .andi1 (r 4) (r 2) (r 3) ])
          , .ifI64 (R "deq_ne_res") (r 4)
              [ .ops [ .callI64 (r 5) "tlean_k_is_def_eq" [R "st", b1Reg, b2Reg, R "f1"] ] ]
              (r 5)
      [ .ops
          (stLoadConst (r 6) K_SPINE_SP (tidBase + 20) ++
           stLoadConst (r 7) K_FVAR_DEPTH (tidBase + 30) ++
           [ .constI64 (r 8) WORK_CAP
           , .constI64 (r 9) E_CAP
           , .callI64 (r 10) "tlean_k_mint_fvar" [R "st", domReg, R "c0"]
           , .cmpi64 (r 11) .ugt (r 10) (R "c0")
           , .addi64 (r 12) (r 6) (R "c1")
           , .cmpi64 (r 13) .ult (r 12) (r 8)
           , .andi1 (r 14) (r 11) (r 13) ])
      , .ifI64 (r 15) (r 14)
          [ .ops
              ([ .addi64 (r 16) (r 7) (R "c1") ] ++
               stStoreArr OFF_WORK_D (r 6) (r 10) (tidBase + 40) ++
               stStoreConst K_SPINE_SP (r 12) (tidBase + 50) ++
               stStoreConst K_FVAR_DEPTH (r 16) (tidBase + 60))
          , .whileStmts telName [b1Reg, b2Reg, R "c1", R "c1", R "f1"]
              [r 17, r 18, r 19, r 20, r 21]
              ([ .cmpi64 (r 22) .eq (r 20) (R "c1")
               , .cmpi64 (r 23) .ugt (r 21) (R "c1")
               , .cmpi64 (r 24) .eq (r 17) (r 18)
               , .selectI64 (r 25) (r 24) (R "c1") (R "c0")
               , .cmpi64 (r 26) .eq (r 25) (R "c0")
               , .cmpi64 (r 27) .ugt (r 17) (R "c0")
               , .cmpi64 (r 28) .ugt (r 18) (R "c0")
               , .cmpi64 (r 29) .ult (r 17) (r 9)
               , .cmpi64 (r 30) .ult (r 18) (r 9)
               , .andi1 (r 31) (r 22) (r 23)
               , .andi1 (r 32) (r 31) (r 26)
               , .andi1 (r 33) (r 27) (r 29)
               , .andi1 (r 34) (r 28) (r 30)
               , .andi1 (r 35) (r 33) (r 34)
               , .andi1 (r 36) (r 32) (r 35)
               , .selectI64 (r 37) (r 33) (r 17) (R "c0")
               , .selectI64 (r 38) (r 34) (r 18) (R "c0") ] ++
               stLoadArr (r 39) OFF_E_TAG (r 37) (tidBase + 70) ++
               stLoadArr (r 40) OFF_E_TAG (r 38) (tidBase + 80) ++
               readScopeCode (r 37) (r 41) (tidBase + 90) ++
               readScopeCode (r 38) (r 42) (tidBase + 100) ++
               [ .cmpi64 (r 43) .eq (r 39) tagReg
               , .cmpi64 (r 44) .eq (r 40) tagReg
               , .andi1 (r 45) (r 43) (r 44)
               , .cmpi64 (r 46) .eq (r 41) (R "c1")
               , .cmpi64 (r 47) .eq (r 42) (R "c1")
               , .andi1 (r 48) (r 46) (r 47)
               , .selectI64 (r 49) (r 48) (R "c1") (R "c0")
               , .cmpi64 (r 50) .eq (r 49) (R "c0")
               , .addi64 (r 51) (r 6) (r 19)
               , .addi64 (r 52) (r 51) (R "c1")
               , .cmpi64 (r 53) .ult (r 52) (r 8)
               , .cmpi64 (r 54) .ult (r 19) (r 8)
               , .andi1 (r 55) (r 53) (r 54)
               , .andi1 (r 56) (r 45) (r 50)
               , .andi1 (r 57) (r 56) (r 55)
               , .andi1 (r 58) (r 36) (r 57) ])
              (r 58)
              [r 59, r 60, r 61, r 62, r 63]
              [ .ops
                  (stLoadArr (r 64) OFF_E_A (r 59) (tidBase + 110) ++
                   stLoadArr (r 65) OFF_E_B (r 59) (tidBase + 120) ++
                   stLoadArr (r 66) OFF_E_A (r 60) (tidBase + 130) ++
                   stLoadArr (r 67) OFF_E_B (r 60) (tidBase + 140) ++
                   readScopeCode (r 64) (r 68) (tidBase + 150) ++
                   readScopeCode (r 66) (r 69) (tidBase + 160) ++
                   [ .subi64 (r 70) (r 63) (R "c1")
                   , .cmpi64 (r 71) .eq (r 68) (R "c1")
                   , .cmpi64 (r 72) .eq (r 69) (R "c1")
                   , .cmpi64 (r 130) .eq (r 64) (r 66)
                   , .cmpi64 (r 131) .eq (r 61) (R "c1")
                   , .cmpi64 (r 132) .eq (r 68) (R "c2")
                   , .cmpi64 (r 133) .eq (r 69) (R "c2")
                   , .ori1 (r 134) (r 131) (r 132)
                   , .ori1 (r 135) (r 131) (r 133)
                   , .ori1 (r 136) (r 71) (r 134)
                   , .ori1 (r 137) (r 72) (r 135)
                   , .ori1 (r 138) (r 130) (r 137)
                   , .andi1 (r 73) (r 136) (r 138)
                   , .selectI64 (r 139) (r 136) (R "c0") (R "c1")
                   , .selectI64 (r 140) (r 138) (R "c0") (R "c1")
                   , .cmpi64 (r 141) .eq (r 139) (R "c1")
                   , .cmpi64 (r 142) .eq (r 140) (R "c1")
                   , .andi1 (r 143) (r 141) (r 142) ])
              , .ifI64 (r 74) (r 73)
                  [] (R "c0")
                  [ .whileI64 cpaName [R "c0"]
                      [r 75]
                      [ .cmpi64 (r 76) .ult (r 75) (r 61) ]
                      (r 76)
                      [r 77]
                      ([ .addi64 (r 78) (r 6) (r 77) ] ++
                       stLoadArr (r 79) OFF_WORK_D (r 78) (tidBase + 170) ++
                       stStoreArr OFF_WORK_A (r 77) (r 79) (tidBase + 180) ++
                       [ .addi64 (r 80) (r 77) (R "c1") ])
                      [r 80]
                  ]
                  (R "c0")
              , .ifI64 (r 144) (r 143)
                  [ .ops
                      (stLoadConst (r 145) K_MANY_ID (tidBase + 272) ++
                       [ .addi64 (r 146) (r 145) (R "c1")
                       , .constI64 (r 147) 4611686018427387904
                       , .addi64 (r 148) (r 147) (r 146) ] ++
                       stStoreConst K_MANY_ID (r 146) (tidBase + 274)) ]
                  (r 148) [] (R "c0")
              , .ifI64 (r 81) (r 71)
                  [] (r 64)
                  [ .ifI64 (r 149) (r 134)
                      [ .ops
                          ([ .subi64 (r 150) (r 61) (R "c1")
                           , .addi64 (r 151) (r 6) (r 150) ] ++
                           stLoadArr (r 152) OFF_WORK_D (r 151) (tidBase + 276) ++
                           [ .callI64 (r 153) "tlean_k_e_inst" [R "st", r 64, r 152, R "c0", R "termDepth"] ]) ]
                      (r 153)
                      [ .ops [ .callI64 (r 82) "tlean_k_e_many_work" [R "st", r 64, r 61, R "c0", R "termDepth", r 144] ] ]
                      (r 82)
                  ]
                  (r 149)
              , .ifI64 (r 83) (r 130)
                  [] (r 81)
                  [ .ifI64 (r 154) (r 72)
                      [] (r 66)
                      [ .ifI64 (r 155) (r 135)
                          [ .ops
                              ([ .subi64 (r 156) (r 61) (R "c1")
                               , .addi64 (r 157) (r 6) (r 156) ] ++
                               stLoadArr (r 158) OFF_WORK_D (r 157) (tidBase + 278) ++
                               [ .callI64 (r 159) "tlean_k_e_inst" [R "st", r 66, r 158, R "c0", R "termDepth"] ]) ]
                          (r 159)
                          [ .ops [ .callI64 (r 84) "tlean_k_e_many_work" [R "st", r 66, r 61, R "c0", R "termDepth", r 144] ] ]
                          (r 84)
                      ]
                      (r 155)
                  ]
                  (r 154)
              , .ops
                  [ .cmpi64 (r 85) .eq (r 81) (r 83) ]
              , .ifI64 (r 86) (r 85)
                  [] (R "c1")
                  [ .ops [ .callI64 (r 87) "tlean_k_is_def_eq" [R "st", r 81, r 83, r 70] ] ]
                  (r 87)
              , .ops [ .cmpi64 (r 88) .eq (r 86) (R "c1") ]
              , .ifI64 (r 89) (r 88)
                  [ .ops
                      [ .callI64 (r 90) "tlean_k_mint_fvar" [R "st", r 81, R "c0"]
                      , .cmpi64 (r 91) .ugt (r 90) (R "c0") ]
                  , .ifI64 (r 92) (r 91)
                      [ .ops
                          ([ .addi64 (r 93) (r 6) (r 61)
                           , .addi64 (r 94) (r 61) (R "c1")
                           , .addi64 (r 95) (r 93) (R "c1")
                           , .addi64 (r 96) (r 7) (r 94) ] ++
                           stStoreArr OFF_WORK_D (r 93) (r 90) (tidBase + 190) ++
                           stStoreConst K_SPINE_SP (r 95) (tidBase + 200) ++
                           stStoreConst K_FVAR_DEPTH (r 96) (tidBase + 210)) ]
                      (R "c1") [] (R "c0")
                  ]
                  (r 92) [] (R "c0")
              , .ops
                  [ .cmpi64 (r 97) .eq (r 89) (R "c1")
                  , .selectI64 (r 98) (r 97) (r 65) (r 59)
                  , .selectI64 (r 99) (r 97) (r 67) (r 60)
                  , .addi64 (r 100) (r 61) (R "c1")
                  , .selectI64 (r 101) (r 97) (r 100) (r 61) ]
              ]
              [r 98, r 99, r 101, r 89, r 70]
          , .ops [ .cmpi64 (r 102) .eq (.proj telName 3) (R "c1") ]
          , .ifI64 (r 103) (r 102)
              [ .ops [ .cmpi64 (r 104) .eq (.proj telName 0) (.proj telName 1) ]
              , .ifI64 (r 105) (r 104)
                  [] (R "c1")
                  [ .ops [ .callI64 (r 128) "tlean_k_deq_open_bodies"
                      [R "st", .proj telName 0, .proj telName 1, r 6, .proj telName 2, .proj telName 4] ] ]
                  (r 128)
              ]
              (r 105) [] (R "c0")
          , .ops
              (stStoreConst K_FVAR_DEPTH (r 7) (tidBase + 260) ++
               stStoreConst K_SPINE_SP (r 6) (tidBase + 270))
          ]
          (r 103) [] (R "c0")
      ]
      (r 15)
          ]
          (R "deq_ne_res")
      ]
  }

/-- Check structural + WHNF + proof-irrelevance + function-eta definitional equality. -/
def lowerKernelIsDefEq : MLIRFunc :=
  { name := "tlean_k_is_def_eq"
    params := [(R "st", .ptr), (R "e1", .i64), (R "e2", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c9") 9
          , .constI64 (R "if_c16") 16
          , .constI64 (R "f32") 32
          , .constI64 (R "f64") 64
          , .constI64 (R "f128") 128
          , .constI64 (R "termDepth") streamTermDepth
          , .cmpi64 (R "same") .eq (R "e1") (R "e2")
          ]
      , .ifI64 (R "res") (R "same")
          []
          (R "c1")
          [ .ops
              (stLoadConst (R "dk_err") K_ERR 600 ++
               [ .cmpi64 (R "f0") .eq (R "fuel") (R "c0")
               , .cmpi64 (R "dke_nz") .ugt (R "dk_err") (R "c0")
               , .ori1 (R "stop_deq") (R "f0") (R "dke_nz")
               ])
          , .ifI64 (R "r_nf") (R "stop_deq")
              [ .ops
                  (stLoadConst (R "dex_f0") K_DEQ_EXHAUST 17300 ++
                   [ .addi64 (R "dex_f1") (R "dex_f0") (R "c1") ] ++
                   stStoreConst K_DEQ_EXHAUST (R "dex_f1") 17305) ]
              (R "c0")
              [ .ops
                  ([ .constI64 (R "q_ecap") E_CAP
                   , .constI64 (R "q_tmask") E_TAG_MASK
                   , .constI64 (R "q_scsh") E_SCOPE_SHIFT
                   , .cmpi64 (R "q_e1p") .ugt (R "e1") (R "c0")
                   , .cmpi64 (R "q_e2p") .ugt (R "e2") (R "c0")
                   , .cmpi64 (R "q_e1lt") .ult (R "e1") (R "q_ecap")
                   , .cmpi64 (R "q_e2lt") .ult (R "e2") (R "q_ecap")
                   , .andi1 (R "q_e1ok") (R "q_e1p") (R "q_e1lt")
                   , .andi1 (R "q_e2ok") (R "q_e2p") (R "q_e2lt")
                   , .andi1 (R "q_both") (R "q_e1ok") (R "q_e2ok")
                   , .selectI64 (R "q_s1") (R "q_e1lt") (R "e1") (R "c0")
                   , .selectI64 (R "q_s2") (R "q_e2lt") (R "e2") (R "c0") ] ++
                   stLoadExprWord (R "q_w01") 0 (R "q_s1") 8250 ++
                   stLoadExprWord (R "q_w02") 0 (R "q_s2") 8260 ++
                   [ .andi64 (R "rt1") (R "q_w01") (R "q_tmask")
                   , .andi64 (R "rt2") (R "q_w02") (R "q_tmask")
                   , .shrui64 (R "d_sc1") (R "q_w01") (R "q_scsh")
                   , .shrui64 (R "d_sc2") (R "q_w02") (R "q_scsh")
                   , .cmpi64 (R "rteq") .eq (R "rt1") (R "rt2")
                   , .andi1 (R "q_chk") (R "q_both") (R "rteq") ])
              , .ifI64 (R "q_fast") (R "q_chk")
                  [ .ops
                      (stLoadExprWord (R "qa1") 1 (R "q_s1") 8252 ++
                       stLoadExprWord (R "qa2") 1 (R "q_s2") 8262 ++
                       [ .cmpi64 (R "qa_eq") .eq (R "qa1") (R "qa2") ])
                  , .ifI64 (R "q_ret_a") (R "qa_eq")
                      [ .ops
                          (stLoadExprWord (R "qb1") 2 (R "q_s1") 8254 ++
                           stLoadExprWord (R "qb2") 2 (R "q_s2") 8264 ++
                           [ .cmpi64 (R "qb_eq") .eq (R "qb1") (R "qb2") ])
                      , .ifI64 (R "q_ret_b") (R "qb_eq")
                          [ .ops
                              [ .cmpi64 (R "qt_lam") .eq (R "rt1") (R "c4")
                              , .cmpi64 (R "qt_pi") .eq (R "rt1") (R "c5")
                              , .ori1 (R "qt_bnd") (R "qt_lam") (R "qt_pi") ]
                          , .ifI64 (R "q_ret_c") (R "qt_bnd")
                              [] (R "c1")
                              [ .ops
                                  (stLoadExprWord (R "qc1") 3 (R "q_s1") 8256 ++
                                   stLoadExprWord (R "qc2") 3 (R "q_s2") 8266 ++
                                   [ .cmpi64 (R "qc_eq") .eq (R "qc1") (R "qc2")
                                   , .selectI64 (R "q_c_out") (R "qc_eq") (R "c1") (R "c0") ]) ]
                              (R "q_c_out") ]
                          (R "q_ret_c") [] (R "c0") ]
                      (R "q_ret_b") [] (R "c0") ]
                  (R "q_ret_a") [] (R "c0")
              , .ops [ .cmpi64 (R "q_hit") .eq (R "q_fast") (R "c1") ]
              , .ifI64 (R "r_qfast") (R "q_hit")
                  [] (R "c1")
              [ .ops
                  (stLoadConst (R "d_ntc") K_NO_TY_CACHE 610 ++
                   stLoadConst (R "d_depth") K_CTX_LEN 620 ++
                   stLoadConst (R "d_gen") K_SU_GEN 8200 ++
                   stLoadConst (R "d_ctx_ep") K_CTX_EPOCH 8205 ++
                   [ .constI64 (R "d_radix") typeMemoBase
                   , .constI64 (R "d_mask32") (typeMemoBase - 1)
                   , .constI64 (R "d_defFail") (typeMemoBase - 1)
                   , .constI64 (R "d_fuelCap") (typeMemoBase - 3)
                   , .constI64 (R "d_sh32") 32
                   , .constI64 (R "d_sh46") 46
                   , .constI64 (R "d_mask14") 16383
                   , .constI64 (R "d_ctxCapP1") (CTX_CAP + 1)
                   , .cmpi64 (R "d_e1c") .eq (R "d_sc1") (R "c1")
                   , .cmpi64 (R "d_e2c") .eq (R "d_sc2") (R "c1")
                   , .andi1 (R "d_closed") (R "d_e1c") (R "d_e2c")
                   , .cmpi64 (R "d_young") .ult (R "d_gen") (R "d_radix")
                   , .cmpi64 (R "d_tagged") .ugt (R "d_gen") (R "c0")
                   , .andi1 (R "d_live") (R "d_young") (R "d_tagged")
                   , .mulI64 (R "d_high") (R "d_gen") (R "d_radix")
                   , .constI64 (R "dh1") 2654435761
                   , .constI64 (R "dh2") 40503
                   , .constI64 (R "memo_full") DEQ_MASK
                   , .constI64 (R "memo_base") K_EXPORT_MASK
                   , .gepI64 (R "memo_addr") (R "st") (R "memo_base")
                   , .loadI64Ptr (R "memo_limit") (R "memo_addr")
                   , .constI64 (R "memo_zero") 0
                   , .cmpi64 (R "memo_fixed") .eq (R "memo_limit") (R "memo_zero")
                   , .andi64 (R "memo_prefix") (R "memo_limit") (R "memo_full")
                   , .selectI64 (R "dmask") (R "memo_fixed") (R "memo_full") (R "memo_prefix")
                   , .shrui64 (R "dmask2") (R "dmask") (R "c1")
                   , .cmpi64 (R "d_ord") .ult (R "e1") (R "e2")
                   , .selectI64 (R "d_lo") (R "d_ord") (R "e1") (R "e2")
                   , .selectI64 (R "d_hi") (R "d_ord") (R "e2") (R "e1")
                   , .mulI64 (R "dm1") (R "d_lo") (R "dh1")
                   , .mulI64 (R "dm2") (R "d_hi") (R "dh2")
                   , .xori64 (R "dmx") (R "dm1") (R "dm2")
                   , .andi64 (R "dbucket") (R "dmx") (R "dmask2")
                   , .constI64 (R "dShift3") 3
                   , .shli64 (R "drow0") (R "dbucket") (R "dShift3")
                   , .constI64 (R "dRowWords") 4
                   , .cmpi64 (R "d_enable") .eq (R "d_ntc") (R "c0")
                   , .andi1 (R "d_c0") (R "d_enable") (R "d_live")
                   ] ++
                   stRowPtr (R "deq_p0") OFF_DEQ_E1 (R "drow0") 630 ++
                   stLoadRowWord (R "dce1_0") (R "deq_p0") 0 631 ++
                   stLoadRowWord (R "dce2_0") (R "deq_p0") 1 632 ++
                   [ .gepI64 (R "deq_p1") (R "deq_p0") (R "dRowWords")
                   , .addi64 (R "failedAt") (R "fuel") (R "c2")
                   , .cmpi64 (R "dSmall") .ult (R "fuel") (R "d_fuelCap")
                   , .cmpi64 (R "d_is_root") .eq (R "d_depth") (R "c0") ])
              , .ifI64 (R "rootHitRes") (R "d_is_root")
                  [ .ops
                      [ .cmpi64 (R "rh_e1_0") .eq (R "dce1_0") (R "d_lo")
                      , .cmpi64 (R "rh_e2_0") .eq (R "dce2_0") (R "d_hi")
                      , .andi1 (R "rh_12_0") (R "rh_e1_0") (R "rh_e2_0")
                      , .andi1 (R "rh_c0") (R "d_c0") (R "rh_12_0") ]
                  , .ifI64 (R "rh_w0") (R "rh_c0")
                      [ .ops
                          (stLoadRowWord (R "rdccl_0") (R "deq_p0") 2 633 ++
                           stLoadRowWord (R "rdcrs_0") (R "deq_p0") 3 634 ++
                           [ .andi64 (R "rres_0") (R "rdcrs_0") (R "d_mask32")
                           , .shrui64 (R "rsm0_s") (R "rdcrs_0") (R "d_sh32")
                           , .andi64 (R "rsmax_0") (R "rsm0_s") (R "d_mask14")
                           , .cmpi64 (R "rind0") .eq (R "rsmax_0") (R "c0")
                           , .cmpi64 (R "rcl0_cur") .eq (R "rdccl_0") (R "d_high")
                           , .andi1 (R "rcl0_c") (R "rcl0_cur") (R "rind0")
                           , .cmpi64 (R "rcl0_pm") .eq (R "rdccl_0") (R "d_radix")
                          , .andi1 (R "rcl0_p") (R "d_closed") (R "rcl0_pm")
                          , .ori1 (R "rcl0_ok") (R "rcl0_c") (R "rcl0_p")
                          , .cmpi64 (R "rpr0") .eq (R "rres_0") (R "c1")
                          , .cmpi64 (R "rfe0") .eq (R "rres_0") (R "failedAt")
                          , .cmpi64 (R "rfg0") .ugt (R "rres_0") (R "failedAt")
                          , .ori1 (R "rfl0") (R "rfe0") (R "rfg0")
                          , .andi1 (R "rrt0") (R "dSmall") (R "rfl0")
                          , .ori1 (R "rrn0") (R "rpr0") (R "rrt0")
                          , .andi1 (R "rok0") (R "rcl0_ok") (R "rrn0")
                          , .selectI64 (R "rout0") (R "rok0") (R "rres_0") (R "c0") ]) ]
                      (R "rout0") [] (R "c0")
                  , .ops [ .cmpi64 (R "rh_hit0") .ugt (R "rh_w0") (R "c0") ]
                  , .ifI64 (R "rh_out") (R "rh_hit0")
                      [] (R "rh_w0")
                      [ .ops
                          (stLoadRowWord (R "rdce1_1") (R "deq_p1") 0 1631 ++
                           stLoadRowWord (R "rdce2_1") (R "deq_p1") 1 1632 ++
                           [ .cmpi64 (R "rh_e1_1") .eq (R "rdce1_1") (R "d_lo")
                           , .cmpi64 (R "rh_e2_1") .eq (R "rdce2_1") (R "d_hi")
                           , .andi1 (R "rh_12_1") (R "rh_e1_1") (R "rh_e2_1")
                           , .andi1 (R "rh_c1") (R "d_c0") (R "rh_12_1") ])
                      , .ifI64 (R "rh_w1") (R "rh_c1")
                          [ .ops
                              (stLoadRowWord (R "rdccl_1") (R "deq_p1") 2 1633 ++
                               stLoadRowWord (R "rdcrs_1") (R "deq_p1") 3 1634 ++
                               [ .andi64 (R "rres_1") (R "rdcrs_1") (R "d_mask32")
                               , .shrui64 (R "rsm1_s") (R "rdcrs_1") (R "d_sh32")
                               , .andi64 (R "rsmax_1") (R "rsm1_s") (R "d_mask14")
                               , .cmpi64 (R "rind1") .eq (R "rsmax_1") (R "c0")
                               , .cmpi64 (R "rcl1_cur") .eq (R "rdccl_1") (R "d_high")
                               , .andi1 (R "rcl1_c") (R "rcl1_cur") (R "rind1")
                               , .cmpi64 (R "rcl1_pm") .eq (R "rdccl_1") (R "d_radix")
                               , .andi1 (R "rcl1_p") (R "d_closed") (R "rcl1_pm")
                               , .ori1 (R "rcl1_ok") (R "rcl1_c") (R "rcl1_p")
                               , .cmpi64 (R "rpr1") .eq (R "rres_1") (R "c1")
                               , .cmpi64 (R "rfe1") .eq (R "rres_1") (R "failedAt")
                               , .cmpi64 (R "rfg1") .ugt (R "rres_1") (R "failedAt")
                               , .ori1 (R "rfl1") (R "rfe1") (R "rfg1")
                               , .andi1 (R "rrt1") (R "dSmall") (R "rfl1")
                               , .ori1 (R "rrn1") (R "rpr1") (R "rrt1")
                               , .andi1 (R "rok1") (R "rcl1_ok") (R "rrn1")
                               , .selectI64 (R "rout1") (R "rok1") (R "rres_1") (R "c0") ]) ]
                          (R "rout1") [] (R "c0") ]
                      (R "rh_w1") ]
                  (R "rh_out") [] (R "c0")
              , .ops [ .cmpi64 (R "gotRootHit") .ugt (R "rootHitRes") (R "c0") ]
              , .ifI64 (R "r_root_hit") (R "gotRootHit")
                  [ .ops
                      [ .cmpi64 (R "rh_r1") .eq (R "rootHitRes") (R "c1")
                      , .cmpi64 (R "rh_fb") .ult (R "rootHitRes") (R "d_defFail")
                      , .selectI64 (R "rh_n1") (R "rh_r1") (R "c0") (R "c1")
                      , .cmpi64 (R "rh_isf") .eq (R "rh_n1") (R "c1")
                      , .andi1 (R "rh_bmp") (R "rh_isf") (R "rh_fb")
                      , .selectI64 (R "rh_ret") (R "rh_r1") (R "c1") (R "c0") ]
                  , .ifI64 (R "rh_exd") (R "rh_bmp")
                      [ .ops
                          (stLoadConst (R "rdex_0") K_DEQ_EXHAUST 17311 ++
                           [ .addi64 (R "rdex_1") (R "rdex_0") (R "c1") ] ++
                           stStoreConst K_DEQ_EXHAUST (R "rdex_1") 17316) ]
                      (R "c1") [] (R "c0") ]
                  (R "rh_ret")
              [ .ifI64 (R "openHitPair") (R "d_is_root")
                  [] (R "c0")
                  [ .ops
                      (stLoadRowWord (R "dccl_0") (R "deq_p0") 2 16330 ++
                       stLoadRowWord (R "dcrs_0") (R "deq_p0") 3 16340 ++
                       stLoadRowWord (R "dce1_1") (R "deq_p1") 0 1635 ++
                       stLoadRowWord (R "dce2_1") (R "deq_p1") 1 1636 ++
                       stLoadRowWord (R "dccl_1o") (R "deq_p1") 2 1637 ++
                       stLoadRowWord (R "dcrs_1o") (R "deq_p1") 3 1638 ++
                       [ .andi64 (R "res_0") (R "dcrs_0") (R "d_mask32")
                       , .shrui64 (R "sm0_s") (R "dcrs_0") (R "d_sh32")
                       , .andi64 (R "smax_0") (R "sm0_s") (R "d_mask14")
                       , .shrui64 (R "sd0_s") (R "dcrs_0") (R "d_sh46")
                       , .andi64 (R "sdep_0") (R "sd0_s") (R "d_mask14")
                       , .cmpi64 (R "ind0") .eq (R "smax_0") (R "c0")
                       , .cmpi64 (R "dep0") .eq (R "sdep_0") (R "d_depth")
                       , .cmpi64 (R "mgt0") .ugt (R "smax_0") (R "d_depth")
                       , .selectI64 (R "mle0_i") (R "mgt0") (R "c0") (R "c1")
                       , .cmpi64 (R "mle0") .eq (R "mle0_i") (R "c1")
                       , .cmpi64 (R "mcap0") .ult (R "smax_0") (R "d_ctxCapP1")
                       , .andi1 (R "dm0a") (R "dep0") (R "mle0")
                       , .andi1 (R "dm0b") (R "dm0a") (R "mcap0")
                       , .subi64 (R "sm0_m1") (R "smax_0") (R "c1")
                       , .selectI64 (R "sidx_0") (R "ind0") (R "c0") (R "sm0_m1")
                       , .selectI64 (R "sidx_0s") (R "dm0b") (R "sidx_0") (R "c0") ] ++
                       stLoadArr (R "wst_0") OFF_CTX_STAMP (R "sidx_0s") 8270 ++
                       [ .cmpi64 (R "wep0") .ugt (R "wst_0") (R "d_ctx_ep")
                       , .cmpi64 (R "wpos0") .ugt (R "wst_0") (R "c0")
                       , .cmpi64 (R "wlt0") .ult (R "wst_0") (R "d_radix")
                       , .andi1 (R "wok0a") (R "wep0") (R "wpos0")
                       , .andi1 (R "wok0b") (R "wok0a") (R "wlt0")
                       , .andi1 (R "pref0_ok") (R "dm0b") (R "wok0b")
                       , .ori1 (R "scope0_ok") (R "ind0") (R "pref0_ok")
                       , .selectI64 (R "stmp_0") (R "ind0") (R "c0") (R "wst_0")
                       , .addi64 (R "wcl_0") (R "d_high") (R "stmp_0")
                       , .cmpi64 (R "dh_e1_0") .eq (R "dce1_0") (R "d_lo")
                       , .cmpi64 (R "dh_e2_0") .eq (R "dce2_0") (R "d_hi")
                       , .cmpi64 (R "dh_cl_0_eq") .eq (R "dccl_0") (R "wcl_0")
                       , .andi1 (R "dh_cl_0_cur") (R "dh_cl_0_eq") (R "scope0_ok")
                       , .cmpi64 (R "dh_cl_0_perm") .eq (R "dccl_0") (R "d_radix")
                       , .andi1 (R "dh_cl_0_pok") (R "d_closed") (R "dh_cl_0_perm")
                       , .ori1 (R "dh_cl_0") (R "dh_cl_0_cur") (R "dh_cl_0_pok")
                       , .cmpi64 (R "dProved0") .eq (R "res_0") (R "c1")
                       , .cmpi64 (R "dFailEq0") .eq (R "res_0") (R "failedAt")
                       , .cmpi64 (R "dFailGt0") .ugt (R "res_0") (R "failedAt")
                       , .ori1 (R "dFailed0") (R "dFailEq0") (R "dFailGt0")
                       , .andi1 (R "dRetry0") (R "dSmall") (R "dFailed0")
                       , .ori1 (R "dh_rn0") (R "dProved0") (R "dRetry0")
                       , .andi1 (R "dh_12_0") (R "dh_e1_0") (R "dh_e2_0")
                       , .andi1 (R "dh_cr0") (R "dh_cl_0") (R "dh_rn0")
                       , .andi1 (R "dh_all0") (R "dh_12_0") (R "dh_cr0")
                       , .andi1 (R "d_hit0") (R "d_c0") (R "dh_all0")
                       , .andi64 (R "res_1") (R "dcrs_1o") (R "d_mask32")
                       , .shrui64 (R "sm1_s") (R "dcrs_1o") (R "d_sh32")
                       , .andi64 (R "smax_1") (R "sm1_s") (R "d_mask14")
                       , .shrui64 (R "sd1_s") (R "dcrs_1o") (R "d_sh46")
                       , .andi64 (R "sdep_1") (R "sd1_s") (R "d_mask14")
                       , .cmpi64 (R "ind1") .eq (R "smax_1") (R "c0")
                       , .cmpi64 (R "dep1") .eq (R "sdep_1") (R "d_depth")
                       , .cmpi64 (R "mgt1") .ugt (R "smax_1") (R "d_depth")
                       , .selectI64 (R "mle1_i") (R "mgt1") (R "c0") (R "c1")
                       , .cmpi64 (R "mle1") .eq (R "mle1_i") (R "c1")
                       , .cmpi64 (R "mcap1") .ult (R "smax_1") (R "d_ctxCapP1")
                       , .andi1 (R "dm1a") (R "dep1") (R "mle1")
                       , .andi1 (R "dm1b") (R "dm1a") (R "mcap1")
                       , .subi64 (R "sm1_m1") (R "smax_1") (R "c1")
                       , .selectI64 (R "sidx_1") (R "ind1") (R "c0") (R "sm1_m1")
                       , .selectI64 (R "sidx_1s") (R "dm1b") (R "sidx_1") (R "c0") ] ++
                       stLoadArr (R "wst_1") OFF_CTX_STAMP (R "sidx_1s") 8280 ++
                       [ .cmpi64 (R "wep1") .ugt (R "wst_1") (R "d_ctx_ep")
                       , .cmpi64 (R "wpos1") .ugt (R "wst_1") (R "c0")
                       , .cmpi64 (R "wlt1") .ult (R "wst_1") (R "d_radix")
                       , .andi1 (R "wok1a") (R "wep1") (R "wpos1")
                       , .andi1 (R "wok1b") (R "wok1a") (R "wlt1")
                       , .andi1 (R "pref1_ok") (R "dm1b") (R "wok1b")
                       , .ori1 (R "scope1_ok") (R "ind1") (R "pref1_ok")
                       , .selectI64 (R "stmp_1") (R "ind1") (R "c0") (R "wst_1")
                       , .addi64 (R "wcl_1") (R "d_high") (R "stmp_1")
                       , .cmpi64 (R "dh_e1_1") .eq (R "dce1_1") (R "d_lo")
                       , .cmpi64 (R "dh_e2_1") .eq (R "dce2_1") (R "d_hi")
                       , .cmpi64 (R "dh_cl_1_eq") .eq (R "dccl_1o") (R "wcl_1")
                       , .andi1 (R "dh_cl_1_cur") (R "dh_cl_1_eq") (R "scope1_ok")
                       , .cmpi64 (R "dh_cl_1_perm") .eq (R "dccl_1o") (R "d_radix")
                       , .andi1 (R "dh_cl_1_pok") (R "d_closed") (R "dh_cl_1_perm")
                       , .ori1 (R "dh_cl_1") (R "dh_cl_1_cur") (R "dh_cl_1_pok")
                       , .cmpi64 (R "dProved1") .eq (R "res_1") (R "c1")
                       , .cmpi64 (R "dFailEq1") .eq (R "res_1") (R "failedAt")
                       , .cmpi64 (R "dFailGt1") .ugt (R "res_1") (R "failedAt")
                       , .ori1 (R "dFailed1") (R "dFailEq1") (R "dFailGt1")
                       , .andi1 (R "dRetry1") (R "dSmall") (R "dFailed1")
                       , .ori1 (R "dh_rn1") (R "dProved1") (R "dRetry1")
                       , .andi1 (R "dh_12_1") (R "dh_e1_1") (R "dh_e2_1")
                       , .andi1 (R "dh_cr1") (R "dh_cl_1") (R "dh_rn1")
                       , .andi1 (R "dh_all1") (R "dh_12_1") (R "dh_cr1")
                       , .andi1 (R "d_hit1") (R "d_c0") (R "dh_all1")
                       , .ori1 (R "d_hit_o") (R "d_hit0") (R "d_hit1")
                       , .selectI64 (R "dcrs_o") (R "d_hit0") (R "res_0") (R "res_1")
                       , .selectI64 (R "hsmax_o") (R "d_hit0") (R "smax_0") (R "smax_1")
                       , .shli64 (R "hsm_hi") (R "hsmax_o") (R "d_sh32")
                       , .ori64 (R "ohp_v") (R "hsm_hi") (R "dcrs_o")
                       , .selectI64 (R "ohp_out") (R "d_hit_o") (R "ohp_v") (R "c0") ]) ]
                  (R "ohp_out")
              , .ops
                  [ .cmpi64 (R "d_hit") .ugt (R "openHitPair") (R "c0")
                  , .andi64 (R "dcrs") (R "openHitPair") (R "d_mask32")
                  , .shrui64 (R "hit_smax") (R "openHitPair") (R "d_sh32") ]
              , .ifI64 (R "r_dhit") (R "d_hit")
                  [ .ops
                      [ .cmpi64 (R "dh_r1") .eq (R "dcrs") (R "c1")
                      , .cmpi64 (R "dh_fbound") .ult (R "dcrs") (R "d_defFail")
                      , .selectI64 (R "dh_not1") (R "dh_r1") (R "c0") (R "c1")
                      , .cmpi64 (R "dh_is_fail") .eq (R "dh_not1") (R "c1")
                      , .andi1 (R "dh_bump") (R "dh_is_fail") (R "dh_fbound")
                      , .cmpi64 (R "dh_smax_nz") .ugt (R "hit_smax") (R "c0")
                      , .selectI64 (R "dh_ret") (R "dh_r1") (R "c1") (R "c0")
                      ]
                  , .ifI64 (R "dh_ex_done") (R "dh_bump")
                      [ .ops
                          (stLoadConst (R "dex_h0") K_DEQ_EXHAUST 17310 ++
                           [ .addi64 (R "dex_h1") (R "dex_h0") (R "c1") ] ++
                           stStoreConst K_DEQ_EXHAUST (R "dex_h1") 17315) ]
                      (R "c1") [] (R "c0")
                  , .ifI64 (R "dh_mx_done") (R "dh_smax_nz")
                      [ .ops (raiseCtxMaxRead (R "hit_smax") 17360) ]
                      (R "c1") [] (R "c0")
                  ]
                  (R "dh_ret")
              [ .ops
                  (stLoadConst (R "dex_start") K_DEQ_EXHAUST 17200 ++
                   stLoadConst (R "wht_start") K_WH_TRIPS 17205 ++
                   [ .cmpi64 (R "d_has_ctx") .ugt (R "d_depth") (R "c0") ])
              , .ifI64 (R "prev_max_r") (R "d_has_ctx")
                  [ .ops
                      (stLoadConst (R "pmr_v") K_CTX_MAX_READ 17375 ++
                       stStoreConst K_CTX_MAX_READ (R "c0") 17380) ]
                  (R "pmr_v") [] (R "c0")
              , .ops
                  (stLoadConst (R "trialMode") K_LET_TRIAL 17210 ++
                   stLoadConst (R "proofRow") K_LET_PROOF 17280 ++
                   [ .subi64 (R "remaining") (R "fuel") (R "c1")
                   , .constI64 (R "proofCap") (letTrialDepth true)
                   , .constI64 (R "dataCap") (letTrialDepth false)
                   , .cmpi64 (R "inTheorem") .eq (R "proofRow") (R "c1")
                   , .selectI64 (R "trialCap") (R "inTheorem") (R "proofCap") (R "dataCap")
                   , .cmpi64 (R "trialActive") .eq (R "trialMode") (R "c1")
                   , .cmpi64 (R "exceeds") .ugt (R "remaining") (R "trialCap")
                   , .andi1 (R "limitTrial") (R "trialActive") (R "exceeds")
                   , .selectI64 (R "f1") (R "limitTrial") (R "trialCap") (R "remaining")
                   , .addi64 (R "dex_lt1") (R "dex_start") (R "c1")
                   , .selectI64 (R "dex_lt2") (R "limitTrial") (R "dex_lt1") (R "dex_start") ] ++
                   stStoreConst K_DEQ_EXHAUST (R "dex_lt2") 17290 ++
                   stLoadArr (R "ra1") OFF_E_A (R "e1") 310 ++
                   stLoadArr (R "rb1") OFF_E_B (R "e1") 320 ++
                   stLoadArr (R "rc1") OFF_E_C (R "e1") 330 ++
                   stLoadArr (R "ra2") OFF_E_A (R "e2") 350 ++
                   stLoadArr (R "rb2") OFF_E_B (R "e2") 360 ++
                   stLoadArr (R "rc2") OFF_E_C (R "e2") 370)
              , .ifI64 (R "fast_hit") (R "rteq")
                  [ .ops
                      (lowerNatTag (R "rt1") (R "c7") (R "fr_nat") 16000 ++
                      [ .cmpi64 (R "fr_bv") .eq (R "rt1") (R "c0")
                      , .cmpi64 (R "fr_srt") .eq (R "rt1") (R "c1")
                      , .cmpi64 (R "fr_cst") .eq (R "rt1") (R "c2")
                      , .cmpi64 (R "fr_app") .eq (R "rt1") (R "c3")
                      , .cmpi64 (R "fr_str") .eq (R "rt1") (R "c8")
                      , .cmpi64 (R "fr_pj") .eq (R "rt1") (R "c9")
                      , .ori1 (R "fr_lit") (R "fr_nat") (R "fr_str")
                      , .ori1 (R "fr_at") (R "fr_bv") (R "fr_lit")
                      , .cmpi64 (R "ra_eq") .eq (R "ra1") (R "ra2")
                      , .cmpi64 (R "rb_eq") .eq (R "rb1") (R "rb2")
                      ])
                  , .ifI64 (R "fh_at") (R "fr_at")
                      [ .ops [ .selectI64 (R "fha") (R "ra_eq") (R "c1") (R "c0") ] ]
                      (R "fha")
                      [ .ifI64 (R "fh_srt") (R "fr_srt")
                          [ .ops [ .callI64 (R "f_ueq") "tlean_k_u_eq" [R "st", R "ra1", R "ra2"] ] ]
                          (R "f_ueq")
                          [ .ifI64 (R "fh_cst") (R "fr_cst")
                              [ .ifI64 (R "fh_ca") (R "ra_eq")
                                  [ .ifI64 (R "fh_cb") (R "rb_eq")
                                      [] (R "c1")
                                      [ .whileI64 "fcu" [R "rb1", R "rb2", R "c1"]
                                          [R "fp1", R "fp2", R "fok"]
                                          [ .cmpi64 (R "fp1p") .ugt (R "fp1") (R "c0")
                                          , .cmpi64 (R "fp2p") .ugt (R "fp2") (R "c0")
                                          , .cmpi64 (R "fok1") .eq (R "fok") (R "c1")
                                          , .andi1 (R "fcgo1") (R "fp1p") (R "fp2p")
                                          , .andi1 (R "fcgo") (R "fcgo1") (R "fok1")
                                          ]
                                          (R "fcgo")
                                          [R "fbp1", R "fbp2", R "fbok"]
                                          (stLoadArr (R "fu1v") OFF_P_VAL (R "fbp1") 380 ++
                                           stLoadArr (R "fu1n") OFF_P_NEXT (R "fbp1") 390 ++
                                           stLoadArr (R "fu2v") OFF_P_VAL (R "fbp2") 400 ++
                                           stLoadArr (R "fu2n") OFF_P_NEXT (R "fbp2") 410 ++
                                           [ .callI64 (R "fue") "tlean_k_u_eq" [R "st", R "fu1v", R "fu2v"] ])
                                          [R "fu1n", R "fu2n", R "fue"]
                                      , .ops
                                          [ .cmpi64 (R "fp1z") .eq (.proj "fcu" 0) (R "c0")
                                          , .cmpi64 (R "fp2z") .eq (.proj "fcu" 1) (R "c0")
                                          , .cmpi64 (R "fokf") .eq (.proj "fcu" 2) (R "c1")
                                          , .andi1 (R "fc12") (R "fp1z") (R "fp2z")
                                          , .andi1 (R "fcok") (R "fc12") (R "fokf")
                                          , .selectI64 (R "frcst") (R "fcok") (R "c1") (R "c0")
                                          ]
                                      ]
                                      (R "frcst")
                                  ]
                                  (R "fh_cb")
                                  []
                                  (R "c0")
                              ]
                              (R "fh_ca")
                              [ .ifI64 (R "fh_ap") (R "fr_app")
                                  [ .ops
                                      (stLoadArr (R "fnTagLeft") OFF_E_TAG (R "ra1") 725 ++
                                       [ .cmpi64 (R "betaLeft") .eq (R "fnTagLeft") (R "c4")
                                       , .selectI64 (R "nbLeft_i") (R "betaLeft") (R "c0") (R "c1")
                                       , .cmpi64 (R "nbLeft") .eq (R "nbLeft_i") (R "c1")
                                       , .andi1 (R "sameFnFast") (R "ra_eq") (R "nbLeft")
                                       , .constI64 (R "ccap_ap") C_CAP ])
                                  , .ifI64 (R "apFastOut") (R "sameFnFast")
                                      [ .ops [ .cmpi64 (R "fnL_is_c") .eq (R "fnTagLeft") (R "c2") ]
                                      , .ifI64 (R "sHead") (R "fnL_is_c")
                                          [ .ops (stLoadArr (R "sHead_c") OFF_E_A (R "ra1") 727) ]
                                          (R "sHead_c")
                                          [ .ops [ .callI64 (R "sHead_w") "tlean_k_app_head" [R "st", R "ra1"] ] ]
                                          (R "sHead_w")
                                      , .ops
                                          ([ .cmpi64 (R "sh_pos") .ugt (R "sHead") (R "c0")
                                           , .cmpi64 (R "sh_ltc") .ult (R "sHead") (R "ccap_ap")
                                           , .andi1 (R "sh_in") (R "sh_pos") (R "sh_ltc")
                                           , .selectI64 (R "sh_sl") (R "sh_in") (R "sHead") (R "c0") ] ++
                                           stLoadArr (R "sh_def") OFF_C_DEF (R "sh_sl") 728 ++
                                           [ .cmpi64 (R "sh_strm") .ugt (R "memo_limit") (R "c0")
                                           , .cmpi64 (R "sh_d2") .eq (R "sh_def") (R "c2")
                                           , .cmpi64 (R "sh_d4") .eq (R "sh_def") (R "c4")
                                           , .andi1 (R "sh_isdef") (R "sh_in") (R "sh_d2")
                                           , .andi1 (R "sh_isctor") (R "sh_in") (R "sh_d4")
                                           , .andi1 (R "sh_sdef") (R "sh_strm") (R "sh_isdef")
                                           , .ori1 (R "sh_dc") (R "sh_isdef") (R "sh_isctor")
                                           , .andi1 (R "sh_shead") (R "sh_strm") (R "sh_dc") ])
                                      , .ifI64 (R "sh_br") (R "sh_sdef")
                                          [ .ops
                                              (stLoadArr (R "sh_bt1") OFF_E_TAG (R "rb1") 729 ++
                                               stLoadArr (R "sh_bt2") OFF_E_TAG (R "rb2") 730 ++
                                               [ .cmpi64 (R "sh_l1") .eq (R "sh_bt1") (R "c4")
                                               , .cmpi64 (R "sh_l2") .eq (R "sh_bt2") (R "c4")
                                               , .andi1 (R "sh_bl") (R "sh_l1") (R "sh_l2") ])
                                          , .ifI64 (R "sh_br2") (R "sh_bl")
                                              [ .ops [ .callI64 (R "sh_brr") "tlean_k_branch_trial" [R "st", R "sHead", R "e1", R "e2"] ] ]
                                              (R "sh_brr") [] (R "c0") ]
                                          (R "sh_br2") [] (R "c0")
                                      , .ops [ .cmpi64 (R "sh_br_ok") .eq (R "sh_br") (R "c1") ]
                                      , .ifI64 (R "sh_r1") (R "sh_br_ok")
                                          [] (R "c1")
                                          [ .ifI64 (R "sh_at") (R "sh_shead")
                                              [ .ops [ .callI64 (R "sh_atr") "tlean_k_application_trial"
                                                  [R "st", R "sHead", R "sHead", R "e1", R "e2", R "f1"] ] ]
                                              (R "sh_atr") [] (R "c0")
                                          , .ops [ .cmpi64 (R "sh_at_ok") .eq (R "sh_at") (R "c1") ]
                                          , .ifI64 (R "sh_r2") (R "sh_at_ok")
                                              [] (R "c1")
                                              [ .ifI64 (R "sh_pb") (R "sh_sdef")
                                                  [ .ops [ .callI64 (R "sh_pbr") "tlean_k_prefer_body" [R "st", R "ra1", R "rb1", R "rb2"] ] ]
                                                  (R "sh_pbr") [] (R "c0")
                                              , .ops [ .cmpi64 (R "sh_go_arg") .eq (R "sh_pb") (R "c0") ]
                                              , .ifI64 (R "sh_r3") (R "sh_go_arg")
                                                  [ .ops [ .callI64 (R "sh_aeq") "tlean_k_is_def_eq" [R "st", R "rb1", R "rb2", R "f1"] ] ]
                                                  (R "sh_aeq") [] (R "c0") ]
                                              (R "sh_r3") ]
                                          (R "sh_r2") ]
                                      (R "sh_r1")
                                      [ .ops
                                          (stLoadArr (R "fnTagRight") OFF_E_TAG (R "ra2") 735 ++
                                           [ .cmpi64 (R "bc_fl3") .eq (R "fnTagLeft") (R "c3")
                                           , .cmpi64 (R "bc_fr3") .eq (R "fnTagRight") (R "c3")
                                           , .andi1 (R "bc_both3") (R "bc_fl3") (R "bc_fr3")
                                           , .selectI64 (R "bc_s1") (R "bc_both3") (R "ra1") (R "c0")
                                           , .selectI64 (R "bc_s2") (R "bc_both3") (R "ra2") (R "c0") ] ++
                                           stLoadArr (R "bc_op1") OFF_E_A (R "bc_s1") 7351 ++
                                           stLoadArr (R "bc_op2") OFF_E_A (R "bc_s2") 7352 ++
                                           stLoadArr (R "bc_x1") OFF_E_B (R "bc_s1") 7353 ++
                                           stLoadArr (R "bc_x2") OFF_E_B (R "bc_s2") 7354 ++
                                           [ .cmpi64 (R "bc_op_eq") .eq (R "bc_op1") (R "bc_op2")
                                           , .cmpi64 (R "bc_op_pos") .ugt (R "bc_op1") (R "c0")
                                           , .cmpi64 (R "bc_op_lt") .ult (R "bc_op1") (R "q_ecap")
                                           , .andi1 (R "bc_o0") (R "bc_both3") (R "bc_op_eq")
                                           , .andi1 (R "bc_o1") (R "bc_op_pos") (R "bc_op_lt")
                                           , .andi1 (R "bc_o2") (R "bc_o0") (R "bc_o1")
                                           , .selectI64 (R "bc_osl") (R "bc_o2") (R "bc_op1") (R "c0")
                                           , .selectI64 (R "bc_x1sl") (R "bc_o2") (R "bc_x1") (R "c0")
                                           , .selectI64 (R "bc_x2sl") (R "bc_o2") (R "bc_x2") (R "c0") ] ++
                                           stLoadArr (R "bc_otg") OFF_E_TAG (R "bc_osl") 7355 ++
                                           stLoadArr (R "bc_x1tg") OFF_E_TAG (R "bc_x1sl") 7356 ++
                                           stLoadArr (R "bc_x2tg") OFF_E_TAG (R "bc_x2sl") 7357 ++
                                           [ .cmpi64 (R "bc_ocst") .eq (R "bc_otg") (R "c2")
                                           , .cmpi64 (R "bc_x1ap") .eq (R "bc_x1tg") (R "c3")
                                           , .cmpi64 (R "bc_x2ap") .eq (R "bc_x2tg") (R "c3")
                                           , .andi1 (R "bc_xap") (R "bc_x1ap") (R "bc_x2ap")
                                           , .andi1 (R "bc_go0") (R "bc_o2") (R "bc_ocst")
                                           , .andi1 (R "bc_try") (R "bc_go0") (R "bc_xap") ])
                                      , .ifI64 (R "bc_res") (R "bc_try")
                                          [ .ops [ .callI64 (R "bc_call") "tlean_k_deq_bin_chain"
                                              [R "st", R "e1", R "e2", R "bc_op1", R "f1"] ] ]
                                          (R "bc_call") [] (R "c0")
                                      , .ops [ .cmpi64 (R "bc_hit") .eq (R "bc_res") (R "c1") ]
                                      , .ifI64 (R "bc_out") (R "bc_hit")
                                          [] (R "c1")
                                      [ .ops
                                          [ .cmpi64 (R "fnL_c2") .eq (R "fnTagLeft") (R "c2")
                                           , .cmpi64 (R "fnR_c2") .eq (R "fnTagRight") (R "c2") ]
                                      , .ifI64 (R "leftHead") (R "fnL_c2")
                                          [ .ops (stLoadArr (R "lh_c") OFF_E_A (R "ra1") 736) ] (R "lh_c")
                                          [ .ops [ .callI64 (R "lh_w") "tlean_k_app_head" [R "st", R "e1"] ] ] (R "lh_w")
                                      , .ifI64 (R "rightHead") (R "fnR_c2")
                                          [ .ops (stLoadArr (R "rh_c") OFF_E_A (R "ra2") 737) ] (R "rh_c")
                                          [ .ops [ .callI64 (R "rh_w") "tlean_k_app_head" [R "st", R "e2"] ] ] (R "rh_w")
                                      , .ops
                                          [ .cmpi64 (R "leftNew") .ugt (R "leftHead") (R "rightHead")
                                          , .selectI64 (R "source") (R "leftNew") (R "e1") (R "e2")
                                          , .selectI64 (R "target") (R "leftNew") (R "e2") (R "e1")
                                          , .selectI64 (R "older") (R "leftNew") (R "rightHead") (R "leftHead")
                                          , .selectI64 (R "newer") (R "leftNew") (R "leftHead") (R "rightHead")
                                          , .cmpi64 (R "distinct") .ugt (R "newer") (R "older")
                                          , .cmpi64 (R "hasHead") .ugt (R "older") (R "c0")
                                          , .andi1 (R "tryDelta") (R "distinct") (R "hasHead") ]
                                      , .ifI64 (R "converted") (R "tryDelta")
                                          [ .ops
                                              [ .callI64 (R "hd_res") "tlean_k_height_delta"
                                                  [R "st", R "e1", R "e2", R "leftHead", R "rightHead", R "f1", R "memo_limit"] ] ]
                                          (R "hd_res")
                                          [ .ops
                                              [ .cmpi64 (R "unnamed") .eq (R "older") (R "c0")
                                              , .cmpi64 (R "exporting") .ugt (R "memo_limit") (R "c0")
                                              , .andi1 (R "oneNamed") (R "distinct") (R "unnamed")
                                              , .andi1 (R "spinePair") (R "oneNamed") (R "exporting") ]
                                          , .ifI64 (R "branchMatch") (R "spinePair")
                                              [ .ops [ .callI64 (R "multiBeta") "tlean_k_beta_spine_trial"
                                                  [R "st", R "target", R "source", R "f1"] ] ]
                                              (R "multiBeta")
                                              [ .ops
                                                  [ .cmpi64 (R "bothOpen") .eq (R "newer") (R "c0")
                                                  , .andi1 (R "openExport") (R "bothOpen") (R "exporting")
                                                  , .selectI64 (R "openSide") (R "ra_eq") (R "c0") (R "c1")
                                                  , .cmpi64 (R "varied") .eq (R "openSide") (R "c1")
                                                  , .andi1 (R "tryTwin") (R "openExport") (R "varied") ]
                                              , .ifI64 (R "attempt") (R "tryTwin")
                                                  [ .ops [ .callI64 (R "twins") "tlean_k_twin_spine"
                                                      [R "st", R "e1", R "e2", R "f1"] ] ] (R "twins")
                                                  [ .ops
                                                      ([ .cmpi64 (R "old_ltc") .ult (R "older") (R "ccap_ap")
                                                       , .andi1 (R "old_ok") (R "hasHead") (R "old_ltc")
                                                       , .selectI64 (R "old_sl") (R "old_ok") (R "older") (R "c0") ] ++
                                                       stLoadArr (R "old_def") OFF_C_DEF (R "old_sl") 738 ++
                                                       [ .cmpi64 (R "old_d2") .eq (R "old_def") (R "c2")
                                                       , .andi1 (R "old_can0") (R "old_ok") (R "old_d2")
                                                       , .andi1 (R "old_can") (R "old_can0") (R "exporting") ])
                                                  , .ifI64 (R "brGuard") (R "old_can")
                                                      [ .ops [ .callI64 (R "branchResult") "tlean_k_branch_trial"
                                                          [R "st", R "older", R "e1", R "e2"] ] ] (R "branchResult") [] (R "c0") ]
                                                  (R "brGuard") ]
                                              (R "attempt") ]
                                          (R "branchMatch")
                                      , .ops
                                          [ .cmpi64 (R "doneDelta") .eq (R "converted") (R "c1")
                                          , .cmpi64 (R "betaRight") .eq (R "fnTagRight") (R "c4")
                                          , .ori1 (R "hasBeta") (R "betaLeft") (R "betaRight")
                                          , .ori1 (R "contractPair") (R "doneDelta") (R "hasBeta")
                                          , .selectI64 (R "deltaOnly") (R "tryDelta") (R "c1") (R "c0")
                                          , .selectI64 (R "wholeFirst") (R "memo_fixed") (R "c0") (R "deltaOnly")
                                          , .cmpi64 (R "skipPrefix") .eq (R "wholeFirst") (R "c1")
                                          , .ori1 (R "deferPair") (R "contractPair") (R "skipPrefix") ]
                                      , .ifI64 (R "congruent") (R "deferPair")
                                          [ .ifI64 (R "tryBeta") (R "memo_fixed") [] (R "converted")
                                              [ .ifI64 (R "direct") (R "hasBeta")
                                                  [ .ops [ .callI64 (R "pair") "tlean_k_beta_pair" [R "st", R "e1", R "e2", R "f1"] ] ]
                                                  (R "pair") [] (R "converted") ]
                                              (R "direct") ]
                                          (R "tryBeta")
                                          [ .ops
                                              ([ .cmpi64 (R "streamMode") .ugt (R "memo_limit") (R "c0")
                                               , .andi1 (R "streamHead") (R "hasHead") (R "streamMode")
                                               , .cmpi64 (R "lh_ltc") .ult (R "leftHead") (R "ccap_ap")
                                               , .cmpi64 (R "lh_pos") .ugt (R "leftHead") (R "c0")
                                               , .andi1 (R "lh_in") (R "lh_pos") (R "lh_ltc")
                                               , .selectI64 (R "lh_sl") (R "lh_in") (R "leftHead") (R "c0") ] ++
                                               stLoadArr (R "lh_def") OFF_C_DEF (R "lh_sl") 739 ++
                                               [ .cmpi64 (R "lh_d2") .eq (R "lh_def") (R "c2")
                                               , .andi1 (R "lh_isdef") (R "lh_in") (R "lh_d2")
                                               , .andi1 (R "canPref") (R "streamHead") (R "lh_isdef") ])
                                          , .ifI64 (R "appTrial") (R "streamHead")
                                              [ .ops [ .callI64 (R "trialResult") "tlean_k_application_trial"
                                                  [R "st", R "leftHead", R "rightHead", R "e1", R "e2", R "f1"] ] ]
                                              (R "trialResult") [] (R "c0")
                                          , .ops [ .cmpi64 (R "earlyMatch") .eq (R "appTrial") (R "c1") ]
                                          , .ifI64 (R "combined") (R "earlyMatch") [] (R "c1")
                                              [ .ifI64 (R "majorOrder") (R "ra_eq") [] (R "c0")
                                                  [ .ifI64 (R "early") (R "streamHead")
                                                      [ .ops [ .callI64 (R "readyMajor") "tlean_k_major_first"
                                                          [R "st", R "leftHead", R "ra1", R "ra2"] ] ]
                                                      (R "readyMajor") [] (R "c0") ] (R "early")
                                              , .ops [ .cmpi64 (R "majorFirst") .eq (R "majorOrder") (R "c1") ]
                                              , .ifI64 (R "fe_f") (R "ra_eq") [] (R "c1")
                                                  [ .ifI64 (R "headTrial") (R "streamHead")
                                                      [ .ifI64 (R "firstTest") (R "majorFirst")
                                                          [ .ops [ .callI64 (R "majorEq") "tlean_k_is_def_eq"
                                                              [R "st", R "rb1", R "rb2", R "f1"] ] ] (R "majorEq")
                                                          [ .ops [ .callI64 (R "prefix") "tlean_k_projected_prefix"
                                                              [R "st", R "leftHead", R "ra1", R "ra2", R "f1", R "rb1", R "rb2"] ] ] (R "prefix") ]
                                                      (R "firstTest")
                                                      [ .ops [ .andi1 (R "mixedHead") (R "streamMode") (R "distinct") ]
                                                      , .ifI64 (R "ordinary") (R "mixedHead") [] (R "c0")
                                                          [ .ops [ .callI64 (R "partialEq") "tlean_k_is_def_eq"
                                                              [R "st", R "ra1", R "ra2", R "f1"] ] ]
                                                          (R "partialEq") ]
                                                      (R "ordinary") ]
                                                  (R "headTrial")
                                              , .ifI64 (R "preferBody") (R "canPref")
                                                  [ .ops [ .callI64 (R "closedBody") "tlean_k_prefer_body" [R "st", R "ra1", R "rb1", R "rb2"] ] ]
                                                  (R "closedBody") [] (R "c0")
                                              , .ops [ .cmpi64 (R "sameFunction") .eq (R "fe_f") (R "c1")
                                                     , .cmpi64 (R "inspectArg") .eq (R "preferBody") (R "c0")
                                                     , .andi1 (R "fe_f1") (R "sameFunction") (R "inspectArg") ]
                                              , .ifI64 (R "fe_a") (R "fe_f1")
                                                  [ .ifI64 (R "secondTest") (R "majorFirst")
                                                      [ .ops [ .callI64 (R "laterPrefix") "tlean_k_prefix"
                                                          [R "st", R "ra1", R "ra2", R "f1"] ] ] (R "laterPrefix")
                                                      [ .ops [ .callI64 (R "fe_a1") "tlean_k_is_def_eq"
                                                          [R "st", R "rb1", R "rb2", R "f1"] ] ] (R "fe_a1") ]
                                                  (R "secondTest")
                                                  []
                                                  (R "c0")
                                              ] (R "fe_a")
                                          ] (R "combined")
                                      ]
                                      (R "congruent") ]
                                  (R "bc_out") ]
                                  (R "apFastOut")
                                  [ .ifI64 (R "fh_pj") (R "fr_pj")
                                      [ .ops [ .andi1 (R "fpj_ab") (R "ra_eq") (R "rb_eq") ]
                                      , .ifI64 (R "fh_pj1") (R "fpj_ab")
                                          [ .ops [ .callI64 (R "fpjc") "tlean_k_is_def_eq" [R "st", R "rc1", R "rc2", R "f1"] ] ]
                                          (R "fpjc")
                                          []
                                          (R "c0")
                                      ]
                                      (R "fh_pj1")
                                      [ .ops [ .constI64 (R "letTag") 6
                                             , .constI64 (R "lamTag") 4
                                             , .constI64 (R "piTag") 5
                                             , .cmpi64 (R "lamPair") .eq (R "rt1") (R "lamTag")
                                             , .cmpi64 (R "piPair") .eq (R "rt1") (R "piTag")
                                             , .ori1 (R "bndPair") (R "lamPair") (R "piPair")
                                             , .cmpi64 (R "letPair") .eq (R "rt1") (R "letTag")
                                             , .cmpi64 (R "letStream") .ugt (R "memo_limit") (R "c0")
                                             , .andi1 (R "pairTrial") (R "letPair") (R "letStream") ]
                                      , .ifI64 (R "bndFast") (R "bndPair")
                                          [ .ifI64 (R "bndDom") (R "ra_eq") [] (R "c1")
                                              [ .ops [ .callI64 (R "bndDomEq") "tlean_k_is_def_eq" [R "st", R "ra1", R "ra2", R "f1"] ] ]
                                              (R "bndDomEq")
                                          , .ops [ .cmpi64 (R "bndDomOk") .eq (R "bndDom") (R "c1") ]
                                          , .ifI64 (R "bndBod") (R "bndDomOk")
                                              [ .ifI64 (R "bndSameBod") (R "rb_eq") [] (R "c1")
                                                  [ .ops [ .cmpi64 (R "fbnd_ctx0") .eq (R "d_depth") (R "c0") ]
                                                  , .ifI64 (R "bndOpen") (R "fbnd_ctx0")
                                                      [ .ops [ .callI64 (R "fbnd_res") "tlean_k_deq_binder_fv" [R "st", R "rt1", R "ra1", R "rb1", R "rb2", R "f1"] ] ]
                                                      (R "fbnd_res")
                                                      [ .ops
                                                          ([ .constI64 (R "ctxcap_f") CTX_CAP ] ++
                                                           stLoadConst (R "clen_f") K_CTX_LEN 175 ++
                                                           [ .cmpi64 (R "cok_f") .ult (R "clen_f") (R "ctxcap_f") ])
                                                      , .ifI64 (R "bndOpenCtx") (R "cok_f")
                                                          [ .ops
                                                              (pushKernelBinder (R "clen_f") (R "ra1") 185 ++
                                                               [ .addi64 (R "clen_fp") (R "clen_f") (R "c1") ] ++
                                                               stStoreConst K_CTX_LEN (R "clen_fp") 195 ++
                                                               [ .callI64 (R "bndBodEq") "tlean_k_is_def_eq" [R "st", R "rb1", R "rb2", R "f1"] ] ++
                                                               stStoreConst K_CTX_LEN (R "clen_f") 205)
                                                          ]
                                                          (R "bndBodEq")
                                                          [ .ops (stLoadConst (R "dex_cf0") K_DEQ_EXHAUST 17320 ++ [ .addi64 (R "dex_cf1") (R "dex_cf0") (R "c1") ] ++ stStoreConst K_DEQ_EXHAUST (R "dex_cf1") 17325) ]
                                                          (R "c0")
                                                      ]
                                                      (R "bndOpenCtx")
                                                  ]
                                                  (R "bndOpen")
                                              ]
                                              (R "bndSameBod") [] (R "c0")
                                          ]
                                          (R "bndBod")
                                          [ .ifI64 (R "zeta") (R "pairTrial")
                                              [ .ops
                                                  (readScopeCode (R "rc1") (R "rc1_sc") 176 ++
                                                   readScopeCode (R "rc2") (R "rc2_sc") 177 ++
                                                   [ .cmpi64 (R "rc1_cl") .eq (R "rc1_sc") (R "c1")
                                                   , .cmpi64 (R "rc2_cl") .eq (R "rc2_sc") (R "c1") ])
                                              , .ifI64 (R "bodyLeft") (R "rc1_cl")
                                                  [] (R "rc1")
                                                  [ .ops [ .callI64 (R "bodyLeft_i") "tlean_k_e_inst" [R "st", R "rc1", R "rb1", R "c0", R "termDepth"] ] ]
                                                  (R "bodyLeft_i")
                                              , .ifI64 (R "bodyRight") (R "rc2_cl")
                                                  [] (R "rc2")
                                                  [ .ops [ .callI64 (R "bodyRight_i") "tlean_k_e_inst" [R "st", R "rc2", R "rb2", R "c0", R "termDepth"] ] ]
                                                  (R "bodyRight_i")
                                              , .ops
                                                  [ .callI64 (R "bodyEq") "tlean_k_is_def_eq"
                                                      [R "st", R "bodyLeft", R "bodyRight", R "f1"] ] ]
                                              (R "bodyEq") [] (R "c0") ]
                                          (R "zeta")
                                      ]
                                      (R "bndFast")
                                  ]
                                  (R "fh_pj")
                              ]
                              (R "fh_ap")
                          ]
                          (R "fh_cst")
                      ]
                      (R "fh_srt")
                  ]
                  (R "fh_at")
                  [ .ifI64 (R "holdTrial") (R "memo_fixed") [] (R "c0")
                      [ .ops [ .callI64 (R "heldHit") "tlean_k_frozen" [R "st", R "e1", R "e2", R "f1"] ] ]
                      (R "heldHit") ]
                  (R "holdTrial")
              , .ops
                  [ .cmpi64 (R "fast_ok") .eq (R "fast_hit") (R "c1")
                  , .cmpi64 (R "litStream") .ugt (R "memo_limit") (R "c0")
                  , .cmpi64 (R "litLeft") .eq (R "rt1") (R "c8")
                  , .andi1 (R "litPair") (R "rteq") (R "litLeft")
                  , .andi1 (R "exactLit") (R "litPair") (R "litStream")
                  , .cmpi64 (R "apart") .eq (R "fast_hit") (R "c2")
                  , .selectI64 (R "directResult") (R "fast_ok") (R "c1") (R "c0")
                  , .ori1 (R "knownAnswer") (R "fast_ok") (R "apart")
                  , .ori1 (R "decided") (R "knownAnswer") (R "exactLit") ]
              , .ifI64 (R "r_fast") (R "decided")
                  [ .ifI64 (R "literal") (R "exactLit")
                      [ .ops [ .callI64 (R "compared") "tlean_k_literal_eq"
                          [R "st", R "rb1", R "rb2", R "rc1", R "rc2"] ] ]
                      (R "compared") [] (R "directResult") ]
                  (R "literal")
                  [ .ops
                      [ .constI64 (R "streamBudget") 2048
                      , .selectI64 (R "budget") (R "litStream") (R "streamBudget") (R "f128")
                      , .callI64 (R "w1") "tlean_k_conversion_head" [R "st", R "e1", R "budget"]
                      , .callI64 (R "w2") "tlean_k_conversion_head" [R "st", R "e2", R "budget"]
                      , .cmpi64 (R "wsame") .eq (R "w1") (R "w2")
                      ]
                  , .ifI64 (R "r_ws") (R "wsame")
                  []
                  (R "c1")
                  [ .ops
                      (stLoadArr (R "t1") OFF_E_TAG (R "w1") 10 ++
                       stLoadArr (R "a1") OFF_E_A (R "w1") 20 ++
                       stLoadArr (R "b1") OFF_E_B (R "w1") 30 ++
                       stLoadArr (R "c1f") OFF_E_C (R "w1") 40 ++
                       stLoadArr (R "t2") OFF_E_TAG (R "w2") 50 ++
                       stLoadArr (R "a2") OFF_E_A (R "w2") 60 ++
                       stLoadArr (R "b2") OFF_E_B (R "w2") 70 ++
                       stLoadArr (R "c2f") OFF_E_C (R "w2") 80 ++
                       [ .cmpi64 (R "teq") .eq (R "t1") (R "t2")
                       , .cmpi64 (R "w1_same") .eq (R "w1") (R "e1")
                       , .cmpi64 (R "w2_same") .eq (R "w2") (R "e2")
                       , .andi1 (R "w_unch") (R "w1_same") (R "w2_same")
                       , .cmpi64 (R "t1_is_lam") .eq (R "t1") (R "c4")
                       , .cmpi64 (R "t1_is_pi") .eq (R "t1") (R "c5")
                       , .ori1 (R "t1_is_bnd") (R "t1_is_lam") (R "t1_is_pi")
                       , .selectI64 (R "skip_i0") (R "w_unch") (R "c1") (R "c0")
                       , .selectI64 (R "skip_i") (R "t1_is_bnd") (R "c0") (R "skip_i0")
                       , .cmpi64 (R "not_skip") .eq (R "skip_i") (R "c0")
                       ])
                  , .ifI64 (R "r_str") (R "teq")
                      [ .ifI64 (R "r_str_in") (R "not_skip")
                          [ .ops
                          (lowerNatTag (R "t1") (R "c7") (R "is_nat") 16010 ++
                          [ .constI64 (R "fvarTag_deq") E_FVAR_TAG
                          , .cmpi64 (R "is_bv") .eq (R "t1") (R "c0")
                          , .cmpi64 (R "is_sort") .eq (R "t1") (R "c1")
                          , .cmpi64 (R "is_const") .eq (R "t1") (R "c2")
                          , .cmpi64 (R "is_app") .eq (R "t1") (R "c3")
                          , .cmpi64 (R "is_str") .eq (R "t1") (R "c8")
                          , .cmpi64 (R "is_proj") .eq (R "t1") (R "c9")
                          , .cmpi64 (R "is_fvar_deq") .eq (R "t1") (R "fvarTag_deq")
                          , .ori1 (R "is_lit") (R "is_nat") (R "is_str")
                          , .ori1 (R "is_atom0") (R "is_bv") (R "is_lit")
                          , .ori1 (R "is_atom") (R "is_atom0") (R "is_fvar_deq")
                          , .cmpi64 (R "aeq") .eq (R "a1") (R "a2")
                          , .cmpi64 (R "beq") .eq (R "b1") (R "b2")
                          ])
                      , .ifI64 (R "r_at") (R "is_atom")
                          [ .ops [ .selectI64 (R "rat") (R "aeq") (R "c1") (R "c0") ] ]
                          (R "rat")
                          [ .ifI64 (R "r_srt") (R "is_sort")
                              [ .ops [ .callI64 (R "ueq") "tlean_k_u_eq" [R "st", R "a1", R "a2"] ] ]
                              (R "ueq")
                              [ .ifI64 (R "r_cst") (R "is_const")
                                  [ .ifI64 (R "r_ca") (R "aeq")
                                      [ .whileI64 "cu" [R "b1", R "b2", R "c1"]
                                          [R "p1", R "p2", R "ok"]
                                          [ .cmpi64 (R "p1p") .ugt (R "p1") (R "c0")
                                          , .cmpi64 (R "p2p") .ugt (R "p2") (R "c0")
                                          , .cmpi64 (R "ok1") .eq (R "ok") (R "c1")
                                          , .andi1 (R "cgo1") (R "p1p") (R "p2p")
                                          , .andi1 (R "cgo") (R "cgo1") (R "ok1")
                                          ]
                                          (R "cgo")
                                          [R "bp1", R "bp2", R "bok"]
                                          (stLoadArr (R "u1v") OFF_P_VAL (R "bp1") 90 ++
                                           stLoadArr (R "u1n") OFF_P_NEXT (R "bp1") 100 ++
                                           stLoadArr (R "u2v") OFF_P_VAL (R "bp2") 110 ++
                                           stLoadArr (R "u2n") OFF_P_NEXT (R "bp2") 120 ++
                                           [ .callI64 (R "ue") "tlean_k_u_eq" [R "st", R "u1v", R "u2v"] ])
                                          [R "u1n", R "u2n", R "ue"]
                                      , .ops
                                          [ .cmpi64 (R "p1z") .eq (.proj "cu" 0) (R "c0")
                                          , .cmpi64 (R "p2z") .eq (.proj "cu" 1) (R "c0")
                                          , .cmpi64 (R "okf") .eq (.proj "cu" 2) (R "c1")
                                          , .andi1 (R "c12") (R "p1z") (R "p2z")
                                          , .andi1 (R "cok") (R "c12") (R "okf")
                                          , .selectI64 (R "rcst") (R "cok") (R "c1") (R "c0")
                                          ]
                                      ]
                                      (R "rcst")
                                      []
                                      (R "c0")
                                  ]
                                  (R "r_ca")
                                  [ .ifI64 (R "r_ap") (R "is_app")
                                      [ .ifI64 (R "order") (R "litStream")
                                          [ .ops
                                              [ .callI64 (R "recHead") "tlean_k_app_head" [R "st", R "a1"]
                                              , .callI64 (R "aligned") "tlean_k_major_first" [R "st", R "recHead", R "a1", R "a2"] ] ]
                                          (R "aligned") [] (R "c0")
                                      , .ops
                                          [ .cmpi64 (R "swap") .eq (R "order") (R "c1")
                                          , .selectI64 (R "firstL") (R "swap") (R "b1") (R "a1")
                                          , .selectI64 (R "firstR") (R "swap") (R "b2") (R "a2")
                                          , .selectI64 (R "nextL") (R "swap") (R "a1") (R "b1")
                                          , .selectI64 (R "nextR") (R "swap") (R "a2") (R "b2")
                                          , .callI64 (R "ef") "tlean_k_is_def_eq" [R "st", R "firstL", R "firstR", R "f1"]
                                          , .cmpi64 (R "ef1") .eq (R "ef") (R "c1")
                                          ]
                                      , .ifI64 (R "eap") (R "ef1")
                                          [ .ops [ .callI64 (R "ea") "tlean_k_is_def_eq" [R "st", R "nextL", R "nextR", R "f1"] ] ]
                                          (R "ea")
                                          []
                                          (R "c0")
                                      ]
                                      (R "eap")
                                      [ .ifI64 (R "r_binder") (R "t1_is_bnd")
                                          [ .ops
                                              [ .callI64 (R "ed") "tlean_k_is_def_eq" [R "st", R "a1", R "a2", R "f1"]
                                              , .cmpi64 (R "ed1") .eq (R "ed") (R "c1")
                                              ]
                                          , .ifI64 (R "r_binder2") (R "ed1")
                                              [ .ops [ .cmpi64 (R "deq_ctx0") .eq (R "d_depth") (R "c0") ]
                                              , .ifI64 (R "r_binder2_fv") (R "deq_ctx0")
                                                  [ .ops [ .callI64 (R "deq_res") "tlean_k_deq_binder_fv" [R "st", R "t1", R "a1", R "b1", R "b2", R "f1"] ] ]
                                                  (R "deq_res")
                                                  [ .ops
                                                      ([ .constI64 (R "ctxcap2") CTX_CAP ] ++
                                                       stLoadConst (R "clen2") K_CTX_LEN 170 ++
                                                       [ .cmpi64 (R "cok2") .ult (R "clen2") (R "ctxcap2") ])
                                                  , .ifI64 (R "r_binder3_ctx") (R "cok2")
                                                      [ .ops
                                                          (pushKernelBinder (R "clen2") (R "a1") 180 ++
                                                           [ .addi64 (R "clen2p") (R "clen2") (R "c1") ] ++
                                                           stStoreConst K_CTX_LEN (R "clen2p") 190 ++
                                                           [ .callI64 (R "ec_ctx") "tlean_k_is_def_eq" [R "st", R "b1", R "b2", R "f1"] ] ++
                                                           stStoreConst K_CTX_LEN (R "clen2") 200)
                                                      ]
                                                      (R "ec_ctx")
                                                      [ .ops (stLoadConst (R "dex_c20") K_DEQ_EXHAUST 17330 ++ [ .addi64 (R "dex_c21") (R "dex_c20") (R "c1") ] ++ stStoreConst K_DEQ_EXHAUST (R "dex_c21") 17335) ]
                                                      (R "c0")
                                                  ]
                                                  (R "r_binder3_ctx")
                                              ]
                                              (R "r_binder2_fv")
                                              []
                                              (R "c0")
                                          ]
                                          (R "r_binder2")
                                          [ .ifI64 (R "r_prj") (R "is_proj")
                                              [ .ops
                                                  [ .andi1 (R "ab_eq") (R "aeq") (R "beq")
                                                  ]
                                              , .ifI64 (R "r_prj2") (R "ab_eq")
                                                  [ .ops [ .callI64 (R "es") "tlean_k_is_def_eq" [R "st", R "c1f", R "c2f", R "f1"] ] ]
                                                  (R "es")
                                                  []
                                                  (R "c0")
                                              ]
                                              (R "r_prj2")
                                              []
                                              (R "c0")
                                          ]
                                          (R "r_prj")
                                      ]
                                      (R "r_binder")
                                  ]
                                  (R "r_ap")
                              ]
                              (R "r_cst")
                          ]
                          (R "r_srt")
                      ]
                      (R "r_at")
                          []
                          (R "c0")
                      ]
                      (R "r_str_in")
                      [ .ops
                          [ .cmpi64 (R "w1_lam") .eq (R "t1") (R "c4")
                          , .cmpi64 (R "w2_lam") .eq (R "t2") (R "c4")
                          , .ori1 (R "any_lam") (R "w1_lam") (R "w2_lam")
                          ]
                      , .ifI64 (R "r_eta") (R "any_lam")
                          [ .ops
                              [ .selectI64 (R "lam_dom") (R "w1_lam") (R "a1") (R "a2")
                              , .selectI64 (R "lam_bod") (R "w1_lam") (R "b1") (R "b2")
                              , .selectI64 (R "oth") (R "w1_lam") (R "w2") (R "w1")
                              , .cmpi64 (R "eta_ctx0") .eq (R "d_depth") (R "c0") ]
                          , .ifI64 (R "r_eta_fv") (R "eta_ctx0")
                              [ .ops
                                  [ .callI64 (R "fv_eta") "tlean_k_mint_fvar" [R "st", R "lam_dom", R "c0"]
                                  , .cmpi64 (R "fv_eta_ok") .ugt (R "fv_eta") (R "c0") ]
                              , .ifI64 (R "r_eta_fv2") (R "fv_eta_ok")
                                  [ .ops
                                      (readScopeCode (R "lam_bod") (R "eta_sc") 3100 ++
                                       [ .cmpi64 (R "eta_cl") .eq (R "eta_sc") (R "c1") ])
                                  , .ifI64 (R "eta_lb") (R "eta_cl")
                                      [] (R "lam_bod")
                                      [ .ops [ .callI64 (R "eta_lbi") "tlean_k_e_inst" [R "st", R "lam_bod", R "fv_eta", R "c0", R "termDepth"] ] ]
                                      (R "eta_lbi")
                                  , .ops
                                      ([ .callI64 (R "oth_app_fv") "tlean_k_rebuild" [R "st", R "c3", R "oth", R "fv_eta", R "c0"] ] ++
                                       stLoadConst (R "fd_eta") K_FVAR_DEPTH 3110 ++
                                       [ .addi64 (R "fd_eta_p") (R "fd_eta") (R "c1") ] ++
                                       stStoreConst K_FVAR_DEPTH (R "fd_eta_p") 3120 ++
                                       [ .callI64 (R "eta_eq_fv") "tlean_k_is_def_eq" [R "st", R "eta_lb", R "oth_app_fv", R "f1"] ] ++
                                       stStoreConst K_FVAR_DEPTH (R "fd_eta") 3130)
                                  ]
                                  (R "eta_eq_fv") [] (R "c0")
                              ]
                              (R "r_eta_fv2")
                              [ .ops
                                  ([ .constI64 (R "ctxcap3") CTX_CAP ] ++
                                   stLoadConst (R "clen3") K_CTX_LEN 210 ++
                                   [ .cmpi64 (R "cok3") .ult (R "clen3") (R "ctxcap3") ])
                              , .ifI64 (R "r_eta2") (R "cok3")
                                  [ .ops
                                      ([ .callI64 (R "oth_l") "tlean_k_e_lift" [R "st", R "oth", R "c0", R "c1", R "termDepth"]
                                       , .callI64 (R "bv0") "tlean_k_rebuild" [R "st", R "c0", R "c0", R "c0", R "c0"]
                                       , .callI64 (R "oth_app") "tlean_k_rebuild" [R "st", R "c3", R "oth_l", R "bv0", R "c0"]
                                       ] ++
                                       pushKernelBinder (R "clen3") (R "lam_dom") 220 ++
                                       [ .addi64 (R "clen3p") (R "clen3") (R "c1") ] ++
                                       stStoreConst K_CTX_LEN (R "clen3p") 230 ++
                                       [ .callI64 (R "eta_eq") "tlean_k_is_def_eq" [R "st", R "lam_bod", R "oth_app", R "f1"] ] ++
                                       stStoreConst K_CTX_LEN (R "clen3") 240)
                                  ]
                                  (R "eta_eq")
                                  [ .ops (stLoadConst (R "dex_c30") K_DEQ_EXHAUST 17340 ++ [ .addi64 (R "dex_c31") (R "dex_c30") (R "c1") ] ++ stStoreConst K_DEQ_EXHAUST (R "dex_c31") 17345) ]
                                  (R "c0")
                              ]
                              (R "r_eta2")
                          ]
                          (R "r_eta_fv")
                          [ .ops
                              [ .cmpi64 (R "w1_nat") .eq (R "t1") (R "c7")
                              , .cmpi64 (R "w2_nat") .eq (R "t2") (R "c7")
                              , .ori1 (R "any_nat") (R "w1_nat") (R "w2_nat")
                              ]
                          , .ifI64 (R "r_nat_eq") (R "any_nat")
                              [ .ops
                                  ([ .selectI64 (R "nat_v") (R "w1_nat") (R "a1") (R "a2")
                                   , .selectI64 (R "otherTag") (R "w1_nat") (R "t2") (R "t1")
                                   , .selectI64 (R "otherA") (R "w1_nat") (R "a2") (R "a1")
                                   , .selectI64 (R "otherB") (R "w1_nat") (R "b2") (R "b1")
                                   , .selectI64 (R "otherTerm") (R "w1_nat") (R "w2") (R "w1")
                                   , .cmpi64 (R "applied") .eq (R "otherTag") (R "c3")
                                   , .selectI64 (R "numberHead") (R "applied") (R "otherA") (R "otherTerm")
                                   ] ++
                                   stLoadConst (R "nzc") K_NAT_ZERO_CID 500 ++
                                   stLoadConst (R "nsc") K_NAT_SUCC_CID 520 ++
                                   stLoadArr (R "numberHeadTag") OFF_E_TAG (R "numberHead") 9200 ++
                                   stLoadArr (R "numberId") OFF_E_A (R "numberHead") 9210 ++
                                   stLoadArr (R "numberUs") OFF_E_B (R "numberHead") 9220 ++
                                   lowerLiteralConstructor ++
                                   [ .cmpi64 (R "comparePred") .eq (R "numCode") (R "c2") ])
                              , .ifI64 (R "r_nvz") (R "comparePred")
                                  [ .ops
                                      [ .subi64 (R "predValue") (R "nat_v") (R "c1")
                                      , .callI64 (R "predNode") "tlean_k_rebuild"
                                          [R "st", R "c7", R "predValue", R "c0", R "c0"]
                                      , .callI64 (R "predOK") "tlean_k_is_def_eq"
                                          [R "st", R "predNode", R "otherB", R "f1"] ] ]
                                  (R "predOK") [] (R "numCode")
                              ]
                              (R "r_nvz")
                              []
                              (R "c0")
                          ]
                          (R "r_nat_eq")
                      ]
                      (R "r_eta")
                  , .ops [ .cmpi64 (R "r_str_ok") .eq (R "r_str") (R "c1") ]
                  , .ifI64 (R "r_pi_chk") (R "r_str_ok")
                      []
                      (R "c1")
                      [ .ops [ .callI64 (R "r_pi_call") "tlean_k_is_proof_eq" [R "st", R "w1", R "w2", R "f1"] ] ]
                      (R "r_pi_call")
                  , .ops [ .cmpi64 (R "r_pi_ok") .eq (R "r_pi_chk") (R "c1") ]
                  , .ifI64 (R "r_seta_chk") (R "r_pi_ok")
                      []
                      (R "c1")
                      [ .ops [ .callI64 (R "se1") "tlean_k_try_struct_eta" [R "st", R "w1", R "w2", R "f1"]
                             , .cmpi64 (R "se1_ok") .eq (R "se1") (R "c1")
                             ]
                      , .ifI64 (R "r_se") (R "se1_ok")
                          []
                          (R "c1")
                          [ .ops [ .callI64 (R "se2") "tlean_k_try_struct_eta" [R "st", R "w2", R "w1", R "f1"] ] ]
                          (R "se2")
                      ]
                      (R "r_se")
                  , .ops [ .cmpi64 (R "done_eta") .eq (R "r_seta_chk") (R "c1") ]
                  , .ifI64 (R "eta_result") (R "done_eta") [] (R "c1")
                      [ .ifI64 (R "eta_stream_result") (R "litStream")
                          [ .ops [ .callI64 (R "missing_eta") "tlean_k_missing_eta"
                              [R "st", R "w1", R "w2", R "f1"] ] ]
                          (R "missing_eta") [] (R "c0") ]
                      (R "eta_stream_result")
                  ]
                  (R "eta_result")
              ]
              (R "r_ws")
              , .ifI64 (R "clamped_max") (R "d_has_ctx")
                  [ .ops
                      (stLoadConst (R "cur_max_r") K_CTX_MAX_READ 17385 ++
                       [ .cmpi64 (R "cm_gt_d") .ugt (R "cur_max_r") (R "d_depth")
                       , .selectI64 (R "cm_cl") (R "cm_gt_d") (R "d_depth") (R "cur_max_r")
                       , .cmpi64 (R "cm_gt_p") .ugt (R "cm_cl") (R "prev_max_r")
                       , .selectI64 (R "merged_max") (R "cm_gt_p") (R "cm_cl") (R "prev_max_r")
                       ] ++
                       stStoreConst K_CTX_MAX_READ (R "merged_max") 17390) ]
                  (R "cm_cl") [] (R "c0")
              , .ops
                  (stLoadConst (R "dk_err2") K_ERR 670 ++
                   stLoadConst (R "dex_end") K_DEQ_EXHAUST 17350 ++
                   stLoadConst (R "wht_end") K_WH_TRIPS 17355 ++
                   [ .selectI64 (R "eff_max") (R "d_closed") (R "c0") (R "clamped_max")
                   , .cmpi64 (R "eff_is0") .eq (R "eff_max") (R "c0")
                   , .cmpi64 (R "eff_cap") .ult (R "eff_max") (R "d_ctxCapP1") ])
              , .ifI64 (R "store_stamp") (R "eff_is0")
                  [] (R "c0")
                  [ .ops
                      ([ .subi64 (R "eff_m1") (R "eff_max") (R "c1")
                       , .selectI64 (R "eff_idx") (R "eff_cap") (R "eff_m1") (R "c0") ] ++
                       stLoadArr (R "eff_st0") OFF_CTX_STAMP (R "eff_idx") 17395 ++
                       [ .cmpi64 (R "est_ep") .ugt (R "eff_st0") (R "d_ctx_ep")
                       , .cmpi64 (R "est_pos") .ugt (R "eff_st0") (R "c0")
                       , .cmpi64 (R "est_lt") .ult (R "eff_st0") (R "d_radix")
                       , .andi1 (R "est_a") (R "est_ep") (R "est_pos")
                       , .andi1 (R "est_b") (R "est_a") (R "est_lt")
                       , .andi1 (R "est_c") (R "est_b") (R "eff_cap")
                       , .selectI64 (R "est_out") (R "est_c") (R "eff_st0") (R "c0") ]) ]
                  (R "est_out")
              , .ops
                  [ .cmpi64 (R "st_pos_nz") .ugt (R "store_stamp") (R "c0")
                  , .ori1 (R "store_st_ok") (R "eff_is0") (R "st_pos_nz")
                  , .addi64 (R "d_clen_st") (R "d_high") (R "store_stamp")
                   , .cmpi64 (R "dke2_z") .eq (R "dk_err2") (R "c0")
                   , .cmpi64 (R "rf_1") .eq (R "r_fast") (R "c1")
                   , .cmpi64 (R "f_ge8") .ugt (R "fuel") (R "c7")
                   , .selectI64 (R "not_trial_i") (R "limitTrial") (R "c0") (R "c1")
                   , .cmpi64 (R "not_trial_cap") .eq (R "not_trial_i") (R "c1")
                   , .cmpi64 (R "dex_eq") .eq (R "dex_end") (R "dex_start")
                   , .cmpi64 (R "wht_eq") .eq (R "wht_end") (R "wht_start")
                   , .andi1 (R "no_ex0") (R "dex_eq") (R "wht_eq")
                   , .andi1 (R "no_exhaust") (R "no_ex0") (R "not_trial_cap")
                   , .ori1 (R "dFailFuel0") (R "f_ge8") (R "no_exhaust")
                   , .andi1 (R "dFailFuelOk") (R "dFailFuel0") (R "dSmall")
                   , .andi1 (R "dFailureFits") (R "dFailFuelOk") (R "not_trial_cap")
                   , .ori1 (R "d_st_ok") (R "rf_1") (R "dFailureFits")
                   , .andi1 (R "d_wr1") (R "d_c0") (R "dke2_z")
                   , .andi1 (R "d_wr2") (R "d_wr1") (R "d_st_ok")
                   , .andi1 (R "d_wr") (R "d_wr2") (R "store_st_ok")
                   ]
              , .ifI64 (R "r_dwr") (R "d_wr")
                  [ .ops
                      (stLoadConst (R "d_cm") K_COMMITTED_MARK 675 ++
                       [ .selectI64 (R "failStoreVal") (R "no_exhaust") (R "d_defFail") (R "failedAt")
                       , .selectI64 (R "dw_lo") (R "rf_1") (R "c1") (R "failStoreVal")
                       , .shli64 (R "dw_mhi") (R "eff_max") (R "d_sh32")
                       , .shli64 (R "dw_dhi") (R "d_depth") (R "d_sh46")
                       , .ori64 (R "dw_meta0") (R "dw_mhi") (R "dw_dhi")
                       , .xori64 (R "d_tie") (R "e1") (R "e2")
                       , .cmpi64 (R "d_e1_lt") .ult (R "e1") (R "d_cm")
                       , .cmpi64 (R "d_e2_lt") .ult (R "e2") (R "d_cm")
                       , .andi1 (R "d_e12_lt") (R "d_e1_lt") (R "d_e2_lt")
                       , .constI64 (R "d_fv_m") E_HAS_FVAR_FLAG
                       , .ori64 (R "d_w0_or") (R "q_w01") (R "q_w02")
                       , .andi64 (R "d_fv_bits") (R "d_w0_or") (R "d_fv_m")
                       , .cmpi64 (R "d_nfv") .eq (R "d_fv_bits") (R "c0")
                       , .andi1 (R "d_perm0") (R "d_closed") (R "d_e12_lt")
                       , .andi1 (R "d_perm") (R "d_perm0") (R "d_nfv")
                       , .selectI64 (R "dw_meta") (R "d_perm") (R "c0") (R "dw_meta0")
                       , .ori64 (R "dw_v") (R "dw_meta") (R "dw_lo")
                       , .selectI64 (R "d_st_clen") (R "d_perm") (R "d_radix") (R "d_clen_st") ] ++
                       stRowPtr (R "deq_p0_st") OFF_DEQ_E1 (R "drow0") 1664 ++
                       [ .addi64 (R "drow1") (R "drow0") (R "dRowWords")
                       , .gepI64 (R "deq_p1_st") (R "deq_p0_st") (R "dRowWords") ] ++
                       stLoadRowWord (R "dccl_0s") (R "deq_p0_st") 2 1665 ++
                       stLoadRowWord (R "dcrs_0s") (R "deq_p0_st") 3 1666 ++
                       stLoadRowWord (R "dccl_1s") (R "deq_p1_st") 2 1667 ++
                       stLoadRowWord (R "dcrs_1s") (R "deq_p1_st") 3 1668 ++
                       twoWayRowSelect (R "d_clen_st") (R "d_radix") (R "dccl_0s") (R "dcrs_0s") (R "dccl_1s") (R "dcrs_1s")
                         (R "drow0") (R "drow1") (R "d_tie") (R "dstoreRow") 1670 ++
                       stRowPtr (R "deq_ps") OFF_DEQ_E1 (R "dstoreRow") 680 ++
                       stStoreRowWord (R "deq_ps") 0 (R "d_lo") 681 ++
                       stStoreRowWord (R "deq_ps") 1 (R "d_hi") 682 ++
                       stStoreRowWord (R "deq_ps") 2 (R "d_st_clen") 683 ++
                       stStoreRowWord (R "deq_ps") 3 (R "dw_v") 684)
                  ]
                  (R "r_fast")
                  []
                  (R "r_fast")
              ]
              (R "r_dwr")
          ]
          (R "r_dhit")
              ]
              (R "r_root_hit")
              ]
              (R "r_qfast")
          ]
          (R "r_nf")
      ]
    retVal := R "res"
  }

/-- Check the full generation and require a live type ID. The low word
    stores an expression slot. Untagged marks used during retention have
    generation zero, which never recurs after a release.
    Wave 9-A: fuses `OFF_E_AOS[e].word0` into a single load (`memo_word0`) and
    deduplicates `rootScope` / `exprInCap` checks. -/
def readTypeMemo : List MLIROp :=
  stLoadConst (R "m_ctx") K_CTX_LEN 2 ++
  stLoadConst (R "m_ntc") K_NO_TY_CACHE 470 ++
  stLoadConst (R "savedEpoch") K_TYPE_EPOCH 1250 ++
  stLoadConst (R "typeLimit") K_ENEXT 1260 ++
  stLoadConst (R "typeStream") K_EXPORT_MASK 8300 ++
  readBinderStamp (R "m_ctx") (R "currentBinder") (R "ctxUsable") 8310 ++
  [ .constI64 (R "radix") typeMemoBase
  , .constI64 (R "scopeOne") 1
  , .constI64 (R "scShift_tm") E_SCOPE_SHIFT
  , .constI64 (R "fvMask_tm") E_HAS_FVAR_FLAG
  , .cmpi64 (R "plainStream") .ugt (R "typeStream") (R "c0")
  , .cmpi64 (R "m_c0") .eq (R "m_ctx") (R "c0")
  , .cmpi64 (R "pastRoot") .ugt (R "currentBinder") (R "savedEpoch")
  , .cmpi64 (R "exprInCap") .ult (R "e") (R "ecap")
  , .selectI64 (R "safeExpr") (R "exprInCap") (R "e") (R "c0") ] ++
  stLoadExprWord (R "memo_word0") 0 (R "safeExpr") 8340 ++
  [ .shrui64 (R "scopeAtExpr") (R "memo_word0") (R "scShift_tm")
  , .andi64 (R "hasFvBits") (R "memo_word0") (R "fvMask_tm")
  , .cmpi64 (R "closedTerm") .eq (R "scopeAtExpr") (R "scopeOne")
  , .cmpi64 (R "noFvAtExpr") .eq (R "hasFvBits") (R "c0")
  , .ori1 (R "sharedStamp") (R "closedTerm") (R "m_c0")
  , .selectI64 (R "epoch") (R "sharedStamp") (R "savedEpoch") (R "currentBinder")
  , .cmpi64 (R "active") .ult (R "epoch") (R "radix")
  , .cmpi64 (R "m_ntc0") .eq (R "m_ntc") (R "c0")
  , .cmpi64 (R "m_live") .ult (R "e") (R "typeLimit")
  , .andi1 (R "freshBinder") (R "pastRoot") (R "ctxUsable")
  , .ori1 (R "memoScope") (R "m_c0") (R "freshBinder")
  , .andi1 (R "localOk") (R "memoScope") (R "m_ntc0")
  , .andi1 (R "withinArena") (R "exprInCap") (R "m_live")
  , .andi1 (R "can_memo0") (R "localOk") (R "withinArena")
  , .andi1 (R "can_memo") (R "can_memo0") (R "active")
  , .selectI64 (R "me_safe") (R "can_memo") (R "e") (R "c0") ] ++
  stLoadArr (R "m_word") OFF_E_TY_CACHE (R "me_safe") 5 ++
  [ .constI64 (R "shift32") 32
  , .constI64 (R "mask32") (typeMemoBase - 1)
  , .shrui64 (R "stamp") (R "m_word") (R "shift32")
  , .andi64 (R "m_val") (R "m_word") (R "mask32")
  , .cmpi64 (R "ep_match") .eq (R "stamp") (R "epoch")
  , .cmpi64 (R "ep_perm") .eq (R "stamp") (R "c1")
  , .andi1 (R "ep_perm_s") (R "ep_perm") (R "sharedStamp")
  , .andi1 (R "ep_perm_ok") (R "ep_perm_s") (R "noFvAtExpr")
  , .ori1 (R "freshMemo") (R "ep_match") (R "ep_perm_ok")
  , .cmpi64 (R "m_nz") .ugt (R "m_val") (R "c0")
  , .cmpi64 (R "m_valid") .ult (R "m_val") (R "typeLimit")
  , .andi1 (R "liveMemo") (R "m_nz") (R "m_valid")
  , .andi1 (R "currentMemo") (R "freshMemo") (R "liveMemo")
  , .andi1 (R "memo_hit") (R "can_memo") (R "currentMemo") ]

def storeTypeMemo : List MLIROp :=
  [ .mulI64 (R "highWord") (R "store_epoch") (R "radix")
  , .addi64 (R "packedType") (R "highWord") (R "r_bv") ] ++
  stStoreArr OFF_E_TY_CACHE (R "e") (R "packedType") 460

/-- Expire the whole type table after releasing or moving expression slots.
    Saturation keeps it disabled. It must never wrap back to generation zero. -/
def advanceTypeMemo : List MLIROp :=
  stLoadConst (R "typeEpoch") K_TYPE_EPOCH 1270 ++
  stLoadConst (R "binderHigh") K_BINDER_NEXT 1272 ++
  [ .constI64 (R "typeRadix") typeMemoBase
  , .constI64 (R "typeStep") 1
  , .cmpi64 (R "useBinderHigh") .ugt (R "binderHigh") (R "typeEpoch")
  , .selectI64 (R "baseEpoch") (R "useBinderHigh") (R "binderHigh") (R "typeEpoch")
  , .cmpi64 (R "increment") .ult (R "baseEpoch") (R "typeRadix")
  , .addi64 (R "epochNext") (R "baseEpoch") (R "typeStep")
  , .selectI64 (R "nextTypeEpoch") (R "increment") (R "epochNext") (R "typeRadix")
  , .cmpi64 (R "incBinder") .ult (R "nextTypeEpoch") (R "typeRadix")
  , .addi64 (R "binderNext") (R "nextTypeEpoch") (R "typeStep")
  , .selectI64 (R "nextBinderHigh") (R "incBinder") (R "binderNext") (R "typeRadix") ] ++
  stStoreConst K_TYPE_EPOCH (R "nextTypeEpoch") 1280 ++
  stStoreConst K_BINDER_NEXT (R "nextBinderHigh") 1284 ++
  stStoreConst K_CTX_EPOCH (R "nextBinderHigh") 1288

/-- Both the annotation and value have passed the usual let checks.
    Try a fresh scope for a long chain or inside a trial. Always pop
    the binder, including on failure. A clean miss gets one ordinary
    zeta check with trials disabled throughout that subtree. -/
private def checkedLetBody : List MLIRStmt :=
  [ .ops (stLoadConst (R "letEager") K_LET_EAGER 17140 ++
      stLoadConst (R "outerTrial") K_LET_TRIAL 17180 ++
      stLoadConst (R "letProofFlag") K_LET_PROOF 17250 ++
      [ .cmpi64 (R "letProof") .eq (R "letProofFlag") (R "c1")
      , .constI64 (R "letLong") (letChainMin true)
      , .constI64 (R "letShort") (letChainMin false)
      , .selectI64 (R "letRequired") (R "letProof") (R "letLong") (R "letShort") ])
  , .whileI64 "letScan" [R "c", R "c1"]
      [R "letScanBody", R "letSeen"]
      (stLoadArr (R "letNextTag") OFF_E_TAG (R "letScanBody") 17230 ++
       [ .cmpi64 (R "letMore") .ult (R "letSeen") (R "letRequired")
       , .cmpi64 (R "letBinding") .eq (R "letNextTag") (R "c6")
       , .andi1 (R "letContinue") (R "letMore") (R "letBinding") ])
      (R "letContinue") [R "letNode", R "letCount"]
      (stLoadArr (R "letTail") OFF_E_C (R "letNode") 17240 ++
       [ .addi64 (R "letLength") (R "letCount") (R "c1") ])
      [R "letTail", R "letLength"]
  , .ops ([ .constI64 (R "letCap") CTX_CAP
      , .cmpi64 (R "letSlotOk") .ult (R "m_ctx") (R "letCap")
      , .cmpi64 (R "letDefault") .eq (R "letEager") (R "c0")
      , .andi1 (R "letMode") (R "plainStream") (R "letDefault")
      , .cmpi64 (R "letAnother") .eq (.proj "letScan" 1) (R "letRequired")
      , .cmpi64 (R "letInside") .eq (R "outerTrial") (R "c1")
      , .ori1 (R "letChain") (R "letInside") (R "letAnother")
      , .andi1 (R "letRoom") (R "letMode") (R "letSlotOk")
      , .andi1 (R "letTrial") (R "letRoom") (R "letChain")
      , .selectI64 (R "letLocked") (R "letTrial") (R "c1") (R "letEager") ])
  , .ifI64 (R "underLet") (R "letTrial")
      [ .ops (stStoreConst K_LET_TRIAL (R "c1") 17190 ++
          pushKernelBinder (R "m_ctx") (R "a") 17100 ++
          [ .addi64 (R "letDepth") (R "m_ctx") (R "c1") ] ++
          stStoreConst K_CTX_LEN (R "letDepth") 17110 ++
          [ .callI64 (R "generalLet") "tlean_k_infer_type" [R "st", R "c", R "f1"] ] ++
          stStoreConst K_CTX_LEN (R "m_ctx") 17120 ++
          stStoreConst K_LET_TRIAL (R "outerTrial") 17200) ]
      (R "generalLet") [] (R "c0")
  , .ops (stLoadConst (R "failedLet") K_ERR 17150 ++
      [ .cmpi64 (R "cleanLet") .eq (R "failedLet") (R "c0")
      , .cmpi64 (R "gotLet") .ugt (R "underLet") (R "c0") ])
  , .ifI64 (R "ret_let") (R "cleanLet")
      [ .ifI64 (R "chosenLet") (R "gotLet")
          [ .ops [ .callI64 (R "specifiedLet") "tlean_k_e_inst"
                     [R "st", R "underLet", R "b", R "c0", R "termDepth"] ] ]
          (R "specifiedLet")
          [ .ops (stStoreConst K_LET_EAGER (R "letLocked") 17160 ++
              [ .callI64 (R "zbod") "tlean_k_e_inst" [R "st", R "c", R "b", R "c0", R "termDepth"]
              , .callI64 (R "eagerLet") "tlean_k_infer_type" [R "st", R "zbod", R "f1"] ] ++
              stStoreConst K_LET_EAGER (R "letEager") 17170) ]
          (R "eagerLet") ]
      (R "chosenLet") [] (R "c0") ]

/-- Skip `tlean_k_whnf` when `eReg` already has WHNF tag `tagVal` (e.g. `Sort` = 1, `Pi` = 5). -/
private def whnfIfNotTag (eReg : Reg) (tagVal : Nat) (fuelReg outReg : Reg) (tid : Nat) : List MLIRStmt :=
  let r (i : Nat) := Reg.tmp (tid + i)
  [ .ops
      ([ .constI64 (r 0) 0
       , .constI64 (r 1) E_CAP
       , .constI64 (r 2) tagVal
       , .cmpi64 (r 3) .ugt eReg (r 0)
       , .cmpi64 (r 4) .ult eReg (r 1)
       , .andi1 (r 5) (r 3) (r 4)
       , .selectI64 (r 6) (r 5) eReg (r 0) ] ++
       stLoadArr (r 7) OFF_E_TAG (r 6) (tid + 10) ++
       [ .cmpi64 (r 8) .eq (r 7) (r 2)
       , .andi1 (r 9) (r 5) (r 8) ])
  , .ifI64 outReg (r 9)
      [] eReg
      [ .ops [ .callI64 (r 15) "tlean_k_whnf" [R "st", eReg, fuelReg] ] ]
      (r 15)
  ]

/-- FVar-mode `Lam` type inference with O(1) non-dependent fast-path and
    single-pass telescope opening/abstraction via `e_many_work` + `abstract_many`. -/
private def lowerInferLamFv (inferFn : String) (checkDom : Bool) : List MLIRStmt :=
  [ .ops
      (readScopeCode (R "b") (R "lb_sc") 160 ++
       [ .cmpi64 (R "lb_cl") .eq (R "lb_sc") (R "c1") ])
  , .ifI64 (R "ret_lam_fv") (R "lb_cl")
      (if checkDom then
        [ .ops [ .callI64 (R "tdom") inferFn [R "st", R "a", R "f1"] ] ] ++
        whnfIfNotTag (R "tdom") 1 (R "f128_k") (R "tdomw") 19000 ++
        [ .ops
            (stLoadArr (R "tdtg") OFF_E_TAG (R "tdomw") 140 ++
             [ .cmpi64 (R "td_srt") .eq (R "tdtg") (R "c1")
             , .cmpi64 (R "td_nz") .ugt (R "tdom") (R "c0")
             , .andi1 (R "lok") (R "td_srt") (R "td_nz")
             ])
        , .ifI64 (R "r_lam_cl") (R "lok")
            [ .ops
                [ .callI64 (R "tbod") inferFn [R "st", R "b", R "f1"]
                , .cmpi64 (R "tb_ok") .ugt (R "tbod") (R "c0") ]
            , .ifI64 (R "r_lam_cl2") (R "tb_ok")
                [ .ops [ .callI64 (R "ret_lam_cl") "tlean_k_rebuild" [R "st", R "c5", R "a", R "tbod", R "c"] ] ]
                (R "ret_lam_cl") [] (R "c0")
            ]
            (R "r_lam_cl2") [] (R "c0")
        ]
      else
        [ .ops
            [ .callI64 (R "tbod") inferFn [R "st", R "b", R "f1"]
            , .cmpi64 (R "tb_ok") .ugt (R "tbod") (R "c0") ]
        , .ifI64 (R "r_lam_cl2") (R "tb_ok")
            [ .ops [ .callI64 (R "ret_lam_cl") "tlean_k_rebuild" [R "st", R "c5", R "a", R "tbod", R "c"] ] ]
            (R "ret_lam_cl") [] (R "c0")
        ])
      (if checkDom then R "r_lam_cl" else R "r_lam_cl2")
      [ .ops
          (stLoadConst (R "lt_sp0") K_SPINE_SP 1600 ++
           stLoadConst (R "lt_fd0") K_FVAR_DEPTH 1610 ++
           [ .constI64 (R "lt_wcap") WORK_CAP ])
      , .whileStmts "lam_tel" [R "e", R "c0", R "c1", R "fuel"]
          [R "lt_cur", R "lt_cnt", R "lt_ok", R "lt_f"]
          ([ .cmpi64 (R "lt_ok1") .eq (R "lt_ok") (R "c1")
           , .cmpi64 (R "lt_f1") .ugt (R "lt_f") (R "c1")
           , .cmpi64 (R "lt_pos") .ugt (R "lt_cur") (R "c0")
           , .cmpi64 (R "lt_inb") .ult (R "lt_cur") (R "ecap")
           , .andi1 (R "lt_a0") (R "lt_ok1") (R "lt_f1")
           , .andi1 (R "lt_a1") (R "lt_pos") (R "lt_inb")
           , .andi1 (R "lt_a2") (R "lt_a0") (R "lt_a1")
           , .selectI64 (R "lt_slot") (R "lt_a1") (R "lt_cur") (R "c0") ] ++
           stLoadArr (R "lt_tg") OFF_E_TAG (R "lt_slot") 1620 ++
           [ .cmpi64 (R "lt_islam") .eq (R "lt_tg") (R "c4")
           , .addi64 (R "lt_cnt1") (R "lt_cnt") (R "c1")
           , .constI64 (R "lt_c2") 2
           , .mulI64 (R "lt_wneed") (R "lt_cnt1") (R "lt_c2")
           , .addi64 (R "lt_spneed") (R "lt_sp0") (R "lt_wneed")
           , .cmpi64 (R "lt_sproom") .ult (R "lt_spneed") (R "lt_wcap")
           , .cmpi64 (R "lt_wroom") .ult (R "lt_cnt") (R "lt_wcap")
           , .andi1 (R "lt_r0") (R "lt_sproom") (R "lt_wroom")
           , .andi1 (R "lt_r1") (R "lt_islam") (R "lt_r0")
           , .andi1 (R "lt_go") (R "lt_a2") (R "lt_r1") ])
          (R "lt_go")
          [R "blt_cur", R "blt_cnt", R "blt_ok", R "blt_f"]
          ([ .ops
              (stLoadArr (R "blt_a") OFF_E_A (R "blt_cur") 1630 ++
               stLoadArr (R "blt_b") OFF_E_B (R "blt_cur") 1640 ++
               readScopeCode (R "blt_a") (R "blt_asc") 1650 ++
               [ .subi64 (R "blt_f1") (R "blt_f") (R "c1")
               , .cmpi64 (R "blt_z") .eq (R "blt_cnt") (R "c0")
               , .cmpi64 (R "blt_acl") .eq (R "blt_asc") (R "c1")
               , .ori1 (R "blt_askip") (R "blt_z") (R "blt_acl") ])
          , .ifI64 (R "blt_a_open") (R "blt_askip")
              [] (R "blt_a")
              [ .ops
                  [ .cmpi64 (R "blt_a10") .eq (R "blt_cnt") (R "c1")
                  , .cmpi64 (R "blt_asc2") .eq (R "blt_asc") (R "c2")
                  , .ori1 (R "blt_a1") (R "blt_a10") (R "blt_asc2") ]
              , .ifI64 (R "blt_ao_sel") (R "blt_a1")
                  [ .ops
                      ([ .subi64 (R "lca_lm1") (R "blt_cnt") (R "c1")
                       , .constI64 (R "lca_c2") 2
                       , .mulI64 (R "lca_off") (R "lca_lm1") (R "lca_c2")
                       , .addi64 (R "lca_sl") (R "lt_sp0") (R "lca_off") ] ++
                       stLoadArr (R "lca_lfv") OFF_WORK_D (R "lca_sl") 1665 ++
                       [ .callI64 (R "blt_ao1") "tlean_k_e_inst" [R "st", R "blt_a", R "lca_lfv", R "c0", R "termDepth"] ]) ]
                  (R "blt_ao1")
                  [ .whileI64 "lam_cp_a" [R "c0"]
                      [R "lcai"]
                      [ .cmpi64 (R "lcai_lt") .ult (R "lcai") (R "blt_cnt") ]
                      (R "lcai_lt")
                      [R "blcai"]
                      ([ .constI64 (R "lc_c2") 2
                       , .mulI64 (R "lc_off") (R "blcai") (R "lc_c2")
                       , .addi64 (R "lc_src") (R "lt_sp0") (R "lc_off") ] ++
                       stLoadArr (R "lc_fv") OFF_WORK_D (R "lc_src") 1660 ++
                       stStoreArr OFF_WORK_A (R "blcai") (R "lc_fv") 1670 ++
                       [ .addi64 (R "blcai1") (R "blcai") (R "c1") ])
                      [R "blcai1"]
                  , .ops [ .callI64 (R "blt_ao") "tlean_k_e_many_work" [R "st", R "blt_a", R "blt_cnt", R "c0", R "termDepth", R "c0"] ]
                  ]
                  (R "blt_ao")
              ]
              (R "blt_ao_sel")
          ] ++
          (if checkDom then
            [ .ops [ .callI64 (R "blt_tdom") inferFn [R "st", R "blt_a_open", R "blt_f1"] ] ] ++
            whnfIfNotTag (R "blt_tdom") 1 (R "f128_k") (R "blt_tdomw") 19030 ++
            [ .ops
                (stLoadArr (R "blt_tdtg") OFF_E_TAG (R "blt_tdomw") 1680 ++
                 [ .cmpi64 (R "blt_td_srt") .eq (R "blt_tdtg") (R "c1")
                 , .cmpi64 (R "blt_td_nz") .ugt (R "blt_tdom") (R "c0")
                 , .andi1 (R "blt_dok") (R "blt_td_srt") (R "blt_td_nz") ]) ]
          else
            [ .ops [ .cmpi64 (R "blt_dok") .ugt (R "blt_a_open") (R "c0") ] ]) ++
          [ .ifI64 (R "blt_step_ok") (R "blt_dok")
              [ .ops
                  [ .callI64 (R "blt_fv") "tlean_k_mint_fvar" [R "st", R "blt_a_open", R "c0"]
                  , .cmpi64 (R "blt_fv_ok") .ugt (R "blt_fv") (R "c0") ]
              , .ifI64 (R "blt_fv_res") (R "blt_fv_ok")
                  [ .ops
                      ([ .constI64 (R "blt_c2") 2
                       , .mulI64 (R "blt_doff") (R "blt_cnt") (R "blt_c2")
                       , .addi64 (R "blt_d0") (R "lt_sp0") (R "blt_doff")
                       , .addi64 (R "blt_d1") (R "blt_d0") (R "c1")
                       , .addi64 (R "blt_cnt1") (R "blt_cnt") (R "c1")
                       , .addi64 (R "blt_sp1") (R "blt_d1") (R "c1")
                       , .addi64 (R "blt_fd1") (R "lt_fd0") (R "blt_cnt1") ] ++
                       stStoreArr OFF_WORK_D (R "blt_d0") (R "blt_fv") 1690 ++
                       stStoreArr OFF_WORK_D (R "blt_d1") (R "blt_cur") 1700 ++
                       stStoreConst K_SPINE_SP (R "blt_sp1") 1710 ++
                       stStoreConst K_FVAR_DEPTH (R "blt_fd1") 1720) ]
                  (R "c1") [] (R "c0")
              ]
              (R "blt_fv_res") [] (R "c0")
          , .ops
              [ .cmpi64 (R "blt_cont") .eq (R "blt_step_ok") (R "c1")
              , .selectI64 (R "nlt_cur") (R "blt_cont") (R "blt_b") (R "blt_cur")
              , .addi64 (R "blt_cnt_p1") (R "blt_cnt") (R "c1")
              , .selectI64 (R "nlt_cnt") (R "blt_cont") (R "blt_cnt_p1") (R "blt_cnt") ]
          ])
          [R "nlt_cur", R "nlt_cnt", R "blt_step_ok", R "blt_f1"]
      , .ops
          [ .cmpi64 (R "lt_tok1") .eq (.proj "lam_tel" 2) (R "c1")
          , .cmpi64 (R "lt_has") .ugt (.proj "lam_tel" 1) (R "c0")
          , .andi1 (R "lt_good") (R "lt_tok1") (R "lt_has") ]
      , .ifI64 (R "lt_ret") (R "lt_good")
          [ .ops
              (readScopeCode (.proj "lam_tel" 0) (R "lt_isc") 1730 ++
               [ .cmpi64 (R "lt_icl") .eq (R "lt_isc") (R "c1") ])
          , .ifI64 (R "lt_inner_open") (R "lt_icl")
              [] (.proj "lam_tel" 0)
              [ .ops
                  [ .cmpi64 (R "lt_one0") .eq (.proj "lam_tel" 1) (R "c1")
                  , .cmpi64 (R "lt_isc2") .eq (R "lt_isc") (R "c2")
                  , .ori1 (R "lt_one") (R "lt_one0") (R "lt_isc2") ]
              , .ifI64 (R "lt_open_sel") (R "lt_one")
                  [ .ops
                      ([ .subi64 (R "lt_lm1") (.proj "lam_tel" 1) (R "c1")
                       , .constI64 (R "lt_lc2") 2
                       , .mulI64 (R "lt_loff") (R "lt_lm1") (R "lt_lc2")
                       , .addi64 (R "lt_lsl") (R "lt_sp0") (R "lt_loff") ] ++
                       stLoadArr (R "lt_fv0") OFF_WORK_D (R "lt_lsl") 1740 ++
                       [ .callI64 (R "lt_o1") "tlean_k_e_inst" [R "st", .proj "lam_tel" 0, R "lt_fv0", R "c0", R "termDepth"] ]) ]
                  (R "lt_o1")
                  [ .whileI64 "lam_cp_b" [R "c0"]
                      [R "lcbi"]
                      [ .cmpi64 (R "lcbi_lt") .ult (R "lcbi") (.proj "lam_tel" 1) ]
                      (R "lcbi_lt")
                      [R "blcbi"]
                      ([ .constI64 (R "lcb_c2") 2
                       , .mulI64 (R "lcb_off") (R "blcbi") (R "lcb_c2")
                       , .addi64 (R "lcb_src") (R "lt_sp0") (R "lcb_off") ] ++
                       stLoadArr (R "lcb_fv") OFF_WORK_D (R "lcb_src") 1750 ++
                       stStoreArr OFF_WORK_A (R "blcbi") (R "lcb_fv") 1760 ++
                       [ .addi64 (R "blcbi1") (R "blcbi") (R "c1") ])
                      [R "blcbi1"]
                  , .ops [ .callI64 (R "lt_on") "tlean_k_e_many_work" [R "st", .proj "lam_tel" 0, .proj "lam_tel" 1, R "c0", R "termDepth", R "c0"] ]
                  ]
                  (R "lt_on")
              ]
              (R "lt_open_sel")
          , .ops
              ([ .callI64 (R "tbod") inferFn [R "st", R "lt_inner_open", .proj "lam_tel" 3] ] ++
               stStoreConst K_FVAR_DEPTH (R "lt_fd0") 1770 ++
               [ .cmpi64 (R "tb_ok") .ugt (R "tbod") (R "c0") ])
          , .ifI64 (R "r_lam4") (R "tb_ok")
              [ .ops
                  (readHasFVar (R "tbod") (R "tb_hf") 1780 ++
                   [ .cmpi64 (R "tb_nhf") .eq (R "tb_hf") (R "c0") ])
              , .ifI64 (R "tbod_abs") (R "tb_nhf")
                  [] (R "tbod")
                  [ .ops [ .cmpi64 (R "lt_one_a") .eq (.proj "lam_tel" 1) (R "c1") ]
                  , .ifI64 (R "lt_abs_sel") (R "lt_one_a")
                      [ .ops
                          (stLoadArr (R "lt_fv0a") OFF_WORK_D (R "lt_sp0") 1790 ++
                           [ .callI64 (R "tb_abs1") "tlean_k_abstract1" [R "st", R "tbod", R "lt_fv0a", R "c0", R "termDepth"] ]) ]
                      (R "tb_abs1")
                      [ .whileI64 "lam_cp_abs" [R "c0"]
                          [R "lcai_a"]
                          [ .cmpi64 (R "lca_lt") .ult (R "lcai_a") (.proj "lam_tel" 1) ]
                          (R "lca_lt")
                          [R "blca"]
                          ([ .constI64 (R "lca_c2") 2
                           , .mulI64 (R "lca_off") (R "blca") (R "lca_c2")
                           , .addi64 (R "lca_src") (R "lt_sp0") (R "lca_off") ] ++
                           stLoadArr (R "lca_fv") OFF_WORK_D (R "lca_src") 1800 ++
                           stStoreArr OFF_WORK_A (R "blca") (R "lca_fv") 1810 ++
                           [ .addi64 (R "blca1") (R "blca") (R "c1") ])
                          [R "blca1"]
                      , .ops [ .callI64 (R "tb_absn") "tlean_k_abstract_many" [R "st", R "tbod", .proj "lam_tel" 1, R "c0", R "termDepth", R "c0"] ]
                      ]
                      (R "tb_absn")
                  ]
                  (R "lt_abs_sel")
              , .whileStmts "lam_reb" [.proj "lam_tel" 1, R "tbod_abs"]
                  [R "lr_i", R "lr_acc"]
                  [ .cmpi64 (R "lr_gt") .ugt (R "lr_i") (R "c0") ]
                  (R "lr_gt")
                  [R "blr_i", R "blr_acc"]
                  [ .ops
                      ([ .subi64 (R "lr_idx") (R "blr_i") (R "c1")
                       , .constI64 (R "lr_c2") 2
                       , .mulI64 (R "lr_off") (R "lr_idx") (R "lr_c2")
                       , .addi64 (R "lr_slot0") (R "lt_sp0") (R "lr_off")
                       , .addi64 (R "lr_slot1") (R "lr_slot0") (R "c1") ] ++
                       stLoadArr (R "lr_node") OFF_WORK_D (R "lr_slot1") 1820 ++
                       stLoadArr (R "lr_a") OFF_E_A (R "lr_node") 1830 ++
                       stLoadArr (R "lr_c") OFF_E_C (R "lr_node") 1840 ++
                       [ .callI64 (R "lr_nacc") "tlean_k_rebuild" [R "st", R "c5", R "lr_a", R "blr_acc", R "lr_c"] ]) ]
                  [R "lr_idx", R "lr_nacc"]
              ]
              (.proj "lam_reb" 1) [] (R "c0")
          ]
          (R "r_lam4") [] (R "c0")
      , .ops
          (stStoreConst K_FVAR_DEPTH (R "lt_fd0") 1850 ++
           stStoreConst K_SPINE_SP (R "lt_sp0") 1860)
      ]
      (R "lt_ret")
  ]

/-- FVar-mode `Pi` type inference with O(1) non-dependent fast-path and
    single-pass telescope opening via `e_many_work`. -/
private def lowerInferPiFv (inferFn : String) : List MLIRStmt :=
  [ .ops
      (readScopeCode (R "b") (R "pb_sc") 220 ++
       [ .cmpi64 (R "pb_cl") .eq (R "pb_sc") (R "c1") ])
  , .ifI64 (R "ret_pi2_fv") (R "pb_cl")
      ([ .ops [ .callI64 (R "pdom") inferFn [R "st", R "a", R "f1"] ] ] ++
       whnfIfNotTag (R "pdom") 1 (R "f128_k") (R "pdomw") 19060 ++
       [ .ops
           (stLoadArr (R "pdtg") OFF_E_TAG (R "pdomw") 190 ++
            stLoadArr (R "u1") OFF_E_A (R "pdomw") 200 ++
            [ .cmpi64 (R "pd_srt") .eq (R "pdtg") (R "c1")
            , .cmpi64 (R "pd_nz") .ugt (R "pdom") (R "c0")
            , .andi1 (R "pok") (R "pd_srt") (R "pd_nz") ])
       , .ifI64 (R "r_pi_cl") (R "pok")
           ([ .ops [ .callI64 (R "pbod") inferFn [R "st", R "b", R "f1"] ] ] ++
            whnfIfNotTag (R "pbod") 1 (R "f128_k") (R "pbodw") 19090 ++
            [ .ops
                (stLoadArr (R "pbtg") OFF_E_TAG (R "pbodw") 250 ++
                 stLoadArr (R "u2") OFF_E_A (R "pbodw") 260 ++
                 [ .cmpi64 (R "pb_srt") .eq (R "pbtg") (R "c1")
                 , .cmpi64 (R "pb_nz") .ugt (R "pbod") (R "c0")
                 , .andi1 (R "pb_ok") (R "pb_srt") (R "pb_nz") ])
            , .ifI64 (R "r_pi_cl2") (R "pb_ok")
                [ .ops
                    [ .callI64 (R "uim") "tlean_k_pi_level" [R "st", R "u1", R "u2"]
                    , .callI64 (R "ret_pi_cl") "tlean_k_rebuild" [R "st", R "c1", R "uim", R "c0", R "c0"] ] ]
                (R "ret_pi_cl") [] (R "c0") ])
           (R "r_pi_cl2") [] (R "c0") ])
      (R "r_pi_cl")
      [ .ops
          (stLoadConst (R "pt_sp0") K_SPINE_SP 2200 ++
           stLoadConst (R "pt_fd0") K_FVAR_DEPTH 2210 ++
           [ .constI64 (R "pt_wcap") WORK_CAP ])
      , .whileStmts "pi_tel" [R "e", R "c0", R "c1", R "fuel"]
          [R "pt_cur", R "pt_cnt", R "pt_ok", R "pt_f"]
          ([ .cmpi64 (R "pt_ok1") .eq (R "pt_ok") (R "c1")
           , .cmpi64 (R "pt_f1") .ugt (R "pt_f") (R "c1")
           , .cmpi64 (R "pt_pos") .ugt (R "pt_cur") (R "c0")
           , .cmpi64 (R "pt_inb") .ult (R "pt_cur") (R "ecap")
           , .andi1 (R "pt_a0") (R "pt_ok1") (R "pt_f1")
           , .andi1 (R "pt_a1") (R "pt_pos") (R "pt_inb")
           , .andi1 (R "pt_a2") (R "pt_a0") (R "pt_a1")
           , .selectI64 (R "pt_slot") (R "pt_a1") (R "pt_cur") (R "c0") ] ++
           stLoadArr (R "pt_tg") OFF_E_TAG (R "pt_slot") 2220 ++
           [ .cmpi64 (R "pt_ispi") .eq (R "pt_tg") (R "c5")
           , .addi64 (R "pt_cnt1") (R "pt_cnt") (R "c1")
           , .constI64 (R "pt_c2") 2
           , .mulI64 (R "pt_wneed") (R "pt_cnt1") (R "pt_c2")
           , .addi64 (R "pt_spneed") (R "pt_sp0") (R "pt_wneed")
           , .cmpi64 (R "pt_sproom") .ult (R "pt_spneed") (R "pt_wcap")
           , .cmpi64 (R "pt_wroom") .ult (R "pt_cnt") (R "pt_wcap")
           , .andi1 (R "pt_r0") (R "pt_sproom") (R "pt_wroom")
           , .andi1 (R "pt_r1") (R "pt_ispi") (R "pt_r0")
           , .andi1 (R "pt_go") (R "pt_a2") (R "pt_r1") ])
          (R "pt_go")
          [R "bpt_cur", R "bpt_cnt", R "bpt_ok", R "bpt_f"]
          ([ .ops
              (stLoadArr (R "bpt_a") OFF_E_A (R "bpt_cur") 2230 ++
               stLoadArr (R "bpt_b") OFF_E_B (R "bpt_cur") 2240 ++
               readScopeCode (R "bpt_a") (R "bpt_asc") 2250 ++
               [ .subi64 (R "bpt_f1") (R "bpt_f") (R "c1")
               , .cmpi64 (R "bpt_z") .eq (R "bpt_cnt") (R "c0")
               , .cmpi64 (R "bpt_acl") .eq (R "bpt_asc") (R "c1")
               , .ori1 (R "bpt_askip") (R "bpt_z") (R "bpt_acl") ])
          , .ifI64 (R "bpt_a_open") (R "bpt_askip")
              [] (R "bpt_a")
              [ .ops
                  [ .cmpi64 (R "bpt_a10") .eq (R "bpt_cnt") (R "c1")
                  , .cmpi64 (R "bpt_asc2") .eq (R "bpt_asc") (R "c2")
                  , .ori1 (R "bpt_a1") (R "bpt_a10") (R "bpt_asc2") ]
              , .ifI64 (R "bpt_ao_sel") (R "bpt_a1")
                  [ .ops
                      ([ .subi64 (R "pca_lm1") (R "bpt_cnt") (R "c1")
                       , .constI64 (R "pca_c2") 2
                       , .mulI64 (R "pca_off") (R "pca_lm1") (R "pca_c2")
                       , .addi64 (R "pca_sl") (R "pt_sp0") (R "pca_off") ] ++
                       stLoadArr (R "pca_lfv") OFF_WORK_D (R "pca_sl") 2265 ++
                       [ .callI64 (R "bpt_ao1") "tlean_k_e_inst" [R "st", R "bpt_a", R "pca_lfv", R "c0", R "termDepth"] ]) ]
                  (R "bpt_ao1")
                  [ .whileI64 "pi_cp_a" [R "c0"]
                      [R "pcai"]
                      [ .cmpi64 (R "pcai_lt") .ult (R "pcai") (R "bpt_cnt") ]
                      (R "pcai_lt")
                      [R "bpcai"]
                      ([ .constI64 (R "pc_c2") 2
                       , .mulI64 (R "pc_off") (R "bpcai") (R "pc_c2")
                       , .addi64 (R "pc_src") (R "pt_sp0") (R "pc_off") ] ++
                       stLoadArr (R "pc_fv") OFF_WORK_D (R "pc_src") 2260 ++
                       stStoreArr OFF_WORK_A (R "bpcai") (R "pc_fv") 2270 ++
                       [ .addi64 (R "bpcai1") (R "bpcai") (R "c1") ])
                      [R "bpcai1"]
                  , .ops [ .callI64 (R "bpt_ao") "tlean_k_e_many_work" [R "st", R "bpt_a", R "bpt_cnt", R "c0", R "termDepth", R "c0"] ]
                  ]
                  (R "bpt_ao")
              ]
              (R "bpt_ao_sel")
          ] ++
          [ .ops [ .callI64 (R "bpt_pdom") inferFn [R "st", R "bpt_a_open", R "bpt_f1"] ] ] ++
          whnfIfNotTag (R "bpt_pdom") 1 (R "f128_k") (R "bpt_pdomw") 19120 ++
          [ .ops
              (stLoadArr (R "bpt_pdtg") OFF_E_TAG (R "bpt_pdomw") 2280 ++
               stLoadArr (R "bpt_u1") OFF_E_A (R "bpt_pdomw") 2290 ++
               [ .cmpi64 (R "bpt_pd_srt") .eq (R "bpt_pdtg") (R "c1")
               , .cmpi64 (R "bpt_pd_nz") .ugt (R "bpt_pdom") (R "c0")
               , .andi1 (R "bpt_dok") (R "bpt_pd_srt") (R "bpt_pd_nz") ])
          , .ifI64 (R "bpt_step_ok") (R "bpt_dok")
              [ .ops
                  [ .callI64 (R "bpt_fv") "tlean_k_mint_fvar" [R "st", R "bpt_a_open", R "c0"]
                  , .cmpi64 (R "bpt_fv_ok") .ugt (R "bpt_fv") (R "c0") ]
              , .ifI64 (R "bpt_fv_res") (R "bpt_fv_ok")
                  [ .ops
                      ([ .constI64 (R "bpt_c2") 2
                       , .mulI64 (R "bpt_doff") (R "bpt_cnt") (R "bpt_c2")
                       , .addi64 (R "bpt_d0") (R "pt_sp0") (R "bpt_doff")
                       , .addi64 (R "bpt_d1") (R "bpt_d0") (R "c1")
                       , .addi64 (R "bpt_cnt1") (R "bpt_cnt") (R "c1")
                       , .addi64 (R "bpt_sp1") (R "bpt_d1") (R "c1")
                       , .addi64 (R "bpt_fd1") (R "pt_fd0") (R "bpt_cnt1") ] ++
                       stStoreArr OFF_WORK_D (R "bpt_d0") (R "bpt_fv") 2300 ++
                       stStoreArr OFF_WORK_D (R "bpt_d1") (R "bpt_u1") 2310 ++
                       stStoreConst K_SPINE_SP (R "bpt_sp1") 2320 ++
                       stStoreConst K_FVAR_DEPTH (R "bpt_fd1") 2330) ]
                  (R "c1") [] (R "c0")
              ]
              (R "bpt_fv_res") [] (R "c0")
          , .ops
              [ .cmpi64 (R "bpt_cont") .eq (R "bpt_step_ok") (R "c1")
              , .selectI64 (R "npt_cur") (R "bpt_cont") (R "bpt_b") (R "bpt_cur")
              , .addi64 (R "bpt_cnt_p1") (R "bpt_cnt") (R "c1")
              , .selectI64 (R "npt_cnt") (R "bpt_cont") (R "bpt_cnt_p1") (R "bpt_cnt") ]
          ])
          [R "npt_cur", R "npt_cnt", R "bpt_step_ok", R "bpt_f1"]
      , .ops
          [ .cmpi64 (R "pt_tok1") .eq (.proj "pi_tel" 2) (R "c1")
          , .cmpi64 (R "pt_has") .ugt (.proj "pi_tel" 1) (R "c0")
          , .andi1 (R "pt_good") (R "pt_tok1") (R "pt_has") ]
      , .ifI64 (R "pt_ret") (R "pt_good")
          ([ .ops
              (readScopeCode (.proj "pi_tel" 0) (R "pt_isc") 2340 ++
               [ .cmpi64 (R "pt_icl") .eq (R "pt_isc") (R "c1") ])
          , .ifI64 (R "pt_inner_open") (R "pt_icl")
              [] (.proj "pi_tel" 0)
              [ .ops
                  [ .cmpi64 (R "pt_one0") .eq (.proj "pi_tel" 1) (R "c1")
                  , .cmpi64 (R "pt_isc2") .eq (R "pt_isc") (R "c2")
                  , .ori1 (R "pt_one") (R "pt_one0") (R "pt_isc2") ]
              , .ifI64 (R "pt_open_sel") (R "pt_one")
                  [ .ops
                      ([ .subi64 (R "pt_lm1") (.proj "pi_tel" 1) (R "c1")
                       , .constI64 (R "pt_lc2") 2
                       , .mulI64 (R "pt_loff") (R "pt_lm1") (R "pt_lc2")
                       , .addi64 (R "pt_lsl") (R "pt_sp0") (R "pt_loff") ] ++
                       stLoadArr (R "pt_fv0") OFF_WORK_D (R "pt_lsl") 2350 ++
                       [ .callI64 (R "pt_o1") "tlean_k_e_inst" [R "st", .proj "pi_tel" 0, R "pt_fv0", R "c0", R "termDepth"] ]) ]
                  (R "pt_o1")
                  [ .whileI64 "pi_cp_b" [R "c0"]
                      [R "pcbi"]
                      [ .cmpi64 (R "pcbi_lt") .ult (R "pcbi") (.proj "pi_tel" 1) ]
                      (R "pcbi_lt")
                      [R "bpcbi"]
                      ([ .constI64 (R "pcb_c2") 2
                       , .mulI64 (R "pcb_off") (R "bpcbi") (R "pcb_c2")
                       , .addi64 (R "pcb_src") (R "pt_sp0") (R "pcb_off") ] ++
                       stLoadArr (R "pcb_fv") OFF_WORK_D (R "pcb_src") 2360 ++
                       stStoreArr OFF_WORK_A (R "bpcbi") (R "pcb_fv") 2370 ++
                       [ .addi64 (R "bpcbi1") (R "bpcbi") (R "c1") ])
                      [R "bpcbi1"]
                  , .ops [ .callI64 (R "pt_on") "tlean_k_e_many_work" [R "st", .proj "pi_tel" 0, .proj "pi_tel" 1, R "c0", R "termDepth", R "c0"] ]
                  ]
                  (R "pt_on")
              ]
              (R "pt_open_sel")
          ] ++
          [ .ops [ .callI64 (R "pbod") inferFn [R "st", R "pt_inner_open", .proj "pi_tel" 3] ] ] ++
          whnfIfNotTag (R "pbod") 1 (R "f128_k") (R "pbodw") 19150 ++
          [ .ops
              (stStoreConst K_FVAR_DEPTH (R "pt_fd0") 2380 ++
               stLoadArr (R "pbtg") OFF_E_TAG (R "pbodw") 2390 ++
               stLoadArr (R "u2") OFF_E_A (R "pbodw") 2400 ++
               [ .cmpi64 (R "pb_srt") .eq (R "pbtg") (R "c1")
               , .cmpi64 (R "pb_nz") .ugt (R "pbod") (R "c0")
               , .andi1 (R "pb_ok") (R "pb_srt") (R "pb_nz") ])
          , .ifI64 (R "r_pi3") (R "pb_ok")
              [ .whileStmts "pi_lvl" [.proj "pi_tel" 1, R "u2"]
                  [R "pl_i", R "pl_u"]
                  [ .cmpi64 (R "pl_gt") .ugt (R "pl_i") (R "c0") ]
                  (R "pl_gt")
                  [R "bpl_i", R "bpl_u"]
                  [ .ops
                      ([ .subi64 (R "pl_idx") (R "bpl_i") (R "c1")
                       , .constI64 (R "pl_c2") 2
                       , .mulI64 (R "pl_off") (R "pl_idx") (R "pl_c2")
                       , .addi64 (R "pl_slot0") (R "pt_sp0") (R "pl_off")
                       , .addi64 (R "pl_slot1") (R "pl_slot0") (R "c1") ] ++
                       stLoadArr (R "pl_ui") OFF_WORK_D (R "pl_slot1") 2410 ++
                       [ .callI64 (R "pl_nu") "tlean_k_pi_level" [R "st", R "pl_ui", R "bpl_u"] ]) ]
                  [R "pl_idx", R "pl_nu"]
              , .ops [ .callI64 (R "ret_pi_tel") "tlean_k_rebuild" [R "st", R "c1", .proj "pi_lvl" 1, R "c0", R "c0"] ]
              ]
              (R "ret_pi_tel") [] (R "c0")
          ])
          (R "r_pi3") [] (R "c0")
      , .ops
          (stStoreConst K_FVAR_DEPTH (R "pt_fd0") 2420 ++
           stStoreConst K_SPINE_SP (R "pt_sp0") 2430)
      ]
      (R "pt_ret")
  ]

/-- Outlined FVar-mode `Lam` telescope helper using zero-copy `OFF_FV_FRAME`
    (`tlean_k_infer_lam_open`) on dependent bodies and O(1) fast-path on closed bodies. -/
def lowerKernelInferLamFv : MLIRFunc :=
  { name := "tlean_k_infer_lam_fv"
    params := [(R "st", .ptr), (R "e", .i64), (R "a", .i64), (R "b", .i64), (R "c", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c5") 5
           , .constI64 (R "f128_k") 128
           , .subi64 (R "f1") (R "fuel") (R "c1") ] ++
           readScopeCode (R "b") (R "lb_sc") 160 ++
           [ .cmpi64 (R "lb_cl") .eq (R "lb_sc") (R "c1") ])
      , .ifI64 (R "ret_lam_fv") (R "lb_cl")
          ([ .ops [ .callI64 (R "tdom") "tlean_k_infer_type" [R "st", R "a", R "f1"] ] ] ++
           whnfIfNotTag (R "tdom") 1 (R "f128_k") (R "tdomw") 19000 ++
           [ .ops
               (stLoadArr (R "tdtg") OFF_E_TAG (R "tdomw") 140 ++
                [ .cmpi64 (R "td_srt") .eq (R "tdtg") (R "c1")
                , .cmpi64 (R "td_nz") .ugt (R "tdom") (R "c0")
                , .andi1 (R "lok") (R "td_srt") (R "td_nz") ])
           , .ifI64 (R "r_lam_cl") (R "lok")
               [ .ops
                   [ .callI64 (R "tbod") "tlean_k_infer_type" [R "st", R "b", R "f1"]
                   , .cmpi64 (R "tb_ok") .ugt (R "tbod") (R "c0") ]
               , .ifI64 (R "r_lam_cl2") (R "tb_ok")
                   [ .ops [ .callI64 (R "ret_lam_cl") "tlean_k_rebuild" [R "st", R "c5", R "a", R "tbod", R "c"] ] ]
                   (R "ret_lam_cl") [] (R "c0") ]
               (R "r_lam_cl2") [] (R "c0") ])
          (R "r_lam_cl")
          [ .ops
              (stLoadConst (R "lt_fvb") K_FV_FRAME_SP 1600 ++
               [ .callI64 (R "lt_ret") "tlean_k_infer_lam_open" [R "st", R "e", R "lt_fvb", R "c0", R "fuel"] ]) ]
          (R "lt_ret") ]
    retVal := R "ret_lam_fv"
  }

/-- Outlined FVar-mode `Pi` telescope helper using zero-copy `OFF_FV_FRAME`
    (`tlean_k_infer_pi_open`) on dependent bodies and O(1) fast-path on closed bodies. -/
def lowerKernelInferPiFv : MLIRFunc :=
  { name := "tlean_k_infer_pi_fv"
    params := [(R "st", .ptr), (R "e", .i64), (R "a", .i64), (R "b", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "f128_k") 128
           , .subi64 (R "f1") (R "fuel") (R "c1") ] ++
           readScopeCode (R "b") (R "pb_sc") 220 ++
           [ .cmpi64 (R "pb_cl") .eq (R "pb_sc") (R "c1") ])
      , .ifI64 (R "ret_pi2_fv") (R "pb_cl")
          ([ .ops [ .callI64 (R "pdom") "tlean_k_infer_type" [R "st", R "a", R "f1"] ] ] ++
           whnfIfNotTag (R "pdom") 1 (R "f128_k") (R "pdomw") 19060 ++
           [ .ops
               (stLoadArr (R "pdtg") OFF_E_TAG (R "pdomw") 190 ++
                stLoadArr (R "u1") OFF_E_A (R "pdomw") 200 ++
                [ .cmpi64 (R "pd_srt") .eq (R "pdtg") (R "c1")
                , .cmpi64 (R "pd_nz") .ugt (R "pdom") (R "c0")
                , .andi1 (R "pok") (R "pd_srt") (R "pd_nz") ])
           , .ifI64 (R "r_pi_cl") (R "pok")
               ([ .ops [ .callI64 (R "pbod") "tlean_k_infer_type" [R "st", R "b", R "f1"] ] ] ++
                whnfIfNotTag (R "pbod") 1 (R "f128_k") (R "pbodw") 19090 ++
                [ .ops
                    (stLoadArr (R "pbtg") OFF_E_TAG (R "pbodw") 250 ++
                     stLoadArr (R "u2") OFF_E_A (R "pbodw") 260 ++
                     [ .cmpi64 (R "pb_srt") .eq (R "pbtg") (R "c1")
                     , .cmpi64 (R "pb_nz") .ugt (R "pbod") (R "c0")
                     , .andi1 (R "pb_ok") (R "pb_srt") (R "pb_nz") ])
                , .ifI64 (R "r_pi_cl2") (R "pb_ok")
                    [ .ops
                        [ .callI64 (R "uim") "tlean_k_pi_level" [R "st", R "u1", R "u2"]
                        , .callI64 (R "ret_pi_cl") "tlean_k_rebuild" [R "st", R "c1", R "uim", R "c0", R "c0"] ] ]
                    (R "ret_pi_cl") [] (R "c0") ])
               (R "r_pi_cl2") [] (R "c0") ])
          (R "r_pi_cl")
          [ .ops
              (stLoadConst (R "pt_fvb") K_FV_FRAME_SP 2200 ++
               [ .callI64 (R "pt_ret") "tlean_k_infer_pi_open" [R "st", R "e", R "pt_fvb", R "c0", R "fuel"] ]) ]
          (R "pt_ret") ]
    retVal := R "ret_pi2_fv"
  }

/-- Outlined fast-mode `Lam` telescope helper to keep `tlean_k_infer_type_fast` stack frames small. -/
def lowerKernelInferLamFvFast : MLIRFunc :=
  { name := "tlean_k_infer_lam_fv_fast"
    params := [(R "st", .ptr), (R "e", .i64), (R "a", .i64), (R "b", .i64), (R "c", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "f128_k") 128
          , .constI64 (R "termDepth") streamScopeDepth
          , .constI64 (R "ecap") E_CAP
          , .subi64 (R "f1") (R "fuel") (R "c1")
          ] ] ++
      lowerInferLamFv "tlean_k_infer_type_fast" false
    retVal := R "ret_lam_fv"
  }

/-- Outlined fast-mode `Pi` telescope helper to keep `tlean_k_infer_type_fast` stack frames small. -/
def lowerKernelInferPiFvFast : MLIRFunc :=
  { name := "tlean_k_infer_pi_fv_fast"
    params := [(R "st", .ptr), (R "e", .i64), (R "a", .i64), (R "b", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c5") 5
          , .constI64 (R "f128_k") 128
          , .constI64 (R "termDepth") streamScopeDepth
          , .constI64 (R "ecap") E_CAP
          , .subi64 (R "f1") (R "fuel") (R "c1")
          ] ] ++
      lowerInferPiFv "tlean_k_infer_type_fast"
    retVal := R "ret_pi2_fv"
  }

/-- FVar-mode `Let` type inference with O(1) non-dependent fast-path when `body` is closed. -/
private def lowerInferLetFv (inferFn : String) (useOpenBody : Bool) : List MLIRStmt :=
  [ .ops
      (readScopeCode (R "c") (R "lc_sc") 272 ++
       [ .cmpi64 (R "lc_cl") .eq (R "lc_sc") (R "c1") ])
  , .ifI64 (R "ret_let_in") (R "lc_cl")
      [ .ops [ .callI64 (R "ltbod_cl") inferFn [R "st", R "c", R "f1"] ] ]
      (R "ltbod_cl")
      [ .ops
          [ .callI64 (R "fv_let") "tlean_k_mint_fvar" [R "st", R "a", R "b"]
          , .cmpi64 (R "fv_let_ok") .ugt (R "fv_let") (R "c0") ]
      , .ifI64 (R "r_let3") (R "fv_let_ok")
          (if useOpenBody then
            [ .ops [ .callI64 (R "r_let4") "tlean_k_infer_let_body_open" [R "st", R "c", R "fv_let", R "b", R "f1"] ] ]
          else
            [ .ops
                ([ .callI64 (R "lc_open") "tlean_k_e_inst" [R "st", R "c", R "fv_let", R "c0", R "termDepth"] ] ++
                 stLoadConst (R "fd_let") K_FVAR_DEPTH 310 ++
                 [ .addi64 (R "fd_let_p") (R "fd_let") (R "c1") ] ++
                 stStoreConst K_FVAR_DEPTH (R "fd_let_p") 315 ++
                 [ .callI64 (R "ltbod") inferFn [R "st", R "lc_open", R "f1"] ] ++
                 stStoreConst K_FVAR_DEPTH (R "fd_let") 320 ++
                 [ .cmpi64 (R "ltb_ok") .ugt (R "ltbod") (R "c0") ])
            , .ifI64 (R "r_let4") (R "ltb_ok")
                [ .ops
                    (readHasFVar (R "ltbod") (R "lt_hf") 275 ++
                     [ .cmpi64 (R "lt_nhf") .eq (R "lt_hf") (R "c0") ])
                , .ifI64 (R "ret_let_dep") (R "lt_nhf")
                    [] (R "ltbod")
                    [ .ops
                        [ .callI64 (R "lt_abs") "tlean_k_abstract1" [R "st", R "ltbod", R "fv_let", R "c0", R "termDepth"]
                        , .callI64 (R "lt_inst") "tlean_k_e_inst" [R "st", R "lt_abs", R "b", R "c0", R "termDepth"] ] ]
                    (R "lt_inst")
                ]
                (R "ret_let_dep") [] (R "c0")
            ])
          (R "r_let4") [] (R "c0")
      ]
      (R "r_let3")
  ]

/-- Bidirectional type inference (`0` on error, else inferred type `eid`) across all 9 `Expr` constructors. -/
def lowerKernelInferType : MLIRFunc :=
  { name := "tlean_k_infer_type"
    params := [(R "st", .ptr), (R "e", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c9") 9
          , .constI64 (R "if_c16") 16
          , .constI64 (R "f32") 32
          , .constI64 (R "f128_k") 128
          , .constI64 (R "termDepth") streamTermDepth
          , .constI64 (R "ecap") E_CAP
          , .cmpi64 (R "has_f") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "ez") .ugt (R "e") (R "c0")
          , .andi1 (R "go") (R "has_f") (R "ez")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              (stLoadConst (R "fr_ctx") K_CTX_LEN 18000 ++
               stLoadConst (R "fr_ntc") K_NO_TY_CACHE 18005 ++
               stLoadConst (R "fr_ep") K_TYPE_EPOCH 18010 ++
               stLoadConst (R "fr_lim") K_ENEXT 18015 ++
               [ .constI64 (R "fr_radix") typeMemoBase
               , .constI64 (R "fr_sh32") 32
               , .constI64 (R "fr_m32") (typeMemoBase - 1)
               , .cmpi64 (R "fr_c0") .eq (R "fr_ctx") (R "c0")
               , .cmpi64 (R "fr_n0") .eq (R "fr_ntc") (R "c0")
               , .cmpi64 (R "fr_eb") .ult (R "e") (R "ecap")
               , .cmpi64 (R "fr_el") .ult (R "e") (R "fr_lim")
               , .cmpi64 (R "fr_act") .ult (R "fr_ep") (R "fr_radix")
               , .andi1 (R "fr_ok0") (R "fr_c0") (R "fr_n0")
               , .andi1 (R "fr_ok1") (R "fr_eb") (R "fr_el")
               , .andi1 (R "fr_ok2") (R "fr_ok0") (R "fr_ok1")
               , .andi1 (R "fr_can") (R "fr_ok2") (R "fr_act") ])
          , .ifI64 (R "fr_hit_val") (R "fr_can")
              [ .ops
                  (stLoadArr (R "fr_word") OFF_E_TY_CACHE (R "e") 18020 ++
                   [ .shrui64 (R "fr_st") (R "fr_word") (R "fr_sh32")
                   , .andi64 (R "fr_val") (R "fr_word") (R "fr_m32")
                   , .cmpi64 (R "fr_vnz") .ugt (R "fr_val") (R "c0")
                   , .cmpi64 (R "fr_vlt") .ult (R "fr_val") (R "fr_lim")
                   , .andi1 (R "fr_vlive") (R "fr_vnz") (R "fr_vlt")
                   , .cmpi64 (R "fr_epm") .eq (R "fr_st") (R "fr_ep")
                   , .andi1 (R "fr_fast_hit") (R "fr_epm") (R "fr_vlive") ])
              , .ifI64 (R "fr_r1") (R "fr_fast_hit")
                  [] (R "fr_val")
                  [ .ops
                      [ .cmpi64 (R "fr_pm") .eq (R "fr_st") (R "c1")
                      , .andi1 (R "fr_chk_pm") (R "fr_pm") (R "fr_vlive") ]
                  , .ifI64 (R "fr_r2") (R "fr_chk_pm")
                      [ .ops
                          (stLoadExprWord (R "fr_w0") 0 (R "e") 18025 ++
                           [ .constI64 (R "fr_fvm") E_HAS_FVAR_FLAG
                           , .andi64 (R "fr_fvb") (R "fr_w0") (R "fr_fvm")
                           , .cmpi64 (R "fr_nfv") .eq (R "fr_fvb") (R "c0")
                           , .selectI64 (R "fr_pout") (R "fr_nfv") (R "fr_val") (R "c0") ]) ]
                      (R "fr_pout") [] (R "c0") ]
                  (R "fr_r2") ]
              (R "fr_r1") [] (R "c0")
          , .ops [ .cmpi64 (R "fr_got") .ugt (R "fr_hit_val") (R "c0") ]
          , .ifI64 (R "fr_res") (R "fr_got")
              [] (R "fr_hit_val")
          [ .ops
              readTypeMemo
          , .ifI64 (R "memo_res") (R "memo_hit")
              [ .ifI64 (R "mh_done") (R "sharedStamp")
                  [] (R "c0")
                  [ .ops (raiseCtxMaxRead (R "m_ctx") 17540) ]
                  (R "c1") ]
              (R "m_val")
              [ .ops
                  ([ .subi64 (R "f1") (R "fuel") (R "c1")
                   , .constI64 (R "tmask_it") E_TAG_MASK
                   , .andi64 (R "tg") (R "memo_word0") (R "tmask_it") ] ++
                   stLoadArr (R "a") OFF_E_A (R "e") 20 ++
                   stLoadArr (R "b") OFF_E_B (R "e") 30 ++
                   stLoadArr (R "c") OFF_E_C (R "e") 40 ++
                   lowerNatTag (R "tg") (R "c7") (R "is_nat") 16000 ++
                   [ .cmpi64 (R "is_bv") .eq (R "tg") (R "c0")
                   , .cmpi64 (R "is_sort") .eq (R "tg") (R "c1")
                   , .cmpi64 (R "is_const") .eq (R "tg") (R "c2")
                   , .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
                   , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
                   , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
                   , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
                   , .cmpi64 (R "is_str") .eq (R "tg") (R "c8")
                   , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9")
                   , .constI64 (R "fvarTag_it") E_FVAR_TAG
                   , .cmpi64 (R "is_fvar") .eq (R "tg") (R "fvarTag_it")
                   ])
              , .ifI64 (R "r_bv") (R "is_bv")
              [ .ops
                  (stLoadConst (R "clen") K_CTX_LEN 50 ++
                   [ .cmpi64 (R "bv_ok") .ult (R "a") (R "clen") ])
              , .ifI64 (R "r_bv2") (R "bv_ok")
                  [ .ops
                      ([ .subi64 (R "cidx1") (R "clen") (R "c1")
                       , .subi64 (R "cidx") (R "cidx1") (R "a")
                       , .addi64 (R "bv_need") (R "cidx") (R "c1")
                       , .addi64 (R "sh") (R "a") (R "c1")
                       ] ++
                       raiseCtxMaxRead (R "bv_need") 17500 ++
                       stLoadArr (R "bty") OFF_CTX_TY (R "cidx") 60 ++
                       [ .callI64 (R "bty_l") "tlean_k_e_lift" [R "st", R "bty", R "c0", R "sh", R "termDepth"] ])
                  ]
                  (R "bty_l")
                  [ .ops
                      ([ .cmpi64 (R "cl_pos") .ugt (R "clen") (R "c0")
                       , .selectI64 (R "oob_need") (R "cl_pos") (R "c1") (R "c0") ] ++
                       raiseCtxMaxRead (R "oob_need") 17520) ]
                  (R "c0")
              ]
              (R "r_bv2")
              [ .ifI64 (R "r_sort") (R "is_fvar")
                  [ .ops
                      [ .constI64 (R "fcap_it") FVAR_CAP
                      , .cmpi64 (R "fv_pos") .ugt (R "a") (R "c0")
                      , .cmpi64 (R "fv_cap") .ult (R "a") (R "fcap_it")
                      , .andi1 (R "fv_ok") (R "fv_pos") (R "fv_cap")
                      ]
                  , .ifI64 (R "r_fvar2") (R "fv_ok")
                      [ .ops (stLoadArr (R "fv_ty") OFF_FVAR_TY (R "a") 65) ]
                      (R "fv_ty")
                      []
                      (R "c0")
                  ]
                  (R "r_fvar2")
                  [ .ifI64 (R "r_sort_in") (R "is_sort")
                  [ .ops
                      [ .callI64 (R "su") "tlean_k_rebuild_level" [R "st", R "c1", R "a", R "c0"]
                      , .callI64 (R "se") "tlean_k_rebuild" [R "st", R "c1", R "su", R "c0", R "c0"]
                      ]
                  ]
                  (R "se")
                  [ .ifI64 (R "r_const") (R "is_const")
                      [ .ops
                          [ .constI64 (R "ccap_ic") C_CAP
                          , .cmpi64 (R "a_in_ic") .ult (R "a") (R "ccap_ic")
                          ]
                      , .ifI64 (R "r_cin_ic") (R "a_in_ic")
                          [ .ops
                              (stLoadArr (R "cd") OFF_C_DEF (R "a") 70 ++
                               stLoadArr (R "cty") OFF_C_TY (R "a") 80 ++
                               stLoadArr (R "cup") OFF_C_UPARAMS (R "a") 90 ++
                               stLoadArr (R "cnp") OFF_C_NPARAMS (R "a") 100 ++
                               [ .callI64 (R "lnp") "tlean_k_pool_len" [R "st", R "b"]
                               , .cmpi64 (R "c_nz") .ugt (R "cd") (R "c0")
                               , .cmpi64 (R "np_eq") .eq (R "lnp") (R "cnp")
                               , .andi1 (R "cok") (R "c_nz") (R "np_eq")
                               ])
                          , .ifI64 (R "r_cst2") (R "cok")
                              [ .ops
                                  [ .callI64 (R "csub") "tlean_k_e_subst_u" [R "st", R "cty", R "cup", R "b", R "termDepth"]
                                  ]
                              ]
                              (R "csub")
                              []
                              (R "c0")
                          ]
                          (R "r_cst2")
                          []
                          (R "c0")
                      ]
                      (R "r_cin_ic")
                      [ .ifI64 (R "r_app") (R "is_app")
                          [ .ops
                              (stLoadConst (R "exporting") K_EXPORT_MASK 8100 ++
                               stLoadArr (R "fnTag") OFF_E_TAG (R "a") 8110 ++
                               [ .cmpi64 (R "stream") .ugt (R "exporting") (R "c0")
                               , .cmpi64 (R "applied") .eq (R "fnTag") (R "c3")
                               , .cmpi64 (R "canDescend") .ugt (R "fuel") (R "c2")
                               , .andi1 (R "multi") (R "applied") (R "canDescend")
                               , .andi1 (R "useSpine") (R "stream") (R "multi") ])
                          , .ifI64 (R "checkedApp") (R "useSpine")
                              [ .ops [ .callI64 (R "spineType") "tlean_k_infer_spine"
                                  [R "st", R "e", R "fuel"] ] ]
                              (R "spineType")
                              [ .ops
                                  [ .callI64 (R "tf") "tlean_k_infer_type" [R "st", R "a", R "f1"]
                                  , .callI64 (R "ta") "tlean_k_infer_type" [R "st", R "b", R "f1"]
                                  , .cmpi64 (R "tfp") .ugt (R "tf") (R "c0")
                                  , .cmpi64 (R "tap") .ugt (R "ta") (R "c0")
                                  , .andi1 (R "tfa") (R "tfp") (R "tap")
                                  ]
                              , .ifI64 (R "r_app2") (R "tfa")
                                  (whnfIfNotTag (R "tf") 5 (R "f128_k") (R "tfw") 19180 ++
                                   [ .ops
                                      (stLoadArr (R "ftg") OFF_E_TAG (R "tfw") 110 ++
                                       stLoadArr (R "fdom") OFF_E_A (R "tfw") 120 ++
                                       stLoadArr (R "fcod") OFF_E_B (R "tfw") 130 ++
                                       [ .cmpi64 (R "is_fpi") .eq (R "ftg") (R "c5") ])
                                  , .ifI64 (R "r_app3") (R "is_fpi")
                                      [ .ops
                                          [ .callI64 (R "deq") "tlean_k_is_def_eq" [R "st", R "ta", R "fdom", R "f1"]
                                          , .cmpi64 (R "deq1") .eq (R "deq") (R "c1")
                                          ]
                                      , .ifI64 (R "r_app4") (R "deq1")
                                          [ .ops
                                              (readScopeCode (R "fcod") (R "fcod_sc") 135 ++
                                               [ .cmpi64 (R "fcod_cl") .eq (R "fcod_sc") (R "c1") ])
                                          , .ifI64 (R "ret_pi") (R "fcod_cl")
                                              [] (R "fcod")
                                              [ .ops [ .callI64 (R "ret_pi_i") "tlean_k_e_inst" [R "st", R "fcod", R "b", R "c0", R "termDepth"] ] ]
                                              (R "ret_pi_i")
                                          ]
                                          (R "ret_pi")
                                          []
                                          (R "c0")
                                      ]
                                      (R "r_app4")
                                      []
                                      (R "c0")
                                  ])
                                  (R "r_app3")
                                  []
                                  (R "c0")
                              ]
                              (R "r_app2")
                          ]
                          (R "checkedApp")
                          [ .ifI64 (R "r_lam") (R "is_lam")
                              [ .ifI64 (R "r_lam_fv") (R "m_c0")
                                  [ .ops [ .callI64 (R "ret_lam_fv") "tlean_k_infer_lam_fv" [R "st", R "e", R "a", R "b", R "c", R "fuel"] ] ]
                                  (R "ret_lam_fv")
                                  [ .ops
                                      ([ .callI64 (R "tdom") "tlean_k_infer_type" [R "st", R "a", R "f1"]
                                       , .callI64 (R "tdomw") "tlean_k_whnf" [R "st", R "tdom", R "f128_k"]
                                       ] ++
                                       stLoadArr (R "tdtg") OFF_E_TAG (R "tdomw") 140 ++
                                       [ .cmpi64 (R "td_srt") .eq (R "tdtg") (R "c1")
                                       , .cmpi64 (R "td_nz") .ugt (R "tdom") (R "c0")
                                       , .andi1 (R "lok") (R "td_srt") (R "td_nz")
                                       ])
                                  , .ifI64 (R "r_lam2") (R "lok")
                                      [ .ops
                                          (stLoadConst (R "clen2") K_CTX_LEN 150 ++
                                           [ .constI64 (R "ctxcap") CTX_CAP
                                           , .cmpi64 (R "cok2") .ult (R "clen2") (R "ctxcap") ])
                                      , .ifI64 (R "r_lam_ctx") (R "cok2")
                                          [ .ops
                                              (pushKernelBinder (R "clen2") (R "a") 160 ++
                                               [ .addi64 (R "clen2p") (R "clen2") (R "c1") ] ++
                                               stStoreConst K_CTX_LEN (R "clen2p") 170 ++
                                               [ .callI64 (R "tbod_c") "tlean_k_infer_type" [R "st", R "b", R "f1"] ] ++
                                               stStoreConst K_CTX_LEN (R "clen2") 180 ++
                                               [ .cmpi64 (R "tb_ok_c") .ugt (R "tbod_c") (R "c0") ])
                                          , .ifI64 (R "r_lam3_c") (R "tb_ok_c")
                                              [ .ops [ .callI64 (R "ret_lam_c") "tlean_k_rebuild" [R "st", R "c5", R "a", R "tbod_c", R "c"] ] ]
                                              (R "ret_lam_c")
                                              []
                                              (R "c0")
                                          ]
                                          (R "r_lam3_c")
                                          []
                                          (R "c0")
                                      ]
                                      (R "r_lam_ctx")
                                      []
                                      (R "c0")
                                  ]
                                  (R "r_lam2")
                              ]
                              (R "r_lam_fv")
                              [ .ifI64 (R "r_pi") (R "is_pi")
                                  [ .ifI64 (R "r_pi_fv") (R "m_c0")
                                      [ .ops [ .callI64 (R "ret_pi2_fv") "tlean_k_infer_pi_fv" [R "st", R "e", R "a", R "b", R "fuel"] ] ]
                                      (R "ret_pi2_fv")
                                      [ .ops
                                          ([ .callI64 (R "pdom") "tlean_k_infer_type" [R "st", R "a", R "f1"]
                                           , .callI64 (R "pdomw") "tlean_k_whnf" [R "st", R "pdom", R "f128_k"]
                                           ] ++
                                           stLoadArr (R "pdtg") OFF_E_TAG (R "pdomw") 190 ++
                                           stLoadArr (R "u1") OFF_E_A (R "pdomw") 200 ++
                                           [ .cmpi64 (R "pd_srt") .eq (R "pdtg") (R "c1")
                                           , .cmpi64 (R "pd_nz") .ugt (R "pdom") (R "c0")
                                           , .andi1 (R "pok") (R "pd_srt") (R "pd_nz")
                                           ])
                                      , .ifI64 (R "r_pi2") (R "pok")
                                          [ .ops
                                              (stLoadConst (R "clen3") K_CTX_LEN 210 ++
                                               [ .constI64 (R "ctxcap2") CTX_CAP
                                               , .cmpi64 (R "cok3") .ult (R "clen3") (R "ctxcap2") ])
                                          , .ifI64 (R "r_pi_ctx") (R "cok3")
                                              [ .ops
                                                  (pushKernelBinder (R "clen3") (R "a") 220 ++
                                                   [ .addi64 (R "clen3p") (R "clen3") (R "c1") ] ++
                                                   stStoreConst K_CTX_LEN (R "clen3p") 230 ++
                                                   [ .callI64 (R "pbod_c") "tlean_k_infer_type" [R "st", R "b", R "f1"]
                                                   , .callI64 (R "pbodw_c") "tlean_k_whnf" [R "st", R "pbod_c", R "f128_k"] ] ++
                                                   stStoreConst K_CTX_LEN (R "clen3") 240 ++
                                                   stLoadArr (R "pbtg_c") OFF_E_TAG (R "pbodw_c") 250 ++
                                                   stLoadArr (R "u2_c") OFF_E_A (R "pbodw_c") 260 ++
                                                   [ .cmpi64 (R "pb_srt_c") .eq (R "pbtg_c") (R "c1")
                                                   , .cmpi64 (R "pb_nz_c") .ugt (R "pbod_c") (R "c0")
                                                   , .andi1 (R "pb_ok_c") (R "pb_srt_c") (R "pb_nz_c") ])
                                              , .ifI64 (R "r_pi3_c") (R "pb_ok_c")
                                                  [ .ops
                                                      [ .callI64 (R "uim_c") "tlean_k_pi_level" [R "st", R "u1", R "u2_c"]
                                                      , .callI64 (R "ret_pi2_c") "tlean_k_rebuild" [R "st", R "c1", R "uim_c", R "c0", R "c0"]
                                                      ]
                                                  ]
                                                  (R "ret_pi2_c")
                                                  []
                                                  (R "c0")
                                              ]
                                              (R "r_pi3_c")
                                              []
                                              (R "c0")
                                          ]
                                          (R "r_pi_ctx")
                                          []
                                          (R "c0")
                                      ]
                                      (R "r_pi2")
                                  ]
                                  (R "r_pi_fv")
                                  [ .ifI64 (R "r_let") (R "is_let")
                                      [ .ops
                                          ([ .callI64 (R "lty") "tlean_k_infer_type" [R "st", R "a", R "f1"]
                                           , .callI64 (R "ltyw") "tlean_k_whnf" [R "st", R "lty", R "f128_k"]
                                           ] ++
                                           stLoadArr (R "lttg") OFF_E_TAG (R "ltyw") 270 ++
                                           [ .callI64 (R "lv") "tlean_k_infer_type" [R "st", R "b", R "f1"]
                                           , .callI64 (R "ldeq") "tlean_k_is_def_eq" [R "st", R "lv", R "a", R "f1"]
                                           , .cmpi64 (R "lt_srt") .eq (R "lttg") (R "c1")
                                           , .cmpi64 (R "lt_nz") .ugt (R "lty") (R "c0")
                                           , .cmpi64 (R "lv_nz") .ugt (R "lv") (R "c0")
                                           , .cmpi64 (R "ldeq1") .eq (R "ldeq") (R "c1")
                                           , .andi1 (R "zk1") (R "lt_srt") (R "lt_nz")
                                           , .andi1 (R "zk2") (R "lv_nz") (R "ldeq1")
                                           , .andi1 (R "zok") (R "zk1") (R "zk2")
                                           ])
                                      , .ifI64 (R "r_let2") (R "zok")
                                          [ .ifI64 (R "r_let_fv") (R "m_c0")
                                              (lowerInferLetFv "tlean_k_infer_type" true)
                                              (R "ret_let_in")
                                              checkedLetBody
                                              (R "ret_let")
                                          ]
                                          (R "r_let_fv")
                                          []
                                          (R "c0")
                                      ]
                                      (R "r_let2")
                                      [ .ifI64 (R "r_nat") (R "is_nat")
                                          [ .ops
                                              (stLoadConst (R "ncid") K_NAT_CID 280 ++
                                               [ .cmpi64 (R "hn") .ugt (R "ncid") (R "c0") ])
                                          , .ifI64 (R "r_nat2") (R "hn")
                                              [ .ops [ .callI64 (R "ret_nat") "tlean_k_rebuild" [R "st", R "c2", R "ncid", R "c0", R "c0"] ] ]
                                              (R "ret_nat")
                                              []
                                              (R "c0")
                                          ]
                                          (R "r_nat2")
                                          [ .ifI64 (R "r_str") (R "is_str")
                                              [ .ops
                                                  (stLoadConst (R "originalSid") K_STR_CID 290 ++
                                                   stLoadConst (R "litMode") K_EXPORT_MASK 295 ++
                                                   [ .cmpi64 (R "litStream") .ugt (R "litMode") (R "c0")
                                                   , .selectI64 (R "scid") (R "litStream") (R "b") (R "originalSid")
                                                   , .cmpi64 (R "hs") .ugt (R "scid") (R "c0") ])
                                              , .ifI64 (R "r_str2") (R "hs")
                                                  [ .ops [ .callI64 (R "ret_str") "tlean_k_rebuild" [R "st", R "c2", R "scid", R "c0", R "c0"] ] ]
                                                  (R "ret_str")
                                                  []
                                                  (R "c0")
                                              ]
                                              (R "r_str2")
                                              [ .ifI64 (R "r_proj") (R "is_proj")
                                                  [ .ops
                                                      ([ .callI64 (R "ts") "tlean_k_infer_type" [R "st", R "c", R "f1"]
                                                       , .callI64 (R "tsw") "tlean_k_whnf" [R "st", R "ts", R "f128_k"]
                                                       , .constI64 (R "projectionCap") projectionParamCapacity
                                                       ])
                                                  , .whileI64 "pspw" [R "tsw", R "c0"]
                                                      [R "pcur", R "pcnt"]
                                                      (stLoadArr (R "ptg") OFF_E_TAG (R "pcur") 300 ++
                                                       [ .cmpi64 (R "pis_app") .eq (R "ptg") (R "c3")
                                                       , .cmpi64 (R "pcnt_ok") .ult (R "pcnt") (R "projectionCap")
                                                       , .andi1 (R "psp_go") (R "pis_app") (R "pcnt_ok")
                                                       ])
                                                      (R "psp_go")
                                                      [R "bpcur", R "bpcnt"]
                                                      (stLoadArr (R "bpfn") OFF_E_A (R "bpcur") 305 ++
                                                       stLoadArr (R "bparg") OFF_E_B (R "bpcur") 310 ++
                                                       stStoreArr OFF_WORK_A (R "bpcnt") (R "bparg") 315 ++
                                                       [ .addi64 (R "bpcnt1") (R "bpcnt") (R "c1") ])
                                                      [R "bpfn", R "bpcnt1"]
                                                  , .ops
                                                      [ .constI64 (R "ccap_ip") C_CAP
                                                      , .cmpi64 (R "a_in_ip") .ult (R "a") (R "ccap_ip")
                                                      ]
                                                  , .ifI64 (R "r_pin_ip") (R "a_in_ip")
                                                      [ .ops
                                                          (stLoadArr (R "hd_tg") OFF_E_TAG (.proj "pspw" 0) 320 ++
                                                           stLoadArr (R "hd_cid") OFF_E_A (.proj "pspw" 0) 325 ++
                                                           stLoadArr (R "hd_lvls") OFF_E_B (.proj "pspw" 0) 330 ++
                                                           stLoadArr (R "is_st") OFF_C_STRUCT (R "a") 335 ++
                                                           stLoadArr (R "sflds") OFF_C_SFIELDS (R "a") 340 ++
                                                           stLoadArr (R "sprop") OFF_C_ISPROP (R "a") 345 ++
                                                           stLoadArr (R "ind_np") OFF_C_IND_NP (R "a") 350 ++
                                                           stLoadArr (R "uparms") OFF_C_UPARAMS (R "a") 355 ++
                                                           [ .callI64 (R "nflds") "tlean_k_pool_len" [R "st", R "sflds"]
                                                           , .callI64 (R "fty") "tlean_k_pool_nth" [R "st", R "sflds", R "b"]
                                                           , .cmpi64 (R "st1") .eq (R "is_st") (R "c1")
                                                           , .cmpi64 (R "fbnd") .ult (R "b") (R "nflds")
                                                           , .cmpi64 (R "fty_nz") .ugt (R "fty") (R "c0")
                                                           , .cmpi64 (R "ts_nz") .ugt (R "ts") (R "c0")
                                                           , .cmpi64 (R "hd_cst") .eq (R "hd_tg") (R "c2")
                                                           , .cmpi64 (R "hd_eq") .eq (R "hd_cid") (R "a")
                                                           , .cmpi64 (R "np_eq") .eq (.proj "pspw" 1) (R "ind_np")
                                                           , .andi1 (R "pj1") (R "st1") (R "fbnd")
                                                           , .andi1 (R "pj2") (R "fty_nz") (R "ts_nz")
                                                           , .andi1 (R "pj3") (R "hd_cst") (R "hd_eq")
                                                           , .andi1 (R "pj12") (R "pj1") (R "pj2")
                                                           , .andi1 (R "pj34") (R "pj3") (R "np_eq")
                                                           , .andi1 (R "pj_ok") (R "pj12") (R "pj34")
                                                           ])
                                                      , .ifI64 (R "r_pj2") (R "pj_ok")
                                                      [ .ops
                                                          [ .callI64 (R "fty_sub") "tlean_k_e_subst_u" [R "st", R "fty", R "uparms", R "hd_lvls", R "termDepth"]
                                                          ]
                                                      , .whileI64 "pinst" [(.proj "pspw" 1), R "fty_sub"]
                                                          [R "pi", R "pfty"]
                                                          [ .cmpi64 (R "pi_gt0") .ugt (R "pi") (R "c0") ]
                                                          (R "pi_gt0")
                                                          [R "bpi", R "bpfty"]
                                                          ([ .subi64 (R "k_idx") (R "bpi") (R "c1") ] ++
                                                           stLoadArr (R "parg") OFF_WORK_A (R "k_idx") 360 ++
                                                           [ .addi64 (R "inst_idx") (R "b") (R "k_idx")
                                                           , .callI64 (R "npfty") "tlean_k_e_inst" [R "st", R "bpfty", R "parg", R "inst_idx", R "termDepth"]
                                                           ])
                                                          [R "k_idx", R "npfty"]
                                                      , .whileI64 "pjinst" [R "c0", (.proj "pinst" 1)]
                                                          [R "pj", R "pjfty"]
                                                          [ .cmpi64 (R "pj_lt") .ult (R "pj") (R "b") ]
                                                          (R "pj_lt")
                                                          [R "bpj", R "bpjfty"]
                                                          [ .subi64 (R "bm1") (R "b") (R "c1")
                                                          , .subi64 (R "pj_iidx") (R "bm1") (R "bpj")
                                                          , .callI64 (R "pje") "tlean_k_rebuild" [R "st", R "c9", R "a", R "bpj", R "c"]
                                                          , .callI64 (R "npjfty") "tlean_k_e_inst" [R "st", R "bpjfty", R "pje", R "pj_iidx", R "termDepth"]
                                                          , .addi64 (R "bpj1") (R "bpj") (R "c1")
                                                          ]
                                                          [R "bpj1", R "npjfty"]
                                                      , .ops
                                                          [ .cmpi64 (R "sp_z") .eq (R "sprop") (R "c0")
                                                          ]
                                                      , .ifI64 (R "r_pj3") (R "sp_z")
                                                          []
                                                          (.proj "pjinst" 1)
                                                          [ .ops
                                                              ([ .callI64 (R "ftys") "tlean_k_infer_type" [R "st", (.proj "pjinst" 1), R "f1"]
                                                               , .callI64 (R "ftysw") "tlean_k_whnf" [R "st", R "ftys", R "f128_k"]
                                                               ] ++
                                                               stLoadArr (R "fstg") OFF_E_TAG (R "ftysw") 370 ++
                                                               stLoadArr (R "fsu") OFF_E_A (R "ftysw") 375 ++
                                                               [ .cmpi64 (R "fs_srt") .eq (R "fstg") (R "c1")
                                                               , .callI64 (R "fs_z") "tlean_k_u_is_zero" [R "st", R "fsu", R "f32"]
                                                               , .cmpi64 (R "fs_z1") .eq (R "fs_z") (R "c1")
                                                               , .andi1 (R "prop_ok") (R "fs_srt") (R "fs_z1")
                                                               , .selectI64 (R "ret_pj") (R "prop_ok") (.proj "pjinst" 1) (R "c0")
                                                               ])
                                                          ]
                                                          (R "ret_pj")
                                                      ]
                                                      (R "r_pj3")
                                                      []
                                                      (R "c0")
                                                  ]
                                                  (R "r_pj2")
                                                  []
                                                  (R "c0")
                                                      ]
                                                      (R "r_pin_ip")
                                                      []
                                                      (R "c0")
                                              ]
                                              (R "r_proj")
                                          ]
                                          (R "r_str")
                                      ]
                                      (R "r_nat")
                                  ]
                                  (R "r_let")
                              ]
                              (R "r_pi")
                          ]
                          (R "r_lam")
                      ]
                      (R "r_app")
                  ]
                  (R "r_const")
              ]
              (R "r_sort_in")
              ]
              (R "r_sort")
              , .ops
                  (stLoadConst (R "commitMark") K_COMMITTED_MARK 465 ++
                   [ .cmpi64 (R "rb_nz") .ugt (R "r_bv") (R "c0")
                   , .cmpi64 (R "e_lt_mark") .ult (R "e") (R "commitMark")
                   , .cmpi64 (R "ty_lt_mark") .ult (R "r_bv") (R "commitMark")
                   , .cmpi64 (R "is_root_ep") .eq (R "epoch") (R "savedEpoch")
                   , .andi1 (R "both_lt_mark") (R "e_lt_mark") (R "ty_lt_mark")
                   , .andi1 (R "ty_perm0") (R "both_lt_mark") (R "is_root_ep")
                   ] ++
                   readHasFVar (R "r_bv") (R "ty_r_fv") 490 ++
                   [ .cmpi64 (R "ty_r_nfv") .eq (R "ty_r_fv") (R "c0")
                   , .andi1 (R "ty_nfv") (R "noFvAtExpr") (R "ty_r_nfv")
                   , .andi1 (R "ty_is_perm") (R "ty_perm0") (R "ty_nfv")
                   , .selectI64 (R "store_epoch") (R "ty_is_perm") (R "c1") (R "epoch")
                   , .andi1 (R "do_st") (R "can_memo") (R "rb_nz")
                   ])
              , .ifI64 (R "st_d") (R "do_st")
                  [ .ops storeTypeMemo ]
                  (R "c1") [] (R "c0")
              ]
              (R "r_bv")
          ]
          (R "memo_res")
          ]
          (R "fr_res")
          []
          (R "c0")
      ]
    retVal := R "res"
  }

/-- Unchecked fast type inference (`infer_only`) with zero `tlean_k_is_def_eq` calls, for proof-irrelevance checks. -/
def lowerKernelInferTypeFast : MLIRFunc :=
  { name := "tlean_k_infer_type_fast"
    params := [(R "st", .ptr), (R "e", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c9") 9
          , .constI64 (R "if_c16") 16
          , .constI64 (R "f32") 32
          , .constI64 (R "f128_k") 128
          , .constI64 (R "termDepth") streamTermDepth
          , .constI64 (R "ecap") E_CAP
          , .cmpi64 (R "has_f") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "ez") .ugt (R "e") (R "c0")
          , .andi1 (R "go") (R "has_f") (R "ez")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              readTypeMemo
          , .ifI64 (R "memo_res") (R "memo_hit")
              [ .ops [ .selectI64 (R "ifm_open_i") (R "sharedStamp") (R "c0") (R "c1")
                     , .cmpi64 (R "ifm_open") .eq (R "ifm_open_i") (R "c1") ]
              , .ifI64 (R "ifm_done") (R "ifm_open")
                  [ .ops (raiseCtxMaxRead (R "m_ctx") 17540) ]
                  (R "c1") [] (R "c0") ]
              (R "m_val")
              [ .ops
                  ([ .cmpi64 (R "if_f_lt16") .ult (R "fuel") (R "if_c16")
                   , .selectI64 (R "if_can_ci") (R "if_f_lt16") (R "c0") (R "c1")
                   , .cmpi64 (R "if_can_c") .eq (R "if_can_ci") (R "c1")
                   , .constI64 (R "if_h1") 2654435761
                   , .constI64 (R "memo_full") IF_MASK
                   , .constI64 (R "memo_base") K_EXPORT_MASK
                   , .gepI64 (R "memo_addr") (R "st") (R "memo_base")
                   , .loadI64Ptr (R "memo_limit") (R "memo_addr")
                   , .constI64 (R "memo_zero") 0
                   , .cmpi64 (R "memo_fixed") .eq (R "memo_limit") (R "memo_zero")
                   , .andi64 (R "memo_prefix") (R "memo_limit") (R "memo_full")
                   , .selectI64 (R "if_mask") (R "memo_fixed") (R "memo_full") (R "memo_prefix")
                   , .shrui64 (R "if_mask2") (R "if_mask") (R "c1")
                   , .mulI64 (R "if_m1") (R "e") (R "if_h1")
                   , .andi64 (R "if_bucket") (R "if_m1") (R "if_mask2")
                   , .shli64 (R "if_slot0") (R "if_bucket") (R "c1")
                   ] ++
                   stLoadConst (R "if_gen") K_SU_GEN 500 ++
                   [ .constI64 (R "memoRowWidth") resultWords
                   , .mulI64 (R "if_row0") (R "if_slot0") (R "memoRowWidth")
                   , .addi64 (R "if_row1") (R "if_row0") (R "memoRowWidth") ] ++
                   stLoadArr (R "if_ce0") OFF_IF_E (R "if_row0") 510 ++
                   stLoadArr (R "if_cgn0") OFF_IF_GEN (R "if_row0") 520 ++
                   stLoadArr (R "if_crs0") OFF_IF_RES (R "if_row0") 530 ++
                   stLoadArr (R "if_ce1") OFF_IF_E (R "if_row1") 1510 ++
                   stLoadArr (R "if_cgn1") OFF_IF_GEN (R "if_row1") 1520 ++
                   stLoadArr (R "if_crs1") OFF_IF_RES (R "if_row1") 1530 ++
                   [ .cmpi64 (R "if_gnz") .ugt (R "if_gen") (R "c0")
                   , .mulI64 (R "if_epoch") (R "epoch") (R "radix")
                   , .addi64 (R "if_key") (R "if_epoch") (R "e")
                   , .mulI64 (R "if_root_ep") (R "savedEpoch") (R "radix")
                   , .addi64 (R "if_root_key") (R "if_root_ep") (R "e")
                   , .addi64 (R "if_perm_key") (R "radix") (R "e")
                   , .andi1 (R "if_a0") (R "can_memo") (R "if_can_c")
                   , .andi1 (R "if_a1") (R "if_a0") (R "if_gnz")
                   , .cmpi64 (R "if_hg0_cur") .eq (R "if_cgn0") (R "if_gen")
                   , .cmpi64 (R "if_he0_cur") .eq (R "if_ce0") (R "if_key")
                   , .cmpi64 (R "if_he0_rt") .eq (R "if_ce0") (R "if_root_key")
                   , .ori1 (R "if_he0_ok") (R "if_he0_cur") (R "if_he0_rt")
                   , .andi1 (R "if_cur0") (R "if_hg0_cur") (R "if_he0_ok")
                   , .cmpi64 (R "if_hg0_pm") .eq (R "if_cgn0") (R "c1")
                   , .cmpi64 (R "if_he0_pm") .eq (R "if_ce0") (R "if_perm_key")
                   , .andi1 (R "if_pm0") (R "if_hg0_pm") (R "if_he0_pm")
                   , .andi1 (R "if_pm0_ok") (R "if_pm0") (R "sharedStamp")
                   , .ori1 (R "if_a20") (R "if_cur0") (R "if_pm0_ok")
                   , .andi64 (R "if_val0") (R "if_crs0") (R "mask32")
                   , .cmpi64 (R "if_hr0") .ugt (R "if_val0") (R "c0")
                   , .andi1 (R "if_a30") (R "if_a1") (R "if_a20")
                   , .andi1 (R "if_hit0") (R "if_a30") (R "if_hr0")
                   , .cmpi64 (R "if_hg1_cur") .eq (R "if_cgn1") (R "if_gen")
                   , .cmpi64 (R "if_he1_cur") .eq (R "if_ce1") (R "if_key")
                   , .cmpi64 (R "if_he1_rt") .eq (R "if_ce1") (R "if_root_key")
                   , .ori1 (R "if_he1_ok") (R "if_he1_cur") (R "if_he1_rt")
                   , .andi1 (R "if_cur1") (R "if_hg1_cur") (R "if_he1_ok")
                   , .cmpi64 (R "if_hg1_pm") .eq (R "if_cgn1") (R "c1")
                   , .cmpi64 (R "if_he1_pm") .eq (R "if_ce1") (R "if_perm_key")
                   , .andi1 (R "if_pm1") (R "if_hg1_pm") (R "if_he1_pm")
                   , .andi1 (R "if_pm1_ok") (R "if_pm1") (R "sharedStamp")
                   , .ori1 (R "if_a21") (R "if_cur1") (R "if_pm1_ok")
                   , .andi64 (R "if_val1") (R "if_crs1") (R "mask32")
                   , .cmpi64 (R "if_hr1") .ugt (R "if_val1") (R "c0")
                   , .andi1 (R "if_a31") (R "if_a1") (R "if_a21")
                   , .andi1 (R "if_hit1") (R "if_a31") (R "if_hr1")
                   , .ori1 (R "if_hit") (R "if_hit0") (R "if_hit1")
                   , .selectI64 (R "if_crs_raw") (R "if_hit0") (R "if_crs0") (R "if_crs1")
                   , .andi64 (R "if_crs") (R "if_crs_raw") (R "mask32")
                   , .shrui64 (R "if_hit_max") (R "if_crs_raw") (R "shift32")
                   ])
              , .ifI64 (R "ifcache") (R "if_hit")
                  [ .ops [ .cmpi64 (R "if_hm_nz") .ugt (R "if_hit_max") (R "c0") ]
                  , .ifI64 (R "if_hm_done") (R "if_hm_nz")
                      [ .ops (raiseCtxMaxRead (R "if_hit_max") 17560) ]
                      (R "c1") [] (R "c0") ]
                  (R "if_crs")
                  [ .ops [ .cmpi64 (R "if_has_ctx") .ugt (R "m_ctx") (R "c0") ]
                  , .ifI64 (R "if_prev_max") (R "if_has_ctx")
                      [ .ops
                          (stLoadConst (R "if_pm_v") K_CTX_MAX_READ 17575 ++
                           stStoreConst K_CTX_MAX_READ (R "c0") 17580) ]
                      (R "if_pm_v") [] (R "c0")
                  , .ops
                      ([ .subi64 (R "f1") (R "fuel") (R "c1")
                       , .constI64 (R "tmask_if") E_TAG_MASK
                       , .andi64 (R "tg") (R "memo_word0") (R "tmask_if") ] ++
                   stLoadArr (R "a") OFF_E_A (R "e") 20 ++
                   stLoadArr (R "b") OFF_E_B (R "e") 30 ++
                   stLoadArr (R "c") OFF_E_C (R "e") 40 ++
                   lowerNatTag (R "tg") (R "c7") (R "is_nat") 16000 ++
                   [ .cmpi64 (R "is_bv") .eq (R "tg") (R "c0")
                   , .cmpi64 (R "is_sort") .eq (R "tg") (R "c1")
                   , .cmpi64 (R "is_const") .eq (R "tg") (R "c2")
                   , .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
                   , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
                   , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
                   , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
                   , .cmpi64 (R "is_str") .eq (R "tg") (R "c8")
                   , .cmpi64 (R "is_proj") .eq (R "tg") (R "c9")
                   , .constI64 (R "fvarTag_if") E_FVAR_TAG
                   , .cmpi64 (R "is_fvar") .eq (R "tg") (R "fvarTag_if")
                   ])
              , .ifI64 (R "r_bv") (R "is_bv")
                  [ .ops
                      (stLoadConst (R "clen") K_CTX_LEN 50 ++
                       [ .cmpi64 (R "bv_ok") .ult (R "a") (R "clen") ])
                  , .ifI64 (R "r_bv2") (R "bv_ok")
                      [ .ops
                          ([ .subi64 (R "cidx1") (R "clen") (R "c1")
                           , .subi64 (R "cidx") (R "cidx1") (R "a")
                           , .addi64 (R "bv_need") (R "cidx") (R "c1")
                           , .addi64 (R "sh") (R "a") (R "c1")
                           ] ++
                           raiseCtxMaxRead (R "bv_need") 17500 ++
                           stLoadArr (R "bty") OFF_CTX_TY (R "cidx") 60 ++
                           [ .callI64 (R "bty_l") "tlean_k_e_lift" [R "st", R "bty", R "c0", R "sh", R "termDepth"] ])
                      ]
                      (R "bty_l")
                      [ .ops
                          ([ .cmpi64 (R "cl_pos") .ugt (R "clen") (R "c0")
                           , .selectI64 (R "oob_need") (R "cl_pos") (R "c1") (R "c0") ] ++
                           raiseCtxMaxRead (R "oob_need") 17520) ]
                      (R "c0")
                  ]
                  (R "r_bv2")
                  [ .ifI64 (R "r_sort") (R "is_fvar")
                      [ .ops
                          [ .constI64 (R "fcap_if") FVAR_CAP
                          , .cmpi64 (R "fv_pos") .ugt (R "a") (R "c0")
                          , .cmpi64 (R "fv_cap") .ult (R "a") (R "fcap_if")
                          , .andi1 (R "fv_ok") (R "fv_pos") (R "fv_cap")
                          ]
                      , .ifI64 (R "r_fvar2") (R "fv_ok")
                          [ .ops (stLoadArr (R "fv_ty") OFF_FVAR_TY (R "a") 65) ]
                          (R "fv_ty")
                          []
                          (R "c0")
                      ]
                      (R "r_fvar2")
                      [ .ifI64 (R "r_sort_in") (R "is_sort")
                      [ .ops
                          [ .callI64 (R "su") "tlean_k_rebuild_level" [R "st", R "c1", R "a", R "c0"]
                          , .callI64 (R "se") "tlean_k_rebuild" [R "st", R "c1", R "su", R "c0", R "c0"]
                          ]
                      ]
                      (R "se")
                      [ .ifI64 (R "r_const") (R "is_const")
                          [ .ops
                              [ .constI64 (R "ccap_ic") C_CAP
                              , .cmpi64 (R "a_in_ic") .ult (R "a") (R "ccap_ic")
                              ]
                          , .ifI64 (R "r_cin_ic") (R "a_in_ic")
                              [ .ops
                                  (stLoadArr (R "cd") OFF_C_DEF (R "a") 70 ++
                                   stLoadArr (R "cty") OFF_C_TY (R "a") 80 ++
                                   stLoadArr (R "cup") OFF_C_UPARAMS (R "a") 90 ++
                                   stLoadArr (R "cnp") OFF_C_NPARAMS (R "a") 100 ++
                                   [ .callI64 (R "lnp") "tlean_k_pool_len" [R "st", R "b"]
                                   , .cmpi64 (R "c_nz") .ugt (R "cd") (R "c0")
                                   , .cmpi64 (R "np_eq") .eq (R "lnp") (R "cnp")
                                   , .andi1 (R "cok") (R "c_nz") (R "np_eq")
                                   ])
                              , .ifI64 (R "r_cst2") (R "cok")
                                  [ .ops
                                      [ .callI64 (R "csub") "tlean_k_e_subst_u" [R "st", R "cty", R "cup", R "b", R "termDepth"]
                                      ]
                                  ]
                                  (R "csub")
                                  []
                                  (R "c0")
                              ]
                              (R "r_cst2")
                              []
                              (R "c0")
                          ]
                          (R "r_cin_ic")
                          [ .ifI64 (R "r_app") (R "is_app")
                              [ .ops
                                  (stLoadArr (R "prefixTag") OFF_E_TAG (R "a") 8100 ++
                                   [ .cmpi64 (R "manyArgs") .eq (R "prefixTag") (R "c3")
                                   , .andi1 (R "useRecovery") (R "plainStream") (R "manyArgs") ])
                              , .ifI64 (R "recovered") (R "useRecovery")
                                  [ .ops [ .callI64 (R "fastType") "tlean_k_recover_spine" [R "st", R "e", R "fuel"] ] ]
                                  (R "fastType")
                                  [ .ops
                                      [ .callI64 (R "tf") "tlean_k_infer_type_fast" [R "st", R "a", R "f1"]
                                      , .cmpi64 (R "tfp") .ugt (R "tf") (R "c0")
                                      ]
                                  , .ifI64 (R "r_app2") (R "tfp")
                                      (whnfIfNotTag (R "tf") 5 (R "f128_k") (R "tfw") 19210 ++
                                       [ .ops
                                          (stLoadArr (R "ftg") OFF_E_TAG (R "tfw") 110 ++
                                           stLoadArr (R "fcod") OFF_E_B (R "tfw") 130 ++
                                           [ .cmpi64 (R "is_fpi") .eq (R "ftg") (R "c5") ])
                                      , .ifI64 (R "r_app3") (R "is_fpi")
                                          [ .ops
                                              (readScopeCode (R "fcod") (R "fcod_sc") 135 ++
                                               [ .cmpi64 (R "fcod_cl") .eq (R "fcod_sc") (R "c1") ])
                                          , .ifI64 (R "ret_pi") (R "fcod_cl")
                                              [] (R "fcod")
                                              [ .ops [ .callI64 (R "ret_pi_i") "tlean_k_e_inst" [R "st", R "fcod", R "b", R "c0", R "termDepth"] ] ]
                                              (R "ret_pi_i")
                                          ]
                                          (R "ret_pi")
                                          []
                                          (R "c0")
                                      ])
                                      (R "r_app3")
                                      []
                                      (R "c0")
                                  ]
                                  (R "r_app2")
                              ]
                              (R "recovered")
                              [ .ifI64 (R "r_lam") (R "is_lam")
                                  [ .ifI64 (R "r_lam_fv") (R "m_c0")
                                      [ .ops [ .callI64 (R "ret_lam_fv") "tlean_k_infer_lam_fv_fast" [R "st", R "e", R "a", R "b", R "c", R "fuel"] ] ]
                                      (R "ret_lam_fv")
                                      [ .ops
                                          (stLoadConst (R "clen2") K_CTX_LEN 150 ++
                                           [ .constI64 (R "ctxcap") CTX_CAP
                                           , .cmpi64 (R "cok2") .ult (R "clen2") (R "ctxcap") ])
                                      , .ifI64 (R "r_lam_ctx") (R "cok2")
                                          [ .ops
                                              (pushKernelBinder (R "clen2") (R "a") 160 ++
                                               [ .addi64 (R "clen2p") (R "clen2") (R "c1") ] ++
                                               stStoreConst K_CTX_LEN (R "clen2p") 170 ++
                                               [ .callI64 (R "tbod_c") "tlean_k_infer_type_fast" [R "st", R "b", R "f1"] ] ++
                                               stStoreConst K_CTX_LEN (R "clen2") 180 ++
                                               [ .cmpi64 (R "tb_ok_c") .ugt (R "tbod_c") (R "c0") ])
                                          , .ifI64 (R "r_lam3_c") (R "tb_ok_c")
                                              [ .ops [ .callI64 (R "ret_lam_c") "tlean_k_rebuild" [R "st", R "c5", R "a", R "tbod_c", R "c"] ] ]
                                              (R "ret_lam_c")
                                              []
                                              (R "c0")
                                          ]
                                          (R "r_lam3_c")
                                          []
                                          (R "c0")
                                      ]
                                      (R "r_lam_ctx")
                                  ]
                                  (R "r_lam_fv")
                                  [ .ifI64 (R "r_pi") (R "is_pi")
                                      [ .ifI64 (R "r_pi_fv") (R "m_c0")
                                          [ .ops [ .callI64 (R "ret_pi2_fv") "tlean_k_infer_pi_fv_fast" [R "st", R "e", R "a", R "b", R "fuel"] ] ]
                                          (R "ret_pi2_fv")
                                          [ .ops
                                              ([ .callI64 (R "pdom") "tlean_k_infer_type_fast" [R "st", R "a", R "f1"]
                                               , .callI64 (R "pdomw") "tlean_k_whnf" [R "st", R "pdom", R "f128_k"]
                                               ] ++
                                               stLoadArr (R "pdtg") OFF_E_TAG (R "pdomw") 190 ++
                                               stLoadArr (R "u1") OFF_E_A (R "pdomw") 200 ++
                                               [ .cmpi64 (R "pd_srt") .eq (R "pdtg") (R "c1")
                                               , .cmpi64 (R "pd_nz") .ugt (R "pdom") (R "c0")
                                               , .andi1 (R "pok") (R "pd_srt") (R "pd_nz")
                                               ])
                                          , .ifI64 (R "r_pi2") (R "pok")
                                              [ .ops
                                                  (stLoadConst (R "clen3") K_CTX_LEN 210 ++
                                                   [ .constI64 (R "ctxcap2") CTX_CAP
                                                   , .cmpi64 (R "cok3") .ult (R "clen3") (R "ctxcap2") ])
                                              , .ifI64 (R "r_pi_ctx") (R "cok3")
                                                  [ .ops
                                                      (pushKernelBinder (R "clen3") (R "a") 220 ++
                                                       [ .addi64 (R "clen3p") (R "clen3") (R "c1") ] ++
                                                       stStoreConst K_CTX_LEN (R "clen3p") 230 ++
                                                       [ .callI64 (R "pbod_c") "tlean_k_infer_type_fast" [R "st", R "b", R "f1"]
                                                       , .callI64 (R "pbodw_c") "tlean_k_whnf" [R "st", R "pbod_c", R "f128_k"] ] ++
                                                       stStoreConst K_CTX_LEN (R "clen3") 240 ++
                                                       stLoadArr (R "pbtg_c") OFF_E_TAG (R "pbodw_c") 250 ++
                                                       stLoadArr (R "u2_c") OFF_E_A (R "pbodw_c") 260 ++
                                                       [ .cmpi64 (R "pb_srt_c") .eq (R "pbtg_c") (R "c1")
                                                       , .cmpi64 (R "pb_nz_c") .ugt (R "pbod_c") (R "c0")
                                                       , .andi1 (R "pb_ok_c") (R "pb_srt_c") (R "pb_nz_c") ])
                                                  , .ifI64 (R "r_pi3_c") (R "pb_ok_c")
                                                      [ .ops
                                                          [ .callI64 (R "uim_c") "tlean_k_pi_level" [R "st", R "u1", R "u2_c"]
                                                          , .callI64 (R "ret_pi2_c") "tlean_k_rebuild" [R "st", R "c1", R "uim_c", R "c0", R "c0"]
                                                          ]
                                                      ]
                                                      (R "ret_pi2_c")
                                                      []
                                                      (R "c0")
                                                  ]
                                                  (R "r_pi3_c")
                                                  []
                                                  (R "c0")
                                              ]
                                              (R "r_pi_ctx")
                                              []
                                              (R "c0")
                                          ]
                                          (R "r_pi2")
                                      ]
                                      (R "r_pi_fv")
                                      [ .ifI64 (R "r_let") (R "is_let")
                                          [ .ifI64 (R "r_let_fv") (R "m_c0")
                                              (lowerInferLetFv "tlean_k_infer_type_fast" false)
                                              (R "ret_let_in")
                                              [ .ops
                                                  [ .callI64 (R "zbod") "tlean_k_e_inst" [R "st", R "c", R "b", R "c0", R "termDepth"]
                                                  , .callI64 (R "ret_let_c") "tlean_k_infer_type_fast" [R "st", R "zbod", R "f1"]
                                                  ]
                                              ]
                                              (R "ret_let_c")
                                          ]
                                          (R "r_let_fv")
                                          [ .ifI64 (R "r_nat") (R "is_nat")
                                              [ .ops
                                                  (stLoadConst (R "ncid") K_NAT_CID 280 ++
                                                   [ .cmpi64 (R "hn") .ugt (R "ncid") (R "c0") ])
                                              , .ifI64 (R "r_nat2") (R "hn")
                                                  [ .ops [ .callI64 (R "ret_nat") "tlean_k_rebuild" [R "st", R "c2", R "ncid", R "c0", R "c0"] ] ]
                                                  (R "ret_nat")
                                                  []
                                                  (R "c0")
                                              ]
                                              (R "r_nat2")
                                              [ .ifI64 (R "r_str") (R "is_str")
                                                  [ .ops
                                                      (stLoadConst (R "originalSid") K_STR_CID 290 ++
                                                       stLoadConst (R "litMode") K_EXPORT_MASK 295 ++
                                                       [ .cmpi64 (R "litStream") .ugt (R "litMode") (R "c0")
                                                       , .selectI64 (R "scid") (R "litStream") (R "b") (R "originalSid")
                                                       , .cmpi64 (R "hs") .ugt (R "scid") (R "c0") ])
                                                  , .ifI64 (R "r_str2") (R "hs")
                                                      [ .ops [ .callI64 (R "ret_str") "tlean_k_rebuild" [R "st", R "c2", R "scid", R "c0", R "c0"] ] ]
                                                      (R "ret_str")
                                                      []
                                                      (R "c0")
                                                  ]
                                                  (R "r_str2")
                                                  [ .ifI64 (R "r_proj") (R "is_proj")
                                                      [ .ops
                                                          ([ .callI64 (R "ts") "tlean_k_infer_type_fast" [R "st", R "c", R "f1"]
                                                           , .callI64 (R "tsw") "tlean_k_whnf" [R "st", R "ts", R "f128_k"]
                                                           , .constI64 (R "projectionCap") projectionParamCapacity
                                                           ])
                                                      , .whileI64 "pspw" [R "tsw", R "c0"]
                                                          [R "pcur", R "pcnt"]
                                                          (stLoadArr (R "ptg") OFF_E_TAG (R "pcur") 300 ++
                                                           [ .cmpi64 (R "pis_app") .eq (R "ptg") (R "c3")
                                                           , .cmpi64 (R "pcnt_ok") .ult (R "pcnt") (R "projectionCap")
                                                           , .andi1 (R "psp_go") (R "pis_app") (R "pcnt_ok")
                                                           ])
                                                          (R "psp_go")
                                                          [R "bpcur", R "bpcnt"]
                                                          (stLoadArr (R "bpfn") OFF_E_A (R "bpcur") 305 ++
                                                           stLoadArr (R "bparg") OFF_E_B (R "bpcur") 310 ++
                                                           stStoreArr OFF_WORK_A (R "bpcnt") (R "bparg") 315 ++
                                                           [ .addi64 (R "bpcnt1") (R "bpcnt") (R "c1") ])
                                                          [R "bpfn", R "bpcnt1"]
                                                      , .ops
                                                          [ .constI64 (R "ccap_ip") C_CAP
                                                          , .cmpi64 (R "a_in_ip") .ult (R "a") (R "ccap_ip")
                                                          ]
                                                      , .ifI64 (R "r_pin_ip") (R "a_in_ip")
                                                          [ .ops
                                                              (stLoadArr (R "hd_tg") OFF_E_TAG (.proj "pspw" 0) 320 ++
                                                               stLoadArr (R "hd_cid") OFF_E_A (.proj "pspw" 0) 325 ++
                                                               stLoadArr (R "hd_lvls") OFF_E_B (.proj "pspw" 0) 330 ++
                                                               stLoadArr (R "is_st") OFF_C_STRUCT (R "a") 335 ++
                                                               stLoadArr (R "sflds") OFF_C_SFIELDS (R "a") 340 ++
                                                               stLoadArr (R "ind_np") OFF_C_IND_NP (R "a") 350 ++
                                                               stLoadArr (R "uparms") OFF_C_UPARAMS (R "a") 355 ++
                                                               [ .callI64 (R "nflds") "tlean_k_pool_len" [R "st", R "sflds"]
                                                               , .callI64 (R "fty") "tlean_k_pool_nth" [R "st", R "sflds", R "b"]
                                                               , .cmpi64 (R "st1") .eq (R "is_st") (R "c1")
                                                               , .cmpi64 (R "fbnd") .ult (R "b") (R "nflds")
                                                               , .cmpi64 (R "fty_nz") .ugt (R "fty") (R "c0")
                                                               , .cmpi64 (R "ts_nz") .ugt (R "ts") (R "c0")
                                                               , .cmpi64 (R "hd_cst") .eq (R "hd_tg") (R "c2")
                                                               , .cmpi64 (R "hd_eq") .eq (R "hd_cid") (R "a")
                                                               , .cmpi64 (R "np_eq") .eq (.proj "pspw" 1) (R "ind_np")
                                                               , .andi1 (R "pj1") (R "st1") (R "fbnd")
                                                               , .andi1 (R "pj2") (R "fty_nz") (R "ts_nz")
                                                               , .andi1 (R "pj3") (R "hd_cst") (R "hd_eq")
                                                               , .andi1 (R "pj12") (R "pj1") (R "pj2")
                                                               , .andi1 (R "pj34") (R "pj3") (R "np_eq")
                                                               , .andi1 (R "pj_ok") (R "pj12") (R "pj34")
                                                               ])
                                                          , .ifI64 (R "r_pj2") (R "pj_ok")
                                                              [ .ops
                                                                  [ .callI64 (R "fty_sub") "tlean_k_e_subst_u" [R "st", R "fty", R "uparms", R "hd_lvls", R "termDepth"]
                                                                  ]
                                                              , .whileI64 "pinst" [(.proj "pspw" 1), R "fty_sub"]
                                                                  [R "pi", R "pfty"]
                                                                  [ .cmpi64 (R "pi_gt0") .ugt (R "pi") (R "c0") ]
                                                                  (R "pi_gt0")
                                                                  [R "bpi", R "bpfty"]
                                                                  ([ .subi64 (R "k_idx") (R "bpi") (R "c1") ] ++
                                                                   stLoadArr (R "parg") OFF_WORK_A (R "k_idx") 360 ++
                                                                   [ .addi64 (R "inst_idx") (R "b") (R "k_idx")
                                                                   , .callI64 (R "npfty") "tlean_k_e_inst" [R "st", R "bpfty", R "parg", R "inst_idx", R "termDepth"]
                                                                   ])
                                                                  [R "k_idx", R "npfty"]
                                                              , .whileI64 "pjinst" [R "c0", (.proj "pinst" 1)]
                                                                  [R "pj", R "pjfty"]
                                                                  [ .cmpi64 (R "pj_lt") .ult (R "pj") (R "b") ]
                                                                  (R "pj_lt")
                                                                  [R "bpj", R "bpjfty"]
                                                                  [ .subi64 (R "bm1") (R "b") (R "c1")
                                                                  , .subi64 (R "pj_iidx") (R "bm1") (R "bpj")
                                                                  , .callI64 (R "pje") "tlean_k_rebuild" [R "st", R "c9", R "a", R "bpj", R "c"]
                                                                  , .callI64 (R "npjfty") "tlean_k_e_inst" [R "st", R "bpjfty", R "pje", R "pj_iidx", R "termDepth"]
                                                                  , .addi64 (R "bpj1") (R "bpj") (R "c1")
                                                                  ]
                                                                  [R "bpj1", R "npjfty"]
                                                              ]
                                                              (.proj "pjinst" 1)
                                                              []
                                                              (R "c0")
                                                          ]
                                                          (R "r_pj2")
                                                          []
                                                          (R "c0")
                                                      ]
                                                      (R "r_pin_ip")
                                                      []
                                                      (R "c0")
                                                  ]
                                                  (R "r_proj")
                                              ]
                                              (R "r_str")
                                          ]
                                          (R "r_nat")
                                      ]
                                      (R "r_let")
                                  ]
                                  (R "r_pi")
                              ]
                              (R "r_lam")
                          ]
                          (R "r_app")
                      ]
                      (R "r_const")
                  ]
                  (R "r_sort_in")
                  ]
                  (R "r_sort")
                  , .ifI64 (R "if_clamped") (R "if_has_ctx")
                      [ .ops
                          (stLoadConst (R "if_cur_max") K_CTX_MAX_READ 17585 ++
                           [ .cmpi64 (R "if_cm_gt") .ugt (R "if_cur_max") (R "m_ctx")
                           , .selectI64 (R "if_cl_v") (R "if_cm_gt") (R "m_ctx") (R "if_cur_max")
                           , .cmpi64 (R "if_cm_p") .ugt (R "if_cl_v") (R "if_prev_max")
                           , .selectI64 (R "if_merged") (R "if_cm_p") (R "if_cl_v") (R "if_prev_max") ] ++
                           stStoreConst K_CTX_MAX_READ (R "if_merged") 17590) ]
                      (R "if_cl_v") [] (R "c0")
                  , .ops
                      (stLoadConst (R "if_kerr") K_ERR 540 ++
                       [ .selectI64 (R "if_eff_max") (R "sharedStamp") (R "c0") (R "if_clamped")
                       , .cmpi64 (R "if_eff_is0") .eq (R "if_eff_max") (R "c0")
                       , .cmpi64 (R "if_comp_ok") .ugt (R "r_bv") (R "c0")
                       , .cmpi64 (R "if_ke0") .eq (R "if_kerr") (R "c0")
                       , .andi1 (R "if_st1") (R "if_a1") (R "if_comp_ok")
                       , .andi1 (R "if_do_st") (R "if_st1") (R "if_ke0")
                       ])
                  , .ifI64 (R "ifcache_miss") (R "if_do_st")
                      [ .ops
                          (stLoadConst (R "if_cm") K_COMMITTED_MARK 545 ++
                           [ .cmpi64 (R "if_e_lt") .ult (R "e") (R "if_cm")
                           , .cmpi64 (R "if_r_lt") .ult (R "r_bv") (R "if_cm")
                           , .cmpi64 (R "if_is_root") .eq (R "epoch") (R "savedEpoch")
                           , .andi1 (R "if_er_lt") (R "if_e_lt") (R "if_r_lt")
                           , .andi1 (R "if_perm0") (R "if_er_lt") (R "if_is_root")
                           ] ++
                           readHasFVar (R "e") (R "if_e_fv") 580 ++
                           readHasFVar (R "r_bv") (R "if_r_fv") 590 ++
                           [ .cmpi64 (R "if_e_nfv") .eq (R "if_e_fv") (R "c0")
                           , .cmpi64 (R "if_r_nfv") .eq (R "if_r_fv") (R "c0")
                           , .andi1 (R "if_nfv") (R "if_e_nfv") (R "if_r_nfv")
                           , .andi1 (R "if_perm") (R "if_perm0") (R "if_nfv")
                           , .selectI64 (R "if_st_gen") (R "if_perm") (R "c1") (R "if_gen")
                           , .selectI64 (R "if_dyn_key") (R "if_eff_is0") (R "if_root_key") (R "if_key")
                           , .selectI64 (R "if_st_key") (R "if_perm") (R "if_perm_key") (R "if_dyn_key")
                           , .shli64 (R "if_max_hi") (R "if_eff_max") (R "shift32")
                           , .ori64 (R "if_packed") (R "if_max_hi") (R "r_bv")
                           , .selectI64 (R "if_st_res") (R "if_perm") (R "r_bv") (R "if_packed") ] ++
                           twoWayRowSelect (R "if_gen") (R "c1") (R "if_cgn0") (R "if_crs0") (R "if_cgn1") (R "if_crs1")
                             (R "if_row0") (R "if_row1") (R "e") (R "if_storeRow") 1540 ++
                           stStoreArr OFF_IF_E (R "if_storeRow") (R "if_st_key") 550 ++
                           stStoreArr OFF_IF_GEN (R "if_storeRow") (R "if_st_gen") 560 ++
                           stStoreArr OFF_IF_RES (R "if_storeRow") (R "if_st_res") 570)
                      ]
                      (R "r_bv")
                      []
                      (R "r_bv")
                  ]
                  (R "ifcache_miss")
              ]
              (R "ifcache")
          ]
          (R "memo_res")
          [ .ops
              (stLoadConst (R "dex_if0") K_DEQ_EXHAUST 9910 ++
               [ .cmpi64 (R "if_f0") .eq (R "fuel") (R "c0")
               , .andi1 (R "if_exh") (R "if_f0") (R "ez")
               , .addi64 (R "dex_if1") (R "dex_if0") (R "c1")
               , .selectI64 (R "dex_if2") (R "if_exh") (R "dex_if1") (R "dex_if0") ] ++
               stStoreConst K_DEQ_EXHAUST (R "dex_if2") 9915) ]
          (R "c0")
      ]
    retVal := R "res"
  }

/-- Open a new visit for each constructor or index. The owner and
    positive family are constant throughout this call. -/
def lowerKernelStartOccurrence : MLIRFunc :=
  { name := "tlean_k_start_occ"
    params := [(R "st", .ptr), (R "owner", .i64), (R "node", .i64), (R "mode", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := stLoadConst (R "last") K_OCC_VISIT 10 ++
      [ .constI64 (R "cap") typeMemoBase
      , .constI64 (R "one") 1
      , .cmpi64 (R "room") .ult (R "last") (R "cap")
      , .addi64 (R "inc") (R "last") (R "one")
      , .selectI64 (R "next") (R "room") (R "inc") (R "last") ] ++
      stStoreConst K_OCC_VISIT (R "next") 20 ++
      [ .callI64 (R "violation") "tlean_k_has_neg_occ"
          [R "st", R "owner", R "node", R "mode", R "fuel"] ]
    retVal := R "violation" }

/-- Store only completed negative traversals that found no occurrence. -/
private def memoOccurrence (visit : List MLIRStmt) : List MLIRStmt :=
  [ .ops
      (stLoadConst (R "visit") K_OCC_VISIT 3000 ++
       [ .constI64 (R "limit") typeMemoBase
       , .constI64 (R "mask") (OCC_CAP - 1)
       , .andi64 (R "slot") (R "e") (R "mask")
       , .cmpi64 (R "live") .ugt (R "visit") (R "c0")
       , .cmpi64 (R "fresh") .ult (R "visit") (R "limit")
       , .cmpi64 (R "negative") .eq (R "mode") (R "c1")
       , .andi1 (R "current") (R "live") (R "fresh")
       , .andi1 (R "eligible") (R "current") (R "negative") ] ++
       stLoadArr (R "saved") OFF_OCC_VISIT (R "slot") 3010 ++
       stLoadArr (R "oldNode") OFF_OCC_NODE (R "slot") 3020 ++
       stLoadArr (R "budget") OFF_OCC_FUEL (R "slot") 3030 ++
       [ .cmpi64 (R "thisVisit") .eq (R "visit") (R "saved")
       , .cmpi64 (R "thisNode") .eq (R "e") (R "oldNode")
       , .cmpi64 (R "thisBudget") .eq (R "fuel") (R "budget")
       , .andi1 (R "present") (R "eligible") (R "thisVisit")
       , .andi1 (R "exact") (R "thisNode") (R "thisBudget")
       , .andi1 (R "memoHit") (R "present") (R "exact") ])
  , .ifI64 (R "answer") (R "memoHit") [] (R "c0")
      (visit ++
       [ .ops [ .cmpi64 (R "valid") .eq (R "res") (R "c0")
              , .andi1 (R "record") (R "eligible") (R "valid") ]
       , .ifI64 (R "savedResult") (R "record")
           [ .ops (stStoreArr OFF_OCC_NODE (R "slot") (R "e") 3040 ++
                   stStoreArr OFF_OCC_FUEL (R "slot") (R "fuel") 3050 ++
                   stStoreArr OFF_OCC_VISIT (R "slot") (R "visit") 3060) ]
           (R "res") [] (R "res") ]) (R "savedResult") ]

/-- Return one for a violation of `positiveAt`, including exhausted fuel.
    The mode distinguishes constructor binders from field binders. -/
def lowerKernelHasNegOcc : MLIRFunc :=
  { name := "tlean_k_has_neg_occ"
    params := [(R "st", .ptr), (R "indCid", .i64), (R "e", .i64), (R "mode", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c5") 5
          , .cmpi64 (R "has_f") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "ez") .ugt (R "e") (R "c0")
          , .andi1 (R "ready") (R "has_f") (R "ez")
          , .constI64 (R "c6") 6
          , .cmpi64 (R "knownMode") .ult (R "mode") (R "c6")
          , .andi1 (R "go") (R "ready") (R "knownMode")
          ] ] ++ memoOccurrence
      [ .ifI64 (R "res") (R "go")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1") ] ++
               stLoadArr (R "tg") OFF_E_TAG (R "e") 10 ++
               stLoadArr (R "a") OFF_E_A (R "e") 20 ++
               stLoadArr (R "b") OFF_E_B (R "e") 30 ++
               stLoadConst (R "active") K_GROUP 2100 ++
               [ .cmpi64 (R "grouped") .ugt (R "active") (R "c0")
               , .cmpi64 (R "is_cst") .eq (R "tg") (R "c2")
               , .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
               , .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
               , .constI64 (R "c4") 4
               , .cmpi64 (R "ctor") .eq (R "mode") (R "c0")
               , .cmpi64 (R "neg1") .eq (R "mode") (R "c1")
               , .cmpi64 (R "field") .eq (R "mode") (R "c2")
               , .cmpi64 (R "head") .eq (R "mode") (R "c3")
               , .ori1 (R "required") (R "ctor") (R "head")
               , .cmpi64 (R "hit") .eq (R "a") (R "indCid")
               , .andi1 (R "bad_cst") (R "is_cst") (R "hit")
               , .andi1 (R "other") (R "is_cst") (R "grouped") ] )
          , .ifI64 (R "member") (R "other")
              [ .ops [ .callI64 (R "memberFlag") "tlean_k_group_member" [R "st", R "a"] ] ]
              (R "memberFlag") [] (R "c0")
          , .ops
              [ .cmpi64 (R "inGroup") .eq (R "member") (R "c1")
              , .ori1 (R "recursive") (R "bad_cst") (R "inGroup")
              , .andi1 (R "forbidden") (R "recursive") (R "neg1")
               , .andi1 (R "ctorPi") (R "ctor") (R "is_pi")
               , .ori1 (R "allowedApp") (R "is_app") (R "bad_cst")
               , .ori1 (R "allowedForm") (R "ctorPi") (R "allowedApp")
               , .selectI64 (R "allowed") (R "allowedForm") (R "c1") (R "c0")
               , .cmpi64 (R "invalidForm") .eq (R "allowed") (R "c0")
               , .andi1 (R "wrongHead") (R "required") (R "invalidForm")
               , .cmpi64 (R "witness") .eq (R "mode") (R "c5")
               , .subi64 (R "fromLam") (R "tg") (R "c4")
               , .cmpi64 (R "notLam") .ugt (R "fromLam") (R "c0")
               , .andi1 (R "wrongWitness") (R "witness") (R "notLam")
               , .ori1 (R "illegal") (R "wrongHead") (R "forbidden")
               , .ori1 (R "bad_here") (R "illegal") (R "wrongWitness")
               ]
          , .ifI64 (R "r_here") (R "bad_here")
              []
              (R "c1")
              [ .ifI64 (R "r_pi") (R "is_pi")
                  [ .ops
                      [ .selectI64 (R "domMode") (R "ctor") (R "c2") (R "c1")
                      , .selectI64 (R "tailMode") (R "field") (R "c2") (R "c1")
                      , .selectI64 (R "bodyMode") (R "ctor") (R "c0") (R "tailMode")
                      , .callI64 (R "hd") "tlean_k_has_neg_occ" [R "st", R "indCid", R "a", R "domMode", R "f1"]
                      , .callI64 (R "hb") "tlean_k_has_neg_occ" [R "st", R "indCid", R "b", R "bodyMode", R "f1"]
                      , .cmpi64 (R "hd1") .eq (R "hd") (R "c1")
                      , .cmpi64 (R "hb1") .eq (R "hb") (R "c1")
                      , .ori1 (R "hdb") (R "hd1") (R "hb1")
                      , .selectI64 (R "rpi") (R "hdb") (R "c1") (R "c0")
                      ]
                  ]
                  (R "rpi")
                  [ .ifI64 (R "r_app") (R "is_app")
                      [ .ops
                          [ .andi1 (R "tryNested") (R "field") (R "grouped") ]
                      , .ifI64 (R "argumentMode") (R "tryNested")
                          [ .ops [ .callI64 (R "role") "tlean_k_nested_arg" [R "st", R "a"] ] ]
                          (R "role") [] (R "c1")
                      , .ops
                          [ .selectI64 (R "argHead") (R "neg1") (R "c1") (R "c4")
                          , .selectI64 (R "fnMode") (R "required") (R "c3") (R "argHead")
                          , .cmpi64 (R "mapValue") .eq (R "argumentMode") (R "c6")
                          , .constI64 (R "bothRole") 7
                          , .cmpi64 (R "bothPositive") .eq (R "argumentMode") (R "bothRole")
                          , .ori1 (R "splitPrefix") (R "mapValue") (R "bothPositive")
                          , .selectI64 (R "ordinaryLast") (R "bothPositive") (R "c2") (R "argumentMode")
                          , .selectI64 (R "lastMode") (R "mapValue") (R "c1") (R "ordinaryLast") ]
                      , .ifI64 (R "hf") (R "splitPrefix")
                          [ .ops [ .callI64 (R "prefixBad") "tlean_k_map_occurrence"
                              [R "st", R "indCid", R "a", R "f1"] ] ]
                          (R "prefixBad")
                          [ .ops [ .callI64 (R "fnBad") "tlean_k_has_neg_occ"
                              [R "st", R "indCid", R "a", R "fnMode", R "f1"] ] ]
                          (R "fnBad")
                      , .ops
                          [ .callI64 (R "ha") "tlean_k_has_neg_occ" [R "st", R "indCid", R "b", R "lastMode", R "f1"]
                          , .cmpi64 (R "hf1") .eq (R "hf") (R "c1")
                          , .cmpi64 (R "ha1") .eq (R "ha") (R "c1")
                          , .ori1 (R "hfa") (R "hf1") (R "ha1")
                          , .selectI64 (R "rawApp") (R "hfa") (R "c1") (R "c0")
                          , .andi1 (R "retryField") (R "hfa") (R "field") ]
                      , .ifI64 (R "rapp") (R "retryField")
                          [ .ops
                              ([ .callI64 (R "exposed") "tlean_k_whnf" [R "st",R "e",R "f1"] ] ++
                               stLoadConst (R "whErr") K_ERR 2200 ++
                               [ .subi64 (R "difference") (R "exposed") (R "e")
                               , .cmpi64 (R "reduced") .ugt (R "difference") (R "c0")
                               , .cmpi64 (R "clean") .eq (R "whErr") (R "c0")
                               , .andi1 (R "changed") (R "reduced") (R "clean") ])
                          , .ifI64 (R "checked") (R "changed")
                              [ .ops [ .callI64 (R "retry") "tlean_k_has_neg_occ"
                                  [R "st",R "indCid",R "exposed",R "c2",R "f1"] ] ]
                              (R "retry") [] (R "c1") ]
                          (R "checked") [] (R "rawApp")
                      ]
                      (R "rapp")
                      [ .ops
                          (stLoadArr (R "body") OFF_E_C (R "e") 40 ++
                           [ .constI64 (R "lambda") 4, .constI64 (R "letTag") 6
                           , .constI64 (R "projTag") 9
                           , .cmpi64 (R "lam") .eq (R "tg") (R "lambda")
                           , .cmpi64 (R "letE") .eq (R "tg") (R "letTag")
                           , .cmpi64 (R "proj") .eq (R "tg") (R "projTag")
                           , .ori1 (R "binder") (R "lam") (R "letE")
                           , .ori1 (R "third") (R "letE") (R "proj")
                           , .andi1 (R "selfProj") (R "proj") (R "hit")
                           , .selectI64 (R "badProj") (R "selfProj") (R "c1") (R "c0") ])
                      , .ifI64 (R "nested") (R "binder")
                          [ .ops
                              [ .callI64 (R "left") "tlean_k_has_neg_occ" [R "st", R "indCid", R "a", R "c1", R "f1"]
                              , .selectI64 (R "lambdaMode") (R "witness") (R "c2") (R "c1")
                              , .callI64 (R "right") "tlean_k_has_neg_occ" [R "st", R "indCid", R "b", R "lambdaMode", R "f1"]
                              , .ori64 (R "pair") (R "left") (R "right") ] ]
                          (R "pair") [] (R "badProj")
                      , .ifI64 (R "extra") (R "third")
                          [ .ops [ .callI64 (R "child") "tlean_k_has_neg_occ" [R "st", R "indCid", R "body", R "c1", R "f1"] ] ]
                          (R "child") [] (R "c0")
                      , .ops [ .ori64 (R "badNested") (R "nested") (R "extra") ]
                      ]
                      (R "badNested")
                  ]
                  (R "r_app")
              ]
              (R "r_pi")
          ]
          (R "r_here")
          []
          (R "c1")
      ]
    retVal := R "answer"
  }

/-- Validate and commit an inductive declaration (`numParams`, `indCid`, `tyE`, `ctorsPool` of `(ctorCid, ctorTyE)` pairs encoded as interleaved pool, `uParams`), extracting `StructInfo` for 1-ctor inductives. Returns `1` on accept, `0` on reject. -/
def lowerKernelCheckInd : MLIRFunc :=
  { name := "tlean_k_check_ind"
    params := [(R "st", .ptr), (R "np", .i64), (R "indCid", .i64), (R "tyE", .i64), (R "ctorsPool", .i64), (R "uParams", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "f32") 32
           , .constI64 (R "ccap") C_CAP
           , .cmpi64 (R "cid_lt") .ult (R "indCid") (R "ccap")
           ] ++
           lowerInferenceDepth (R "f32") ++
           stLoadArr (R "cd") OFF_C_DEF (R "indCid") 10 ++
           stLoadConst (R "active") K_GROUP 3020 ++
           stLoadArr (R "group") OFF_IND_GROUP (R "indCid") 3030 ++
           stLoadArr (R "expectedTy") OFF_C_TY (R "indCid") 3040 ++
           [ .constI64 (R "six") 6
           , .cmpi64 (R "live") .ugt (R "active") (R "c0")
           , .cmpi64 (R "belongs") .eq (R "group") (R "active")
           , .cmpi64 (R "pending") .eq (R "cd") (R "six")
           , .cmpi64 (R "sameTy") .eq (R "tyE") (R "expectedTy")
           , .andi1 (R "sameGroup") (R "live") (R "belongs")
           , .andi1 (R "sameHeader") (R "pending") (R "sameTy")
           , .andi1 (R "forward") (R "sameGroup") (R "sameHeader")
           , .cmpi64 (R "fresh") .eq (R "cd") (R "c0")
           , .ori1 (R "cd0") (R "fresh") (R "forward")
           , .callI64 (R "tty") "tlean_k_infer_type" [R "st", R "tyE", R "inferFuel"]
           , .callI64 (R "ttyw") "tlean_k_whnf" [R "st", R "tty", R "f32"]
           ] ++
           stLoadArr (R "tttg") OFF_E_TAG (R "ttyw") 20 ++
           [ .cmpi64 (R "tty_ok") .eq (R "tttg") (R "c1")
           , .andi1 (R "h1") (R "cid_lt") (R "cd0")
           , .andi1 (R "hdr_ok") (R "h1") (R "tty_ok")
           ])
      , .ifI64 (R "view") (R "hdr_ok")
          [ .ops [ .callI64 (R "checkedView") "tlean_k_inductive_view" [R "st", R "tyE"] ] ]
          (R "checkedView") [] (R "c0")
      , .ops [ .cmpi64 (R "viewOk") .ugt (R "view") (R "c0") ]
      , .ifI64 (R "res") (R "viewOk")
          [ .ops
              ([ .callI64 (R "nupar") "tlean_k_pool_len" [R "st", R "uParams"] ] ++
               stStoreArr OFF_C_DEF (R "indCid") (R "c3") 30 ++
               stStoreArr OFF_C_TY (R "indCid") (R "view") 40 ++
               stStoreArr OFF_C_UPARAMS (R "indCid") (R "uParams") 50 ++
               stStoreArr OFF_C_NPARAMS (R "indCid") (R "nupar") 60 ++
               stStoreArr OFF_C_IND_NP (R "indCid") (R "np") 70)
          , .whileI64 "wp" [R "view", R "c0"]
              [R "we", R "wi"]
              (stLoadArr (R "wtg") OFF_E_TAG (R "we") 80 ++
               [ .cmpi64 (R "w_pi") .eq (R "wtg") (R "c5") ])
              (R "w_pi")
              [R "bwe", R "bwi"]
              (stLoadArr (R "wcod") OFF_E_B (R "bwe") 90 ++
               [ .addi64 (R "bwi1") (R "bwi") (R "c1") ])
              [R "wcod", R "bwi1"]
          , .ops
              (stLoadArr (R "is_srt") OFF_E_TAG (.proj "wp" 0) 100 ++
               stLoadArr (R "srt_u") OFF_E_A (.proj "wp" 0) 110 ++
               [ .callI64 (R "u_z") "tlean_k_u_is_zero" [R "st", R "srt_u", R "f32"]
               , .cmpi64 (R "srt_ok") .eq (R "is_srt") (R "c1")
               , .selectI64 (R "is_prop") (R "srt_ok") (R "u_z") (R "c0")
               ] ++
               stStoreArr OFF_C_ISPROP (R "indCid") (R "is_prop") 120)
          , .whileI64 "ct" [R "ctorsPool", R "c1", R "c0", R "c0"]
              [R "cp", R "cok", R "nc", R "last_cty"]
              [ .cmpi64 (R "cp_nz") .ugt (R "cp") (R "c0")
              , .cmpi64 (R "cok1") .eq (R "cok") (R "c1")
              , .andi1 (R "cgo") (R "cp_nz") (R "cok1")
              ]
              (R "cgo")
              [R "bcp", R "bcok", R "bnc", R "blast"]
              (stLoadArr (R "ccid") OFF_P_VAL (R "bcp") 130 ++
               stLoadArr (R "cp2") OFF_P_NEXT (R "bcp") 140 ++
               stLoadArr (R "cty") OFF_P_VAL (R "cp2") 150 ++
               stLoadArr (R "cp_nxt") OFF_P_NEXT (R "cp2") 160 ++
               [ .cmpi64 (R "cc_lt") .ult (R "ccid") (R "ccap")
               , .cmpi64 (R "cc_ne") .ugt (R "cp2") (R "c0")
               ] ++
               stLoadArr (R "ccd") OFF_C_DEF (R "ccid") 170 ++
               [ .cmpi64 (R "ccd0") .eq (R "ccd") (R "c0")
               , .constI64 (R "ctorDefault") 256
               , .selectI64 (R "ctorFuel") (R "inStream") (R "termDepth") (R "ctorDefault")
               , .callI64 (R "cty_s") "tlean_k_infer_type" [R "st", R "cty", R "ctorFuel"]
               , .callI64 (R "neg") "tlean_k_start_occ" [R "st", R "indCid", R "cty", R "c0", R "ctorFuel"]
               , .cmpi64 (R "cty_ok") .ugt (R "cty_s") (R "c0")
               , .cmpi64 (R "neg0") .eq (R "neg") (R "c0")
               , .andi1 (R "ck1") (R "cc_lt") (R "cc_ne")
               , .andi1 (R "ck2") (R "ccd0") (R "cty_ok")
               , .andi1 (R "ck12") (R "ck1") (R "ck2")
               , .andi1 (R "ck_all") (R "ck12") (R "neg0")
               , .selectI64 (R "nok") (R "ck_all") (R "c1") (R "c0")
               , .addi64 (R "nnc") (R "bnc") (R "c1")
               ] ++
               stStoreArr OFF_C_DEF (R "ccid") (R "c4") 180 ++
               stStoreArr OFF_C_TY (R "ccid") (R "cty") 190 ++
               stStoreArr OFF_C_UPARAMS (R "ccid") (R "uParams") 200 ++
               stStoreArr OFF_C_NPARAMS (R "ccid") (R "nupar") 210)
              [R "cp_nxt", R "nok", R "nnc", R "cty"]
          , .ops
              ([ .cmpi64 (R "ind_ok") .eq (.proj "ct" 1) (R "c1")
               , .cmpi64 (R "nc1") .eq (.proj "ct" 2) (R "c1")
               , .andi1 (R "mk_st") (R "ind_ok") (R "nc1")
               ] ++
               stStoreArr OFF_C_NUMCTORS (R "indCid") (.proj "ct" 2) 220)
          , .ifI64 (R "r_st") (R "mk_st")
              [ .ops
                  [ .constI64 (R "wcap") WORK_CAP ]
              , .whileI64 "sf" [(.proj "ct" 3), R "c0"]
                  [R "sfe", R "sfi"]
                  (stLoadArr (R "sftg") OFF_E_TAG (R "sfe") 230 ++
                   [ .cmpi64 (R "sf_pi") .eq (R "sftg") (R "c5")
                   , .cmpi64 (R "sf_lt") .ult (R "sfi") (R "wcap")
                   , .andi1 (R "sf_go") (R "sf_pi") (R "sf_lt")
                   ])
                  (R "sf_go")
                  [R "bsfe", R "bsfi"]
                  (stLoadArr (R "sfdom") OFF_E_A (R "bsfe") 240 ++
                   stLoadArr (R "sfcod") OFF_E_B (R "bsfe") 250 ++
                   stStoreArr OFF_WORK_C (R "bsfi") (R "sfdom") 260 ++
                   [ .addi64 (R "bsfi1") (R "bsfi") (R "c1") ])
                  [R "sfcod", R "bsfi1"]
              , .whileI64 "sb" [(.proj "sf" 1), R "c0"]
                  [R "si", R "spool"]
                  [ .cmpi64 (R "si_gt") .ugt (R "si") (R "np") ]
                  (R "si_gt")
                  [R "bsi", R "bspool"]
                  ([ .subi64 (R "bsi1") (R "bsi") (R "c1") ] ++
                   stLoadArr (R "fdom") OFF_WORK_C (R "bsi1") 270 ++
                   [ .callI64 (R "nspool") "tlean_k_pool_cons" [R "st", R "fdom", R "bspool"] ])
                  [R "bsi1", R "nspool"]
              , .ops
                  (stStoreArr OFF_C_STRUCT (R "indCid") (R "c1") 280 ++
                   stStoreArr OFF_C_SFIELDS (R "indCid") (.proj "sb" 1) 290)
              ]
              (R "c1")
              []
              (.proj "ct" 1)
          ]
          (R "r_st")
          []
          (R "c0")
      ]
    retVal := R "res"
  }

/-- Mark `#QUOT` initialized on `%st`; returns `1` on success, `0` if already initialized. -/
def lowerKernelInitQuot : MLIRFunc :=
  { name := "tlean_k_init_quot"
    params := [(R "st", .ptr)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           ] ++
           stLoadConst (R "qi") K_QUOT_INIT 10 ++
           [ .cmpi64 (R "is0") .eq (R "qi") (R "c0") ])
      , .ifI64 (R "res") (R "is0")
          [ .ops (stStoreConst K_QUOT_INIT (R "c1") 20) ]
          (R "c1")
          []
          (R "c0")
      ]
    retVal := R "res"
  }

/-- Register a general `#REC` recursor and validate its rules on `%st`; returns `1` on ok, `0` on error. -/
def lowerKernelRegRec : MLIRFunc :=
  { name := "tlean_k_reg_rec"
    params :=
      [ (R "st", .ptr), (R "recCid", .i64), (R "tyE", .i64)
      , (R "np", .i64), (R "nidx", .i64), (R "nmot", .i64), (R "nmin", .i64)
      , (R "rulesPool", .i64), (R "uParams", .i64)
      ]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c5") 5
           , .constI64 (R "f256") 256
           , .constI64 (R "ccap") C_CAP
           , .cmpi64 (R "cid_lt") .ult (R "recCid") (R "ccap")
           ] ++
           lowerInferenceDepth (R "f256") ++
           stLoadArr (R "cd") OFF_C_DEF (R "recCid") 10 ++
           [ .cmpi64 (R "cd0") .eq (R "cd") (R "c0")
           , .callI64 (R "tty") "tlean_k_infer_type" [R "st", R "tyE", R "inferFuel"]
           , .callI64 (R "ttyw") "tlean_k_whnf" [R "st", R "tty", R "f256"]
           ] ++
           stLoadArr (R "tttg") OFF_E_TAG (R "ttyw") 20 ++
           [ .cmpi64 (R "tty_ok") .eq (R "tttg") (R "c1")
           , .andi1 (R "h1") (R "cid_lt") (R "cd0")
           , .andi1 (R "hdr_ok") (R "h1") (R "tty_ok")
           ])
      , .ifI64 (R "res") (R "hdr_ok")
          [ .whileI64 "rr" [R "rulesPool", R "c1"]
              [R "rp", R "rok"]
              [ .cmpi64 (R "rp_nz") .ugt (R "rp") (R "c0")
              , .cmpi64 (R "rok1") .eq (R "rok") (R "c1")
              , .andi1 (R "rgo") (R "rp_nz") (R "rok1")
              ]
              (R "rgo")
              [R "brp", R "brok"]
              (stLoadArr (R "rcid") OFF_P_VAL (R "brp") 30 ++
               stLoadArr (R "rp2") OFF_P_NEXT (R "brp") 40 ++
               stLoadArr (R "rnfp") OFF_P_NEXT (R "rp2") 50 ++
               stLoadArr (R "rrhs") OFF_P_VAL (R "rnfp") 60 ++
               stLoadArr (R "rnxt") OFF_P_NEXT (R "rnfp") 70 ++
               [ .cmpi64 (R "rc_lt") .ult (R "rcid") (R "ccap")
               , .cmpi64 (R "rp2_nz") .ugt (R "rp2") (R "c0")
               , .cmpi64 (R "rp3_nz") .ugt (R "rnfp") (R "c0")
               , .cmpi64 (R "rhs_nz") .ugt (R "rrhs") (R "c0")
               , .selectI64 (R "srcid") (R "rc_lt") (R "rcid") (R "c0")
               ] ++
               stLoadArr (R "rcd") OFF_C_DEF (R "srcid") 80 ++
               [ .cmpi64 (R "rcd_ok") .ugt (R "rcd") (R "c0")
               , .andi1 (R "k1") (R "rc_lt") (R "rp2_nz")
               , .andi1 (R "k2") (R "rp3_nz") (R "rhs_nz")
               , .andi1 (R "k12") (R "k1") (R "k2")
               , .andi1 (R "kall") (R "k12") (R "rcd_ok")
               , .selectI64 (R "nok") (R "kall") (R "c1") (R "c0")
               ])
              [R "rnxt", R "nok"]
          , .ops [ .cmpi64 (R "rules_ok") .eq (.proj "rr" 1) (R "c1") ]
          , .ifI64 (R "r_st") (R "rules_ok")
              [ .ops
                  ([ .callI64 (R "nupar") "tlean_k_pool_len" [R "st", R "uParams"] ] ++
                   stStoreArr OFF_C_DEF (R "recCid") (R "c5") 90 ++
                   stStoreArr OFF_C_TY (R "recCid") (R "tyE") 100 ++
                   stStoreArr OFF_C_UPARAMS (R "recCid") (R "uParams") 110 ++
                   stStoreArr OFF_C_NPARAMS (R "recCid") (R "nupar") 120 ++
                   stStoreArr OFF_C_REC_NP (R "recCid") (R "np") 130 ++
                   stStoreArr OFF_C_REC_NMOT (R "recCid") (R "nmot") 140 ++
                   stStoreArr OFF_C_REC_NMIN (R "recCid") (R "nmin") 150 ++
                   stStoreArr OFF_C_REC_NIDX (R "recCid") (R "nidx") 160 ++
                   stLoadConst (R "group") K_GROUP 3020 ++
                   [ .cmpi64 (R "staged") .ugt (R "group") (R "c0")
                   , .selectI64 (R "pending") (R "staged") (R "rulesPool") (R "c0")
                   , .selectI64 (R "ready") (R "staged") (R "c0") (R "rulesPool") ] ++
                   stStoreArr OFF_REC_PENDING (R "recCid") (R "pending") 3030 ++
                   stStoreArr OFF_C_REC_RULES (R "recCid") (R "ready") 170)
              ] (R "c1") [] (R "c0")
          ] (R "r_st") [] (R "c0")
      ]
    retVal := R "res"
  }

/-- Check that a registered equality rule can use the primitive reflexivity
    proof as its major premise. A failed check returns the original WHNF. -/
def lowerKernelReflMajor : MLIRFunc :=
  { name := "tlean_k_refl_major"
    params := [(R "st", .ptr), (R "np", .i64), (R "mot", .i64), (R "min", .i64),
               (R "idx", .i64), (R "rules", .i64), (R "args", .i64),
               (R "major", .i64), (R "original", .i64), (R "fuel", .i64)]
    retTy := .i64, ops := [], retVal := R "res"
    stmts :=
      [ .ops
          ([ .constI64 (R "z") 0, .constI64 (R "one") 1
           , .constI64 (R "two") 2, .constI64 (R "three") 3, .constI64 (R "four") 4
           , .constI64 (R "cap") E_CAP, .constI64 (R "names") C_CAP ] ++
           stLoadConst (R "refl") K_EQ_REFL_CID 10 ++
           [ .cmpi64 (R "installed") .ugt (R "refl") (R "z")
           , .cmpi64 (R "validId") .ult (R "refl") (R "names")
           , .cmpi64 (R "params") .eq (R "np") (R "two")
           , .cmpi64 (R "motive") .eq (R "mot") (R "one")
           , .cmpi64 (R "minor") .eq (R "min") (R "one")
           , .cmpi64 (R "index") .eq (R "idx") (R "one")
           , .cmpi64 (R "room") .ugt (R "fuel") (R "one")
           , .andi1 (R "okId") (R "installed") (R "validId")
           , .andi1 (R "first") (R "params") (R "motive")
           , .andi1 (R "second") (R "minor") (R "index")
           , .andi1 (R "arity") (R "first") (R "second")
           , .andi1 (R "hasRefl") (R "arity") (R "okId")
           , .andi1 (R "eligible") (R "hasRefl") (R "room") ])
      , .ifI64 (R "res") (R "eligible")
          [ .ops
              ([ .callI64 (R "words") "tlean_k_pool_len" [R "st", R "rules"]
               , .callI64 (R "ctor") "tlean_k_pool_nth" [R "st", R "rules", R "z"]
               , .callI64 (R "fields") "tlean_k_pool_nth" [R "st", R "rules", R "one"]
               , .cmpi64 (R "singleton") .eq (R "words") (R "three")
               , .cmpi64 (R "primitive") .eq (R "ctor") (R "refl")
               , .cmpi64 (R "nullary") .eq (R "fields") (R "z")
               , .andi1 (R "shape") (R "primitive") (R "nullary")
               , .andi1 (R "isEq") (R "shape") (R "singleton")
               , .callI64 (R "type") "tlean_k_pool_nth" [R "st", R "args", R "z"]
               , .callI64 (R "left") "tlean_k_pool_nth" [R "st", R "args", R "one"]
               , .callI64 (R "right") "tlean_k_pool_nth" [R "st", R "args", R "four"] ] ++
               stLoadConst (R "front") K_ENEXT 20 ++
               [ .cmpi64 (R "bounded") .ult (R "front") (R "cap")
               , .selectI64 (R "lim") (R "bounded") (R "front") (R "cap")
               , .cmpi64 (R "t0") .ugt (R "type") (R "z")
               , .cmpi64 (R "t1") .ult (R "type") (R "lim")
               , .cmpi64 (R "a0") .ugt (R "left") (R "z")
               , .cmpi64 (R "a1") .ult (R "left") (R "lim")
               , .cmpi64 (R "b0") .ugt (R "right") (R "z")
               , .cmpi64 (R "b1") .ult (R "right") (R "lim")
               , .cmpi64 (R "p0") .ugt (R "major") (R "z")
               , .cmpi64 (R "p1") .ult (R "major") (R "lim")
               , .andi1 (R "tok") (R "t0") (R "t1")
               , .andi1 (R "aok") (R "a0") (R "a1")
               , .andi1 (R "bok") (R "b0") (R "b1")
               , .andi1 (R "pok") (R "p0") (R "p1")
               , .andi1 (R "ends") (R "aok") (R "bok")
               , .andi1 (R "data") (R "tok") (R "pok")
               , .andi1 (R "live") (R "ends") (R "data")
               , .andi1 (R "proceed") (R "live") (R "isEq")
               , .subi64 (R "f") (R "fuel") (R "one") ])
          , .ifI64 (R "reduction") (R "proceed")
              [ .ops
                  [ .callI64 (R "eq") "tlean_k_is_def_eq" [R "st", R "left", R "right", R "f"]
                  , .cmpi64 (R "same") .eq (R "eq") (R "one") ]
              , .ifI64 (R "witness") (R "same")
                  [ .ops
                      ([ .callI64 (R "source") "tlean_k_infer_type" [R "st", R "major", R "f"]
                       , .callI64 (R "sort") "tlean_k_infer_type" [R "st", R "type", R "f"]
                       , .callI64 (R "sortW") "tlean_k_whnf" [R "st", R "sort", R "f"] ] ++
                       stLoadArr (R "stag") OFF_E_TAG (R "sortW") 30 ++
                       stLoadArr (R "level") OFF_E_A (R "sortW") 40 ++
                       [ .cmpi64 (R "hasProof") .ugt (R "source") (R "z")
                       , .cmpi64 (R "isSort") .eq (R "stag") (R "one")
                       , .andi1 (R "typed") (R "hasProof") (R "isSort") ])
                  , .ifI64 (R "verified") (R "typed")
                      [ .ops
                          [ .callI64 (R "ls") "tlean_k_pool_cons" [R "st", R "level", R "z"]
                          , .callI64 (R "head") "tlean_k_alloc_e" [R "st", R "two", R "refl", R "ls", R "z"]
                          , .callI64 (R "atType") "tlean_k_alloc_e" [R "st", R "three", R "head", R "type", R "z"]
                          , .callI64 (R "proof") "tlean_k_alloc_e" [R "st", R "three", R "atType", R "left", R "z"]
                          , .callI64 (R "target") "tlean_k_infer_type" [R "st", R "proof", R "f"]
                          , .cmpi64 (R "present") .ugt (R "target") (R "z") ]
                      , .ifI64 (R "checked") (R "present")
                          [ .ops
                              [ .callI64 (R "types") "tlean_k_is_def_eq" [R "st", R "source", R "target", R "f"]
                              , .callI64 (R "terms") "tlean_k_is_def_eq" [R "st", R "major", R "proof", R "f"]
                              , .cmpi64 (R "tyOk") .eq (R "types") (R "one")
                              , .cmpi64 (R "termOk") .eq (R "terms") (R "one")
                              , .andi1 (R "agrees") (R "tyOk") (R "termOk")
                              , .selectI64 (R "canonical") (R "agrees") (R "proof") (R "original") ] ]
                          (R "canonical") [] (R "original") ]
                      (R "checked") [] (R "original") ]
                  (R "verified") [] (R "original") ]
              (R "witness") [] (R "original") ]
          (R "reduction")
          [ .ifI64 (R "reflTripRes") (R "hasRefl")
              [ .ops
                  (stLoadConst (R "reflTrips") K_WH_TRIPS 50 ++
                   [ .constI64 (R "reflTripCap") typeMemoBase
                   , .cmpi64 (R "reflCanTrip") .ult (R "reflTrips") (R "reflTripCap")
                   , .addi64 (R "reflTripInc") (R "reflTrips") (R "one")
                   , .selectI64 (R "reflTripNext") (R "reflCanTrip") (R "reflTripInc") (R "reflTrips") ] ++
                   stStoreConst K_WH_TRIPS (R "reflTripNext") 60) ]
              (R "original") [] (R "original") ]
          (R "reflTripRes") ]
  }

/-- General iota reduction for registered `#REC` recursors. Returns reduced expr ID or `0`. -/
private def lowerKernelReduceRecMode (seek step : Bool) : MLIRFunc :=
  let self := if step then "tlean_k_iota" else if seek then "tlean_k_seek_rec" else "tlean_k_reduce_rec"
  let reduce := if seek then "tlean_k_seek" else "tlean_k_whnf"
  let extra := if seek then [R "held"] else []
  let params := if seek then [(R "held", MLIRType.i64)] else []
  { name := self
    params := [(R "st", .ptr), (R "e", .i64), (R "fuel", .i64)] ++ params
    retTy := .i64
    ops := []
    stmts :=
      [ .ops [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3, .constI64 (R "c5") 5, .constI64 (R "c128") 128, .constI64 (R "f64") 64, .constI64 (R "termDepth") streamTermDepth ]
      , .whileI64 "hd_w" [R "e", R "c0"]
          [R "hcur", R "hcnt"]
          (stLoadArr (R "htg") OFF_E_TAG (R "hcur") 10 ++
           [ .cmpi64 (R "his_ap") .eq (R "htg") (R "c3")
           , .cmpi64 (R "hcnt_lt") .ult (R "hcnt") (R "c128")
           , .andi1 (R "hd_go") (R "his_ap") (R "hcnt_lt")
           ])
          (R "hd_go")
          [R "bhcur", R "bhcnt"]
          (stLoadArr (R "bhfn") OFF_E_A (R "bhcur") 20 ++
           [ .addi64 (R "bhcnt1") (R "bhcnt") (R "c1") ])
          [R "bhfn", R "bhcnt1"]
      , .ops
          (stLoadArr (R "hdtg") OFF_E_TAG (.proj "hd_w" 0) 50 ++
           stLoadArr (R "hdcid") OFF_E_A (.proj "hd_w" 0) 60 ++
           stLoadArr (R "hdlvls") OFF_E_B (.proj "hd_w" 0) 70 ++
           [ .constI64 (R "ccap_rr") C_CAP
           , .cmpi64 (R "h_c2") .eq (R "hdtg") (R "c2")
           , .cmpi64 (R "hdc_in_rr") .ult (R "hdcid") (R "ccap_rr")
           , .andi1 (R "hdc_ok_rr") (R "h_c2") (R "hdc_in_rr")
           ])
      , .ifI64 (R "res") (R "hdc_ok_rr")
          [ .ops
              (stLoadArr (R "hdcd") OFF_C_DEF (R "hdcid") 80 ++
               stLoadArr (R "hdnu") OFF_C_NPARAMS (R "hdcid") 90 ++
               [ .callI64 (R "lnu") "tlean_k_pool_len" [R "st", R "hdlvls"]
               , .cmpi64 (R "h_r5") .eq (R "hdcd") (R "c5")
               , .cmpi64 (R "h_nu") .eq (R "lnu") (R "hdnu")
               , .andi1 (R "h12") (R "h_c2") (R "h_r5")
               , .andi1 (R "is_rec") (R "h12") (R "h_nu")
               ])
          , .ifI64 (R "res_in") (R "is_rec")
          [ .ops
              (stLoadArr (R "np") OFF_C_REC_NP (R "hdcid") 100 ++
               stLoadArr (R "nmot") OFF_C_REC_NMOT (R "hdcid") 110 ++
               stLoadArr (R "nmin") OFF_C_REC_NMIN (R "hdcid") 120 ++
               stLoadArr (R "nidx") OFF_C_REC_NIDX (R "hdcid") 130 ++
               stLoadArr (R "rules") OFF_C_REC_RULES (R "hdcid") 140 ++
               stLoadArr (R "upar") OFF_C_UPARAMS (R "hdcid") 150 ++
               stLoadArr (R "majorInfo") OFF_REC_MAJOR_PARAMS (R "hdcid") 3100 ++
               [ .cmpi64 (R "specialMajor") .ugt (R "majorInfo") (R "c0")
               , .subi64 (R "explicitParams") (R "majorInfo") (R "c1")
               , .selectI64 (R "ownerParams") (R "specialMajor") (R "explicitParams") (R "np")
               , .addi64 (R "p1") (R "np") (R "nmot")
               , .addi64 (R "pfx_cnt") (R "p1") (R "nmin")
               , .addi64 (R "maj_idx") (R "pfx_cnt") (R "nidx")
               , .cmpi64 (R "has_maj") .ugt (.proj "hd_w" 1) (R "maj_idx")
               ])
          , .ifI64 (R "r_maj") (R "has_maj")
              [ .whileI64 "sp" [R "e", R "c0", R "c0"]
                  [R "cur", R "cnt", R "spool"]
                  (stLoadArr (R "tg") OFF_E_TAG (R "cur") 155 ++
                   [ .cmpi64 (R "is_ap") .eq (R "tg") (R "c3")
                   , .cmpi64 (R "cnt_lt") .ult (R "cnt") (R "c128")
                   , .andi1 (R "sp_go") (R "is_ap") (R "cnt_lt")
                   ])
                  (R "sp_go")
                  [R "bcur", R "bcnt", R "bspool"]
                  (stLoadArr (R "bfn") OFF_E_A (R "bcur") 25 ++
                   stLoadArr (R "barg") OFF_E_B (R "bcur") 35 ++
                   [ .callI64 (R "nspool") "tlean_k_level_cons" [R "st", R "barg", R "bspool"]
                   , .addi64 (R "bcnt1") (R "bcnt") (R "c1")
                   ])
                  [R "bfn", R "bcnt1", R "nspool"]
              , .ops
                  [ .callI64 (R "maj") "tlean_k_pool_nth" [R "st", (.proj "sp" 2), R "maj_idx"]
                  , .callI64 (R "rawMajor") "tlean_k_whnf" [R "st", R "maj", R "fuel"]
                  ]
              , .ops
                  (stLoadConst (R "streamMask") K_EXPORT_MASK 7710 ++
                   [ .cmpi64 (R "fromExport") .ugt (R "streamMask") (R "c0") ])
              , .ifI64 (R "majw") (R "fromExport")
                  [ .ops [ .callI64 (R "expanded") "tlean_k_struct_major"
                      [R "st", R "hdcid", R "np", .proj "sp" 2, R "rawMajor", R "fuel"] ] ]
                  (R "expanded")
                  [ .ops [ .callI64 (R "reflMajor") "tlean_k_refl_major"
                      [R "st", R "np", R "nmot", R "nmin", R "nidx", R "rules",
                       .proj "sp" 2, R "maj", R "rawMajor", R "fuel"] ] ]
                  (R "reflMajor")
              , .whileI64 "msp" [R "majw", R "c0", R "c0"]
                  [R "mcur", R "mcnt", R "mpool"]
                  (stLoadArr (R "mtg") OFF_E_TAG (R "mcur") 170 ++
                   [ .cmpi64 (R "mis_ap") .eq (R "mtg") (R "c3")
                   , .cmpi64 (R "mcnt_lt") .ult (R "mcnt") (R "c128")
                   , .andi1 (R "msp_go") (R "mis_ap") (R "mcnt_lt")
                   ])
                  (R "msp_go")
                  [R "bmcur", R "bmcnt", R "bmpool"]
                  (stLoadArr (R "bmfn") OFF_E_A (R "bmcur") 180 ++
                   stLoadArr (R "bmarg") OFF_E_B (R "bmcur") 190 ++
                   [ .callI64 (R "nmpool") "tlean_k_level_cons" [R "st", R "bmarg", R "bmpool"]
                   , .addi64 (R "bmcnt1") (R "bmcnt") (R "c1")
                   ])
                  [R "bmfn", R "bmcnt1", R "nmpool"]
              , .ops
                  (stLoadArr (R "mhtg") OFF_E_TAG (.proj "msp" 0) 210 ++
                   stLoadArr (R "mhcid") OFF_E_A (.proj "msp" 0) 220 ++
                   stLoadConst (R "nzc_rr") K_NAT_ZERO_CID 320 ++
                   stLoadConst (R "nsc_rr") K_NAT_SUCC_CID 330 ++
                   [ .constI64 (R "c7_rr") 7
                   , .cmpi64 (R "mh_c2") .eq (R "mhtg") (R "c2")
                   , .cmpi64 (R "mh_c7") .eq (R "mhtg") (R "c7_rr")
                   , .cmpi64 (R "mc_0") .eq (.proj "msp" 1) (R "c0")
                   , .andi1 (R "is_nlit") (R "mh_c7") (R "mc_0")
                   , .cmpi64 (R "nlit_z") .eq (R "mhcid") (R "c0")
                   , .selectI64 (R "nat_cid_chk") (R "nlit_z") (R "nzc_rr") (R "nsc_rr")
                   , .cmpi64 (R "nat_cid_ok") .ugt (R "nat_cid_chk") (R "c0")
                   , .andi1 (R "nat_ok_b") (R "is_nlit") (R "nat_cid_ok")
                   , .ori1 (R "mh_ok") (R "mh_c2") (R "nat_ok_b")
                   ])
              , .ifI64 (R "r_ct") (R "mh_ok")
                  [ .ifI64 (R "eff_cid") (R "nat_ok_b")
                      [ .ifI64 (R "pred_res") (R "nlit_z")
                          [] (R "nzc_rr")
                          [] (R "nsc_rr")
                      ] (R "pred_res")
                      [] (R "mhcid")
                  , .ifI64 (R "eff_mpool") (R "nat_ok_b")
                      [ .ifI64 (R "pred_pool") (R "nlit_z")
                          [] (R "c0")
                          [ .ops
                              [ .subi64 (R "lit_m1") (R "mhcid") (R "c1")
                              , .callI64 (R "pred_e") "tlean_k_rebuild" [R "st", R "c7_rr", R "lit_m1", R "c0", R "c0"]
                              , .callI64 (R "pred_pl") "tlean_k_level_cons" [R "st", R "pred_e", R "c0"]
                              ]
                          ] (R "pred_pl")
                      ] (R "pred_pool")
                      [] (.proj "msp" 2)
                  , .ops
                      [ .selectI64 (R "lit_cnt") (R "nlit_z") (R "c0") (R "c1")
                      , .selectI64 (R "eff_cnt") (R "nat_ok_b") (R "lit_cnt") (.proj "msp" 1)
                      ]
                  , .whileStmts "rl" [R "rules", R "c0", R "c0"]
                      [R "rp", R "f_rhs", R "f_nf"]
                      [ .cmpi64 (R "rp_nz") .ugt (R "rp") (R "c0")
                      , .cmpi64 (R "fr_z") .eq (R "f_rhs") (R "c0")
                      , .andi1 (R "rl_go") (R "rp_nz") (R "fr_z")
                      ]
                      (R "rl_go")
                      [R "brp", R "b_rhs", R "b_nf"]
                      [ .ops
                          (stLoadArr (R "rcid") OFF_P_VAL (R "brp") 230 ++
                           stLoadArr (R "rp2") OFF_P_NEXT (R "brp") 240 ++
                           stLoadArr (R "rnf") OFF_P_VAL (R "rp2") 250 ++
                           stLoadArr (R "rp3") OFF_P_NEXT (R "rp2") 260 ++
                           stLoadArr (R "rrhs") OFF_P_VAL (R "rp3") 270 ++
                           stLoadArr (R "rnxt") OFF_P_NEXT (R "rp3") 280 ++
                           [ .addi64 (R "exp_ma") (R "ownerParams") (R "rnf")
                           , .cmpi64 (R "c_eq") .eq (R "rcid") (R "eff_cid")
                           , .cmpi64 (R "a_eq") .eq (R "eff_cnt") (R "exp_ma")
                           , .andi1 (R "hit") (R "c_eq") (R "a_eq")
                           , .selectI64 (R "nrhs") (R "hit") (R "rrhs") (R "b_rhs")
                           , .selectI64 (R "nnf") (R "hit") (R "rnf") (R "b_nf")
                           ])
                      ]
                      [R "rnxt", R "nrhs", R "nnf"]
                  , .ops [ .cmpi64 (R "hit_rl") .ugt (.proj "rl" 1) (R "c0") ]
                  , .ifI64 (R "r_hit") (R "hit_rl")
                      [ .ops [ .callI64 (R "rhs0") "tlean_k_e_subst_u" [R "st", (.proj "rl" 1), R "upar", R "hdlvls", R "termDepth"] ]
                      , .whileI64 "ap1" [R "c0", R "rhs0", (.proj "sp" 2)]
                          [R "i1", R "acc1", R "ap1_p"]
                          [ .cmpi64 (R "lt1") .ult (R "i1") (R "pfx_cnt")
                          , .cmpi64 (R "ap1_p_nz") .ugt (R "ap1_p") (R "c0")
                          , .andi1 (R "go1") (R "lt1") (R "ap1_p_nz")
                          ]
                          (R "go1")
                          [R "bi1", R "bacc1", R "bap1_p"]
                          (stLoadArr (R "arg1") OFF_P_VAL (R "bap1_p") 290 ++
                           stLoadArr (R "bap1_pn") OFF_P_NEXT (R "bap1_p") 295 ++
                           [ .callI64 (R "nacc1") "tlean_k_rebuild" [R "st", R "c3", R "bacc1", R "arg1", R "c0"]
                           , .addi64 (R "bi1n") (R "bi1") (R "c1")
                           ])
                          [R "bi1n", R "nacc1", R "bap1_pn"]
                      , .whileI64 "ap2s" [R "c0", R "eff_mpool"]
                          [R "i2s", R "p2s"]
                          [ .cmpi64 (R "lt2s") .ult (R "i2s") (R "ownerParams")
                          , .cmpi64 (R "p2s_nz") .ugt (R "p2s") (R "c0")
                          , .andi1 (R "go2s") (R "lt2s") (R "p2s_nz")
                          ]
                          (R "go2s")
                          [R "bi2s", R "bp2s"]
                          (stLoadArr (R "bp2sn") OFF_P_NEXT (R "bp2s") 298 ++
                           [ .addi64 (R "bi2sn") (R "bi2s") (R "c1") ])
                          [R "bi2sn", R "bp2sn"]
                      , .whileI64 "ap2" [R "c0", (.proj "ap1" 1), (.proj "ap2s" 1)]
                          [R "i2", R "acc2", R "p2"]
                          [ .cmpi64 (R "lt2") .ult (R "i2") (.proj "rl" 2)
                          , .cmpi64 (R "p2_nz") .ugt (R "p2") (R "c0")
                          , .andi1 (R "go2") (R "lt2") (R "p2_nz")
                          ]
                          (R "go2")
                          [R "bi2", R "bacc2", R "bp2"]
                          (stLoadArr (R "arg2") OFF_P_VAL (R "bp2") 300 ++
                           stLoadArr (R "bp2n") OFF_P_NEXT (R "bp2") 305 ++
                           [ .callI64 (R "nacc2") "tlean_k_rebuild" [R "st", R "c3", R "bacc2", R "arg2", R "c0"]
                           , .addi64 (R "bi2n") (R "bi2") (R "c1")
                           ])
                          [R "bi2n", R "nacc2", R "bp2n"]
                      , .ops [ .addi64 (R "skip_maj") (R "nidx") (R "c1") ]
                      , .whileI64 "ap3s" [R "c0", (.proj "ap1" 2)]
                          [R "i3s", R "p3s"]
                          [ .cmpi64 (R "lt3s") .ult (R "i3s") (R "skip_maj")
                          , .cmpi64 (R "p3s_nz") .ugt (R "p3s") (R "c0")
                          , .andi1 (R "go3s") (R "lt3s") (R "p3s_nz")
                          ]
                          (R "go3s")
                          [R "bi3s", R "bp3s"]
                          (stLoadArr (R "bp3sn") OFF_P_NEXT (R "bp3s") 308 ++
                           [ .addi64 (R "bi3sn") (R "bi3s") (R "c1") ])
                          [R "bi3sn", R "bp3sn"]
                      , .whileI64 "ap3" [(.proj "ap3s" 1), (.proj "ap2" 1)]
                          [R "p3", R "acc3"]
                          [ .cmpi64 (R "p3_nz") .ugt (R "p3") (R "c0") ]
                          (R "p3_nz")
                          [R "bp3", R "bacc3"]
                          (stLoadArr (R "arg3") OFF_P_VAL (R "bp3") 310 ++
                           stLoadArr (R "bp3n") OFF_P_NEXT (R "bp3") 315 ++
                           [ .callI64 (R "nacc3") "tlean_k_rebuild" [R "st", R "c3", R "bacc3", R "arg3", R "c0"] ])
                          [R "bp3n", R "nacc3"]
                      , .ops (if step then [] else
                                   [ .callI64 (R "wres") reduce ([R "st", (.proj "ap3" 1), R "fuel"] ++ extra) ])
                      ] (if step then .proj "ap3" 1 else R "wres") [] (R "c0")
                  ] (R "r_hit") [] (R "c0")
              ] (R "r_ct") [] (R "c0")
          ]
          (R "r_maj")
          []
          (R "c0")
          ]
          (R "res_in")
          []
          (R "c0")
      ]
    retVal := R "res"
  }

def lowerKernelReduceRec : MLIRFunc := lowerKernelReduceRecMode false false

/-- Return the registered rule application before evaluating its result. -/
def lowerKernelIota : MLIRFunc := lowerKernelReduceRecMode false true

def lowerKernelSeekRec : MLIRFunc := lowerKernelReduceRecMode true false

/-- `@tlean_k_reduce_nat(%st, %e, %fuel) -> i64` (`0` if not a binary Nat literal op) -/
def lowerKernelReduceNat : MLIRFunc :=
  { name := "tlean_k_reduce_nat"
    params := [(R "st", .ptr), (R "e", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
           , .constI64 (R "c3") 3, .constI64 (R "c7") 7, .constI64 (R "c63") 63
           , .constI64 (R "maxW") 18446744073709551615
           ] ++
           stLoadArr (R "etg") OFF_E_TAG (R "e") 10 ++
           stLoadArr (R "fn1") OFF_E_A (R "e") 20 ++
           stLoadArr (R "y") OFF_E_B (R "e") 30 ++
           [ .cmpi64 (R "e_ap") .eq (R "etg") (R "c3")
           , .selectI64 (R "sfn1") (R "e_ap") (R "fn1") (R "c0") ] ++
           stLoadArr (R "f1tg") OFF_E_TAG (R "sfn1") 40 ++
           stLoadArr (R "hd") OFF_E_A (R "sfn1") 50 ++
           stLoadArr (R "x") OFF_E_B (R "sfn1") 60 ++
           [ .cmpi64 (R "f1_ap") .eq (R "f1tg") (R "c3")
           , .andi1 (R "ap2") (R "e_ap") (R "f1_ap")
           , .selectI64 (R "shd") (R "ap2") (R "hd") (R "c0") ] ++
           stLoadArr (R "htg") OFF_E_TAG (R "shd") 70 ++
           stLoadArr (R "cid") OFF_E_A (R "shd") 80 ++
           stLoadConst (R "cAdd") K_NAT_ADD_CID 90 ++
           stLoadConst (R "cSub") K_NAT_SUB_CID 100 ++
           stLoadConst (R "cMul") K_NAT_MUL_CID 110 ++
           stLoadConst (R "cDiv") K_NAT_DIV_CID 120 ++
           stLoadConst (R "cMod") K_NAT_MOD_CID 130 ++
           stLoadConst (R "cPow") K_NAT_POW_CID 140 ++
           stLoadConst (R "cBeq") K_NAT_BEQ_CID 150 ++
           stLoadConst (R "cBle") K_NAT_BLE_CID 160 ++
           [ .cmpi64 (R "h_c2") .eq (R "htg") (R "c2")
           , .cmpi64 (R "cid_nz") .ugt (R "cid") (R "c0")
           , .andi1 (R "h_ok0") (R "ap2") (R "h_c2")
           , .andi1 (R "h_ok") (R "h_ok0") (R "cid_nz")
           , .cmpi64 (R "is_add") .eq (R "cid") (R "cAdd")
           , .cmpi64 (R "is_sub") .eq (R "cid") (R "cSub")
           , .cmpi64 (R "is_mul") .eq (R "cid") (R "cMul")
           , .cmpi64 (R "is_div") .eq (R "cid") (R "cDiv")
           , .cmpi64 (R "is_mod") .eq (R "cid") (R "cMod")
           , .cmpi64 (R "is_pow") .eq (R "cid") (R "cPow")
           , .cmpi64 (R "is_beq") .eq (R "cid") (R "cBeq")
           , .cmpi64 (R "is_ble") .eq (R "cid") (R "cBle")
           , .ori1 (R "g01") (R "is_add") (R "is_sub")
           , .ori1 (R "g23") (R "is_mul") (R "is_div")
           , .ori1 (R "g45") (R "is_mod") (R "is_pow")
           , .ori1 (R "g67") (R "is_beq") (R "is_ble")
           , .ori1 (R "g03") (R "g01") (R "g23")
           , .ori1 (R "g47") (R "g45") (R "g67")
           , .ori1 (R "any_op") (R "g03") (R "g47")
           , .andi1 (R "go") (R "h_ok") (R "any_op")
           ])
      , .ifI64 (R "res") (R "go")
          [ .ops
              ([ .callI64 (R "xw") "tlean_k_whnf" [R "st", R "x", R "fuel"]
               , .callI64 (R "yw") "tlean_k_whnf" [R "st", R "y", R "fuel"]
               ] ++
               stLoadArr (R "xtg") OFF_E_TAG (R "xw") 170 ++
               stLoadArr (R "va") OFF_E_A (R "xw") 180 ++
               stLoadArr (R "ytg") OFF_E_TAG (R "yw") 190 ++
               stLoadArr (R "vb") OFF_E_A (R "yw") 200 ++
               [ .cmpi64 (R "xl") .eq (R "xtg") (R "c7")
               , .cmpi64 (R "yl") .eq (R "ytg") (R "c7")
               , .andi1 (R "lits") (R "xl") (R "yl")
               ])
          , .ifI64 (R "r_lits") (R "lits")
              [ .ifI64 (R "r_add") (R "is_add")
                  [ .ops
                      [ .subi64 (R "add_lim") (R "maxW") (R "vb")
                      , .cmpi64 (R "add_gt") .ugt (R "va") (R "add_lim")
                      , .selectI64 (R "add_ok_i") (R "add_gt") (R "c0") (R "c1")
                      , .cmpi64 (R "add_ok") .eq (R "add_ok_i") (R "c1")
                      ]
                  , .ifI64 (R "r_add_ok") (R "add_ok")
                      [ .ops [ .addi64 (R "sum") (R "va") (R "vb")
                             , .callI64 (R "e_add") "tlean_k_rebuild" [R "st", R "c7", R "sum", R "c0", R "c0"] ] ]
                      (R "e_add") [] (R "c0")
                  ] (R "r_add_ok")
                  [ .ifI64 (R "r_sub") (R "is_sub")
                      [ .ops
                          [ .cmpi64 (R "va_gt") .ugt (R "va") (R "vb")
                          , .subi64 (R "diff") (R "va") (R "vb")
                          , .selectI64 (R "sub_v") (R "va_gt") (R "diff") (R "c0")
                          , .callI64 (R "e_sub") "tlean_k_rebuild" [R "st", R "c7", R "sub_v", R "c0", R "c0"]
                          ]
                      ] (R "e_sub")
                      [ .ifI64 (R "r_mul") (R "is_mul")
                          [ .ops
                              [ .cmpi64 (R "vb0") .eq (R "vb") (R "c0")
                              , .selectI64 (R "s_vb") (R "vb0") (R "c1") (R "vb")
                              , .divui64 (R "m_lim") (R "maxW") (R "s_vb")
                              , .cmpi64 (R "m_gt") .ugt (R "va") (R "m_lim")
                              , .selectI64 (R "m_fit_i") (R "m_gt") (R "c0") (R "c1")
                              , .cmpi64 (R "m_fit") .eq (R "m_fit_i") (R "c1")
                              , .ori1 (R "mul_ok") (R "vb0") (R "m_fit")
                              ]
                          , .ifI64 (R "r_mul_ok") (R "mul_ok")
                              [ .ops [ .mulI64 (R "prod") (R "va") (R "vb")
                                     , .callI64 (R "e_mul") "tlean_k_rebuild" [R "st", R "c7", R "prod", R "c0", R "c0"] ] ]
                              (R "e_mul") [] (R "c0")
                          ] (R "r_mul_ok")
                          [ .ifI64 (R "r_div") (R "is_div")
                              [ .ops
                                  [ .cmpi64 (R "vb0d") .eq (R "vb") (R "c0")
                                  , .selectI64 (R "d_vb") (R "vb0d") (R "c1") (R "vb")
                                  , .divui64 (R "q") (R "va") (R "d_vb")
                                  , .selectI64 (R "div_v") (R "vb0d") (R "c0") (R "q")
                                  , .callI64 (R "e_div") "tlean_k_rebuild" [R "st", R "c7", R "div_v", R "c0", R "c0"]
                                  ]
                              ] (R "e_div")
                              [ .ifI64 (R "r_mod") (R "is_mod")
                                  [ .ops
                                      [ .cmpi64 (R "vb0m") .eq (R "vb") (R "c0")
                                      , .selectI64 (R "m_vb") (R "vb0m") (R "c1") (R "vb")
                                      , .remui64 (R "rem") (R "va") (R "m_vb")
                                      , .selectI64 (R "mod_v") (R "vb0m") (R "va") (R "rem")
                                      , .callI64 (R "e_mod") "tlean_k_rebuild" [R "st", R "c7", R "mod_v", R "c0", R "c0"]
                                      ]
                                  ] (R "e_mod")
                                  [ .ifI64 (R "r_pow") (R "is_pow")
                                      [ .ops
                                          [ .cmpi64 (R "vb_gt63") .ugt (R "vb") (R "c63")
                                          , .selectI64 (R "pw_ok_i") (R "vb_gt63") (R "c0") (R "c1")
                                          , .cmpi64 (R "pw_go0") .eq (R "pw_ok_i") (R "c1")
                                          ]
                                      , .ifI64 (R "r_pw") (R "pw_go0")
                                          [ .whileI64 "pwl" [R "c0", R "c1", R "c1"]
                                              [R "pi", R "pacc", R "pok"]
                                              [ .cmpi64 (R "pi_lt") .ult (R "pi") (R "vb")
                                              , .cmpi64 (R "pok1") .eq (R "pok") (R "c1")
                                              , .andi1 (R "p_go") (R "pi_lt") (R "pok1")
                                              ]
                                              (R "p_go")
                                              [R "bpi", R "bpacc", R "bpok"]
                                              [ .cmpi64 (R "va0") .eq (R "va") (R "c0")
                                              , .selectI64 (R "s_va") (R "va0") (R "c1") (R "va")
                                              , .divui64 (R "p_lim") (R "maxW") (R "s_va")
                                              , .cmpi64 (R "p_gt") .ugt (R "bpacc") (R "p_lim")
                                              , .selectI64 (R "p_fit_i") (R "p_gt") (R "c0") (R "c1")
                                              , .cmpi64 (R "p_fit") .eq (R "p_fit_i") (R "c1")
                                              , .ori1 (R "p_step_ok") (R "va0") (R "p_fit")
                                              , .mulI64 (R "nacc0") (R "bpacc") (R "va")
                                              , .selectI64 (R "nacc") (R "p_step_ok") (R "nacc0") (R "bpacc")
                                              , .selectI64 (R "npok") (R "p_step_ok") (R "c1") (R "c0")
                                              , .addi64 (R "bpi1") (R "bpi") (R "c1")
                                              ]
                                              [R "bpi1", R "nacc", R "npok"]
                                          , .ops [ .cmpi64 (R "pw_ok") .eq (.proj "pwl" 2) (R "c1") ]
                                          , .ifI64 (R "r_pw_ok") (R "pw_ok")
                                              [ .ops [ .callI64 (R "e_pow") "tlean_k_rebuild" [R "st", R "c7", (.proj "pwl" 1), R "c0", R "c0"] ] ]
                                              (R "e_pow") [] (R "c0")
                                          ] (R "r_pw_ok") [] (R "c0")
                                      ] (R "r_pw")
                                      [ .ops
                                          (stLoadConst (R "bt_cid") K_BOOL_TRUE_CID 210 ++
                                           stLoadConst (R "bf_cid") K_BOOL_FALSE_CID 220 ++
                                           [ .cmpi64 (R "bt_nz") .ugt (R "bt_cid") (R "c0")
                                           , .cmpi64 (R "bf_nz") .ugt (R "bf_cid") (R "c0")
                                           , .andi1 (R "bools_ok") (R "bt_nz") (R "bf_nz")
                                           ])
                                      , .ifI64 (R "r_bool") (R "bools_ok")
                                          [ .ops
                                              [ .cmpi64 (R "va_eq_vb") .eq (R "va") (R "vb")
                                              , .cmpi64 (R "va_gt_vb") .ugt (R "va") (R "vb")
                                              , .selectI64 (R "eq_i") (R "va_eq_vb") (R "c1") (R "c0")
                                              , .selectI64 (R "le_i") (R "va_gt_vb") (R "c0") (R "c1")
                                              , .selectI64 (R "b_i") (R "is_beq") (R "eq_i") (R "le_i")
                                              , .cmpi64 (R "b_true") .eq (R "b_i") (R "c1")
                                              , .selectI64 (R "bcid") (R "b_true") (R "bt_cid") (R "bf_cid")
                                              , .callI64 (R "e_bool") "tlean_k_rebuild" [R "st", R "c2", R "bcid", R "c0", R "c0"]
                                              ]
                                          ] (R "e_bool") [] (R "c0")
                                      ] (R "r_bool")
                                  ] (R "r_pow")
                              ] (R "r_mod")
                          ] (R "r_div")
                      ] (R "r_mul")
                  ] (R "r_sub")
              ] (R "r_add")
              [] (R "c0")
          , .ops [ .cmpi64 (R "got_word") .ugt (R "r_lits") (R "c0") ]
          , .ifI64 (R "maybe_wide") (R "got_word") [] (R "r_lits")
              [ .ops
                  (lowerNatTag (R "xtg") (R "c7") (R "closedBase") 300 ++
                   [ .callI64 (R "wide") "tlean_k_wide_op" [R "st", R "cid", R "xw", R "yw"]
                   , .constI64 (R "wideTag") wideNatTag
                   , .cmpi64 (R "wideExponent") .eq (R "ytg") (R "wideTag")
                   , .cmpi64 (R "noResult") .eq (R "wide") (R "c0")
                   , .andi1 (R "largePower") (R "wideExponent") (R "is_pow")
                   , .andi1 (R "noPower") (R "largePower") (R "noResult")
                   , .andi1 (R "retain") (R "noPower") (R "closedBase")
                   , .selectI64 (R "computed") (R "retain") (R "e") (R "wide") ]) ]
              (R "computed")
          ] (R "maybe_wide")
          [] (R "c0")
      ]
  }

/-- `@tlean_k_reduce_nat_args(%st, %cid, %x, %y, %fuel) -> i64` (`0` if not a binary Nat literal op). -/
def lowerKernelReduceNatArgs : MLIRFunc :=
  { name := "tlean_k_reduce_nat_args"
    params := [(R "st", .ptr), (R "cid", .i64), (R "x", .i64), (R "y", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
           , .constI64 (R "c3") 3, .constI64 (R "c7") 7, .constI64 (R "c63") 63
           , .constI64 (R "maxW") 18446744073709551615
           ] ++
           stLoadConst (R "cAdd") K_NAT_ADD_CID 90 ++
           stLoadConst (R "cSub") K_NAT_SUB_CID 100 ++
           stLoadConst (R "cMul") K_NAT_MUL_CID 110 ++
           stLoadConst (R "cDiv") K_NAT_DIV_CID 120 ++
           stLoadConst (R "cMod") K_NAT_MOD_CID 130 ++
           stLoadConst (R "cPow") K_NAT_POW_CID 140 ++
           stLoadConst (R "cBeq") K_NAT_BEQ_CID 150 ++
           stLoadConst (R "cBle") K_NAT_BLE_CID 160 ++
           [ .cmpi64 (R "cid_nz") .ugt (R "cid") (R "c0")
           , .cmpi64 (R "is_add") .eq (R "cid") (R "cAdd")
           , .cmpi64 (R "is_sub") .eq (R "cid") (R "cSub")
           , .cmpi64 (R "is_mul") .eq (R "cid") (R "cMul")
           , .cmpi64 (R "is_div") .eq (R "cid") (R "cDiv")
           , .cmpi64 (R "is_mod") .eq (R "cid") (R "cMod")
           , .cmpi64 (R "is_pow") .eq (R "cid") (R "cPow")
           , .cmpi64 (R "is_beq") .eq (R "cid") (R "cBeq")
           , .cmpi64 (R "is_ble") .eq (R "cid") (R "cBle")
           , .ori1 (R "g01") (R "is_add") (R "is_sub")
           , .ori1 (R "g23") (R "is_mul") (R "is_div")
           , .ori1 (R "g45") (R "is_mod") (R "is_pow")
           , .ori1 (R "g67") (R "is_beq") (R "is_ble")
           , .ori1 (R "g03") (R "g01") (R "g23")
           , .ori1 (R "g47") (R "g45") (R "g67")
           , .ori1 (R "any_op") (R "g03") (R "g47")
           , .andi1 (R "go") (R "cid_nz") (R "any_op")
           ])
      , .ifI64 (R "res") (R "go")
          [ .ops
              ([ .callI64 (R "xw") "tlean_k_whnf" [R "st", R "x", R "fuel"]
               , .callI64 (R "yw") "tlean_k_whnf" [R "st", R "y", R "fuel"]
               ] ++
               stLoadArr (R "xtg") OFF_E_TAG (R "xw") 170 ++
               stLoadArr (R "va") OFF_E_A (R "xw") 180 ++
               stLoadArr (R "ytg") OFF_E_TAG (R "yw") 190 ++
               stLoadArr (R "vb") OFF_E_A (R "yw") 200 ++
               [ .cmpi64 (R "xl") .eq (R "xtg") (R "c7")
               , .cmpi64 (R "yl") .eq (R "ytg") (R "c7")
               , .andi1 (R "lits") (R "xl") (R "yl")
               ])
          , .ifI64 (R "r_lits") (R "lits")
              [ .ifI64 (R "r_add") (R "is_add")
                  [ .ops
                      [ .subi64 (R "add_lim") (R "maxW") (R "vb")
                      , .cmpi64 (R "add_gt") .ugt (R "va") (R "add_lim")
                      , .selectI64 (R "add_ok_i") (R "add_gt") (R "c0") (R "c1")
                      , .cmpi64 (R "add_ok") .eq (R "add_ok_i") (R "c1")
                      ]
                  , .ifI64 (R "r_add_ok") (R "add_ok")
                      [ .ops [ .addi64 (R "sum") (R "va") (R "vb")
                             , .callI64 (R "e_add") "tlean_k_rebuild" [R "st", R "c7", R "sum", R "c0", R "c0"] ] ]
                      (R "e_add") [] (R "c0")
                  ] (R "r_add_ok")
                  [ .ifI64 (R "r_sub") (R "is_sub")
                      [ .ops
                          [ .cmpi64 (R "va_gt") .ugt (R "va") (R "vb")
                          , .subi64 (R "diff") (R "va") (R "vb")
                          , .selectI64 (R "sub_v") (R "va_gt") (R "diff") (R "c0")
                          , .callI64 (R "e_sub") "tlean_k_rebuild" [R "st", R "c7", R "sub_v", R "c0", R "c0"]
                          ]
                      ] (R "e_sub")
                      [ .ifI64 (R "r_mul") (R "is_mul")
                          [ .ops
                              [ .cmpi64 (R "vb0") .eq (R "vb") (R "c0")
                              , .selectI64 (R "s_vb") (R "vb0") (R "c1") (R "vb")
                              , .divui64 (R "m_lim") (R "maxW") (R "s_vb")
                              , .cmpi64 (R "m_gt") .ugt (R "va") (R "m_lim")
                              , .selectI64 (R "m_fit_i") (R "m_gt") (R "c0") (R "c1")
                              , .cmpi64 (R "m_fit") .eq (R "m_fit_i") (R "c1")
                              , .ori1 (R "mul_ok") (R "vb0") (R "m_fit")
                              ]
                          , .ifI64 (R "r_mul_ok") (R "mul_ok")
                              [ .ops [ .mulI64 (R "prod") (R "va") (R "vb")
                                     , .callI64 (R "e_mul") "tlean_k_rebuild" [R "st", R "c7", R "prod", R "c0", R "c0"] ] ]
                              (R "e_mul") [] (R "c0")
                          ] (R "r_mul_ok")
                          [ .ifI64 (R "r_div") (R "is_div")
                              [ .ops
                                  [ .cmpi64 (R "vb0d") .eq (R "vb") (R "c0")
                                  , .selectI64 (R "d_vb") (R "vb0d") (R "c1") (R "vb")
                                  , .divui64 (R "q") (R "va") (R "d_vb")
                                  , .selectI64 (R "div_v") (R "vb0d") (R "c0") (R "q")
                                  , .callI64 (R "e_div") "tlean_k_rebuild" [R "st", R "c7", R "div_v", R "c0", R "c0"]
                                  ]
                              ] (R "e_div")
                              [ .ifI64 (R "r_mod") (R "is_mod")
                                  [ .ops
                                      [ .cmpi64 (R "vb0m") .eq (R "vb") (R "c0")
                                      , .selectI64 (R "m_vb") (R "vb0m") (R "c1") (R "vb")
                                      , .remui64 (R "rem") (R "va") (R "m_vb")
                                      , .selectI64 (R "mod_v") (R "vb0m") (R "va") (R "rem")
                                      , .callI64 (R "e_mod") "tlean_k_rebuild" [R "st", R "c7", R "mod_v", R "c0", R "c0"]
                                      ]
                                  ] (R "e_mod")
                                  [ .ifI64 (R "r_pow") (R "is_pow")
                                      [ .ops
                                          [ .cmpi64 (R "vb_gt63") .ugt (R "vb") (R "c63")
                                          , .selectI64 (R "pw_ok_i") (R "vb_gt63") (R "c0") (R "c1")
                                          , .cmpi64 (R "pw_go0") .eq (R "pw_ok_i") (R "c1")
                                          ]
                                      , .ifI64 (R "r_pw") (R "pw_go0")
                                          [ .whileI64 "pwl" [R "c0", R "c1", R "c1"]
                                              [R "pi", R "pacc", R "pok"]
                                              [ .cmpi64 (R "pi_lt") .ult (R "pi") (R "vb")
                                              , .cmpi64 (R "pok1") .eq (R "pok") (R "c1")
                                              , .andi1 (R "p_go") (R "pi_lt") (R "pok1")
                                              ]
                                              (R "p_go")
                                              [R "bpi", R "bpacc", R "bpok"]
                                              [ .cmpi64 (R "va0") .eq (R "va") (R "c0")
                                              , .selectI64 (R "s_va") (R "va0") (R "c1") (R "va")
                                              , .divui64 (R "p_lim") (R "maxW") (R "s_va")
                                              , .cmpi64 (R "p_gt") .ugt (R "bpacc") (R "p_lim")
                                              , .selectI64 (R "p_fit_i") (R "p_gt") (R "c0") (R "c1")
                                              , .cmpi64 (R "p_fit") .eq (R "p_fit_i") (R "c1")
                                              , .ori1 (R "p_step_ok") (R "va0") (R "p_fit")
                                              , .mulI64 (R "nacc0") (R "bpacc") (R "va")
                                              , .selectI64 (R "nacc") (R "p_step_ok") (R "nacc0") (R "bpacc")
                                              , .selectI64 (R "npok") (R "p_step_ok") (R "c1") (R "c0")
                                              , .addi64 (R "bpi1") (R "bpi") (R "c1")
                                              ]
                                              [R "bpi1", R "nacc", R "npok"]
                                          , .ops [ .cmpi64 (R "pw_ok") .eq (.proj "pwl" 2) (R "c1") ]
                                          , .ifI64 (R "r_pw_ok") (R "pw_ok")
                                              [ .ops [ .callI64 (R "e_pow") "tlean_k_rebuild" [R "st", R "c7", (.proj "pwl" 1), R "c0", R "c0"] ] ]
                                              (R "e_pow") [] (R "c0")
                                          ] (R "r_pw_ok") [] (R "c0")
                                      ] (R "r_pw")
                                      [ .ops
                                          (stLoadConst (R "bt_cid") K_BOOL_TRUE_CID 210 ++
                                           stLoadConst (R "bf_cid") K_BOOL_FALSE_CID 220 ++
                                           [ .cmpi64 (R "bt_nz") .ugt (R "bt_cid") (R "c0")
                                           , .cmpi64 (R "bf_nz") .ugt (R "bf_cid") (R "c0")
                                           , .andi1 (R "bools_ok") (R "bt_nz") (R "bf_nz")
                                           ])
                                      , .ifI64 (R "r_bool") (R "bools_ok")
                                          [ .ops
                                              [ .cmpi64 (R "va_eq_vb") .eq (R "va") (R "vb")
                                              , .cmpi64 (R "va_gt_vb") .ugt (R "va") (R "vb")
                                              , .selectI64 (R "eq_i") (R "va_eq_vb") (R "c1") (R "c0")
                                              , .selectI64 (R "le_i") (R "va_gt_vb") (R "c0") (R "c1")
                                              , .selectI64 (R "b_i") (R "is_beq") (R "eq_i") (R "le_i")
                                              , .cmpi64 (R "b_true") .eq (R "b_i") (R "c1")
                                              , .selectI64 (R "bcid") (R "b_true") (R "bt_cid") (R "bf_cid")
                                              , .callI64 (R "e_bool") "tlean_k_rebuild" [R "st", R "c2", R "bcid", R "c0", R "c0"]
                                              ]
                                          ] (R "e_bool") [] (R "c0")
                                      ] (R "r_bool")
                                  ] (R "r_pow")
                              ] (R "r_mod")
                          ] (R "r_div")
                      ] (R "r_mul")
                  ] (R "r_sub")
              ] (R "r_add")
              [] (R "c0")
          , .ops [ .cmpi64 (R "got_word") .ugt (R "r_lits") (R "c0") ]
          , .ifI64 (R "maybe_wide") (R "got_word") [] (R "r_lits")
              [ .ops
                  (lowerNatTag (R "xtg") (R "c7") (R "closedBase") 300 ++
                   [ .callI64 (R "wide") "tlean_k_wide_op" [R "st", R "cid", R "xw", R "yw"]
                   , .constI64 (R "wideTag") wideNatTag
                   , .cmpi64 (R "wideExponent") .eq (R "ytg") (R "wideTag")
                   , .cmpi64 (R "noResult") .eq (R "wide") (R "c0")
                   , .andi1 (R "largePower") (R "wideExponent") (R "is_pow")
                   , .andi1 (R "noPower") (R "largePower") (R "noResult")
                   , .andi1 (R "retain") (R "noPower") (R "closedBase")
                   , .selectI64 (R "computed") (R "retain") (R "maxW") (R "wide") ]) ]
              (R "computed")
          ] (R "maybe_wide")
          [] (R "c0")
      ]
  }

/-- Spine-in-place iota reduction for registered `#REC` recursors.
    Reads spine args from `OFF_WORK_D[sp0 .. sp0 + argc - 1]` (reverse order:
    `arg_0` is at `sp0 + argc - 1`). On match, writes the new spine args into
    `OFF_WORK_D[sp0 .. sp0 + new_argc - 1]`, updates `K_SPINE_SP := sp0 + new_argc`,
    and returns `rhs0` (`> 0`). Returns `0` without modifying `OFF_WORK_D` or
    `K_SPINE_SP` if no rule matches. -/
def lowerKernelReduceRecSpine : MLIRFunc :=
  { name := "tlean_k_reduce_rec_spine"
    params := [(R "st", .ptr), (R "hdcid", .i64), (R "hdlvls", .i64),
               (R "sp0", .i64), (R "argc", .i64), (R "fuel", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
          , .constI64 (R "c3") 3, .constI64 (R "c4") 4, .constI64 (R "c5") 5
          , .constI64 (R "c32_rr") 32
          , .constI64 (R "c128") 128, .constI64 (R "wcap") WORK_CAP
          , .constI64 (R "termDepth") streamTermDepth
          , .constI64 (R "ccap_rr") C_CAP
          , .constI64 (R "tbit_rr") THUNK_BIT
          , .constI64 (R "maxCanon_rr") THUNK_MAX_CANON
          , .constI64 (R "low32_rr") THUNK_LOW32_MASK
          , .cmpi64 (R "hdc_in_rr") .ult (R "hdcid") (R "ccap_rr")
          ]
      , .ifI64 (R "res") (R "hdc_in_rr")
          [ .ops
              (stLoadArr (R "hdcd") OFF_C_DEF (R "hdcid") 80 ++
               stLoadArr (R "hdnu") OFF_C_NPARAMS (R "hdcid") 90 ++
               [ .callI64 (R "lnu") "tlean_k_pool_len" [R "st", R "hdlvls"]
               , .cmpi64 (R "h_r5") .eq (R "hdcd") (R "c5")
               , .cmpi64 (R "h_nu") .eq (R "lnu") (R "hdnu")
               , .andi1 (R "is_rec") (R "h_r5") (R "h_nu")
               ])
          , .ifI64 (R "res_in") (R "is_rec")
              [ .ops
                  (stLoadArr (R "np") OFF_C_REC_NP (R "hdcid") 100 ++
                   stLoadArr (R "nmot") OFF_C_REC_NMOT (R "hdcid") 110 ++
                   stLoadArr (R "nmin") OFF_C_REC_NMIN (R "hdcid") 120 ++
                   stLoadArr (R "nidx") OFF_C_REC_NIDX (R "hdcid") 130 ++
                   stLoadArr (R "rules") OFF_C_REC_RULES (R "hdcid") 140 ++
                   stLoadArr (R "upar") OFF_C_UPARAMS (R "hdcid") 150 ++
                   stLoadArr (R "majorInfo") OFF_REC_MAJOR_PARAMS (R "hdcid") 3100 ++
                   [ .cmpi64 (R "specialMajor") .ugt (R "majorInfo") (R "c0")
                   , .subi64 (R "explicitParams") (R "majorInfo") (R "c1")
                   , .selectI64 (R "ownerParams") (R "specialMajor") (R "explicitParams") (R "np")
                   , .addi64 (R "p1") (R "np") (R "nmot")
                   , .addi64 (R "pfx_cnt") (R "p1") (R "nmin")
                   , .addi64 (R "maj_idx") (R "pfx_cnt") (R "nidx")
                   , .cmpi64 (R "has_maj") .ugt (R "argc") (R "maj_idx")
                   ])
              , .ifI64 (R "r_maj") (R "has_maj")
                  [ .ops
                      ([ .subi64 (R "am1") (R "argc") (R "c1")
                       , .subi64 (R "maj_rel") (R "am1") (R "maj_idx")
                       , .addi64 (R "maj_slot") (R "sp0") (R "maj_rel")
                       ] ++
                       stLoadArr (R "maj") OFF_WORK_D (R "maj_slot") 155 ++
                       [ .constI64 (R "ecap_rr") E_CAP
                       , .cmpi64 (R "maj_th_in") .ugt (R "maj") (R "maxCanon_rr")
                       , .subi64 (R "m_tp") (R "maj") (R "tbit_rr")
                       , .shrui64 (R "m_h") (R "m_tp") (R "c32_rr")
                       , .andi64 (R "m_raw") (R "maj") (R "low32_rr") ])
                  , .ifI64 (R "th_ctor_pk") (R "maj_th_in")
                      [ .whileI64 "th_msp" [R "m_raw", R "c0"]
                          [R "tm_cur", R "tm_cnt"]
                          ([ .cmpi64 (R "tmp") .ugt (R "tm_cur") (R "c0")
                           , .cmpi64 (R "tml") .ult (R "tm_cur") (R "ecap_rr")
                           , .andi1 (R "tmok") (R "tmp") (R "tml")
                           , .selectI64 (R "tmsl") (R "tmok") (R "tm_cur") (R "c0") ] ++
                           stLoadArr (R "tmtg") OFF_E_TAG (R "tmsl") 3170 ++
                           [ .cmpi64 (R "tmap") .eq (R "tmtg") (R "c3")
                           , .cmpi64 (R "tmlt") .ult (R "tm_cnt") (R "c128")
                           , .andi1 (R "tmg0") (R "tmok") (R "tmap")
                           , .andi1 (R "tmgo") (R "tmg0") (R "tmlt") ])
                          (R "tmgo")
                          [R "btm_cur", R "btm_cnt"]
                          (stLoadArr (R "btm_fn") OFF_E_A (R "btm_cur") 3175 ++
                           stLoadArr (R "btm_arg") OFF_E_B (R "btm_cur") 3180 ++
                           stStoreArr OFF_WORK_A (R "btm_cnt") (R "btm_arg") 3185 ++
                           [ .addi64 (R "btm_cnt1") (R "btm_cnt") (R "c1") ])
                          [R "btm_fn", R "btm_cnt1"]
                      , .ops
                          ([ .cmpi64 (R "thp") .ugt (.proj "th_msp" 0) (R "c0")
                           , .cmpi64 (R "thl") .ult (.proj "th_msp" 0) (R "ecap_rr")
                           , .andi1 (R "thok") (R "thp") (R "thl")
                           , .selectI64 (R "thsl") (R "thok") (.proj "th_msp" 0) (R "c0") ] ++
                           stLoadArr (R "thtg") OFF_E_TAG (R "thsl") 3190 ++
                           stLoadArr (R "thcid") OFF_E_A (R "thsl") 3195 ++
                           stLoadConst (R "th_ns") K_NAT_SUCC_CID 3200 ++
                           [ .cmpi64 (R "th_c2") .eq (R "thtg") (R "c2")
                           , .cmpi64 (R "th_in") .ult (R "thcid") (R "ccap_rr")
                           , .andi1 (R "th_c0") (R "thok") (R "th_c2")
                           , .andi1 (R "th_cok") (R "th_c0") (R "th_in")
                           , .selectI64 (R "th_csl") (R "th_cok") (R "thcid") (R "c0") ] ++
                           stLoadArr (R "th_cd") OFF_C_DEF (R "th_csl") 3205 ++
                           [ .cmpi64 (R "th_c4") .eq (R "th_cd") (R "c4")
                           , .cmpi64 (R "th_isns") .eq (R "thcid") (R "th_ns")
                           , .selectI64 (R "th_nns_i") (R "th_isns") (R "c0") (R "c1")
                           , .cmpi64 (R "th_nns") .eq (R "th_nns_i") (R "c1")
                           , .andi1 (R "th_d0") (R "th_cok") (R "th_c4")
                           , .andi1 (R "th_is_ctor") (R "th_d0") (R "th_nns")
                           , .addi64 (R "th_cnt_p1") (.proj "th_msp" 1) (R "c1")
                           , .shli64 (R "th_cnt_hi") (R "th_cnt_p1") (R "c32_rr")
                           , .ori64 (R "th_pk_v") (R "th_cnt_hi") (R "thcid")
                           , .selectI64 (R "th_pk_out") (R "th_is_ctor") (R "th_pk_v") (R "c0") ]) ]
                      (R "th_pk_out") [] (R "c0")
                  , .ops
                      [ .cmpi64 (R "is_lc") .ugt (R "th_ctor_pk") (R "c0")
                      , .selectI64 (R "not_lc_i") (R "is_lc") (R "c0") (R "c1")
                      , .cmpi64 (R "not_lc") .eq (R "not_lc_i") (R "c1")
                      , .shrui64 (R "lc_len_p1") (R "th_ctor_pk") (R "c32_rr")
                      , .subi64 (R "lc_len") (R "lc_len_p1") (R "c1")
                      , .andi64 (R "lc_cid") (R "th_ctor_pk") (R "low32_rr") ]
                  , .ifI64 (R "rawMajor") (R "is_lc")
                      [] (R "c0")
                      [ .ifI64 (R "maj_can_in") (R "maj_th_in")
                          [ .ops [ .callI64 (R "maj_m_in") "tlean_k_materialize_thunk" [R "st", R "maj", R "termDepth"] ] ]
                          (R "maj_m_in") [] (R "maj")
                      , .ops [ .callI64 (R "rm_can") "tlean_k_whnf" [R "st", R "maj_can_in", R "fuel"] ] ]
                      (R "rm_can")
                  , .ifI64 (R "majw") (R "is_lc")
                      [] (R "c0")
                      [ .whileI64 "rm_peek" [R "rawMajor", R "c0"]
                          [R "rm_cur", R "rm_cnt"]
                          (stLoadArr (R "rm_tg") OFF_E_TAG (R "rm_cur") 156 ++
                           [ .cmpi64 (R "rm_isap") .eq (R "rm_tg") (R "c3")
                           , .cmpi64 (R "rm_lt") .ult (R "rm_cnt") (R "c128")
                           , .andi1 (R "rm_go") (R "rm_isap") (R "rm_lt") ])
                          (R "rm_go")
                          [R "brm_cur", R "brm_cnt"]
                          (stLoadArr (R "brm_fn") OFF_E_A (R "brm_cur") 157 ++
                           [ .addi64 (R "brm_cnt1") (R "brm_cnt") (R "c1") ])
                          [R "brm_fn", R "brm_cnt1"]
                      , .ops
                          (stLoadArr (R "rmh_tg") OFF_E_TAG (.proj "rm_peek" 0) 158 ++
                           stLoadArr (R "rmh_a") OFF_E_A (.proj "rm_peek" 0) 159 ++
                           [ .constI64 (R "c7_pk") 7
                           , .cmpi64 (R "rm_is7") .eq (R "rmh_tg") (R "c7_pk")
                           , .cmpi64 (R "rm_c0") .eq (.proj "rm_peek" 1) (R "c0")
                           , .andi1 (R "rm_natlit") (R "rm_is7") (R "rm_c0")
                           , .cmpi64 (R "rm_is2") .eq (R "rmh_tg") (R "c2")
                           , .cmpi64 (R "rm_inb") .ult (R "rmh_a") (R "ccap_rr")
                           , .andi1 (R "rm_c2ok") (R "rm_is2") (R "rm_inb")
                           , .selectI64 (R "rm_cid") (R "rm_c2ok") (R "rmh_a") (R "c0") ] ++
                           stLoadArr (R "rm_cd") OFF_C_DEF (R "rm_cid") 3160 ++
                           [ .cmpi64 (R "rm_is4") .eq (R "rm_cd") (R "c4")
                           , .andi1 (R "rm_ctor") (R "rm_c2ok") (R "rm_is4")
                           , .ori1 (R "raw_ready") (R "rm_natlit") (R "rm_ctor") ])
                      , .ifI64 (R "majw_c") (R "raw_ready")
                          [] (R "rawMajor")
                          [ .ops
                              (stLoadConst (R "streamMask") K_EXPORT_MASK 7710 ++
                               [ .cmpi64 (R "fromExport") .ugt (R "streamMask") (R "c0")
                               , .cmpi64 (R "np_eq2") .eq (R "np") (R "c2")
                               , .cmpi64 (R "mot_eq1") .eq (R "nmot") (R "c1")
                               , .cmpi64 (R "min_eq1") .eq (R "nmin") (R "c1")
                               , .cmpi64 (R "idx_eq1") .eq (R "nidx") (R "c1")
                               , .andi1 (R "rm1") (R "np_eq2") (R "mot_eq1")
                               , .andi1 (R "rm2") (R "min_eq1") (R "idx_eq1")
                               , .andi1 (R "is_refl_cand") (R "rm1") (R "rm2")
                               , .ori1 (R "need_spool") (R "fromExport") (R "is_refl_cand")
                               ])
                          , .ifI64 (R "spool") (R "need_spool")
                              [ .ops [ .addi64 (R "maj_cnt") (R "maj_idx") (R "c1") ]
                              , .whileStmts "sp_pl" [R "maj_cnt", R "c0"]
                                  [R "pi", R "pacc"]
                                  [ .cmpi64 (R "pi_pos") .ugt (R "pi") (R "c0") ]
                                  (R "pi_pos")
                                  [R "bpi", R "bpacc"]
                                  [ .ops
                                      ([ .subi64 (R "bpi1") (R "bpi") (R "c1")
                                       , .subi64 (R "prel") (R "am1") (R "bpi1")
                                       , .addi64 (R "pslot") (R "sp0") (R "prel") ] ++
                                       stLoadArr (R "parg_raw") OFF_WORK_D (R "pslot") 160 ++
                                       [ .cmpi64 (R "parg_th") .ugt (R "parg_raw") (R "maxCanon_rr") ])
                                  , .ifI64 (R "parg") (R "parg_th")
                                      [ .ops [ .callI64 (R "parg_m") "tlean_k_materialize_thunk" [R "st", R "parg_raw", R "termDepth"] ] ]
                                      (R "parg_m") [] (R "parg_raw")
                                  , .ops [ .callI64 (R "npacc") "tlean_k_level_cons" [R "st", R "parg", R "bpacc"] ] ]
                                  [R "bpi1", R "npacc"]
                              ] (.proj "sp_pl" 1) [] (R "c0")
                          , .ifI64 (R "majw_slow") (R "fromExport")
                              [ .ops [ .callI64 (R "expanded") "tlean_k_struct_major"
                                  [R "st", R "hdcid", R "np", R "spool", R "rawMajor", R "fuel"] ] ]
                              (R "expanded")
                              [ .ifI64 (R "majw_r") (R "is_refl_cand")
                                  [ .ops [ .cmpi64 (R "maj_is_th") .ugt (R "maj") (R "maxCanon_rr") ]
                                  , .ifI64 (R "maj_mat") (R "maj_is_th")
                                      [ .ops [ .callI64 (R "maj_m") "tlean_k_materialize_thunk" [R "st", R "maj", R "termDepth"] ] ]
                                      (R "maj_m") [] (R "maj")
                                  , .ops [ .callI64 (R "reflMajor") "tlean_k_refl_major"
                                      [R "st", R "np", R "nmot", R "nmin", R "nidx", R "rules",
                                       R "spool", R "maj_mat", R "rawMajor", R "fuel"] ] ]
                                  (R "reflMajor") [] (R "rawMajor") ]
                              (R "majw_r")
                          ]
                          (R "majw_slow") ]
                      (R "majw_c")
                  , .whileI64 "msp" [R "majw", R "c0"]
                      [R "mcur", R "mcnt"]
                      (stLoadArr (R "mtg") OFF_E_TAG (R "mcur") 170 ++
                       [ .cmpi64 (R "mis_ap") .eq (R "mtg") (R "c3")
                       , .cmpi64 (R "mcnt_lt") .ult (R "mcnt") (R "c128")
                       , .andi1 (R "msp_go0") (R "mis_ap") (R "mcnt_lt")
                       , .andi1 (R "msp_go") (R "not_lc") (R "msp_go0")
                       ])
                      (R "msp_go")
                      [R "bmcur", R "bmcnt"]
                      (stLoadArr (R "bmfn") OFF_E_A (R "bmcur") 180 ++
                       stLoadArr (R "bmarg") OFF_E_B (R "bmcur") 190 ++
                       stStoreArr OFF_WORK_A (R "bmcnt") (R "bmarg") 195 ++
                       [ .addi64 (R "bmcnt1") (R "bmcnt") (R "c1") ])
                      [R "bmfn", R "bmcnt1"]
                  , .ops
                      (stLoadArr (R "mhtg") OFF_E_TAG (.proj "msp" 0) 210 ++
                       stLoadArr (R "mhcid") OFF_E_A (.proj "msp" 0) 220 ++
                       stLoadConst (R "nzc_rr") K_NAT_ZERO_CID 320 ++
                       stLoadConst (R "nsc_rr") K_NAT_SUCC_CID 330 ++
                       [ .constI64 (R "c7_rr") 7
                       , .cmpi64 (R "mh_c2") .eq (R "mhtg") (R "c2")
                       , .cmpi64 (R "mh_c7") .eq (R "mhtg") (R "c7_rr")
                       , .cmpi64 (R "mc_0") .eq (.proj "msp" 1) (R "c0")
                       , .andi1 (R "is_nlit") (R "mh_c7") (R "mc_0")
                       , .cmpi64 (R "nlit_z") .eq (R "mhcid") (R "c0")
                       , .selectI64 (R "nat_cid_chk") (R "nlit_z") (R "nzc_rr") (R "nsc_rr")
                       , .cmpi64 (R "nat_cid_ok") .ugt (R "nat_cid_chk") (R "c0")
                       , .andi1 (R "nat_ok_b0") (R "is_nlit") (R "nat_cid_ok")
                       , .andi1 (R "nat_ok_b") (R "not_lc") (R "nat_ok_b0")
                       , .ori1 (R "mh_ok0") (R "mh_c2") (R "nat_ok_b")
                       , .ori1 (R "mh_ok") (R "is_lc") (R "mh_ok0")
                       ])
                  , .ifI64 (R "r_ct") (R "mh_ok")
                      [ .ifI64 (R "eff_cid_can") (R "nat_ok_b")
                          [ .ifI64 (R "pred_res") (R "nlit_z")
                              [] (R "nzc_rr")
                              [] (R "nsc_rr")
                          ] (R "pred_res")
                          [] (R "mhcid")
                      , .ops
                          [ .selectI64 (R "eff_cid") (R "is_lc") (R "lc_cid") (R "eff_cid_can")
                          , .selectI64 (R "lit_cnt") (R "nlit_z") (R "c0") (R "c1")
                          , .selectI64 (R "eff_cnt_can") (R "nat_ok_b") (R "lit_cnt") (.proj "msp" 1)
                          , .selectI64 (R "eff_cnt") (R "is_lc") (R "lc_len") (R "eff_cnt_can")
                          ]
                      , .whileStmts "rl" [R "rules", R "c0", R "c0"]
                          [R "rp", R "f_rhs", R "f_nf"]
                          [ .cmpi64 (R "rp_nz") .ugt (R "rp") (R "c0")
                          , .cmpi64 (R "fr_z") .eq (R "f_rhs") (R "c0")
                          , .andi1 (R "rl_go") (R "rp_nz") (R "fr_z")
                          ]
                          (R "rl_go")
                          [R "brp", R "b_rhs", R "b_nf"]
                          [ .ops
                              (stLoadArr (R "rcid") OFF_P_VAL (R "brp") 230 ++
                               stLoadArr (R "rp2") OFF_P_NEXT (R "brp") 240 ++
                               stLoadArr (R "rnf") OFF_P_VAL (R "rp2") 250 ++
                               stLoadArr (R "rp3") OFF_P_NEXT (R "rp2") 260 ++
                               stLoadArr (R "rrhs") OFF_P_VAL (R "rp3") 270 ++
                               stLoadArr (R "rnxt") OFF_P_NEXT (R "rp3") 280 ++
                               [ .addi64 (R "exp_ma") (R "ownerParams") (R "rnf")
                               , .cmpi64 (R "c_eq") .eq (R "rcid") (R "eff_cid")
                               , .cmpi64 (R "a_eq") .eq (R "eff_cnt") (R "exp_ma")
                               , .andi1 (R "hit") (R "c_eq") (R "a_eq")
                               , .selectI64 (R "nrhs") (R "hit") (R "rrhs") (R "b_rhs")
                               , .selectI64 (R "nnf") (R "hit") (R "rnf") (R "b_nf")
                               ])
                          ]
                          [R "rnxt", R "nrhs", R "nnf"]
                      , .ops
                          [ .cmpi64 (R "hit_rl") .ugt (.proj "rl" 1) (R "c0")
                          , .addi64 (R "maj_p1") (R "maj_idx") (R "c1")
                          , .subi64 (R "rem_after") (R "argc") (R "maj_p1")
                          , .addi64 (R "add_cnt") (R "pfx_cnt") (.proj "rl" 2)
                          , .addi64 (R "new_argc") (R "rem_after") (R "add_cnt")
                          , .addi64 (R "new_sp") (R "sp0") (R "new_argc")
                          , .cmpi64 (R "sp_gt") .ugt (R "new_sp") (R "wcap")
                          , .selectI64 (R "sp_fits_i") (R "sp_gt") (R "c0") (R "c1")
                          , .cmpi64 (R "sp_fits") .eq (R "sp_fits_i") (R "c1")
                          , .andi1 (R "can_hit") (R "hit_rl") (R "sp_fits")
                          ]
                      , .ifI64 (R "r_hit") (R "can_hit")
                          [ .ops [ .callI64 (R "rhs0") "tlean_k_e_subst_u" [R "st", (.proj "rl" 1), R "upar", R "hdlvls", R "termDepth"] ]
                          , .ifI64 (R "pred_done") (R "nat_ok_b")
                              [ .ifI64 (R "pred_nz") (R "nlit_z")
                                  [] (R "c0")
                                  [ .ops
                                      ([ .subi64 (R "lit_m1") (R "mhcid") (R "c1")
                                       , .callI64 (R "pred_e") "tlean_k_rebuild" [R "st", R "c7_rr", R "lit_m1", R "c0", R "c0"]
                                       ] ++
                                       stStoreArr OFF_WORK_A (R "c0") (R "pred_e") 285)
                                  ] (R "c0")
                              ] (R "pred_nz") [] (R "c0")
                          , .whileI64 "cp_pfx" [R "c0"]
                              [R "cpi"]
                              [ .cmpi64 (R "cpi_lt") .ult (R "cpi") (R "pfx_cnt") ]
                              (R "cpi_lt")
                              [R "bcpi"]
                              ([ .subi64 (R "cprel") (R "am1") (R "bcpi")
                               , .addi64 (R "cpslot") (R "sp0") (R "cprel") ] ++
                               stLoadArr (R "cparg") OFF_WORK_D (R "cpslot") 290 ++
                               stStoreArr OFF_WORK_B (R "bcpi") (R "cparg") 295 ++
                               [ .addi64 (R "bcpi1") (R "bcpi") (R "c1") ])
                              [R "bcpi1"]
                          , .whileStmts "wr_m" [R "c0"]
                              [R "mi"]
                              [ .cmpi64 (R "mi_lt") .ult (R "mi") (.proj "rl" 2) ]
                              (R "mi_lt")
                              [R "bmi"]
                              [ .ops
                                  ([ .subi64 (R "em1") (R "eff_cnt") (R "c1")
                                   , .addi64 (R "msrc_off") (R "ownerParams") (R "bmi")
                                   , .subi64 (R "msrc") (R "em1") (R "msrc_off") ] ++
                                   stLoadArr (R "marg_raw") OFF_WORK_A (R "msrc") 300)
                              , .ifI64 (R "marg") (R "is_lc")
                                  [ .ops [ .callI64 (R "marg_w") "tlean_k_wenv_wrap" [R "st", R "m_h", R "marg_raw"] ] ]
                                  (R "marg_w") [] (R "marg_raw")
                              , .ops
                                  ([ .subi64 (R "nfm1") (.proj "rl" 2) (R "c1")
                                   , .subi64 (R "mrev") (R "nfm1") (R "bmi")
                                   , .addi64 (R "mdst_rel") (R "rem_after") (R "mrev")
                                   , .addi64 (R "mdst") (R "sp0") (R "mdst_rel") ] ++
                                   stStoreArr OFF_WORK_D (R "mdst") (R "marg") 305 ++
                                   [ .addi64 (R "bmi1") (R "bmi") (R "c1") ]) ]
                              [R "bmi1"]
                          , .whileI64 "wr_p" [R "c0"]
                              [R "pi2"]
                              [ .cmpi64 (R "pi2_lt") .ult (R "pi2") (R "pfx_cnt") ]
                              (R "pi2_lt")
                              [R "bpi2"]
                              (stLoadArr (R "parg2") OFF_WORK_B (R "bpi2") 310 ++
                               [ .subi64 (R "pm1") (R "pfx_cnt") (R "c1")
                               , .subi64 (R "prev") (R "pm1") (R "bpi2")
                               , .addi64 (R "pdst_base") (R "rem_after") (.proj "rl" 2)
                               , .addi64 (R "pdst_rel") (R "pdst_base") (R "prev")
                               , .addi64 (R "pdst") (R "sp0") (R "pdst_rel") ] ++
                               stStoreArr OFF_WORK_D (R "pdst") (R "parg2") 315 ++
                               [ .addi64 (R "bpi2n") (R "bpi2") (R "c1") ])
                              [R "bpi2n"]
                          , .ops (stStoreConst K_SPINE_SP (R "new_sp") 340)
                          ] (R "rhs0") [] (R "c0")
                      ] (R "r_hit") [] (R "c0")
                  ] (R "r_ct") [] (R "c0")
              ] (R "r_maj") [] (R "c0")
          ] (R "res_in") [] (R "c0")
      ]
  }

/-- All modular heap-backed kernel MLIR functions (`@tlean_k_*`). -/
def kernelLowerFuncs : List MLIRFunc :=
  [ lowerKernelInit
  , lowerKernelOpenBinder
  , lowerKernelSetBinder
  , lowerKernelAllocU
  , lowerKernelRebuildLevel
  , lowerKernelAllocE
  , lowerKernelAllocCommitE
  , lowerKernelRebuild
  , lowerKernelMintFVar
  , lowerKernelAbstract1Rec
  , lowerKernelAbstract1
  , lowerKernelAbstractManyRec
  , lowerKernelAbstractMany
  , lowerKernelPoolCons, lowerKernelLevelCons
  , lowerKernelPoolLen
  , lowerKernelPoolNth
  , lowerKernelUIsZero
  , lowerKernelUSubst
  , lowerKernelUCovers
  , lowerKernelUNorm
  , lowerKernelUEqRec
  , lowerKernelUBoundedBy
  , lowerKernelUEq
  , lowerKernelELift
  , lowerKernelEInstRec
  , lowerKernelEInst
  , lowerKernelEMany
  , lowerKernelClassifyNatBuiltin
  , lowerKernelEManyRec
  , lowerKernelEManyWork
  , lowerKernelMatchInstRec
  , lowerKernelMatchInst
  , lowerKernelIsIdUSubst
  , lowerKernelESubstURec
  , lowerKernelESubstUWork
  , lowerKernelESubstU
  , lowerKernelReduceNat
  , lowerKernelReduceNatArgs
  , lowerKernelWenvSnapshot
  , lowerKernelWenvWrap
  , lowerKernelWenvCompactReset
  , lowerKernelWenvUnpack
  , lowerKernelWenvRestore
  , lowerKernelMaterializeThunk
  , lowerKernelExtractCtorField
  , lowerKernelProjThunk
  , lowerKernelWhnfConstSlow
  , lowerKernelEnvSubst
  , lowerKernelWhnf
  , lowerKernelSeek
  , lowerKernelTryStructEta
  , lowerKernelDeltaBudget, lowerKernelAppHead, lowerKernelDeltaApp, lowerKernelHeightDelta
  , lowerKernelEmptyStructureCached
  , lowerKernelDeqBinChain
  , lowerKernelIsProofEq
  , lowerKernelDeqBinderFv
  , lowerKernelIsDefEq
  , lowerKernelInferLamFv
  , lowerKernelInferPiFv
  , lowerKernelInferLamFvFast
  , lowerKernelInferPiFvFast
  , lowerKernelInferType
  , lowerKernelInferTypeFast
  , lowerKernelStartOccurrence
  , lowerKernelHasNegOcc
  , lowerKernelCheckInd
  , lowerKernelInitQuot
  , lowerKernelRegRec
  , lowerKernelReflMajor
  , lowerKernelReduceRec
  , lowerKernelReduceRecSpine
  , lowerKernelSeekRec
  , lowerKernelIota
  ]

end Titanium.Codegen
