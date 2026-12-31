import Titanium.Codegen.KernelLower

namespace Titanium.Codegen

private def R (s : String) : Reg := Reg.named s

private def stLoadSurf (dst : Reg) (idx : Nat) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 1)) (R "st") (Reg.tmp tid)
  , .loadI64Ptr dst (Reg.tmp (tid + 1))
  ]

private def stStoreSurf (idx : Nat) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 1)) (R "st") (Reg.tmp tid)
  , .storeI64Ptr val (Reg.tmp (tid + 1))
  ]

private def stLoadSArr (dst : Reg) (baseOff : Nat) (idx : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) baseOff
  , .addi64 (Reg.tmp (tid + 1)) (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 2)) (R "st") (Reg.tmp (tid + 1))
  , .loadI64Ptr dst (Reg.tmp (tid + 2))
  ]

private def stStoreSArr (baseOff : Nat) (idx : Reg) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) baseOff
  , .addi64 (Reg.tmp (tid + 1)) (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 2)) (R "st") (Reg.tmp (tid + 1))
  , .storeI64Ptr val (Reg.tmp (tid + 2))
  ]

-- Scratch region layout inside %st (77700000..77780000, expanded arenas at 635M..667M within K_HEAP_WORDS = 668000000)
def S_NTOKS : Nat := 77700000
def S_POS : Nat := 77700001
def S_ERR : Nat := 77700002
def S_NSYMS : Nat := 77700003
def S_NUNIV : Nat := 77700004
def S_NLOC : Nat := 77700005
def S_NEXT_CID : Nat := 77700006
def S_NEXT_UID : Nat := 77700007
def S_SAVED_NUNIV : Nat := 77700008
def S_STR_LEN : Nat := 77700009
def S_TOK_BASE : Nat := 77700010
def S_INC_CNT : Nat := 77700011
def S_INC_BLEN : Nat := 77700012
def S_IMP_CNT : Nat := 77700013
def S_IMP_DEPTH : Nat := 77700014
def S_IMP_MAX_DEPTH : Nat := 256
def S_OL_GEN : Nat := 77700015

def S_TOK_CAP : Nat := 131072
def OFF_S_TOK_KIND : Nat := 665200000
def OFF_S_TOK_VAL : Nat := 665331072

def S_SYM_CAP : Nat := 2097152
def OFF_S_SYM_HASH : Nat := 635000000
def OFF_S_SYM_CID : Nat := 637100000
def OFF_S_SYM_NUNIV : Nat := 639200000
def S_SYM_HT_CAP : Nat := 4194304
def S_SYM_HT_MASK : Nat := 4194303
def OFF_S_SYM_HT : Nat := 641300000

def S_OL_MEMO_CAP : Nat := 1048576
def S_OL_MEMO_MASK : Nat := 1048575
def OFF_S_OL_MEMO_K : Nat := 655000000
def OFF_S_OL_MEMO_V : Nat := 656048576
def OFF_S_OL_MEMO_GEN : Nat := 657097152

def S_UNIV_CAP : Nat := 256
def OFF_S_UNIV_HASH : Nat := 77719650
def OFF_S_UNIV_UID : Nat := 77719920

def S_LOC_CAP : Nat := 256
def OFF_S_LOC_HASH : Nat := 77720200
def OFF_S_LOC_TY : Nat := 77720460

def OFF_S_BIND_HASH : Nat := 77720720
def OFF_S_BIND_TY : Nat := 77720800
def OFF_S_CTOR_TY : Nat := 77720900
def OFF_S_TMP_U : Nat := 77721000
def OFF_S_C_NAME_HASH : Nat := 649700000

/-- Constructive 64-bit polynomial hash matching runtime `mulI64 131 + b` (0 axioms). -/
def surfHashBytes (bs : List Nat) : Nat :=
  bs.foldl (fun h b => (h * 131 + b) % 18446744073709551616) 5381

-- Prelude constant IDs (1..27)
def SCID_NAT : Nat := 1
def SCID_NAT_ZERO : Nat := 2
def SCID_NAT_SUCC : Nat := 3
def SCID_NAT_ADD : Nat := 4
def SCID_STR : Nat := 5
def SCID_PUNIT : Nat := 6
def SCID_PUNIT_UNIT : Nat := 7
def SCID_TRUE : Nat := 8
def SCID_TRUE_INTRO : Nat := 9
def SCID_FALSE : Nat := 10
def SCID_FALSE_ELIM : Nat := 11
def SCID_OR : Nat := 12
def SCID_OR_INL : Nat := 13
def SCID_OR_INR : Nat := 14
def SCID_OR_ELIM : Nat := 15
def SCID_AND : Nat := 16
def SCID_AND_INTRO : Nat := 17
def SCID_PROD : Nat := 18
def SCID_PROD_MK : Nat := 19
def SCID_EQ : Nat := 20
def SCID_EQ_REFL : Nat := 21
def SCID_RFL : Nat := 22
def SCID_CONGR_ARG : Nat := 23
def SCID_QUOT : Nat := 24
def SCID_QUOT_MK : Nat := 25
def SCID_QUOT_LIFT : Nat := 26
def SCID_QUOT_IND : Nat := 27
def SCID_BOOL : Nat := 28
def SCID_BOOL_FALSE : Nat := 29
def SCID_BOOL_TRUE : Nat := 30
def SCID_BOOL_REC : Nat := 31
def SCID_NOT : Nat := 32
def SCID_IFF : Nat := 33
def SCID_EXISTS : Nat := 34
def SCID_EXISTS_INTRO : Nat := 35
def SCID_NAT_SUB : Nat := 36
def SCID_NAT_MUL : Nat := 37
def SCID_NAT_DIV : Nat := 38
def SCID_NAT_LT : Nat := 39
def SCID_NAT_LE : Nat := 40
def SCID_EQ_SYMM : Nat := 41
def SCID_EQ_SUBST : Nat := 42
def SCID_FUNEXT : Nat := 43
def SCID_EXISTS_ELIM : Nat := 44
def SCID_CLASSICAL_EM : Nat := 45
def SCID_CLASSICAL_BY_CONTRA : Nat := 46
def SCID_CONGR : Nat := 47
def SCID_EQ_TRANS : Nat := 48
def SCID_NAT_LE_REFL : Nat := 49
def SCID_NAT_LE_TRANS : Nat := 50
def SCID_NAT_LT_IRREFL : Nat := 51
def SCID_NAT_ADD_COMM : Nat := 52
def SCID_NAT_ADD_ASSOC : Nat := 53
def SCID_NAT_ADD_ZERO : Nat := 54
def SCID_NAT_ZERO_ADD : Nat := 55
def SCID_OF_NAT : Nat := 56
def SCID_OF_NAT_MK : Nat := 57
def SCID_OF_NAT_OF_NAT : Nat := 58
def SCID_ADD : Nat := 59
def SCID_ADD_MK : Nat := 60
def SCID_ADD_ADD : Nat := 61
def SCID_SUB : Nat := 62
def SCID_SUB_MK : Nat := 63
def SCID_SUB_SUB : Nat := 64
def SCID_MUL : Nat := 65
def SCID_MUL_MK : Nat := 66
def SCID_MUL_MUL : Nat := 67
def SCID_DIV : Nat := 68
def SCID_DIV_MK : Nat := 69
def SCID_DIV_DIV : Nat := 70
def SCID_NEG : Nat := 71
def SCID_NEG_MK : Nat := 72
def SCID_NEG_NEG : Nat := 73
def SCID_LT : Nat := 74
def SCID_LT_MK : Nat := 75
def SCID_LT_LT : Nat := 76
def SCID_LE : Nat := 77
def SCID_LE_MK : Nat := 78
def SCID_LE_LE : Nat := 79
def SCID_COE : Nat := 80
def SCID_COE_MK : Nat := 81
def SCID_COE_COE : Nat := 82
def SCID_NAT_MOD : Nat := 83

-- Helper to emit prelude symbol + constant registration ops
private def regConstOps (cid : Nat) (defKind : Nat) (tyReg : Reg) (valReg : Reg)
    (upReg : Reg) (np : Nat) (isProp : Nat) (nctors : Nat) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) cid
  , .constI64 (Reg.tmp (tid + 1)) defKind
  , .constI64 (Reg.tmp (tid + 2)) np
  , .constI64 (Reg.tmp (tid + 3)) isProp
  , .constI64 (Reg.tmp (tid + 4)) nctors
  ] ++
  stStoreSArr OFF_C_DEF (Reg.tmp tid) (Reg.tmp (tid + 1)) (tid + 10) ++
  stStoreSArr OFF_C_TY (Reg.tmp tid) tyReg (tid + 20) ++
  stStoreSArr OFF_C_VAL (Reg.tmp tid) valReg (tid + 30) ++
  stStoreSArr OFF_C_UPARAMS (Reg.tmp tid) upReg (tid + 40) ++
  stStoreSArr OFF_C_NPARAMS (Reg.tmp tid) (Reg.tmp (tid + 2)) (tid + 50) ++
  stStoreSArr OFF_C_ISPROP (Reg.tmp tid) (Reg.tmp (tid + 3)) (tid + 60) ++
  stStoreSArr OFF_C_NUMCTORS (Reg.tmp tid) (Reg.tmp (tid + 4)) (tid + 70)

private def regSymCall (bs : List Nat) (cid : Nat) (nu : Nat) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) (surfHashBytes bs)
  , .constI64 (Reg.tmp (tid + 1)) cid
  , .constI64 (Reg.tmp (tid + 2)) nu
  , .callI64 (Reg.tmp (tid + 3)) "tlean_surf_reg_sym" [R "st", Reg.tmp tid, Reg.tmp (tid + 1), Reg.tmp (tid + 2)]
  ]

/-- `@tlean_surf_reg_sym(%st, %h, %cid, %nu) -> i64` -/
def lowerSurfRegSym : MLIRFunc :=
  { name := "tlean_surf_reg_sym"
  , params := [(R "st", .ptr), (R "h", .i64), (R "cid", .i64), (R "nu", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          (stLoadSurf (R "n") S_NSYMS 10 ++
           [ .constI64 (R "cap") S_SYM_CAP
           , .cmpi64 (R "ok") .ult (R "n") (R "cap")
           ])
      , .ifI64 (R "res") (R "ok")
          [ .ops
              (stStoreSArr OFF_S_SYM_HASH (R "n") (R "h") 20 ++
               stStoreSArr OFF_S_SYM_CID (R "n") (R "cid") 30 ++
               stStoreSArr OFF_S_SYM_NUNIV (R "n") (R "nu") 40 ++
               [ .constI64 (R "c0") 0
               , .constI64 (R "c1") 1
               , .constI64 (R "ccap") C_CAP
               , .cmpi64 (R "clt") .ult (R "cid") (R "ccap")
               , .selectI64 (R "scid") (R "clt") (R "cid") (R "c0")
               ] ++
               stLoadSArr (R "cur_nh") OFF_S_C_NAME_HASH (R "scid") 420 ++
               [ .cmpi64 (R "nh_z") .eq (R "cur_nh") (R "c0")
               , .andi1 (R "do_nh") (R "clt") (R "nh_z")
               , .selectI64 (R "new_nh") (R "do_nh") (R "h") (R "cur_nh")
               ] ++
               stStoreSArr OFF_S_C_NAME_HASH (R "scid") (R "new_nh") 450 ++
               [ .constI64 (R "ht_mask") S_SYM_HT_MASK
               , .constI64 (R "ht_cap") S_SYM_HT_CAP
               , .addi64 (R "n1") (R "n") (R "c1")
               ] ++
               stStoreSurf S_NSYMS (R "n1") 50)
          , .whileI64 "htw" [R "c0", R "c1"]
              [R "pr", R "go"]
              [ .cmpi64 (R "plt") .ult (R "pr") (R "ht_cap")
              , .cmpi64 (R "g1") .eq (R "go") (R "c1")
              , .andi1 (R "htgo") (R "plt") (R "g1")
              ]
              (R "htgo")
              [R "bpr", R "bgo"]
              ([ .addi64 (R "raw_sl") (R "h") (R "bpr")
               , .andi64 (R "sl") (R "raw_sl") (R "ht_mask")
               ] ++
               stLoadSArr (R "htv") OFF_S_SYM_HT (R "sl") 510 ++
               [ .cmpi64 (R "is_emp") .eq (R "htv") (R "c0")
               , .subi64 (R "oidx") (R "htv") (R "c1")
               , .selectI64 (R "soidx") (R "is_emp") (R "c0") (R "oidx")
               ] ++
               stLoadSArr (R "oh") OFF_S_SYM_HASH (R "soidx") 520 ++
               [ .cmpi64 (R "same_h") .eq (R "oh") (R "h")
               , .ori1 (R "hit") (R "is_emp") (R "same_h")
               , .selectI64 (R "nhtv") (R "hit") (R "n1") (R "htv")
               ] ++
               stStoreSArr OFF_S_SYM_HT (R "sl") (R "nhtv") 530 ++
               [ .addi64 (R "bpr1") (R "bpr") (R "c1")
               , .selectI64 (R "ngo") (R "hit") (R "c0") (R "c1")
               ])
              [R "bpr1", R "ngo"]
          , .ops [ .constI64 (R "r1") 1 ]
          ]
          (R "r1")
          [ .ops [ .constI64 (R "r0") 0 ] ]
          (R "r0")
      ]
  }

/-- `@tlean_surf_lookup_sym(%st, %h) -> i64` -/
def lowerSurfLookupSym : MLIRFunc :=
  { name := "tlean_surf_lookup_sym"
  , params := [(R "st", .ptr), (R "h", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "ls" 1
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "nf") 9999999
          , .constI64 (R "ht_mask") S_SYM_HT_MASK
          , .constI64 (R "ht_cap") S_SYM_HT_CAP
          ]
      , .whileI64 "ls" [R "c0", R "nf", R "c1"]
          [R "pr", R "ans", R "go"]
          [ .cmpi64 (R "plt") .ult (R "pr") (R "ht_cap")
          , .cmpi64 (R "g1") .eq (R "go") (R "c1")
          , .andi1 (R "htgo") (R "plt") (R "g1")
          ]
          (R "htgo")
          [R "bpr", R "bans", R "bgo"]
          ([ .addi64 (R "raw_sl") (R "h") (R "bpr")
           , .andi64 (R "sl") (R "raw_sl") (R "ht_mask")
           ] ++
           stLoadSArr (R "htv") OFF_S_SYM_HT (R "sl") 20 ++
           [ .cmpi64 (R "is_emp") .eq (R "htv") (R "c0")
           , .subi64 (R "idx") (R "htv") (R "c1")
           , .selectI64 (R "sidx") (R "is_emp") (R "c0") (R "idx")
           ] ++
           stLoadSArr (R "sh") OFF_S_SYM_HASH (R "sidx") 30 ++
           [ .cmpi64 (R "eq_h") .eq (R "sh") (R "h")
           , .selectI64 (R "found_idx") (R "is_emp") (R "bans") (R "idx")
           , .cmpi64 (R "nz_f") .ugt (R "htv") (R "c0")
           , .andi1 (R "hit") (R "nz_f") (R "eq_h")
           , .selectI64 (R "nans") (R "hit") (R "found_idx") (R "bans")
           , .ori1 (R "done") (R "is_emp") (R "hit")
           , .selectI64 (R "ngo") (R "done") (R "c0") (R "c1")
           , .addi64 (R "bpr1") (R "bpr") (R "c1")
           ])
          [R "bpr1", R "nans", R "ngo"]
      ]
  }

/-- `@tlean_surf_lookup_loc(%st, %h) -> i64` -/
def lowerSurfLookupLoc : MLIRFunc :=
  { name := "tlean_surf_lookup_loc"
  , params := [(R "st", .ptr), (R "h", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "ll" 1
  , stmts :=
      [ .ops
          (stLoadSurf (R "n") S_NLOC 10 ++
           [ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "nf") 9999999
           ])
      , .whileI64 "ll" [R "n", R "nf"]
          [R "i", R "ans"]
          [ .cmpi64 (R "gt0") .ugt (R "i") (R "c0")
          , .cmpi64 (R "notf") .eq (R "ans") (R "nf")
          , .andi1 (R "go") (R "gt0") (R "notf")
          ]
          (R "go")
          [R "bi", R "bans"]
          ([ .subi64 (R "bi1") (R "bi") (R "c1") ] ++
           stLoadSArr (R "lh") OFF_S_LOC_HASH (R "bi1") 20 ++
           [ .cmpi64 (R "eq") .eq (R "lh") (R "h")
           , .subi64 (R "db") (R "n") (R "bi")
           , .selectI64 (R "nans") (R "eq") (R "db") (R "bans")
           ])
          [R "bi1", R "nans"]
      ]
  }

/-- `@tlean_surf_lookup_univ(%st, %h) -> i64` -/
def lowerSurfLookupUniv : MLIRFunc :=
  { name := "tlean_surf_lookup_univ"
  , params := [(R "st", .ptr), (R "h", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "lu" 1
  , stmts :=
      [ .ops
          (stLoadSurf (R "n") S_NUNIV 10 ++
           [ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           ])
      , .whileI64 "lu" [R "n", R "c0"]
          [R "i", R "ans"]
          [ .cmpi64 (R "gt0") .ugt (R "i") (R "c0")
          , .cmpi64 (R "is0") .eq (R "ans") (R "c0")
          , .andi1 (R "go") (R "gt0") (R "is0")
          ]
          (R "go")
          [R "bi", R "bans"]
          ([ .subi64 (R "bi1") (R "bi") (R "c1") ] ++
           stLoadSArr (R "uh") OFF_S_UNIV_HASH (R "bi1") 20 ++
           stLoadSArr (R "uid") OFF_S_UNIV_UID (R "bi1") 30 ++
           [ .cmpi64 (R "eq") .eq (R "uh") (R "h")
           , .selectI64 (R "nans") (R "eq") (R "uid") (R "bans")
           ])
          [R "bi1", R "nans"]
      ]
  }

def OFF_S_SYM_BINFO : Nat := 645500000
def OFF_S_SYM_NARGS : Nat := 647600000
def OFF_S_CLASS_CTOR : Nat := 651800000
def S_INST_CAP : Nat := 262144
def S_NINST : Nat := 77700028
def OFF_S_INST_ARG0 : Nat := OFF_S_OL_MEMO_GEN + S_OL_MEMO_CAP
def OFF_S_INST_ARG_TY : Nat := OFF_S_INST_ARG0 + S_INST_CAP
def OFF_S_INST_CID : Nat := 659000000
def OFF_S_INST_HEAD : Nat := 659262144
def OFF_S_INST_BINFO : Nat := 659524288
def OFF_S_INST_NARGS : Nat := 659786432
def OFF_S_INST_NUNIV : Nat := 660048576
def OFF_S_INST_NEXT : Nat := 660310720
def OFF_S_INST_HAS_SG : Nat := 660572864
def OFF_S_INST_HEAD_FIRST : Nat := 661000000
def S_MVAR_BASE : Nat := 3000000
def S_MVAR_CAP : Nat := 32768
def S_NMVAR : Nat := 77700029
def S_INST_STEPS : Nat := 77700030
def S_NOPEN : Nat := 77700032
def S_OPEN_IN_ACTIVE : Nat := 77700033
def S_OPEN_IN_SAVED : Nat := 77700034
def S_INST_FAIL_GEN : Nat := 77700035
def IFAIL_MASK : Nat := 4095
def OFF_S_IFAIL_HASH : Nat := 677100000
def OFF_S_IFAIL_GEN : Nat := 677104096
def OFF_S_IFAIL_DEPTH : Nat := 677108192
def S_OPEN_CAP : Nat := 64
def S_NS_DEPTH : Nat := 77700036
def S_NS_BASE : Nat := 77700037
def S_NS_CAP : Nat := 256
def OFF_S_NS : Nat := 77701000
def OFF_S_NS_OPEN : Nat := OFF_S_NS + S_NS_CAP
def S_VAR_START : Nat := 77700038
def S_VAR_END : Nat := 77700039
def OFF_S_NS_VAR_START : Nat := OFF_S_NS_OPEN + S_NS_CAP
def OFF_S_NS_VAR_END : Nat := OFF_S_NS_VAR_START + S_NS_CAP
def OFF_S_OPEN_DOT_H : Nat := 77770900
def OFF_S_MVAR_VAL : Nat := 663100000
def OFF_S_MVAR_TY : Nat := 663140000
def OFF_S_MVAR_INST : Nat := 663180000
def OFF_S_MVAR_SAVE : Nat := 663260000
def S_FIRST_LEVEL : Nat := 77700048
def S_FIRST_CAP : Nat := 6
def S_FIRST_STRIDE : Nat := S_MVAR_CAP + 2 * S_LOC_CAP
def OFF_S_FIRST : Nat := 663800000
def OFF_S_MVAR_NLOC : Nat := 663220000
def OFF_S_BIND_BI : Nat := 77770000
def OFF_S_FIELD_HASH : Nat := 77770100
def OFF_S_FIELD_TY : Nat := 77770200
def OFF_S_FIELD_SOFF : Nat := 77770300
def OFF_S_FIELD_SLEN : Nat := 77770400
def OFF_S_SUBGOAL_MV : Nat := 664000000
def OFF_S_SUBGOAL_TY : Nat := 664000256
/-- A rewrite probe may run instance search. Its rollback buffer is
    disjoint from the per-depth class search frames. -/
def OFF_S_RW_SAVE : Nat := OFF_S_SUBGOAL_TY + S_LOC_CAP
/-- Zero denotes an ordinary local. A nonzero expression belongs to
    the context below that local. A fresh push always resets the slot. -/
def OFF_S_LOC_VALUE : Nat := OFF_S_RW_SAVE + S_MVAR_CAP

/-- `@tlean_k_init_prelude(%st) -> i64` -/
def lowerKInitPrelude : MLIRFunc :=
  { name := "tlean_k_init_prelude"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "qok"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "c100") 100
           , .constI64 (R "c101") 101
           , .constI64 (R "c200") 200
           -- Common levels: u0=param 100, v0=param 101, u1=succ 0, u2=succ 1
           , .callI64 (R "lu100") "tlean_k_alloc_u" [R "st", R "c4", R "c100", R "c0"]
           , .callI64 (R "lu101") "tlean_k_alloc_u" [R "st", R "c4", R "c101", R "c0"]
           , .callI64 (R "lus100") "tlean_k_alloc_u" [R "st", R "c1", R "lu100", R "c0"]
           , .callI64 (R "lus101") "tlean_k_alloc_u" [R "st", R "c1", R "lu101", R "c0"]
           , .callI64 (R "lu1") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
           , .callI64 (R "lumax") "tlean_k_alloc_u" [R "st", R "c2", R "lu100", R "lu101"]
           , .callI64 (R "lusmax") "tlean_k_alloc_u" [R "st", R "c1", R "lumax", R "c0"]
           -- Univ param pools: up1=[100], up2=[100, 101], la1=[lu100], la2=[lu100, lu101]
           , .callI64 (R "up1") "tlean_k_pool_cons" [R "st", R "c100", R "c0"]
           , .callI64 (R "up2_tail") "tlean_k_pool_cons" [R "st", R "c101", R "c0"]
           , .callI64 (R "up2") "tlean_k_pool_cons" [R "st", R "c100", R "up2_tail"]
           , .callI64 (R "la1") "tlean_k_pool_cons" [R "st", R "lu100", R "c0"]
           , .callI64 (R "la2_tail") "tlean_k_pool_cons" [R "st", R "lu101", R "c0"]
           , .callI64 (R "la2") "tlean_k_pool_cons" [R "st", R "lu100", R "la2_tail"]
           -- Common exprs
           , .callI64 (R "eProp") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
           , .callI64 (R "eType0") "tlean_k_alloc_e" [R "st", R "c1", R "lu1", R "c0", R "c0"]
           , .callI64 (R "esU") "tlean_k_alloc_e" [R "st", R "c1", R "lu100", R "c0", R "c0"]
           , .callI64 (R "esV") "tlean_k_alloc_e" [R "st", R "c1", R "lu101", R "c0", R "c0"]
           , .callI64 (R "etU") "tlean_k_alloc_e" [R "st", R "c1", R "lus100", R "c0", R "c0"]
           , .callI64 (R "etV") "tlean_k_alloc_e" [R "st", R "c1", R "lus101", R "c0", R "c0"]
           , .callI64 (R "eb0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
           , .callI64 (R "eb1") "tlean_k_alloc_e" [R "st", R "c0", R "c1", R "c0", R "c0"]
           , .callI64 (R "eb2") "tlean_k_alloc_e" [R "st", R "c0", R "c2", R "c0", R "c0"]
           , .callI64 (R "eb3") "tlean_k_alloc_e" [R "st", R "c0", R "c3", R "c0", R "c0"]
           , .callI64 (R "eb4") "tlean_k_alloc_e" [R "st", R "c0", R "c4", R "c0", R "c0"]
           , .constI64 (R "c6") 6
           , .callI64 (R "eb5") "tlean_k_alloc_e" [R "st", R "c0", R "c5", R "c0", R "c0"]
           , .callI64 (R "eb6") "tlean_k_alloc_e" [R "st", R "c0", R "c6", R "c0", R "c0"]
           ] ++
           -- Store header slots
           stStoreSurf S_NEXT_CID (R "c100") 10 ++
           stStoreSurf S_NEXT_UID (R "c200") 20 ++
           stStoreSurf S_NSYMS (R "c0") 30 ++
           stStoreSurf S_NUNIV (R "c0") 40 ++
           stStoreSurf S_NLOC (R "c0") 50 ++
           -- K_*_CID header slots
           [ .constI64 (R "kcn") SCID_NAT
           , .constI64 (R "kcz") SCID_NAT_ZERO
           , .constI64 (R "kcs") SCID_NAT_SUCC
           , .constI64 (R "kca") SCID_NAT_ADD
           , .constI64 (R "kcm") SCID_NAT_MUL
           , .constI64 (R "kcsub") SCID_NAT_SUB
           , .constI64 (R "kcdiv") SCID_NAT_DIV
           , .constI64 (R "kcmod") SCID_NAT_MOD
           , .constI64 (R "kcstr") SCID_STR
           , .constI64 (R "kceq") SCID_EQ
           ] ++
           stStoreSArr K_NAT_CID (R "c0") (R "kcn") 60 ++
           stStoreSArr K_NAT_ZERO_CID (R "c0") (R "kcz") 70 ++
           stStoreSArr K_NAT_SUCC_CID (R "c0") (R "kcs") 80 ++
           stStoreSArr K_NAT_ADD_CID (R "c0") (R "kca") 90 ++
           stStoreSArr K_NAT_MUL_CID (R "c0") (R "kcm") 94 ++
           stStoreSArr K_NAT_SUB_CID (R "c0") (R "kcsub") 12830 ++
           stStoreSArr K_NAT_DIV_CID (R "c0") (R "kcdiv") 12840 ++
           stStoreSArr K_NAT_MOD_CID (R "c0") (R "kcmod") 12850 ++
           stStoreSArr OFF_C_NAT_BUILTIN (R "kca") (R "c2") 12860 ++
           stStoreSArr OFF_C_NAT_BUILTIN (R "kcm") (R "c2") 12870 ++
           stStoreSArr OFF_C_NAT_BUILTIN (R "kcsub") (R "c2") 12880 ++
           stStoreSArr OFF_C_NAT_BUILTIN (R "kcdiv") (R "c2") 12890 ++
           stStoreSArr OFF_C_NAT_BUILTIN (R "kcmod") (R "c2") 12900 ++
           stStoreSArr K_STR_CID (R "c0") (R "kcstr") 100 ++
           stStoreSArr K_EQ_CID (R "c0") (R "kceq") 110 ++
           -- Register Nat (1), Nat.zero (2), Nat.succ (3), Nat.add (4), String (5)
           [ .constI64 (R "cNat") SCID_NAT
           , .callI64 (R "eNat") "tlean_k_alloc_e" [R "st", R "c2", R "cNat", R "c0", R "c0"]
           , .callI64 (R "tyNatSucc") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "eNat", R "c0"]
           , .callI64 (R "tyNatAdd") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "tyNatSucc", R "c0"]
           ] ++
           regConstOps SCID_NAT 1 (R "eType0") (R "c0") (R "c0") 0 0 0 120 ++
           regConstOps SCID_NAT_ZERO 4 (R "eNat") (R "c0") (R "c0") 0 0 0 220 ++
           regConstOps SCID_NAT_SUCC 4 (R "tyNatSucc") (R "c0") (R "c0") 0 0 0 320 ++
           regConstOps SCID_NAT_ADD 6 (R "tyNatAdd") (R "c0") (R "c0") 0 0 0 420 ++
           regConstOps SCID_STR 1 (R "eType0") (R "c0") (R "c0") 0 0 0 520 ++
           -- PUnit (6), PUnit.unit (7)
           [ .constI64 (R "cPU") SCID_PUNIT
           , .callI64 (R "ePUu") "tlean_k_alloc_e" [R "st", R "c2", R "cPU", R "la1", R "c0"]
           ] ++
           regConstOps SCID_PUNIT 1 (R "esU") (R "c0") (R "up1") 1 0 0 620 ++
           regConstOps SCID_PUNIT_UNIT 1 (R "ePUu") (R "c0") (R "up1") 1 0 0 720 ++
           -- True (8), True.intro (9), False (10), False.elim (11)
           [ .constI64 (R "cTr") SCID_TRUE
           , .callI64 (R "eTr") "tlean_k_alloc_e" [R "st", R "c2", R "cTr", R "c0", R "c0"]
           , .constI64 (R "cFa") SCID_FALSE
           , .callI64 (R "eFa") "tlean_k_alloc_e" [R "st", R "c2", R "cFa", R "c0", R "c0"]
           , .callI64 (R "tyFE1") "tlean_k_alloc_e" [R "st", R "c5", R "eFa", R "eb1", R "c0"]
           , .callI64 (R "tyFE") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "tyFE1", R "c0"]
           ] ++
           regConstOps SCID_TRUE 3 (R "eProp") (R "c0") (R "c0") 0 1 1 820 ++
           regConstOps SCID_TRUE_INTRO 4 (R "eTr") (R "c0") (R "c0") 0 1 0 920 ++
           regConstOps SCID_FALSE 3 (R "eProp") (R "c0") (R "c0") 0 1 0 1020 ++
           regConstOps SCID_FALSE_ELIM 1 (R "tyFE") (R "c0") (R "up1") 1 0 0 1120 ++
           -- Or (12), Or.inl (13), Or.inr (14), Or.elim (15)
           [ .constI64 (R "cOr") SCID_OR
           , .callI64 (R "eOr") "tlean_k_alloc_e" [R "st", R "c2", R "cOr", R "c0", R "c0"]
           , .callI64 (R "tyOr1") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "eProp", R "c0"]
           , .callI64 (R "tyOr") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyOr1", R "c0"]
           , .callI64 (R "eOr21") "tlean_k_alloc_e" [R "st", R "c3", R "eOr", R "eb2", R "c0"]
           , .callI64 (R "eOr21b") "tlean_k_alloc_e" [R "st", R "c3", R "eOr21", R "eb1", R "c0"]
           , .callI64 (R "tyOrInl1") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eOr21b", R "c0"]
           , .callI64 (R "tyOrInl2") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyOrInl1", R "c0"]
           , .callI64 (R "tyOrInl") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyOrInl2", R "c0"]
           , .callI64 (R "tyOrInr1") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "eOr21b", R "c0"]
           , .callI64 (R "tyOrInr2") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyOrInr1", R "c0"]
           , .callI64 (R "tyOrInr") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyOrInr2", R "c0"]
           , .callI64 (R "fnBC") "tlean_k_alloc_e" [R "st", R "c5", R "eb3", R "eb3", R "c0"]
           , .callI64 (R "tyOE0") "tlean_k_alloc_e" [R "st", R "c5", R "fnBC", R "eb3", R "c0"]
           , .callI64 (R "fnAC") "tlean_k_alloc_e" [R "st", R "c5", R "eb3", R "eb2", R "c0"]
           , .callI64 (R "tyOE1") "tlean_k_alloc_e" [R "st", R "c5", R "fnAC", R "tyOE0", R "c0"]
           , .callI64 (R "tyOE2") "tlean_k_alloc_e" [R "st", R "c5", R "eOr21b", R "tyOE1", R "c0"]
           , .callI64 (R "tyOE3") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyOE2", R "c0"]
           , .callI64 (R "tyOE4") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyOE3", R "c0"]
           , .callI64 (R "tyOE") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyOE4", R "c0"]
           ] ++
           regConstOps SCID_OR 3 (R "tyOr") (R "c0") (R "c0") 0 1 2 1220 ++
           regConstOps SCID_OR_INL 4 (R "tyOrInl") (R "c0") (R "c0") 0 1 0 1320 ++
           regConstOps SCID_OR_INR 4 (R "tyOrInr") (R "c0") (R "c0") 0 1 0 1420 ++
           regConstOps SCID_OR_ELIM 1 (R "tyOE") (R "c0") (R "c0") 0 0 0 1520 ++
           -- And (16), And.intro (17)
           [ .constI64 (R "cAnd") SCID_AND
           , .callI64 (R "eAnd") "tlean_k_alloc_e" [R "st", R "c2", R "cAnd", R "c0", R "c0"]
           , .callI64 (R "eA32") "tlean_k_alloc_e" [R "st", R "c3", R "eAnd", R "eb3", R "c0"]
           , .callI64 (R "eA32b") "tlean_k_alloc_e" [R "st", R "c3", R "eA32", R "eb2", R "c0"]
           , .callI64 (R "tyAI0") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eA32b", R "c0"]
           , .callI64 (R "tyAI1") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "tyAI0", R "c0"]
           , .callI64 (R "tyAI2") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyAI1", R "c0"]
           , .callI64 (R "tyAI") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyAI2", R "c0"]
           ] ++
           regConstOps SCID_AND 3 (R "tyOr") (R "c0") (R "c0") 0 1 1 1620 ++
           regConstOps SCID_AND_INTRO 4 (R "tyAI") (R "c0") (R "c0") 0 1 0 1720 ++
           -- Prod (18), Prod.mk (19)
           [ .callI64 (R "eTmax") "tlean_k_alloc_e" [R "st", R "c1", R "lusmax", R "c0", R "c0"]
           , .callI64 (R "tyPr1") "tlean_k_alloc_e" [R "st", R "c5", R "etV", R "eTmax", R "c0"]
           , .callI64 (R "tyPr") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "tyPr1", R "c0"]
           , .constI64 (R "cProd") SCID_PROD
           , .callI64 (R "eProd") "tlean_k_alloc_e" [R "st", R "c2", R "cProd", R "la2", R "c0"]
           , .callI64 (R "eP32") "tlean_k_alloc_e" [R "st", R "c3", R "eProd", R "eb3", R "c0"]
           , .callI64 (R "eP32b") "tlean_k_alloc_e" [R "st", R "c3", R "eP32", R "eb2", R "c0"]
           , .callI64 (R "tyPM0") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eP32b", R "c0"]
           , .callI64 (R "tyPM1") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "tyPM0", R "c0"]
           , .callI64 (R "tyPM2") "tlean_k_alloc_e" [R "st", R "c5", R "etV", R "tyPM1", R "c0"]
           , .callI64 (R "tyPM") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "tyPM2", R "c0"]
           ] ++
           regConstOps SCID_PROD 3 (R "tyPr") (R "c0") (R "up2") 2 0 1 1820 ++
           regConstOps SCID_PROD_MK 4 (R "tyPM") (R "c0") (R "up2") 2 0 0 1920 ++
           -- Eq (20), Eq.refl (21), rfl (22)
           [ .constI64 (R "cEq") SCID_EQ
           , .callI64 (R "eEq") "tlean_k_alloc_e" [R "st", R "c2", R "cEq", R "la1", R "c0"]
           , .callI64 (R "tyEq0") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eProp", R "c0"]
           , .callI64 (R "tyEq1") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "tyEq0", R "c0"]
           , .callI64 (R "tyEq") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "tyEq1", R "c0"]
           , .callI64 (R "eEq100") "tlean_k_alloc_e" [R "st", R "c3", R "eEq", R "eb1", R "c0"]
           , .callI64 (R "eEq100a") "tlean_k_alloc_e" [R "st", R "c3", R "eEq100", R "eb0", R "c0"]
           , .callI64 (R "eEq100b") "tlean_k_alloc_e" [R "st", R "c3", R "eEq100a", R "eb0", R "c0"]
           , .callI64 (R "tyRefl0") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "eEq100b", R "c0"]
           , .callI64 (R "tyRefl") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "tyRefl0", R "c0"]
           , .constI64 (R "cRefl") SCID_EQ_REFL
           , .callI64 (R "eRefl") "tlean_k_alloc_e" [R "st", R "c2", R "cRefl", R "la1", R "c0"]
           , .callI64 (R "eRefl1") "tlean_k_alloc_e" [R "st", R "c3", R "eRefl", R "eb1", R "c0"]
           , .callI64 (R "eRefl2") "tlean_k_alloc_e" [R "st", R "c3", R "eRefl1", R "eb0", R "c0"]
           , .callI64 (R "valRfl0") "tlean_k_alloc_e" [R "st", R "c4", R "eb0", R "eRefl2", R "c0"]
           , .callI64 (R "valRfl") "tlean_k_alloc_e" [R "st", R "c4", R "esU", R "valRfl0", R "c0"]
           ] ++
           regConstOps SCID_EQ 1 (R "tyEq") (R "c0") (R "up1") 1 0 0 2020 ++
           regConstOps SCID_EQ_REFL 1 (R "tyRefl") (R "c0") (R "up1") 1 0 0 2120 ++
           stStoreSArr K_EQ_REFL_CID (R "c0") (R "cRefl") 21600 ++
           regConstOps SCID_RFL 2 (R "tyRefl") (R "valRfl") (R "up1") 1 0 0 2220 ++
           -- congrArg (23)
           [ .callI64 (R "eEqv") "tlean_k_alloc_e" [R "st", R "c2", R "cEq", R "la2_tail", R "c0"]
           , .callI64 (R "eEqv4") "tlean_k_alloc_e" [R "st", R "c3", R "eEqv", R "eb4", R "c0"]
           , .callI64 (R "f1b3") "tlean_k_alloc_e" [R "st", R "c3", R "eb1", R "eb3", R "c0"]
           , .callI64 (R "f1b2") "tlean_k_alloc_e" [R "st", R "c3", R "eb1", R "eb2", R "c0"]
           , .callI64 (R "eEqv_r1") "tlean_k_alloc_e" [R "st", R "c3", R "eEqv4", R "f1b3", R "c0"]
           , .callI64 (R "eEqv_ret") "tlean_k_alloc_e" [R "st", R "c3", R "eEqv_r1", R "f1b2", R "c0"]
           , .callI64 (R "eEqu4") "tlean_k_alloc_e" [R "st", R "c3", R "eEq", R "eb4", R "c0"]
           , .callI64 (R "eEqu42") "tlean_k_alloc_e" [R "st", R "c3", R "eEqu4", R "eb2", R "c0"]
           , .callI64 (R "eEqu421") "tlean_k_alloc_e" [R "st", R "c3", R "eEqu42", R "eb1", R "c0"]
           , .callI64 (R "tyCA0") "tlean_k_alloc_e" [R "st", R "c5", R "eEqu421", R "eEqv_ret", R "c0"]
           , .callI64 (R "f33") "tlean_k_alloc_e" [R "st", R "c5", R "eb3", R "eb3", R "c0"]
           , .callI64 (R "tyCA1") "tlean_k_alloc_e" [R "st", R "c5", R "f33", R "tyCA0", R "c0"]
           , .callI64 (R "tyCA2") "tlean_k_alloc_e" [R "st", R "c5", R "eb2", R "tyCA1", R "c0"]
           , .callI64 (R "tyCA3") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "tyCA2", R "c0"]
           , .callI64 (R "tyCA4") "tlean_k_alloc_e" [R "st", R "c5", R "esV", R "tyCA3", R "c0"]
           , .callI64 (R "tyCA") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "tyCA4", R "c0"]
           , .callI64 (R "vReflB4") "tlean_k_alloc_e" [R "st", R "c2", R "cRefl", R "la2_tail", R "c0"]
           , .callI64 (R "vR1") "tlean_k_alloc_e" [R "st", R "c3", R "vReflB4", R "eb4", R "c0"]
           , .callI64 (R "vR2") "tlean_k_alloc_e" [R "st", R "c3", R "vR1", R "f1b3", R "c0"]
           , .callI64 (R "vCA0") "tlean_k_alloc_e" [R "st", R "c4", R "eEqu421", R "vR2", R "c0"]
           , .callI64 (R "vCA1") "tlean_k_alloc_e" [R "st", R "c4", R "f33", R "vCA0", R "c0"]
           , .callI64 (R "vCA2") "tlean_k_alloc_e" [R "st", R "c4", R "eb2", R "vCA1", R "c0"]
           , .callI64 (R "vCA3") "tlean_k_alloc_e" [R "st", R "c4", R "eb1", R "vCA2", R "c0"]
           , .callI64 (R "vCA4") "tlean_k_alloc_e" [R "st", R "c4", R "esV", R "vCA3", R "c0"]
           , .callI64 (R "valCA") "tlean_k_alloc_e" [R "st", R "c4", R "esU", R "vCA4", R "c0"]
           ] ++
           regConstOps SCID_CONGR_ARG 2 (R "tyCA") (R "valCA") (R "up2") 2 0 0 2320 ++
           -- Quot (24), Quot.mk (25), Quot.lift (26) + init_quot
           [ .constI64 (R "cQuot") SCID_QUOT
           , .constI64 (R "cQmk") SCID_QUOT_MK
           , .constI64 (R "cQlift") SCID_QUOT_LIFT
           , .callI64 (R "eQuot") "tlean_k_alloc_e" [R "st", R "c2", R "cQuot", R "la1", R "c0"]
           , .callI64 (R "rel01") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eProp", R "c0"]
           , .callI64 (R "rel0") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "rel01", R "c0"]
           , .callI64 (R "tyQ0") "tlean_k_alloc_e" [R "st", R "c5", R "rel0", R "esU", R "c0"]
           , .callI64 (R "tyQ") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "tyQ0", R "c0"]
           , .callI64 (R "q21a") "tlean_k_alloc_e" [R "st", R "c3", R "eQuot", R "eb2", R "c0"]
           , .callI64 (R "q21") "tlean_k_alloc_e" [R "st", R "c3", R "q21a", R "eb1", R "c0"]
           , .callI64 (R "tyQmk1") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "q21", R "c0"]
           , .callI64 (R "tyQmk2") "tlean_k_alloc_e" [R "st", R "c5", R "rel0", R "tyQmk1", R "c0"]
           , .callI64 (R "tyQmk") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "tyQmk2", R "c0"]
           -- Quot.lift type
           , .callI64 (R "q43a") "tlean_k_alloc_e" [R "st", R "c3", R "eQuot", R "eb4", R "c0"]
           , .callI64 (R "q43") "tlean_k_alloc_e" [R "st", R "c3", R "q43a", R "eb3", R "c0"]
           , .callI64 (R "qlRet") "tlean_k_alloc_e" [R "st", R "c5", R "q43", R "eb3", R "c0"]
           , .callI64 (R "f32") "tlean_k_alloc_e" [R "st", R "c3", R "eb3", R "eb2", R "c0"]
           , .callI64 (R "f31") "tlean_k_alloc_e" [R "st", R "c3", R "eb3", R "eb1", R "c0"]
           , .callI64 (R "qlEq1") "tlean_k_alloc_e" [R "st", R "c3", R "eEqv4", R "f32", R "c0"]
           , .callI64 (R "qlEq") "tlean_k_alloc_e" [R "st", R "c3", R "qlEq1", R "f31", R "c0"]
           , .callI64 (R "r41") "tlean_k_alloc_e" [R "st", R "c3", R "eb4", R "eb1", R "c0"]
           , .callI64 (R "r410") "tlean_k_alloc_e" [R "st", R "c3", R "r41", R "eb0", R "c0"]
           , .callI64 (R "qlH0") "tlean_k_alloc_e" [R "st", R "c5", R "r410", R "qlEq", R "c0"]
           , .callI64 (R "qlH1") "tlean_k_alloc_e" [R "st", R "c5", R "eb4", R "qlH0", R "c0"]
           , .callI64 (R "qlH") "tlean_k_alloc_e" [R "st", R "c5", R "eb3", R "qlH1", R "c0"]
           , .callI64 (R "qlP1") "tlean_k_alloc_e" [R "st", R "c5", R "qlH", R "qlRet", R "c0"]
           , .callI64 (R "f21") "tlean_k_alloc_e" [R "st", R "c5", R "eb2", R "eb1", R "c0"]
           , .callI64 (R "qlP2") "tlean_k_alloc_e" [R "st", R "c5", R "f21", R "qlP1", R "c0"]
           , .callI64 (R "qlP3") "tlean_k_alloc_e" [R "st", R "c5", R "esV", R "qlP2", R "c0"]
           , .callI64 (R "qlP4") "tlean_k_alloc_e" [R "st", R "c5", R "rel0", R "qlP3", R "c0"]
           , .callI64 (R "tyQL") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "qlP4", R "c0"]
           ] ++
           regConstOps SCID_QUOT 1 (R "tyQ") (R "c0") (R "up1") 1 0 0 2420 ++
           regConstOps SCID_QUOT_MK 1 (R "tyQmk") (R "c0") (R "up1") 1 0 0 2520 ++
           regConstOps SCID_QUOT_LIFT 1 (R "tyQL") (R "c0") (R "up2") 2 0 0 2620 ++
           stStoreSArr K_QUOT_CID (R "c0") (R "cQuot") 2720 ++
           stStoreSArr K_QUOT_MK_CID (R "c0") (R "cQmk") 2730 ++
           stStoreSArr K_QUOT_LIFT_CID (R "c0") (R "cQlift") 2740 ++
           [ .callI64 (R "qok") "tlean_k_init_quot" [R "st"] ] ++
           -- Register all 26 symbol entries
           regSymCall [78, 97, 116] SCID_NAT 0 2800 ++
           regSymCall [78, 97, 116, 46, 122, 101, 114, 111] SCID_NAT_ZERO 0 2810 ++
           regSymCall [78, 97, 116, 46, 115, 117, 99, 99] SCID_NAT_SUCC 0 2820 ++
           regSymCall [78, 97, 116, 46, 97, 100, 100] SCID_NAT_ADD 0 2830 ++
           regSymCall [83, 116, 114, 105, 110, 103] SCID_STR 0 2840 ++
           regSymCall [80, 85, 110, 105, 116] SCID_PUNIT 1 2850 ++
           regSymCall [80, 85, 110, 105, 116, 46, 117, 110, 105, 116] SCID_PUNIT_UNIT 1 2860 ++
           regSymCall [84, 114, 117, 101] SCID_TRUE 0 2870 ++
           regSymCall [84, 114, 117, 101, 46, 105, 110, 116, 114, 111] SCID_TRUE_INTRO 0 2880 ++
           regSymCall [70, 97, 108, 115, 101] SCID_FALSE 0 2890 ++
           regSymCall [70, 97, 108, 115, 101, 46, 101, 108, 105, 109] SCID_FALSE_ELIM 1 2900 ++
           regSymCall [79, 114] SCID_OR 0 2910 ++
           regSymCall [79, 114, 46, 105, 110, 108] SCID_OR_INL 0 2920 ++
           regSymCall [79, 114, 46, 105, 110, 114] SCID_OR_INR 0 2930 ++
           regSymCall [79, 114, 46, 101, 108, 105, 109] SCID_OR_ELIM 0 2940 ++
           regSymCall [65, 110, 100] SCID_AND 0 2950 ++
           regSymCall [65, 110, 100, 46, 105, 110, 116, 114, 111] SCID_AND_INTRO 0 2960 ++
           regSymCall [80, 114, 111, 100] SCID_PROD 2 2970 ++
           regSymCall [80, 114, 111, 100, 46, 109, 107] SCID_PROD_MK 2 2980 ++
           regSymCall [69, 113] SCID_EQ 1 2990 ++
           regSymCall [69, 113, 46, 114, 101, 102, 108] SCID_EQ_REFL 1 3000 ++
           regSymCall [114, 102, 108] SCID_RFL 1 3010 ++
           regSymCall [99, 111, 110, 103, 114, 65, 114, 103] SCID_CONGR_ARG 2 3020 ++
           regSymCall [81, 117, 111, 116] SCID_QUOT 1 3030 ++
           regSymCall [81, 117, 111, 116, 46, 109, 107] SCID_QUOT_MK 1 3040 ++
           regSymCall [81, 117, 111, 116, 46, 108, 105, 102, 116] SCID_QUOT_LIFT 2 3050 ++
           [ .constI64 (R "cBool") SCID_BOOL
           , .constI64 (R "cBF") SCID_BOOL_FALSE
           , .constI64 (R "cBT") SCID_BOOL_TRUE
           , .constI64 (R "cBRec") SCID_BOOL_REC
           , .callI64 (R "eBool") "tlean_k_alloc_e" [R "st", R "c2", R "cBool", R "c0", R "c0"]
           , .callI64 (R "eBF") "tlean_k_alloc_e" [R "st", R "c2", R "cBF", R "c0", R "c0"]
           , .callI64 (R "eBT") "tlean_k_alloc_e" [R "st", R "c2", R "cBT", R "c0", R "c0"]
           , .callI64 (R "bMot") "tlean_k_alloc_e" [R "st", R "c5", R "eBool", R "esU", R "c0"]
           , .callI64 (R "mF") "tlean_k_alloc_e" [R "st", R "c3", R "eb0", R "eBF", R "c0"]
           , .callI64 (R "mT") "tlean_k_alloc_e" [R "st", R "c3", R "eb1", R "eBT", R "c0"]
           , .callI64 (R "mX") "tlean_k_alloc_e" [R "st", R "c3", R "eb3", R "eb0", R "c0"]
           , .callI64 (R "bP3") "tlean_k_alloc_e" [R "st", R "c5", R "eBool", R "mX", R "c0"]
           , .callI64 (R "bP2") "tlean_k_alloc_e" [R "st", R "c5", R "mT", R "bP3", R "c0"]
           , .callI64 (R "bP1") "tlean_k_alloc_e" [R "st", R "c5", R "mF", R "bP2", R "c0"]
           , .callI64 (R "tyBRec") "tlean_k_alloc_e" [R "st", R "c5", R "bMot", R "bP1", R "c0"]
           ] ++
           stStoreSArr K_BOOL_REC_CID (R "c0") (R "cBRec") 3060 ++
           stStoreSArr K_BOOL_FALSE_CID (R "c0") (R "cBF") 3070 ++
           stStoreSArr K_BOOL_TRUE_CID (R "c0") (R "cBT") 3080 ++
           regConstOps SCID_BOOL 3 (R "eType0") (R "c0") (R "c0") 0 0 2 3100 ++
           regConstOps SCID_BOOL_FALSE 4 (R "eBool") (R "c0") (R "c0") 0 0 0 3200 ++
           regConstOps SCID_BOOL_TRUE 4 (R "eBool") (R "c0") (R "c0") 0 0 0 3300 ++
           regConstOps SCID_BOOL_REC 1 (R "tyBRec") (R "c0") (R "up1") 1 0 0 3400 ++
           regSymCall [66, 111, 111, 108] SCID_BOOL 0 3500 ++
           regSymCall [66, 111, 111, 108, 46, 102, 97, 108, 115, 101] SCID_BOOL_FALSE 0 3510 ++
           regSymCall [102, 97, 108, 115, 101] SCID_BOOL_FALSE 0 3520 ++
           regSymCall [66, 111, 111, 108, 46, 116, 114, 117, 101] SCID_BOOL_TRUE 0 3530 ++
           regSymCall [116, 114, 117, 101] SCID_BOOL_TRUE 0 3540 ++
           regSymCall [66, 111, 111, 108, 46, 114, 101, 99] SCID_BOOL_REC 1 3550 ++
           -- StructInfo for And (16) and Prod (18)
           [ .callI64 (R "fp1") "tlean_k_pool_cons" [R "st", R "eb1", R "c0"]
           , .callI64 (R "fp2") "tlean_k_pool_cons" [R "st", R "eb1", R "fp1"]
           ] ++
           stStoreSArr OFF_C_STRUCT (R "cAnd") (R "c1") 3560 ++
           stStoreSArr OFF_C_SFIELDS (R "cAnd") (R "fp2") 3570 ++
           stStoreSArr OFF_C_IND_NP (R "cAnd") (R "c2") 3580 ++
           stStoreSArr OFF_C_STRUCT (R "cProd") (R "c1") 3590 ++
           stStoreSArr OFF_C_SFIELDS (R "cProd") (R "fp2") 3600 ++
           stStoreSArr OFF_C_IND_NP (R "cProd") (R "c2") 3610 ++
           -- Not (32), Iff (33), Exists (34), Exists.intro (35), Nat.{sub,mul,div,lt,le} (36..40)
           [ .callI64 (R "tyNot") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "eProp", R "c0"]
           , .callI64 (R "tyIff") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "tyNot", R "c0"]
           , .callI64 (R "b0Prop") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "eProp", R "c0"]
           , .callI64 (R "tyEx1") "tlean_k_alloc_e" [R "st", R "c5", R "b0Prop", R "eProp", R "c0"]
           , .callI64 (R "tyEx") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "tyEx1", R "c0"]
           , .constI64 (R "cExists") SCID_EXISTS
           , .callI64 (R "eEx") "tlean_k_alloc_e" [R "st", R "c2", R "cExists", R "la1", R "c0"]
           , .callI64 (R "eEx32") "tlean_k_alloc_e" [R "st", R "c3", R "eEx", R "eb3", R "c0"]
           , .callI64 (R "eEx32b") "tlean_k_alloc_e" [R "st", R "c3", R "eEx32", R "eb2", R "c0"]
           , .callI64 (R "eApp10") "tlean_k_alloc_e" [R "st", R "c3", R "eb1", R "eb0", R "c0"]
           , .callI64 (R "tyEI0") "tlean_k_alloc_e" [R "st", R "c5", R "eApp10", R "eEx32b", R "c0"]
           , .callI64 (R "tyEI1") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "tyEI0", R "c0"]
           , .callI64 (R "tyEI2") "tlean_k_alloc_e" [R "st", R "c5", R "b0Prop", R "tyEI1", R "c0"]
           , .callI64 (R "tyEI") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "tyEI2", R "c0"]
           , .callI64 (R "tyN2P") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "eProp", R "c0"]
           , .callI64 (R "tyNN2P") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "tyN2P", R "c0"]
           -- Not body: lam Prop (forall bvar0 False)
           , .callI64 (R "b0F") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "eFa", R "c0"]
           , .callI64 (R "valNot") "tlean_k_alloc_e" [R "st", R "c4", R "eProp", R "b0F", R "c0"]
           -- Eq.symm (41)
           , .callI64 (R "es_h1") "tlean_k_alloc_e" [R "st", R "c3", R "eEq", R "eb2", R "c0"]
           , .callI64 (R "es_h2") "tlean_k_alloc_e" [R "st", R "c3", R "es_h1", R "eb1", R "c0"]
           , .callI64 (R "es_h") "tlean_k_alloc_e" [R "st", R "c3", R "es_h2", R "eb0", R "c0"]
           , .callI64 (R "es_r1") "tlean_k_alloc_e" [R "st", R "c3", R "eEq", R "eb3", R "c0"]
           , .callI64 (R "es_r2") "tlean_k_alloc_e" [R "st", R "c3", R "es_r1", R "eb1", R "c0"]
           , .callI64 (R "es_r") "tlean_k_alloc_e" [R "st", R "c3", R "es_r2", R "eb2", R "c0"]
           , .callI64 (R "tyES0") "tlean_k_alloc_e" [R "st", R "c5", R "es_h", R "es_r", R "c0"]
           , .callI64 (R "tyES1") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "tyES0", R "c0"]
           , .callI64 (R "tyES2") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "tyES1", R "c0"]
           , .callI64 (R "tyES") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "tyES2", R "c0"]
           -- Eq.subst (42)
           , .callI64 (R "eu_ret") "tlean_k_alloc_e" [R "st", R "c3", R "eb4", R "eb2", R "c0"]
           , .callI64 (R "eu_ma") "tlean_k_alloc_e" [R "st", R "c3", R "eb3", R "eb2", R "c0"]
           , .callI64 (R "eu_p0") "tlean_k_alloc_e" [R "st", R "c5", R "eu_ma", R "eu_ret", R "c0"]
           , .callI64 (R "eu_h1") "tlean_k_alloc_e" [R "st", R "c3", R "eEq", R "eb3", R "c0"]
           , .callI64 (R "eu_h2") "tlean_k_alloc_e" [R "st", R "c3", R "eu_h1", R "eb1", R "c0"]
           , .callI64 (R "eu_h") "tlean_k_alloc_e" [R "st", R "c3", R "eu_h2", R "eb0", R "c0"]
           , .callI64 (R "eu_p1") "tlean_k_alloc_e" [R "st", R "c5", R "eu_h", R "eu_p0", R "c0"]
           , .callI64 (R "eu_p2") "tlean_k_alloc_e" [R "st", R "c5", R "eb2", R "eu_p1", R "c0"]
           , .callI64 (R "eu_p3") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eu_p2", R "c0"]
           , .callI64 (R "eu_mot") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "eProp", R "c0"]
           , .callI64 (R "eu_p4") "tlean_k_alloc_e" [R "st", R "c5", R "eu_mot", R "eu_p3", R "c0"]
           , .callI64 (R "tyEU") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "eu_p4", R "c0"]
           -- funext (43)
           , .callI64 (R "luimax") "tlean_k_alloc_u" [R "st", R "c3", R "lu100", R "lu101"]
           , .callI64 (R "la_imax") "tlean_k_pool_cons" [R "st", R "luimax", R "c0"]
           , .callI64 (R "eEqImax") "tlean_k_alloc_e" [R "st", R "c2", R "cEq", R "la_imax", R "c0"]
           , .callI64 (R "fx_fnty") "tlean_k_alloc_e" [R "st", R "c5", R "eb4", R "eb4", R "c0"]
           , .callI64 (R "fx_b40") "tlean_k_alloc_e" [R "st", R "c3", R "eb4", R "eb0", R "c0"]
           , .callI64 (R "fx_fnty_ret") "tlean_k_alloc_e" [R "st", R "c5", R "eb4", R "fx_b40", R "c0"]
           , .callI64 (R "fx_ret1") "tlean_k_alloc_e" [R "st", R "c3", R "eEqImax", R "fx_fnty_ret", R "c0"]
           , .callI64 (R "fx_ret2") "tlean_k_alloc_e" [R "st", R "c3", R "fx_ret1", R "eb2", R "c0"]
           , .callI64 (R "fx_ret") "tlean_k_alloc_e" [R "st", R "c3", R "fx_ret2", R "eb1", R "c0"]
           , .callI64 (R "fx_b30") "tlean_k_alloc_e" [R "st", R "c3", R "eb3", R "eb0", R "c0"]
           , .callI64 (R "fx_b20") "tlean_k_alloc_e" [R "st", R "c3", R "eb2", R "eb0", R "c0"]
           , .callI64 (R "fx_b10") "tlean_k_alloc_e" [R "st", R "c3", R "eb1", R "eb0", R "c0"]
           , .callI64 (R "fx_heq1") "tlean_k_alloc_e" [R "st", R "c3", R "eEqv", R "fx_b30", R "c0"]
           , .callI64 (R "fx_heq2") "tlean_k_alloc_e" [R "st", R "c3", R "fx_heq1", R "fx_b20", R "c0"]
           , .callI64 (R "fx_heq") "tlean_k_alloc_e" [R "st", R "c3", R "fx_heq2", R "fx_b10", R "c0"]
           , .callI64 (R "fx_h") "tlean_k_alloc_e" [R "st", R "c5", R "eb3", R "fx_heq", R "c0"]
           , .callI64 (R "fx_p0") "tlean_k_alloc_e" [R "st", R "c5", R "fx_h", R "fx_ret", R "c0"]
           , .callI64 (R "fx_g") "tlean_k_alloc_e" [R "st", R "c5", R "eb2", R "fx_b20", R "c0"]
           , .callI64 (R "fx_p1") "tlean_k_alloc_e" [R "st", R "c5", R "fx_g", R "fx_p0", R "c0"]
           , .callI64 (R "fx_f") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "fx_b10", R "c0"]
           , .callI64 (R "fx_p2") "tlean_k_alloc_e" [R "st", R "c5", R "fx_f", R "fx_p1", R "c0"]
           , .callI64 (R "fx_beta") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "esV", R "c0"]
           , .callI64 (R "fx_p3") "tlean_k_alloc_e" [R "st", R "c5", R "fx_beta", R "fx_p2", R "c0"]
           , .callI64 (R "tyFX") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "fx_p3", R "c0"]
           -- Exists.elim (44)
           , .callI64 (R "eEx21a") "tlean_k_alloc_e" [R "st", R "c3", R "eEx", R "eb2", R "c0"]
           , .callI64 (R "eEx21") "tlean_k_alloc_e" [R "st", R "c3", R "eEx21a", R "eb1", R "c0"]
           , .callI64 (R "ee_k1") "tlean_k_alloc_e" [R "st", R "c3", R "eb3", R "eb0", R "c0"]
           , .callI64 (R "ee_k2") "tlean_k_alloc_e" [R "st", R "c5", R "ee_k1", R "eb3", R "c0"]
           , .callI64 (R "ee_k") "tlean_k_alloc_e" [R "st", R "c5", R "eb3", R "ee_k2", R "c0"]
           , .callI64 (R "ee_p0") "tlean_k_alloc_e" [R "st", R "c5", R "ee_k", R "eb2", R "c0"]
           , .callI64 (R "ee_p1") "tlean_k_alloc_e" [R "st", R "c5", R "eEx21", R "ee_p0", R "c0"]
           , .callI64 (R "ee_p2") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "ee_p1", R "c0"]
           , .callI64 (R "ee_p3") "tlean_k_alloc_e" [R "st", R "c5", R "b0Prop", R "ee_p2", R "c0"]
           , .callI64 (R "tyEE") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "ee_p3", R "c0"]
           -- Classical.em (45) and Classical.byContradiction (46)
           , .constI64 (R "cNot_p") SCID_NOT
           , .callI64 (R "eNot_p") "tlean_k_alloc_e" [R "st", R "c2", R "cNot_p", R "c0", R "c0"]
           , .callI64 (R "notB0") "tlean_k_alloc_e" [R "st", R "c3", R "eNot_p", R "eb0", R "c0"]
           , .callI64 (R "em_o1") "tlean_k_alloc_e" [R "st", R "c3", R "eOr", R "eb0", R "c0"]
           , .callI64 (R "em_o") "tlean_k_alloc_e" [R "st", R "c3", R "em_o1", R "notB0", R "c0"]
           , .callI64 (R "tyEM") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "em_o", R "c0"]
           , .callI64 (R "bc_h") "tlean_k_alloc_e" [R "st", R "c5", R "notB0", R "eFa", R "c0"]
           , .callI64 (R "bc_1") "tlean_k_alloc_e" [R "st", R "c5", R "bc_h", R "eb1", R "c0"]
           , .callI64 (R "tyBC") "tlean_k_alloc_e" [R "st", R "c5", R "eProp", R "bc_1", R "c0"]
           -- congr (47)
           , .callI64 (R "cg_b55") "tlean_k_alloc_e" [R "st", R "c5", R "eb5", R "eb5", R "c0"]
           , .callI64 (R "cg_r1") "tlean_k_alloc_e" [R "st", R "c3", R "eb5", R "eb3", R "c0"]
           , .callI64 (R "cg_r2") "tlean_k_alloc_e" [R "st", R "c3", R "eb4", R "eb2", R "c0"]
           , .callI64 (R "cg_eq1") "tlean_k_alloc_e" [R "st", R "c3", R "eEqv", R "eb6", R "c0"]
           , .callI64 (R "cg_eq2") "tlean_k_alloc_e" [R "st", R "c3", R "cg_eq1", R "cg_r1", R "c0"]
           , .callI64 (R "cg_ret") "tlean_k_alloc_e" [R "st", R "c3", R "cg_eq2", R "cg_r2", R "c0"]
           , .callI64 (R "cg_ha1") "tlean_k_alloc_e" [R "st", R "c3", R "eEq", R "eb6", R "c0"]
           , .callI64 (R "cg_ha2") "tlean_k_alloc_e" [R "st", R "c3", R "cg_ha1", R "eb2", R "c0"]
           , .callI64 (R "cg_ha") "tlean_k_alloc_e" [R "st", R "c3", R "cg_ha2", R "eb1", R "c0"]
           , .callI64 (R "cg_hf1") "tlean_k_alloc_e" [R "st", R "c3", R "eEqImax", R "cg_b55", R "c0"]
           , .callI64 (R "cg_hf2") "tlean_k_alloc_e" [R "st", R "c3", R "cg_hf1", R "eb3", R "c0"]
           , .callI64 (R "cg_hf") "tlean_k_alloc_e" [R "st", R "c3", R "cg_hf2", R "eb2", R "c0"]
           , .callI64 (R "cg_p0") "tlean_k_alloc_e" [R "st", R "c5", R "cg_ha", R "cg_ret", R "c0"]
           , .callI64 (R "cg_p1") "tlean_k_alloc_e" [R "st", R "c5", R "cg_hf", R "cg_p0", R "c0"]
           , .callI64 (R "cg_p2") "tlean_k_alloc_e" [R "st", R "c5", R "eb4", R "cg_p1", R "c0"]
           , .callI64 (R "cg_p3") "tlean_k_alloc_e" [R "st", R "c5", R "eb3", R "cg_p2", R "c0"]
           , .callI64 (R "cg_f2") "tlean_k_alloc_e" [R "st", R "c5", R "eb2", R "eb2", R "c0"]
           , .callI64 (R "cg_p4") "tlean_k_alloc_e" [R "st", R "c5", R "cg_f2", R "cg_p3", R "c0"]
           , .callI64 (R "cg_f1") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eb1", R "c0"]
           , .callI64 (R "cg_p5") "tlean_k_alloc_e" [R "st", R "c5", R "cg_f1", R "cg_p4", R "c0"]
           , .callI64 (R "cg_p6") "tlean_k_alloc_e" [R "st", R "c5", R "esV", R "cg_p5", R "c0"]
           , .callI64 (R "tyCG") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "cg_p6", R "c0"]
           -- Eq.trans (48)
           , .callI64 (R "et_r1") "tlean_k_alloc_e" [R "st", R "c3", R "eEq", R "eb5", R "c0"]
           , .callI64 (R "et_r2") "tlean_k_alloc_e" [R "st", R "c3", R "et_r1", R "eb4", R "c0"]
           , .callI64 (R "et_ret") "tlean_k_alloc_e" [R "st", R "c3", R "et_r2", R "eb2", R "c0"]
           , .callI64 (R "et_h2a") "tlean_k_alloc_e" [R "st", R "c3", R "eEq", R "eb4", R "c0"]
           , .callI64 (R "et_h2b") "tlean_k_alloc_e" [R "st", R "c3", R "et_h2a", R "eb2", R "c0"]
           , .callI64 (R "et_h2") "tlean_k_alloc_e" [R "st", R "c3", R "et_h2b", R "eb1", R "c0"]
           , .callI64 (R "et_h1a") "tlean_k_alloc_e" [R "st", R "c3", R "eEq", R "eb3", R "c0"]
           , .callI64 (R "et_h1b") "tlean_k_alloc_e" [R "st", R "c3", R "et_h1a", R "eb2", R "c0"]
           , .callI64 (R "et_h1") "tlean_k_alloc_e" [R "st", R "c3", R "et_h1b", R "eb1", R "c0"]
           , .callI64 (R "et_p0") "tlean_k_alloc_e" [R "st", R "c5", R "et_h2", R "et_ret", R "c0"]
           , .callI64 (R "et_p1") "tlean_k_alloc_e" [R "st", R "c5", R "et_h1", R "et_p0", R "c0"]
           , .callI64 (R "et_p2") "tlean_k_alloc_e" [R "st", R "c5", R "eb2", R "et_p1", R "c0"]
           , .callI64 (R "et_p3") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "et_p2", R "c0"]
           , .callI64 (R "et_p4") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "et_p3", R "c0"]
           , .callI64 (R "tyET") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "et_p4", R "c0"]
           -- Nat.le_refl (49), Nat.le_trans (50), Nat.lt_irrefl (51)
           , .constI64 (R "cNLe") SCID_NAT_LE
           , .constI64 (R "cNLt") SCID_NAT_LT
           , .constI64 (R "cNAdd") SCID_NAT_ADD
           , .constI64 (R "cNZero") SCID_NAT_ZERO
           , .callI64 (R "eNLe") "tlean_k_alloc_e" [R "st", R "c2", R "cNLe", R "c0", R "c0"]
           , .callI64 (R "eNLt") "tlean_k_alloc_e" [R "st", R "c2", R "cNLt", R "c0", R "c0"]
           , .callI64 (R "eNAdd") "tlean_k_alloc_e" [R "st", R "c2", R "cNAdd", R "c0", R "c0"]
           , .callI64 (R "eNZero") "tlean_k_alloc_e" [R "st", R "c2", R "cNZero", R "c0", R "c0"]
           , .callI64 (R "nlr_1") "tlean_k_alloc_e" [R "st", R "c3", R "eNLe", R "eb0", R "c0"]
           , .callI64 (R "nlr_2") "tlean_k_alloc_e" [R "st", R "c3", R "nlr_1", R "eb0", R "c0"]
           , .callI64 (R "tyNLR") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "nlr_2", R "c0"]
           , .callI64 (R "nlt_r1") "tlean_k_alloc_e" [R "st", R "c3", R "eNLe", R "eb4", R "c0"]
           , .callI64 (R "nlt_ret") "tlean_k_alloc_e" [R "st", R "c3", R "nlt_r1", R "eb2", R "c0"]
           , .callI64 (R "nlt_h2a") "tlean_k_alloc_e" [R "st", R "c3", R "eNLe", R "eb2", R "c0"]
           , .callI64 (R "nlt_h2") "tlean_k_alloc_e" [R "st", R "c3", R "nlt_h2a", R "eb1", R "c0"]
           , .callI64 (R "nlt_h1a") "tlean_k_alloc_e" [R "st", R "c3", R "eNLe", R "eb2", R "c0"]
           , .callI64 (R "nlt_h1") "tlean_k_alloc_e" [R "st", R "c3", R "nlt_h1a", R "eb1", R "c0"]
           , .callI64 (R "nlt_p0") "tlean_k_alloc_e" [R "st", R "c5", R "nlt_h2", R "nlt_ret", R "c0"]
           , .callI64 (R "nlt_p1") "tlean_k_alloc_e" [R "st", R "c5", R "nlt_h1", R "nlt_p0", R "c0"]
           , .callI64 (R "nlt_p2") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "nlt_p1", R "c0"]
           , .callI64 (R "nlt_p3") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "nlt_p2", R "c0"]
           , .callI64 (R "tyNLT") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "nlt_p3", R "c0"]
           , .callI64 (R "nli_1") "tlean_k_alloc_e" [R "st", R "c3", R "eNLt", R "eb0", R "c0"]
           , .callI64 (R "nli_2") "tlean_k_alloc_e" [R "st", R "c3", R "nli_1", R "eb0", R "c0"]
           , .callI64 (R "nli_3") "tlean_k_alloc_e" [R "st", R "c3", R "eNot_p", R "nli_2", R "c0"]
           , .callI64 (R "tyNLI") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "nli_3", R "c0"]
           -- Nat.add_comm (52), Nat.add_assoc (53), Nat.add_zero (54), Nat.zero_add (55)
           , .callI64 (R "lu1_n") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
           , .callI64 (R "la_1") "tlean_k_pool_cons" [R "st", R "lu1_n", R "c0"]
           , .callI64 (R "eEq1") "tlean_k_alloc_e" [R "st", R "c2", R "cEq", R "la_1", R "c0"]
           , .callI64 (R "eEqNat") "tlean_k_alloc_e" [R "st", R "c3", R "eEq1", R "eNat", R "c0"]
           , .callI64 (R "nac_ab1") "tlean_k_alloc_e" [R "st", R "c3", R "eNAdd", R "eb1", R "c0"]
           , .callI64 (R "nac_ab") "tlean_k_alloc_e" [R "st", R "c3", R "nac_ab1", R "eb0", R "c0"]
           , .callI64 (R "nac_ba1") "tlean_k_alloc_e" [R "st", R "c3", R "eNAdd", R "eb0", R "c0"]
           , .callI64 (R "nac_ba") "tlean_k_alloc_e" [R "st", R "c3", R "nac_ba1", R "eb1", R "c0"]
           , .callI64 (R "nac_eq1") "tlean_k_alloc_e" [R "st", R "c3", R "eEqNat", R "nac_ab", R "c0"]
           , .callI64 (R "nac_eq") "tlean_k_alloc_e" [R "st", R "c3", R "nac_eq1", R "nac_ba", R "c0"]
           , .callI64 (R "nac_p1") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "nac_eq", R "c0"]
           , .callI64 (R "tyNAC") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "nac_p1", R "c0"]
           , .callI64 (R "naa_21a") "tlean_k_alloc_e" [R "st", R "c3", R "eNAdd", R "eb2", R "c0"]
           , .callI64 (R "naa_21") "tlean_k_alloc_e" [R "st", R "c3", R "naa_21a", R "eb1", R "c0"]
           , .callI64 (R "naa_l1") "tlean_k_alloc_e" [R "st", R "c3", R "eNAdd", R "naa_21", R "c0"]
           , .callI64 (R "naa_l") "tlean_k_alloc_e" [R "st", R "c3", R "naa_l1", R "eb0", R "c0"]
           , .callI64 (R "naa_10a") "tlean_k_alloc_e" [R "st", R "c3", R "eNAdd", R "eb1", R "c0"]
           , .callI64 (R "naa_10") "tlean_k_alloc_e" [R "st", R "c3", R "naa_10a", R "eb0", R "c0"]
           , .callI64 (R "naa_r1") "tlean_k_alloc_e" [R "st", R "c3", R "eNAdd", R "eb2", R "c0"]
           , .callI64 (R "naa_r") "tlean_k_alloc_e" [R "st", R "c3", R "naa_r1", R "naa_10", R "c0"]
           , .callI64 (R "naa_eq1") "tlean_k_alloc_e" [R "st", R "c3", R "eEqNat", R "naa_l", R "c0"]
           , .callI64 (R "naa_eq") "tlean_k_alloc_e" [R "st", R "c3", R "naa_eq1", R "naa_r", R "c0"]
           , .callI64 (R "naa_p1") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "naa_eq", R "c0"]
           , .callI64 (R "naa_p2") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "naa_p1", R "c0"]
           , .callI64 (R "tyNAA") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "naa_p2", R "c0"]
           , .callI64 (R "naz_a0a") "tlean_k_alloc_e" [R "st", R "c3", R "eNAdd", R "eb0", R "c0"]
           , .callI64 (R "naz_a0") "tlean_k_alloc_e" [R "st", R "c3", R "naz_a0a", R "eNZero", R "c0"]
           , .callI64 (R "naz_eq1") "tlean_k_alloc_e" [R "st", R "c3", R "eEqNat", R "naz_a0", R "c0"]
           , .callI64 (R "naz_eq") "tlean_k_alloc_e" [R "st", R "c3", R "naz_eq1", R "eb0", R "c0"]
           , .callI64 (R "tyNAZ") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "naz_eq", R "c0"]
           , .callI64 (R "nza_0aa") "tlean_k_alloc_e" [R "st", R "c3", R "eNAdd", R "eNZero", R "c0"]
           , .callI64 (R "nza_0a") "tlean_k_alloc_e" [R "st", R "c3", R "nza_0aa", R "eb0", R "c0"]
           , .callI64 (R "nza_eq1") "tlean_k_alloc_e" [R "st", R "c3", R "eEqNat", R "nza_0a", R "c0"]
           , .callI64 (R "nza_eq") "tlean_k_alloc_e" [R "st", R "c3", R "nza_eq1", R "eb0", R "c0"]
           , .callI64 (R "tyNZA") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "nza_eq", R "c0"]
           -- OfNat (56..58)
           , .constI64 (R "c9") 9
           , .constI64 (R "cOfNat") SCID_OF_NAT
           , .callI64 (R "eOfNat0") "tlean_k_alloc_e" [R "st", R "c2", R "cOfNat", R "la1", R "c0"]
           , .callI64 (R "on_t0") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "etU", R "c0"]
           , .callI64 (R "tyON") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "on_t0", R "c0"]
           , .callI64 (R "on_r1") "tlean_k_alloc_e" [R "st", R "c3", R "eOfNat0", R "eb2", R "c0"]
           , .callI64 (R "on_r") "tlean_k_alloc_e" [R "st", R "c3", R "on_r1", R "eb1", R "c0"]
           , .callI64 (R "on_mk0") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "on_r", R "c0"]
           , .callI64 (R "on_mk1") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "on_mk0", R "c0"]
           , .callI64 (R "tyONMk") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "on_mk1", R "c0"]
           , .callI64 (R "on_i1") "tlean_k_alloc_e" [R "st", R "c3", R "eOfNat0", R "eb1", R "c0"]
           , .callI64 (R "on_i") "tlean_k_alloc_e" [R "st", R "c3", R "on_i1", R "eb0", R "c0"]
           , .callI64 (R "on_f0") "tlean_k_alloc_e" [R "st", R "c5", R "on_i", R "eb2", R "c0"]
           , .callI64 (R "on_f1") "tlean_k_alloc_e" [R "st", R "c5", R "eNat", R "on_f0", R "c0"]
           , .callI64 (R "tyONF") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "on_f1", R "c0"]
           , .callI64 (R "on_pr") "tlean_k_alloc_e" [R "st", R "c9", R "cOfNat", R "c0", R "eb0"]
           , .callI64 (R "on_v0") "tlean_k_alloc_e" [R "st", R "c4", R "on_i", R "on_pr", R "c0"]
           , .callI64 (R "on_v1") "tlean_k_alloc_e" [R "st", R "c4", R "eNat", R "on_v0", R "c0"]
           , .callI64 (R "valONF") "tlean_k_alloc_e" [R "st", R "c4", R "etU", R "on_v1", R "c0"]
           -- Generic unary-param class type (Type u -> Type u)
           , .callI64 (R "tyTU") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "etU", R "c0"]
           -- Binary method field type: bvar 0 -> bvar 1 -> bvar 2
           , .callI64 (R "bm_f1") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eb2", R "c0"]
           , .callI64 (R "bm_f") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "bm_f1", R "c0"]
           -- Binary method projection suffix: forall b1 b2 -> b3
           , .callI64 (R "bm_s1") "tlean_k_alloc_e" [R "st", R "c5", R "eb2", R "eb3", R "c0"]
           , .callI64 (R "bm_s") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "bm_s1", R "c0"]
           -- Cmp method field type: bvar 0 -> bvar 1 -> Prop
           , .callI64 (R "cm_f1") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eProp", R "c0"]
           , .callI64 (R "cm_f") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "cm_f1", R "c0"]
           , .callI64 (R "cm_s1") "tlean_k_alloc_e" [R "st", R "c5", R "eb2", R "eProp", R "c0"]
           , .callI64 (R "cm_s") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "cm_s1", R "c0"]
           -- Neg method field/suffix
           , .callI64 (R "nm_f") "tlean_k_alloc_e" [R "st", R "c5", R "eb0", R "eb1", R "c0"]
           , .callI64 (R "nm_s") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eb2", R "c0"]
           -- Add (59..61), Sub (62..64), Mul (65..67), Div (68..70), Neg (71..73), LT (74..76), LE (77..79)
           , .constI64 (R "cAdd") SCID_ADD, .constI64 (R "cSub") SCID_SUB
           , .constI64 (R "cMul") SCID_MUL, .constI64 (R "cDiv") SCID_DIV
           , .constI64 (R "cNeg") SCID_NEG, .constI64 (R "cLT") SCID_LT, .constI64 (R "cLE") SCID_LE
           , .callI64 (R "eAdd0") "tlean_k_alloc_e" [R "st", R "c2", R "cAdd", R "la1", R "c0"]
           , .callI64 (R "eSub0") "tlean_k_alloc_e" [R "st", R "c2", R "cSub", R "la1", R "c0"]
           , .callI64 (R "eMul0") "tlean_k_alloc_e" [R "st", R "c2", R "cMul", R "la1", R "c0"]
           , .callI64 (R "eDiv0") "tlean_k_alloc_e" [R "st", R "c2", R "cDiv", R "la1", R "c0"]
           , .callI64 (R "eNeg0") "tlean_k_alloc_e" [R "st", R "c2", R "cNeg", R "la1", R "c0"]
           , .callI64 (R "eLT0") "tlean_k_alloc_e" [R "st", R "c2", R "cLT", R "la1", R "c0"]
           , .callI64 (R "eLE0") "tlean_k_alloc_e" [R "st", R "c2", R "cLE", R "la1", R "c0"]
           -- Mk & Proj types/values for Add..LE
           , .callI64 (R "ad_mk0") "tlean_k_alloc_e" [R "st", R "c3", R "eAdd0", R "eb1", R "c0"]
           , .callI64 (R "ad_mk1") "tlean_k_alloc_e" [R "st", R "c5", R "bm_f", R "ad_mk0", R "c0"]
           , .callI64 (R "tyAdMk") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "ad_mk1", R "c0"]
           , .callI64 (R "ad_i") "tlean_k_alloc_e" [R "st", R "c3", R "eAdd0", R "eb0", R "c0"]
           , .callI64 (R "ad_p1") "tlean_k_alloc_e" [R "st", R "c5", R "ad_i", R "bm_s", R "c0"]
           , .callI64 (R "tyAdP") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "ad_p1", R "c0"]
           , .callI64 (R "ad_pr") "tlean_k_alloc_e" [R "st", R "c9", R "cAdd", R "c0", R "eb0"]
           , .callI64 (R "ad_v0") "tlean_k_alloc_e" [R "st", R "c4", R "ad_i", R "ad_pr", R "c0"]
           , .callI64 (R "valAdP") "tlean_k_alloc_e" [R "st", R "c4", R "etU", R "ad_v0", R "c0"]
           , .callI64 (R "sb_mk0") "tlean_k_alloc_e" [R "st", R "c3", R "eSub0", R "eb1", R "c0"]
           , .callI64 (R "sb_mk1") "tlean_k_alloc_e" [R "st", R "c5", R "bm_f", R "sb_mk0", R "c0"]
           , .callI64 (R "tySbMk") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "sb_mk1", R "c0"]
           , .callI64 (R "sb_i") "tlean_k_alloc_e" [R "st", R "c3", R "eSub0", R "eb0", R "c0"]
           , .callI64 (R "sb_p1") "tlean_k_alloc_e" [R "st", R "c5", R "sb_i", R "bm_s", R "c0"]
           , .callI64 (R "tySbP") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "sb_p1", R "c0"]
           , .callI64 (R "sb_pr") "tlean_k_alloc_e" [R "st", R "c9", R "cSub", R "c0", R "eb0"]
           , .callI64 (R "sb_v0") "tlean_k_alloc_e" [R "st", R "c4", R "sb_i", R "sb_pr", R "c0"]
           , .callI64 (R "valSbP") "tlean_k_alloc_e" [R "st", R "c4", R "etU", R "sb_v0", R "c0"]
           , .callI64 (R "ml_mk0") "tlean_k_alloc_e" [R "st", R "c3", R "eMul0", R "eb1", R "c0"]
           , .callI64 (R "ml_mk1") "tlean_k_alloc_e" [R "st", R "c5", R "bm_f", R "ml_mk0", R "c0"]
           , .callI64 (R "tyMlMk") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "ml_mk1", R "c0"]
           , .callI64 (R "ml_i") "tlean_k_alloc_e" [R "st", R "c3", R "eMul0", R "eb0", R "c0"]
           , .callI64 (R "ml_p1") "tlean_k_alloc_e" [R "st", R "c5", R "ml_i", R "bm_s", R "c0"]
           , .callI64 (R "tyMlP") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "ml_p1", R "c0"]
           , .callI64 (R "ml_pr") "tlean_k_alloc_e" [R "st", R "c9", R "cMul", R "c0", R "eb0"]
           , .callI64 (R "ml_v0") "tlean_k_alloc_e" [R "st", R "c4", R "ml_i", R "ml_pr", R "c0"]
           , .callI64 (R "valMlP") "tlean_k_alloc_e" [R "st", R "c4", R "etU", R "ml_v0", R "c0"]
           , .callI64 (R "dv_mk0") "tlean_k_alloc_e" [R "st", R "c3", R "eDiv0", R "eb1", R "c0"]
           , .callI64 (R "dv_mk1") "tlean_k_alloc_e" [R "st", R "c5", R "bm_f", R "dv_mk0", R "c0"]
           , .callI64 (R "tyDvMk") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "dv_mk1", R "c0"]
           , .callI64 (R "dv_i") "tlean_k_alloc_e" [R "st", R "c3", R "eDiv0", R "eb0", R "c0"]
           , .callI64 (R "dv_p1") "tlean_k_alloc_e" [R "st", R "c5", R "dv_i", R "bm_s", R "c0"]
           , .callI64 (R "tyDvP") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "dv_p1", R "c0"]
           , .callI64 (R "dv_pr") "tlean_k_alloc_e" [R "st", R "c9", R "cDiv", R "c0", R "eb0"]
           , .callI64 (R "dv_v0") "tlean_k_alloc_e" [R "st", R "c4", R "dv_i", R "dv_pr", R "c0"]
           , .callI64 (R "valDvP") "tlean_k_alloc_e" [R "st", R "c4", R "etU", R "dv_v0", R "c0"]
           , .callI64 (R "ng_mk0") "tlean_k_alloc_e" [R "st", R "c3", R "eNeg0", R "eb1", R "c0"]
           , .callI64 (R "ng_mk1") "tlean_k_alloc_e" [R "st", R "c5", R "nm_f", R "ng_mk0", R "c0"]
           , .callI64 (R "tyNgMk") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "ng_mk1", R "c0"]
           , .callI64 (R "ng_i") "tlean_k_alloc_e" [R "st", R "c3", R "eNeg0", R "eb0", R "c0"]
           , .callI64 (R "ng_p1") "tlean_k_alloc_e" [R "st", R "c5", R "ng_i", R "nm_s", R "c0"]
           , .callI64 (R "tyNgP") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "ng_p1", R "c0"]
           , .callI64 (R "ng_pr") "tlean_k_alloc_e" [R "st", R "c9", R "cNeg", R "c0", R "eb0"]
           , .callI64 (R "ng_v0") "tlean_k_alloc_e" [R "st", R "c4", R "ng_i", R "ng_pr", R "c0"]
           , .callI64 (R "valNgP") "tlean_k_alloc_e" [R "st", R "c4", R "etU", R "ng_v0", R "c0"]
           , .callI64 (R "lt_mk0") "tlean_k_alloc_e" [R "st", R "c3", R "eLT0", R "eb1", R "c0"]
           , .callI64 (R "lt_mk1") "tlean_k_alloc_e" [R "st", R "c5", R "cm_f", R "lt_mk0", R "c0"]
           , .callI64 (R "tyLTMk") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "lt_mk1", R "c0"]
           , .callI64 (R "lt_i") "tlean_k_alloc_e" [R "st", R "c3", R "eLT0", R "eb0", R "c0"]
           , .callI64 (R "lt_p1") "tlean_k_alloc_e" [R "st", R "c5", R "lt_i", R "cm_s", R "c0"]
           , .callI64 (R "tyLTP") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "lt_p1", R "c0"]
           , .callI64 (R "lt_pr") "tlean_k_alloc_e" [R "st", R "c9", R "cLT", R "c0", R "eb0"]
           , .callI64 (R "lt_v0") "tlean_k_alloc_e" [R "st", R "c4", R "lt_i", R "lt_pr", R "c0"]
           , .callI64 (R "valLTP") "tlean_k_alloc_e" [R "st", R "c4", R "etU", R "lt_v0", R "c0"]
           , .callI64 (R "le_mk0") "tlean_k_alloc_e" [R "st", R "c3", R "eLE0", R "eb1", R "c0"]
           , .callI64 (R "le_mk1") "tlean_k_alloc_e" [R "st", R "c5", R "cm_f", R "le_mk0", R "c0"]
           , .callI64 (R "tyLEMk") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "le_mk1", R "c0"]
           , .callI64 (R "le_i") "tlean_k_alloc_e" [R "st", R "c3", R "eLE0", R "eb0", R "c0"]
           , .callI64 (R "le_p1") "tlean_k_alloc_e" [R "st", R "c5", R "le_i", R "cm_s", R "c0"]
           , .callI64 (R "tyLEP") "tlean_k_alloc_e" [R "st", R "c5", R "etU", R "le_p1", R "c0"]
           , .callI64 (R "le_pr") "tlean_k_alloc_e" [R "st", R "c9", R "cLE", R "c0", R "eb0"]
           , .callI64 (R "le_v0") "tlean_k_alloc_e" [R "st", R "c4", R "le_i", R "le_pr", R "c0"]
           , .callI64 (R "valLEP") "tlean_k_alloc_e" [R "st", R "c4", R "etU", R "le_v0", R "c0"]
           -- Coe (80..82)
           , .constI64 (R "cCoe") SCID_COE
           , .callI64 (R "eCoe0") "tlean_k_alloc_e" [R "st", R "c2", R "cCoe", R "la2", R "c0"]
           , .callI64 (R "lum1u") "tlean_k_alloc_u" [R "st", R "c2", R "lu1", R "lu100"]
           , .callI64 (R "lum1uv") "tlean_k_alloc_u" [R "st", R "c2", R "lum1u", R "lu101"]
           , .callI64 (R "co_st") "tlean_k_alloc_e" [R "st", R "c1", R "lum1uv", R "c0", R "c0"]
           , .callI64 (R "co_t0") "tlean_k_alloc_e" [R "st", R "c5", R "esV", R "co_st", R "c0"]
           , .callI64 (R "tyCoe") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "co_t0", R "c0"]
           , .callI64 (R "co_fn") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eb1", R "c0"]
           , .callI64 (R "co_r1") "tlean_k_alloc_e" [R "st", R "c3", R "eCoe0", R "eb2", R "c0"]
           , .callI64 (R "co_r") "tlean_k_alloc_e" [R "st", R "c3", R "co_r1", R "eb1", R "c0"]
           , .callI64 (R "co_m0") "tlean_k_alloc_e" [R "st", R "c5", R "co_fn", R "co_r", R "c0"]
           , .callI64 (R "co_m1") "tlean_k_alloc_e" [R "st", R "c5", R "esV", R "co_m0", R "c0"]
           , .callI64 (R "tyCoeMk") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "co_m1", R "c0"]
           , .callI64 (R "co_i1") "tlean_k_alloc_e" [R "st", R "c3", R "eCoe0", R "eb1", R "c0"]
           , .callI64 (R "co_i") "tlean_k_alloc_e" [R "st", R "c3", R "co_i1", R "eb0", R "c0"]
           , .callI64 (R "co_f0") "tlean_k_alloc_e" [R "st", R "c5", R "eb2", R "eb2", R "c0"]
           , .callI64 (R "co_f1") "tlean_k_alloc_e" [R "st", R "c5", R "co_i", R "co_f0", R "c0"]
           , .callI64 (R "co_f2") "tlean_k_alloc_e" [R "st", R "c5", R "esV", R "co_f1", R "c0"]
           , .callI64 (R "tyCoeP") "tlean_k_alloc_e" [R "st", R "c5", R "esU", R "co_f2", R "c0"]
           , .callI64 (R "co_pr") "tlean_k_alloc_e" [R "st", R "c9", R "cCoe", R "c0", R "eb0"]
           , .callI64 (R "co_v0") "tlean_k_alloc_e" [R "st", R "c4", R "co_i", R "co_pr", R "c0"]
           , .callI64 (R "co_v1") "tlean_k_alloc_e" [R "st", R "c4", R "esV", R "co_v0", R "c0"]
           , .callI64 (R "valCoeP") "tlean_k_alloc_e" [R "st", R "c4", R "esU", R "co_v1", R "c0"]
           ] ++
           regConstOps SCID_NOT 2 (R "tyNot") (R "valNot") (R "c0") 0 0 0 3700 ++
           regConstOps SCID_IFF 3 (R "tyIff") (R "c0") (R "c0") 0 1 1 3800 ++
           [ .constI64 (R "cIff_st") SCID_IFF
           , .callI64 (R "eb3_iff") "tlean_k_alloc_e" [R "st", R "c0", R "c3", R "c0", R "c0"]
           , .callI64 (R "iffF0") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eb1", R "c0"]
           , .callI64 (R "iffF1") "tlean_k_alloc_e" [R "st", R "c5", R "eb1", R "eb3_iff", R "c0"]
           , .callI64 (R "fpIff1") "tlean_k_pool_cons" [R "st", R "iffF1", R "c0"]
           , .callI64 (R "fpIff2") "tlean_k_pool_cons" [R "st", R "iffF0", R "fpIff1"]
           ] ++
           stStoreSArr OFF_C_STRUCT (R "cIff_st") (R "c1") 38510 ++
           stStoreSArr OFF_C_SFIELDS (R "cIff_st") (R "fpIff2") 38520 ++
           stStoreSArr OFF_C_IND_NP (R "cIff_st") (R "c2") 38530 ++
           regConstOps SCID_EXISTS 3 (R "tyEx") (R "c0") (R "up1") 1 1 1 3900 ++
           regConstOps SCID_EXISTS_INTRO 4 (R "tyEI") (R "c0") (R "up1") 1 1 0 4000 ++
           regConstOps SCID_NAT_SUB 6 (R "tyNatAdd") (R "c0") (R "c0") 0 0 0 4100 ++
           regConstOps SCID_NAT_MUL 6 (R "tyNatAdd") (R "c0") (R "c0") 0 0 0 4200 ++
           regConstOps SCID_NAT_DIV 6 (R "tyNatAdd") (R "c0") (R "c0") 0 0 0 4300 ++
           regConstOps SCID_NAT_MOD 6 (R "tyNatAdd") (R "c0") (R "c0") 0 0 0 12300 ++
           regConstOps SCID_NAT_LE 1 (R "tyNN2P") (R "c0") (R "c0") 0 0 0 4500 ++
           -- Nat.lt m n reduces to Nat.le (Nat.succ m) n.
           [ .constI64 (R "ltSuccId") SCID_NAT_SUCC
           , .callI64 (R "ltSucc") "tlean_k_alloc_e" [R "st", R "c2", R "ltSuccId", R "c0", R "c0"]
           , .callI64 (R "ltM") "tlean_k_alloc_e" [R "st", R "c3", R "ltSucc", R "eb1", R "c0"]
           , .callI64 (R "ltLe") "tlean_k_alloc_e" [R "st", R "c3", R "eNLe", R "ltM", R "c0"]
           , .callI64 (R "ltBody") "tlean_k_alloc_e" [R "st", R "c3", R "ltLe", R "eb0", R "c0"]
           , .callI64 (R "ltN") "tlean_k_alloc_e" [R "st", R "c4", R "eNat", R "ltBody", R "c0"]
           , .callI64 (R "valNatLt") "tlean_k_alloc_e" [R "st", R "c4", R "eNat", R "ltN", R "c0"]
           ] ++
           regConstOps SCID_NAT_LT 2 (R "tyNN2P") (R "valNatLt") (R "c0") 0 0 0 4400 ++
           regSymCall [78, 111, 116] SCID_NOT 0 4600 ++
           regSymCall [73, 102, 102] SCID_IFF 0 4610 ++
           regSymCall [69, 120, 105, 115, 116, 115] SCID_EXISTS 1 4620 ++
           regSymCall [69, 120, 105, 115, 116, 115, 46, 105, 110, 116, 114, 111] SCID_EXISTS_INTRO 1 4630 ++
           regSymCall [226, 132, 149] SCID_NAT 0 4640 ++
           regSymCall [78, 97, 116, 46, 115, 117, 98] SCID_NAT_SUB 0 4650 ++
           regSymCall [78, 97, 116, 46, 109, 117, 108] SCID_NAT_MUL 0 4660 ++
           regSymCall [78, 97, 116, 46, 100, 105, 118] SCID_NAT_DIV 0 4670 ++
           regSymCall [78, 97, 116, 46, 109, 111, 100] SCID_NAT_MOD 0 12400 ++
           regSymCall [78, 97, 116, 46, 108, 116] SCID_NAT_LT 0 4680 ++
           regSymCall [78, 97, 116, 46, 108, 101] SCID_NAT_LE 0 4690 ++
           regConstOps SCID_EQ_SYMM 1 (R "tyES") (R "c0") (R "up1") 1 0 0 4800 ++
           regConstOps SCID_EQ_SUBST 1 (R "tyEU") (R "c0") (R "up1") 1 0 0 4900 ++
           regConstOps SCID_FUNEXT 1 (R "tyFX") (R "c0") (R "up2") 2 0 0 5000 ++
           regSymCall [69, 113, 46, 115, 121, 109, 109] SCID_EQ_SYMM 1 5100 ++
           regSymCall [69, 113, 46, 115, 117, 98, 115, 116] SCID_EQ_SUBST 1 5110 ++
           regSymCall [102, 117, 110, 101, 120, 116] SCID_FUNEXT 2 5120 ++
           regConstOps SCID_EXISTS_ELIM 1 (R "tyEE") (R "c0") (R "up1") 1 0 0 5200 ++
           regConstOps SCID_CLASSICAL_EM 1 (R "tyEM") (R "c0") (R "c0") 0 0 0 5300 ++
           regConstOps SCID_CLASSICAL_BY_CONTRA 1 (R "tyBC") (R "c0") (R "c0") 0 0 0 5400 ++
           regConstOps SCID_CONGR 1 (R "tyCG") (R "c0") (R "up2") 2 0 0 5500 ++
           regConstOps SCID_EQ_TRANS 1 (R "tyET") (R "c0") (R "up1") 1 0 0 5600 ++
           regConstOps SCID_NAT_LE_REFL 1 (R "tyNLR") (R "c0") (R "c0") 0 0 0 5700 ++
           regConstOps SCID_NAT_LE_TRANS 1 (R "tyNLT") (R "c0") (R "c0") 0 0 0 5800 ++
           regConstOps SCID_NAT_LT_IRREFL 1 (R "tyNLI") (R "c0") (R "c0") 0 0 0 5900 ++
           regConstOps SCID_NAT_ADD_COMM 1 (R "tyNAC") (R "c0") (R "c0") 0 0 0 6000 ++
           regConstOps SCID_NAT_ADD_ASSOC 1 (R "tyNAA") (R "c0") (R "c0") 0 0 0 6100 ++
           regConstOps SCID_NAT_ADD_ZERO 1 (R "tyNAZ") (R "c0") (R "c0") 0 0 0 6200 ++
           regConstOps SCID_NAT_ZERO_ADD 1 (R "tyNZA") (R "c0") (R "c0") 0 0 0 6300 ++
           regSymCall [69, 120, 105, 115, 116, 115, 46, 101, 108, 105, 109] SCID_EXISTS_ELIM 1 6500 ++
           regSymCall [67, 108, 97, 115, 115, 105, 99, 97, 108, 46, 101, 109] SCID_CLASSICAL_EM 0 6510 ++
           regSymCall [67, 108, 97, 115, 115, 105, 99, 97, 108, 46, 98, 121, 67, 111, 110, 116, 114, 97, 100, 105, 99, 116, 105, 111, 110] SCID_CLASSICAL_BY_CONTRA 0 6520 ++
           regSymCall [99, 111, 110, 103, 114] SCID_CONGR 2 6530 ++
           regSymCall [69, 113, 46, 116, 114, 97, 110, 115] SCID_EQ_TRANS 1 6540 ++
           regSymCall [78, 97, 116, 46, 108, 101, 95, 114, 101, 102, 108] SCID_NAT_LE_REFL 0 6550 ++
           regSymCall [78, 97, 116, 46, 108, 101, 95, 116, 114, 97, 110, 115] SCID_NAT_LE_TRANS 0 6560 ++
           regSymCall [78, 97, 116, 46, 108, 116, 95, 105, 114, 114, 101, 102, 108] SCID_NAT_LT_IRREFL 0 6570 ++
           regSymCall [78, 97, 116, 46, 97, 100, 100, 95, 99, 111, 109, 109] SCID_NAT_ADD_COMM 0 6580 ++
           regSymCall [78, 97, 116, 46, 97, 100, 100, 95, 97, 115, 115, 111, 99] SCID_NAT_ADD_ASSOC 0 6590 ++
           regSymCall [78, 97, 116, 46, 97, 100, 100, 95, 122, 101, 114, 111] SCID_NAT_ADD_ZERO 0 6600 ++
           regSymCall [78, 97, 116, 46, 122, 101, 114, 111, 95, 97, 100, 100] SCID_NAT_ZERO_ADD 0 6610 ++
           regConstOps SCID_OF_NAT 3 (R "tyON") (R "c0") (R "up1") 1 0 1 6720 ++
           regConstOps SCID_OF_NAT_MK 4 (R "tyONMk") (R "c0") (R "up1") 1 0 0 6800 ++
           regConstOps SCID_OF_NAT_OF_NAT 2 (R "tyONF") (R "valONF") (R "up1") 1 0 0 6880 ++
           regConstOps SCID_ADD 3 (R "tyTU") (R "c0") (R "up1") 1 0 1 6960 ++
           regConstOps SCID_ADD_MK 4 (R "tyAdMk") (R "c0") (R "up1") 1 0 0 7040 ++
           regConstOps SCID_ADD_ADD 2 (R "tyAdP") (R "valAdP") (R "up1") 1 0 0 7120 ++
           regConstOps SCID_SUB 3 (R "tyTU") (R "c0") (R "up1") 1 0 1 7200 ++
           regConstOps SCID_SUB_MK 4 (R "tySbMk") (R "c0") (R "up1") 1 0 0 7280 ++
           regConstOps SCID_SUB_SUB 2 (R "tySbP") (R "valSbP") (R "up1") 1 0 0 7360 ++
           regConstOps SCID_MUL 3 (R "tyTU") (R "c0") (R "up1") 1 0 1 7440 ++
           regConstOps SCID_MUL_MK 4 (R "tyMlMk") (R "c0") (R "up1") 1 0 0 7520 ++
           regConstOps SCID_MUL_MUL 2 (R "tyMlP") (R "valMlP") (R "up1") 1 0 0 7600 ++
           regConstOps SCID_DIV 3 (R "tyTU") (R "c0") (R "up1") 1 0 1 7680 ++
           regConstOps SCID_DIV_MK 4 (R "tyDvMk") (R "c0") (R "up1") 1 0 0 7760 ++
           regConstOps SCID_DIV_DIV 2 (R "tyDvP") (R "valDvP") (R "up1") 1 0 0 7840 ++
           regConstOps SCID_NEG 3 (R "tyTU") (R "c0") (R "up1") 1 0 1 7920 ++
           regConstOps SCID_NEG_MK 4 (R "tyNgMk") (R "c0") (R "up1") 1 0 0 8000 ++
           regConstOps SCID_NEG_NEG 2 (R "tyNgP") (R "valNgP") (R "up1") 1 0 0 8080 ++
           regConstOps SCID_LT 3 (R "tyTU") (R "c0") (R "up1") 1 0 1 8160 ++
           regConstOps SCID_LT_MK 4 (R "tyLTMk") (R "c0") (R "up1") 1 0 0 8240 ++
           regConstOps SCID_LT_LT 2 (R "tyLTP") (R "valLTP") (R "up1") 1 0 0 8320 ++
           regConstOps SCID_LE 3 (R "tyTU") (R "c0") (R "up1") 1 0 1 8400 ++
           regConstOps SCID_LE_MK 4 (R "tyLEMk") (R "c0") (R "up1") 1 0 0 8480 ++
           regConstOps SCID_LE_LE 2 (R "tyLEP") (R "valLEP") (R "up1") 1 0 0 8560 ++
           regConstOps SCID_COE 3 (R "tyCoe") (R "c0") (R "up2") 2 0 1 8640 ++
           regConstOps SCID_COE_MK 4 (R "tyCoeMk") (R "c0") (R "up2") 2 0 0 8720 ++
           regConstOps SCID_COE_COE 2 (R "tyCoeP") (R "valCoeP") (R "up2") 2 0 0 8800 ++
           regSymCall [79, 102, 78, 97, 116] SCID_OF_NAT 1 8880 ++
           regSymCall [79, 102, 78, 97, 116, 46, 109, 107] SCID_OF_NAT_MK 1 8890 ++
           regSymCall [79, 102, 78, 97, 116, 46, 111, 102, 78, 97, 116] SCID_OF_NAT_OF_NAT 1 8900 ++
           regSymCall [65, 100, 100] SCID_ADD 1 8910 ++
           regSymCall [65, 100, 100, 46, 109, 107] SCID_ADD_MK 1 8920 ++
           regSymCall [65, 100, 100, 46, 97, 100, 100] SCID_ADD_ADD 1 8930 ++
           regSymCall [83, 117, 98] SCID_SUB 1 8940 ++
           regSymCall [83, 117, 98, 46, 109, 107] SCID_SUB_MK 1 8950 ++
           regSymCall [83, 117, 98, 46, 115, 117, 98] SCID_SUB_SUB 1 8960 ++
           regSymCall [77, 117, 108] SCID_MUL 1 8970 ++
           regSymCall [77, 117, 108, 46, 109, 107] SCID_MUL_MK 1 8980 ++
           regSymCall [77, 117, 108, 46, 109, 117, 108] SCID_MUL_MUL 1 8990 ++
           regSymCall [68, 105, 118] SCID_DIV 1 9000 ++
           regSymCall [68, 105, 118, 46, 109, 107] SCID_DIV_MK 1 9010 ++
           regSymCall [68, 105, 118, 46, 100, 105, 118] SCID_DIV_DIV 1 9020 ++
           regSymCall [78, 101, 103] SCID_NEG 1 9030 ++
           regSymCall [78, 101, 103, 46, 109, 107] SCID_NEG_MK 1 9040 ++
           regSymCall [78, 101, 103, 46, 110, 101, 103] SCID_NEG_NEG 1 9050 ++
           regSymCall [76, 84] SCID_LT 1 9060 ++
           regSymCall [76, 84, 46, 109, 107] SCID_LT_MK 1 9070 ++
           regSymCall [76, 84, 46, 108, 116] SCID_LT_LT 1 9080 ++
           regSymCall [76, 69] SCID_LE 1 9090 ++
           regSymCall [76, 69, 46, 109, 107] SCID_LE_MK 1 9100 ++
           regSymCall [76, 69, 46, 108, 101] SCID_LE_LE 1 9110 ++
           regSymCall [67, 111, 101] SCID_COE 2 9120 ++
           regSymCall [67, 111, 101, 46, 109, 107] SCID_COE_MK 2 9130 ++
           regSymCall [67, 111, 101, 46, 99, 111, 101] SCID_COE_COE 2 9140 ++
           [ .constI64 (R "cAI_cc") SCID_AND_INTRO
           , .constI64 (R "cPM_cc") SCID_PROD_MK
           , .constI64 (R "cEqSy_id") SCID_EQ_SYMM
           , .constI64 (R "cEqSu_id") SCID_EQ_SUBST
           , .constI64 (R "cFx_id") SCID_FUNEXT
           , .constI64 (R "cEE_id") SCID_EXISTS_ELIM
           , .constI64 (R "cBC_id") SCID_CLASSICAL_BY_CONTRA
           , .constI64 (R "cCG_id") SCID_CONGR
           , .constI64 (R "cET_id") SCID_EQ_TRANS
           , .constI64 (R "cNLT_id") SCID_NAT_LE_TRANS
           , .constI64 (R "cBi1") 1
           , .constI64 (R "cBi21") 21
           , .constI64 (R "cBi85") 85
           , .constI64 (R "cBi1365") 1365
           , .constI64 (R "cNa2") 2
           , .constI64 (R "cNa4") 4
           , .constI64 (R "cNa5") 5
           , .constI64 (R "cNa6") 6
           , .constI64 (R "cNa8") 8
           ] ++
           stStoreSurf S_NINST (R "c0") 4700 ++
           stStoreSurf S_NMVAR (R "c0") 4710 ++
           stStoreSurf S_FIRST_LEVEL (R "c0") 4715 ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cAnd") (R "cAI_cc") 4720 ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cProd") (R "cPM_cc") 4730 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cRefl") (R "cBi1") 14700 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cRefl") (R "cNa2") 14710 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cEqSy_id") (R "cBi21") 5130 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cEqSy_id") (R "cNa4") 5140 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cEqSu_id") (R "cBi85") 5150 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cEqSu_id") (R "cNa6") 5160 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cFx_id") (R "cBi85") 5170 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cFx_id") (R "cNa5") 5180 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cEE_id") (R "cBi21") 6620 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cEE_id") (R "cNa5") 6630 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cBC_id") (R "cBi1") 6640 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cBC_id") (R "cNa2") 6650 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cCG_id") (R "cBi1365") 6660 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cCG_id") (R "cNa8") 6670 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cET_id") (R "cBi85") 6680 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cET_id") (R "cNa6") 6690 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cNLT_id") (R "cBi21") 6700 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cNLT_id") (R "cNa5") 6710 ++
           [ .constI64 (R "cON_m") SCID_OF_NAT_MK, .constI64 (R "cON_p") SCID_OF_NAT_OF_NAT
           , .constI64 (R "cAd_m") SCID_ADD_MK, .constI64 (R "cAd_p") SCID_ADD_ADD
           , .constI64 (R "cSb_m") SCID_SUB_MK, .constI64 (R "cSb_p") SCID_SUB_SUB
           , .constI64 (R "cMl_m") SCID_MUL_MK, .constI64 (R "cMl_p") SCID_MUL_MUL
           , .constI64 (R "cDv_m") SCID_DIV_MK, .constI64 (R "cDv_p") SCID_DIV_DIV
           , .constI64 (R "cNg_m") SCID_NEG_MK, .constI64 (R "cNg_p") SCID_NEG_NEG
           , .constI64 (R "cLT_m") SCID_LT_MK, .constI64 (R "cLT_p") SCID_LT_LT
           , .constI64 (R "cLE_m") SCID_LE_MK, .constI64 (R "cLE_p") SCID_LE_LE
           , .constI64 (R "cCo_m") SCID_COE_MK, .constI64 (R "cCo_p") SCID_COE_COE
           , .constI64 (R "cBi9") 9, .constI64 (R "cBi33") 33, .constI64 (R "cBi37") 37
           , .constI64 (R "cNa3") 3
           , .callI64 (R "fp_on") "tlean_k_pool_cons" [R "st", R "eb1", R "c0"]
           , .callI64 (R "fp_bm") "tlean_k_pool_cons" [R "st", R "bm_f", R "c0"]
           , .callI64 (R "fp_nm") "tlean_k_pool_cons" [R "st", R "nm_f", R "c0"]
           , .callI64 (R "fp_cm") "tlean_k_pool_cons" [R "st", R "cm_f", R "c0"]
           , .callI64 (R "fp_co") "tlean_k_pool_cons" [R "st", R "co_fn", R "c0"]
           ] ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cOfNat") (R "cON_m") 9150 ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cAdd") (R "cAd_m") 9160 ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cSub") (R "cSb_m") 9170 ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cMul") (R "cMl_m") 9180 ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cDiv") (R "cDv_m") 9190 ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cNeg") (R "cNg_m") 9200 ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cLT") (R "cLT_m") 9210 ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cLE") (R "cLE_m") 9220 ++
           stStoreSArr OFF_S_CLASS_CTOR (R "cCoe") (R "cCo_m") 9230 ++
           stStoreSArr OFF_C_STRUCT (R "cOfNat") (R "c1") 9240 ++
           stStoreSArr OFF_C_SFIELDS (R "cOfNat") (R "fp_on") 9250 ++
           stStoreSArr OFF_C_STRUCT (R "cAdd") (R "c1") 9260 ++
           stStoreSArr OFF_C_SFIELDS (R "cAdd") (R "fp_bm") 9270 ++
           stStoreSArr OFF_C_STRUCT (R "cSub") (R "c1") 9280 ++
           stStoreSArr OFF_C_SFIELDS (R "cSub") (R "fp_bm") 9290 ++
           stStoreSArr OFF_C_STRUCT (R "cMul") (R "c1") 9300 ++
           stStoreSArr OFF_C_SFIELDS (R "cMul") (R "fp_bm") 9310 ++
           stStoreSArr OFF_C_STRUCT (R "cDiv") (R "c1") 9320 ++
           stStoreSArr OFF_C_SFIELDS (R "cDiv") (R "fp_bm") 9330 ++
           stStoreSArr OFF_C_STRUCT (R "cNeg") (R "c1") 9340 ++
           stStoreSArr OFF_C_SFIELDS (R "cNeg") (R "fp_nm") 9350 ++
           stStoreSArr OFF_C_STRUCT (R "cLT") (R "c1") 9360 ++
           stStoreSArr OFF_C_SFIELDS (R "cLT") (R "fp_cm") 9370 ++
           stStoreSArr OFF_C_STRUCT (R "cLE") (R "c1") 9380 ++
           stStoreSArr OFF_C_SFIELDS (R "cLE") (R "fp_cm") 9390 ++
           stStoreSArr OFF_C_STRUCT (R "cCoe") (R "c1") 9400 ++
           stStoreSArr OFF_C_SFIELDS (R "cCoe") (R "fp_co") 9410 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cON_p") (R "cBi33") 9420 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cON_p") (R "cNa3") 9430 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cAd_p") (R "cBi9") 9440 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cAd_p") (R "cNa2") 9450 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cSb_p") (R "cBi9") 9460 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cSb_p") (R "cNa2") 9470 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cMl_p") (R "cBi9") 9480 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cMl_p") (R "cNa2") 9490 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cDv_p") (R "cBi9") 9500 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cDv_p") (R "cNa2") 9510 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cNg_p") (R "cBi9") 9520 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cNg_p") (R "cNa2") 9530 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cLT_p") (R "cBi9") 9540 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cLT_p") (R "cNa2") 9550 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cLE_p") (R "cBi9") 9560 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cLE_p") (R "cNa2") 9570 ++
           stStoreSArr OFF_S_SYM_BINFO (R "cCo_p") (R "cBi37") 9580 ++
           stStoreSArr OFF_S_SYM_NARGS (R "cCo_p") (R "cNa3") 9590 ++
           [ .constI64 (R "cOr_np") SCID_OR
           , .constI64 (R "cEx_np") SCID_EXISTS
           ] ++
           stStoreSArr OFF_C_IND_NP (R "cOr_np") (R "c2") 9600 ++
           stStoreSArr OFF_C_IND_NP (R "cEx_np") (R "c2") 9610 ++
           stStoreSArr OFF_C_IND_NP (R "cOfNat") (R "c2") 9620 ++
           stStoreSArr OFF_C_IND_NP (R "cAdd") (R "c1") 9630 ++
           stStoreSArr OFF_C_IND_NP (R "cSub") (R "c1") 9640 ++
           stStoreSArr OFF_C_IND_NP (R "cMul") (R "c1") 9650 ++
           stStoreSArr OFF_C_IND_NP (R "cDiv") (R "c1") 9660 ++
           stStoreSArr OFF_C_IND_NP (R "cNeg") (R "c1") 9670 ++
           stStoreSArr OFF_C_IND_NP (R "cLT") (R "c1") 9680 ++
           stStoreSArr OFF_C_IND_NP (R "cLE") (R "c1") 9690 ++
           stStoreSArr OFF_C_IND_NP (R "cCoe") (R "c2") 9700)
      ]
  }

def S_LX_POS : Nat := 77700020
def S_LX_MODE : Nat := 77700021
def S_LX_BD : Nat := 77700022
def S_LX_VAL : Nat := 77700023
def S_LX_HASH : Nat := 77700024
def S_LX_ERR : Nat := 77700025
def S_LX_SOFF : Nat := 77700026
def S_LX_SLEN : Nat := 77700027

def S_STR_CAP : Nat := 1048576
def OFF_S_TOK_SOFF : Nat := 665462144
def OFF_S_TOK_SLEN : Nat := 665593216
def OFF_S_STR_BUF : Nat := 665724288
def OFF_S_TOK_COL : Nat := 667000000

def S_INC_CAP : Nat := 32
def S_INC_BCAP : Nat := 8192
def OFF_S_INC_OFF : Nat := 77756000
def OFF_S_INC_LEN : Nat := 77756040
def OFF_S_INC_BUF : Nat := 77756100

def S_IMP_CAP : Nat := 229376
def S_IMP_HT_CAP : Nat := 524288
def S_IMP_HT_MASK : Nat := S_IMP_HT_CAP - 1
def OFF_S_IMP_HASH : Nat := 654000000
def OFF_S_IMP_STATE : Nat := OFF_S_IMP_HASH + S_IMP_CAP
def OFF_S_IMP_HT : Nat := OFF_S_IMP_STATE + S_IMP_CAP

private def kwCheckOp (hReg : Reg) (bs : List Nat) (kind : Nat) (inReg outReg : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) (surfHashBytes bs)
  , .constI64 (Reg.tmp (tid + 1)) kind
  , .cmpi64 (Reg.tmp (tid + 2)) .eq hReg (Reg.tmp tid)
  , .selectI64 outReg (Reg.tmp (tid + 2)) (Reg.tmp (tid + 1)) inReg
  ]

/-- `@tlean_surf_classify(%h) -> i64` -/
def lowerSurfClassify : MLIRFunc :=
  { name := "tlean_surf_classify"
  , params := [(R "h", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "k37"
  , stmts :=
      [ .ops
          ([ .constI64 (R "k0") 1 ] ++
           kwCheckOp (R "h") [117, 110, 105, 118, 101, 114, 115, 101] 10 (R "k0") (R "k1") 10 ++
           kwCheckOp (R "h") [97, 120, 105, 111, 109] 11 (R "k1") (R "k2") 20 ++
           kwCheckOp (R "h") [100, 101, 102] 12 (R "k2") (R "k3") 30 ++
           kwCheckOp (R "h") [116, 104, 101, 111, 114, 101, 109] 13 (R "k3") (R "k4") 40 ++
           kwCheckOp (R "h") [105, 110, 100, 117, 99, 116, 105, 118, 101] 14 (R "k4") (R "k5") 50 ++
           kwCheckOp (R "h") [115, 116, 114, 117, 99, 116, 117, 114, 101] 15 (R "k5") (R "k6") 60 ++
           kwCheckOp (R "h") [119, 104, 101, 114, 101] 16 (R "k6") (R "k7") 70 ++
           kwCheckOp (R "h") [102, 117, 110] 17 (R "k7") (R "k8") 80 ++
           kwCheckOp (R "h") [108, 101, 116] 18 (R "k8") (R "k9") 90 ++
           kwCheckOp (R "h") [102, 111, 114, 97, 108, 108] 19 (R "k9") (R "k10") 100 ++
           kwCheckOp (R "h") [80, 114, 111, 112] 20 (R "k10") (R "k11") 110 ++
           kwCheckOp (R "h") [84, 121, 112, 101] 21 (R "k11") (R "k12") 120 ++
           kwCheckOp (R "h") [83, 111, 114, 116] 22 (R "k12") (R "k13") 130 ++
           kwCheckOp (R "h") [105, 109, 97, 120] 24 (R "k13") (R "k15") 150 ++
           kwCheckOp (R "h") [110, 97, 109, 101, 115, 112, 97, 99, 101] 50 (R "k15") (R "k16") 160 ++
           kwCheckOp (R "h") [101, 110, 100] 51 (R "k16") (R "k17") 170 ++
           kwCheckOp (R "h") [115, 101, 99, 116, 105, 111, 110] 52 (R "k17") (R "k18") 180 ++
           kwCheckOp (R "h") [111, 112, 101, 110] 53 (R "k18") (R "k19") 190 ++
           kwCheckOp (R "h") [112, 114, 105, 118, 97, 116, 101] 54 (R "k19") (R "k20") 200 ++
           kwCheckOp (R "h") [112, 114, 111, 116, 101, 99, 116, 101, 100] 55 (R "k20") (R "k21") 210 ++
           kwCheckOp (R "h") [98, 121] 56 (R "k21") (R "k22") 220 ++
           kwCheckOp (R "h") [105, 102] 57 (R "k22") (R "k23") 230 ++
           kwCheckOp (R "h") [116, 104, 101, 110] 58 (R "k23") (R "k24") 240 ++
           kwCheckOp (R "h") [101, 108, 115, 101] 59 (R "k24") (R "k25") 250 ++
           kwCheckOp (R "h") [105, 109, 112, 111, 114, 116] 60 (R "k25") (R "k26") 260 ++
           kwCheckOp (R "h") [101, 120, 105, 115, 116, 115] 61 (R "k26") (R "k27") 270 ++
           kwCheckOp (R "h") [108, 101, 109, 109, 97] 13 (R "k27") (R "k28") 280 ++
           kwCheckOp (R "h") [97, 98, 98, 114, 101, 118] 12 (R "k28") (R "k29") 290 ++
           kwCheckOp (R "h") [110, 111, 110, 99, 111, 109, 112, 117, 116, 97, 98, 108, 101] 54 (R "k29") (R "k30") 300 ++
           kwCheckOp (R "h") [115, 99, 111, 112, 101, 100] 54 (R "k30") (R "k31") 310 ++
           kwCheckOp (R "h") [108, 111, 99, 97, 108] 54 (R "k31") (R "k32") 320 ++
           kwCheckOp (R "h") [105, 110] 76 (R "k32") (R "k33") 330 ++
           kwCheckOp (R "h") [115, 101, 116, 95, 111, 112, 116, 105, 111, 110] 77 (R "k33") (R "k34") 340 ++
           kwCheckOp (R "h") [99, 108, 97, 115, 115] 78 (R "k34") (R "k35") 350 ++
           kwCheckOp (R "h") [105, 110, 115, 116, 97, 110, 99, 101] 79 (R "k35") (R "k36") 360 ++
           kwCheckOp (R "h") [102, 114, 111, 109] 81 (R "k36") (R "k37") 370)
      ]
  }

/-- `@tlean_surf_push_str_byte(%st, %b) -> i64` -/
def lowerSurfPushStrByte : MLIRFunc :=
  { name := "tlean_surf_push_str_byte"
  , params := [(R "st", .ptr), (R "b", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          (stLoadSurf (R "sl") S_STR_LEN 10 ++
           [ .constI64 (R "cap") S_STR_CAP
           , .cmpi64 (R "ok") .ult (R "sl") (R "cap")
           ])
      , .ifI64 (R "res") (R "ok")
          [ .ops
              (stStoreSArr OFF_S_STR_BUF (R "sl") (R "b") 20 ++
               [ .constI64 (R "c1") 1
               , .addi64 (R "sl1") (R "sl") (R "c1")
               ] ++
               stStoreSurf S_STR_LEN (R "sl1") 30 ++
               [ .constI64 (R "r1") 1 ])
          ]
          (R "r1")
          [ .ops [ .constI64 (R "r0") 0 ] ]
          (R "r0")
      ]
  }

/-- `@tlean_surf_emit_tok(%st, %kind, %val) -> i64` -/
def lowerSurfEmitTok : MLIRFunc :=
  { name := "tlean_surf_emit_tok"
  , params := [(R "st", .ptr), (R "kind", .i64), (R "val", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          (stLoadSurf (R "n") S_NTOKS 10 ++
           [ .constI64 (R "cap") S_TOK_CAP
           , .cmpi64 (R "ok") .ult (R "n") (R "cap")
           ])
      , .ifI64 (R "res") (R "ok")
          [ .ops
              ([ .constI64 (R "c1") 1
               , .cmpi64 (R "is_id_t") .eq (R "kind") (R "c1")
               , .constI64 (R "h_uC") (surfHashBytes [226, 132, 130])
               , .constI64 (R "h_uR") (surfHashBytes [226, 132, 157])
               , .constI64 (R "h_uZ") (surfHashBytes [226, 132, 164])
               , .constI64 (R "h_uQ") (surfHashBytes [226, 132, 154])
               , .constI64 (R "h_uTop") (surfHashBytes [226, 138, 164])
               , .constI64 (R "h_uBot") (surfHashBytes [226, 138, 165])
               , .constI64 (R "h_Cx") (surfHashBytes [67, 111, 109, 112, 108, 101, 120])
               , .constI64 (R "h_Rl") (surfHashBytes [82, 101, 97, 108])
               , .constI64 (R "h_In") (surfHashBytes [73, 110, 116])
               , .constI64 (R "h_Rt") (surfHashBytes [82, 97, 116])
               , .constI64 (R "h_Top") (surfHashBytes [84, 111, 112, 46, 116, 111, 112])
               , .constI64 (R "h_Bot") (surfHashBytes [66, 111, 116, 46, 98, 111, 116])
               , .cmpi64 (R "mC") .eq (R "val") (R "h_uC")
               , .cmpi64 (R "mR") .eq (R "val") (R "h_uR")
               , .cmpi64 (R "mZ") .eq (R "val") (R "h_uZ")
               , .cmpi64 (R "mQ") .eq (R "val") (R "h_uQ")
               , .cmpi64 (R "mTop") .eq (R "val") (R "h_uTop")
               , .cmpi64 (R "mBot") .eq (R "val") (R "h_uBot")
               , .andi1 (R "aC") (R "is_id_t") (R "mC")
               , .andi1 (R "aR") (R "is_id_t") (R "mR")
               , .andi1 (R "aZ") (R "is_id_t") (R "mZ")
               , .andi1 (R "aQ") (R "is_id_t") (R "mQ")
               , .andi1 (R "aTop") (R "is_id_t") (R "mTop")
               , .andi1 (R "aBot") (R "is_id_t") (R "mBot")
               , .selectI64 (R "v1") (R "aC") (R "h_Cx") (R "val")
               , .selectI64 (R "v2") (R "aR") (R "h_Rl") (R "v1")
               , .selectI64 (R "v3") (R "aZ") (R "h_In") (R "v2")
               , .selectI64 (R "v4") (R "aQ") (R "h_Rt") (R "v3")
               , .selectI64 (R "v5") (R "aTop") (R "h_Top") (R "v4")
               , .selectI64 (R "v6") (R "aBot") (R "h_Bot") (R "v5")
               , .constI64 (R "h_uEN") (surfHashBytes [226, 132, 149, 226, 136, 158])
               , .constI64 (R "h_EN") (surfHashBytes [69, 78, 97, 116])
               , .cmpi64 (R "mEN") .eq (R "val") (R "h_uEN")
               , .andi1 (R "aEN") (R "is_id_t") (R "mEN")
               , .selectI64 (R "rval") (R "aEN") (R "h_EN") (R "v6")
               ] ++
               stStoreSArr OFF_S_TOK_KIND (R "n") (R "kind") 20 ++
               stStoreSArr OFF_S_TOK_VAL (R "n") (R "rval") 30 ++
               stLoadSurf (R "lso") S_LX_SOFF 35 ++
               stLoadSurf (R "lsl") S_LX_SLEN 40 ++
               stStoreSArr OFF_S_TOK_SOFF (R "n") (R "lso") 45 ++
               stStoreSArr OFF_S_TOK_SLEN (R "n") (R "lsl") 50 ++
               [ .addi64 (R "n1") (R "n") (R "c1") ] ++
               stStoreSurf S_NTOKS (R "n1") 55 ++
               [ .constI64 (R "r1") 1 ])
          ]
          (R "r1")
          [ .ops
              ([ .constI64 (R "c1b") 1 ] ++
               stStoreSurf S_LX_ERR (R "c1b") 60 ++
               [ .constI64 (R "r0") 0 ])
          ]
          (R "r0")
      ]
  }

/-- Intern an exact prefix and byte pair. Empty strings use id zero. -/
def lowerSurfStringStep : MLIRFunc :=
  { name := "tlean_surf_string_step"
  , params := [(R "st", .ptr), (R "parent", .i64), (R "byte", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "result"
  , stmts :=
      [ .ops
          [ .constI64 (R "z") 0, .constI64 (R "one") 1, .constI64 (R "radix") 256
          , .constI64 (R "cap") STRING_EDGE_CAP, .constI64 (R "mask") (STRING_EDGE_CAP - 1)
          , .constI64 (R "prime") 2654435761
          , .mulI64 (R "hi") (R "parent") (R "radix")
          , .addi64 (R "packed") (R "hi") (R "byte")
          , .addi64 (R "key") (R "packed") (R "one")
          , .mulI64 (R "p") (R "parent") (R "prime")
          , .xori64 (R "mix") (R "p") (R "byte")
          , .mulI64 (R "start") (R "mix") (R "prime") ]
      , .whileStmts "probe" [R "z", R "z"]
          [R "count", R "id"]
          [ .cmpi64 (R "more") .ult (R "count") (R "cap")
          , .cmpi64 (R "missing") .eq (R "id") (R "z")
          , .andi1 (R "go") (R "more") (R "missing") ]
          (R "go") [R "i", R "unused"]
          [ .ops
              ([ .addi64 (R "offset") (R "start") (R "i")
               , .andi64 (R "slot") (R "offset") (R "mask")
               , .addi64 (R "next") (R "i") (R "one")
               , .addi64 (R "index") (R "slot") (R "one") ] ++
               stLoadSArr (R "prior") OFF_STRING_EDGE (R "slot") 10 ++
               [ .cmpi64 (R "free") .eq (R "prior") (R "z")
               , .cmpi64 (R "equal") .eq (R "prior") (R "key")
               , .ori1 (R "accept") (R "free") (R "equal")
               , .selectI64 (R "found") (R "accept") (R "index") (R "z")
               , .selectI64 (R "entry") (R "free") (R "key") (R "prior") ] ++
               stStoreSArr OFF_STRING_EDGE (R "slot") (R "entry") 20) ]
          [R "next", R "found"]
      , .ops [ .cmpi64 (R "ok") .ugt (.proj "probe" 1) (R "z") ]
      , .ifI64 (R "result") (R "ok") [] (.proj "probe" 1)
          [ .ops (stStoreSurf K_ERR (R "one") 30 ++ stStoreSurf S_LX_ERR (R "one") 40) ]
          (R "z") ]
  }


/-- `@tlean_surf_lex(%st, %buf, %len) -> i64` (1=ok, 0=err) -/
def lowerSurfLex : MLIRFunc :=
  { name := "tlean_surf_lex"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "len", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "retv"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "c6") 6
           , .constI64 (R "c9") 9
           , .constI64 (R "c10") 10
           , .constI64 (R "c13") 13
           , .constI64 (R "c19") 19
           , .constI64 (R "c25") 25
           , .constI64 (R "c30") 30
           , .constI64 (R "c31") 31
           , .constI64 (R "c32") 32
           , .constI64 (R "c33") 33
           , .constI64 (R "c34") 34
           , .constI64 (R "c35") 35
           , .constI64 (R "c36") 36
           , .constI64 (R "c37") 37
           , .constI64 (R "c38") 38
           , .constI64 (R "c39") 39
           , .constI64 (R "c40") 40
           , .constI64 (R "c41") 41
           , .constI64 (R "c42") 42
           , .constI64 (R "c43") 43
           , .constI64 (R "c44") 44
           , .constI64 (R "c45") 45
           , .constI64 (R "c46") 46
           , .constI64 (R "c47") 47
           , .constI64 (R "c48") 48
           , .constI64 (R "c49") 49
           , .constI64 (R "c58") 58
           , .constI64 (R "c59") 59
           , .constI64 (R "c61") 61
           , .constI64 (R "c62") 62
           , .constI64 (R "c64") 64
           , .constI64 (R "c91") 91
           , .constI64 (R "c92") 92
           , .constI64 (R "c93") 93
           , .constI64 (R "c94") 94
           , .constI64 (R "c95") 95
           , .constI64 (R "c96") 96
           , .constI64 (R "c99") 99
           , .constI64 (R "c101") 101
           , .constI64 (R "c104") 104
           , .constI64 (R "c107") 107
           , .constI64 (R "c123") 123
           , .constI64 (R "c124") 124
           , .constI64 (R "c125") 125
           , .constI64 (R "c127") 127
           , .constI64 (R "c131") 131
           , .constI64 (R "c5381") 5381
           ] ++
           stLoadSurf (R "tbase") S_TOK_BASE 5 ++
           stStoreSurf S_NTOKS (R "tbase") 10 ++
           stStoreSurf S_LX_POS (R "c0") 20 ++
           stStoreSurf S_LX_MODE (R "c0") 30 ++
           stStoreSurf S_LX_BD (R "c0") 40 ++
           stStoreSurf S_LX_VAL (R "c0") 50 ++
           stStoreSurf S_LX_HASH (R "c0") 60 ++
           stStoreSurf S_LX_ERR (R "c0") 70)
      , .whileStmts "lx" [R "c0"] [R "dummy"]
          (stLoadSurf (R "pos") S_LX_POS 80 ++
           stLoadSurf (R "err") S_LX_ERR 90 ++
           [ .cmpi64 (R "plt") .ult (R "pos") (R "len")
           , .cmpi64 (R "e0") .eq (R "err") (R "c0")
           , .andi1 (R "go") (R "plt") (R "e0")
           ])
          (R "go")
          [R "bdum"]
          [ .ops
              (stLoadSurf (R "bp") S_LX_POS 100 ++
               stLoadSurf (R "bm") S_LX_MODE 110 ++
               stLoadSurf (R "bbd") S_LX_BD 120 ++
               stLoadSurf (R "bv") S_LX_VAL 130 ++
               stLoadSurf (R "bh") S_LX_HASH 140 ++
               stLoadSurf (R "pendingToken") S_NTOKS 8210 ++
               [ .gepI8 (R "p0") (R "buf") (R "bp")
               , .loadI8Ptr (R "b8") (R "p0")
               , .extui8to64 (R "b") (R "b8")
               , .addi64 (R "bp1") (R "bp") (R "c1")
               , .cmpi64 (R "has1") .ult (R "bp1") (R "len")
               , .selectI64 (R "sp1") (R "has1") (R "bp1") (R "c0")
               , .gepI8 (R "p1") (R "buf") (R "sp1")
               , .loadI8Ptr (R "b1_8") (R "p1")
               , .extui8to64 (R "b1_r") (R "b1_8")
               , .selectI64 (R "b1") (R "has1") (R "b1_r") (R "c0")
               , .addi64 (R "bp2") (R "bp") (R "c2")
               , .cmpi64 (R "has2") .ult (R "bp2") (R "len")
               , .selectI64 (R "sp2") (R "has2") (R "bp2") (R "c0")
               , .gepI8 (R "p2") (R "buf") (R "sp2")
               , .loadI8Ptr (R "b2_8") (R "p2")
               , .extui8to64 (R "b2_r") (R "b2_8")
               , .selectI64 (R "b2") (R "has2") (R "b2_r") (R "c0")
               -- Digit: 47 < b < 58
               , .cmpi64 (R "d1") .ugt (R "b") (R "c47")
               , .cmpi64 (R "d2") .ult (R "b") (R "c58")
               , .andi1 (R "is_dig") (R "d1") (R "d2")
               -- IdentStart: (64 < b < 91) || (96 < b < 123) || b == 95 || b > 127
               , .cmpi64 (R "u1") .ugt (R "b") (R "c64")
               , .cmpi64 (R "u2") .ult (R "b") (R "c91")
               , .andi1 (R "is_up") (R "u1") (R "u2")
               , .cmpi64 (R "l1") .ugt (R "b") (R "c96")
               , .cmpi64 (R "l2") .ult (R "b") (R "c123")
               , .andi1 (R "is_lo") (R "l1") (R "l2")
               , .cmpi64 (R "is_us") .eq (R "b") (R "c95")
               , .cmpi64 (R "is_hi") .ugt (R "b") (R "c127")
               , .ori1 (R "a1") (R "is_up") (R "is_lo")
               , .ori1 (R "a2") (R "is_us") (R "is_hi")
               , .ori1 (R "is_ist") (R "a1") (R "a2")
               , .cmpi64 (R "is_ap") .eq (R "b") (R "c39")
               , .ori1 (R "a3") (R "is_ist") (R "is_dig")
               , .constI64 (R "question") 63
               , .cmpi64 (R "isQuestion") .eq (R "b") (R "question")
               , .cmpi64 (R "isBang") .eq (R "b") (R "c33")
               , .cmpi64 (R "nextEq") .eq (R "b1") (R "c61")
               , .selectI64 (R "allowBang") (R "nextEq") (R "c0") (R "c1")
               , .cmpi64 (R "notEq") .eq (R "allowBang") (R "c1")
               , .andi1 (R "bangSuffix") (R "isBang") (R "notEq")
               , .ori1 (R "punct") (R "isQuestion") (R "bangSuffix")
               , .ori1 (R "other") (R "a3") (R "is_ap")
               , .ori1 (R "is_ico") (R "other") (R "punct")
               -- Next char identStart (for dotted ident `False.elim`, `ZMod.χ₄`, `GaloisCohomology₂`)
               , .cmpi64 (R "nu1") .ugt (R "b1") (R "c64")
               , .cmpi64 (R "nu2") .ult (R "b1") (R "c91")
               , .andi1 (R "nis_up") (R "nu1") (R "nu2")
               , .cmpi64 (R "nl1") .ugt (R "b1") (R "c96")
               , .cmpi64 (R "nl2") .ult (R "b1") (R "c123")
               , .andi1 (R "nis_lo") (R "nl1") (R "nl2")
               , .cmpi64 (R "nis_us") .eq (R "b1") (R "c95")
               , .cmpi64 (R "nis_hi0") .ugt (R "b1") (R "c127")
               , .ori1 (R "na1") (R "nis_up") (R "nis_lo")
               , .ori1 (R "na2") (R "na1") (R "nis_us")
               , .ori1 (R "b1_ist_raw") (R "na2") (R "nis_hi0")
               -- Special UTF-8 prefixes
               , .constI64 (R "c226") 226
               , .constI64 (R "c206") 206
               , .constI64 (R "c195") 195
               , .constI64 (R "c194") 194
               , .constI64 (R "c203") 203
               , .constI64 (R "c163") 163
               , .constI64 (R "c187") 187
               , .constI64 (R "c183") 183
               , .constI64 (R "c172") 172
               , .constI64 (R "c159") 159
               , .constI64 (R "c151") 151
               , .constI64 (R "c137") 137
               , .constI64 (R "c136") 136
               , .constI64 (R "c134") 134
               , .constI64 (R "c140") 140
               , .constI64 (R "c130u") 130
               , .constI64 (R "c138u") 138
               , .constI64 (R "c139u") 139
               , .constI64 (R "c145u") 145
               , .constI64 (R "c128u") 128
               , .constI64 (R "c131u") 131
               , .constI64 (R "c144") 144
               , .constI64 (R "c146") 146
               , .constI64 (R "c148") 148
               , .constI64 (R "c160") 160
               , .constI64 (R "c164") 164
               , .constI64 (R "c165") 165
               , .constI64 (R "c166") 166
               , .constI64 (R "c167") 167
               , .constI64 (R "c168") 168
               , .constI64 (R "c169") 169
               , .constI64 (R "c171u") 171
               , .constI64 (R "c150u") 150
               , .cmpi64 (R "b_226") .eq (R "b") (R "c226")
               , .cmpi64 (R "b_206") .eq (R "b") (R "c206")
               , .cmpi64 (R "b_195") .eq (R "b") (R "c195")
               , .cmpi64 (R "b_194") .eq (R "b") (R "c194")
               , .cmpi64 (R "b_203") .eq (R "b") (R "c203")
               , .cmpi64 (R "b1_163") .eq (R "b1") (R "c163")
               , .cmpi64 (R "b1_136") .eq (R "b1") (R "c136")
               , .cmpi64 (R "b1_134") .eq (R "b1") (R "c134")
               , .cmpi64 (R "b1_140") .eq (R "b1") (R "c140")
               , .cmpi64 (R "b1_130u") .eq (R "b1") (R "c130u")
               , .cmpi64 (R "b1_128u") .eq (R "b1") (R "c128u")
               , .cmpi64 (R "b1_137") .eq (R "b1") (R "c137")
               , .cmpi64 (R "b1_159") .eq (R "b1") (R "c159")
               , .cmpi64 (R "b1_172") .eq (R "b1") (R "c172")
               , .cmpi64 (R "b1_183") .eq (R "b1") (R "c183")
               , .cmpi64 (R "b1_151") .eq (R "b1") (R "c151")
               , .cmpi64 (R "b1_187") .eq (R "b1") (R "c187")
               , .cmpi64 (R "b1_226") .eq (R "b1") (R "c226")
               , .cmpi64 (R "b1_206") .eq (R "b1") (R "c206")
               , .cmpi64 (R "b2_134") .eq (R "b2") (R "c134")
               , .cmpi64 (R "b2_136") .eq (R "b2") (R "c136")
               , .cmpi64 (R "b2_137") .eq (R "b2") (R "c137")
               , .cmpi64 (R "b2_140") .eq (R "b2") (R "c140")
               , .cmpi64 (R "b2_138u") .eq (R "b2") (R "c138u")
               , .cmpi64 (R "b2_139u") .eq (R "b2") (R "c139u")
               , .cmpi64 (R "b2_145u") .eq (R "b2") (R "c145u")
               , .cmpi64 (R "b2_159") .eq (R "b2") (R "c159")
               , .cmpi64 (R "b2_187") .eq (R "b2") (R "c187")
               , .cmpi64 (R "b2_128") .eq (R "b2") (R "c128u")
               , .cmpi64 (R "b2_131") .eq (R "b2") (R "c131u")
               , .cmpi64 (R "b2_144") .eq (R "b2") (R "c144")
               , .cmpi64 (R "b2_146") .eq (R "b2") (R "c146")
               , .cmpi64 (R "b2_148") .eq (R "b2") (R "c148")
               , .cmpi64 (R "b2_160") .eq (R "b2") (R "c160")
               , .cmpi64 (R "b2_164") .eq (R "b2") (R "c164")
               , .cmpi64 (R "b2_165") .eq (R "b2") (R "c165")
               , .cmpi64 (R "b2_166") .eq (R "b2") (R "c166")
               , .cmpi64 (R "b2_167") .eq (R "b2") (R "c167")
               , .cmpi64 (R "b2_168") .eq (R "b2") (R "c168")
               , .cmpi64 (R "b2_169") .eq (R "b2") (R "c169")
               , .cmpi64 (R "b2_171u") .eq (R "b2") (R "c171u")
               , .cmpi64 (R "b2_150u") .eq (R "b2") (R "c150u")
               , .andi1 (R "u_fa0") (R "b_226") (R "b1_136")
               , .andi1 (R "u_fa") (R "u_fa0") (R "b2_128")
               , .andi1 (R "u_ex") (R "u_fa0") (R "b2_131")
               , .andi1 (R "u_or") (R "u_fa0") (R "b2_168")
               , .andi1 (R "u_and") (R "u_fa0") (R "b2_167")
               , .andi1 (R "u_ar0") (R "b_226") (R "b1_134")
               , .andi1 (R "u_ar") (R "u_ar0") (R "b2_146")
               , .andi1 (R "u_lar") (R "u_ar0") (R "b2_144")
               , .andi1 (R "u_iff") (R "u_ar0") (R "b2_148")
               , .andi1 (R "u_map") (R "u_ar0") (R "b2_166")
               , .andi1 (R "u_rel0") (R "b_226") (R "b1_137")
               , .andi1 (R "u_ne") (R "u_rel0") (R "b2_160")
               , .andi1 (R "u_le") (R "u_rel0") (R "b2_164")
               , .andi1 (R "u_ge") (R "u_rel0") (R "b2_165")
               , .andi1 (R "u_ang0") (R "b_226") (R "b1_159")
               , .andi1 (R "u_la") (R "u_ang0") (R "b2_168")
               , .andi1 (R "u_ra") (R "u_ang0") (R "b2_169")
               , .andi1 (R "u_not") (R "b_194") (R "b1_172")
               , .andi1 (R "u_cd") (R "b_194") (R "b1_183")
               , .andi1 (R "u_tms") (R "b_195") (R "b1_151")
               , .andi1 (R "u_lam") (R "b_206") (R "b1_187")
               , .andi1 (R "u_sum") (R "u_fa0") (R "b2_145u")
               , .andi1 (R "u_mem") (R "u_fa0") (R "b2_136")
               , .andi1 (R "u_flr0") (R "b_226") (R "b1_140")
               , .andi1 (R "u_lfl") (R "u_flr0") (R "b2_138u")
               , .andi1 (R "u_rfl") (R "u_flr0") (R "b2_139u")
               , .andi1 (R "u_sp0") (R "b_226") (R "b1_130u")
               , .andi1 (R "u_subp") (R "u_sp0") (R "b2_138u")
               , .andi1 (R "u_int") (R "u_fa0") (R "b2_171u")
               , .andi1 (R "u_nrm0") (R "b_226") (R "b1_128u")
               , .andi1 (R "u_nrm") (R "u_nrm0") (R "b2_150u")
               , .andi1 (R "u_nmem") (R "u_fa0") (R "b2_137")
               , .constI64 (R "dvdByte") 163
               , .cmpi64 (R "b2_dvd") .eq (R "b2") (R "dvdByte")
               , .andi1 (R "u_dvd") (R "u_fa0") (R "b2_dvd")
               , .andi1 (R "u_unit") (R "b_203") (R "b1_163")
               , .ori1 (R "u_3g") (R "u_sum") (R "u_mem")
               , .ori1 (R "u_3h") (R "u_lfl") (R "u_rfl")
               , .ori1 (R "u_3gh") (R "u_3g") (R "u_3h")
               , .ori1 (R "u_3new0") (R "u_3gh") (R "u_subp")
               , .ori1 (R "u_3new1") (R "u_3new0") (R "u_int")
               , .ori1 (R "u_3new2") (R "u_3new1") (R "u_nrm")
               , .ori1 (R "u_3new3") (R "u_3new2") (R "u_nmem")
               , .ori1 (R "u_3new") (R "u_3new3") (R "u_dvd")
               , .ori1 (R "u_3a") (R "u_fa") (R "u_ex")
               , .ori1 (R "u_3b") (R "u_or") (R "u_and")
               , .ori1 (R "u_3c") (R "u_ar") (R "u_iff")
               , .ori1 (R "u_3d") (R "u_map") (R "u_ne")
               , .ori1 (R "u_3e") (R "u_le") (R "u_ge")
               , .ori1 (R "u_3f") (R "u_la") (R "u_ra")
               , .ori1 (R "u_3ab") (R "u_3a") (R "u_3b")
               , .ori1 (R "u_3cd") (R "u_3c") (R "u_3d")
               , .ori1 (R "u_3ef") (R "u_3e") (R "u_3f")
               , .ori1 (R "u_3abcd") (R "u_3ab") (R "u_3cd")
               , .ori1 (R "u_len3a") (R "u_3abcd") (R "u_3ef")
               , .ori1 (R "u_len3b") (R "u_len3a") (R "u_lar")
               , .constI64 (R "qSecond") 167, .constI64 (R "qThird") 184
               , .cmpi64 (R "q2") .eq (R "b1") (R "qSecond")
               , .cmpi64 (R "q3") .eq (R "b2") (R "qThird")
               , .andi1 (R "q23") (R "q2") (R "q3")
               , .andi1 (R "isQuot") (R "b_226") (R "q23")
               , .constI64 (R "latByte") 138
               , .constI64 (R "meetByte") 147
               , .constI64 (R "joinByte") 148
               , .cmpi64 (R "latSecond") .eq (R "b1") (R "latByte")
               , .andi1 (R "lattice") (R "b_226") (R "latSecond")
               , .cmpi64 (R "meetEnd") .eq (R "b2") (R "meetByte")
               , .cmpi64 (R "joinEnd") .eq (R "b2") (R "joinByte")
               , .andi1 (R "meet") (R "lattice") (R "meetEnd")
               , .andi1 (R "join") (R "lattice") (R "joinEnd")
               , .ori1 (R "latOp") (R "meet") (R "join")
               , .ori1 (R "latQuot") (R "latOp") (R "isQuot")
               , .constI64 (R "eqSecond") 137, .constI64 (R "eqThird") 131
               , .cmpi64 (R "eq2") .eq (R "b1") (R "eqSecond")
               , .cmpi64 (R "eq3") .eq (R "b2") (R "eqThird")
               , .andi1 (R "eq23") (R "eq2") (R "eq3")
               , .andi1 (R "equiv") (R "b_226") (R "eq23")
               , .ori1 (R "mathOp") (R "latQuot") (R "equiv")
               , .constI64 (R "br2") 129
               , .constI64 (R "brL") 133
               , .constI64 (R "brR") 134
               , .cmpi64 (R "brSep") .eq (R "b1") (R "br2")
               , .andi1 (R "brPrefix") (R "b_226") (R "brSep")
               , .cmpi64 (R "brOpen") .eq (R "b2") (R "brL")
               , .cmpi64 (R "brClose") .eq (R "b2") (R "brR")
               , .andi1 (R "leftBracket") (R "brPrefix") (R "brOpen")
               , .andi1 (R "rightBracket") (R "brPrefix") (R "brClose")
               , .ori1 (R "bracket") (R "leftBracket") (R "rightBracket")
               , .constI64 (R "dotSecond") 128, .constI64 (R "dotThird") 162
               , .cmpi64 (R "dot2") .eq (R "b1") (R "dotSecond")
               , .cmpi64 (R "dot3") .eq (R "b2") (R "dotThird")
               , .andi1 (R "dot23") (R "dot2") (R "dot3")
               , .andi1 (R "scalar") (R "b_226") (R "dot23")
               , .ori1 (R "otherSymbols") (R "mathOp") (R "bracket")
               , .ori1 (R "mathSymbols") (R "otherSymbols") (R "scalar")
               , .ori1 (R "other3") (R "u_len3b") (R "u_3new")
               , .constI64 (R "adL") 174, .constI64 (R "adR") 175
               , .constI64 (R "supPrefix") 129, .constI64 (R "supMinus") 187
               , .constI64 (R "supOne") 185
               , .cmpi64 (R "adLeft") .eq (R "b2") (R "adL")
               , .cmpi64 (R "adRight") .eq (R "b2") (R "adR")
               , .andi1 (R "adOpen") (R "u_ang0") (R "adLeft")
               , .andi1 (R "adClose") (R "u_ang0") (R "adRight")
               , .cmpi64 (R "supSecond") .eq (R "b1") (R "supPrefix")
               , .cmpi64 (R "supThird") .eq (R "b2") (R "supMinus")
               , .andi1 (R "supBoth") (R "supSecond") (R "supThird")
               , .andi1 (R "invMinus") (R "b_226") (R "supBoth")
               , .cmpi64 (R "supEnd") .eq (R "b1") (R "supOne")
               , .andi1 (R "invOne") (R "b_194") (R "supEnd")
               , .ori1 (R "adPair") (R "adOpen") (R "adClose")
               , .ori1 (R "adSymbols") (R "adPair") (R "invMinus")
               , .ori1 (R "base3") (R "other3") (R "mathSymbols")
               , .constI64 (R "turnMid") 138, .constI64 (R "turnEnd") 162
               , .cmpi64 (R "midOk") .eq (R "b1") (R "turnMid")
               , .cmpi64 (R "endOk") .eq (R "b2") (R "turnEnd")
               , .andi1 (R "tailOk") (R "midOk") (R "endOk")
               , .andi1 (R "turnstile") (R "b_226") (R "tailOk")
               , .ori1 (R "otherOps") (R "base3") (R "adSymbols")
               , .constI64 (R "congrByte") 161
               , .cmpi64 (R "congrEnd") .eq (R "b2") (R "congrByte")
               , .andi1 (R "modRel") (R "u_rel0") (R "congrEnd")
               , .ori1 (R "otherRel") (R "otherOps") (R "turnstile")
               , .cmpi64 (R "triSecond") .eq (R "b1") (R "c150u")
               , .cmpi64 (R "triThird") .eq (R "b2") (R "qThird")
               , .andi1 (R "triTail") (R "triSecond") (R "triThird")
               , .andi1 (R "transport") (R "b_226") (R "triTail")
               , .ori1 (R "otherWithMod") (R "otherRel") (R "modRel")
               , .constI64 (R "upLast") 145
               , .cmpi64 (R "upTail") .eq (R "b2") (R "upLast")
               , .andi1 (R "upArrow") (R "u_ar0") (R "upTail")
               , .ori1 (R "withTransport") (R "otherWithMod") (R "transport")
               , .ori1 (R "u_len3") (R "withTransport") (R "upArrow")
               , .ori1 (R "u_2a") (R "u_not") (R "u_cd")
               , .ori1 (R "u_2b") (R "u_tms") (R "u_lam")
               , .ori1 (R "u_2c") (R "u_2b") (R "u_unit")
               , .ori1 (R "base2") (R "u_2a") (R "u_2c")
               , .ori1 (R "u_len2") (R "base2") (R "invOne")
               , .ori1 (R "is_spec_utf8") (R "u_len3") (R "u_len2")
               -- Exclude special UTF-8 operators/lambda right after `.`
               , .ori1 (R "nb2_op0") (R "b2_136") (R "b2_134")
               , .ori1 (R "nb2_op1") (R "b2_137") (R "b2_159")
               , .ori1 (R "nb2_op2") (R "b2_140") (R "nb2_op1")
               , .ori1 (R "nb2_op") (R "nb2_op0") (R "nb2_op2")
               , .andi1 (R "n_b226_op") (R "b1_226") (R "nb2_op")
               , .andi1 (R "n_b206_lam") (R "b1_206") (R "b2_187")
               , .ori1 (R "n_utf_op") (R "n_b226_op") (R "n_b206_lam")
               , .selectI64 (R "n_utf_ok64") (R "n_utf_op") (R "c0") (R "c1")
               , .cmpi64 (R "n_utf_ok") .eq (R "n_utf_ok64") (R "c1")
               , .andi1 (R "b1_ist") (R "b1_ist_raw") (R "n_utf_ok")
               -- Modes
               , .cmpi64 (R "m1") .eq (R "bm") (R "c1")
               , .cmpi64 (R "m2") .eq (R "bm") (R "c2")
               , .cmpi64 (R "m3") .eq (R "bm") (R "c3")
               , .cmpi64 (R "m4") .eq (R "bm") (R "c4")
               , .cmpi64 (R "m5") .eq (R "bm") (R "c5")
               , .constI64 (R "tokLimit") S_TOK_CAP
               , .cmpi64 (R "normal") .eq (R "bm") (R "c0")
               , .cmpi64 (R "tokRoom") .ult (R "pendingToken") (R "tokLimit")
               , .andi1 (R "mark") (R "normal") (R "tokRoom")
               ])
          -- Buffer the column at entry to a token. Whitespace and comment
          -- starts are overwritten before the next token is emitted.
          , .ifI64 (R "marked") (R "mark")
              [ .ops (stStoreSArr OFF_S_TOK_COL (R "pendingToken") (R "bdum") 8220) ]
              (R "c1") [] (R "c0")
          -- Mode 1: line comment
          , .ifI64 (R "rm1") (R "m1")
              [ .ops
                  ([ .cmpi64 (R "is_nl") .eq (R "b") (R "c10")
                   , .selectI64 (R "nm1") (R "is_nl") (R "c0") (R "c1")
                   ] ++
                   stStoreSurf S_LX_POS (R "bp1") 150 ++
                   stStoreSurf S_LX_MODE (R "nm1") 160)
              ]
              (R "c0")
              -- Mode 2: block comment
              [ .ifI64 (R "rm2") (R "m2")
                  [ .ops
                      ([ .cmpi64 (R "is_sl") .eq (R "b") (R "c47")
                       , .cmpi64 (R "is_da") .eq (R "b") (R "c45")
                       , .cmpi64 (R "b1_da") .eq (R "b1") (R "c45")
                       , .cmpi64 (R "b1_sl") .eq (R "b1") (R "c47")
                       , .andi1 (R "bc_in") (R "is_sl") (R "b1_da")
                       , .andi1 (R "bc_out") (R "is_da") (R "b1_sl")
                       , .addi64 (R "bd_p1") (R "bbd") (R "c1")
                       , .subi64 (R "bd_m1") (R "bbd") (R "c1")
                       , .selectI64 (R "nbd1") (R "bc_in") (R "bd_p1") (R "bbd")
                       , .selectI64 (R "nbd") (R "bc_out") (R "bd_m1") (R "nbd1")
                       , .ori1 (R "bc_pair") (R "bc_in") (R "bc_out")
                       , .selectI64 (R "nbp") (R "bc_pair") (R "bp2") (R "bp1")
                       , .cmpi64 (R "bd_z") .eq (R "nbd") (R "c0")
                       , .selectI64 (R "nm2") (R "bd_z") (R "c0") (R "c2")
                       ] ++
                       stStoreSurf S_LX_POS (R "nbp") 170 ++
                       stStoreSurf S_LX_BD (R "nbd") 180 ++
                       stStoreSurf S_LX_MODE (R "nm2") 190)
                  ]
                  (R "c0")
                  -- Mode 3: natLit
                  [ .ifI64 (R "rm3") (R "m3")
                      [ .ifI64 (R "rm3d") (R "is_dig")
                          [ .ops
                              ([ .constI64 (R "c10m") 10
                               , .mulI64 (R "bv10") (R "bv") (R "c10m")
                               , .subi64 (R "dv") (R "b") (R "c48")
                               , .addi64 (R "nbv") (R "bv10") (R "dv")
                               ] ++
                               stStoreSurf S_LX_POS (R "bp1") 200 ++
                               stStoreSurf S_LX_VAL (R "nbv") 210)
                          ]
                          (R "c0")
                          [ .ops
                              ([ .callI64 (R "et3") "tlean_surf_emit_tok" [R "st", R "c2", R "bv"] ] ++
                               stStoreSurf S_LX_MODE (R "c0") 220)
                          ]
                          (R "c0")
                      ]
                      (R "c0")
                      -- Mode 4: ident
                      [ .ifI64 (R "rm4") (R "m4")
                          [ .ops
                              [ .cmpi64 (R "is_dot") .eq (R "b") (R "c46")
                              , .andi1 (R "dot_ext") (R "is_dot") (R "b1_ist")
                              , .ori1 (R "ico_or_dot") (R "is_ico") (R "dot_ext")
                              , .selectI64 (R "not_sp64") (R "is_spec_utf8") (R "c0") (R "c1")
                              , .cmpi64 (R "nsp") .eq (R "not_sp64") (R "c1")
                              , .andi1 (R "ext_id") (R "ico_or_dot") (R "nsp")
                              ]
                          , .ifI64 (R "rm4e") (R "ext_id")
                              [ .ops
                                  ([ .mulI64 (R "h131") (R "bh") (R "c131")
                                   , .addi64 (R "nbh") (R "h131") (R "b")
                                   , .callI64 (R "psb") "tlean_surf_push_str_byte" [R "st", R "b"]
                                   ] ++
                                   stLoadSurf (R "old_sl") S_LX_SLEN 224 ++
                                   [ .addi64 (R "new_sl") (R "old_sl") (R "c1") ] ++
                                   stStoreSurf S_LX_SLEN (R "new_sl") 227 ++
                                   stStoreSurf S_LX_POS (R "bp1") 230 ++
                                   stStoreSurf S_LX_HASH (R "nbh") 240)
                              ]
                              (R "c0")
                              [ .ops
                                  ([ .callI64 (R "ck") "tlean_surf_classify" [R "bh"]
                                   , .callI64 (R "et4") "tlean_surf_emit_tok" [R "st", R "ck", R "bh"]
                                   ] ++
                                   stStoreSurf S_LX_MODE (R "c0") 250)
                              ]
                              (R "c0")
                          ]
                          (R "c0")
                          -- Mode 5: string literal
                          [ .ifI64 (R "rm5") (R "m5")
                              [ .ops
                                  ([ .cmpi64 (R "is_dq") .eq (R "b") (R "c34")
                                   , .cmpi64 (R "is_bs") .eq (R "b") (R "c92")
                                   , .selectI64 (R "np5") (R "is_bs") (R "bp2") (R "bp1")
                                   , .selectI64 (R "nm5") (R "is_dq") (R "c0") (R "c5")
                                   ] ++
                                   stStoreSurf S_LX_POS (R "np5") 260 ++
                                   stStoreSurf S_LX_MODE (R "nm5") 270)
                              , .ifI64 (R "rm5q") (R "is_dq")
                                  [ .ops [ .callI64 (R "et5") "tlean_surf_emit_tok" [R "st", R "c3", R "bv"] ] ]
                                  (R "c0")
                                  [ .ops
                                      ([ .constI64 (R "invalidByte") 256
                                       , .constI64 (R "esc0") 110, .constI64 (R "byte0") 10
                                       , .cmpi64 (R "case0") .eq (R "b1") (R "esc0")
                                       , .selectI64 (R "dec0") (R "case0") (R "byte0") (R "invalidByte")
                                       , .constI64 (R "esc1") 114, .constI64 (R "byte1") 13
                                       , .cmpi64 (R "case1") .eq (R "b1") (R "esc1")
                                       , .selectI64 (R "dec1") (R "case1") (R "byte1") (R "dec0")
                                       , .constI64 (R "esc2") 116, .constI64 (R "byte2") 9
                                       , .cmpi64 (R "case2") .eq (R "b1") (R "esc2")
                                       , .selectI64 (R "dec2") (R "case2") (R "byte2") (R "dec1")
                                       , .constI64 (R "esc3") 92, .constI64 (R "byte3") 92
                                       , .cmpi64 (R "case3") .eq (R "b1") (R "esc3")
                                       , .selectI64 (R "dec3") (R "case3") (R "byte3") (R "dec2")
                                       , .constI64 (R "esc4") 34, .constI64 (R "byte4") 34
                                       , .cmpi64 (R "case4") .eq (R "b1") (R "esc4")
                                       , .selectI64 (R "dec4") (R "case4") (R "byte4") (R "dec3")
                                       , .constI64 (R "esc5") 39, .constI64 (R "byte5") 39
                                       , .cmpi64 (R "case5") .eq (R "b1") (R "esc5")
                                       , .selectI64 (R "dec5") (R "case5") (R "byte5") (R "dec4")
                                       , .selectI64 (R "decoded") (R "is_bs") (R "dec5") (R "b")
                                       , .cmpi64 (R "validByte") .ult (R "decoded") (R "invalidByte")
                                       , .selectI64 (R "safeByte") (R "validByte") (R "decoded") (R "c0")
                                       , .callI64 (R "prefixId") "tlean_surf_string_step" [R "st", R "bv", R "safeByte"] ] ++
                                       stStoreSurf S_LX_VAL (R "prefixId") 7320)
                                  , .ifI64 (R "escapeStatus") (R "validByte") [] (R "c0")
                                      [ .ops (stStoreSurf S_LX_ERR (R "c1") 7330) ] (R "c0") ]
                                  (R "c0")
                              ]
                              (R "c0")
                              -- Mode 0: normal dispatch
                              [ .ops
                                  [ .cmpi64 (R "is_sp") .eq (R "b") (R "c32")
                                  , .cmpi64 (R "is_tb") .eq (R "b") (R "c9")
                                  , .cmpi64 (R "is_nl0") .eq (R "b") (R "c10")
                                  , .cmpi64 (R "is_cr") .eq (R "b") (R "c13")
                                  , .ori1 (R "sp12") (R "is_sp") (R "is_tb")
                                  , .ori1 (R "sp34") (R "is_nl0") (R "is_cr")
                                  , .ori1 (R "is_ws") (R "sp12") (R "sp34")
                                  ]
                              , .ifI64 (R "rm0ws") (R "is_ws")
                                  [ .ops (stStoreSurf S_LX_POS (R "bp1") 280) ]
                                  (R "c0")
                                  [ .ifI64 (R "rm0u") (R "is_spec_utf8")
                                      [ .ops
                                          ([ .constI64 (R "c17u") 17
                                           , .constI64 (R "c61u") 61
                                           , .constI64 (R "c62u") 62
                                           , .constI64 (R "c63u") 63
                                           , .constI64 (R "c64u") 64
                                           , .constI64 (R "c65u") 65
                                           , .constI64 (R "c66u") 66
                                           , .constI64 (R "c72u") 72
                                           , .constI64 (R "c73u") 73
                                           , .constI64 (R "c74u") 74
                                           , .constI64 (R "c80u") 80
                                           , .constI64 (R "c83u") 83
                                           , .constI64 (R "c84u") 84
                                           , .constI64 (R "c85u") 85
                                           , .constI64 (R "c86u") 86
                                           , .constI64 (R "c87u") 87
                                           , .constI64 (R "c88u") 88
                                           , .constI64 (R "c90u") 90
                                           , .constI64 (R "c91u") 91
                                           , .constI64 (R "c92u") 92
                                           , .selectI64 (R "uk1") (R "u_fa") (R "c19") (R "c39") -- 19=forall, 39=arrow
                                           , .selectI64 (R "uk2") (R "u_ex") (R "c61u") (R "uk1")
                                           , .selectI64 (R "uk3") (R "u_or") (R "c43") (R "uk2")
                                           , .selectI64 (R "uk4") (R "u_and") (R "c44") (R "uk3")
                                           , .selectI64 (R "uk5") (R "u_iff") (R "c64u") (R "uk4")
                                           , .selectI64 (R "uk6") (R "u_map") (R "c40") (R "uk5")
                                           , .selectI64 (R "uk7") (R "u_ne") (R "c63u") (R "uk6")
                                           , .selectI64 (R "uk8") (R "u_le") (R "c72u") (R "uk7")
                                           , .selectI64 (R "uk9") (R "u_ge") (R "c73u") (R "uk8")
                                           , .selectI64 (R "uk10") (R "u_la") (R "c65u") (R "uk9")
                                           , .selectI64 (R "uk11") (R "u_ra") (R "c66u") (R "uk10")
                                           , .selectI64 (R "uk12") (R "u_not") (R "c62u") (R "uk11")
                                           , .selectI64 (R "uk13") (R "u_cd") (R "c49") (R "uk12")
                                           , .selectI64 (R "uk14") (R "u_tms") (R "c74u") (R "uk13")
                                           , .selectI64 (R "uk15") (R "u_lam") (R "c17u") (R "uk14")
                                           , .selectI64 (R "uk16") (R "u_lar") (R "c80u") (R "uk15")
                                           , .selectI64 (R "uk17") (R "u_sum") (R "c83u") (R "uk16")
                                           , .selectI64 (R "uk18") (R "u_mem") (R "c84u") (R "uk17")
                                           , .selectI64 (R "uk19") (R "u_lfl") (R "c85u") (R "uk18")
                                           , .selectI64 (R "uk20") (R "u_rfl") (R "c86u") (R "uk19")
                                           , .selectI64 (R "uk21") (R "u_subp") (R "c87u") (R "uk20")
                                           , .selectI64 (R "uk22") (R "u_int") (R "c88u") (R "uk21")
                                           , .selectI64 (R "ukNorm") (R "u_nrm") (R "c90u") (R "uk22")
                                           , .constI64 (R "qKind") 97
                                           , .selectI64 (R "uk23") (R "isQuot") (R "qKind") (R "ukNorm")
                                           , .constI64 (R "meetKind") 98
                                           , .selectI64 (R "lat1") (R "meet") (R "meetKind") (R "uk23")
                                           , .selectI64 (R "latJoin") (R "join") (R "c99") (R "lat1")
                                           , .constI64 (R "equivKind") 100
                                           , .selectI64 (R "equivOrLat") (R "equiv") (R "equivKind") (R "latJoin")
                                           , .constI64 (R "lbKind") 101
                                           , .constI64 (R "rbKind") 102
                                           , .selectI64 (R "withLeft") (R "leftBracket") (R "lbKind") (R "equivOrLat")
                                           , .selectI64 (R "brOrLat") (R "rightBracket") (R "rbKind") (R "withLeft")
                                           , .constI64 (R "scalarKind") 103
                                           , .selectI64 (R "scalarOrBr") (R "scalar") (R "scalarKind") (R "brOrLat")
                                           , .constI64 (R "adOpenKind") 104, .constI64 (R "adCloseKind") 105
                                           , .constI64 (R "invKind") 106, .constI64 (R "oneKind") 107
                                           , .selectI64 (R "adK1") (R "adOpen") (R "adOpenKind") (R "scalarOrBr")
                                           , .selectI64 (R "adK2") (R "adClose") (R "adCloseKind") (R "adK1")
                                           , .selectI64 (R "adK3") (R "invMinus") (R "invKind") (R "adK2")
                                           , .selectI64 (R "lat2") (R "invOne") (R "oneKind") (R "adK3")
                                           , .selectI64 (R "uk24") (R "u_nmem") (R "c91u") (R "lat2")
                                           , .selectI64 (R "uk25") (R "u_unit") (R "c92u") (R "uk24")
                                           , .constI64 (R "dvdKind") 108
                                           , .selectI64 (R "uk26") (R "u_dvd") (R "dvdKind") (R "uk25")
                                           , .constI64 (R "goalToken") 110
                                           , .selectI64 (R "withGoal") (R "turnstile") (R "goalToken") (R "uk26")
                                           , .constI64 (R "modRelTk") 111
                                           , .selectI64 (R "afterMod") (R "modRel") (R "modRelTk") (R "withGoal")
                                           , .constI64 (R "transportTk") 112
                                           , .selectI64 (R "withoutUp") (R "transport") (R "transportTk") (R "afterMod")
                                           , .constI64 (R "upKind") 114
                                           , .selectI64 (R "ukGoal") (R "upArrow") (R "upKind") (R "withoutUp")
                                           , .addi64 (R "bp3") (R "bp") (R "c3")
                                           , .selectI64 (R "uadv2") (R "u_len2") (R "bp2") (R "bp3")
                                           -- The suffixes in ∑' and ∃! belong to the operator.
                                           , .cmpi64 (R "has3") .ult (R "bp3") (R "len")
                                           , .selectI64 (R "sp3") (R "has3") (R "bp3") (R "c0")
                                           , .gepI8 (R "p3u") (R "buf") (R "sp3")
                                           , .loadI8Ptr (R "b3u8") (R "p3u")
                                           , .extui8to64 (R "b3u") (R "b3u8")
                                           , .selectI64 (R "suffix") (R "has3") (R "b3u") (R "c0")
                                           , .cmpi64 (R "prime") .eq (R "suffix") (R "c39")
                                           , .cmpi64 (R "bang") .eq (R "suffix") (R "c33")
                                           , .andi1 (R "tsum") (R "u_sum") (R "prime")
                                           , .andi1 (R "unique") (R "u_ex") (R "bang")
                                           , .ori1 (R "four") (R "tsum") (R "unique")
                                           , .constI64 (R "sumKind") 93
                                           , .constI64 (R "uniqueKind") 94
                                           , .selectI64 (R "suffixKind") (R "tsum") (R "sumKind") (R "uniqueKind")
                                           , .selectI64 (R "finalKind") (R "four") (R "suffixKind") (R "ukGoal")
                                           , .addi64 (R "bp4u") (R "bp3") (R "c1")
                                           , .selectI64 (R "uend") (R "four") (R "bp4u") (R "uadv2")
                                           , .callI64 (R "etu") "tlean_surf_emit_tok" [R "st", R "finalKind", R "c0"]
                                           ] ++
                                           stStoreSurf S_LX_POS (R "uend") 290)
                                      ]
                                      (R "c0")
                                      [ .ifI64 (R "rm0d") (R "is_dig")
                                          [ .ops
                                              ([ .subi64 (R "dv0") (R "b") (R "c48") ] ++
                                               stStoreSurf S_LX_POS (R "bp1") 300 ++
                                               stStoreSurf S_LX_VAL (R "dv0") 310 ++
                                               stStoreSurf S_LX_MODE (R "c3") 320)
                                          ]
                                          (R "c0")
                                          [ .ifI64 (R "rm0i") (R "is_ist")
                                              [ .ops
                                                  ([ .mulI64 (R "h0") (R "c5381") (R "c131")
                                                   , .addi64 (R "nh0") (R "h0") (R "b")
                                                   ] ++
                                                   stLoadSurf (R "sl0") S_STR_LEN 322 ++
                                                   stStoreSurf S_LX_SOFF (R "sl0") 325 ++
                                                   stStoreSurf S_LX_SLEN (R "c1") 328 ++
                                                   [ .callI64 (R "psb0") "tlean_surf_push_str_byte" [R "st", R "b"] ] ++
                                                   stStoreSurf S_LX_POS (R "bp1") 330 ++
                                                   stStoreSurf S_LX_HASH (R "nh0") 340 ++
                                                   stStoreSurf S_LX_MODE (R "c4") 350)
                                              ]
                                              (R "c0")
                                              [ .ops
                                                  -- ASCII punctuation & 2-char operators
                                                  [ .cmpi64 (R "is_q0") .eq (R "b") (R "c34")
                                                  , .cmpi64 (R "is_da0") .eq (R "b") (R "c45")
                                                  , .cmpi64 (R "b1_da0") .eq (R "b1") (R "c45")
                                                  , .cmpi64 (R "b1_gt0") .eq (R "b1") (R "c62")
                                                  , .andi1 (R "is_lc0") (R "is_da0") (R "b1_da0")
                                                  , .andi1 (R "is_ar0") (R "is_da0") (R "b1_gt0")
                                                  , .cmpi64 (R "is_sl0") .eq (R "b") (R "c47")
                                                  , .cmpi64 (R "b1_bs0") .eq (R "b1") (R "c92")
                                                  , .andi1 (R "is_bc0") (R "is_sl0") (R "b1_da0")
                                                  , .andi1 (R "is_an0") (R "is_sl0") (R "b1_bs0")
                                                  , .cmpi64 (R "is_bs0") .eq (R "b") (R "c92")
                                                  , .cmpi64 (R "b1_sl0") .eq (R "b1") (R "c47")
                                                  , .andi1 (R "is_or0") (R "is_bs0") (R "b1_sl0")
                                                  , .cmpi64 (R "is_co0") .eq (R "b") (R "c58")
                                                  , .cmpi64 (R "b1_eq0") .eq (R "b1") (R "c61")
                                                  , .andi1 (R "is_ce0") (R "is_co0") (R "b1_eq0")
                                                  , .cmpi64 (R "is_eq0") .eq (R "b") (R "c61")
                                                  , .andi1 (R "is_fa0") (R "is_eq0") (R "b1_gt0")
                                                  , .cmpi64 (R "is_dt0") .eq (R "b") (R "c46")
                                                  , .cmpi64 (R "b1_lb0") .eq (R "b1") (R "c123")
                                                  , .andi1 (R "is_db0") (R "is_dt0") (R "b1_lb0")
                                                  , .cmpi64 (R "is_ha0") .eq (R "b") (R "c35")
                                                  ]
                                              , .ifI64 (R "rm0q") (R "is_q0")
                                                  [ .ops (stStoreSurf S_LX_POS (R "bp1") 360 ++ stStoreSurf S_LX_MODE (R "c5") 370 ++ stStoreSurf S_LX_VAL (R "c0") 7310) ]
                                                  (R "c0")
                                                  [ .ifI64 (R "rm0lc") (R "is_lc0")
                                                      [ .ops (stStoreSurf S_LX_POS (R "bp2") 380 ++ stStoreSurf S_LX_MODE (R "c1") 390) ]
                                                      (R "c0")
                                                      [ .ifI64 (R "rm0bc") (R "is_bc0")
                                                          [ .ops (stStoreSurf S_LX_POS (R "bp2") 400 ++ stStoreSurf S_LX_BD (R "c1") 410 ++ stStoreSurf S_LX_MODE (R "c2") 420) ]
                                                          (R "c0")
                                                          [ .ifI64 (R "rm0ha") (R "is_ha0")
                                                              [ .ops
                                                                  ([ .callI64 (R "etc") "tlean_surf_emit_tok" [R "st", R "c25", R "c0"]
                                                                   , .addi64 (R "bp6") (R "bp") (R "c6")
                                                                   , .cmpi64 (R "h6ok") .ult (R "bp6") (R "len")
                                                                   , .selectI64 (R "nhp") (R "h6ok") (R "bp6") (R "len")
                                                                   ] ++
                                                                   stStoreSurf S_LX_POS (R "nhp") 430)
                                                              ]
                                                              (R "c0")
                                                              [ .ops
                                                                  -- 3-char (<->) and 2-char tokens: ->, /\, \/, :=, =>, .{, !=, <=, >=
                                                                  [ .constI64 (R "c60") 60
                                                                  , .constI64 (R "c126") 126
                                                                  , .constI64 (R "c63t") 63
                                                                  , .constI64 (R "c67t") 67
                                                                  , .constI64 (R "c68t") 68
                                                                  , .constI64 (R "c69t") 69
                                                                  , .constI64 (R "c70t") 70
                                                                  , .constI64 (R "c71t") 71
                                                                  , .constI64 (R "c72t") 72
                                                                  , .constI64 (R "c73t") 73
                                                                  , .constI64 (R "c75t") 75
                                                                  , .constI64 (R "c80t") 80
                                                                  , .constI64 (R "c95_u") 95
                                                                  , .constI64 (R "c_hole_h") (surfHashBytes [95])
                                                                  , .cmpi64 (R "is_qm0") .eq (R "b") (R "c63t")
                                                                  , .cmpi64 (R "b1_un0") .eq (R "b1") (R "c95_u")
                                                                  , .andi1 (R "is_qhole") (R "is_qm0") (R "b1_un0")
                                                                  , .cmpi64 (R "is_bang") .eq (R "b") (R "c33")
                                                                  , .cmpi64 (R "is_lt0") .eq (R "b") (R "c60")
                                                                  , .cmpi64 (R "is_gt0") .eq (R "b") (R "c62")
                                                                  , .cmpi64 (R "b1_da") .eq (R "b1") (R "c45")
                                                                  , .cmpi64 (R "b2_gt") .eq (R "b2") (R "c62")
                                                                  , .andi1 (R "iff3_a") (R "is_lt0") (R "b1_da")
                                                                  , .andi1 (R "is_iff3") (R "iff3_a") (R "b2_gt")
                                                                  , .andi1 (R "is_ne0") (R "is_bang") (R "b1_eq0")
                                                                  , .andi1 (R "is_le0") (R "is_lt0") (R "b1_eq0")
                                                                  , .andi1 (R "is_ge0") (R "is_gt0") (R "b1_eq0")
                                                                  , .constI64 (R "c46_dd") 46
                                                                  , .constI64 (R "c89t") 89
                                                                  , .cmpi64 (R "b1_dt0") .eq (R "b1") (R "c46_dd")
                                                                  , .andi1 (R "is_dd0") (R "is_dt0") (R "b1_dt0")
                                                                  , .ori1 (R "two1") (R "is_ar0") (R "is_an0")
                                                                  , .ori1 (R "two2") (R "is_or0") (R "is_ce0")
                                                                  , .ori1 (R "two3") (R "is_fa0") (R "is_db0")
                                                                  , .ori1 (R "two4") (R "is_ne0") (R "is_le0")
                                                                  , .ori1 (R "two5") (R "is_ge0") (R "iff3_a")
                                                                  , .ori1 (R "two12") (R "two1") (R "two2")
                                                                  , .ori1 (R "two34") (R "two3") (R "two4")
                                                                  , .ori1 (R "two1234") (R "two12") (R "two34")
                                                                  , .ori1 (R "is_two0") (R "two1234") (R "two5")
                                                                  , .ori1 (R "is_two1") (R "is_two0") (R "is_qhole")
                                                                  , .cmpi64 (R "vecBracket") .eq (R "b1") (R "c91")
                                                                  , .andi1 (R "vectorOpen") (R "is_bang") (R "vecBracket")
                                                                  , .ori1 (R "twoOther") (R "is_two1") (R "is_dd0")
                                                                  , .ori1 (R "is_two") (R "twoOther") (R "vectorOpen")
                                                                  , .selectI64 (R "tk2a") (R "is_ar0") (R "c39") (R "c0")
                                                                  , .selectI64 (R "tk2b") (R "is_an0") (R "c44") (R "tk2a")
                                                                  , .selectI64 (R "tk2c") (R "is_or0") (R "c43") (R "tk2b")
                                                                  , .selectI64 (R "tk2d") (R "is_ce0") (R "c38") (R "tk2c")
                                                                  , .selectI64 (R "tk2e") (R "is_fa0") (R "c40") (R "tk2d")
                                                                  , .selectI64 (R "tk2f") (R "is_db0") (R "c36") (R "tk2e")
                                                                  , .selectI64 (R "tk2g") (R "is_ne0") (R "c63t") (R "tk2f")
                                                                  , .selectI64 (R "tk2h") (R "is_le0") (R "c72t") (R "tk2g")
                                                                  , .selectI64 (R "tk2i0") (R "is_ge0") (R "c73t") (R "tk2h")
                                                                  , .selectI64 (R "tk2i1") (R "iff3_a") (R "c80t") (R "tk2i0")
                                                                  , .selectI64 (R "tk2i") (R "is_qhole") (R "c1") (R "tk2i1")
                                                                  , .selectI64 (R "tk2other") (R "is_dd0") (R "c89t") (R "tk2i")
                                                                  , .constI64 (R "vectorTag") 113
                                                                  , .selectI64 (R "tk2j") (R "vectorOpen") (R "vectorTag") (R "tk2other")
                                                                  -- 1-char tokens
                                                                  , .cmpi64 (R "p_lp") .eq (R "b") (R "c40")
                                                                  , .cmpi64 (R "p_rp") .eq (R "b") (R "c41")
                                                                  , .cmpi64 (R "p_lb") .eq (R "b") (R "c123")
                                                                  , .cmpi64 (R "p_rb") .eq (R "b") (R "c125")
                                                                  , .cmpi64 (R "p_ls") .eq (R "b") (R "c91")
                                                                  , .cmpi64 (R "p_rs") .eq (R "b") (R "c93")
                                                                  , .cmpi64 (R "p_pl") .eq (R "b") (R "c43")
                                                                  , .cmpi64 (R "p_sc") .eq (R "b") (R "c59")
                                                                  , .cmpi64 (R "p_cm") .eq (R "b") (R "c44")
                                                                  , .cmpi64 (R "p_pi") .eq (R "b") (R "c124")
                                                                  , .cmpi64 (R "p_tl") .eq (R "b") (R "c126")
                                                                  , .cmpi64 (R "p_st") .eq (R "b") (R "c42")
                                                                  , .cmpi64 (R "p_at") .eq (R "b") (R "c64")
                                                                  , .cmpi64 (R "p_ca") .eq (R "b") (R "c94")
                                                                  , .constI64 (R "c82t") 82
                                                                  , .selectI64 (R "tk1a") (R "p_lp") (R "c30") (R "c0")
                                                                  , .selectI64 (R "tk1b") (R "p_rp") (R "c31") (R "tk1a")
                                                                  , .selectI64 (R "tk1c") (R "p_lb") (R "c32") (R "tk1b")
                                                                  , .selectI64 (R "tk1d") (R "p_rb") (R "c33") (R "tk1c")
                                                                  , .selectI64 (R "tk1e") (R "p_ls") (R "c34") (R "tk1d")
                                                                  , .selectI64 (R "tk1f") (R "p_rs") (R "c35") (R "tk1e")
                                                                  , .selectI64 (R "tk1g") (R "is_co0") (R "c37") (R "tk1f")
                                                                  , .selectI64 (R "tk1h") (R "is_eq0") (R "c41") (R "tk1g")
                                                                  , .selectI64 (R "tk1i") (R "p_pl") (R "c42") (R "tk1h")
                                                                  , .selectI64 (R "tk1j") (R "p_sc") (R "c45") (R "tk1i")
                                                                  , .selectI64 (R "tk1k") (R "p_cm") (R "c46") (R "tk1j")
                                                                  , .selectI64 (R "tk1l") (R "p_pi") (R "c47") (R "tk1k")
                                                                  , .selectI64 (R "tk1m") (R "is_dt0") (R "c48") (R "tk1l")
                                                                  , .selectI64 (R "tk1n") (R "p_tl") (R "c62") (R "tk1m")
                                                                  , .selectI64 (R "tk1o") (R "is_da0") (R "c67t") (R "tk1n")
                                                                  , .selectI64 (R "tk1p") (R "p_st") (R "c68t") (R "tk1o")
                                                                  , .selectI64 (R "tk1q") (R "is_sl0") (R "c69t") (R "tk1p")
                                                                  , .selectI64 (R "tk1r") (R "is_lt0") (R "c70t") (R "tk1q")
                                                                  , .selectI64 (R "tk1s") (R "is_gt0") (R "c71t") (R "tk1r")
                                                                  , .selectI64 (R "tk1t") (R "p_at") (R "c75t") (R "tk1s")
                                                                  , .selectI64 (R "tk1u") (R "p_ca") (R "c82t") (R "tk1t")
                                                                  -- Preserve quotation splices as a distinct token.
                                                                  , .constI64 (R "dollar") 36
                                                                  , .constI64 (R "splice") 95
                                                                  , .cmpi64 (R "isDollar") .eq (R "b") (R "dollar")
                                                                  , .selectI64 (R "tk1v") (R "isDollar") (R "splice") (R "tk1u")
                                                                  , .constI64 (R "percent") 37
                                                                  , .constI64 (R "modKind") 96
                                                                  , .cmpi64 (R "isPercent") .eq (R "b") (R "percent")
                                                                  , .selectI64 (R "tk1w") (R "isPercent") (R "modKind") (R "tk1v")
                                                                  , .selectI64 (R "tk2or1") (R "is_two") (R "tk2j") (R "tk1w")
                                                                  , .selectI64 (R "tkf") (R "is_iff3") (R "c64") (R "tk2or1")
                                                                  , .addi64 (R "bp3_a") (R "bp") (R "c3")
                                                                  , .selectI64 (R "np2or1") (R "is_two") (R "bp2") (R "bp1")
                                                                  , .selectI64 (R "npf") (R "is_iff3") (R "bp3_a") (R "np2or1")
                                                                  , .cmpi64 (R "tk_ok") .ugt (R "tkf") (R "c0")
                                                                  ]
                                                              , .ifI64 (R "rm0p") (R "tk_ok")
                                                                  [ .ops
                                                                      ([ .selectI64 (R "etp_v") (R "is_qhole") (R "c_hole_h") (R "c0")
                                                                       , .callI64 (R "etp") "tlean_surf_emit_tok" [R "st", R "tkf", R "etp_v"]
                                                                       ] ++
                                                                       stStoreSurf S_LX_POS (R "npf") 440)
                                                                  ]
                                                                  (R "c0")
                                                                  [ .ops (stStoreSurf S_LX_ERR (R "c1") 450) ]
                                                                  (R "c0")
                                                              ]
                                                              (R "c0")
                                                          ]
                                                          (R "c0")
                                                      ]
                                                      (R "c0")
                                                  ]
                                                  (R "c0")
                                              ]
                                              (R "c0")
                                          ]
                                          (R "c0")
                                      ]
                                      (R "c0")
                                  ]
                                  (R "c0")
                              ]
                              (R "c0")
                          ]
                          (R "c0")
                      ]
                      (R "c0")
                  ]
                  (R "c0")
              ]
              (R "c0")
          , .ops
              (stLoadSurf (R "afterByte") S_LX_POS 8230 ++
               [ .constI64 (R "lead") 192
               , .cmpi64 (R "consumed") .ugt (R "afterByte") (R "bp")
               , .cmpi64 (R "continuation") .ult (R "b") (R "lead")
               , .cmpi64 (R "lfCol") .eq (R "b") (R "c10")
               , .cmpi64 (R "crCol") .eq (R "b") (R "c13")
               , .ori1 (R "lineBreak") (R "lfCol") (R "crCol")
               , .subi64 (R "width") (R "afterByte") (R "bp")
               , .selectI64 (R "utfWidth") (R "continuation") (R "c0") (R "c1")
               , .selectI64 (R "stepCol") (R "is_hi") (R "utfWidth") (R "width")
               , .addi64 (R "shiftCol") (R "bdum") (R "stepCol")
               , .selectI64 (R "movedCol") (R "lineBreak") (R "c0") (R "shiftCol")
               , .selectI64 (R "newCol") (R "consumed") (R "movedCol") (R "bdum") ])
          ]
          [R "newCol"]
      -- Flush trailing natLit (mode 3) or ident (mode 4); fail if mode 2 or 5 or err != 0
      , .ops
          (stLoadSurf (R "fm") S_LX_MODE 460 ++
           stLoadSurf (R "fv") S_LX_VAL 470 ++
           stLoadSurf (R "fh") S_LX_HASH 480 ++
           stLoadSurf (R "fe") S_LX_ERR 490 ++
           [ .cmpi64 (R "fm3") .eq (R "fm") (R "c3")
           , .cmpi64 (R "fm4") .eq (R "fm") (R "c4")
           , .cmpi64 (R "fm2") .eq (R "fm") (R "c2")
           , .cmpi64 (R "fm5") .eq (R "fm") (R "c5")
           , .ori1 (R "bad_eof") (R "fm2") (R "fm5")
           , .cmpi64 (R "fe0") .eq (R "fe") (R "c0")
           ])
      , .ifI64 (R "fl3") (R "fm3")
          [ .ops [ .callI64 (R "etf3") "tlean_surf_emit_tok" [R "st", R "c2", R "fv"] ] ]
          (R "c0") [] (R "c0")
      , .ifI64 (R "fl4") (R "fm4")
          [ .ops
              [ .callI64 (R "ckf") "tlean_surf_classify" [R "fh"]
              , .callI64 (R "etf4") "tlean_surf_emit_tok" [R "st", R "ckf", R "fh"]
              ]
          ]
          (R "c0") [] (R "c0")
      , .ops
          (stLoadSurf (R "fe2") S_LX_ERR 500 ++
           [ .cmpi64 (R "fe20") .eq (R "fe2") (R "c0")
           , .andi1 (R "ok1") (R "fe0") (R "fe20")
           , .selectI64 (R "ok_fin") (R "bad_eof") (R "c0") (R "c1")
           , .cmpi64 (R "not_be") .eq (R "ok_fin") (R "c1")
           , .andi1 (R "ok2") (R "ok1") (R "not_be")
           , .selectI64 (R "retv") (R "ok2") (R "c1") (R "c0")
           ])
      ]
  }

/-- `@tlean_surf_peek_kind_at(%st, %off) -> i64` (0 if EOF) -/
def lowerSurfPeekKindAt : MLIRFunc :=
  { name := "tlean_surf_peek_kind_at"
  , params := [(R "st", .ptr), (R "off", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          (stLoadSurf (R "pos") S_POS 10 ++
           stLoadSurf (R "ntok") S_NTOKS 20 ++
           [ .addi64 (R "idx") (R "pos") (R "off")
           , .cmpi64 (R "ok") .ult (R "idx") (R "ntok")
           , .constI64 (R "c0") 0
           , .selectI64 (R "sidx") (R "ok") (R "idx") (R "c0")
           ] ++
           stLoadSArr (R "k") OFF_S_TOK_KIND (R "sidx") 30 ++
           [ .selectI64 (R "res") (R "ok") (R "k") (R "c0") ])
      ]
  }

/-- `@tlean_surf_peek_val_at(%st, %off) -> i64` -/
def lowerSurfPeekValAt : MLIRFunc :=
  { name := "tlean_surf_peek_val_at"
  , params := [(R "st", .ptr), (R "off", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          (stLoadSurf (R "pos") S_POS 10 ++
           stLoadSurf (R "ntok") S_NTOKS 20 ++
           [ .addi64 (R "idx") (R "pos") (R "off")
           , .cmpi64 (R "ok") .ult (R "idx") (R "ntok")
           , .constI64 (R "c0") 0
           , .selectI64 (R "sidx") (R "ok") (R "idx") (R "c0")
           ] ++
           stLoadSArr (R "v") OFF_S_TOK_VAL (R "sidx") 30 ++
           [ .selectI64 (R "raw") (R "ok") (R "v") (R "c0")
           , .constI64 (R "notation") (surfHashBytes [240, 157, 147, 158])
           , .cmpi64 (R "candidate") .eq (R "raw") (R "notation") ])
      , .ifI64 (R "res") (R "candidate")
          [ .ops
              (stLoadSurf (R "count") S_NOPEN 40 ++
               stLoadSArr (R "kind") OFF_S_TOK_KIND (R "sidx") 50 ++
               [ .constI64 (R "one") 1
               , .constI64 (R "scope") (surfHashBytes [78, 117, 109, 98, 101, 114, 70, 105, 101, 108, 100, 46])
               , .constI64 (R "name") (surfHashBytes [78, 117, 109, 98, 101, 114, 70, 105, 101, 108, 100, 46, 82, 105, 110, 103, 79, 102, 73, 110, 116, 101, 103, 101, 114, 115])
               , .cmpi64 (R "id") .eq (R "kind") (R "one") ])
          , .whileI64 "scan" [R "c0", R "raw"] [R "posScope", R "current"]
              [ .cmpi64 (R "more") .ult (R "posScope") (R "count")
              , .andi1 (R "search") (R "id") (R "more") ]
              (R "search") [R "i", R "prior"]
              (stLoadSArr (R "entry") OFF_S_OPEN_DOT_H (R "i") 60 ++
               [ .cmpi64 (R "same") .eq (R "entry") (R "scope")
               , .selectI64 (R "hit") (R "same") (R "name") (R "prior")
               , .addi64 (R "next") (R "i") (R "one") ])
              [R "next", R "hit"]
          ] (.proj "scan" 1) [] (R "raw")
      ]
  }

/-- `@tlean_surf_bump(%st) -> i64` -/
def lowerSurfBump : MLIRFunc :=
  { name := "tlean_surf_bump"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "pos"
  , stmts :=
      [ .ops
          (stLoadSurf (R "pos") S_POS 10 ++
           [ .constI64 (R "c1") 1
           , .addi64 (R "pos1") (R "pos") (R "c1")
           ] ++
           stStoreSurf S_POS (R "pos1") 20)
      ]
  }

/-- `@tlean_surf_expect(%st, %k) -> i64` (1=ok, 0=err) -/
def lowerSurfExpect : MLIRFunc :=
  { name := "tlean_surf_expect"
  , params := [(R "st", .ptr), (R "k", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .callI64 (R "pk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "eq") .eq (R "pk") (R "k")
          ]
      , .ifI64 (R "res") (R "eq")
          [ .ops [ .callI64 (R "b") "tlean_surf_bump" [R "st"] ] ]
          (R "c1")
          [ .ops (stStoreSurf S_ERR (R "c1") 10) ]
          (R "c0")
      ]
  }

/-- `@tlean_surf_push_loc(%st, %h, %ty) -> i64` -/
def lowerSurfPushLoc : MLIRFunc :=
  { name := "tlean_surf_push_loc"
  , params := [(R "st", .ptr), (R "h", .i64), (R "ty", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          (stLoadSurf (R "n") S_NLOC 10 ++
           [ .constI64 (R "cap") S_LOC_CAP
           , .cmpi64 (R "ok") .ult (R "n") (R "cap")
           , .constI64 (R "c1") 1
           , .constI64 (R "c0") 0
           ])
      , .ifI64 (R "res") (R "ok")
          [ .ops
              (stStoreSArr OFF_S_LOC_HASH (R "n") (R "h") 20 ++
               stStoreSArr OFF_S_LOC_TY (R "n") (R "ty") 30 ++
               stStoreSArr OFF_S_LOC_VALUE (R "n") (R "c0") 35 ++
               [ .callI64 (R "sb_ok") "tlean_k_set_binder" [R "st", R "n", R "ty"]
               , .addi64 (R "n1") (R "n") (R "c1") ] ++
               stStoreSurf S_NLOC (R "n1") 50 ++
               stStoreSurf K_CTX_LEN (R "n1") 60)
          ]
          (R "c1")
          [ .ops (stStoreSurf S_ERR (R "c1") 70) ]
          (R "c0")
      ]
  }

/-- `@tlean_surf_pop_locs(%st, %saved) -> i64` -/
def lowerSurfPopLocs : MLIRFunc :=
  { name := "tlean_surf_pop_locs"
  , params := [(R "st", .ptr), (R "saved", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "c1"
  , stmts :=
      [ .ops
          (stStoreSurf S_NLOC (R "saved") 10 ++
           stStoreSurf K_CTX_LEN (R "saved") 20 ++
           [ .constI64 (R "c1") 1 ])
      ]
  }

/-- `@tlean_surf_is_binder(%st) -> i64` (1 if `(ident :` / `(ident ident` / `{ident :` / `{ident ident`) -/
def lowerSurfIsBinder : MLIRFunc :=
  { name := "tlean_surf_is_binder"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c30") 30
          , .constI64 (R "c32") 32
          , .constI64 (R "c34") 34
          , .constI64 (R "c37") 37
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .callI64 (R "k1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
          , .callI64 (R "k2") "tlean_surf_peek_kind_at" [R "st", R "c2"]
          , .cmpi64 (R "p0") .eq (R "k0") (R "c30")
          , .cmpi64 (R "b0") .eq (R "k0") (R "c32")
          , .cmpi64 (R "br0") .eq (R "k0") (R "c34")
          , .ori1 (R "o0") (R "p0") (R "b0")
          , .cmpi64 (R "i1") .eq (R "k1") (R "c1")
          , .cmpi64 (R "c_2") .eq (R "k2") (R "c37")
          , .cmpi64 (R "i2") .eq (R "k2") (R "c1")
          , .ori1 (R "o2") (R "c_2") (R "i2")
          , .andi1 (R "ok1") (R "o0") (R "i1")
          , .andi1 (R "okpb") (R "ok1") (R "o2")
          , .ori1 (R "ok") (R "okpb") (R "br0")
          , .selectI64 (R "res") (R "ok") (R "c1") (R "c0")
          ]
      ]
  }

/-- `@tlean_surf_parse_level_atom(%st) -> i64` (level ID or 9999999) -/
def lowerSurfParseLevelAtom : MLIRFunc :=
  { name := "tlean_surf_parse_level_atom"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "maxLevel") (surfHashBytes [109, 97, 120])
          , .constI64 (R "c24") 24
          , .constI64 (R "c30") 30
          , .constI64 (R "c31") 31
          , .constI64 (R "c42") 42
          , .constI64 (R "nf") 9999999
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .callI64 (R "v0") "tlean_surf_peek_val_at" [R "st", R "c0"]
          , .cmpi64 (R "is_nat") .eq (R "k0") (R "c2")
          , .cmpi64 (R "is_id") .eq (R "k0") (R "c1")
          , .cmpi64 (R "is_lp") .eq (R "k0") (R "c30")
          ]
      , .ifI64 (R "res") (R "is_nat")
          [ .ops [ .callI64 (R "bm") "tlean_surf_bump" [R "st"] ]
          , .whileI64 "lv" [R "v0", R "c0"]
              [R "cnt", R "acc"]
              [ .cmpi64 (R "gt0") .ugt (R "cnt") (R "c0") ]
              (R "gt0")
              [R "bcnt", R "bacc"]
              [ .subi64 (R "bcnt1") (R "bcnt") (R "c1")
              , .callI64 (R "nacc") "tlean_k_alloc_u" [R "st", R "c1", R "bacc", R "c0"]
              ]
              [R "bcnt1", R "nacc"]
          ]
          (.proj "lv" 1)
          [ .ifI64 (R "ri") (R "is_id")
              [ .ops
                  [ .callI64 (R "bm1") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "uid") "tlean_surf_lookup_univ" [R "st", R "v0"]
                  , .cmpi64 (R "uok") .ugt (R "uid") (R "c0")
                  ]
              , .ifI64 (R "ru") (R "uok")
                  [ .ops [ .callI64 (R "pu") "tlean_k_alloc_u" [R "st", R "c4", R "uid", R "c0"] ] ]
                  (R "pu")
                  [ .ops (stStoreSurf S_ERR (R "c1") 10) ]
                  (R "c0")
              ]
              (R "ru")
              [ .ifI64 (R "rlp") (R "is_lp")
                  [ .ops
                      [ .callI64 (R "bm2") "tlean_surf_bump" [R "st"]
                      , .callI64 (R "k1") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                      , .callI64 (R "levelName") "tlean_surf_peek_val_at" [R "st", R "c0"]
                      , .cmpi64 (R "levelId") .eq (R "k1") (R "c1")
                      , .cmpi64 (R "levelMax") .eq (R "levelName") (R "maxLevel")
                      , .andi1 (R "is_mx") (R "levelId") (R "levelMax")
                      , .cmpi64 (R "is_im") .eq (R "k1") (R "c24")
                      , .ori1 (R "is_bi") (R "is_mx") (R "is_im")
                      ]
                  , .ifI64 (R "rlp2") (R "is_bi")
                      [ .ops
                          [ .callI64 (R "bm3") "tlean_surf_bump" [R "st"]
                          , .callI64 (R "la") "tlean_surf_parse_level_atom" [R "st"]
                          , .callI64 (R "lb") "tlean_surf_parse_level_atom" [R "st"]
                          , .callI64 (R "ex") "tlean_surf_expect" [R "st", R "c31"]
                          , .selectI64 (R "utg") (R "is_mx") (R "c2") (R "c3")
                          , .callI64 (R "ulb") "tlean_k_alloc_u" [R "st", R "utg", R "la", R "lb"]
                          ]
                      ]
                      (R "ulb")
                      [ .ops
                          [ .callI64 (R "la2") "tlean_surf_parse_level_atom" [R "st"]
                          , .callI64 (R "k2") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                          , .cmpi64 (R "is_pl") .eq (R "k2") (R "c42")
                          ]
                      , .ifI64 (R "rpl") (R "is_pl")
                          [ .ops
                              [ .callI64 (R "bm4") "tlean_surf_bump" [R "st"]
                              , .callI64 (R "kn") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                              , .callI64 (R "vn") "tlean_surf_peek_val_at" [R "st", R "c0"]
                              , .callI64 (R "exn") "tlean_surf_expect" [R "st", R "c2"]
                              ]
                          , .whileI64 "lva" [R "vn", R "la2"]
                              [R "cnt", R "acc"]
                              [ .cmpi64 (R "gt0") .ugt (R "cnt") (R "c0") ]
                              (R "gt0")
                              [R "bcnt", R "bacc"]
                              [ .subi64 (R "bcnt1") (R "bcnt") (R "c1")
                              , .callI64 (R "nacc") "tlean_k_alloc_u" [R "st", R "c1", R "bacc", R "c0"]
                              ]
                              [R "bcnt1", R "nacc"]
                          , .ops [ .callI64 (R "exrp") "tlean_surf_expect" [R "st", R "c31"] ]
                          ]
                          (.proj "lva" 1)
                          [ .ops [ .callI64 (R "exrp2") "tlean_surf_expect" [R "st", R "c31"] ] ]
                          (R "la2")
                      ]
                      (R "rpl")
                  ]
                  (R "rlp2")
                  [ .ops (stStoreSurf S_ERR (R "c1") 20) ]
                  (R "nf")
              ]
              (R "rlp")
          ]
          (R "ri")
      ]
  }

/-- `@tlean_surf_parse_level(%st) -> i64` -/
def lowerSurfParseLevel : MLIRFunc :=
  { name := "tlean_surf_parse_level"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "maxLevel") (surfHashBytes [109, 97, 120])
          , .constI64 (R "c24") 24
          , .constI64 (R "c42") 42
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .callI64 (R "levelName") "tlean_surf_peek_val_at" [R "st", R "c0"]
          , .cmpi64 (R "levelId") .eq (R "k0") (R "c1")
          , .cmpi64 (R "levelMax") .eq (R "levelName") (R "maxLevel")
          , .andi1 (R "is_mx") (R "levelId") (R "levelMax")
          , .cmpi64 (R "is_im") .eq (R "k0") (R "c24")
          , .ori1 (R "is_bi") (R "is_mx") (R "is_im")
          ]
      , .ifI64 (R "res") (R "is_bi")
          [ .ops
              [ .callI64 (R "bm") "tlean_surf_bump" [R "st"]
              , .callI64 (R "la") "tlean_surf_parse_level_atom" [R "st"]
              , .callI64 (R "lb") "tlean_surf_parse_level_atom" [R "st"]
              , .selectI64 (R "utg") (R "is_mx") (R "c2") (R "c3")
              , .callI64 (R "ulb") "tlean_k_alloc_u" [R "st", R "utg", R "la", R "lb"]
              ]
          ]
          (R "ulb")
          [ .ops
              [ .callI64 (R "la2") "tlean_surf_parse_level_atom" [R "st"]
              , .callI64 (R "k1") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "is_pl") .eq (R "k1") (R "c42")
              ]
          , .ifI64 (R "rpl") (R "is_pl")
              [ .ops
                  [ .callI64 (R "bm2") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "vn") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "exn") "tlean_surf_expect" [R "st", R "c2"]
                  ]
              , .whileI64 "lvp" [R "vn", R "la2"]
                  [R "cnt", R "acc"]
                  [ .cmpi64 (R "gt0") .ugt (R "cnt") (R "c0") ]
                  (R "gt0")
                  [R "bcnt", R "bacc"]
                  [ .subi64 (R "bcnt1") (R "bcnt") (R "c1")
                  , .callI64 (R "nacc") "tlean_k_alloc_u" [R "st", R "c1", R "bacc", R "c0"]
                  ]
                  [R "bcnt1", R "nacc"]
              ]
              (.proj "lvp" 1)
              []
              (R "la2")
          ]
          (R "rpl")
      ]
  }

/-- `@tlean_surf_hash_join(%st, %h_prefix, %soff, %slen) -> i64` -/
def lowerSurfHashJoin : MLIRFunc :=
  { name := "tlean_surf_hash_join"
  , params := [(R "st", .ptr), (R "hp", .i64), (R "soff", .i64), (R "slen", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c46") 46
          , .constI64 (R "c131") 131
          , .mulI64 (R "hd0") (R "hp") (R "c131")
          , .addi64 (R "h0") (R "hd0") (R "c46")
          ]
      , .whileI64 "hj" [R "c0", R "h0"]
          [R "i", R "h"]
          [ .cmpi64 (R "lt") .ult (R "i") (R "slen") ]
          (R "lt")
          [R "bi", R "bh"]
          ([ .addi64 (R "idx") (R "soff") (R "bi") ] ++
           stLoadSArr (R "b") OFF_S_STR_BUF (R "idx") 10 ++
           [ .mulI64 (R "hm") (R "bh") (R "c131")
           , .addi64 (R "nh") (R "hm") (R "b")
           , .addi64 (R "bi1") (R "bi") (R "c1")
           ])
          [R "bi1", R "nh"]
      , .ops [ .addi64 (R "res") (.proj "hj" 1) (R "c0") ]
      ]
  }

/-- `@tlean_surf_hash_join_mk(%h_prefix) -> i64` -/
def lowerSurfHashJoinMk : MLIRFunc :=
  { name := "tlean_surf_hash_join_mk"
  , params := [(R "hp", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "h3"
  , stmts :=
      [ .ops
          [ .constI64 (R "c46") 46
          , .constI64 (R "c107") 107
          , .constI64 (R "c109") 109
          , .constI64 (R "c131") 131
          , .mulI64 (R "m0") (R "hp") (R "c131")
          , .addi64 (R "h0") (R "m0") (R "c46")
          , .mulI64 (R "m1") (R "h0") (R "c131")
          , .addi64 (R "h1") (R "m1") (R "c109")
          , .mulI64 (R "m2") (R "h1") (R "c131")
          , .addi64 (R "h3") (R "m2") (R "c107")
          ]
      ]
  }

/-- `@tlean_surf_imp_lookup(%st, %mh) -> i64` (`0` if not found, else `OFF_S_IMP_STATE[idx]`) -/
def lowerSurfImpLookup : MLIRFunc :=
  { name := "tlean_surf_imp_lookup"
  , params := [(R "st", .ptr), (R "mh", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "il" 1
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "probeCap") S_IMP_HT_CAP
          , .constI64 (R "mask") S_IMP_HT_MASK
          , .andi64 (R "slot0") (R "mh") (R "mask")
          ]
      , .whileI64 "il" [R "slot0", R "c0", R "c0"]
          [R "slot", R "ans", R "cnt"]
          [ .cmpi64 (R "ans0") .eq (R "ans") (R "c0")
          , .cmpi64 (R "clt") .ult (R "cnt") (R "probeCap")
          , .andi1 (R "go") (R "ans0") (R "clt")
          ]
          (R "go")
          [R "bslot", R "bans", R "bcnt"]
          (stLoadSArr (R "ent") OFF_S_IMP_HT (R "bslot") 10 ++
           [ .cmpi64 (R "empty") .eq (R "ent") (R "c0")
           , .subi64 (R "idx") (R "ent") (R "c1")
           , .selectI64 (R "sidx") (R "empty") (R "c0") (R "idx")
           ] ++
           stLoadSArr (R "eh") OFF_S_IMP_HASH (R "sidx") 20 ++
           stLoadSArr (R "est") OFF_S_IMP_STATE (R "sidx") 30 ++
           [ .cmpi64 (R "nempty") .ugt (R "ent") (R "c0")
           , .cmpi64 (R "eq") .eq (R "eh") (R "mh")
           , .andi1 (R "hit") (R "nempty") (R "eq")
           , .selectI64 (R "nans") (R "hit") (R "est") (R "bans")
           , .addi64 (R "bs1") (R "bslot") (R "c1")
           , .andi64 (R "nslot") (R "bs1") (R "mask")
           , .selectI64 (R "ncnt") (R "empty") (R "probeCap") (R "bcnt")
           , .addi64 (R "ncnt1") (R "ncnt") (R "c1")
           ])
          [R "nslot", R "nans", R "ncnt1"]
      ]
  }

/-- `@tlean_surf_imp_insert(%st, %mh, %idx) -> i64` (`1` inserted, `0` full) -/
def lowerSurfImpInsert : MLIRFunc :=
  { name := "tlean_surf_imp_insert"
  , params := [(R "st", .ptr), (R "mh", .i64), (R "idx", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "ii" 1
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "probeCap") S_IMP_HT_CAP
          , .constI64 (R "mask") S_IMP_HT_MASK
          , .andi64 (R "slot0") (R "mh") (R "mask")
          , .addi64 (R "ent_v") (R "idx") (R "c1")
          ]
      , .whileStmts "ii" [R "slot0", R "c0", R "c0"]
          [R "slot", R "done", R "cnt"]
          [ .cmpi64 (R "d0") .eq (R "done") (R "c0")
          , .cmpi64 (R "clt") .ult (R "cnt") (R "probeCap")
          , .andi1 (R "go") (R "d0") (R "clt")
          ]
          (R "go")
          [R "bslot", R "bdone", R "bcnt"]
          [ .ops
              (stLoadSArr (R "ent") OFF_S_IMP_HT (R "bslot") 10 ++
               [ .cmpi64 (R "empty") .eq (R "ent") (R "c0")
               , .addi64 (R "bs1") (R "bslot") (R "c1")
               , .andi64 (R "nslot") (R "bs1") (R "mask")
               , .addi64 (R "bcnt1") (R "bcnt") (R "c1")
               ])
          , .ifI64 (R "ndone") (R "empty")
              [ .ops (stStoreSArr OFF_S_IMP_HT (R "bslot") (R "ent_v") 20) ] (R "c1")
              [] (R "bdone")
          ]
          [R "nslot", R "ndone", R "bcnt1"]
      ]
  }

/-- `@tlean_surf_reg_inst_prio(%st, %icid, %hcid, %ibinfo, %inargs, %inuniv, %iprio) -> i64` (`1` ok, `0` full/OOB) -/
def lowerSurfRegInstPrio : MLIRFunc :=
  { name := "tlean_surf_reg_inst_prio"
  , params := [(R "st", .ptr), (R "icid", .i64), (R "hcid", .i64), (R "ibinfo", .i64), (R "inargs", .i64), (R "inuniv", .i64), (R "iprio", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c32") 32
           , .constI64 (R "c1000_p") 1000
           , .constI64 (R "icap") S_INST_CAP
           , .constI64 (R "ccap") C_CAP
           ] ++
           stLoadSurf (R "ni") S_NINST 10 ++
           [ .cmpi64 (R "ilt") .ult (R "ni") (R "icap")
           , .cmpi64 (R "hclt") .ult (R "hcid") (R "ccap")
           , .andi1 (R "ok") (R "ilt") (R "hclt")
           ])
      , .ifI64 (R "res") (R "ok")
          [ .ops
              [ .cmpi64 (R "na_lt32") .ult (R "inargs") (R "c32")
              , .selectI64 (R "lim") (R "na_lt32") (R "inargs") (R "c32")
              ]
          , .whileI64 "sgw" [R "c0", R "c0"]
              [R "si", R "has_sg"]
              [ .cmpi64 (R "slt") .ult (R "si") (R "lim")
              , .cmpi64 (R "hsg0") .eq (R "has_sg") (R "c0")
              , .andi1 (R "sgo") (R "slt") (R "hsg0")
              ]
              (R "sgo")
              [R "bsi", R "bhsg"]
              [ .shli64 (R "sh2") (R "bsi") (R "c1")
              , .shrui64 (R "bsh") (R "ibinfo") (R "sh2")
              , .andi64 (R "biv") (R "bsh") (R "c3")
              , .cmpi64 (R "is_ins") .eq (R "biv") (R "c2")
              , .selectI64 (R "nhsg") (R "is_ins") (R "c1") (R "bhsg")
              , .addi64 (R "bsi1") (R "bsi") (R "c1")
              ]
              [R "bsi1", R "nhsg"]
          , .ops
              ([ .cmpi64 (R "is_lo") .ult (R "iprio") (R "c1000_p")
               , .selectI64 (R "lo_bit") (R "is_lo") (R "c1") (R "c0")
               , .shli64 (R "hsg_hi") (.proj "sgw" 1) (R "c1")
               , .addi64 (R "hsg_tier") (R "hsg_hi") (R "lo_bit")
               ] ++
               stLoadSArr (R "prev") OFF_S_INST_HEAD_FIRST (R "hcid") 20 ++
               stStoreSArr OFF_S_INST_CID (R "ni") (R "icid") 30 ++
               stStoreSArr OFF_S_INST_HEAD (R "ni") (R "hcid") 40 ++
               stStoreSArr OFF_S_INST_BINFO (R "ni") (R "ibinfo") 50 ++
               stStoreSArr OFF_S_INST_NARGS (R "ni") (R "inargs") 60 ++
               stStoreSArr OFF_S_INST_NUNIV (R "ni") (R "inuniv") 70 ++
               stStoreSArr OFF_S_INST_NEXT (R "ni") (R "prev") 80 ++
               stStoreSArr OFF_S_INST_HAS_SG (R "ni") (R "hsg_tier") 90 ++
               stStoreSArr OFF_S_INST_ARG0 (R "ni") (R "c0") 120 ++
               stStoreSArr OFF_S_INST_ARG_TY (R "ni") (R "c0") 130 ++
               [ .addi64 (R "ni1") (R "ni") (R "c1") ] ++
               stStoreSArr OFF_S_INST_HEAD_FIRST (R "hcid") (R "ni1") 100 ++
               stStoreSurf S_NINST (R "ni1") 110)
          ]
          (R "c1")
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_reg_inst(%st, %icid, %hcid, %ibinfo, %inargs, %inuniv) -> i64` (`1` ok, `0` full/OOB) -/
def lowerSurfRegInst : MLIRFunc :=
  { name := "tlean_surf_reg_inst"
  , params := [(R "st", .ptr), (R "icid", .i64), (R "hcid", .i64), (R "ibinfo", .i64), (R "inargs", .i64), (R "inuniv", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c1000") 1000
          , .callI64 (R "res") "tlean_surf_reg_inst_prio" [R "st", R "icid", R "hcid", R "ibinfo", R "inargs", R "inuniv", R "c1000"]
          ]
      ]
  }

/-- `@tlean_surf_push_open(%st, %h) -> i64` (records `h * 131 + 46` skipping `scoped`/`variable`) -/
def lowerSurfPushOpen : MLIRFunc :=
  { name := "tlean_surf_push_open"
  , params := [(R "st", .ptr), (R "h", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "c1"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c46") 46
           , .constI64 (R "c131") 131
           , .constI64 (R "cap") S_OPEN_CAP
           , .constI64 (R "h_scoped") (surfHashBytes [115, 99, 111, 112, 101, 100])
           , .constI64 (R "h_var") (surfHashBytes [118, 97, 114, 105, 97, 98, 108, 101])
           , .cmpi64 (R "is_sc") .eq (R "h") (R "h_scoped")
           , .cmpi64 (R "is_vr") .eq (R "h") (R "h_var")
           , .ori1 (R "skip") (R "is_sc") (R "is_vr")
           , .selectI64 (R "nskip64") (R "skip") (R "c0") (R "c1")
           , .cmpi64 (R "nskip") .eq (R "nskip64") (R "c1")
           ] ++
           stLoadSurf (R "n") S_NOPEN 10 ++
           [ .cmpi64 (R "lt_cap") .ult (R "n") (R "cap")
           , .andi1 (R "do_push") (R "nskip") (R "lt_cap")
           ])
      , .ifI64 (R "r_p") (R "do_push")
          [ .ops
              ([ .mulI64 (R "h131") (R "h") (R "c131")
               , .addi64 (R "dot_h") (R "h131") (R "c46")
               , .addi64 (R "n1") (R "n") (R "c1")
               ] ++
               stStoreSArr OFF_S_OPEN_DOT_H (R "n") (R "dot_h") 20 ++
               stStoreSurf S_NOPEN (R "n1") 30)
          ]
          (R "c1")
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_lookup_sym_open(%st, %h, %soff, %slen) -> i64` -/
def lowerSurfLookupSymOpen : MLIRFunc :=
  { name := "tlean_surf_lookup_sym_open"
  , params := [(R "st", .ptr), (R "h", .i64), (R "soff", .i64), (R "slen", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c131") 131
           , .constI64 (R "nf") 9999999
           ] ++
           stLoadSurf (R "depth") S_NS_DEPTH 110 ++
           stLoadSurf (R "base") S_NS_BASE 120 ++
           stLoadSurf (R "nop") S_NOPEN 10)
      , .whileStmts "ns" [R "depth", R "nf"]
          [R "level", R "result"]
          [ .cmpi64 (R "more") .ugt (R "level") (R "base")
          , .cmpi64 (R "missing") .eq (R "result") (R "nf")
          , .andi1 (R "search") (R "more") (R "missing")
          ]
          (R "search")
          [R "bl", R "br"]
          [ .ops
              ([ .subi64 (R "parent") (R "bl") (R "c1") ] ++
               stLoadSArr (R "prefix") OFF_S_NS (R "parent") 130 ++
               [ .cmpi64 (R "named") .ugt (R "prefix") (R "c0") ])
          , .ifI64 (R "local") (R "named")
              [ .ops
                  [ .callI64 (R "qual") "tlean_surf_hash_join" [R "st", R "prefix", R "soff", R "slen"]
                  , .callI64 (R "candidate") "tlean_surf_lookup_sym" [R "st", R "qual"]
                  ]
              ] (R "candidate") [] (R "nf")
          ]
          [R "parent", R "local"]
      , .ops [ .cmpi64 (R "foundNS") .ult (.proj "ns" 1) (R "nf") ]
      , .ifI64 (R "si0") (R "foundNS")
          [] (.proj "ns" 1)
          [ .ops [ .callI64 (R "global") "tlean_surf_lookup_sym" [R "st", R "h"] ] ] (R "global")
      , .ops [ .cmpi64 (R "hit0") .ult (R "si0") (R "nf") ]
      , .ifI64 (R "res") (R "hit0")
          []
          (R "si0")
          [ .ops
              [ .cmpi64 (R "has_op") .ugt (R "nop") (R "c0")
              , .cmpi64 (R "has_sl") .ugt (R "slen") (R "c0")
              , .andi1 (R "try_op") (R "has_op") (R "has_sl")
              ]
          , .ifI64 (R "r_op") (R "try_op")
              [ .whileStmts "opw" [R "nop", R "nf"]
                  [R "oi", R "ans"]
                  [ .cmpi64 (R "ogt") .ugt (R "oi") (R "c0")
                  , .cmpi64 (R "onf") .eq (R "ans") (R "nf")
                  , .andi1 (R "ogo") (R "ogt") (R "onf")
                  ]
                  (R "ogo")
                  [R "boi", R "bans"]
                  [ .ops
                      ([ .subi64 (R "boi1") (R "boi") (R "c1") ] ++
                       stLoadSArr (R "dh") OFF_S_OPEN_DOT_H (R "boi1") 20)
                  , .whileI64 "ohw" [R "c0", R "dh"]
                      [R "j", R "acc"]
                      [ .cmpi64 (R "jlt") .ult (R "j") (R "slen") ]
                      (R "jlt")
                      [R "bj", R "bacc"]
                      ([ .addi64 (R "sidx") (R "soff") (R "bj") ] ++
                       stLoadSArr (R "ch") OFF_S_STR_BUF (R "sidx") 30 ++
                       [ .mulI64 (R "a131") (R "bacc") (R "c131")
                       , .addi64 (R "nacc") (R "a131") (R "ch")
                       , .addi64 (R "bj1") (R "bj") (R "c1")
                       ])
                      [R "bj1", R "nacc"]
                  , .ops
                      [ .callI64 (R "cand") "tlean_surf_lookup_sym" [R "st", (.proj "ohw" 1)]
                      , .cmpi64 (R "chit") .ult (R "cand") (R "nf")
                      , .selectI64 (R "nans") (R "chit") (R "cand") (R "bans")
                      ]
                  ]
                  [R "boi1", R "nans"]
              ]
              (.proj "opw" 1)
              []
              (R "nf")
          , .ops [ .cmpi64 (R "rop_miss") .eq (R "r_op") (R "nf") ]
          , .ifI64 (R "r_op2") (R "rop_miss")
              [ .ops [ .constI64 (R "noneWord") (surfHashBytes [110, 111, 110, 101])
                     , .constI64 (R "someWord") (surfHashBytes [115, 111, 109, 101])
                     , .constI64 (R "noneKey") (surfHashBytes [79, 112, 116, 105, 111, 110, 46, 110, 111, 110, 101])
                     , .constI64 (R "someKey") (surfHashBytes [79, 112, 116, 105, 111, 110, 46, 115, 111, 109, 101])
                     , .cmpi64 (R "none") .eq (R "h") (R "noneWord")
                     , .cmpi64 (R "some") .eq (R "h") (R "someWord")
                     , .ori1 (R "optionCtor") (R "none") (R "some")
                     , .selectI64 (R "qualified") (R "none") (R "noneKey") (R "someKey") ]
              , .ifI64 (R "alias") (R "optionCtor")
                  [ .ops [ .callI64 (R "ctor") "tlean_surf_lookup_sym" [R "st", R "qualified"] ] ]
                  (R "ctor")
                  [ .ops [ .callI64 (R "lam_si") "tlean_surf_lookup_scoped_lam" [R "st", R "h"] ] ]
                  (R "lam_si") ]
              (R "alias")
              []
              (R "r_op")
          ]
          (R "r_op2")
      ]
  }

/-- Scoped notation helper inside `tlean_surf_lookup_sym_open`: resolves `Λ` to
    `ArithmeticFunction.vonMangoldt` only when `ArithmeticFunction` is open. -/
def lowerSurfLookupScopedLam : MLIRFunc :=
  { name := "tlean_surf_lookup_scoped_lam"
  , params := [(R "st", .ptr), (R "h", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "nf") 9999999
           , .constI64 (R "h_caplam") (surfHashBytes [206, 155])
           , .constI64 (R "h_af_dot") (surfHashBytes [65, 114, 105, 116, 104, 109, 101, 116, 105, 99, 70, 117, 110, 99, 116, 105, 111, 110, 46])
           , .constI64 (R "h_vm") (surfHashBytes [65, 114, 105, 116, 104, 109, 101, 116, 105, 99, 70, 117, 110, 99, 116, 105, 111, 110, 46, 118, 111, 110, 77, 97, 110, 103, 111, 108, 100, 116])
           , .constI64 (R "h_pi") (surfHashBytes [207, 128])
           , .constI64 (R "h_real_dot") (surfHashBytes [82, 101, 97, 108, 46])
           , .constI64 (R "h_real_pi") (surfHashBytes [82, 101, 97, 108, 46, 112, 105])
           , .constI64 (R "h_vol") (surfHashBytes [118, 111, 108, 117, 109, 101])
           , .constI64 (R "h_mt_dot") (surfHashBytes [77, 101, 97, 115, 117, 114, 101, 84, 104, 101, 111, 114, 121, 46])
           , .constI64 (R "h_mt_vol") (surfHashBytes [77, 101, 97, 115, 117, 114, 101, 84, 104, 101, 111, 114, 121, 46, 77, 101, 97, 115, 117, 114, 101, 83, 112, 97, 99, 101, 46, 118, 111, 108, 117, 109, 101])
           , .constI64 (R "h_nhds_u") (surfHashBytes [240, 157, 147, 157])
           , .constI64 (R "h_topo_dot") (surfHashBytes [84, 111, 112, 111, 108, 111, 103, 121, 46])
           , .constI64 (R "h_nhds") (surfHashBytes [110, 104, 100, 115])
           , .constI64 (R "h_insert") (surfHashBytes [105, 110, 115, 101, 114, 116])
           , .constI64 (R "h_ins_full") (surfHashBytes [73, 110, 115, 101, 114, 116, 46, 105, 110, 115, 101, 114, 116])
           , .cmpi64 (R "is_lam") .eq (R "h") (R "h_caplam")
           , .cmpi64 (R "is_pi") .eq (R "h") (R "h_pi")
           , .cmpi64 (R "is_vol") .eq (R "h") (R "h_vol")
           , .cmpi64 (R "is_nhds") .eq (R "h") (R "h_nhds_u")
           , .cmpi64 (R "is_ins") .eq (R "h") (R "h_insert")
           ] ++
           stLoadSurf (R "nop") S_NOPEN 10)
      , .ifI64 (R "res") (R "is_lam")
          [ .whileI64 "afw" [R "c0", R "c0"]
              [R "i", R "has_af"]
              [ .cmpi64 (R "ilt") .ult (R "i") (R "nop")
              , .cmpi64 (R "h0") .eq (R "has_af") (R "c0")
              , .andi1 (R "go") (R "ilt") (R "h0")
              ]
              (R "go")
              [R "bi", R "bh"]
              (stLoadSArr (R "dh") OFF_S_OPEN_DOT_H (R "bi") 20 ++
               [ .cmpi64 (R "eq_af") .eq (R "dh") (R "h_af_dot")
               , .selectI64 (R "nh") (R "eq_af") (R "c1") (R "bh")
               , .addi64 (R "bi1") (R "bi") (R "c1")
               ])
              [R "bi1", R "nh"]
          , .ops [ .cmpi64 (R "found_af") .eq (.proj "afw" 1) (R "c1") ]
          , .ifI64 (R "r_vm") (R "found_af")
              [ .ops [ .callI64 (R "vm_si") "tlean_surf_lookup_sym" [R "st", R "h_vm"] ] ]
              (R "vm_si")
              []
              (R "nf")
          ]
          (R "r_vm")
          [ .ifI64 (R "r_pi") (R "is_pi")
              [ .whileI64 "rlw" [R "c0", R "c0"]
                  [R "i_p", R "has_rl"]
                  [ .cmpi64 (R "ilt_p") .ult (R "i_p") (R "nop")
                  , .cmpi64 (R "h0_p") .eq (R "has_rl") (R "c0")
                  , .andi1 (R "go_p") (R "ilt_p") (R "h0_p")
                  ]
                  (R "go_p")
                  [R "bi_p", R "bh_p"]
                  (stLoadSArr (R "dh_p") OFF_S_OPEN_DOT_H (R "bi_p") 30 ++
                   [ .cmpi64 (R "eq_rl") .eq (R "dh_p") (R "h_real_dot")
                   , .selectI64 (R "nh_p") (R "eq_rl") (R "c1") (R "bh_p")
                   , .addi64 (R "bi1_p") (R "bi_p") (R "c1")
                   ])
                  [R "bi1_p", R "nh_p"]
              , .ops [ .cmpi64 (R "found_rl") .eq (.proj "rlw" 1) (R "c1") ]
              , .ifI64 (R "r_rpi") (R "found_rl")
                  [ .ops [ .callI64 (R "rpi_si") "tlean_surf_lookup_sym" [R "st", R "h_real_pi"] ] ]
                  (R "rpi_si")
                  []
                  (R "nf")
              ]
              (R "r_rpi")
              [ .ifI64 (R "r_vol") (R "is_vol")
                  [ .whileI64 "mtw" [R "c0", R "c0"]
                      [R "i_m", R "has_mt"]
                      [ .cmpi64 (R "ilt_m") .ult (R "i_m") (R "nop")
                      , .cmpi64 (R "h0_m") .eq (R "has_mt") (R "c0")
                      , .andi1 (R "go_m") (R "ilt_m") (R "h0_m")
                      ]
                      (R "go_m")
                      [R "bi_m", R "bh_m"]
                      (stLoadSArr (R "dh_m") OFF_S_OPEN_DOT_H (R "bi_m") 40 ++
                       [ .cmpi64 (R "eq_mt") .eq (R "dh_m") (R "h_mt_dot")
                       , .selectI64 (R "nh_m") (R "eq_mt") (R "c1") (R "bh_m")
                       , .addi64 (R "bi1_m") (R "bi_m") (R "c1")
                       ])
                      [R "bi1_m", R "nh_m"]
                  , .ops [ .cmpi64 (R "found_mt") .eq (.proj "mtw" 1) (R "c1") ]
                  , .ifI64 (R "r_mtv") (R "found_mt")
                      [ .ops [ .callI64 (R "mtv_si") "tlean_surf_lookup_sym" [R "st", R "h_mt_vol"] ] ]
                      (R "mtv_si")
                      []
                      (R "nf")
                  ]
                  (R "r_mtv")
                  [ .ifI64 (R "r_nhds") (R "is_nhds")
                      [ .whileI64 "tpw" [R "c0", R "c0"]
                          [R "i_t", R "has_tp"]
                          [ .cmpi64 (R "ilt_t") .ult (R "i_t") (R "nop")
                          , .cmpi64 (R "h0_t") .eq (R "has_tp") (R "c0")
                          , .andi1 (R "go_t") (R "ilt_t") (R "h0_t")
                          ]
                          (R "go_t")
                          [R "bi_t", R "bh_t"]
                          (stLoadSArr (R "dh_t") OFF_S_OPEN_DOT_H (R "bi_t") 50 ++
                           [ .cmpi64 (R "eq_tp") .eq (R "dh_t") (R "h_topo_dot")
                           , .selectI64 (R "nh_t") (R "eq_tp") (R "c1") (R "bh_t")
                           , .addi64 (R "bi1_t") (R "bi_t") (R "c1")
                           ])
                          [R "bi1_t", R "nh_t"]
                      , .ops [ .cmpi64 (R "found_tp") .eq (.proj "tpw" 1) (R "c1") ]
                      , .ifI64 (R "r_nht") (R "found_tp")
                          [ .ops [ .callI64 (R "nh_si") "tlean_surf_lookup_sym" [R "st", R "h_nhds"] ] ]
                          (R "nh_si")
                          []
                          (R "nf")
                      ]
                      (R "r_nht")
                      [ .ifI64 (R "r_ins") (R "is_ins")
                          [ .ops [ .callI64 (R "ins_si") "tlean_surf_lookup_sym" [R "st", R "h_ins_full"] ] ]
                          (R "ins_si")
                          [ .ops
                              [ .constI64 (R "minHash") (surfHashBytes [109, 105, 110])
                              , .constI64 (R "maxHash") (surfHashBytes [109, 97, 120])
                              , .constI64 (R "minFull") (surfHashBytes [77, 105, 110, 46, 109, 105, 110])
                              , .constI64 (R "maxFull") (surfHashBytes [77, 97, 120, 46, 109, 97, 120])
                              , .cmpi64 (R "isMin") .eq (R "h") (R "minHash")
                              , .cmpi64 (R "isMax") .eq (R "h") (R "maxHash")
                              , .ori1 (R "isOrder") (R "isMin") (R "isMax")
                              , .selectI64 (R "orderHash") (R "isMin") (R "minFull") (R "maxFull") ]
                          , .ifI64 (R "orderSym") (R "isOrder")
                              [ .ops [ .callI64 (R "orderId") "tlean_surf_lookup_sym" [R "st", R "orderHash"] ] ]
                              (R "orderId") [] (R "nf")
                          ]
                          (R "orderSym")
                      ]
                      (R "r_ins")
                  ]
                  (R "r_nhds")
              ]
              (R "r_vol")
          ]
          (R "r_pi")
      ]
  }

def surfaceLexFuncs : List MLIRFunc :=
  [ lowerSurfRegSym
  , lowerSurfRegInstPrio
  , lowerSurfRegInst
  , lowerSurfLookupSym
  , lowerSurfPushOpen
  , lowerSurfLookupScopedLam
  , lowerSurfLookupSymOpen
  , lowerSurfImpLookup
  , lowerSurfImpInsert
  , lowerSurfLookupLoc
  , lowerSurfLookupUniv
  , lowerKInitPrelude
  , lowerSurfClassify
  , lowerSurfPushStrByte
  , lowerSurfEmitTok
  , lowerSurfStringStep, lowerSurfLex
  , lowerSurfPeekKindAt
  , lowerSurfPeekValAt
  , lowerSurfBump
  , lowerSurfExpect
  , lowerSurfPushLoc
  , lowerSurfPopLocs
  , lowerSurfIsBinder
  , lowerSurfParseLevelAtom
  , lowerSurfParseLevel
  , lowerSurfHashJoin
  , lowerSurfHashJoinMk
  ]

end Titanium.Codegen
