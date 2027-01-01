import Titanium.Codegen.KernelLower
import Titanium.Frontend.NDJson
import Titanium.Kernel.Reduce

namespace Titanium.Codegen
open Titanium.Frontend
open Titanium.Kernel

private abbrev R := Reg.named

/-- Six scratch columns followed by exact run keys and their parents.
    This suffix is allocated only by the streaming export entry point. -/
def MAG_A : Nat := K_HEAP_WORDS
def MAG_B : Nat := MAG_A + (limbLimit + 1)
def MAG_C : Nat := MAG_B + (limbLimit + 1)
def MAG_D : Nat := MAG_C + (limbLimit + 1)
def MAG_P : Nat := MAG_D + (limbLimit + 1)
def MAG_N : Nat := MAG_P + (limbLimit + 1)
def OFF_MAG_KEY : Nat := MAG_N + (limbLimit + 1)
def OFF_MAG_PARENT : Nat := OFF_MAG_KEY + limbRunSlots
def EXPORT_HEAP_WORDS : Nat := OFF_MAG_PARENT + limbRunSlots

/-- The core export arrays retain their original address limits.
    The packed arena appends an allocation count, an index of starting
    offsets and the immutable payload. All addresses use i64. -/
def MAG_PACK_USED : Nat := EXPORT_HEAP_WORDS
def OFF_MAG_PACK_INDEX : Nat := MAG_PACK_USED + 1
def OFF_MAG_PACK_DATA : Nat := OFF_MAG_PACK_INDEX + magIndexSlots
def PACKED_HEAP_WORDS : Nat := OFF_STREAM_WH + WH_STREAM_CAP * resultWords

def K_TRACE_REJECT : Nat := 83600078
def K_TRACE_BUF : Nat := 83600100

def EXP_U_CAP : Nat := 524288
def EXP_CAP : Nat := 134217728
def EXP_TOK_CAP : Nat := 4096

/-- Legacy declaration and weak head budget. -/
def exportExprFuel : Nat := 512
def OFF_EXP_U_MAP : Nat := 77700000
def OFF_EXP_U_DEF : Nat := 78224288
/-- One word per external index. A zero word denotes an empty slot. -/
def OFF_EXP_E_MAP : Nat := 360000000
def OFF_EXP_TOK : Nat := 82942880

private def stLoadArrE (dst : Reg) (baseOff : Nat) (idx : Reg) (tid : Nat) : List MLIROp :=
  if baseOff == OFF_E_TAG then
    let m := 8000000 + tid * 16
    [ .constI64 (.tmp m) OFF_E_AOS
    , .constI64 (.tmp (m + 1)) 2
    , .shli64 (.tmp (m + 2)) idx (.tmp (m + 1))
    , .addi64 (.tmp (m + 3)) (.tmp m) (.tmp (m + 2))
    , .gepI64 (.tmp (m + 4)) (R "st") (.tmp (m + 3))
    , .loadI64Ptr (.tmp (m + 5)) (.tmp (m + 4))
    , .constI64 (.tmp (m + 6)) E_TAG_MASK
    , .andi64 dst (.tmp (m + 5)) (.tmp (m + 6))
    ]
  else if baseOff == OFF_E_A then
    let m := 8000000 + tid * 16
    [ .constI64 (.tmp m) OFF_E_AOS
    , .constI64 (.tmp (m + 1)) 2
    , .shli64 (.tmp (m + 2)) idx (.tmp (m + 1))
    , .addi64 (.tmp (m + 3)) (.tmp m) (.tmp (m + 2))
    , .constI64 (.tmp (m + 6)) 1
    , .addi64 (.tmp (m + 7)) (.tmp (m + 3)) (.tmp (m + 6))
    , .gepI64 (.tmp (m + 4)) (R "st") (.tmp (m + 7))
    , .loadI64Ptr dst (.tmp (m + 4))
    ]
  else
    [ .constI64 (.tmp tid) baseOff
    , .addi64 (.tmp (tid + 1)) (.tmp tid) idx
    , .gepI64 (.tmp (tid + 2)) (R "st") (.tmp (tid + 1))
    , .loadI64Ptr dst (.tmp (tid + 2))
    ]

private def stStoreArrE (baseOff : Nat) (idx val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (.tmp tid) baseOff
  , .addi64 (.tmp (tid + 1)) (.tmp tid) idx
  , .gepI64 (.tmp (tid + 2)) (R "st") (.tmp (tid + 1))
  , .storeI64Ptr val (.tmp (tid + 2))
  ]

private def stLoadConstE (dst : Reg) (off : Nat) (tid : Nat) : List MLIROp :=
  [ .constI64 (.tmp tid) off
  , .gepI64 (.tmp (tid + 1)) (R "st") (.tmp tid)
  , .loadI64Ptr dst (.tmp (tid + 1))
  ]

private def stStoreConstE (off : Nat) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (.tmp tid) off
  , .gepI64 (.tmp (tid + 1)) (R "st") (.tmp tid)
  , .storeI64Ptr val (.tmp (tid + 1))
  ]

/-- Process one complete `lean4export` line against the heap kernel `%st`. Returns `1` on error, `0` on ok. -/
def lowerExportFullLine : MLIRFunc :=
  { name := "tlean_exp_process_line"
    params :=
      [ (R "st", .ptr), (R "line_tag", .i64), (R "ntok", .i64)
      , (R "past_l0", .i64), (R "seen_dot", .i64), (R "tag_pos", .i64)
      , (R "ns_word", .i64)
      ]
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
           , .constI64 (R "c7") 7
           , .constI64 (R "c9") 9
           , .constI64 (R "declFuel") exportExprFuel
           , .constI64 (R "ecap") EXP_CAP
           , .constI64 (R "ucap") EXP_U_CAP
           , .constI64 (R "ccap") C_CAP
           , .cmpi64 (R "nt0") .eq (R "ntok") (R "c0")
           , .cmpi64 (R "nt1") .eq (R "ntok") (R "c1")
           , .cmpi64 (R "nt2") .eq (R "ntok") (R "c2")
           , .cmpi64 (R "nt3") .eq (R "ntok") (R "c3")
           , .cmpi64 (R "nt4") .eq (R "ntok") (R "c4")
           , .cmpi64 (R "nt5") .eq (R "ntok") (R "c5")
           , .cmpi64 (R "nt_ge2") .ugt (R "ntok") (R "c1")
           , .cmpi64 (R "nt_ge3") .ugt (R "ntok") (R "c2")
           , .cmpi64 (R "nt_ge4") .ugt (R "ntok") (R "c3")
           , .cmpi64 (R "lt0") .eq (R "line_tag") (R "c0")
           , .cmpi64 (R "is_l0") .eq (R "past_l0") (R "c0")
           , .cmpi64 (R "sd1") .eq (R "seen_dot") (R "c1")
           , .andi1 (R "ver1") (R "lt0") (R "is_l0")
           , .andi1 (R "ver2") (R "ver1") (R "sd1")
           , .andi1 (R "ver_ok") (R "ver2") (R "nt1")
           , .cmpi64 (R "tp0") .eq (R "tag_pos") (R "c0")
           , .cmpi64 (R "tp1") .eq (R "tag_pos") (R "c1")
           ] ++
           lowerInferenceDepth (R "declFuel") ++
           -- Load tok[0..4]
           stLoadArrE (R "t0") OFF_EXP_TOK (R "c0") 10 ++
           stLoadArrE (R "t1") OFF_EXP_TOK (R "c1") 20 ++
           stLoadArrE (R "t2") OFF_EXP_TOK (R "c2") 30 ++
           stLoadArrE (R "t3") OFF_EXP_TOK (R "c3") 40 ++
           stLoadArrE (R "t4") OFF_EXP_TOK (R "c4") 50 ++
           [ .selectI64 (R "rt0") (R "nt_ge2") (R "t0") (R "t0")
           , .cmpi64 (R "t0_ult") .ult (R "t0") (R "ucap")
           , .cmpi64 (R "t1_ult") .ult (R "t1") (R "ucap")
           , .cmpi64 (R "t2_ult") .ult (R "t2") (R "ucap")
           , .cmpi64 (R "t0_lt") .ult (R "t0") (R "ecap")
           , .cmpi64 (R "t1_lt") .ult (R "t1") (R "ecap")
           , .cmpi64 (R "t2_lt") .ult (R "t2") (R "ecap")
           , .cmpi64 (R "t3_lt") .ult (R "t3") (R "ecap")
           , .cmpi64 (R "t4_lt") .ult (R "t4") (R "ecap")
           , .constI64 (R "sourceLimit") ndSourceBound
          , .selectI64 (R "nameLimit") (R "inStream") (R "sourceLimit") (R "ccap")
          , .cmpi64 (R "t0_nlt") .ult (R "t0") (R "nameLimit")
          , .cmpi64 (R "t0_clt") .ult (R "t0") (R "ccap")
           , .cmpi64 (R "t1_clt") .ult (R "t1") (R "ccap")
           , .cmpi64 (R "t0_pos") .ugt (R "t0") (R "c0")
           -- Line tag constants
           , .constI64 (R "kNS") 467
           , .constI64 (R "kNI") 457
           , .constI64 (R "kUP") 688
           , .constI64 (R "kUS") 691
           , .constI64 (R "kUM") 685
           , .constI64 (R "kUIM") 21805
           , .constI64 (R "kES") 179
           , .constI64 (R "kEC") 163
           , .constI64 (R "kEA") 161
           , .constI64 (R "kEL") 172
           , .constI64 (R "kEP") 176
           , .constI64 (R "kEV") 182
           , .constI64 (R "kEZ") 186
           , .constI64 (R "kEJ") 170
           , .constI64 (R "kEN") 174
           , .constI64 (R "kAX") 56
           , .constI64 (R "kDEF") 4262
           , .constI64 (R "kIND") 9668
           , .constI64 (R "kREC") 18595
           , .constI64 (R "kQUOT") 579060
           , .cmpi64 (R "is_ns") .eq (R "line_tag") (R "kNS")
           , .cmpi64 (R "is_ni") .eq (R "line_tag") (R "kNI")
           , .cmpi64 (R "is_up") .eq (R "line_tag") (R "kUP")
           , .cmpi64 (R "is_us") .eq (R "line_tag") (R "kUS")
           , .cmpi64 (R "is_um") .eq (R "line_tag") (R "kUM")
           , .cmpi64 (R "is_uim") .eq (R "line_tag") (R "kUIM")
           , .cmpi64 (R "is_es") .eq (R "line_tag") (R "kES")
           , .cmpi64 (R "is_ec") .eq (R "line_tag") (R "kEC")
           , .cmpi64 (R "is_ea") .eq (R "line_tag") (R "kEA")
           , .cmpi64 (R "is_el") .eq (R "line_tag") (R "kEL")
           , .cmpi64 (R "is_ep") .eq (R "line_tag") (R "kEP")
           , .cmpi64 (R "is_ev") .eq (R "line_tag") (R "kEV")
           , .cmpi64 (R "is_ez") .eq (R "line_tag") (R "kEZ")
           , .cmpi64 (R "is_ej") .eq (R "line_tag") (R "kEJ")
           , .cmpi64 (R "is_en") .eq (R "line_tag") (R "kEN")
           , .cmpi64 (R "is_ax") .eq (R "line_tag") (R "kAX")
           , .cmpi64 (R "is_def") .eq (R "line_tag") (R "kDEF")
           , .cmpi64 (R "is_ind") .eq (R "line_tag") (R "kIND")
           , .cmpi64 (R "is_rec") .eq (R "line_tag") (R "kREC")
           , .cmpi64 (R "is_quot") .eq (R "line_tag") (R "kQUOT")
           ])
      , .ifI64 (R "res") (R "ver_ok")
          []
          (R "c0")
          [ .ifI64 (R "r_ns") (R "is_ns")
              [ .ops
                  ([ .andi1 (R "ns1") (R "nt_ge2") (R "t0_nlt")
                   , .andi1 (R "ns_ok") (R "ns1") (R "tp1")
                   , .constI64 (R "wNat") 5136756
                   , .cmpi64 (R "is_nat_w") .eq (R "ns_word") (R "wNat")
                   , .cmpi64 (R "t1_z") .eq (R "t1") (R "c0")
                   , .andi1 (R "set_nat1") (R "ns_ok") (R "is_nat_w")
                   , .andi1 (R "set_nat") (R "set_nat1") (R "t1_z")
                   ] ++
                   stLoadConstE (R "cur_nat") K_NAT_CID 60 ++
                   [ .selectI64 (R "nxt_nat") (R "set_nat") (R "t0") (R "cur_nat") ] ++
                   stStoreConstE K_NAT_CID (R "nxt_nat") 70 ++
                   [ .selectI64 (R "ns_err") (R "ns_ok") (R "c0") (R "c1") ])
              ]
              (R "ns_err")
              [ .ifI64 (R "r_ni") (R "is_ni")
                  [ .ops
                      [ .andi1 (R "ni1") (R "nt3") (R "t0_nlt")
                      , .andi1 (R "ni_ok") (R "ni1") (R "tp1")
                      , .selectI64 (R "ni_err") (R "ni_ok") (R "c0") (R "c1")
                      ]
                  ]
                  (R "ni_err")
                  [ .ifI64 (R "r_qt") (R "is_quot")
                      [ .ops
                          [ .andi1 (R "qt1") (R "nt0") (R "tp0") ]
                      , .ifI64 (R "r_qt2") (R "qt1")
                          [ .ops
                              [ .callI64 (R "qok") "tlean_k_init_quot" [R "st"]
                              , .cmpi64 (R "q1") .eq (R "qok") (R "c1")
                              , .selectI64 (R "qt_err") (R "q1") (R "c0") (R "c1")
                              ]
                          ]
                          (R "qt_err")
                          []
                          (R "c1")
                      ]
                      (R "r_qt2")
                      [ .ops
                          ([ .selectI64 (R "ust0") (R "t0_ult") (R "t0") (R "c0")
                           , .selectI64 (R "ust1") (R "t1_ult") (R "t1") (R "c0")
                           , .selectI64 (R "ust2") (R "t2_ult") (R "t2") (R "c0")
                           , .selectI64 (R "st0") (R "t0_lt") (R "t0") (R "c0")
                           , .selectI64 (R "st1") (R "t1_lt") (R "t1") (R "c0")
                           , .selectI64 (R "st2") (R "t2_lt") (R "t2") (R "c0")
                           , .selectI64 (R "st3") (R "t3_lt") (R "t3") (R "c0")
                           , .selectI64 (R "st4") (R "t4_lt") (R "t4") (R "c0")
                           ] ++
                           stLoadArrE (R "u0d") OFF_EXP_U_DEF (R "ust0") 80 ++
                           stLoadArrE (R "u1d") OFF_EXP_U_DEF (R "ust1") 90 ++
                           stLoadArrE (R "u2d") OFF_EXP_U_DEF (R "ust2") 100 ++
                           stLoadArrE (R "u1k") OFF_EXP_U_MAP (R "ust1") 110 ++
                           stLoadArrE (R "u2k") OFF_EXP_U_MAP (R "ust2") 120 ++
                           stLoadArrE (R "e0d") OFF_EXP_E_MAP (R "st0") 130 ++
                           stLoadArrE (R "e1k") OFF_EXP_E_MAP (R "st1") 180 ++
                           stLoadArrE (R "e2k") OFF_EXP_E_MAP (R "st2") 190 ++
                           stLoadArrE (R "e3k") OFF_EXP_E_MAP (R "st3") 200 ++
                           stLoadArrE (R "e4k") OFF_EXP_E_MAP (R "st4") 210 ++
                           [ .cmpi64 (R "u0d0") .eq (R "u0d") (R "c0")
                           , .cmpi64 (R "u1d1") .eq (R "u1d") (R "c1")
                           , .cmpi64 (R "u2d1") .eq (R "u2d") (R "c1")
                           , .cmpi64 (R "e0d0") .eq (R "e0d") (R "c0")
                           , .cmpi64 (R "e1d1") .ugt (R "e1k") (R "c0")
                           , .cmpi64 (R "e2d1") .ugt (R "e2k") (R "c0")
                           , .cmpi64 (R "e3d1") .ugt (R "e3k") (R "c0")
                           , .cmpi64 (R "e4d1") .ugt (R "e4k") (R "c0")
                           , .ori1 (R "is_ubin") (R "is_um") (R "is_uim")
                           , .ori1 (R "is_uop") (R "is_up") (R "is_us")
                           , .ori1 (R "is_uany") (R "is_uop") (R "is_ubin")
                           ])
                      , .ifI64 (R "r_u") (R "is_uany")
                          [ .ops
                              [ .andi1 (R "up1") (R "nt2") (R "t0_ult")
                              , .andi1 (R "up2") (R "t0_pos") (R "u0d0")
                              , .andi1 (R "up3") (R "up1") (R "up2")
                              , .andi1 (R "up_ok") (R "up3") (R "tp1")
                              , .andi1 (R "us1") (R "up_ok") (R "t1_ult")
                              , .andi1 (R "us_ok") (R "us1") (R "u1d1")
                              , .andi1 (R "ub1") (R "nt3") (R "t0_ult")
                              , .andi1 (R "ub2") (R "t0_pos") (R "u0d0")
                              , .andi1 (R "ub3") (R "t1_ult") (R "u1d1")
                              , .andi1 (R "ub4") (R "t2_ult") (R "u2d1")
                              , .andi1 (R "ub12") (R "ub1") (R "ub2")
                              , .andi1 (R "ub34") (R "ub3") (R "ub4")
                              , .andi1 (R "ub14") (R "ub12") (R "ub34")
                              , .andi1 (R "ub_ok") (R "ub14") (R "tp1")
                              , .andi1 (R "ok_up") (R "is_up") (R "up_ok")
                              , .andi1 (R "ok_us") (R "is_us") (R "us_ok")
                              , .andi1 (R "ok_ub") (R "is_ubin") (R "ub_ok")
                              , .ori1 (R "ok_u12") (R "ok_up") (R "ok_us")
                              , .ori1 (R "ok_u") (R "ok_u12") (R "ok_ub")
                              ]
                          , .ifI64 (R "r_u2") (R "ok_u")
                              [ .ops
                                  ([ .selectI64 (R "utg") (R "is_up") (R "c4") (R "c1")
                                   , .selectI64 (R "utg2") (R "is_um") (R "c2") (R "utg")
                                   , .selectI64 (R "utg3") (R "is_uim") (R "c3") (R "utg2")
                                   , .selectI64 (R "ua_w") (R "is_up") (R "t1") (R "u1k")
                                   , .selectI64 (R "ub_w") (R "is_ubin") (R "u2k") (R "c0")
                                   , .callI64 (R "kuid") "tlean_k_alloc_u" [R "st", R "utg3", R "ua_w", R "ub_w"]
                                   , .cmpi64 (R "k_nz") .ugt (R "kuid") (R "c0")
                                   ] ++
                                   stStoreArrE OFF_EXP_U_MAP (R "ust0") (R "kuid") 220 ++
                                   stStoreArrE OFF_EXP_U_DEF (R "ust0") (R "c1") 230 ++
                                   [ .selectI64 (R "uerr") (R "k_nz") (R "c0") (R "c1") ])
                              ]
                              (R "uerr")
                              []
                              (R "c1")
                          ]
                          (R "r_u2")
                          [ .ops
                              [ .ori1 (R "is_eb1") (R "is_es") (R "is_ev")
                              , .ori1 (R "is_eb2") (R "is_en") (R "is_ea")
                              , .ori1 (R "is_eb3") (R "is_el") (R "is_ep")
                              , .ori1 (R "is_eb4") (R "is_ez") (R "is_ej")
                              , .ori1 (R "is_eb12") (R "is_eb1") (R "is_eb2")
                              , .ori1 (R "is_eb34") (R "is_eb3") (R "is_eb4")
                              , .ori1 (R "is_eb14") (R "is_eb12") (R "is_eb34")
                              , .ori1 (R "is_e_fix") (R "is_eb14") (R "is_ec")
                              ]
                          , .ifI64 (R "r_e") (R "is_e_fix")
                              [ .ops
                                  [ .andi1 (R "ehdr") (R "t0_lt") (R "e0d0")
                                  , .andi1 (R "ehdr2") (R "ehdr") (R "tp1")
                                  ]
                              , .ifI64 (R "r_eh") (R "ehdr2")
                                  [ .ifI64 (R "r_es") (R "is_es")
                                      [ .ops
                                          [ .andi1 (R "es1") (R "nt2") (R "t1_lt")
                                          , .andi1 (R "es_ok") (R "es1") (R "u1d1")
                                          ]
                                      , .ifI64 (R "r_es2") (R "es_ok")
                                          [ .ops
                                              ([ .callI64 (R "ke1") "tlean_k_alloc_commit_e" [R "st", R "c1", R "u1k", R "c0", R "c0"]
                                               , .cmpi64 (R "ke1_nz") .ugt (R "ke1") (R "c0")
                                               ] ++
                                               stStoreArrE OFF_EXP_E_MAP (R "st0") (R "ke1") 240 ++
                                               [ .selectI64 (R "es_err") (R "ke1_nz") (R "c0") (R "c1") ])
                                          ]
                                          (R "es_err")
                                          []
                                          (R "c1")
                                      ]
                                      (R "r_es2")
                                      [ .ifI64 (R "r_ev") (R "is_ev")
                                          [ .ifI64 (R "r_ev2") (R "nt2")
                                              [ .ops
                                                  ([ .callI64 (R "ke2") "tlean_k_alloc_commit_e" [R "st", R "c0", R "t1", R "c0", R "c0"]
                                                   , .cmpi64 (R "ke2_nz") .ugt (R "ke2") (R "c0")
                                                   ] ++
                                                   stStoreArrE OFF_EXP_E_MAP (R "st0") (R "ke2") 260 ++
                                                   [ .selectI64 (R "ev_err") (R "ke2_nz") (R "c0") (R "c1") ])
                                              ]
                                              (R "ev_err")
                                              []
                                              (R "c1")
                                          ]
                                          (R "r_ev2")
                                          [ .ifI64 (R "r_en") (R "is_en")
                                              [ .ifI64 (R "r_en2") (R "nt2")
                                                  [ .ops
                                                      ([ .callI64 (R "ke3") "tlean_k_alloc_commit_e" [R "st", R "c7", R "t1", R "c0", R "c0"]
                                                       , .cmpi64 (R "ke3_nz") .ugt (R "ke3") (R "c0")
                                                       ] ++
                                                       stStoreArrE OFF_EXP_E_MAP (R "st0") (R "ke3") 280 ++
                                                       [ .selectI64 (R "en_err") (R "ke3_nz") (R "c0") (R "c1") ])
                                                  ]
                                                  (R "en_err")
                                                  []
                                                  (R "c1")
                                              ]
                                              (R "r_en2")
                                              [ .ifI64 (R "r_ea") (R "is_ea")
                                                  [ .ops
                                                      [ .andi1 (R "ea1") (R "nt3") (R "t1_lt")
                                                      , .andi1 (R "ea2") (R "e1d1") (R "t2_lt")
                                                      , .andi1 (R "ea12") (R "ea1") (R "ea2")
                                                      , .andi1 (R "ea_ok") (R "ea12") (R "e2d1")
                                                      ]
                                                  , .ifI64 (R "r_ea2") (R "ea_ok")
                                                      [ .ops
                                                          ([ .callI64 (R "ke4") "tlean_k_alloc_commit_e" [R "st", R "c3", R "e1k", R "e2k", R "c0"]
                                                           , .cmpi64 (R "ke4_nz") .ugt (R "ke4") (R "c0")
                                                           ] ++
                                                           stStoreArrE OFF_EXP_E_MAP (R "st0") (R "ke4") 300 ++
                                                           [ .selectI64 (R "ea_err") (R "ke4_nz") (R "c0") (R "c1") ])
                                                      ]
                                                      (R "ea_err")
                                                      []
                                                      (R "c1")
                                                  ]
                                                  (R "r_ea2")
                                                  [ .ifI64 (R "r_elp") (R "is_eb3")
                                                      [ .ops
                                                          [ .andi1 (R "el1") (R "nt5") (R "t3_lt")
                                                          , .andi1 (R "el2") (R "e3d1") (R "t4_lt")
                                                          , .andi1 (R "el12") (R "el1") (R "el2")
                                                          , .andi1 (R "el_ok") (R "el12") (R "e4d1")
                                                          ]
                                                      , .ifI64 (R "r_elp2") (R "el_ok")
                                                          [ .ops
                                                              ([ .selectI64 (R "ltg") (R "is_el") (R "c4") (R "c5")
                                                               , .callI64 (R "ke5") "tlean_k_alloc_commit_e" [R "st", R "ltg", R "e3k", R "e4k", R "t1"]
                                                               , .cmpi64 (R "ke5_nz") .ugt (R "ke5") (R "c0")
                                                               ] ++
                                                               stStoreArrE OFF_EXP_E_MAP (R "st0") (R "ke5") 320 ++
                                                               [ .selectI64 (R "elp_err") (R "ke5_nz") (R "c0") (R "c1") ])
                                                          ]
                                                          (R "elp_err")
                                                          []
                                                          (R "c1")
                                                      ]
                                                      (R "r_elp2")
                                                      [ .ifI64 (R "r_ez") (R "is_ez")
                                                          [ .ops
                                                              [ .andi1 (R "ez1") (R "nt5") (R "t2_lt")
                                                              , .andi1 (R "ez2") (R "e2d1") (R "t3_lt")
                                                              , .andi1 (R "ez3") (R "e3d1") (R "t4_lt")
                                                              , .andi1 (R "ez4") (R "ez3") (R "e4d1")
                                                              , .andi1 (R "ez12") (R "ez1") (R "ez2")
                                                              , .andi1 (R "ez_ok") (R "ez12") (R "ez4")
                                                              ]
                                                          , .ifI64 (R "r_ez2") (R "ez_ok")
                                                              [ .ops
                                                                  ([ .callI64 (R "ke6") "tlean_k_alloc_commit_e" [R "st", R "c6", R "e2k", R "e3k", R "e4k"]
                                                                   , .cmpi64 (R "ke6_nz") .ugt (R "ke6") (R "c0")
                                                                   ] ++
                                                                   stStoreArrE OFF_EXP_E_MAP (R "st0") (R "ke6") 340 ++
                                                                   [ .selectI64 (R "ez_err") (R "ke6_nz") (R "c0") (R "c1") ])
                                                              ]
                                                              (R "ez_err")
                                                              []
                                                              (R "c1")
                                                          ]
                                                          (R "r_ez2")
                                                          [ .ifI64 (R "r_ej") (R "is_ej")
                                                              [ .ops
                                                                  [ .andi1 (R "ej1") (R "nt4") (R "t1_clt")
                                                                  , .andi1 (R "ej2") (R "t3_lt") (R "e3d1")
                                                                  , .andi1 (R "ej_ok") (R "ej1") (R "ej2")
                                                                  ]
                                                              , .ifI64 (R "r_ej2") (R "ej_ok")
                                                                  [ .ops
                                                                      ([ .callI64 (R "ke7") "tlean_k_alloc_commit_e" [R "st", R "c9", R "t1", R "t2", R "e3k"]
                                                                       , .cmpi64 (R "ke7_nz") .ugt (R "ke7") (R "c0")
                                                                       ] ++
                                                                       stStoreArrE OFF_EXP_E_MAP (R "st0") (R "ke7") 360 ++
                                                                       [ .selectI64 (R "ej_err") (R "ke7_nz") (R "c0") (R "c1") ])
                                                                  ]
                                                                  (R "ej_err")
                                                                  []
                                                                  (R "c1")
                                                              ]
                                                              (R "r_ej2")
                                                              [ .ops
                                                                  ([ .andi1 (R "ec_ok0") (R "nt_ge2") (R "t1_clt") ] ++
                                                                   stLoadArrE (R "ecd") OFF_C_DEF (R "t1") 650 ++
                                                                   stLoadArrE (R "ecnp") OFF_C_NPARAMS (R "t1") 660 ++
                                                                   [ .cmpi64 (R "ecd0") .eq (R "ecd") (R "c0")
                                                                   , .subi64 (R "ec_np_got") (R "ntok") (R "c2")
                                                                   , .cmpi64 (R "ec_np_eq") .eq (R "ec_np_got") (R "ecnp")
                                                                   , .ori1 (R "ec_ar_ok") (R "ecd0") (R "ec_np_eq")
                                                                   , .andi1 (R "ec_ok1") (R "ec_ok0") (R "ec_ar_ok")
                                                                   ])
                                                              , .ifI64 (R "r_ec") (R "ec_ok1")
                                                                  [ .whileI64 "ecl" [R "ntok", R "c0", R "c1"]
                                                                      [R "ei", R "epool", R "eok"]
                                                                      [ .cmpi64 (R "ei_gt2") .ugt (R "ei") (R "c2")
                                                                      , .cmpi64 (R "eok1") .eq (R "eok") (R "c1")
                                                                      , .andi1 (R "ec_go") (R "ei_gt2") (R "eok1")
                                                                      ]
                                                                      (R "ec_go")
                                                                      [R "bei", R "bepool", R "beok"]
                                                                      ([ .subi64 (R "bei1") (R "bei") (R "c1") ] ++
                                                                       stLoadArrE (R "uid") OFF_EXP_TOK (R "bei1") 380 ++
                                                                       [ .cmpi64 (R "ult") .ult (R "uid") (R "ucap")
                                                                       , .selectI64 (R "suid") (R "ult") (R "uid") (R "c0")
                                                                       ] ++
                                                                       stLoadArrE (R "ud") OFF_EXP_U_DEF (R "suid") 390 ++
                                                                       stLoadArrE (R "uk") OFF_EXP_U_MAP (R "suid") 400 ++
                                                                       [ .cmpi64 (R "ud1") .eq (R "ud") (R "c1")
                                                                       , .andi1 (R "uok") (R "ult") (R "ud1")
                                                                       , .selectI64 (R "neok") (R "uok") (R "c1") (R "c0")
                                                                       , .callI64 (R "nepool") "tlean_k_level_cons" [R "st", R "uk", R "bepool"]
                                                                       ])
                                                                      [R "bei1", R "nepool", R "neok"]
                                                                  , .ops [ .cmpi64 (R "ecl_ok") .eq (.proj "ecl" 2) (R "c1") ]
                                                                  , .ifI64 (R "r_ec2") (R "ecl_ok")
                                                                      [ .ops
                                                                          ([ .callI64 (R "ke8") "tlean_k_alloc_commit_e" [R "st", R "c2", R "t1", (.proj "ecl" 1), R "c0"]
                                                                           , .cmpi64 (R "ke8_nz") .ugt (R "ke8") (R "c0")
                                                                           ] ++
                                                                           stStoreArrE OFF_EXP_E_MAP (R "st0") (R "ke8") 410 ++
                                                                           [ .selectI64 (R "ec_err") (R "ke8_nz") (R "c0") (R "c1") ])
                                                                      ]
                                                                      (R "ec_err")
                                                                      []
                                                                      (R "c1")
                                                                  ]
                                                                  (R "r_ec2")
                                                                  []
                                                                  (R "c1")
                                                              ]
                                                              (R "r_ec")
                                                          ]
                                                          (R "r_ej")
                                                      ]
                                                      (R "r_ez")
                                                  ]
                                                  (R "r_elp")
                                              ]
                                              (R "r_ea")
                                          ]
                                          (R "r_en")
                                      ]
                                      (R "r_ev")
                                  ]
                                  (R "r_es")
                                  []
                                  (R "c1")
                              ]
                              (R "r_eh")
                              [ .ifI64 (R "r_ax") (R "is_ax")
                                  [ .ops
                                      ([ .andi1 (R "ax1") (R "nt_ge2") (R "t0_clt")
                                       , .andi1 (R "ax2") (R "t1_lt") (R "e1d1")
                                       , .andi1 (R "ax12") (R "ax1") (R "ax2")
                                       , .andi1 (R "ax3") (R "ax12") (R "tp0")
                                       ] ++
                                       stLoadArrE (R "acd") OFF_C_DEF (R "st0") 430 ++
                                       [ .cmpi64 (R "acd0") .eq (R "acd") (R "c0")
                                       , .andi1 (R "ax_ok") (R "ax3") (R "acd0")
                                       ])
                                  , .ifI64 (R "r_ax2") (R "ax_ok")
                                      [ .whileI64 "axu" [R "ntok", R "c0"]
                                          [R "ai", R "apool"]
                                          [ .cmpi64 (R "ai_gt2") .ugt (R "ai") (R "c2") ]
                                          (R "ai_gt2")
                                          [R "bai", R "bapool"]
                                          ([ .subi64 (R "bai1") (R "bai") (R "c1") ] ++
                                           stLoadArrE (R "aun") OFF_EXP_TOK (R "bai1") 440 ++
                                           [ .callI64 (R "napool") "tlean_k_level_cons" [R "st", R "aun", R "bapool"] ])
                                          [R "bai1", R "napool"]
                                      , .ops
                                          (stLoadConstE (R "ax_emask") K_EXPORT_MASK 444 ++
                                           stLoadConstE (R "ax_clen") K_CTX_LEN 446 ++
                                           [ .cmpi64 (R "ax_em_pos") .ugt (R "ax_emask") (R "c0")
                                           , .cmpi64 (R "ax_cl_z") .eq (R "ax_clen") (R "c0")
                                           , .andi1 (R "ax_use_clo") (R "ax_em_pos") (R "ax_cl_z")
                                           ])
                                      , .ifI64 (R "ax_clo_rst") (R "ax_use_clo")
                                          [ .ops [ .callI64 (R "ax_rst_v") "tlean_k_clo_reset" [R "st"] ] ]
                                          (R "ax_rst_v") [] (R "c0")
                                      , .ops
                                          ([ .constI64 (R "ax_ucap") U_CAP ] ++
                                           stStoreConstE K_CLO_TYPE_SORT_U (R "ax_ucap") 448 ++
                                           [ .callI64 (R "aty") "tlean_k_infer_type" [R "st", R "e1k", R "inferFuel"]
                                           , .callI64 (R "atyw") "tlean_k_whnf" [R "st", R "aty", R "declFuel"]
                                           ] ++
                                           stLoadArrE (R "atg") OFF_E_TAG (R "atyw") 450 ++
                                           [ .cmpi64 (R "a_srt") .eq (R "atg") (R "c1")
                                           , .cmpi64 (R "a_nz") .ugt (R "aty") (R "c0")
                                           , .andi1 (R "a_ok") (R "a_srt") (R "a_nz")
                                           ])
                                      , .ifI64 (R "r_ax3") (R "a_ok")
                                          [ .ops
                                              ([ .subi64 (R "anp") (R "ntok") (R "c2") ] ++
                                               stStoreArrE OFF_C_DEF (R "st0") (R "c1") 460 ++
                                               stStoreArrE OFF_C_TY (R "st0") (R "e1k") 470 ++
                                               stStoreArrE OFF_C_UPARAMS (R "st0") (.proj "axu" 1) 480 ++
                                               stStoreArrE OFF_C_NPARAMS (R "st0") (R "anp") 490)
                                          ]
                                          (R "c0")
                                          []
                                          (R "c1")
                                      ]
                                      (R "r_ax3")
                                      []
                                      (R "c1")
                                  ]
                                  (R "r_ax2")
                                  [ .ifI64 (R "r_def") (R "is_def")
                                      [ .ops
                                          ([ .andi1 (R "df1") (R "nt_ge3") (R "t0_clt")
                                           , .andi1 (R "df2") (R "t1_lt") (R "e1d1")
                                           , .andi1 (R "df3") (R "t2_lt") (R "e2d1")
                                           , .andi1 (R "df12") (R "df1") (R "df2")
                                           , .andi1 (R "df13") (R "df12") (R "df3")
                                           , .andi1 (R "df4") (R "df13") (R "tp0")
                                           ] ++
                                           stLoadArrE (R "dcd") OFF_C_DEF (R "st0") 500 ++
                                           [ .cmpi64 (R "dcd0") .eq (R "dcd") (R "c0")
                                           , .andi1 (R "df_ok") (R "df4") (R "dcd0")
                                           ])
                                      , .ifI64 (R "r_def2") (R "df_ok")
                                          [ .whileI64 "dfu" [R "ntok", R "c0"]
                                              [R "di", R "dpool"]
                                              [ .cmpi64 (R "di_gt3") .ugt (R "di") (R "c3") ]
                                              (R "di_gt3")
                                              [R "bdi", R "bdpool"]
                                              ([ .subi64 (R "bdi1") (R "bdi") (R "c1") ] ++
                                               stLoadArrE (R "dun") OFF_EXP_TOK (R "bdi1") 510 ++
                                               [ .callI64 (R "ndpool") "tlean_k_level_cons" [R "st", R "dun", R "bdpool"] ])
                                              [R "bdi1", R "ndpool"]
                                          , .ops
                                              (stLoadConstE (R "df_emask") K_EXPORT_MASK 514 ++
                                               stLoadConstE (R "df_clen") K_CTX_LEN 516 ++
                                               [ .cmpi64 (R "df_em_pos") .ugt (R "df_emask") (R "c0")
                                               , .cmpi64 (R "df_cl_z") .eq (R "df_clen") (R "c0")
                                               , .andi1 (R "df_use_clo") (R "df_em_pos") (R "df_cl_z")
                                               ])
                                          , .ifI64 (R "d_ok_i") (R "df_use_clo")
                                              [ .ops
                                                  [ .callI64 (R "d_nbe_ok") "tlean_nbe_check_def"
                                                      [R "st", R "e1k", R "e2k", R "inferFuel"]
                                                  , .cmpi64 (R "d_nbe_acc") .eq (R "d_nbe_ok") (R "c1") ]
                                              , .ifI64 (R "d_fast_res") (R "d_nbe_acc")
                                                  []
                                                  (R "c1")
                                                  [ .ops
                                                      [ .callI64 (R "df_rst_v") "tlean_k_clo_reset" [R "st"]
                                                      , .callI64 (R "d_bidir_ok") "tlean_k_check_def_bidir"
                                                          [R "st", R "e1k", R "e2k", R "inferFuel", R "declFuel"] ] ]
                                                  (R "d_bidir_ok") ]
                                              (R "d_fast_res")
                                              [ .ops
                                                  ([ .constI64 (R "df_ucap") U_CAP
                                                   , .callI64 (R "dty") "tlean_k_infer_type" [R "st", R "e1k", R "inferFuel"]
                                                   , .callI64 (R "dtyw") "tlean_k_whnf" [R "st", R "dty", R "declFuel"]
                                                   ] ++
                                                   stLoadArrE (R "dtg") OFF_E_TAG (R "dtyw") 520 ++
                                                   stLoadArrE (R "dty_u") OFF_E_A (R "dtyw") 524 ++
                                                   [ .cmpi64 (R "d_srt") .eq (R "dtg") (R "c1")
                                                   , .cmpi64 (R "dty_nz") .ugt (R "dty") (R "c0")
                                                   , .andi1 (R "dk1") (R "d_srt") (R "dty_nz")
                                                   , .selectI64 (R "d_sort_u") (R "dk1") (R "dty_u") (R "df_ucap")
                                                   ] ++
                                                   stStoreConstE K_CLO_TYPE_SORT_U (R "d_sort_u") 518 ++
                                                   [ .callI64 (R "dv") "tlean_k_infer_type" [R "st", R "e2k", R "inferFuel"]
                                                   , .callI64 (R "deq") "tlean_k_is_def_eq" [R "st", R "dv", R "e1k", R "inferFuel"]
                                                   , .cmpi64 (R "dv_nz") .ugt (R "dv") (R "c0")
                                                   , .cmpi64 (R "deq1") .eq (R "deq") (R "c1")
                                                   , .andi1 (R "dk2") (R "dv_nz") (R "deq1")
                                                   , .andi1 (R "d_leg_ok") (R "dk1") (R "dk2")
                                                   , .selectI64 (R "d_leg_i") (R "d_leg_ok") (R "c1") (R "c0")
                                                   ]) ]
                                              (R "d_leg_i")
                                          , .ops [ .cmpi64 (R "d_ok") .eq (R "d_ok_i") (R "c1") ]
                                          , .ifI64 (R "r_def3") (R "d_ok")
                                              [ .ops
                                                  ([ .subi64 (R "dnp") (R "ntok") (R "c3") ] ++
                                                   stStoreArrE OFF_C_DEF (R "st0") (R "c2") 530 ++
                                                   stStoreArrE OFF_C_TY (R "st0") (R "e1k") 540 ++
                                                   stStoreArrE OFF_C_VAL (R "st0") (R "e2k") 550 ++
                                                   stStoreArrE OFF_C_UPARAMS (R "st0") (.proj "dfu" 1) 560 ++
                                                   stStoreArrE OFF_C_NPARAMS (R "st0") (R "dnp") 570)
                                              ]
                                              (R "c0")
                                              [ .ops
                                                  (stLoadConstE (R "tr_on") K_TRACE_REJECT 580 ++
                                                   stLoadConstE (R "tr_kerr") K_ERR 590 ++
                                                   [ .cmpi64 (R "tr_nz") .ugt (R "tr_on") (R "c0") ])
                                              , .ifI64 (R "tr_rc") (R "tr_nz")
                                                  [ .ops [ .callI64 (R "tr_d") "tlean_trace_reject_kdef"
                                                      [R "st", R "st0", R "d_ok_i", R "c0", R "c0", R "c0", R "tr_kerr"] ] ]
                                                  (R "c1")
                                                  []
                                                  (R "c1")
                                              ]
                                              (R "tr_rc")
                                          ]
                                          (R "r_def3")
                                          []
                                          (R "c1")
                                      ]
                                      (R "r_def2")
                                      [ .ifI64 (R "r_ind") (R "is_ind")
                                          [ .ops
                                              [ .addi64 (R "nc2") (R "t3") (R "t3")
                                              , .addi64 (R "cstart") (R "c4") (R "c0")
                                              , .addi64 (R "cend") (R "c4") (R "nc2")
                                              , .cmpi64 (R "in1") .ugt (R "ntok") (R "c3")
                                              , .cmpi64 (R "in2_gt") .ugt (R "ntok") (R "cend")
                                              , .cmpi64 (R "in2_eq") .eq (R "ntok") (R "cend")
                                              , .ori1 (R "not_short") (R "in2_gt") (R "in2_eq")
                                              , .andi1 (R "in3") (R "t1_clt") (R "t2_lt")
                                              , .andi1 (R "in4") (R "e2d1") (R "tp0")
                                              , .andi1 (R "in12") (R "in1") (R "not_short")
                                              , .andi1 (R "in34") (R "in3") (R "in4")
                                              , .andi1 (R "ind_hdr") (R "in12") (R "in34")
                                              ]
                                          , .ifI64 (R "r_ind2") (R "ind_hdr")
                                              [ .whileI64 "inu" [R "ntok", R "c0"]
                                                  [R "ii", R "ipool"]
                                                  [ .cmpi64 (R "ii_gt") .ugt (R "ii") (R "cend") ]
                                                  (R "ii_gt")
                                                  [R "bii", R "bipool"]
                                                  ([ .subi64 (R "bii1") (R "bii") (R "c1") ] ++
                                                   stLoadArrE (R "iun") OFF_EXP_TOK (R "bii1") 580 ++
                                                   [ .callI64 (R "nipool") "tlean_k_level_cons" [R "st", R "iun", R "bipool"] ])
                                                  [R "bii1", R "nipool"]
                                              , .whileI64 "inc" [R "cend", R "c0", R "c1"]
                                                  [R "ci", R "cpool", R "cok"]
                                                  [ .cmpi64 (R "ci_gt") .ugt (R "ci") (R "cstart")
                                                  , .cmpi64 (R "cok1") .eq (R "cok") (R "c1")
                                                  , .andi1 (R "c_go") (R "ci_gt") (R "cok1")
                                                  ]
                                                  (R "c_go")
                                                  [R "bci", R "bcpool", R "bcok"]
                                                  ([ .subi64 (R "bci_ty") (R "bci") (R "c1")
                                                   , .subi64 (R "bci_cid") (R "bci") (R "c2")
                                                   ] ++
                                                   stLoadArrE (R "ccid") OFF_EXP_TOK (R "bci_cid") 590 ++
                                                   stLoadArrE (R "ceid") OFF_EXP_TOK (R "bci_ty") 600 ++
                                                   [ .cmpi64 (R "ce_lt") .ult (R "ceid") (R "ecap")
                                                   , .selectI64 (R "sce") (R "ce_lt") (R "ceid") (R "c0")
                                                   ] ++
                                                   stLoadArrE (R "cek") OFF_EXP_E_MAP (R "sce") 620 ++
                                                   [ .cmpi64 (R "ced1") .ugt (R "cek") (R "c0")
                                                   , .andi1 (R "ce_ok") (R "ce_lt") (R "ced1")
                                                   , .selectI64 (R "ncok") (R "ce_ok") (R "c1") (R "c0")
                                                   , .callI64 (R "p1") "tlean_k_pool_cons" [R "st", R "cek", R "bcpool"]
                                                   , .callI64 (R "p2") "tlean_k_pool_cons" [R "st", R "ccid", R "p1"]
                                                   ])
                                                  [R "bci_cid", R "p2", R "ncok"]
                                              , .ops [ .cmpi64 (R "inc_ok") .eq (.proj "inc" 2) (R "c1") ]
                                              , .ifI64 (R "r_ind3") (R "inc_ok")
                                                  [ .ops
                                                      [ .callI64 (R "iok") "tlean_k_check_ind"
                                                          [R "st", R "t0", R "t1", R "e2k", (.proj "inc" 1), (.proj "inu" 1)]
                                                      , .cmpi64 (R "iok1") .eq (R "iok") (R "c1")
                                                      , .selectI64 (R "ind_err") (R "iok1") (R "c0") (R "c1")
                                                      ]
                                                  ]
                                                  (R "ind_err")
                                                  []
                                                  (R "c1")
                                              ]
                                              (R "r_ind3")
                                              []
                                              (R "c1")
                                          ]
                                          (R "r_ind2")
                                          [ .ifI64 (R "r_rec") (R "is_rec")
                                              [ .ops
                                                  ([ .constI64 (R "c7r") 7
                                                   ] ++
                                                   stLoadArrE (R "t5r") OFF_EXP_TOK (R "c5") 630 ++
                                                   stLoadArrE (R "t6r") OFF_EXP_TOK (R "c6") 640 ++
                                                   [ .addi64 (R "nr1") (R "t6r") (R "t6r")
                                                   , .addi64 (R "nr3") (R "nr1") (R "t6r")
                                                   , .addi64 (R "rend") (R "c7r") (R "nr3")
                                                   , .cmpi64 (R "rc1") .ugt (R "ntok") (R "c6")
                                                   , .cmpi64 (R "rc2_gt") .ugt (R "ntok") (R "rend")
                                                   , .cmpi64 (R "rc2_eq") .eq (R "ntok") (R "rend")
                                                   , .ori1 (R "rnot_short") (R "rc2_gt") (R "rc2_eq")
                                                   , .andi1 (R "rc3") (R "t0_clt") (R "t1_lt")
                                                   , .andi1 (R "rc4") (R "e1d1") (R "tp0")
                                                   , .andi1 (R "rc12") (R "rc1") (R "rnot_short")
                                                   , .andi1 (R "rc34") (R "rc3") (R "rc4")
                                                   , .andi1 (R "rec_hdr") (R "rc12") (R "rc34")
                                                   ])
                                              , .ifI64 (R "r_rec2") (R "rec_hdr")
                                                  [ .whileI64 "rcu" [R "ntok", R "c0"]
                                                      [R "ri", R "rpool"]
                                                      [ .cmpi64 (R "ri_gt") .ugt (R "ri") (R "rend") ]
                                                      (R "ri_gt")
                                                      [R "bri", R "brpool"]
                                                      ([ .subi64 (R "bri1") (R "bri") (R "c1") ] ++
                                                       stLoadArrE (R "run") OFF_EXP_TOK (R "bri1") 650 ++
                                                       [ .callI64 (R "nrpool") "tlean_k_level_cons" [R "st", R "run", R "brpool"] ])
                                                      [R "bri1", R "nrpool"]
                                                  , .whileI64 "rcr" [R "rend", R "c0", R "c1"]
                                                      [R "ci", R "cpool", R "cok"]
                                                      [ .cmpi64 (R "ci_gt") .ugt (R "ci") (R "c7r")
                                                      , .cmpi64 (R "cok1") .eq (R "cok") (R "c1")
                                                      , .andi1 (R "c_go") (R "ci_gt") (R "cok1")
                                                      ]
                                                      (R "c_go")
                                                      [R "bci", R "bcpool", R "bcok"]
                                                      ([ .subi64 (R "bci_rhs") (R "bci") (R "c1")
                                                       , .subi64 (R "bci_nf") (R "bci") (R "c2")
                                                       , .subi64 (R "bci_cid") (R "bci") (R "c3")
                                                       ] ++
                                                       stLoadArrE (R "rcid") OFF_EXP_TOK (R "bci_cid") 660 ++
                                                       stLoadArrE (R "rnf") OFF_EXP_TOK (R "bci_nf") 670 ++
                                                       stLoadArrE (R "reid") OFF_EXP_TOK (R "bci_rhs") 680 ++
                                                       [ .cmpi64 (R "re_lt") .ult (R "reid") (R "ecap")
                                                       , .selectI64 (R "sre") (R "re_lt") (R "reid") (R "c0")
                                                       ] ++
                                                       stLoadArrE (R "rek") OFF_EXP_E_MAP (R "sre") 700 ++
                                                       [ .cmpi64 (R "red1") .ugt (R "rek") (R "c0")
                                                       , .andi1 (R "re_ok") (R "re_lt") (R "red1")
                                                       , .selectI64 (R "ncok") (R "re_ok") (R "c1") (R "c0")
                                                       , .callI64 (R "p1") "tlean_k_pool_cons" [R "st", R "rek", R "bcpool"]
                                                       , .callI64 (R "p2") "tlean_k_pool_cons" [R "st", R "rnf", R "p1"]
                                                       , .callI64 (R "p3") "tlean_k_pool_cons" [R "st", R "rcid", R "p2"]
                                                       ])
                                                      [R "bci_cid", R "p3", R "ncok"]
                                                  , .ops [ .cmpi64 (R "rcr_ok") .eq (.proj "rcr" 2) (R "c1") ]
                                                  , .ifI64 (R "r_rec3") (R "rcr_ok")
                                                      [ .ops
                                                          [ .callI64 (R "rok") "tlean_k_reg_rec"
                                                              [R "st", R "t0", R "e1k", R "t2", R "t3", R "t4", R "t5r", (.proj "rcr" 1), (.proj "rcu" 1)]
                                                          , .cmpi64 (R "rok1") .eq (R "rok") (R "c1")
                                                          , .selectI64 (R "rec_err") (R "rok1") (R "c0") (R "c1")
                                                          ]
                                                      ]
                                                      (R "rec_err")
                                                      []
                                                      (R "c1")
                                                  ]
                                                  (R "r_rec3")
                                                  []
                                                  (R "c1")
                                              ]
                                              (R "r_rec2")
                                              []
                                              (R "c1")
                                          ]
                                          (R "r_rec")
                                      ]
                                      (R "r_ind")
                                  ]
                                  (R "r_def")
                              ]
                              (R "r_ax")
                          ]
                          (R "r_e")
                      ]
                      (R "r_u")
                  ]
                  (R "r_qt")
              ]
              (R "r_ni")
          ]
          (R "r_ns")
      , .ops
          (stLoadConstE (R "tr_on_end") K_TRACE_REJECT 900 ++
           stLoadConstE (R "tr_kerr_end") K_ERR 910 ++
           [ .cmpi64 (R "res_nz") .ugt (R "res") (R "c0")
           , .cmpi64 (R "tr_on_nz") .ugt (R "tr_on_end") (R "c0")
           , .andi1 (R "do_tr_end") (R "res_nz") (R "tr_on_nz")
           ])
      , .ifI64 (R "tr_end_rc") (R "do_tr_end")
          [ .ops [ .callI64 (R "tr_end_d") "tlean_trace_reject_exp"
              [R "st", R "line_tag", R "ntok", R "t0", R "t1", R "t2", R "tr_kerr_end"] ] ]
          (R "c0")
          []
          (R "c0")
      ]
    retVal := R "res"
  }

/-- Read one signed byte or EOF without seeking. Both readers work on pipes. -/
def lowerExportGet : MLIRFunc :=
  { name := "tlean_exp_get"
    params := [(R "fp", .ptr), (R "use_stdin", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops [.constI64 (R "one") 1, .cmpi64 (R "input") .eq (R "use_stdin") (R "one")]
      , .ifI64 (R "ch") (R "input")
          [.ops [.callExternI32 (R "gc") "getchar", .extsi32to64 (R "gs") (R "gc")]]
          (R "gs")
          [.ops [.callExtern (R "fc") "fgetc" [R "fp"] [.ptr] .i32, .extsi32to64 (R "fs") (R "fc")]]
          (R "fs")
      ]
    retVal := R "ch" }

/-- The legacy token stream starts with the already consumed first byte. -/
def lowerExportLegacyStream : MLIRFunc :=
  { name := "tlean_exp_legacy"
    params := [(R "st", .ptr), (R "fp", .ptr), (R "use_stdin", .i64), (R "first", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c9") 9
           , .constI64 (R "c10") 10
           , .constI64 (R "c13") 13
           , .constI64 (R "c32") 32
           , .constI64 (R "c35") 35
           , .constI64 (R "c46") 46
           , .constI64 (R "c48") 48
           , .constI64 (R "c58") 58
           , .constI64 (R "c64") 64
           , .constI64 (R "c65") 65
           , .constI64 (R "c67") 67
           , .constI64 (R "c68") 68
           , .constI64 (R "c73") 73
           , .constI64 (R "c83") 83
           , .constI64 (R "c91") 91
           , .constI64 (R "c256") 256
           , .constI64 (R "c65536") 65536
           , .constI64 (R "exprLimit") EXP_CAP
           , .constI64 (R "wordPrefix") 1844674407370955161
           , .constI64 (R "lastLimit") 6
           , .constI64 (R "enTag") 174
           , .constI64 (R "niTag") 457
           , .constI64 (R "c4096") 4096
           , .constI64 (R "c467") 467
           , .constI64 (R "tcap") EXP_TOK_CAP
           ]
      -- State: in_tag, tag_code, line_tag, cur_num, has_num, ntok, past_l0, bad_ch, seen_dot, tag_pos, ns_word, err, done
      , .whileStmts "ex"
          [R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "first"]
          [ R "c_it", R "c_tc", R "c_lt", R "c_cn", R "c_hn", R "c_nt", R "c_pl0", R "c_bc", R "c_sd", R "c_tp", R "c_nsw", R "c_err", R "c_done", R "c_ch" ]
          [ .cmpi64 (R "ndone") .eq (R "c_done") (R "c0") ]
          (R "ndone")
          [ R "in_tag", R "tag_code", R "line_tag", R "cur_num", R "has_num", R "ntok", R "past_l0", R "bad_ch", R "seen_dot", R "tag_pos", R "ns_word", R "err", R "done", R "ch_i64" ]
          [ .ops
              ([ .cmpi64 (R "is_eof") .slt (R "ch_i64") (R "c0")
              , .cmpi64 (R "is_nl") .eq (R "ch_i64") (R "c10")
              , .cmpi64 (R "is_cr") .eq (R "ch_i64") (R "c13")
              , .cmpi64 (R "is_sp") .eq (R "ch_i64") (R "c32")
              , .cmpi64 (R "is_tab") .eq (R "ch_i64") (R "c9")
              , .ori1 (R "is_ws1") (R "is_sp") (R "is_tab")
              , .ori1 (R "is_ws") (R "is_ws1") (R "is_cr")
              , .ori1 (R "is_eol") (R "is_eof") (R "is_nl")
              , .ori1 (R "is_sep") (R "is_ws") (R "is_eol")
              , .cmpi64 (R "is_dot") .eq (R "ch_i64") (R "c46")
              , .cmpi64 (R "is_hash") .eq (R "ch_i64") (R "c35")
              , .cmpi64 (R "lt_48") .ult (R "ch_i64") (R "c48")
              , .cmpi64 (R "lt_58") .ult (R "ch_i64") (R "c58")
              , .selectI64 (R "ge48_64") (R "lt_48") (R "c0") (R "c1")
              , .cmpi64 (R "ge_48") .eq (R "ge48_64") (R "c1")
              , .andi1 (R "is_dig") (R "ge_48") (R "lt_58")
              , .cmpi64 (R "lt_65") .ult (R "ch_i64") (R "c65")
              , .cmpi64 (R "lt_91") .ult (R "ch_i64") (R "c91")
              , .selectI64 (R "ge65_64") (R "lt_65") (R "c0") (R "c1")
              , .cmpi64 (R "ge_65") .eq (R "ge65_64") (R "c1")
              , .andi1 (R "is_upp") (R "ge_65") (R "lt_91")
              , .cmpi64 (R "in_tag_b") .eq (R "in_tag") (R "c1")
              , .cmpi64 (R "not_in_tag") .eq (R "in_tag") (R "c0")
              , .cmpi64 (R "has_num_b") .eq (R "has_num") (R "c1")
              , .cmpi64 (R "not_has_num") .eq (R "has_num") (R "c0")
              , .cmpi64 (R "is_l0") .eq (R "past_l0") (R "c0")
              , .cmpi64 (R "lt_is0") .eq (R "line_tag") (R "c0")
              , .cmpi64 (R "k467") .eq (R "line_tag") (R "c467")
              , .cmpi64 (R "nt1") .eq (R "ntok") (R "c1")
              , .cmpi64 (R "nt2") .eq (R "ntok") (R "c2")
              , .ori1 (R "nt12") (R "nt1") (R "nt2")
              , .andi1 (R "in_ns") (R "k467") (R "nt12")
              , .andi1 (R "allow_dot") (R "is_l0") (R "is_dot")
              , .andi1 (R "hash_ok1") (R "not_in_tag") (R "not_has_num")
              , .andi1 (R "allow_hash") (R "hash_ok1") (R "is_hash")
              , .andi1 (R "allow_upp") (R "in_tag_b") (R "is_upp")
              , .andi1 (R "nameWord") (R "k467") (R "nt2")
              , .selectI64 (R "nameWord64") (R "nameWord") (R "c1") (R "c0")
              , .cmpi64 (R "numeric") .eq (R "nameWord64") (R "c0")
              , .andi1 (R "decimalByte") (R "not_in_tag") (R "is_dig")
              , .andi1 (R "add_dig") (R "decimalByte") (R "numeric")
              , .ori1 (R "c12") (R "is_sep") (R "add_dig")
              , .ori1 (R "c34") (R "allow_hash") (R "allow_upp")
              , .ori1 (R "c14") (R "c12") (R "c34")
              , .ori1 (R "c56") (R "allow_dot") (R "in_ns")
              , .ori1 (R "ch_ok") (R "c14") (R "c56")
              , .selectI64 (R "bad_ch_mid") (R "ch_ok") (R "bad_ch") (R "c1")
              , .selectI64 (R "seen_dot_mid") (R "allow_dot") (R "c1") (R "seen_dot")
              , .constI64 (R "c10_mul") 10
              , .mulI64 (R "cn10") (R "cur_num") (R "c10_mul")
              , .subi64 (R "dval") (R "ch_i64") (R "c48")
              , .addi64 (R "cn_dig") (R "cn10") (R "dval")
              , .cmpi64 (R "prefixSmall") .ult (R "cur_num") (R "wordPrefix")
              , .cmpi64 (R "prefixLast") .eq (R "cur_num") (R "wordPrefix")
              , .cmpi64 (R "lastDigit") .ult (R "dval") (R "lastLimit")
              , .andi1 (R "lastOK") (R "prefixLast") (R "lastDigit")
              , .ori1 (R "wordFits") (R "prefixSmall") (R "lastOK")
              , .cmpi64 (R "literalLine") .eq (R "line_tag") (R "enTag")
              , .andi1 (R "literalValue") (R "literalLine") (R "nt1")
              , .cmpi64 (R "numLine") .eq (R "line_tag") (R "niTag")
              , .andi1 (R "numValue") (R "numLine") (R "nt2")
              , .ori1 (R "wordValue") (R "literalValue") (R "numValue")
              , .cmpi64 (R "indexFits") .ult (R "cn_dig") (R "exprLimit")
              , .ori1 (R "rangeOK") (R "wordValue") (R "indexFits")
              , .andi1 (R "numberFits") (R "wordFits") (R "rangeOK")
              , .selectI64 (R "over") (R "numberFits") (R "c0") (R "c1")
              , .cmpi64 (R "overflow") .eq (R "over") (R "c1")
              , .andi1 (R "digitError") (R "add_dig") (R "overflow")
              , .addi64 (R "tc2") (R "tag_code") (R "tag_code")
              , .addi64 (R "tc4") (R "tc2") (R "tc2")
              , .addi64 (R "tc8") (R "tc4") (R "tc4")
              , .addi64 (R "tc16") (R "tc8") (R "tc8")
              , .addi64 (R "tc32") (R "tc16") (R "tc16")
              , .subi64 (R "uval") (R "ch_i64") (R "c64")
              , .addi64 (R "tc_upp") (R "tc32") (R "uval")
              , .selectI64 (R "tc_u") (R "allow_upp") (R "tc_upp") (R "tag_code")
              , .andi1 (R "end_tag") (R "in_tag_b") (R "is_sep")
              , .selectI64 (R "lt_not0_64") (R "lt_is0") (R "c0") (R "c1")
              , .cmpi64 (R "lt_not0") .eq (R "lt_not0_64") (R "c1")
              , .cmpi64 (R "is_bi_bc") .eq (R "tag_code") (R "c67")
              , .cmpi64 (R "is_bi_bd") .eq (R "tag_code") (R "c68")
              , .cmpi64 (R "is_bi_bi") .eq (R "tag_code") (R "c73")
              , .cmpi64 (R "is_bi_bs") .eq (R "tag_code") (R "c83")
              , .ori1 (R "bi12") (R "is_bi_bc") (R "is_bi_bd")
              , .ori1 (R "bi34") (R "is_bi_bi") (R "is_bi_bs")
              , .ori1 (R "is_bi_code") (R "bi12") (R "bi34")
              , .andi1 (R "push_bi") (R "end_tag") (R "is_bi_code")
              , .selectI64 (R "not_bi_64") (R "is_bi_code") (R "c0") (R "c1")
              , .cmpi64 (R "not_bi_code") .eq (R "not_bi_64") (R "c1")
              , .andi1 (R "cap_lt") (R "end_tag") (R "not_bi_code")
              , .andi1 (R "bad_lt_dup") (R "cap_lt") (R "lt_not0")
              , .selectI64 (R "bad_ch_fin") (R "bad_lt_dup") (R "c1") (R "bad_ch_mid")
              , .selectI64 (R "lt_mid") (R "cap_lt") (R "tag_code") (R "line_tag")
              , .selectI64 (R "tp_mid") (R "cap_lt") (R "ntok") (R "tag_pos")
              , .andi1 (R "push_num") (R "has_num_b") (R "is_sep")
              , .ori1 (R "do_push_0") (R "push_num") (R "push_bi")
              , .cmpi64 (R "nt_lt") .ult (R "ntok") (R "tcap")
              , .andi1 (R "do_push") (R "do_push_0") (R "nt_lt")
              , .selectI64 (R "widx") (R "do_push") (R "ntok") (R "tcap")
              , .selectI64 (R "wval") (R "push_num") (R "cur_num") (R "tag_code")
              ] ++
              stStoreArrE OFF_EXP_TOK (R "widx") (R "wval") 20 ++
              [ .addi64 (R "nt_p1") (R "ntok") (R "c1")
              , .selectI64 (R "ntok_mid") (R "do_push") (R "nt_p1") (R "ntok")
              , .cmpi64 (R "has_content") .ugt (R "ntok_mid") (R "c0")
              , .cmpi64 (R "has_tag") .ugt (R "lt_mid") (R "c0")
              , .ori1 (R "non_empty") (R "has_content") (R "has_tag")
              , .andi1 (R "run_line") (R "is_eol") (R "non_empty")
              , .cmpi64 (R "bc1") .eq (R "bad_ch_fin") (R "c1")
              , .andi1 (R "bc_eol") (R "is_eol") (R "bc1")
              ])
          , .ifI64 (R "line_err") (R "run_line")
              [ .ops
                  [ .callI64 (R "lerr") "tlean_exp_process_line"
                      [R "st", R "lt_mid", R "ntok_mid", R "past_l0", R "seen_dot_mid", R "tp_mid", R "ns_word"]
                  ]
              ]
              (R "lerr")
              []
              (R "c0")
          , .ops
              [ .cmpi64 (R "le1") .eq (R "line_err") (R "c1")
              , .cmpi64 (R "eof_empty") .eq (R "past_l0") (R "c0")
              , .andi1 (R "eof_no_hdr") (R "is_eof") (R "eof_empty")
              , .ori1 (R "err_1") (R "bc_eol") (R "le1")
              , .ori1 (R "err_2") (R "err_1") (R "eof_no_hdr")
              , .ori1 (R "err_step") (R "err_2") (R "digitError")
              , .selectI64 (R "err_next") (R "err_step") (R "c1") (R "c0")
              , .ori1 (R "done_b") (R "is_eof") (R "err_step")
              , .selectI64 (R "done_next") (R "done_b") (R "c1") (R "c0")
              , .selectI64 (R "not_sep64") (R "is_sep") (R "c0") (R "c1")
              , .cmpi64 (R "not_sep") .eq (R "not_sep64") (R "c1")
              , .andi1 (R "ns_ch") (R "in_ns") (R "not_sep")
              , .cmpi64 (R "nsw_lt") .ult (R "ns_word") (R "c65536")
              , .andi1 (R "nsw_add") (R "ns_ch") (R "nsw_lt")
              , .mulI64 (R "nsw256") (R "ns_word") (R "c256")
              , .addi64 (R "nsw_ch") (R "nsw256") (R "ch_i64")
              , .selectI64 (R "nsw_d") (R "nsw_add") (R "nsw_ch") (R "ns_word")
              , .selectI64 (R "nsw_s") (R "is_sep") (R "c0") (R "nsw_d")
              , .selectI64 (R "nsw_next") (R "is_eol") (R "c0") (R "nsw_s")
              , .selectI64 (R "it_s") (R "allow_hash") (R "c1") (R "in_tag")
              , .selectI64 (R "it_sep") (R "is_sep") (R "c0") (R "it_s")
              , .selectI64 (R "it_next") (R "is_eol") (R "c0") (R "it_sep")
              , .selectI64 (R "tc_h") (R "allow_hash") (R "c0") (R "tc_u")
              , .selectI64 (R "tc_s") (R "is_sep") (R "c0") (R "tc_h")
              , .selectI64 (R "tc_next") (R "is_eol") (R "c0") (R "tc_s")
              , .selectI64 (R "lt_next") (R "is_eol") (R "c0") (R "lt_mid")
              , .selectI64 (R "cn_d") (R "add_dig") (R "cn_dig") (R "cur_num")
              , .selectI64 (R "cn_s") (R "is_sep") (R "c0") (R "cn_d")
              , .selectI64 (R "cn_next") (R "is_eol") (R "c0") (R "cn_s")
              , .selectI64 (R "hn_d") (R "add_dig") (R "c1") (R "has_num")
              , .selectI64 (R "hn_s") (R "is_sep") (R "c0") (R "hn_d")
              , .selectI64 (R "hn_next") (R "is_eol") (R "c0") (R "hn_s")
              , .selectI64 (R "nt_next") (R "is_eol") (R "c0") (R "ntok_mid")
              , .selectI64 (R "pl0_next") (R "is_nl") (R "c1") (R "past_l0")
              , .selectI64 (R "bc_next") (R "is_eol") (R "c0") (R "bad_ch_fin")
              , .selectI64 (R "sd_next") (R "is_eol") (R "c0") (R "seen_dot_mid")
              , .selectI64 (R "tp_next") (R "is_eol") (R "c0") (R "tp_mid")
              ]
          , .ops [.cmpi64 (R "want") .eq (R "done_next") (R "c0")]
          , .ifI64 (R "nch") (R "want")
              [.ops [.callI64 (R "nextbyte") "tlean_exp_get" [R "fp",R "use_stdin"]]]
              (R "nextbyte") [] (R "c0")
          ]
          [ R "it_next", R "tc_next", R "lt_next", R "cn_next", R "hn_next", R "nt_next"
          , R "pl0_next", R "bc_next", R "sd_next", R "tp_next", R "nsw_next", R "err_next", R "done_next", R "nch"
          ]
      ]
    retVal := .proj "ex" 11
  }

/-- Select NDJSON on the first nonblank opening brace. An invalid NDJSON
    document cannot fall back to the legacy checker. -/
def lowerTracePutByte : MLIRFunc :=
  { name := "tlean_trace_put_byte"
    params := [(R "st", .ptr), (R "pos", .i64), (R "ch", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "cBuf") K_TRACE_BUF
          , .constI64 (R "c1") 1
          , .constI64 (R "cMax") 480
          , .cmpi64 (R "ok") .ult (R "pos") (R "cMax")
          , .gepI64 (R "buf") (R "st") (R "cBuf")
          ]
      , .ifI64 (R "res") (R "ok")
          [ .ops
              [ .gepI8 (R "dst") (R "buf") (R "pos")
              , .trunci64to8 (R "b") (R "ch")
              , .storeI8Ptr (R "b") (R "dst")
              , .addi64 (R "nxt") (R "pos") (R "c1")
              ]
          ]
          (R "nxt")
          []
          (R "pos")
      ]
    retVal := R "res" }

def lowerTracePutU64 : MLIRFunc :=
  { name := "tlean_trace_put_u64"
    params := [(R "st", .ptr), (R "pos", .i64), (R "val", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c10") 10
          , .constI64 (R "c48") 48
          , .constI64 (R "cBuf") K_TRACE_BUF
          , .constI64 (R "cTmp") 256
          , .gepI64 (R "buf") (R "st") (R "cBuf")
          , .cmpi64 (R "is0") .eq (R "val") (R "c0")
          ]
      , .ifI64 (R "res") (R "is0")
          [ .ops [ .callI64 (R "p0") "tlean_trace_put_byte" [R "st", R "pos", R "c48"] ] ]
          (R "p0")
          [ .whileI64 "digits" [R "val", R "c0"] [R "cur", R "cnt"]
              [ .cmpi64 (R "go") .ugt (R "cur") (R "c0") ]
              (R "go")
              [R "bcur", R "bcnt"]
              [ .remui64 (R "d") (R "bcur") (R "c10")
              , .addi64 (R "dc") (R "d") (R "c48")
              , .addi64 (R "toff") (R "cTmp") (R "bcnt")
              , .gepI8 (R "tdst") (R "buf") (R "toff")
              , .trunci64to8 (R "tb") (R "dc")
              , .storeI8Ptr (R "tb") (R "tdst")
              , .divui64 (R "ncur") (R "bcur") (R "c10")
              , .addi64 (R "ncnt") (R "bcnt") (R "c1")
              ]
              [R "ncur", R "ncnt"]
          , .whileI64 "emit" [R "pos", .proj "digits" 1] [R "epos", R "ecnt"]
              [ .cmpi64 (R "ego") .ugt (R "ecnt") (R "c0") ]
              (R "ego")
              [R "bpos", R "becnt"]
              [ .subi64 (R "idx") (R "becnt") (R "c1")
              , .addi64 (R "soff") (R "cTmp") (R "idx")
              , .gepI8 (R "src") (R "buf") (R "soff")
              , .loadI8Ptr (R "sb") (R "src")
              , .extui8to64 (R "sch") (R "sb")
              , .callI64 (R "npos") "tlean_trace_put_byte" [R "st", R "bpos", R "sch"]
              ]
              [R "npos", R "idx"]
          ]
          (.proj "emit" 0)
      ]
    retVal := R "res" }

def lowerTracePutStr : MLIRFunc :=
  { name := "tlean_trace_put_str"
    params := [(R "st", .ptr), (R "pos", .i64), (R "sptr", .ptr)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          ]
      , .whileStmts "pstr" [R "pos", R "c0", R "c1"] [R "p", R "i", R "go"]
          [ .cmpi64 (R "cont") .eq (R "go") (R "c1") ]
          (R "cont")
          [R "bp", R "bi", R "bgo"]
          [ .ops
              [ .gepI8 (R "sp") (R "sptr") (R "bi")
              , .loadI8Ptr (R "b") (R "sp")
              , .extui8to64 (R "ch") (R "b")
              , .cmpi64 (R "nz") .ugt (R "ch") (R "c0")
              , .selectI64 (R "ngo") (R "nz") (R "c1") (R "c0")
              , .addi64 (R "ni") (R "bi") (R "c1")
              ]
          , .ifI64 (R "np") (R "nz")
              [ .ops [ .callI64 (R "p1") "tlean_trace_put_byte" [R "st", R "bp", R "ch"] ] ]
              (R "p1")
              []
              (R "bp")
          ]
          [R "np", R "ni", R "ngo"]
      ]
    retVal := .proj "pstr" 0 }

def lowerTraceFlush : MLIRFunc :=
  { name := "tlean_trace_flush"
    params := [(R "st", .ptr), (R "len", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "cBuf") K_TRACE_BUF
          , .gepI64 (R "buf") (R "st") (R "cBuf")
          , .addrOf (R "p_err") "str_dev_stderr"
          , .addrOf (R "p_w") "str_w"
          , .callExtern (R "fp") "fopen" [R "p_err", R "p_w"] [.ptr, .ptr] .ptr
          , .nullPtr (R "np")
          , .ptrNe (R "ok") (R "fp") (R "np")
          ]
      , .ifI64 (R "rc") (R "ok")
          [ .whileStmts "fl" [R "c0"] [R "i"]
              [ .cmpi64 (R "go") .ult (R "i") (R "len") ]
              (R "go")
              [R "bi"]
              [ .ops
                  [ .gepI8 (R "sp") (R "buf") (R "bi")
                  , .loadI8Ptr (R "b") (R "sp")
                  , .extui8to64 (R "ch64") (R "b")
                  , .trunci64to32 (R "ch32") (R "ch64")
                  , .callExtern (R "pc") "fputc" [R "ch32", R "fp"] [.i32, .ptr] .i32
                  , .addi64 (R "ni") (R "bi") (R "c1")
                  ]
              ]
              [R "ni"]
          , .ops [ .callExtern (R "fcl") "fclose" [R "fp"] [.ptr] .i32 ]
          ]
          (R "c0")
          []
          (R "c0")
      ]
    retVal := R "rc" }

def lowerTraceRejectKDef : MLIRFunc :=
  { name := "tlean_trace_reject_kdef"
    params :=
      [ (R "st", .ptr), (R "nameId", .i64), (R "dty", .i64), (R "dtg", .i64)
      , (R "dv", .i64), (R "deq", .i64), (R "kerr", .i64)
      ]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .constI64 (R "nl") 10
      , .addrOf (R "s0") "str_tr_kdef"
      , .callI64 (R "p0") "tlean_trace_put_str" [R "st", R "c0", R "s0"]
      , .callI64 (R "p1") "tlean_trace_put_u64" [R "st", R "p0", R "nameId"]
      , .addrOf (R "s1") "str_tr_dty"
      , .callI64 (R "p2") "tlean_trace_put_str" [R "st", R "p1", R "s1"]
      , .callI64 (R "p3") "tlean_trace_put_u64" [R "st", R "p2", R "dty"]
      , .addrOf (R "s2") "str_tr_dtg"
      , .callI64 (R "p4") "tlean_trace_put_str" [R "st", R "p3", R "s2"]
      , .callI64 (R "p5") "tlean_trace_put_u64" [R "st", R "p4", R "dtg"]
      , .addrOf (R "s3") "str_tr_dv"
      , .callI64 (R "p6") "tlean_trace_put_str" [R "st", R "p5", R "s3"]
      , .callI64 (R "p7") "tlean_trace_put_u64" [R "st", R "p6", R "dv"]
      , .addrOf (R "s4") "str_tr_deq"
      , .callI64 (R "p8") "tlean_trace_put_str" [R "st", R "p7", R "s4"]
      , .callI64 (R "p9") "tlean_trace_put_u64" [R "st", R "p8", R "deq"]
      , .addrOf (R "s5") "str_tr_kerr"
      , .callI64 (R "p10") "tlean_trace_put_str" [R "st", R "p9", R "s5"]
      , .callI64 (R "p11") "tlean_trace_put_u64" [R "st", R "p10", R "kerr"]
      , .callI64 (R "p12") "tlean_trace_put_byte" [R "st", R "p11", R "nl"]
      , .callI64 (R "rc") "tlean_trace_flush" [R "st", R "p12"]
      ]
    stmts := []
    retVal := R "c0" }

def lowerExportHeapTrace : MLIRFunc :=
  { name := "tlean_check_export_heap_trace"
    params := [(R "fp", .ptr), (R "use_stdin", .i64), (R "st", .ptr), (R "trace", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c9") 9
          , .constI64 (R "c13") 13
          , .constI64 (R "c32") 32
          , .constI64 (R "brace") 123
          , .nullPtr (R "null")
          , .ptrNe (R "alloc") (R "st") (R "null")
          , .cmpi64 (R "us1") .eq (R "use_stdin") (R "c1")
          ]
      , .ifI64 (R "checked") (R "alloc")
          [ .ops
              ([ .callI64 (R "init") "tlean_k_init" [R "st"] ] ++
               stStoreArrE OFF_EXP_U_DEF (R "c0") (R "c1") 10 ++
               stStoreConstE K_TRACE_REJECT (R "trace") 20)
          , .whileI64 "look" [R "c1",R "c0"] [R "more",R "last"]
              [.cmpi64 (R "reading") .eq (R "more") (R "c1")] (R "reading")
              [R "was_space",R "prev"]
              [ .callI64 (R "ch") "tlean_exp_get" [R "fp",R "use_stdin"]
              , .cmpi64 (R "space") .eq (R "ch") (R "c32")
              , .cmpi64 (R "tab") .eq (R "ch") (R "c9")
              , .cmpi64 (R "cr") .eq (R "ch") (R "c13")
              , .ori1 (R "blank") (R "space") (R "tab")
              , .ori1 (R "white") (R "blank") (R "cr")
              , .selectI64 (R "again") (R "white") (R "c1") (R "c0") ]
              [R "again",R "ch"]
          , .ops [.cmpi64 (R "json") .eq (.proj "look" 1) (R "brace")]
          , .ifI64 (R "result") (R "json")
              [.ops [.callI64 (R "jr") "tlean_nd_stream" [R "st",R "fp",R "use_stdin"]]]
              (R "jr")
              [.ops [.callI64 (R "lr") "tlean_exp_legacy" [R "st",R "fp",R "use_stdin",.proj "look" 1]]]
              (R "lr")
          , .ifI64 (R "final_rc") (R "us1")
              [] (R "result")
              [ .ops
                  [ .callExtern (R "fe") "ferror" [R "fp"] [.ptr] .i32
                  , .constI32 (R "rc0") 0
                  , .cmpi32 (R "fe_ok") .eq (R "fe") (R "rc0")
                  , .selectI64 (R "fout") (R "fe_ok") (R "result") (R "c2")
                  ]
              ] (R "fout")
          ] (R "final_rc")
          [] (R "c2")
      ]
    retVal := R "checked"
  }

def lowerExportHeapBody : MLIRFunc :=
  { name := "tlean_check_export_heap"
    params := [(R "fp", .ptr), (R "use_stdin", .i64), (R "st", .ptr)]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .callI64 (R "rc") "tlean_check_export_heap_trace" [R "fp", R "use_stdin", R "st", R "c0"]
      ]
    stmts := []
    retVal := R "rc" }

def lowerTraceRejectExp : MLIRFunc :=
  { name := "tlean_trace_reject_exp"
    params :=
      [ (R "st", .ptr), (R "lineTag", .i64), (R "ntok", .i64)
      , (R "t0", .i64), (R "t1", .i64), (R "t2", .i64), (R "kerr", .i64)
      ]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .constI64 (R "nl") 10
      , .addrOf (R "s0") "str_tr_decl"
      , .callI64 (R "p0") "tlean_trace_put_str" [R "st", R "c0", R "s0"]
      , .callI64 (R "p1") "tlean_trace_put_u64" [R "st", R "p0", R "lineTag"]
      , .addrOf (R "s1") "str_tr_nameid"
      , .callI64 (R "p2") "tlean_trace_put_str" [R "st", R "p1", R "s1"]
      , .callI64 (R "p3") "tlean_trace_put_u64" [R "st", R "p2", R "t0"]
      , .addrOf (R "s2") "str_tr_mode"
      , .callI64 (R "p4") "tlean_trace_put_str" [R "st", R "p3", R "s2"]
      , .callI64 (R "p5") "tlean_trace_put_u64" [R "st", R "p4", R "ntok"]
      , .addrOf (R "s3") "str_tr_dty"
      , .callI64 (R "p6") "tlean_trace_put_str" [R "st", R "p5", R "s3"]
      , .callI64 (R "p7") "tlean_trace_put_u64" [R "st", R "p6", R "t1"]
      , .addrOf (R "s4") "str_tr_dv"
      , .callI64 (R "p8") "tlean_trace_put_str" [R "st", R "p7", R "s4"]
      , .callI64 (R "p9") "tlean_trace_put_u64" [R "st", R "p8", R "t2"]
      , .addrOf (R "s5") "str_tr_kerr"
      , .callI64 (R "p10") "tlean_trace_put_str" [R "st", R "p9", R "s5"]
      , .callI64 (R "p11") "tlean_trace_put_u64" [R "st", R "p10", R "kerr"]
      , .callI64 (R "p12") "tlean_trace_put_byte" [R "st", R "p11", R "nl"]
      , .callI64 (R "rc") "tlean_trace_flush" [R "st", R "p12"]
      ]
    stmts := []
    retVal := R "c0" }

/-- Select the Linux mapping ABI only after a successful platform query.
    Other hosts use the zero-filled allocator. -/
def lowerExportHost : MLIRFunc :=
  { name := "tlean_export_linux"
    params := []
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "sz") 4096
          , .constI64 (R "zero") 0, .constI64 (R "one") 1
          , .constI32 (R "z") 0, .nullPtr (R "null")
          , .callExtern (R "buf") "calloc" [R "one",R "sz"] [.i64,.i64] .ptr
          , .ptrNe (R "live") (R "buf") (R "null") ]
      , .ifI64 (R "platform") (R "live")
          [ .ops
              [ .callExtern (R "u") "uname" [R "buf"] [.ptr] .i32
              , .cmpi32 (R "ok") .eq (R "u") (R "z") ]
          , .ifI64 (R "os") (R "ok")
              [ .ops
                  [ .addrOf (R "linux") "ndLinux"
                  , .callExtern (R "cmp") "strcmp" [R "buf",R "linux"] [.ptr,.ptr] .i32
                  , .cmpi32 (R "isLinux") .eq (R "cmp") (R "z")
                  , .selectI64 (R "value") (R "isLinux") (R "one") (R "zero") ] ]
              (R "value") [] (R "zero")
          , .ops [.callVoidExtern "free" [R "buf"] [.ptr]] ]
          (R "os") [] (R "zero") ]
    retVal := R "platform" }

/-- Map the sparse columns privately. A failed mapping or failed release
    cannot yield a successful check. The reader rejects a null pointer. -/
def lowerExportFullStreamTrace : MLIRFunc :=
  { name := "tlean_check_export_full_stream_trace"
    params := [(R "fp", .ptr), (R "use_stdin", .i64), (R "trace", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "zero") 0
          , .constI64 (R "one") 1
          , .constI64 (R "error") 2
          , .constI64 (R "bytes") (PACKED_HEAP_WORDS * 8)
          , .callI64 (R "host") "tlean_export_linux" []
          , .cmpi64 (R "linux") .eq (R "host") (R "one") ]
      , .ifI64 (R "verdict") (R "linux")
          [ .ops
              [ .nullPtr (R "null")
              , .constI32 (R "prot") ndMapProtection
              , .constI32 (R "flags") ndMapFlags
              , .constI32 (R "fd") 4294967295
              , .constI64 (R "failed") 18446744073709551615
              , .callExtern (R "mapped") "mmap"
                  [R "null",R "bytes",R "prot",R "flags",R "fd",R "zero"]
                  [.ptr,.i64,.i32,.i32,.i32,.i64] .ptr
              , .ptrToI64 (R "addr") (R "mapped")
              , .cmpi64 (R "ok") .ult (R "addr") (R "failed") ]
          , .ifI64 (R "status") (R "ok")
              [ .ops
                  [ .callI64 (R "reader") "tlean_check_export_heap_trace" [R "fp",R "use_stdin",R "mapped",R "trace"]
                  , .callExtern (R "release") "munmap" [R "mapped",R "bytes"] [.ptr,.i64] .i32
                  , .constI32 (R "z") 0
                  , .cmpi32 (R "released") .eq (R "release") (R "z")
                  , .selectI64 (R "result") (R "released") (R "reader") (R "error") ] ]
              (R "result") [] (R "error") ]
          (R "status")
          [ .ops
              [ .callExtern (R "st") "calloc" [R "one",R "bytes"] [.i64,.i64] .ptr
              , .callI64 (R "fallback") "tlean_check_export_heap_trace" [R "fp",R "use_stdin",R "st",R "trace"]
              , .callVoidExtern "free" [R "st"] [.ptr] ] ]
          (R "fallback") ]
    retVal := R "verdict" }

def lowerExportFullStream : MLIRFunc :=
  { name := "tlean_check_export_full_stream"
    params := [(R "fp", .ptr), (R "use_stdin", .i64)]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .callI64 (R "rc") "tlean_check_export_full_stream_trace" [R "fp", R "use_stdin", R "c0"]
      ]
    stmts := []
    retVal := R "rc" }

/-- Check a `.export` file via `@tlean_check_export_full_stream_trace`. -/
def lowerExportFullFileTrace : MLIRFunc :=
  { name := "tlean_check_export_full_file_trace"
    params := [(R "path", .ptr), (R "trace", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .addrOf (R "p_rb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "p_rb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "is_null") (R "fp") (R "np")
          , .constI64 (R "c0") 0
          , .constI64 (R "c2") 2
          ]
      , .ifI64 (R "res") (R "is_null")
          []
          (R "c2")
          [ .ops
              [ .callI64 (R "rc") "tlean_check_export_full_stream_trace" [R "fp", R "c0", R "trace"]
              , .callExtern (R "fc") "fclose" [R "fp"] [.ptr] .i32
              ]
          ]
          (R "rc")
      ]
    retVal := R "res"
  }

/-- Check a `.export` file via `@tlean_check_export_full_stream`. -/
def lowerExportFullFile : MLIRFunc :=
  { name := "tlean_check_export_full_file"
    params := [(R "path", .ptr)]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .callI64 (R "rc") "tlean_check_export_full_file_trace" [R "path", R "c0"]
      ]
    stmts := []
    retVal := R "rc"
  }

/-- Check `.export` from stdin via `@tlean_check_export_full_stream_trace`. -/
def lowerExportFullStdinTrace : MLIRFunc :=
  { name := "tlean_check_export_full_stdin_trace"
    params := [(R "trace", .i64)]
    retTy := .i64
    ops :=
      [ .nullPtr (R "np")
      , .constI64 (R "c1") 1
      , .callI64 (R "rc") "tlean_check_export_full_stream_trace" [R "np", R "c1", R "trace"]
      ]
    retVal := R "rc"
  }

/-- Check `.export` from stdin via `@tlean_check_export_full_stream`. -/
def lowerExportFullStdin : MLIRFunc :=
  { name := "tlean_check_export_full_stdin"
    params := []
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .callI64 (R "rc") "tlean_check_export_full_stdin_trace" [R "c0"]
      ]
    stmts := []
    retVal := R "rc"
  }

def exportLowerFuncs : List MLIRFunc :=
  [ lowerExportFullLine
  , lowerExportGet
  , lowerExportLegacyStream
  , lowerTracePutByte
  , lowerTracePutU64
  , lowerTracePutStr
  , lowerTraceFlush
  , lowerTraceRejectKDef
  , lowerTraceRejectExp
  , lowerExportHeapTrace
  , lowerExportHeapBody
  , lowerExportHost
  , lowerExportFullStreamTrace
  , lowerExportFullStream
  , lowerExportFullFileTrace
  , lowerExportFullFile
  , lowerExportFullStdinTrace
  , lowerExportFullStdin
  ]

end Titanium.Codegen
