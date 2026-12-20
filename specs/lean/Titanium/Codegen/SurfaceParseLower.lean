import Titanium.Codegen.SurfaceLower

namespace Titanium.Codegen

/-- Each reader reserves one extra byte to distinguish a full input from overflow. -/
def surfaceSourceBytes : Nat := 1048576

private def R (s : String) : Reg := Reg.named s

private def stLoadSP (dst : Reg) (idx : Nat) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 1)) (R "st") (Reg.tmp tid)
  , .loadI64Ptr dst (Reg.tmp (tid + 1))
  ]

private def stStoreSP (idx : Nat) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 1)) (R "st") (Reg.tmp tid)
  , .storeI64Ptr val (Reg.tmp (tid + 1))
  ]

private def stLoadSPArr (dst : Reg) (baseOff : Nat) (idx : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) baseOff
  , .addi64 (Reg.tmp (tid + 1)) (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 2)) (R "st") (Reg.tmp (tid + 1))
  , .loadI64Ptr dst (Reg.tmp (tid + 2))
  ]

private def stStoreSPArr (baseOff : Nat) (idx : Reg) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) baseOff
  , .addi64 (Reg.tmp (tid + 1)) (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 2)) (R "st") (Reg.tmp (tid + 1))
  , .storeI64Ptr val (Reg.tmp (tid + 2))
  ]

private def bumpZonkGen (tid : Nat) : List MLIROp :=
  stLoadSP (.tmp tid) K_ZONK_GEN (tid + 1) ++
  [ .constI64 (.tmp (tid + 4)) 1
  , .addi64 (.tmp (tid + 5)) (.tmp tid) (.tmp (tid + 4))
  ] ++
  stStoreSP K_ZONK_GEN (.tmp (tid + 5)) (tid + 6)

/-- `@tlean_surf_sort_level(%st, %e) -> i64` -/
def lowerSurfSortLevel : MLIRFunc :=
  { name := "tlean_surf_sort_level"
  , params := [(R "st", .ptr), (R "e", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128
           , .callI64 (R "ty") "tlean_surf_infer_m" [R "st", R "e", R "f32"]
           , .cmpi64 (R "ty_nz") .ugt (R "ty") (R "c0")
           , .callI64 (R "tyw") "tlean_k_whnf" [R "st", R "ty", R "f32"]
           ] ++
           stLoadSPArr (R "tg") OFF_E_TAG (R "tyw") 10 ++
           stLoadSPArr (R "lv") OFF_E_A (R "tyw") 20 ++
           [ .cmpi64 (R "is_srt") .eq (R "tg") (R "c1")
           , .andi1 (R "ok") (R "ty_nz") (R "is_srt")
           ])
      , .ifI64 (R "res") (R "ok")
          []
          (R "lv")
          [ .ops (stStoreSP S_ERR (R "c1") 30) ]
          (R "c0")
      ]
  }

/-- `@tlean_surf_can_start_atom(%k) -> i64` -/
def lowerSurfCanStartAtom : MLIRFunc :=
  { name := "tlean_surf_can_start_atom"
  , params := [(R "k", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c20") 20
          , .constI64 (R "c21") 21
          , .constI64 (R "c22") 22
          , .constI64 (R "c30") 30
          , .constI64 (R "c56") 56
          , .constI64 (R "c57") 57
          , .constI64 (R "c62") 62
          , .constI64 (R "c65") 65
          , .constI64 (R "c75") 75
          , .constI64 (R "c83") 83
          , .constI64 (R "c85") 85
          , .cmpi64 (R "k1") .eq (R "k") (R "c1")
          , .cmpi64 (R "k2") .eq (R "k") (R "c2")
          , .cmpi64 (R "k3") .eq (R "k") (R "c3")
          , .cmpi64 (R "k20") .eq (R "k") (R "c20")
          , .cmpi64 (R "k21") .eq (R "k") (R "c21")
          , .cmpi64 (R "k22") .eq (R "k") (R "c22")
          , .cmpi64 (R "k30") .eq (R "k") (R "c30")
          , .cmpi64 (R "k56") .eq (R "k") (R "c56")
          , .cmpi64 (R "k57") .eq (R "k") (R "c57")
          , .cmpi64 (R "k62") .eq (R "k") (R "c62")
          , .cmpi64 (R "k65") .eq (R "k") (R "c65")
          , .cmpi64 (R "k75") .eq (R "k") (R "c75")
          , .cmpi64 (R "k83") .eq (R "k") (R "c83")
          , .cmpi64 (R "k85") .eq (R "k") (R "c85")
          , .ori1 (R "o1") (R "k1") (R "k2")
          , .ori1 (R "o2") (R "k3") (R "k20")
          , .ori1 (R "o3") (R "k21") (R "k22")
          , .ori1 (R "o4") (R "k56") (R "k57")
          , .ori1 (R "o5") (R "k62") (R "k65")
          , .ori1 (R "o6") (R "k83") (R "k85")
          , .ori1 (R "o12") (R "o1") (R "o2")
          , .ori1 (R "o34") (R "o3") (R "k30")
          , .ori1 (R "o45") (R "o4") (R "o5")
          , .ori1 (R "o456") (R "o45") (R "k75")
          , .ori1 (R "o4567") (R "o456") (R "o6")
          , .ori1 (R "o1234") (R "o12") (R "o34")
          , .ori1 (R "other") (R "o1234") (R "o4567")
          , .constI64 (R "brace") 32
          , .cmpi64 (R "set") .eq (R "k") (R "brace")
          , .constI64 (R "left") 101
          , .cmpi64 (R "bracket") .eq (R "k") (R "left")
          , .ori1 (R "braceOrBracket") (R "bracket") (R "set")
          , .ori1 (R "ok") (R "other") (R "braceOrBracket")
          , .selectI64 (R "res") (R "ok") (R "c1") (R "c0")
          ]
      ]
  }

def S_NO_IMPL : Nat := 77700031
def OFF_S_IAP_SCRATCH : Nat := 77771000

/-- `@tlean_surf_mvar_alloc(%st, %ty, %is_inst) -> i64` -/
def lowerSurfMVarAlloc : MLIRFunc :=
  { name := "tlean_surf_mvar_alloc"
  , params := [(R "st", .ptr), (R "ty", .i64), (R "is_inst", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "cap") S_MVAR_CAP
           , .constI64 (R "base") S_MVAR_BASE
           ] ++
           stLoadSP (R "id") S_NMVAR 10 ++
           [ .cmpi64 (R "ok") .ult (R "id") (R "cap") ])
      , .ifI64 (R "res") (R "ok")
          [ .ops
              ([ .addi64 (R "nid") (R "id") (R "c1") ] ++
               stStoreSP S_NMVAR (R "nid") 20 ++
               stStoreSPArr OFF_S_MVAR_VAL (R "id") (R "c0") 30 ++
               stStoreSPArr OFF_S_MVAR_TY (R "id") (R "ty") 40 ++
               stStoreSPArr OFF_S_MVAR_INST (R "id") (R "is_inst") 50 ++
               stLoadSP (R "mv_nloc") S_NLOC 70 ++
               stStoreSPArr OFF_S_MVAR_NLOC (R "id") (R "mv_nloc") 80 ++
               [ .addi64 (R "cid") (R "base") (R "id")
               , .callI64 (R "mv") "tlean_k_alloc_e" [R "st", R "c2", R "cid", R "c0", R "c0"]
               ])
          ]
          (R "mv")
          [ .ops (stStoreSP S_ERR (R "c1") 60) ]
          (R "c0")
      ]
  }

/-- `@tlean_surf_mvar_deref(%st, %e, %fuel) -> i64` -/
def lowerSurfMVarDeref : MLIRFunc :=
  { name := "tlean_surf_mvar_deref"
  , params := [(R "st", .ptr), (R "e", .i64), (R "fuel", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "base") S_MVAR_BASE
          , .constI64 (R "bend") (S_MVAR_BASE + S_MVAR_CAP)
          ]
      , .whileI64 "md" [R "e", R "fuel"]
          [R "cur", R "f"]
          ([ .cmpi64 (R "fg0") .ugt (R "f") (R "c0")
           , .cmpi64 (R "cg0") .ugt (R "cur") (R "c0")
           ] ++
           stLoadSPArr (R "tg") OFF_E_TAG (R "cur") 10 ++
           stLoadSPArr (R "a") OFF_E_A (R "cur") 20 ++
           [ .cmpi64 (R "is_c") .eq (R "tg") (R "c2")
           , .cmpi64 (R "ge_b") .ult (R "a") (R "base")
           , .selectI64 (R "ge_bi") (R "ge_b") (R "c0") (R "c1")
           , .cmpi64 (R "ge_ok") .eq (R "ge_bi") (R "c1")
           , .cmpi64 (R "lt_e") .ult (R "a") (R "bend")
           , .andi1 (R "rng1") (R "is_c") (R "ge_ok")
           , .andi1 (R "is_mv") (R "rng1") (R "lt_e")
           , .subi64 (R "raw_id") (R "a") (R "base")
           , .selectI64 (R "safe_id") (R "is_mv") (R "raw_id") (R "c0")
           ] ++
           stLoadSPArr (R "mv_val") OFF_S_MVAR_VAL (R "safe_id") 30 ++
           [ .cmpi64 (R "has_v") .ugt (R "mv_val") (R "c0")
           , .andi1 (R "go1") (R "fg0") (R "cg0")
           , .andi1 (R "go2") (R "is_mv") (R "has_v")
           , .andi1 (R "go") (R "go1") (R "go2")
           ])
          (R "go")
          [R "bcur", R "bf"]
          (stLoadSPArr (R "ba") OFF_E_A (R "bcur") 40 ++
           [ .subi64 (R "bid") (R "ba") (R "base") ] ++
           stLoadSPArr (R "nval") OFF_S_MVAR_VAL (R "bid") 50 ++
           [ .subi64 (R "bf1") (R "bf") (R "c1") ])
          [R "nval", R "bf1"]
      , .ops [ .addi64 (R "res") (.proj "md" 0) (R "c0") ]
      ]
  }

/-- `@tlean_surf_mvar_deref_ctx(%st, %e, %cur_nloc, %fuel) -> i64` (lifts assigned mvar values from allocation depth to `cur_nloc`) -/
def lowerSurfMVarDerefCtx : MLIRFunc :=
  { name := "tlean_surf_mvar_deref_ctx"
  , params := [(R "st", .ptr), (R "e", .i64), (R "cur_nloc", .i64), (R "fuel", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "f32") 32
          , .constI64 (R "f512_md") 512
          , .constI64 (R "base") S_MVAR_BASE
          , .constI64 (R "bend") (S_MVAR_BASE + S_MVAR_CAP)
          ]
      , .whileStmts "mdc" [R "e", R "fuel"]
          [R "cur", R "f"]
          ([ .cmpi64 (R "fg0") .ugt (R "f") (R "c0")
           , .cmpi64 (R "cg0") .ugt (R "cur") (R "c0")
           ] ++
           stLoadSPArr (R "tg") OFF_E_TAG (R "cur") 10 ++
           stLoadSPArr (R "a") OFF_E_A (R "cur") 20 ++
           [ .cmpi64 (R "is_c") .eq (R "tg") (R "c2")
           , .cmpi64 (R "ge_b") .ult (R "a") (R "base")
           , .selectI64 (R "ge_bi") (R "ge_b") (R "c0") (R "c1")
           , .cmpi64 (R "ge_ok") .eq (R "ge_bi") (R "c1")
           , .cmpi64 (R "lt_e") .ult (R "a") (R "bend")
           , .andi1 (R "rng1") (R "is_c") (R "ge_ok")
           , .andi1 (R "is_mv") (R "rng1") (R "lt_e")
           , .subi64 (R "raw_id") (R "a") (R "base")
           , .selectI64 (R "safe_id") (R "is_mv") (R "raw_id") (R "c0")
           ] ++
           stLoadSPArr (R "mv_val") OFF_S_MVAR_VAL (R "safe_id") 30 ++
           [ .cmpi64 (R "has_v") .ugt (R "mv_val") (R "c0")
           , .andi1 (R "go1") (R "fg0") (R "cg0")
           , .andi1 (R "go2") (R "is_mv") (R "has_v")
           , .andi1 (R "go") (R "go1") (R "go2")
           ])
          (R "go")
          [R "bcur", R "bf"]
          [ .ops
              (stLoadSPArr (R "ba") OFF_E_A (R "bcur") 40 ++
               [ .subi64 (R "bid") (R "ba") (R "base") ] ++
               stLoadSPArr (R "nval0") OFF_S_MVAR_VAL (R "bid") 50 ++
               stLoadSPArr (R "mv_nl") OFF_S_MVAR_NLOC (R "bid") 60 ++
               [ .cmpi64 (R "need_lift") .ult (R "mv_nl") (R "cur_nloc")
               , .subi64 (R "bf1") (R "bf") (R "c1")
               ])
          , .ifI64 (R "nval") (R "need_lift")
              [ .ops
                  [ .subi64 (R "dl") (R "cur_nloc") (R "mv_nl")
                  , .callI64 (R "lv") "tlean_k_e_lift" [R "st", R "nval0", R "c0", R "dl", R "f512_md"]
                  ]
              ]
              (R "lv")
              []
              (R "nval0")
          ]
          [R "nval", R "bf1"]
      , .ops [ .addi64 (R "res") (.proj "mdc" 0) (R "c0") ]
      ]
  }

/-- `@tlean_surf_e_lower(%st, %e, %cutoff, %delta, %target_nloc, %fuel) -> i64` (lowers free BVars `>= cutoff` by `delta`; `0` if an out-of-scope BVar or deeper unassigned mvar escapes) -/
def lowerSurfELower : MLIRFunc :=
  { name := "tlean_surf_e_lower"
  , params := [(R "st", .ptr), (R "e", .i64), (R "cutoff", .i64), (R "delta", .i64), (R "target_nloc", .i64), (R "fuel", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .constI64 (R "base") S_MVAR_BASE
          , .constI64 (R "bend") (S_MVAR_BASE + S_MVAR_CAP)
          , .cmpi64 (R "f_ok") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "e_ok") .ugt (R "e") (R "c0")
          , .andi1 (R "go") (R "f_ok") (R "e_ok")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1") ] ++
               stLoadSPArr (R "tg") OFF_E_TAG (R "e") 10 ++
               stLoadSPArr (R "a") OFF_E_A (R "e") 20 ++
               stLoadSPArr (R "b") OFF_E_B (R "e") 30 ++
               stLoadSPArr (R "c") OFF_E_C (R "e") 40 ++
               [ .cmpi64 (R "is_0") .eq (R "tg") (R "c0")
               , .cmpi64 (R "is_2") .eq (R "tg") (R "c2")
               , .cmpi64 (R "is_3") .eq (R "tg") (R "c3")
               , .cmpi64 (R "is_4") .eq (R "tg") (R "c4")
               , .cmpi64 (R "is_5") .eq (R "tg") (R "c5")
               , .cmpi64 (R "is_6") .eq (R "tg") (R "c6")
               , .cmpi64 (R "is_9") .eq (R "tg") (R "c9")
               , .ori1 (R "o34") (R "is_3") (R "is_4")
               , .ori1 (R "is_bin") (R "o34") (R "is_5")
               , .ori1 (R "is_bnd") (R "is_4") (R "is_5")
               ])
          , .ifI64 (R "r_bv") (R "is_0")
              [ .ops
                  [ .cmpi64 (R "lt_cut") .ult (R "a") (R "cutoff")
                  , .addi64 (R "cd") (R "cutoff") (R "delta")
                  , .cmpi64 (R "lt_cd") .ult (R "a") (R "cd")
                  ]
              , .ifI64 (R "rbv_res") (R "lt_cut")
                  [] (R "e")
                  [ .ifI64 (R "rbv_hi") (R "lt_cd")
                      [] (R "c0")
                      [ .ops
                          [ .subi64 (R "na_bv") (R "a") (R "delta")
                          , .callI64 (R "ebv") "tlean_k_alloc_e" [R "st", R "c0", R "na_bv", R "c0", R "c0"]
                          ]
                      ]
                      (R "ebv")
                  ]
                  (R "rbv_hi")
              ]
              (R "rbv_res")
              [ .ifI64 (R "r_c") (R "is_2")
                  [ .ops
                      [ .cmpi64 (R "ge_b") .ult (R "a") (R "base")
                      , .selectI64 (R "ge_bi") (R "ge_b") (R "c0") (R "c1")
                      , .cmpi64 (R "ge_ok") .eq (R "ge_bi") (R "c1")
                      , .cmpi64 (R "lt_e") .ult (R "a") (R "bend")
                      , .andi1 (R "is_mv") (R "ge_ok") (R "lt_e")
                      ]
                  , .ifI64 (R "rmv_res") (R "is_mv")
                      [ .ops
                          ([ .subi64 (R "mid") (R "a") (R "base") ] ++
                           stLoadSPArr (R "m_nl") OFF_S_MVAR_NLOC (R "mid") 50 ++
                           stLoadSPArr (R "m_v") OFF_S_MVAR_VAL (R "mid") 60 ++
                           [ .cmpi64 (R "m_deep") .ugt (R "m_nl") (R "target_nloc")
                           , .cmpi64 (R "m_hasv") .ugt (R "m_v") (R "c0")
                           ])
                      , .ifI64 (R "rmvd") (R "m_deep")
                          [ .ifI64 (R "rmvv") (R "m_hasv")
                              [ .ops
                                  [ .subi64 (R "mdel") (R "m_nl") (R "target_nloc")
                                  , .callI64 (R "mlw") "tlean_surf_e_lower" [R "st", R "m_v", R "c0", R "mdel", R "target_nloc", R "f1"]
                                  ]
                              ]
                              (R "mlw")
                              [] (R "c0")
                          ]
                          (R "rmvv")
                          [] (R "e")
                      ]
                      (R "rmvd")
                      [] (R "e")
                  ]
                  (R "rmv_res")
                  [ .ifI64 (R "r_bin") (R "is_bin")
                      [ .ops
                          [ .callI64 (R "na") "tlean_surf_e_lower" [R "st", R "a", R "cutoff", R "delta", R "target_nloc", R "f1"]
                          , .cmpi64 (R "na_ok") .ugt (R "na") (R "c0")
                          , .selectI64 (R "bc") (R "is_bnd") (R "c1") (R "c0")
                          , .addi64 (R "cut_b") (R "cutoff") (R "bc")
                          ]
                      , .ifI64 (R "rbin1") (R "na_ok")
                          [ .ops
                              [ .callI64 (R "nb") "tlean_surf_e_lower" [R "st", R "b", R "cut_b", R "delta", R "target_nloc", R "f1"]
                              , .cmpi64 (R "nb_ok") .ugt (R "nb") (R "c0")
                              , .cmpi64 (R "ea") .eq (R "na") (R "a")
                              , .cmpi64 (R "eb") .eq (R "nb") (R "b")
                              , .andi1 (R "same") (R "ea") (R "eb")
                              ]
                          , .ifI64 (R "rbin2") (R "nb_ok")
                              [ .ifI64 (R "rbin3") (R "same")
                                  [] (R "e")
                                  [ .ops [ .callI64 (R "ne") "tlean_k_alloc_e" [R "st", R "tg", R "na", R "nb", R "c0"] ] ]
                                  (R "ne")
                              ]
                              (R "rbin3")
                              [] (R "c0")
                          ]
                          (R "rbin2")
                          [] (R "c0")
                      ]
                      (R "rbin1")
                      [ .ifI64 (R "r_let") (R "is_6")
                          [ .ops
                              [ .addi64 (R "cut1") (R "cutoff") (R "c1")
                              , .callI64 (R "la") "tlean_surf_e_lower" [R "st", R "a", R "cutoff", R "delta", R "target_nloc", R "f1"]
                              , .callI64 (R "lb") "tlean_surf_e_lower" [R "st", R "b", R "cutoff", R "delta", R "target_nloc", R "f1"]
                              , .callI64 (R "lc") "tlean_surf_e_lower" [R "st", R "c", R "cut1", R "delta", R "target_nloc", R "f1"]
                              , .cmpi64 (R "la_ok") .ugt (R "la") (R "c0")
                              , .cmpi64 (R "lb_ok") .ugt (R "lb") (R "c0")
                              , .cmpi64 (R "lc_ok") .ugt (R "lc") (R "c0")
                              , .andi1 (R "l12") (R "la_ok") (R "lb_ok")
                              , .andi1 (R "lok") (R "l12") (R "lc_ok")
                              , .cmpi64 (R "ela") .eq (R "la") (R "a")
                              , .cmpi64 (R "elb") .eq (R "lb") (R "b")
                              , .cmpi64 (R "elc") .eq (R "lc") (R "c")
                              , .andi1 (R "sl1") (R "ela") (R "elb")
                              , .andi1 (R "sl2") (R "sl1") (R "elc")
                              ]
                          , .ifI64 (R "rl1") (R "lok")
                              [ .ifI64 (R "rl2") (R "sl2")
                                  [] (R "e")
                                  [ .ops [ .callI64 (R "nle") "tlean_k_alloc_e" [R "st", R "c6", R "la", R "lb", R "lc"] ] ]
                                  (R "nle")
                              ]
                              (R "rl2")
                              [] (R "c0")
                          ]
                          (R "rl1")
                          [ .ifI64 (R "r_pj") (R "is_9")
                              [ .ops
                                  [ .callI64 (R "pc") "tlean_surf_e_lower" [R "st", R "c", R "cutoff", R "delta", R "target_nloc", R "f1"]
                                  , .cmpi64 (R "pc_ok") .ugt (R "pc") (R "c0")
                                  , .cmpi64 (R "epc") .eq (R "pc") (R "c")
                                  ]
                              , .ifI64 (R "rp1") (R "pc_ok")
                                  [ .ifI64 (R "rp2") (R "epc")
                                      [] (R "e")
                                      [ .ops [ .callI64 (R "npe") "tlean_k_alloc_e" [R "st", R "c9", R "a", R "b", R "pc"] ] ]
                                      (R "npe")
                                  ]
                                  (R "rp2")
                                  [] (R "c0")
                              ]
                              (R "rp1")
                              [] (R "e")
                          ]
                          (R "r_pj")
                      ]
                      (R "r_let")
                  ]
                  (R "r_bin")
              ]
              (R "r_c")
          ]
          (R "r_bv")
          [] (R "c0")
      ]
  }

/-- `@tlean_surf_has_mvar(%st, %e, %tid, %fuel) -> i64` (`tid == 9999999` checks any unassigned mvar) -/
def lowerSurfHasMVar : MLIRFunc :=
  { name := "tlean_surf_has_mvar"
  , params := [(R "st", .ptr), (R "e", .i64), (R "tid", .i64), (R "fuel", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .constI64 (R "f16") 16
          , .constI64 (R "any_id") 9999999
          , .constI64 (R "base") S_MVAR_BASE
          , .constI64 (R "bend") (S_MVAR_BASE + S_MVAR_CAP)
          , .cmpi64 (R "f_ok") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "e_ok") .ugt (R "e") (R "c0")
          , .andi1 (R "go") (R "f_ok") (R "e_ok")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1")
               , .callI64 (R "d") "tlean_surf_mvar_deref" [R "st", R "e", R "f16"]
               ] ++
               stLoadSPArr (R "tg") OFF_E_TAG (R "d") 10 ++
               stLoadSPArr (R "a") OFF_E_A (R "d") 20 ++
               stLoadSPArr (R "b") OFF_E_B (R "d") 30 ++
               stLoadSPArr (R "c") OFF_E_C (R "d") 40 ++
               [ .cmpi64 (R "is_c") .eq (R "tg") (R "c2")
               , .cmpi64 (R "ge_b") .ult (R "a") (R "base")
               , .selectI64 (R "ge_bi") (R "ge_b") (R "c0") (R "c1")
               , .cmpi64 (R "ge_ok") .eq (R "ge_bi") (R "c1")
               , .cmpi64 (R "lt_e") .ult (R "a") (R "bend")
               , .andi1 (R "rng1") (R "is_c") (R "ge_ok")
               , .andi1 (R "is_mv") (R "rng1") (R "lt_e")
               , .cmpi64 (R "is_3") .eq (R "tg") (R "c3")
               , .cmpi64 (R "is_4") .eq (R "tg") (R "c4")
               , .cmpi64 (R "is_5") .eq (R "tg") (R "c5")
               , .ori1 (R "o34") (R "is_3") (R "is_4")
               , .ori1 (R "is_bin") (R "o34") (R "is_5")
               , .cmpi64 (R "is_6") .eq (R "tg") (R "c6")
               , .cmpi64 (R "is_9") .eq (R "tg") (R "c9")
               ])
          , .ifI64 (R "r_mv") (R "is_mv")
              [ .ops
                  [ .subi64 (R "id") (R "a") (R "base")
                  , .cmpi64 (R "eq_any") .eq (R "tid") (R "any_id")
                  , .cmpi64 (R "eq_id") .eq (R "id") (R "tid")
                  , .ori1 (R "hit") (R "eq_any") (R "eq_id")
                  , .selectI64 (R "m_rc") (R "hit") (R "c1") (R "c0")
                  ]
              ]
              (R "m_rc")
              [ .ifI64 (R "r_bin") (R "is_bin")
                  [ .ops [ .callI64 (R "ha") "tlean_surf_has_mvar" [R "st", R "a", R "tid", R "f1"]
                         , .cmpi64 (R "ha1") .eq (R "ha") (R "c1") ]
                  , .ifI64 (R "rb_res") (R "ha1")
                      [] (R "c1")
                      [ .ops [ .callI64 (R "hb") "tlean_surf_has_mvar" [R "st", R "b", R "tid", R "f1"] ] ]
                      (R "hb")
                  ]
                  (R "rb_res")
                  [ .ifI64 (R "r_let") (R "is_6")
                      [ .ops [ .callI64 (R "la") "tlean_surf_has_mvar" [R "st", R "a", R "tid", R "f1"]
                             , .cmpi64 (R "la1") .eq (R "la") (R "c1") ]
                      , .ifI64 (R "rl_1") (R "la1")
                          [] (R "c1")
                          [ .ops [ .callI64 (R "lb") "tlean_surf_has_mvar" [R "st", R "b", R "tid", R "f1"]
                                 , .cmpi64 (R "lb1") .eq (R "lb") (R "c1") ]
                          , .ifI64 (R "rl_2") (R "lb1")
                              [] (R "c1")
                              [ .ops [ .callI64 (R "lc") "tlean_surf_has_mvar" [R "st", R "c", R "tid", R "f1"] ] ]
                              (R "lc")
                          ]
                          (R "rl_2")
                      ]
                      (R "rl_1")
                      [ .ifI64 (R "r_pj") (R "is_9")
                          [ .ops [ .callI64 (R "pc") "tlean_surf_has_mvar" [R "st", R "c", R "tid", R "f1"] ] ]
                          (R "pc")
                          []
                          (R "c0")
                      ]
                      (R "r_pj")
                  ]
                  (R "r_let")
              ]
              (R "r_bin")
          ]
          (R "r_mv")
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_zonk_ctx(%st, %e, %cur_nloc, %fuel) -> i64` -/
def lowerSurfZonkCtx : MLIRFunc :=
  { name := "tlean_surf_zonk_ctx"
  , params := [(R "st", .ptr), (R "e", .i64), (R "cur_nloc", .i64), (R "fuel", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c9") 9
          , .constI64 (R "f16") 16
          , .constI64 (R "zk_m1") 2654435761
          , .constI64 (R "zk_m2") 40503
          , .constI64 (R "zk_msk") ZK_MASK
          , .cmpi64 (R "f_ok") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "e_ok") .ugt (R "e") (R "c0")
          , .andi1 (R "go") (R "f_ok") (R "e_ok")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              (stLoadSP (R "zk_nmv") S_NMVAR 5 ++
               [ .cmpi64 (R "zk_no_mv") .eq (R "zk_nmv") (R "c0") ])
          , .ifI64 (R "zk_out") (R "zk_no_mv")
              [] (R "e")
              [ .ops
                  ([ .cmpi64 (R "zk_flt") .ult (R "fuel") (R "f16")
                   , .selectI64 (R "zk_ui") (R "zk_flt") (R "c0") (R "c1")
                   , .cmpi64 (R "use_zk") .eq (R "zk_ui") (R "c1")
                   , .mulI64 (R "zk_h1") (R "e") (R "zk_m1")
                   , .mulI64 (R "zk_h2") (R "cur_nloc") (R "zk_m2")
                   , .addi64 (R "zk_h") (R "zk_h1") (R "zk_h2")
                   , .andi64 (R "zk_sl") (R "zk_h") (R "zk_msk")
                   ] ++
                   stLoadSP (R "zk_gen") K_ZONK_GEN 100 ++
                   stLoadSPArr (R "zk_cg") OFF_ZK_GEN (R "zk_sl") 110 ++
                   stLoadSPArr (R "zk_ce") OFF_ZK_E (R "zk_sl") 120 ++
                   stLoadSPArr (R "zk_cn") OFF_ZK_NL (R "zk_sl") 130 ++
                   stLoadSPArr (R "zk_cr") OFF_ZK_RES (R "zk_sl") 140 ++
                   [ .cmpi64 (R "zk_g_ok") .eq (R "zk_cg") (R "zk_gen")
                   , .cmpi64 (R "zk_e_ok") .eq (R "zk_ce") (R "e")
                   , .cmpi64 (R "zk_n_ok") .eq (R "zk_cn") (R "cur_nloc")
                   , .andi1 (R "zk_h01") (R "use_zk") (R "zk_g_ok")
                   , .andi1 (R "zk_h02") (R "zk_e_ok") (R "zk_n_ok")
                   , .andi1 (R "zk_hit") (R "zk_h01") (R "zk_h02")
                   ])
              , .ifI64 (R "zk_miss_res") (R "zk_hit")
                  [] (R "zk_cr")
                  [ .ops
                      ([ .subi64 (R "f1") (R "fuel") (R "c1")
                       , .callI64 (R "d") "tlean_surf_mvar_deref_ctx" [R "st", R "e", R "cur_nloc", R "f16"]
                       ] ++
                       stLoadSPArr (R "tg") OFF_E_TAG (R "d") 10 ++
                       stLoadSPArr (R "a") OFF_E_A (R "d") 20 ++
                       stLoadSPArr (R "b") OFF_E_B (R "d") 30 ++
                       stLoadSPArr (R "c") OFF_E_C (R "d") 40 ++
                       [ .cmpi64 (R "is_3") .eq (R "tg") (R "c3")
                       , .cmpi64 (R "is_4") .eq (R "tg") (R "c4")
                       , .cmpi64 (R "is_5") .eq (R "tg") (R "c5")
                       , .ori1 (R "o34") (R "is_3") (R "is_4")
                       , .ori1 (R "is_bin") (R "o34") (R "is_5")
                       , .ori1 (R "is_bnd") (R "is_4") (R "is_5")
                       , .cmpi64 (R "is_6") .eq (R "tg") (R "c6")
                       , .cmpi64 (R "is_9") .eq (R "tg") (R "c9")
                       ])
                  , .ifI64 (R "r_bin") (R "is_bin")
                      [ .ops
                          [ .selectI64 (R "db") (R "is_bnd") (R "c1") (R "c0")
                          , .addi64 (R "nl_b") (R "cur_nloc") (R "db")
                          , .callI64 (R "na") "tlean_surf_zonk_ctx" [R "st", R "a", R "cur_nloc", R "f1"]
                          , .callI64 (R "nb") "tlean_surf_zonk_ctx" [R "st", R "b", R "nl_b", R "f1"]
                          , .cmpi64 (R "eq_a") .eq (R "na") (R "a")
                          , .cmpi64 (R "eq_b") .eq (R "nb") (R "b")
                          , .andi1 (R "same") (R "eq_a") (R "eq_b")
                          ]
                      , .ifI64 (R "rb_res") (R "same")
                          [] (R "d")
                          [ .ops [ .callI64 (R "ne") "tlean_k_alloc_e" [R "st", R "tg", R "na", R "nb", R "c0"] ] ]
                          (R "ne")
                      ]
                      (R "rb_res")
                      [ .ifI64 (R "r_let") (R "is_6")
                          [ .ops
                              [ .addi64 (R "nl1") (R "cur_nloc") (R "c1")
                              , .callI64 (R "la") "tlean_surf_zonk_ctx" [R "st", R "a", R "cur_nloc", R "f1"]
                              , .callI64 (R "lb") "tlean_surf_zonk_ctx" [R "st", R "b", R "cur_nloc", R "f1"]
                              , .callI64 (R "lc") "tlean_surf_zonk_ctx" [R "st", R "c", R "nl1", R "f1"]
                              , .cmpi64 (R "eq_la") .eq (R "la") (R "a")
                              , .cmpi64 (R "eq_lb") .eq (R "lb") (R "b")
                              , .cmpi64 (R "eq_lc") .eq (R "lc") (R "c")
                              , .andi1 (R "sl1") (R "eq_la") (R "eq_lb")
                              , .andi1 (R "sl2") (R "sl1") (R "eq_lc")
                              ]
                          , .ifI64 (R "rl_res") (R "sl2")
                              [] (R "d")
                              [ .ops [ .callI64 (R "nle") "tlean_k_alloc_e" [R "st", R "c6", R "la", R "lb", R "lc"] ] ]
                              (R "nle")
                          ]
                          (R "rl_res")
                          [ .ifI64 (R "r_pj") (R "is_9")
                              [ .ops
                                  [ .callI64 (R "pc") "tlean_surf_zonk_ctx" [R "st", R "c", R "cur_nloc", R "f1"]
                                  , .cmpi64 (R "eq_pc") .eq (R "pc") (R "c")
                                  ]
                              , .ifI64 (R "rp_res") (R "eq_pc")
                                  [] (R "d")
                                  [ .ops [ .callI64 (R "npe") "tlean_k_alloc_e" [R "st", R "c9", R "a", R "b", R "pc"] ] ]
                                  (R "npe")
                              ]
                              (R "rp_res")
                              []
                              (R "d")
                          ]
                          (R "r_pj")
                      ]
                      (R "r_let")
                  , .ifI64 (R "zk_st") (R "use_zk")
                      [ .ops
                          (stStoreSPArr OFF_ZK_E (R "zk_sl") (R "e") 150 ++
                           stStoreSPArr OFF_ZK_NL (R "zk_sl") (R "cur_nloc") 160 ++
                           stStoreSPArr OFF_ZK_GEN (R "zk_sl") (R "zk_gen") 170 ++
                           stStoreSPArr OFF_ZK_RES (R "zk_sl") (R "r_bin") 180)
                      ]
                      (R "r_bin")
                      []
                      (R "r_bin")
                  ]
                  (R "zk_st")
              ]
              (R "zk_miss_res")
          ]
          (R "zk_out")
          []
          (R "e")
      ]
  }

/-- `@tlean_surf_zonk(%st, %e, %fuel) -> i64` -/
def lowerSurfZonk : MLIRFunc :=
  { name := "tlean_surf_zonk"
  , params := [(R "st", .ptr), (R "e", .i64), (R "fuel", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          (stLoadSP (R "nl") S_NLOC 10 ++
           [ .callI64 (R "res") "tlean_surf_zonk_ctx" [R "st", R "e", R "nl", R "fuel"] ])
      ]
  }

/-- `@tlean_surf_infer_m(%st, %e, %fuel) -> i64` -/
def lowerSurfInferM : MLIRFunc :=
  { name := "tlean_surf_infer_m"
  , params := [(R "st", .ptr), (R "e", .i64), (R "fuel", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "f16") 16
          , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128
          , .constI64 (R "f512_im") 512
          , .constI64 (R "base") S_MVAR_BASE
          , .constI64 (R "bend") (S_MVAR_BASE + S_MVAR_CAP)
          , .cmpi64 (R "f_ok") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "e_ok") .ugt (R "e") (R "c0")
          , .andi1 (R "go") (R "f_ok") (R "e_ok")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1")
               , .callI64 (R "d") "tlean_surf_mvar_deref" [R "st", R "e", R "f16"]
               ] ++
               stLoadSPArr (R "tg") OFF_E_TAG (R "d") 10 ++
               stLoadSPArr (R "a") OFF_E_A (R "d") 20 ++
               stLoadSPArr (R "b") OFF_E_B (R "d") 30 ++
               [ .cmpi64 (R "is_c") .eq (R "tg") (R "c2")
               , .cmpi64 (R "ge_b") .ult (R "a") (R "base")
               , .selectI64 (R "ge_bi") (R "ge_b") (R "c0") (R "c1")
               , .cmpi64 (R "ge_ok") .eq (R "ge_bi") (R "c1")
               , .cmpi64 (R "lt_e") .ult (R "a") (R "bend")
               , .andi1 (R "rng1") (R "is_c") (R "ge_ok")
               , .andi1 (R "is_mv") (R "rng1") (R "lt_e")
               , .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
               , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
               , .cmpi64 (R "is_bv") .eq (R "tg") (R "c0")
               ])
          , .ifI64 (R "r_bv") (R "is_bv")
              [ .ops
                  (stLoadSP (R "nloc_im") S_NLOC 35 ++
                   [ .cmpi64 (R "bv_ok") .ult (R "a") (R "nloc_im") ])
              , .ifI64 (R "bv_ty") (R "bv_ok")
                  [ .ops
                      ([ .subi64 (R "lidx1") (R "nloc_im") (R "a")
                       , .subi64 (R "lidx") (R "lidx1") (R "c1")
                       , .addi64 (R "sh") (R "a") (R "c1")
                       ] ++
                       stLoadSPArr (R "lty_bv") OFF_S_LOC_TY (R "lidx") 38 ++
                       [ .callI64 (R "lty_l") "tlean_k_e_lift" [R "st", R "lty_bv", R "c0", R "sh", R "f512_im"]
                       , .callI64 (R "lty_z") "tlean_surf_zonk" [R "st", R "lty_l", R "f32"]
                       ])
                  ]
                  (R "lty_z")
                  []
                  (R "c0")
              ]
              (R "bv_ty")
              [ .ifI64 (R "r_mv") (R "is_mv")
              [ .ops
                  ([ .subi64 (R "id") (R "a") (R "base") ] ++
                   stLoadSPArr (R "mvty") OFF_S_MVAR_TY (R "id") 40)
              ]
              (R "mvty")
              [ .ifI64 (R "r_app") (R "is_app")
                  [ .ops
                      [ .callI64 (R "fty") "tlean_surf_infer_m" [R "st", R "a", R "f1"]
                      , .cmpi64 (R "fty_ok") .ugt (R "fty") (R "c0")
                      ]
                  , .ifI64 (R "ra_res") (R "fty_ok")
                      [ .ops
                          ([ .callI64 (R "ftyw") "tlean_k_whnf" [R "st", R "fty", R "f32"] ] ++
                           stLoadSPArr (R "wtg") OFF_E_TAG (R "ftyw") 50 ++
                           stLoadSPArr (R "wb") OFF_E_B (R "ftyw") 60 ++
                           [ .cmpi64 (R "is_pi") .eq (R "wtg") (R "c5") ])
                      , .ifI64 (R "rpi_res") (R "is_pi")
                          [ .ops [ .callI64 (R "ity") "tlean_k_e_inst" [R "st", R "wb", R "b", R "c0", R "f512_im"] ] ]
                          (R "ity")
                          []
                          (R "c0")
                      ]
                      (R "rpi_res")
                      []
                      (R "c0")
                  ]
                  (R "ra_res")
                  [ .ifI64 (R "r_lam") (R "is_lam")
                      [ .ops
                          (stLoadSP (R "sv_nl") S_NLOC 70 ++
                           [ .callI64 (R "pl_lm") "tlean_surf_push_loc" [R "st", R "c0", R "a"]
                           , .callI64 (R "bty") "tlean_surf_infer_m" [R "st", R "b", R "f1"]
                           , .callI64 (R "pp_lm") "tlean_surf_pop_locs" [R "st", R "sv_nl"]
                           , .cmpi64 (R "bty_ok") .ugt (R "bty") (R "c0")
                           ])
                      , .ifI64 (R "r_lam_ty") (R "bty_ok")
                          [ .ops [ .callI64 (R "pi_lm") "tlean_k_alloc_e" [R "st", R "c5", R "a", R "bty", R "c0"] ] ]
                          (R "pi_lm")
                          [] (R "c0")
                      ]
                      (R "r_lam_ty")
                      [ .ops
                          [ .callI64 (R "sc_im") "tlean_surf_sync_ctx" [R "st"]
                          , .callI64 (R "dz") "tlean_surf_zonk" [R "st", R "d", R "f32"]
                          , .callI64 (R "kty") "tlean_k_infer_type" [R "st", R "dz", R "f32"]
                          ]
                      ]
                      (R "kty")
                  ]
                  (R "r_lam")
              ]
              (R "r_app")
              ]
              (R "r_mv")
          ]
          (R "r_bv")
          [ .ops [ .callI64 (R "fb") "tlean_k_infer_type" [R "st", R "e", R "f32"] ] ]
          (R "fb")
      ]
  }

/-- `@tlean_surf_sync_ctx(%st) -> i64` (zonks `OFF_S_LOC_TY[0..S_NLOC-1]` into `OFF_CTX_TY`) -/
def lowerSurfSyncCtx : MLIRFunc :=
  { name := "tlean_surf_sync_ctx"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "c1"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "f32") 32
           ] ++
           stLoadSP (R "nloc") S_NLOC 10)
      , .whileI64 "scw" [R "c0"]
          [R "i"]
          [ .cmpi64 (R "ilt") .ult (R "i") (R "nloc") ]
          (R "ilt")
          [R "bi"]
          (stLoadSPArr (R "lty") OFF_S_LOC_TY (R "bi") 20 ++
           [ .callI64 (R "ltyz") "tlean_surf_zonk_ctx" [R "st", R "lty", R "bi", R "f32"] ] ++
           stStoreSPArr OFF_CTX_TY (R "bi") (R "ltyz") 30 ++
           [ .addi64 (R "bi1") (R "bi") (R "c1") ])
          [R "bi1"]
      ]
  }

/-- A binder annotation must be a type. Reuse checked type ascription coercions
    when a term with an applied type occupies a binder domain. -/
def lowerSurfBinderType : MLIRFunc :=
  { name := "tlean_surf_binder_type"
  , params := [(R "st", .ptr), (R "noHint", .i64), (R "depth", .i64)]
  , retTy := .i64, retVal := R "result"
  , ops := [ .callI64 (R "term") "tlean_surf_parse_expr" [R "st", R "noHint", R "depth"]
           , .callI64 (R "result") "tlean_surf_carrier" [R "st", R "term"] ]
  }

/-- Elaborate an applied term used as a type by checking for a carrier coercion. -/
def lowerSurfCarrier : MLIRFunc :=
  { name := "tlean_surf_carrier"
  , params := [(R "st", .ptr), (R "term", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops
          ([ .constI64 (R "zero") 0, .constI64 (R "one") 1
           , .constI64 (R "app") 3, .constI64 (R "fuel") 32
           , .constI64 (R "readyMode") 2
           , .callI64 (R "ready") "tlean_surf_resolve_insts_from" [R "st", R "zero", R "readyMode"]
           , .callI64 (R "ty") "tlean_surf_infer_m" [R "st", R "term", R "fuel"]
           , .callI64 (R "wh") "tlean_k_whnf" [R "st", R "ty", R "fuel"] ] ++
           stLoadSPArr (R "tag") OFF_E_TAG (R "wh") 10 ++
           [ .cmpi64 (R "applied") .eq (R "tag") (R "app") ])
      , .ifI64 (R "result") (R "applied")
          [ .ops
              [ .callI64 (R "level") "tlean_k_alloc_u" [R "st", R "one", R "zero", R "zero"]
              , .callI64 (R "type") "tlean_k_alloc_e" [R "st", R "one", R "level", R "zero", R "zero"]
              , .callI64 (R "cast") "tlean_surf_try_nat_cast" [R "st", R "term", R "type"] ] ]
          (R "cast") [] (R "term")
      ]
  }

/-- `@tlean_surf_try_nat_cast(%st, %e, %target_ty) -> i64` (coerces `e` to `target_ty` via `Nat.cast`, `Int.cast` or `Coe.coe`) -/
def lowerSurfTryNatCast : MLIRFunc :=
  { name := "tlean_surf_try_nat_cast"
  , params := [(R "st", .ptr), (R "e", .i64), (R "target_ty", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "f32") 32
           , .constI64 (R "f64") 64
           , .constI64 (R "nf") 9999999
           , .constI64 (R "sc_nat") SCID_NAT
           , .constI64 (R "mbase") S_MVAR_BASE
           , .constI64 (R "mend") (S_MVAR_BASE + S_MVAR_CAP)
           , .cmpi64 (R "e_nz") .ugt (R "e") (R "c0")
           , .cmpi64 (R "t_nz") .ugt (R "target_ty") (R "c0")
           , .andi1 (R "pre") (R "e_nz") (R "t_nz")
           ])
      , .ifI64 (R "res") (R "pre")
          [ .ops
              ([ .callI64 (R "ety_r") "tlean_surf_infer_m" [R "st", R "e", R "f32"]
               , .callI64 (R "ety_z") "tlean_surf_zonk" [R "st", R "ety_r", R "f32"]
               , .callI64 (R "ety") "tlean_k_whnf" [R "st", R "ety_z", R "f32"]
               , .callI64 (R "tty_z") "tlean_surf_zonk" [R "st", R "target_ty", R "f32"]
               , .callI64 (R "tty") "tlean_k_whnf" [R "st", R "tty_z", R "f32"]
               ] ++
               stLoadSPArr (R "etg") OFF_E_TAG (R "ety") 10 ++
               stLoadSPArr (R "ea") OFF_E_A (R "ety") 20 ++
               stLoadSPArr (R "ttg") OFF_E_TAG (R "tty") 30 ++
               stLoadSPArr (R "ta") OFF_E_A (R "tty") 40 ++
               [ .cmpi64 (R "ec2") .eq (R "etg") (R "c2")
               , .cmpi64 (R "enat") .eq (R "ea") (R "sc_nat")
               , .andi1 (R "e_is_nat") (R "ec2") (R "enat")
               , .cmpi64 (R "tc2") .eq (R "ttg") (R "c2")
               , .cmpi64 (R "tnat") .eq (R "ta") (R "sc_nat")
               , .andi1 (R "t_is_nat") (R "tc2") (R "tnat")
               , .cmpi64 (R "t_ltb") .ult (R "ta") (R "mbase")
               , .selectI64 (R "t_gei") (R "t_ltb") (R "c0") (R "c1")
               , .cmpi64 (R "t_ge") .eq (R "t_gei") (R "c1")
               , .cmpi64 (R "t_lt") .ult (R "ta") (R "mend")
               , .andi1 (R "tm0") (R "tc2") (R "t_ge")
               , .andi1 (R "t_is_mv") (R "tm0") (R "t_lt")
               , .ori1 (R "t_skip") (R "t_is_nat") (R "t_is_mv")
               , .selectI64 (R "t_ski") (R "t_skip") (R "c0") (R "c1")
               , .cmpi64 (R "t_ok") .eq (R "t_ski") (R "c1")
               , .constI64 (R "intHash") (surfHashBytes [73, 110, 116])
               , .callI64 (R "intSym") "tlean_surf_lookup_sym" [R "st", R "intHash"]
               , .constI64 (R "symCap") S_SYM_CAP
               , .cmpi64 (R "hasInt") .ult (R "intSym") (R "symCap")
               , .selectI64 (R "safeInt") (R "hasInt") (R "intSym") (R "c0") ] ++
               stLoadSPArr (R "intCid") OFF_S_SYM_CID (R "safeInt") 2800 ++
               [ .cmpi64 (R "sameInt") .eq (R "ea") (R "intCid")
               , .andi1 (R "intConst") (R "ec2") (R "hasInt")
               , .andi1 (R "isInt") (R "intConst") (R "sameInt")
               , .ori1 (R "numeric") (R "e_is_nat") (R "isInt")
               , .andi1 (R "try_c") (R "numeric") (R "t_ok")
               ])
          , .ifI64 (R "rc") (R "try_c")
              [ .ops
                  [ .constI64 (R "natClass") (surfHashBytes [78, 97, 116, 67, 97, 115, 116])
                  , .constI64 (R "natMethod") (surfHashBytes [78, 97, 116, 46, 99, 97, 115, 116])
                  , .constI64 (R "intClass") (surfHashBytes [73, 110, 116, 67, 97, 115, 116])
                  , .constI64 (R "intMethod") (surfHashBytes [73, 110, 116, 46, 99, 97, 115, 116])
                  , .selectI64 (R "h_nc") (R "isInt") (R "intClass") (R "natClass")
                  , .selectI64 (R "h_ncf") (R "isInt") (R "intMethod") (R "natMethod")
                  , .callI64 (R "nc_si") "tlean_surf_lookup_sym" [R "st", R "h_nc"]
                  , .callI64 (R "ncf_si") "tlean_surf_lookup_sym" [R "st", R "h_ncf"]
                  , .cmpi64 (R "nc_ok") .ult (R "nc_si") (R "nf")
                  , .cmpi64 (R "ncf_ok") .ult (R "ncf_si") (R "nf")
                  , .andi1 (R "has_nc") (R "nc_ok") (R "ncf_ok")
                  ]
              , .ifI64 (R "r_nc") (R "has_nc")
                  [ .ops
                      (stLoadSP (R "sv_se") S_ERR 50 ++
                       stLoadSP (R "sv_ke") K_ERR 55 ++
                       stLoadSP (R "sv_mv") S_NMVAR 60 ++
                       stLoadSPArr (R "nc_cid") OFF_S_SYM_CID (R "nc_si") 65 ++
                       stLoadSPArr (R "ncf_cid") OFF_S_SYM_CID (R "ncf_si") 70 ++
                       [ .callI64 (R "su") "tlean_surf_sort_level" [R "st", R "tty_z"] ] ++
                       stLoadSPArr (R "sut") OFF_U_TAG (R "su") 75 ++
                       stLoadSPArr (R "sua") OFF_U_A (R "su") 80 ++
                       [ .cmpi64 (R "su1") .eq (R "sut") (R "c1")
                       , .selectI64 (R "u") (R "su1") (R "sua") (R "c0")
                       , .callI64 (R "upool") "tlean_k_pool_cons" [R "st", R "u", R "c0"]
                       , .callI64 (R "nc_e") "tlean_k_alloc_e" [R "st", R "c2", R "nc_cid", R "upool", R "c0"]
                       , .callI64 (R "goal") "tlean_k_alloc_e" [R "st", R "c3", R "nc_e", R "tty_z", R "c0"]
                       , .callI64 (R "inst") "tlean_surf_synth_inst" [R "st", R "goal", R "c0"]
                       , .cmpi64 (R "i_ok") .ugt (R "inst") (R "c0")
                       ])
                  , .ifI64 (R "r_in") (R "i_ok")
                      [ .ops
                          [ .callI64 (R "ncf_e") "tlean_k_alloc_e" [R "st", R "c2", R "ncf_cid", R "upool", R "c0"]
                          , .callI64 (R "a1") "tlean_k_alloc_e" [R "st", R "c3", R "ncf_e", R "tty_z", R "c0"]
                          , .callI64 (R "a2") "tlean_k_alloc_e" [R "st", R "c3", R "a1", R "inst", R "c0"]
                          , .callI64 (R "a3") "tlean_k_alloc_e" [R "st", R "c3", R "a2", R "e", R "c0"]
                          ]
                      ]
                      (R "a3")
                      [ .ops
                          (stStoreSP S_ERR (R "sv_se") 85 ++
                           stStoreSP K_ERR (R "sv_ke") 90 ++
                           stStoreSP S_NMVAR (R "sv_mv") 95 ++
                           bumpZonkGen 2000)
                      ]
                      (R "e")
                  ]
                  (R "r_in")
                  []
                  (R "e")
              ]
              (R "r_nc")
              []
              (R "e")
          , .ops
              ([ .cmpi64 (R "rc_same") .eq (R "rc") (R "e")
               , .cmpi64 (R "ez_nz") .ugt (R "ety_z") (R "c0")
               , .cmpi64 (R "tz_nz") .ugt (R "tty_z") (R "c0")
               , .cmpi64 (R "ty_eq") .eq (R "ety_z") (R "tty_z")
               , .selectI64 (R "ty_di") (R "ty_eq") (R "c0") (R "c1")
               , .cmpi64 (R "ty_diff") .eq (R "ty_di") (R "c1")
               ] ++
               stLoadSP (R "ntc_c") K_NO_TY_CACHE 100 ++
               [ .cmpi64 (R "ntc_0") .eq (R "ntc_c") (R "c0")
               , .andi1 (R "try_g1") (R "rc_same") (R "ez_nz")
               , .andi1 (R "try_g2") (R "tz_nz") (R "ty_diff")
               , .andi1 (R "try_g3") (R "try_g1") (R "try_g2")
               , .andi1 (R "try_coe") (R "try_g3") (R "ntc_0")
               ])
          , .ifI64 (R "rc_fin") (R "try_coe")
              [ .ops
                  [ .callI64 (R "hm_ez") "tlean_surf_has_mvar" [R "st", R "ety_z", R "nf", R "f64"]
                  , .callI64 (R "hm_tz") "tlean_surf_has_mvar" [R "st", R "tty_z", R "nf", R "f64"]
                  , .cmpi64 (R "ez_0") .eq (R "hm_ez") (R "c0")
                  , .cmpi64 (R "tz_0") .eq (R "hm_tz") (R "c0")
                  , .andi1 (R "no_mv_c") (R "ez_0") (R "tz_0")
                  ]
              , .ifI64 (R "r_cmv") (R "no_mv_c")
                  [ .ops
                      (stLoadSP (R "sv_se2") S_ERR 105 ++
                       stLoadSP (R "sv_ke2") K_ERR 110 ++
                       stLoadSP (R "sv_mv2") S_NMVAR 115 ++
                       [ .callI64 (R "su_c") "tlean_surf_sort_level" [R "st", R "ety_z"]
                       , .callI64 (R "sv_c") "tlean_surf_sort_level" [R "st", R "tty_z"]
                       , .callI64 (R "up2_c") "tlean_k_pool_cons" [R "st", R "sv_c", R "c0"]
                       , .callI64 (R "up1_c") "tlean_k_pool_cons" [R "st", R "su_c", R "up2_c"]
                       , .constI64 (R "sc_coe") SCID_COE
                       , .constI64 (R "sc_coec") SCID_COE_COE
                       , .callI64 (R "coe_cls") "tlean_k_alloc_e" [R "st", R "c2", R "sc_coe", R "up1_c", R "c0"]
                       , .callI64 (R "cg1") "tlean_k_alloc_e" [R "st", R "c3", R "coe_cls", R "ety_z", R "c0"]
                       , .callI64 (R "cg2") "tlean_k_alloc_e" [R "st", R "c3", R "cg1", R "tty_z", R "c0"]
                       , .callI64 (R "cinst") "tlean_surf_synth_inst" [R "st", R "cg2", R "c0"]
                       , .cmpi64 (R "c_ok") .ugt (R "cinst") (R "c0")
                       ])
                  , .ifI64 (R "r_ci") (R "c_ok")
                      [ .ops
                          [ .callI64 (R "coe_fn") "tlean_k_alloc_e" [R "st", R "c2", R "sc_coec", R "up1_c", R "c0"]
                          , .callI64 (R "cf1") "tlean_k_alloc_e" [R "st", R "c3", R "coe_fn", R "ety_z", R "c0"]
                          , .callI64 (R "cf2") "tlean_k_alloc_e" [R "st", R "c3", R "cf1", R "tty_z", R "c0"]
                          , .callI64 (R "cf3") "tlean_k_alloc_e" [R "st", R "c3", R "cf2", R "cinst", R "c0"]
                          , .callI64 (R "cf4") "tlean_k_alloc_e" [R "st", R "c3", R "cf3", R "e", R "c0"]
                          ]
                      ]
                      (R "cf4")
                      [ .ops
                          (stStoreSP S_ERR (R "sv_se2") 120 ++
                           stStoreSP K_ERR (R "sv_ke2") 125 ++
                           stStoreSP S_NMVAR (R "sv_mv2") 130 ++
                           bumpZonkGen 2010 ++
                           [ .constI64 (R "h_co") (surfHashBytes [67, 111, 101, 79, 117, 116])
                           , .constI64 (R "h_cof") (surfHashBytes [67, 111, 101, 79, 117, 116, 46, 99, 111, 101])
                           , .callI64 (R "co_si") "tlean_surf_lookup_sym" [R "st", R "h_co"]
                           , .callI64 (R "cof_si") "tlean_surf_lookup_sym" [R "st", R "h_cof"]
                           , .cmpi64 (R "co_ok") .ult (R "co_si") (R "nf")
                           , .cmpi64 (R "cof_ok") .ult (R "cof_si") (R "nf")
                           , .andi1 (R "has_co") (R "co_ok") (R "cof_ok")
                           ])
                      , .ifI64 (R "r_co_sym") (R "has_co")
                          [ .ops
                              (stLoadSPArr (R "co_cid") OFF_S_SYM_CID (R "co_si") 135 ++
                               stLoadSPArr (R "cof_cid") OFF_S_SYM_CID (R "cof_si") 140 ++
                               [ .callI64 (R "co_cls") "tlean_k_alloc_e" [R "st", R "c2", R "co_cid", R "up1_c", R "c0"]
                               , .callI64 (R "cog1") "tlean_k_alloc_e" [R "st", R "c3", R "co_cls", R "ety_z", R "c0"]
                               , .callI64 (R "cog2") "tlean_k_alloc_e" [R "st", R "c3", R "cog1", R "tty_z", R "c0"]
                               , .callI64 (R "co_inst") "tlean_surf_synth_inst" [R "st", R "cog2", R "c0"]
                               , .cmpi64 (R "co_i_ok") .ugt (R "co_inst") (R "c0")
                               ])
                          , .ifI64 (R "r_co_i") (R "co_i_ok")
                              [ .ops
                                  [ .callI64 (R "co_fn") "tlean_k_alloc_e" [R "st", R "c2", R "cof_cid", R "up1_c", R "c0"]
                                  , .callI64 (R "cof1") "tlean_k_alloc_e" [R "st", R "c3", R "co_fn", R "ety_z", R "c0"]
                                  , .callI64 (R "cof2") "tlean_k_alloc_e" [R "st", R "c3", R "cof1", R "tty_z", R "c0"]
                                  , .callI64 (R "cof3") "tlean_k_alloc_e" [R "st", R "c3", R "cof2", R "co_inst", R "c0"]
                                  , .callI64 (R "cof4") "tlean_k_alloc_e" [R "st", R "c3", R "cof3", R "e", R "c0"]
                                  ]
                              ]
                              (R "cof4")
                              [ .ops
                                  (stStoreSP S_ERR (R "sv_se2") 145 ++
                                   stStoreSP K_ERR (R "sv_ke2") 150 ++
                                   stStoreSP S_NMVAR (R "sv_mv2") 155 ++
                                   bumpZonkGen 2020)
                              ]
                              (R "rc")
                          ]
                          (R "r_co_i")
                          []
                          (R "rc")
                      ]
                      (R "r_co_sym")
                  ]
                  (R "r_ci")
                  []
                  (R "rc")
              ]
              (R "r_cmv")
              []
              (R "rc")
          ]
          (R "rc_fin")
          []
          (R "e")
      ]
  }

/-- `@tlean_surf_try_proof_irrel(%st, %d1, %d2, %cur_nloc, %fuel) -> i64` (`1` iff both are proofs of unifiable `Prop` types) -/
def lowerSurfTryProofIrrel : MLIRFunc :=
  { name := "tlean_surf_try_proof_irrel"
  , params := [(R "st", .ptr), (R "d1", .i64), (R "d2", .i64), (R "cur_nloc", .i64), (R "fuel", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "f128") 128
          , .constI64 (R "f256") 256
          , .callI64 (R "t1") "tlean_k_infer_type_fast" [R "st", R "d1", R "f256"]
          , .cmpi64 (R "t1_ok") .ugt (R "t1") (R "c0")
          ]
      , .ifI64 (R "res") (R "t1_ok")
          [ .ops
              [ .callI64 (R "s1") "tlean_k_infer_type_fast" [R "st", R "t1", R "f256"]
              , .cmpi64 (R "s1_ok") .ugt (R "s1") (R "c0")
              ]
          , .ifI64 (R "r_s1") (R "s1_ok")
              [ .ops
                  ([ .callI64 (R "s1w") "tlean_k_whnf" [R "st", R "s1", R "f128"] ] ++
                   stLoadSPArr (R "stg") OFF_E_TAG (R "s1w") 10 ++
                   stLoadSPArr (R "sa") OFF_E_A (R "s1w") 20 ++
                   [ .cmpi64 (R "is_srt") .eq (R "stg") (R "c1")
                   , .callI64 (R "uz") "tlean_k_u_is_zero" [R "st", R "sa", R "f128"]
                   , .cmpi64 (R "uz1") .eq (R "uz") (R "c1")
                   , .andi1 (R "is_prop") (R "is_srt") (R "uz1")
                   ])
              , .ifI64 (R "r_pr") (R "is_prop")
                  [ .ops
                      [ .callI64 (R "t2") "tlean_k_infer_type_fast" [R "st", R "d2", R "f256"]
                      , .cmpi64 (R "t2_ok") .ugt (R "t2") (R "c0")
                      ]
                  , .ifI64 (R "r_t2") (R "t2_ok")
                      [ .ops [ .callI64 (R "ut") "tlean_surf_unify_ctx" [R "st", R "t1", R "t2", R "cur_nloc", R "fuel"] ] ]
                      (R "ut")
                      [] (R "c0")
                  ]
                  (R "r_t2")
                  [] (R "c0")
              ]
              (R "r_pr")
              [] (R "c0")
          ]
          (R "r_s1")
          [] (R "c0")
      ]
  }

/-- `@tlean_surf_unify_nat_lit(%st, %e1, %e2, %cur_nloc, %fuel) -> i64` (`1` = unified `LitNat` with `Nat.succ` or `Nat.add`, `0` = no match) -/
def lowerSurfUnifyNatLit : MLIRFunc :=
  { name := "tlean_surf_unify_nat_lit"
  , params := [(R "st", .ptr), (R "e1", .i64), (R "e2", .i64), (R "cur_nloc", .i64), (R "fuel", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c7") 7
           , .constI64 (R "f32") 32
           ] ++
           stLoadSPArr (R "tg1") OFF_E_TAG (R "e1") 10 ++
           stLoadSPArr (R "tg2") OFF_E_TAG (R "e2") 15 ++
           [ .cmpi64 (R "t1_7") .eq (R "tg1") (R "c7")
           , .cmpi64 (R "t2_3") .eq (R "tg2") (R "c3")
           , .andi1 (R "l_is_1") (R "t1_7") (R "t2_3")
           , .cmpi64 (R "t2_7") .eq (R "tg2") (R "c7")
           , .cmpi64 (R "t1_3") .eq (R "tg1") (R "c3")
           , .andi1 (R "l_is_2") (R "t2_7") (R "t1_3")
           , .ori1 (R "do_nl") (R "l_is_1") (R "l_is_2")
           ])
      , .ifI64 (R "res") (R "do_nl")
          [ .ops
              ([ .selectI64 (R "lit_e") (R "l_is_1") (R "e1") (R "e2")
               , .selectI64 (R "app_e") (R "l_is_1") (R "e2") (R "e1")
               ] ++
               stLoadSPArr (R "k") OFF_E_A (R "lit_e") 20 ++
               stLoadSPArr (R "afn") OFF_E_A (R "app_e") 25 ++
               stLoadSPArr (R "aarg") OFF_E_B (R "app_e") 30 ++
               stLoadSPArr (R "afn_tg") OFF_E_TAG (R "afn") 35 ++
               stLoadSPArr (R "afn_a") OFF_E_A (R "afn") 40 ++
               stLoadSPArr (R "afn_b") OFF_E_B (R "afn") 45 ++
               stLoadSP (R "nsucc_cid") K_NAT_SUCC_CID 50 ++
               stLoadSP (R "nadd_cid") K_NAT_ADD_CID 55 ++
               [ .cmpi64 (R "afn_c2") .eq (R "afn_tg") (R "c2")
               , .cmpi64 (R "is_sc_c") .eq (R "afn_a") (R "nsucc_cid")
               , .cmpi64 (R "sc_nz") .ugt (R "nsucc_cid") (R "c0")
               , .cmpi64 (R "k_gt0") .ugt (R "k") (R "c0")
               , .andi1 (R "sc1") (R "afn_c2") (R "is_sc_c")
               , .andi1 (R "sc2") (R "sc_nz") (R "k_gt0")
               , .andi1 (R "is_succ") (R "sc1") (R "sc2")
               ])
          , .ifI64 (R "r_sc") (R "is_succ")
              [ .ops
                  [ .subi64 (R "km1") (R "k") (R "c1")
                  , .callI64 (R "rem_s") "tlean_k_alloc_e" [R "st", R "c7", R "km1", R "c0", R "c0"]
                  , .callI64 (R "u_sc") "tlean_surf_unify_ctx" [R "st", R "aarg", R "rem_s", R "cur_nloc", R "fuel"]
                  ]
              ]
              (R "u_sc")
              [ .ops
                  ([ .cmpi64 (R "afn_c3") .eq (R "afn_tg") (R "c3")
                   , .cmpi64 (R "na_nz") .ugt (R "nadd_cid") (R "c0")
                   , .andi1 (R "chk_add0") (R "afn_c3") (R "na_nz")
                   ] ++
                   stLoadSPArr (R "afn2_tg") OFF_E_TAG (R "afn_a") 60 ++
                   stLoadSPArr (R "afn2_a") OFF_E_A (R "afn_a") 65 ++
                   [ .cmpi64 (R "a2_c2") .eq (R "afn2_tg") (R "c2")
                   , .cmpi64 (R "a2_eq") .eq (R "afn2_a") (R "nadd_cid")
                   , .andi1 (R "chk_add1") (R "a2_c2") (R "a2_eq")
                   , .andi1 (R "is_add") (R "chk_add0") (R "chk_add1")
                   ])
              , .ifI64 (R "r_ad") (R "is_add")
                  [ .ops
                      ([ .callI64 (R "yw") "tlean_k_whnf" [R "st", R "aarg", R "f32"] ] ++
                       stLoadSPArr (R "ytg") OFF_E_TAG (R "yw") 70 ++
                       stLoadSPArr (R "yval") OFF_E_A (R "yw") 75 ++
                       [ .cmpi64 (R "y_is7") .eq (R "ytg") (R "c7")
                       , .cmpi64 (R "k_lt_y") .ult (R "k") (R "yval")
                       , .selectI64 (R "y_le_ki") (R "k_lt_y") (R "c0") (R "c1")
                       , .cmpi64 (R "y_le_k") .eq (R "y_le_ki") (R "c1")
                       , .andi1 (R "use_rhs") (R "y_is7") (R "y_le_k")
                       ])
                  , .ifI64 (R "r_ad_r") (R "use_rhs")
                      [ .ops
                          [ .subi64 (R "kmy") (R "k") (R "yval")
                          , .callI64 (R "rem_r") "tlean_k_alloc_e" [R "st", R "c7", R "kmy", R "c0", R "c0"]
                          , .callI64 (R "u_ar") "tlean_surf_unify_ctx" [R "st", R "afn_b", R "rem_r", R "cur_nloc", R "fuel"]
                          ]
                      ]
                      (R "u_ar")
                      [ .ops
                          ([ .callI64 (R "xw") "tlean_k_whnf" [R "st", R "afn_b", R "f32"] ] ++
                           stLoadSPArr (R "xtg") OFF_E_TAG (R "xw") 80 ++
                           stLoadSPArr (R "xval") OFF_E_A (R "xw") 85 ++
                           [ .cmpi64 (R "x_is7") .eq (R "xtg") (R "c7")
                           , .cmpi64 (R "k_lt_x") .ult (R "k") (R "xval")
                           , .selectI64 (R "x_le_ki") (R "k_lt_x") (R "c0") (R "c1")
                           , .cmpi64 (R "x_le_k") .eq (R "x_le_ki") (R "c1")
                           , .andi1 (R "use_lhs") (R "x_is7") (R "x_le_k")
                           ])
                      , .ifI64 (R "r_ad_l") (R "use_lhs")
                          [ .ops
                              [ .subi64 (R "kmx") (R "k") (R "xval")
                              , .callI64 (R "rem_l") "tlean_k_alloc_e" [R "st", R "c7", R "kmx", R "c0", R "c0"]
                              , .callI64 (R "u_al") "tlean_surf_unify_ctx" [R "st", R "aarg", R "rem_l", R "cur_nloc", R "fuel"]
                              ]
                          ]
                          (R "u_al")
                          []
                          (R "c0")
                      ]
                      (R "r_ad_l")
                  ]
                  (R "r_ad_r")
                  []
                  (R "c0")
              ]
              (R "r_ad")
          ]
          (R "r_sc")
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_unify_ctx(%st, %e1, %e2, %cur_nloc, %fuel) -> i64` (1=ok, 0=fail) -/
def lowerSurfUnifyCtx : MLIRFunc :=
  { name := "tlean_surf_unify_ctx"
  , params := [(R "st", .ptr), (R "e1", .i64), (R "e2", .i64), (R "cur_nloc", .i64), (R "fuel", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c9") 9
          , .constI64 (R "f16") 16
          , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128
          , .constI64 (R "f256_uc") 256
          , .constI64 (R "f512_uc") 512
          , .constI64 (R "f64") 64
          , .constI64 (R "any_mv_uc") 9999999
          , .constI64 (R "base") S_MVAR_BASE
          , .constI64 (R "bend") (S_MVAR_BASE + S_MVAR_CAP)
          , .cmpi64 (R "f_ok") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "e1_ok") .ugt (R "e1") (R "c0")
          , .cmpi64 (R "e2_ok") .ugt (R "e2") (R "c0")
          , .andi1 (R "e_ok") (R "e1_ok") (R "e2_ok")
          , .andi1 (R "go") (R "f_ok") (R "e_ok")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              [ .subi64 (R "f1") (R "fuel") (R "c1")
              , .callI64 (R "d1") "tlean_surf_mvar_deref_ctx" [R "st", R "e1", R "cur_nloc", R "f16"]
              , .callI64 (R "d2") "tlean_surf_mvar_deref_ctx" [R "st", R "e2", R "cur_nloc", R "f16"]
              , .cmpi64 (R "eq_d") .eq (R "d1") (R "d2")
              ]
          , .ifI64 (R "r_eq") (R "eq_d")
              [] (R "c1")
              [ .ops
                  (stLoadSPArr (R "tg1") OFF_E_TAG (R "d1") 10 ++
                   stLoadSPArr (R "a1") OFF_E_A (R "d1") 20 ++
                   stLoadSPArr (R "b1") OFF_E_B (R "d1") 30 ++
                   stLoadSPArr (R "c1e") OFF_E_C (R "d1") 40 ++
                   stLoadSPArr (R "tg2") OFF_E_TAG (R "d2") 50 ++
                   stLoadSPArr (R "a2") OFF_E_A (R "d2") 60 ++
                   stLoadSPArr (R "b2") OFF_E_B (R "d2") 70 ++
                   stLoadSPArr (R "c2e") OFF_E_C (R "d2") 80 ++
                   [ .cmpi64 (R "ic1") .eq (R "tg1") (R "c2")
                   , .cmpi64 (R "gb1") .ult (R "a1") (R "base")
                   , .selectI64 (R "gb1i") (R "gb1") (R "c0") (R "c1")
                   , .cmpi64 (R "gb1ok") .eq (R "gb1i") (R "c1")
                   , .cmpi64 (R "le1") .ult (R "a1") (R "bend")
                   , .andi1 (R "mv1a") (R "ic1") (R "gb1ok")
                   , .andi1 (R "is_mv1") (R "mv1a") (R "le1")
                   , .cmpi64 (R "ic2") .eq (R "tg2") (R "c2")
                   , .cmpi64 (R "gb2") .ult (R "a2") (R "base")
                   , .selectI64 (R "gb2i") (R "gb2") (R "c0") (R "c1")
                   , .cmpi64 (R "gb2ok") .eq (R "gb2i") (R "c1")
                   , .cmpi64 (R "le2") .ult (R "a2") (R "bend")
                   , .andi1 (R "mv2a") (R "ic2") (R "gb2ok")
                   , .andi1 (R "is_mv2") (R "mv2a") (R "le2")
                   ])
              , .ifI64 (R "r_m1") (R "is_mv1")
                  [ .ops
                      ([ .subi64 (R "m1") (R "a1") (R "base")
                       , .subi64 (R "m2s_raw") (R "a2") (R "base")
                       , .selectI64 (R "m2s") (R "is_mv2") (R "m2s_raw") (R "c0")
                       ] ++
                       stLoadSPArr (R "mn1") OFF_S_MVAR_NLOC (R "m1") 285 ++
                       stLoadSPArr (R "mn2s") OFF_S_MVAR_NLOC (R "m2s") 295 ++
                       [ .cmpi64 (R "m1_lt_m2") .ult (R "mn1") (R "mn2s")
                       , .andi1 (R "flip_mv") (R "is_mv2") (R "m1_lt_m2")
                       ])
                  , .ifI64 (R "rm1_ok") (R "flip_mv")
                      [ .ops (stStoreSPArr OFF_S_MVAR_VAL (R "m2s") (R "d1") 305 ++ bumpZonkGen 2000) ]
                      (R "c1")
                      [ .ops
                          [ .callI64 (R "occ1") "tlean_surf_has_mvar" [R "st", R "d2", R "m1", R "f32"]
                          , .cmpi64 (R "occ1_0") .eq (R "occ1") (R "c0")
                          ]
                      , .ifI64 (R "rm1_no") (R "occ1_0")
                          [ .ops [ .cmpi64 (R "dwn1") .ult (R "mn1") (R "cur_nloc") ]
                          , .ifI64 (R "rm1_as") (R "dwn1")
                              [ .ops
                                  [ .subi64 (R "del1") (R "cur_nloc") (R "mn1")
                                  , .callI64 (R "d2l") "tlean_surf_e_lower" [R "st", R "d2", R "c0", R "del1", R "mn1", R "f32"]
                                  , .cmpi64 (R "d2l_ok") .ugt (R "d2l") (R "c0")
                                  ]
                              , .ifI64 (R "rm1_lw") (R "d2l_ok")
                                  [ .ops (stStoreSPArr OFF_S_MVAR_VAL (R "m1") (R "d2l") 315 ++ bumpZonkGen 2010) ]
                                  (R "c1")
                                  [] (R "c0")
                              ]
                              (R "rm1_lw")
                              [ .ops (stStoreSPArr OFF_S_MVAR_VAL (R "m1") (R "d2") 325 ++ bumpZonkGen 2020) ]
                              (R "c1")
                          ]
                          (R "rm1_as")
                          [] (R "c0")
                      ]
                      (R "rm1_no")
                  ]
                  (R "rm1_ok")
                  [ .ifI64 (R "r_m2") (R "is_mv2")
                      [ .ops
                          ([ .subi64 (R "m2") (R "a2") (R "base") ] ++
                           stLoadSPArr (R "mn2") OFF_S_MVAR_NLOC (R "m2") 335 ++
                           [ .callI64 (R "occ2") "tlean_surf_has_mvar" [R "st", R "d1", R "m2", R "f32"]
                           , .cmpi64 (R "occ2_0") .eq (R "occ2") (R "c0")
                           ])
                      , .ifI64 (R "rm2_ok") (R "occ2_0")
                          [ .ops [ .cmpi64 (R "dwn2") .ult (R "mn2") (R "cur_nloc") ]
                          , .ifI64 (R "rm2_as") (R "dwn2")
                              [ .ops
                                  [ .subi64 (R "del2") (R "cur_nloc") (R "mn2")
                                  , .callI64 (R "d1l") "tlean_surf_e_lower" [R "st", R "d1", R "c0", R "del2", R "mn2", R "f32"]
                                  , .cmpi64 (R "d1l_ok") .ugt (R "d1l") (R "c0")
                                  ]
                              , .ifI64 (R "rm2_lw") (R "d1l_ok")
                                  [ .ops (stStoreSPArr OFF_S_MVAR_VAL (R "m2") (R "d1l") 345 ++ bumpZonkGen 2030) ]
                                  (R "c1")
                                  [] (R "c0")
                              ]
                              (R "rm2_lw")
                              [ .ops (stStoreSPArr OFF_S_MVAR_VAL (R "m2") (R "d1") 355 ++ bumpZonkGen 2040) ]
                              (R "c1")
                          ]
                          (R "rm2_as")
                          [] (R "c0")
                      ]
                      (R "rm2_ok")
                      [ .ops
                          [ .cmpi64 (R "eq_tg") .eq (R "tg1") (R "tg2")
                          , .cmpi64 (R "t_app") .eq (R "tg1") (R "c3")
                          , .cmpi64 (R "t_lam") .eq (R "tg1") (R "c4")
                          , .cmpi64 (R "t_pi") .eq (R "tg1") (R "c5")
                          , .cmpi64 (R "t_pj") .eq (R "tg1") (R "c9")
                          , .ori1 (R "t_lp") (R "t_lam") (R "t_pi")
                          , .andi1 (R "do_app") (R "eq_tg") (R "t_app")
                          , .andi1 (R "do_lp") (R "eq_tg") (R "t_lp")
                          , .andi1 (R "do_pj") (R "eq_tg") (R "t_pj")
                          ]
                      , .ifI64 (R "r_ap") (R "do_app")
                          [ .ops
                              [ .callI64 (R "ua1") "tlean_surf_unify_ctx" [R "st", R "a1", R "a2", R "cur_nloc", R "f1"]
                              , .cmpi64 (R "ua1_ok") .eq (R "ua1") (R "c1")
                              ]
                          , .ifI64 (R "rap_1") (R "ua1_ok")
                              [ .ops [ .callI64 (R "ub1") "tlean_surf_unify_ctx" [R "st", R "b1", R "b2", R "cur_nloc", R "f1"] ] ]
                              (R "ub1")
                              []
                              (R "c0")
                          , .ops [ .cmpi64 (R "ap_hit") .eq (R "rap_1") (R "c1") ]
                          , .ifI64 (R "rap_fin") (R "ap_hit")
                              [] (R "c1")
                              [ .ops
                                  [ .callI64 (R "r1_ap") "tlean_surf_is_rigid_head" [R "st", R "d1"]
                                  , .callI64 (R "r2_ap") "tlean_surf_is_rigid_head" [R "st", R "d2"]
                                  , .cmpi64 (R "r1_ap1") .eq (R "r1_ap") (R "c1")
                                  , .cmpi64 (R "r2_ap1") .eq (R "r2_ap") (R "c1")
                                  , .andi1 (R "both_rig_ap") (R "r1_ap1") (R "r2_ap1")
                                  ]
                              , .ifI64 (R "rap_fb") (R "both_rig_ap")
                                  [] (R "c0")
                                  [ .ops
                                      (stLoadSP (R "ap_nmv") S_NMVAR 410 ++
                                       [ .cmpi64 (R "ap_has_mv") .ugt (R "ap_nmv") (R "c0")
                                       , .selectI64 (R "ap_n1") (R "r1_ap1") (R "c0") (R "c1")
                                       , .cmpi64 (R "ap_nr1") .eq (R "ap_n1") (R "c1")
                                       , .andi1 (R "ap_do_z1") (R "ap_nr1") (R "ap_has_mv")
                                       , .selectI64 (R "ap_n2") (R "r2_ap1") (R "c0") (R "c1")
                                       , .cmpi64 (R "ap_nr2") .eq (R "ap_n2") (R "c1")
                                       , .andi1 (R "ap_do_z2") (R "ap_nr2") (R "ap_has_mv")
                                       ])
                                  , .ifI64 (R "z1_ap") (R "ap_do_z1")
                                      [ .ops [ .callI64 (R "z1_apv") "tlean_surf_zonk_ctx" [R "st", R "d1", R "cur_nloc", R "f512_uc"] ] ]
                                      (R "z1_apv")
                                      [] (R "d1")
                                  , .ifI64 (R "wa1") (R "r1_ap1")
                                      [] (R "d1")
                                      [ .ops [ .callI64 (R "wa1_w") "tlean_k_whnf" [R "st", R "z1_ap", R "f128"] ] ]
                                      (R "wa1_w")
                                  , .ifI64 (R "z2_ap") (R "ap_do_z2")
                                      [ .ops [ .callI64 (R "z2_apv") "tlean_surf_zonk_ctx" [R "st", R "d2", R "cur_nloc", R "f512_uc"] ] ]
                                      (R "z2_apv")
                                      [] (R "d2")
                                  , .ifI64 (R "wa2") (R "r2_ap1")
                                      [] (R "d2")
                                      [ .ops [ .callI64 (R "wa2_w") "tlean_k_whnf" [R "st", R "z2_ap", R "f128"] ] ]
                                      (R "wa2_w")
                                  , .ops
                                      [ .cmpi64 (R "sa1") .eq (R "wa1") (R "z1_ap")
                                      , .cmpi64 (R "sa2") .eq (R "wa2") (R "z2_ap")
                                      , .andi1 (R "sboth") (R "sa1") (R "sa2")
                                      , .ori1 (R "ap_any_rig") (R "r1_ap1") (R "r2_ap1")
                                      ]
                                  , .ifI64 (R "rap_fb2") (R "sboth")
                                      [ .ifI64 (R "rap_pi") (R "ap_any_rig")
                                          [] (R "c0")
                                          [ .ops [ .callI64 (R "ap_pi_res") "tlean_surf_try_proof_irrel" [R "st", R "z1_ap", R "z2_ap", R "cur_nloc", R "f1"] ] ]
                                          (R "ap_pi_res")
                                      ]
                                      (R "rap_pi")
                                      [ .ops
                                          [ .callI64 (R "uaw") "tlean_surf_unify_ctx" [R "st", R "wa1", R "wa2", R "cur_nloc", R "f1"]
                                          , .cmpi64 (R "uaw1") .eq (R "uaw") (R "c1")
                                          ]
                                      , .ifI64 (R "rap_uaw") (R "uaw1")
                                          [] (R "c1")
                                          [ .ops
                                              [ .callI64 (R "ap_hm1") "tlean_surf_has_mvar" [R "st", R "z1_ap", R "any_mv_uc", R "f128"]
                                              , .cmpi64 (R "ap_hm1_0") .eq (R "ap_hm1") (R "c0")
                                              ]
                                          , .ifI64 (R "ap_hm_c1") (R "ap_hm1_0")
                                              [ .ops
                                                  [ .callI64 (R "ap_hm2") "tlean_surf_has_mvar" [R "st", R "z2_ap", R "any_mv_uc", R "f128"]
                                                  , .cmpi64 (R "ap_hm2_0") .eq (R "ap_hm2") (R "c0")
                                                  ]
                                              , .ifI64 (R "ap_deq") (R "ap_hm2_0")
                                                  [ .ops [ .callI64 (R "ap_deq_v") "tlean_k_is_def_eq" [R "st", R "wa1", R "wa2", R "f256_uc"] ] ]
                                                  (R "ap_deq_v")
                                                  [] (R "c0")
                                              ]
                                              (R "ap_deq")
                                              [] (R "c0")
                                          ]
                                          (R "ap_hm_c1")
                                      ]
                                      (R "rap_uaw")
                                  ]
                                  (R "rap_fb2")
                              ]
                              (R "rap_fb")
                          ]
                          (R "rap_fin")
                          [ .ifI64 (R "r_lp") (R "do_lp")
                              [ .ops
                                  [ .callI64 (R "ul1") "tlean_surf_unify_ctx" [R "st", R "a1", R "a2", R "cur_nloc", R "f1"]
                                  , .cmpi64 (R "ul1_ok") .eq (R "ul1") (R "c1")
                                  ]
                              , .ifI64 (R "rlp_1") (R "ul1_ok")
                                  [ .ops
                                      [ .addi64 (R "nl1_lp") (R "cur_nloc") (R "c1")
                                      , .callI64 (R "ul2") "tlean_surf_unify_ctx" [R "st", R "b1", R "b2", R "nl1_lp", R "f1"]
                                      ]
                                  ]
                                  (R "ul2")
                                  []
                                  (R "c0")
                              , .ops
                                  [ .cmpi64 (R "lp_hit") .eq (R "rlp_1") (R "c1") ]
                              , .ifI64 (R "rlp_fin") (R "lp_hit")
                                  [] (R "c1")
                                  [ .ifI64 (R "rlp_pi") (R "t_lam")
                                      [ .ops
                                          (stLoadSP (R "lp_nmv") S_NMVAR 415 ++
                                           [ .cmpi64 (R "lp_has_mv") .ugt (R "lp_nmv") (R "c0") ])
                                      , .ifI64 (R "lp_z1") (R "lp_has_mv")
                                          [ .ops [ .callI64 (R "lp_z1v") "tlean_surf_zonk_ctx" [R "st", R "d1", R "cur_nloc", R "f512_uc"] ] ]
                                          (R "lp_z1v") [] (R "d1")
                                      , .ifI64 (R "lp_z2") (R "lp_has_mv")
                                          [ .ops [ .callI64 (R "lp_z2v") "tlean_surf_zonk_ctx" [R "st", R "d2", R "cur_nloc", R "f512_uc"] ] ]
                                          (R "lp_z2v") [] (R "d2")
                                      , .ops [ .callI64 (R "lp_pi_res") "tlean_surf_try_proof_irrel" [R "st", R "lp_z1", R "lp_z2", R "cur_nloc", R "f1"] ]
                                      ]
                                      (R "lp_pi_res")
                                      [] (R "c0")
                                  ]
                                  (R "rlp_pi")
                              ]
                              (R "rlp_fin")
                              [ .ifI64 (R "r_pj") (R "do_pj")
                                  [ .ops
                                      [ .cmpi64 (R "peq1") .eq (R "a1") (R "a2")
                                      , .cmpi64 (R "peq2") .eq (R "b1") (R "b2")
                                      , .andi1 (R "peq") (R "peq1") (R "peq2")
                                      ]
                                  , .ifI64 (R "rpj_1") (R "peq")
                                      [ .ops [ .callI64 (R "upc") "tlean_surf_unify_ctx" [R "st", R "c1e", R "c2e", R "cur_nloc", R "f1"] ] ]
                                      (R "upc")
                                      []
                                      (R "c0")
                                  , .ops [ .cmpi64 (R "pj_hit") .eq (R "rpj_1") (R "c1") ]
                                  , .ifI64 (R "rpj_fin") (R "pj_hit")
                                      [] (R "c1")
                                      [ .ops
                                          (stLoadSP (R "pj_nmv") S_NMVAR 418 ++
                                           [ .cmpi64 (R "pj_has_mv") .ugt (R "pj_nmv") (R "c0") ])
                                      , .ifI64 (R "z1_pj") (R "pj_has_mv")
                                          [ .ops [ .callI64 (R "z1_pjv") "tlean_surf_zonk_ctx" [R "st", R "d1", R "cur_nloc", R "f512_uc"] ] ]
                                          (R "z1_pjv") [] (R "d1")
                                      , .ifI64 (R "z2_pj") (R "pj_has_mv")
                                          [ .ops [ .callI64 (R "z2_pjv") "tlean_surf_zonk_ctx" [R "st", R "d2", R "cur_nloc", R "f512_uc"] ] ]
                                          (R "z2_pjv") [] (R "d2")
                                      , .ops
                                          [ .callI64 (R "wp1") "tlean_k_whnf" [R "st", R "z1_pj", R "f128"]
                                          , .callI64 (R "wp2") "tlean_k_whnf" [R "st", R "z2_pj", R "f128"]
                                          , .cmpi64 (R "sp1") .eq (R "wp1") (R "z1_pj")
                                          , .cmpi64 (R "sp2") .eq (R "wp2") (R "z2_pj")
                                          , .andi1 (R "spboth") (R "sp1") (R "sp2")
                                          ]
                                      , .ifI64 (R "rpj_fb") (R "spboth")
                                          [ .ops [ .callI64 (R "pj_pi") "tlean_surf_try_proof_irrel" [R "st", R "z1_pj", R "z2_pj", R "cur_nloc", R "f1"] ] ]
                                          (R "pj_pi")
                                          [ .ops
                                              [ .callI64 (R "upw") "tlean_surf_unify_ctx" [R "st", R "wp1", R "wp2", R "cur_nloc", R "f1"]
                                              , .cmpi64 (R "upw1") .eq (R "upw") (R "c1")
                                              ]
                                          , .ifI64 (R "rpj_upw") (R "upw1")
                                              [] (R "c1")
                                              [ .ops
                                                  [ .callI64 (R "pj_hm1") "tlean_surf_has_mvar" [R "st", R "z1_pj", R "any_mv_uc", R "f128"]
                                                  , .cmpi64 (R "pj_hm1_0") .eq (R "pj_hm1") (R "c0")
                                                  ]
                                              , .ifI64 (R "pj_hm_c1") (R "pj_hm1_0")
                                                  [ .ops
                                                      [ .callI64 (R "pj_hm2") "tlean_surf_has_mvar" [R "st", R "z2_pj", R "any_mv_uc", R "f128"]
                                                      , .cmpi64 (R "pj_hm2_0") .eq (R "pj_hm2") (R "c0")
                                                      ]
                                                  , .ifI64 (R "pj_deq") (R "pj_hm2_0")
                                                      [ .ops [ .callI64 (R "pj_deq_v") "tlean_k_is_def_eq" [R "st", R "wp1", R "wp2", R "f256_uc"] ] ]
                                                      (R "pj_deq_v")
                                                      [] (R "c0")
                                                  ]
                                                  (R "pj_deq")
                                                  [] (R "c0")
                                              ]
                                              (R "pj_hm_c1")
                                          ]
                                          (R "rpj_upw")
                                      ]
                                      (R "rpj_fb")
                                  ]
                                  (R "rpj_fin")
                                  [ .ops
                                      [ .cmpi64 (R "b1_0") .eq (R "tg1") (R "c0")
                                      , .cmpi64 (R "b2_0") .eq (R "tg2") (R "c0")
                                      , .andi1 (R "both_bv") (R "b1_0") (R "b2_0")
                                      , .cmpi64 (R "a_eq_fb") .eq (R "a1") (R "a2")
                                      , .selectI64 (R "a_nei_fb") (R "a_eq_fb") (R "c0") (R "c1")
                                      , .cmpi64 (R "a_ne_fb") .eq (R "a_nei_fb") (R "c1")
                                      , .andi1 (R "bv_diff") (R "both_bv") (R "a_ne_fb")
                                      ]
                                  , .ifI64 (R "rw_fb") (R "bv_diff")
                                      [] (R "c0")
                                      [ .ops
                                          [ .callI64 (R "r1_fb") "tlean_surf_is_rigid_head" [R "st", R "d1"]
                                          , .callI64 (R "r2_fb") "tlean_surf_is_rigid_head" [R "st", R "d2"]
                                          , .cmpi64 (R "r1_fb1") .eq (R "r1_fb") (R "c1")
                                          , .cmpi64 (R "r2_fb1") .eq (R "r2_fb") (R "c1")
                                          , .andi1 (R "both_rig_fb") (R "r1_fb1") (R "r2_fb1")
                                          , .selectI64 (R "tg_nei") (R "eq_tg") (R "c0") (R "c1")
                                          , .cmpi64 (R "tg_ne") .eq (R "tg_nei") (R "c1")
                                          , .cmpi64 (R "c1_is2") .eq (R "tg1") (R "c2")
                                          , .cmpi64 (R "c2_is2") .eq (R "tg2") (R "c2")
                                          , .andi1 (R "both_c_fb") (R "c1_is2") (R "c2_is2")
                                          , .andi1 (R "c_diff_fb") (R "both_c_fb") (R "a_ne_fb")
                                          , .ori1 (R "rig_diff0") (R "tg_ne") (R "c_diff_fb")
                                          , .andi1 (R "rig_fail") (R "both_rig_fb") (R "rig_diff0")
                                          ]
                                      , .ifI64 (R "rw_fb2") (R "rig_fail")
                                          [] (R "c0")
                                          [ .ops
                                              (stLoadSP (R "fb_nmv") S_NMVAR 420 ++
                                               [ .cmpi64 (R "fb_has_mv") .ugt (R "fb_nmv") (R "c0")
                                               , .selectI64 (R "fb_n1") (R "r1_fb1") (R "c0") (R "c1")
                                               , .cmpi64 (R "fb_nr1") .eq (R "fb_n1") (R "c1")
                                               , .andi1 (R "fb_do_z1") (R "fb_nr1") (R "fb_has_mv")
                                               , .selectI64 (R "fb_n2") (R "r2_fb1") (R "c0") (R "c1")
                                               , .cmpi64 (R "fb_nr2") .eq (R "fb_n2") (R "c1")
                                               , .andi1 (R "fb_do_z2") (R "fb_nr2") (R "fb_has_mv")
                                               ])
                                          , .ifI64 (R "z1_fb") (R "fb_do_z1")
                                              [ .ops [ .callI64 (R "z1_fbv") "tlean_surf_zonk_ctx" [R "st", R "d1", R "cur_nloc", R "f512_uc"] ] ]
                                              (R "z1_fbv")
                                              [] (R "d1")
                                          , .ifI64 (R "w1") (R "r1_fb1")
                                              [] (R "d1")
                                              [ .ops [ .callI64 (R "w1_w") "tlean_k_whnf" [R "st", R "z1_fb", R "f128"] ] ]
                                              (R "w1_w")
                                          , .ifI64 (R "z2_fb") (R "fb_do_z2")
                                              [ .ops [ .callI64 (R "z2_fbv") "tlean_surf_zonk_ctx" [R "st", R "d2", R "cur_nloc", R "f512_uc"] ] ]
                                              (R "z2_fbv")
                                              [] (R "d2")
                                          , .ifI64 (R "w2") (R "r2_fb1")
                                              [] (R "d2")
                                              [ .ops [ .callI64 (R "w2_w") "tlean_k_whnf" [R "st", R "z2_fb", R "f128"] ] ]
                                              (R "w2_w")
                                          , .ops
                                              [ .cmpi64 (R "sw1") .eq (R "w1") (R "z1_fb")
                                              , .cmpi64 (R "sw2") .eq (R "w2") (R "z2_fb")
                                              , .andi1 (R "swb") (R "sw1") (R "sw2")
                                              ]
                                          , .ifI64 (R "rw_fb3") (R "swb")
                                              [ .ops
                                                  [ .callI64 (R "deq") "tlean_k_is_def_eq" [R "st", R "z1_fb", R "z2_fb", R "f256_uc"]
                                                  , .cmpi64 (R "deq_0") .eq (R "deq") (R "c0")
                                                  ]
                                              , .ifI64 (R "r_deq") (R "deq_0")
                                                  [ .ops [ .callI64 (R "unlf") "tlean_surf_unify_nat_lit" [R "st", R "z1_fb", R "z2_fb", R "cur_nloc", R "f1"] ] ]
                                                  (R "unlf")
                                                  []
                                                  (R "c1")
                                              ]
                                              (R "r_deq")
                                              [ .ops [ .callI64 (R "uw") "tlean_surf_unify_ctx" [R "st", R "w1", R "w2", R "cur_nloc", R "f1"] ] ]
                                              (R "uw")
                                          ]
                                          (R "rw_fb3")
                                      ]
                                      (R "rw_fb2")
                                  ]
                                  (R "rw_fb")
                              ]
                              (R "r_pj")
                          ]
                          (R "r_lp")
                      ]
                      (R "r_ap")
                  ]
                  (R "r_m2")
              ]
              (R "r_m1")
          ]
          (R "r_eq")
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_unify(%st, %e1, %e2, %fuel) -> i64` (1=ok, 0=fail) -/
def lowerSurfUnify : MLIRFunc :=
  { name := "tlean_surf_unify"
  , params := [(R "st", .ptr), (R "e1", .i64), (R "e2", .i64), (R "fuel", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "f128") 128
           , .constI64 (R "f256") 256
           , .constI64 (R "f512") 512
           , .constI64 (R "any_mv") 9999999
           ] ++
           stLoadSP (R "nl") S_NLOC 10 ++
           stLoadSP (R "nmv") S_NMVAR 20 ++
           [ .cmpi64 (R "no_mv") .eq (R "nmv") (R "c0")
           , .cmpi64 (R "has_loc") .ugt (R "nl") (R "c0")
           ])
      , .ifI64 (R "res") (R "no_mv")
          [ .ifI64 (R "sc0") (R "has_loc")
              [ .ops [ .callI64 (R "sc0_v") "tlean_surf_sync_ctx" [R "st"] ] ]
              (R "sc0_v") [] (R "c0")
          , .ops [ .callI64 (R "res0") "tlean_k_is_def_eq" [R "st", R "e1", R "e2", R "f256"] ]
          ]
          (R "res0")
          [ .ops
              [ .callI64 (R "u1") "tlean_surf_unify_ctx" [R "st", R "e1", R "e2", R "nl", R "fuel"]
              , .cmpi64 (R "u1_ok") .eq (R "u1") (R "c1")
              ]
          , .ifI64 (R "r_mv") (R "u1_ok")
              [] (R "c1")
              [ .ops
                  [ .callI64 (R "z1") "tlean_surf_zonk_ctx" [R "st", R "e1", R "nl", R "f512"]
                  , .callI64 (R "z2") "tlean_surf_zonk_ctx" [R "st", R "e2", R "nl", R "f512"]
                  , .callI64 (R "hm1") "tlean_surf_has_mvar" [R "st", R "z1", R "any_mv", R "f128"]
                  , .callI64 (R "hm2") "tlean_surf_has_mvar" [R "st", R "z2", R "any_mv", R "f128"]
                  , .cmpi64 (R "hm1_0") .eq (R "hm1") (R "c0")
                  , .cmpi64 (R "hm2_0") .eq (R "hm2") (R "c0")
                  , .andi1 (R "both_closed") (R "hm1_0") (R "hm2_0")
                  ]
              , .ifI64 (R "r_hm") (R "both_closed")
                  [ .ifI64 (R "sc1") (R "has_loc")
                      [ .ops [ .callI64 (R "sc1_v") "tlean_surf_sync_ctx" [R "st"] ] ]
                      (R "sc1_v") [] (R "c0")
                  , .ops [ .callI64 (R "deq_z") "tlean_k_is_def_eq" [R "st", R "z1", R "z2", R "f256"] ]
                  ]
                  (R "deq_z")
                  [ .ops
                      (stLoadSP (R "ntc") K_NO_TY_CACHE 30 ++
                       [ .cmpi64 (R "can_ri") .eq (R "ntc") (R "c0") ])
                  , .ifI64 (R "r_ri") (R "can_ri")
                      [ .ops
                          [ .callI64 (R "ri_u") "tlean_surf_resolve_insts_from" [R "st", R "c0", R "c2"]
                          , .callI64 (R "z1_r") "tlean_surf_zonk_ctx" [R "st", R "e1", R "nl", R "f512"]
                          , .callI64 (R "z2_r") "tlean_surf_zonk_ctx" [R "st", R "e2", R "nl", R "f512"]
                          , .cmpi64 (R "eq1") .eq (R "z1_r") (R "z1")
                          , .selectI64 (R "ch1_i") (R "eq1") (R "c0") (R "c1")
                          , .cmpi64 (R "ch1") .eq (R "ch1_i") (R "c1")
                          , .cmpi64 (R "eq2") .eq (R "z2_r") (R "z2")
                          , .selectI64 (R "ch2_i") (R "eq2") (R "c0") (R "c1")
                          , .cmpi64 (R "ch2") .eq (R "ch2_i") (R "c1")
                          , .ori1 (R "ch") (R "ch1") (R "ch2")
                          ]
                      , .ifI64 (R "r_ch") (R "ch")
                          [ .ops
                              [ .callI64 (R "u2") "tlean_surf_unify_ctx" [R "st", R "z1_r", R "z2_r", R "nl", R "fuel"]
                              , .cmpi64 (R "u2_ok") .eq (R "u2") (R "c1")
                              ]
                          , .ifI64 (R "r_u2") (R "u2_ok")
                              [] (R "c1")
                              [ .ops
                                  [ .callI64 (R "z1_r2") "tlean_surf_zonk_ctx" [R "st", R "e1", R "nl", R "f512"]
                                  , .callI64 (R "z2_r2") "tlean_surf_zonk_ctx" [R "st", R "e2", R "nl", R "f512"]
                                  , .callI64 (R "hm1_r2") "tlean_surf_has_mvar" [R "st", R "z1_r2", R "any_mv", R "f128"]
                                  , .callI64 (R "hm2_r2") "tlean_surf_has_mvar" [R "st", R "z2_r2", R "any_mv", R "f128"]
                                  , .cmpi64 (R "hm1_r2_0") .eq (R "hm1_r2") (R "c0")
                                  , .cmpi64 (R "hm2_r2_0") .eq (R "hm2_r2") (R "c0")
                                  , .andi1 (R "bc_r2") (R "hm1_r2_0") (R "hm2_r2_0")
                                  ]
                              , .ifI64 (R "r_bc2") (R "bc_r2")
                                  [ .ifI64 (R "sc2") (R "has_loc")
                                      [ .ops [ .callI64 (R "sc2_v") "tlean_surf_sync_ctx" [R "st"] ] ]
                                      (R "sc2_v") [] (R "c0")
                                  , .ops [ .callI64 (R "deq_r2") "tlean_k_is_def_eq" [R "st", R "z1_r2", R "z2_r2", R "f256"] ]
                                  ]
                                  (R "deq_r2")
                                  [] (R "c0")
                              ]
                              (R "r_bc2")
                          ]
                          (R "r_u2")
                          [] (R "c0")
                      ]
                      (R "r_ch")
                      [] (R "c0")
                  ]
                  (R "r_ri")
              ]
              (R "r_hm")
          ]
          (R "r_mv")
      ]
  }

/-- `@tlean_surf_find_u_match(%st, %ph, %ru, %gu, %fuel) -> i64` (`9999999` = no match) -/
def lowerSurfFindUMatch : MLIRFunc :=
  { name := "tlean_surf_find_u_match"
  , params := [(R "st", .ptr), (R "ph", .i64), (R "ru", .i64), (R "gu", .i64), (R "fuel", .i64)]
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
          , .constI64 (R "nf") 9999999
          , .cmpi64 (R "f_ok") .ugt (R "fuel") (R "c0")
          , .cmpi64 (R "r_ok") .ugt (R "ru") (R "c0")
          , .andi1 (R "go") (R "f_ok") (R "r_ok")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              ([ .subi64 (R "f1") (R "fuel") (R "c1") ] ++
               stLoadSPArr (R "rtg") OFF_U_TAG (R "ru") 10 ++
               stLoadSPArr (R "ra") OFF_U_A (R "ru") 20 ++
               stLoadSPArr (R "rb") OFF_U_B (R "ru") 30 ++
               [ .cmpi64 (R "is_par") .eq (R "rtg") (R "c4")
               , .cmpi64 (R "is_suc") .eq (R "rtg") (R "c1")
               , .cmpi64 (R "is_max") .eq (R "rtg") (R "c2")
               , .cmpi64 (R "is_imx") .eq (R "rtg") (R "c3")
               , .ori1 (R "is_bin") (R "is_max") (R "is_imx")
               ])
          , .ifI64 (R "r_p") (R "is_par")
              [ .ops
                  [ .cmpi64 (R "pm") .eq (R "ra") (R "ph")
                  , .selectI64 (R "pv") (R "pm") (R "gu") (R "nf")
                  ]
              ]
              (R "pv")
              [ .ifI64 (R "r_s") (R "is_suc")
                  [ .ops
                      (stLoadSPArr (R "gtg") OFF_U_TAG (R "gu") 40 ++
                       stLoadSPArr (R "ga") OFF_U_A (R "gu") 50 ++
                       [ .cmpi64 (R "g_suc") .eq (R "gtg") (R "c1") ])
                  , .ifI64 (R "rs_in") (R "g_suc")
                      [ .ops [ .callI64 (R "sm") "tlean_surf_find_u_match" [R "st", R "ph", R "ra", R "ga", R "f1"] ] ]
                      (R "sm")
                      []
                      (R "nf")
                  ]
                  (R "rs_in")
                  [ .ifI64 (R "r_b") (R "is_bin")
                      [ .ops
                          [ .callI64 (R "ma") "tlean_surf_find_u_match" [R "st", R "ph", R "ra", R "gu", R "f1"]
                          , .cmpi64 (R "ma_eq") .eq (R "ma") (R "nf")
                          , .selectI64 (R "ma_oki") (R "ma_eq") (R "c0") (R "c1")
                          , .cmpi64 (R "ma_ok") .eq (R "ma_oki") (R "c1")
                          ]
                      , .ifI64 (R "rb_in") (R "ma_ok")
                          []
                          (R "ma")
                          [ .ops [ .callI64 (R "mb") "tlean_surf_find_u_match" [R "st", R "ph", R "rb", R "gu", R "f1"] ] ]
                          (R "mb")
                      ]
                      (R "rb_in")
                      []
                      (R "nf")
                  ]
                  (R "r_b")
              ]
              (R "r_s")
          ]
          (R "r_p")
          []
          (R "nf")
      ]
  }

/-- `@tlean_surf_inst_upool(%st, %iup_p, %inuniv, %ity0, %gty) -> i64` (matches goal head levels) -/
def lowerSurfInstUpool : MLIRFunc :=
  { name := "tlean_surf_inst_upool"
  , params := [(R "st", .ptr), (R "iup_p", .i64), (R "inuniv", .i64), (R "ity0", .i64), (R "gty", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c16") 16
          , .constI64 (R "c64") 64
          , .constI64 (R "f16") 16
          , .constI64 (R "nf") 9999999
          ]
      , .whileI64 "ghu" [R "gty", R "c0"]
          [R "gw", R "gc"]
          (stLoadSPArr (R "gwtg") OFF_E_TAG (R "gw") 10 ++
           [ .cmpi64 (R "gw_ap") .eq (R "gwtg") (R "c3")
           , .cmpi64 (R "gc_lt") .ult (R "gc") (R "c64")
           , .andi1 (R "gh_go") (R "gw_ap") (R "gc_lt")
           ])
          (R "gh_go")
          [R "bgw", R "bgc"]
          (stLoadSPArr (R "bgfn") OFF_E_A (R "bgw") 20 ++
           [ .addi64 (R "bgc1") (R "bgc") (R "c1") ])
          [R "bgfn", R "bgc1"]
      , .ops
          (stLoadSPArr (R "ghtg") OFF_E_TAG (.proj "ghu" 0) 30 ++
           stLoadSPArr (R "ghcid") OFF_E_A (.proj "ghu" 0) 40 ++
           stLoadSPArr (R "glvls") OFF_E_B (.proj "ghu" 0) 50 ++
           [ .cmpi64 (R "gh_c2") .eq (R "ghtg") (R "c2")
           , .cmpi64 (R "gl_nz") .ugt (R "glvls") (R "c0")
           , .andi1 (R "chk_gnz") (R "gh_c2") (R "gl_nz")
           ])
      , .ifI64 (R "gnz") (R "chk_gnz")
          [ .whileI64 "gnw" [R "glvls", R "c0", R "c0"]
              [R "gp", R "gn", R "ghit"]
              [ .cmpi64 (R "gp_nz") .ugt (R "gp") (R "c0")
              , .cmpi64 (R "gn_lt") .ult (R "gn") (R "c16")
              , .cmpi64 (R "gh0") .eq (R "ghit") (R "c0")
              , .andi1 (R "gn_a0") (R "gp_nz") (R "gn_lt")
              , .andi1 (R "gn_go") (R "gn_a0") (R "gh0")
              ]
              (R "gn_go")
              [R "bgp", R "bgn", R "bgh"]
              (stLoadSPArr (R "gv") OFF_P_VAL (R "bgp") 60 ++
               stLoadSPArr (R "gnx") OFF_P_NEXT (R "bgp") 70 ++
               [ .callI64 (R "gz") "tlean_k_u_is_zero" [R "st", R "gv", R "f16"]
               , .cmpi64 (R "gnz_i") .eq (R "gz") (R "c0")
               , .selectI64 (R "ngh") (R "gnz_i") (R "c1") (R "c0")
               , .addi64 (R "bgn1") (R "bgn") (R "c1")
               ])
              [R "gnx", R "bgn1", R "ngh"]
          ]
          (.proj "gnw" 2)
          []
          (R "c0")
      , .ops [ .cmpi64 (R "do_m") .eq (R "gnz") (R "c1") ]
      , .ifI64 (R "rlvls_ok") (R "do_m")
          [ .whileI64 "ipi" [R "ity0", R "c0"]
              [R "ie", R "ic"]
              (stLoadSPArr (R "ietg") OFF_E_TAG (R "ie") 80 ++
               [ .cmpi64 (R "i_pi") .eq (R "ietg") (R "c5")
               , .cmpi64 (R "i_lt") .ult (R "ic") (R "c64")
               , .andi1 (R "i_go") (R "i_pi") (R "i_lt")
               ])
              (R "i_go")
              [R "bie", R "bic"]
              (stLoadSPArr (R "ibd") OFF_E_B (R "bie") 90 ++
               [ .addi64 (R "bic1") (R "bic") (R "c1") ])
              [R "ibd", R "bic1"]
          , .whileI64 "iha" [(.proj "ipi" 0), R "c0"]
              [R "ae", R "ac"]
              (stLoadSPArr (R "aetg") OFF_E_TAG (R "ae") 100 ++
               [ .cmpi64 (R "a_ap") .eq (R "aetg") (R "c3")
               , .cmpi64 (R "a_lt") .ult (R "ac") (R "c64")
               , .andi1 (R "a_go") (R "a_ap") (R "a_lt")
               ])
              (R "a_go")
              [R "bae", R "bac"]
              (stLoadSPArr (R "bafn") OFF_E_A (R "bae") 110 ++
               [ .addi64 (R "bac1") (R "bac") (R "c1") ])
              [R "bafn", R "bac1"]
          , .ops
              (stLoadSPArr (R "rhtg") OFF_E_TAG (.proj "iha" 0) 120 ++
               stLoadSPArr (R "rhcid") OFF_E_A (.proj "iha" 0) 130 ++
               stLoadSPArr (R "rlvls") OFF_E_B (.proj "iha" 0) 140 ++
               [ .cmpi64 (R "rh_c2") .eq (R "rhtg") (R "c2")
               , .cmpi64 (R "same_h") .eq (R "rhcid") (R "ghcid")
               , .andi1 (R "sm_ok") (R "rh_c2") (R "same_h")
               , .selectI64 (R "rl_out") (R "sm_ok") (R "rlvls") (R "c0")
               ])
          ]
          (R "rl_out")
          []
          (R "c0")
      , .whileStmts "iup" [R "inuniv", R "c0"]
          [R "ui", R "up"]
          [ .cmpi64 (R "ug0") .ugt (R "ui") (R "c0") ]
          (R "ug0")
          [R "bui", R "bup"]
          [ .ops
              [ .subi64 (R "bui1") (R "bui") (R "c1")
              , .cmpi64 (R "use_m") .ugt (R "rlvls_ok") (R "c0")
              ]
          , .ifI64 (R "ulvl") (R "use_m")
              [ .whileI64 "wp" [R "iup_p", R "c0"]
                  [R "pp", R "pc"]
                  [ .cmpi64 (R "pc_lt") .ult (R "pc") (R "bui1")
                  , .cmpi64 (R "pp_nz") .ugt (R "pp") (R "c0")
                  , .andi1 (R "wp_go") (R "pc_lt") (R "pp_nz")
                  ]
                  (R "wp_go")
                  [R "bpp", R "bpc"]
                  (stLoadSPArr (R "pnx") OFF_P_NEXT (R "bpp") 150 ++
                   [ .addi64 (R "bpc1") (R "bpc") (R "c1") ])
                  [R "pnx", R "bpc1"]
              , .ops [ .cmpi64 (R "has_pp") .ugt (.proj "wp" 0) (R "c0") ]
              , .ifI64 (R "mu") (R "has_pp")
                  [ .ops (stLoadSPArr (R "ph") OFF_P_VAL (.proj "wp" 0) 160)
                  , .whileI64 "mw" [R "rlvls_ok", R "glvls", R "c0", R "nf"]
                      [R "rp", R "gp2", R "mc", R "mres"]
                      [ .cmpi64 (R "rp_nz") .ugt (R "rp") (R "c0")
                      , .cmpi64 (R "gp2_nz") .ugt (R "gp2") (R "c0")
                      , .cmpi64 (R "mc_lt") .ult (R "mc") (R "c16")
                      , .cmpi64 (R "mr_nf") .eq (R "mres") (R "nf")
                      , .andi1 (R "ma0") (R "rp_nz") (R "gp2_nz")
                      , .andi1 (R "ma1") (R "mc_lt") (R "mr_nf")
                      , .andi1 (R "mw_go") (R "ma0") (R "ma1")
                      ]
                      (R "mw_go")
                      [R "brp", R "bgp2", R "bmc", R "bmr"]
                      (stLoadSPArr (R "rv") OFF_P_VAL (R "brp") 170 ++
                       stLoadSPArr (R "rnx") OFF_P_NEXT (R "brp") 180 ++
                       stLoadSPArr (R "gv2") OFF_P_VAL (R "bgp2") 190 ++
                       stLoadSPArr (R "gnx2") OFF_P_NEXT (R "bgp2") 200 ++
                       [ .callI64 (R "mv_u") "tlean_surf_find_u_match" [R "st", R "ph", R "rv", R "gv2", R "f16"]
                       , .addi64 (R "bmc1") (R "bmc") (R "c1")
                       ])
                      [R "rnx", R "gnx2", R "bmc1", R "mv_u"]
                  , .ops
                      [ .cmpi64 (R "m_eq") .eq (.proj "mw" 3) (R "nf")
                      , .selectI64 (R "m_oki") (R "m_eq") (R "c0") (R "c1")
                      , .cmpi64 (R "m_ok") .eq (R "m_oki") (R "c1")
                      , .selectI64 (R "mu_sel") (R "m_ok") (.proj "mw" 3) (R "c0")
                      ]
                  ]
                  (R "mu_sel")
                  []
                  (R "c0")
              ]
              (R "mu")
              []
              (R "c0")
          , .ops [ .callI64 (R "nup") "tlean_k_pool_cons" [R "st", R "ulvl", R "bup"] ]
          ]
          [R "bui1", R "nup"]
      , .ops [ .addi64 (R "res") (.proj "iup" 1) (R "c0") ]
      ]
  }

/-- `@tlean_surf_is_rigid_head(%st, %e) -> i64` (`1` iff `%e` cannot head-reduce) -/
def lowerSurfIsRigidHead : MLIRFunc :=
  { name := "tlean_surf_is_rigid_head"
  , params := [(R "st", .ptr), (R "e", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c32") 32
          , .constI64 (R "ccap") C_CAP
          ]
      , .whileI64 "rh" [R "e", R "c0"]
          [R "he", R "hc"]
          (stLoadSPArr (R "htg") OFF_E_TAG (R "he") 10 ++
           [ .cmpi64 (R "h_is3") .eq (R "htg") (R "c3")
           , .cmpi64 (R "h_lt") .ult (R "hc") (R "c32")
           , .andi1 (R "h_go") (R "h_is3") (R "h_lt")
           ])
          (R "h_go")
          [R "bhe", R "bhc"]
          (stLoadSPArr (R "hfn") OFF_E_A (R "bhe") 20 ++
           [ .addi64 (R "bhc1") (R "bhc") (R "c1") ])
          [R "hfn", R "bhc1"]
      , .ops
          (stLoadSPArr (R "ftg") OFF_E_TAG (.proj "rh" 0) 30 ++
           stLoadSPArr (R "fa") OFF_E_A (.proj "rh" 0) 40 ++
           [ .cmpi64 (R "hc0") .eq (.proj "rh" 1) (R "c0")
           , .cmpi64 (R "t0") .eq (R "ftg") (R "c0")
           , .cmpi64 (R "t1") .eq (R "ftg") (R "c1")
           , .cmpi64 (R "t4") .eq (R "ftg") (R "c4")
           , .andi1 (R "t4_ok") (R "t4") (R "hc0")
           , .cmpi64 (R "t5") .eq (R "ftg") (R "c5")
           , .cmpi64 (R "t8") .eq (R "ftg") (R "c8")
           , .ori1 (R "o01") (R "t0") (R "t1")
           , .ori1 (R "o45") (R "t4_ok") (R "t5")
           , .ori1 (R "o0145") (R "o01") (R "o45")
           , .ori1 (R "nc_rig") (R "o0145") (R "t8")
           , .cmpi64 (R "is_c2") .eq (R "ftg") (R "c2")
           , .cmpi64 (R "lt_cc") .ult (R "fa") (R "ccap")
           , .andi1 (R "c_ok") (R "is_c2") (R "lt_cc")
           , .selectI64 (R "sc") (R "c_ok") (R "fa") (R "c0")
           ] ++
           stLoadSPArr (R "fdef") OFF_C_DEF (R "sc") 50 ++
           [ .cmpi64 (R "d3") .eq (R "fdef") (R "c3")
           , .cmpi64 (R "d4") .eq (R "fdef") (R "c4")
           , .ori1 (R "d_rig") (R "d3") (R "d4")
           , .andi1 (R "c_rig") (R "c_ok") (R "d_rig")
           , .ori1 (R "is_rig") (R "nc_rig") (R "c_rig")
           , .selectI64 (R "res") (R "is_rig") (R "c1") (R "c0")
           ])
      ]
  }

/-- `@tlean_surf_arg0_raw_cid(%st, %ty, %arg_idx) -> i64` (`0` if not a `Const`, else raw head `cid` of `arg_idx` without `whnf`, including `OFF_C_DEF == 2`) -/
def lowerSurfArg0RawCid : MLIRFunc :=
  { name := "tlean_surf_arg0_raw_cid"
  , params := [(R "st", .ptr), (R "ty", .i64), (R "arg_idx", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c32") 32
          , .constI64 (R "c64") 64
          , .constI64 (R "ccap") C_CAP
          ]
      , .whileI64 "api" [R "ty", R "c0"]
          [R "pe", R "pc"]
          (stLoadSPArr (R "ptg") OFF_E_TAG (R "pe") 10 ++
           [ .cmpi64 (R "p_is5") .eq (R "ptg") (R "c5")
           , .cmpi64 (R "p_lt") .ult (R "pc") (R "c64")
           , .andi1 (R "p_go") (R "p_is5") (R "p_lt")
           ])
          (R "p_go")
          [R "bpe", R "bpc"]
          (stLoadSPArr (R "pbd") OFF_E_B (R "bpe") 20 ++
           [ .addi64 (R "bpc1") (R "bpc") (R "c1") ])
          [R "pbd", R "bpc1"]
      , .whileI64 "aap" [(.proj "api" 0), R "c0", R "c0", R "c0"]
          [R "ae", R "a0", R "a1", R "ac"]
          (stLoadSPArr (R "atg") OFF_E_TAG (R "ae") 30 ++
           [ .cmpi64 (R "a_is3") .eq (R "atg") (R "c3")
           , .cmpi64 (R "a_lt") .ult (R "ac") (R "c32")
           , .andi1 (R "a_go") (R "a_is3") (R "a_lt")
           ])
          (R "a_go")
          [R "bae", R "ba0", R "ba1", R "bac"]
          (stLoadSPArr (R "afn") OFF_E_A (R "bae") 40 ++
           stLoadSPArr (R "aag") OFF_E_B (R "bae") 50 ++
           [ .addi64 (R "bac1") (R "bac") (R "c1") ])
          [R "afn", R "aag", R "ba0", R "bac1"]
      , .ops
          [ .cmpi64 (R "want_a1") .eq (R "arg_idx") (R "c1")
          , .selectI64 (R "asel") (R "want_a1") (.proj "aap" 2) (.proj "aap" 1)
          , .cmpi64 (R "has_a0") .ugt (R "asel") (R "c0")
          ]
      , .ifI64 (R "res") (R "has_a0")
          [ .whileI64 "ahd" [R "asel", R "c0"]
              [R "he", R "hc"]
              (stLoadSPArr (R "htg") OFF_E_TAG (R "he") 60 ++
               [ .cmpi64 (R "h_is3") .eq (R "htg") (R "c3")
               , .cmpi64 (R "h_lt") .ult (R "hc") (R "c32")
               , .andi1 (R "h_go") (R "h_is3") (R "h_lt")
               ])
              (R "h_go")
              [R "bhe", R "bhc"]
              (stLoadSPArr (R "hfn") OFF_E_A (R "bhe") 70 ++
               [ .addi64 (R "bhc1") (R "bhc") (R "c1") ])
              [R "hfn", R "bhc1"]
          , .ops
              (stLoadSPArr (R "ftg") OFF_E_TAG (.proj "ahd" 0) 80 ++
               stLoadSPArr (R "fcid") OFF_E_A (.proj "ahd" 0) 90 ++
               [ .cmpi64 (R "f_c2") .eq (R "ftg") (R "c2")
               , .cmpi64 (R "f_lt") .ult (R "fcid") (R "ccap")
               , .andi1 (R "f_ok") (R "f_c2") (R "f_lt")
               , .selectI64 (R "sf") (R "f_ok") (R "fcid") (R "c0")
               ] ++
               stLoadSPArr (R "fdef") OFF_C_DEF (R "sf") 100 ++
               [ .cmpi64 (R "fd1") .eq (R "fdef") (R "c1")
               , .cmpi64 (R "fd2") .eq (R "fdef") (R "c2")
               , .cmpi64 (R "fd3") .eq (R "fdef") (R "c3")
               , .ori1 (R "fd12") (R "fd1") (R "fd2")
               , .ori1 (R "f_rig") (R "fd12") (R "fd3")
               , .andi1 (R "f_hit") (R "f_ok") (R "f_rig")
               , .selectI64 (R "hit_cid") (R "f_hit") (R "fcid") (R "c0")
               ])
          ]
          (R "hit_cid")
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_arg0_cid(%st, %ty, %do_whnf, %arg_idx) -> i64` (`0` = wildcard/reducible, else rigid head `cid` of `arg_idx`) -/
def lowerSurfArg0Cid : MLIRFunc :=
  { name := "tlean_surf_arg0_cid"
  , params := [(R "st", .ptr), (R "ty", .i64), (R "do_whnf", .i64), (R "arg_idx", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c16") 16
          , .constI64 (R "c32") 32
          , .constI64 (R "c64") 64
          , .constI64 (R "ccap") C_CAP
          ]
      , .whileI64 "api" [R "ty", R "c0"]
          [R "pe", R "pc"]
          (stLoadSPArr (R "ptg") OFF_E_TAG (R "pe") 10 ++
           [ .cmpi64 (R "p_is5") .eq (R "ptg") (R "c5")
           , .cmpi64 (R "p_lt") .ult (R "pc") (R "c64")
           , .andi1 (R "p_go") (R "p_is5") (R "p_lt")
           ])
          (R "p_go")
          [R "bpe", R "bpc"]
          (stLoadSPArr (R "pbd") OFF_E_B (R "bpe") 20 ++
           [ .addi64 (R "bpc1") (R "bpc") (R "c1") ])
          [R "pbd", R "bpc1"]
      , .whileI64 "aap" [(.proj "api" 0), R "c0", R "c0", R "c0"]
          [R "ae", R "a0", R "a1", R "ac"]
          (stLoadSPArr (R "atg") OFF_E_TAG (R "ae") 30 ++
           [ .cmpi64 (R "a_is3") .eq (R "atg") (R "c3")
           , .cmpi64 (R "a_lt") .ult (R "ac") (R "c32")
           , .andi1 (R "a_go") (R "a_is3") (R "a_lt")
           ])
          (R "a_go")
          [R "bae", R "ba0", R "ba1", R "bac"]
          (stLoadSPArr (R "afn") OFF_E_A (R "bae") 40 ++
           stLoadSPArr (R "aag") OFF_E_B (R "bae") 50 ++
           [ .addi64 (R "bac1") (R "bac") (R "c1") ])
          [R "afn", R "aag", R "ba0", R "bac1"]
      , .ops
          [ .cmpi64 (R "want_a1") .eq (R "arg_idx") (R "c1")
          , .selectI64 (R "asel") (R "want_a1") (.proj "aap" 2) (.proj "aap" 1)
          , .cmpi64 (R "has_a0") .ugt (R "asel") (R "c0")
          , .cmpi64 (R "dw1") .eq (R "do_whnf") (R "c1")
          , .andi1 (R "do_w") (R "has_a0") (R "dw1")
          ]
      , .ifI64 (R "a0_e") (R "do_w")
          [ .ops [ .callI64 (R "a0_w") "tlean_k_whnf" [R "st", R "asel", R "c16"] ] ]
          (R "a0_w")
          []
          (R "asel")
      , .whileI64 "ahd" [R "a0_e", R "c0"]
          [R "he", R "hc"]
          (stLoadSPArr (R "htg") OFF_E_TAG (R "he") 60 ++
           [ .cmpi64 (R "h_is3") .eq (R "htg") (R "c3")
           , .cmpi64 (R "h_lt") .ult (R "hc") (R "c32")
           , .andi1 (R "h_go") (R "h_is3") (R "h_lt")
           ])
          (R "h_go")
          [R "bhe", R "bhc"]
          (stLoadSPArr (R "hfn") OFF_E_A (R "bhe") 70 ++
           [ .addi64 (R "bhc1") (R "bhc") (R "c1") ])
          [R "hfn", R "bhc1"]
      , .ops
          (stLoadSPArr (R "ftg") OFF_E_TAG (.proj "ahd" 0) 80 ++
           stLoadSPArr (R "fcid") OFF_E_A (.proj "ahd" 0) 90 ++
           [ .cmpi64 (R "f_c2") .eq (R "ftg") (R "c2")
           , .cmpi64 (R "f_lt") .ult (R "fcid") (R "ccap")
           , .andi1 (R "f_ok") (R "f_c2") (R "f_lt")
           , .selectI64 (R "sf") (R "f_ok") (R "fcid") (R "c0")
           ] ++
           stLoadSPArr (R "fdef") OFF_C_DEF (R "sf") 100 ++
           [ .cmpi64 (R "fd1") .eq (R "fdef") (R "c1")
           , .cmpi64 (R "fd3") .eq (R "fdef") (R "c3")
           , .ori1 (R "f_rig") (R "fd1") (R "fd3")
           , .andi1 (R "f_hit") (R "f_ok") (R "f_rig")
           , .selectI64 (R "res") (R "f_hit") (R "fcid") (R "c0")
           ])
      ]
  }

/-- `@tlean_surf_unify_class_head(%st, %cand_ty, %goal_ty, %fuel) -> i64`
    Walks `App` spines in lockstep: unifies heads first, unifies args that succeed,
    and only defers instance-implicit (`bi == 2`) class parameters containing mvars. -/
def lowerSurfUnifyClassHead : MLIRFunc :=
  { name := "tlean_surf_unify_class_head"
  , params := [(R "st", .ptr), (R "cand_ty", .i64), (R "goal_ty", .i64), (R "fuel", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c16") 16
          , .constI64 (R "f32") 32
          , .constI64 (R "f64") 64
          , .constI64 (R "nf") 9999999
          , .constI64 (R "ccap_uch") C_CAP
          , .constI64 (R "scap_uch") S_SYM_CAP
          ]
      , .whileI64 "uch_hd" [R "cand_ty", R "goal_ty", R "c0"]
          [R "hd_c", R "hd_g", R "hd_cnt"]
          (stLoadSPArr (R "htg_c") OFF_E_TAG (R "hd_c") 100 ++
           stLoadSPArr (R "htg_g") OFF_E_TAG (R "hd_g") 110 ++
           [ .cmpi64 (R "hc_ap") .eq (R "htg_c") (R "c3")
           , .cmpi64 (R "hg_ap") .eq (R "htg_g") (R "c3")
           , .cmpi64 (R "hlt16") .ult (R "hd_cnt") (R "c16")
           , .andi1 (R "hgo0") (R "hc_ap") (R "hg_ap")
           , .andi1 (R "hgo") (R "hgo0") (R "hlt16")
           ])
          (R "hgo")
          [R "bhdc", R "bhdg", R "bhdcnt"]
          (stLoadSPArr (R "bhcfn") OFF_E_A (R "bhdc") 120 ++
           stLoadSPArr (R "bhgfn") OFF_E_A (R "bhdg") 130 ++
           [ .addi64 (R "bhdcnt1") (R "bhdcnt") (R "c1") ])
          [R "bhcfn", R "bhgfn", R "bhdcnt1"]
      , .ops
          ([ .callI64 (R "hu") "tlean_surf_unify" [R "st", (.proj "uch_hd" 0), (.proj "uch_hd" 1), R "f64"]
           , .cmpi64 (R "hu1") .eq (R "hu") (R "c1")
           ] ++
           stLoadSPArr (R "ftg_c") OFF_E_TAG (.proj "uch_hd" 0) 140 ++
           stLoadSPArr (R "hcid") OFF_E_A (.proj "uch_hd" 0) 150 ++
           [ .cmpi64 (R "ftg2") .eq (R "ftg_c") (R "c2")
           , .cmpi64 (R "hcid_ok") .ult (R "hcid") (R "ccap_uch")
           , .andi1 (R "hd_ok0") (R "hu1") (R "ftg2")
           , .andi1 (R "hd_ok") (R "hd_ok0") (R "hcid_ok")
           ])
      , .ifI64 (R "res") (R "hd_ok")
          [ .ops
              ([ .cmpi64 (R "h_scap") .ult (R "hcid") (R "scap_uch")
               , .selectI64 (R "shcid") (R "h_scap") (R "hcid") (R "c0")
               ] ++
               stLoadSPArr (R "hbinfo_raw") OFF_S_SYM_BINFO (R "shcid") 160 ++
               [ .selectI64 (R "hbinfo") (R "h_scap") (R "hbinfo_raw") (R "c0") ])
          , .whileStmts "uch" [R "cand_ty", R "goal_ty", R "c0", R "c1"]
              [R "cur_c", R "cur_g", R "cnt", R "ok"]
              [ .cmpi64 (R "lt_na") .ult (R "cnt") (.proj "uch_hd" 2)
              , .cmpi64 (R "ok1") .eq (R "ok") (R "c1")
              , .andi1 (R "go") (R "lt_na") (R "ok1")
              ]
              (R "go")
              [R "bc", R "bg", R "bcnt", R "bok"]
              [ .ops
                  (stLoadSPArr (R "cfn") OFF_E_A (R "bc") 170 ++
                   stLoadSPArr (R "carg") OFF_E_B (R "bc") 180 ++
                   stLoadSPArr (R "gfn") OFF_E_A (R "bg") 190 ++
                   stLoadSPArr (R "garg") OFF_E_B (R "bg") 200 ++
                   stLoadSPArr (R "cat") OFF_E_TAG (R "carg") 210 ++
                   stLoadSPArr (R "gat") OFF_E_TAG (R "garg") 220 ++
                   [ .cmpi64 (R "caApp") .eq (R "cat") (R "c3")
                   , .cmpi64 (R "gaApp") .eq (R "gat") (R "c3")
                   , .andi1 (R "apps") (R "caApp") (R "gaApp")
                   , .cmpi64 (R "canDescend") .ugt (R "fuel") (R "c0")
                   , .andi1 (R "descend") (R "apps") (R "canDescend") ])
              , .ifI64 (R "uok") (R "descend")
                  [ .ops [ .cmpi64 (R "deep") .ugt (R "fuel") (R "c2") ]
                  , .ifI64 (R "projMatch") (R "deep")
                      [ .ops [ .subi64 (R "step") (R "fuel") (R "c1")
                             , .callI64 (R "matched") "tlean_surf_unify_class_head" [R "st", R "carg", R "garg", R "step"] ] ]
                      (R "matched") [] (R "c0")
                  ] (R "projMatch")
                  [ .ops [ .callI64 (R "leaf") "tlean_surf_unify" [R "st", R "carg", R "garg", R "f64"] ] ]
                  (R "leaf")
              , .ops [ .cmpi64 (R "u1") .eq (R "uok") (R "c1") ]
              , .ifI64 (R "nok") (R "u1")
                  [] (R "c1")
                  [ .ops
                      [ .subi64 (R "n1") (.proj "uch_hd" 2) (R "c1")
                      , .subi64 (R "arg_idx") (R "n1") (R "bcnt")
                      , .shli64 (R "sh_bi") (R "arg_idx") (R "c1")
                      , .shrui64 (R "bv_sh") (R "hbinfo") (R "sh_bi")
                      , .andi64 (R "biv") (R "bv_sh") (R "c3")
                      , .cmpi64 (R "is_inst_p") .eq (R "biv") (R "c2")
                      ]
                  , .ifI64 (R "nok_m") (R "is_inst_p")
                      [ .ops
                          [ .callI64 (R "hm") "tlean_surf_has_mvar" [R "st", R "carg", R "nf", R "f32"]
                          , .cmpi64 (R "has_m") .eq (R "hm") (R "c1")
                          , .selectI64 (R "nok_hm") (R "has_m") (R "c1") (R "c0")
                          ]
                      ]
                      (R "nok_hm")
                      [ .ops [ .cmpi64 (R "more") .ugt (R "fuel") (R "c0") ]
                      , .ifI64 (R "subHead") (R "more")
                          [ .ops [ .subi64 (R "fuel1") (R "fuel") (R "c1")
                                 , .callI64 (R "resSub") "tlean_surf_unify_class_head" [R "st", R "carg", R "garg", R "fuel1"] ] ]
                          (R "resSub") [] (R "c0")
                      ]
                      (R "subHead")
                  ]
                  (R "nok_m")
              , .ops [ .addi64 (R "bcnt1") (R "bcnt") (R "c1") ]
              ]
              [R "cfn", R "gfn", R "bcnt1", R "nok"]
          ]
          (.proj "uch" 3)
          []
          (R "c0")
      ]
  }

/-- Bound recursive search independently of local projection traversal. -/
def surfaceInstanceDepth : Nat := 16
/-- A candidate whose conclusion ends in its most recently bound parameter
    can match the goal's final argument without reducing that argument. -/
def lowerSurfFinalParameter : MLIRFunc :=
  { name := "tlean_surf_final_parameter"
  , params := [(R "st", .ptr), (R "ty", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
    [ .ops [ .constI64 (R "zero") 0, .constI64 (R "one") 1
           , .constI64 (R "app") 3, .constI64 (R "pi") 5, .constI64 (R "limit") 64 ]
    , .whileI64 "strip" [R "ty", R "zero"]
        [R "cur", R "i"]
        (stLoadSPArr (R "tag") OFF_E_TAG (R "cur") 10 ++
         [ .cmpi64 (R "isPi") .eq (R "tag") (R "pi")
         , .cmpi64 (R "room") .ult (R "i") (R "limit")
         , .andi1 (R "go") (R "isPi") (R "room") ])
        (R "go")
        [R "binder", R "idx"]
        (stLoadSPArr (R "body") OFF_E_B (R "binder") 20 ++
         [ .addi64 (R "next") (R "idx") (R "one") ])
        [R "body", R "next"]
    , .ops
        (stLoadSPArr (R "kind") OFF_E_TAG (.proj "strip" 0) 30 ++
         stLoadSPArr (R "arg") OFF_E_B (.proj "strip" 0) 40 ++
         [ .cmpi64 (R "hasParam") .ugt (.proj "strip" 1) (R "zero")
         , .cmpi64 (R "isApp") .eq (R "kind") (R "app")
         , .andi1 (R "check") (R "hasParam") (R "isApp") ])
    , .ifI64 (R "result") (R "check")
        [ .ops
            (stLoadSPArr (R "atg") OFF_E_TAG (R "arg") 50 ++
             stLoadSPArr (R "aix") OFF_E_A (R "arg") 60 ++
             [ .cmpi64 (R "isVar") .eq (R "atg") (R "zero")
             , .cmpi64 (R "last") .eq (R "aix") (R "zero")
             , .andi1 (R "match") (R "isVar") (R "last")
             , .selectI64 (R "bit") (R "match") (R "one") (R "zero") ])
        ] (R "bit") [] (R "zero")
    ]
  }

/-- The regular search retains its original depth. Proof instances which
    abstract their final argument use ten frames, then twelve below depth two.
    A multiplication goal may need sixteen for nested quotient projections. -/
def lowerSurfSynthInst : MLIRFunc :=
  { name := "tlean_surf_synth_core"
  , params := [(R "st", .ptr), (R "goal", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "result"
  , stmts :=
      [ .ops
          ([ .constI64 (R "initial") 8
           , .constI64 (R "normal") 0
           , .constI64 (R "alternate") 1
           , .constI64 (R "mulPolicy") 2
           , .constI64 (R "app") 3
           , .constI64 (R "exprCap") E_CAP
           , .constI64 (R "constCap") C_CAP
           , .constI64 (R "mulHash") (surfHashBytes [77, 117, 108])
           , .cmpi64 (R "inArena") .ult (R "goal") (R "exprCap")
           , .selectI64 (R "gi") (R "inArena") (R "goal") (R "normal") ] ++
           stLoadSPArr (R "gt") OFF_E_TAG (R "gi") 20 ++
           stLoadSPArr (R "ga") OFF_E_A (R "gi") 30 ++
           [ .cmpi64 (R "isApp") .eq (R "gt") (R "app")
           , .selectI64 (R "fn") (R "isApp") (R "ga") (R "normal") ] ++
           stLoadSPArr (R "ft") OFF_E_TAG (R "fn") 40 ++
           stLoadSPArr (R "fid") OFF_E_A (R "fn") 50 ++
           [ .cmpi64 (R "isConst") .eq (R "ft") (R "mulPolicy")
           , .cmpi64 (R "validId") .ult (R "fid") (R "constCap")
           , .andi1 (R "named") (R "isConst") (R "validId")
           , .selectI64 (R "ci") (R "named") (R "fid") (R "normal") ] ++
           stLoadSPArr (R "nameHash") OFF_S_C_NAME_HASH (R "ci") 60 ++
           [ .cmpi64 (R "isMul") .eq (R "nameHash") (R "mulHash")
           , .selectI64 (R "policy") (R "isMul") (R "mulPolicy") (R "normal")
           , .callI64 (R "first") "tlean_surf_synth_bounded" [R "st", R "goal", R "depth", R "initial", R "policy"] ] ++
           stLoadSP (R "err") K_ERR 11 ++
           [ .cmpi64 (R "clean") .eq (R "err") (R "normal")
           , .cmpi64 (R "outer") .eq (R "depth") (R "normal")
           , .cmpi64 (R "missing") .eq (R "first") (R "normal")
           , .andi1 (R "eligible") (R "outer") (R "clean")
           , .andi1 (R "failed") (R "eligible") (R "missing")
           , .andi1 (R "retry") (R "failed") (R "isMul") ])
      , .ifI64 (R "result") (R "retry")
          [ .ops [ .callI64 (R "next") "tlean_surf_synth_bounded" [R "st", R "goal", R "depth", R "initial", R "alternate"] ] ]
          (R "next") [] (R "first")
      ]
  }


/-- Only change search order. A hash hit still requires complete instance synthesis. -/
private def projectionOps (prior : Reg) (tid : Nat) : List Nat → List MLIROp
  | [] => [.ori1 (R "localProjections") prior prior]
  | h :: hs =>
    [ .constI64 (Reg.tmp tid) h
    , .cmpi64 (Reg.tmp (tid + 1)) .eq (R "ihash") (Reg.tmp tid)
    , .ori1 (Reg.tmp (tid + 2)) prior (Reg.tmp (tid + 1)) ] ++
    projectionOps (Reg.tmp (tid + 2)) (tid + 3) hs

/-- Local carrier paths for powers, negation and natural casts. -/
private def fieldProjections : List Nat :=
  [ surfHashBytes [105, 110, 115, 116, 72, 80, 111, 119] -- instHPow
  , surfHashBytes [78, 80, 111, 119, 46, 116, 111, 80, 111, 119] -- NPow.toPow
  , surfHashBytes [77, 111, 110, 111, 105, 100, 46, 116, 111, 78, 80, 111, 119] -- Monoid.toNPow
  , surfHashBytes [83, 101, 109, 105, 114, 105, 110, 103, 46, 116, 111, 77, 111, 110, 111, 105, 100] -- Semiring.toMonoid
  , surfHashBytes [68, 105, 118, 105, 115, 105, 111, 110, 83, 101, 109, 105, 114, 105, 110, 103, 46, 116, 111, 83, 101, 109, 105, 114, 105, 110, 103] -- DivisionSemiring.toSemiring
  , surfHashBytes [83, 101, 109, 105, 102, 105, 101, 108, 100, 46, 116, 111, 68, 105, 118, 105, 115, 105, 111, 110, 83, 101, 109, 105, 114, 105, 110, 103] -- Semifield.toDivisionSemiring
  , surfHashBytes [70, 105, 101, 108, 100, 46, 116, 111, 83, 101, 109, 105, 102, 105, 101, 108, 100] -- Field.toSemifield
  , surfHashBytes [83, 117, 98, 78, 101, 103, 77, 111, 110, 111, 105, 100, 46, 116, 111, 78, 101, 103] -- SubNegMonoid.toNeg
  , surfHashBytes [65, 100, 100, 71, 114, 111, 117, 112, 46, 116, 111, 83, 117, 98, 78, 101, 103, 77, 111, 110, 111, 105, 100] -- AddGroup.toSubNegMonoid
  , surfHashBytes [65, 100, 100, 71, 114, 111, 117, 112, 87, 105, 116, 104, 79, 110, 101, 46, 116, 111, 65, 100, 100, 71, 114, 111, 117, 112] -- AddGroupWithOne.toAddGroup
  , surfHashBytes [82, 105, 110, 103, 46, 116, 111, 65, 100, 100, 71, 114, 111, 117, 112, 87, 105, 116, 104, 79, 110, 101] -- Ring.toAddGroupWithOne
  , surfHashBytes [68, 105, 118, 105, 115, 105, 111, 110, 82, 105, 110, 103, 46, 116, 111, 82, 105, 110, 103] -- DivisionRing.toRing
  , surfHashBytes [70, 105, 101, 108, 100, 46, 116, 111, 68, 105, 118, 105, 115, 105, 111, 110, 82, 105, 110, 103] -- Field.toDivisionRing
  , surfHashBytes [65, 100, 100, 77, 111, 110, 111, 105, 100, 87, 105, 116, 104, 79, 110, 101, 46, 116, 111, 78, 97, 116, 67, 97, 115, 116] -- AddMonoidWithOne.toNatCast
  , surfHashBytes [65, 100, 100, 71, 114, 111, 117, 112, 87, 105, 116, 104, 79, 110, 101, 46, 116, 111, 65, 100, 100, 77, 111, 110, 111, 105, 100, 87, 105, 116, 104, 79, 110, 101] -- AddGroupWithOne.toAddMonoidWithOne
  , surfHashBytes [67, 111, 109, 109, 82, 105, 110, 103, 46, 116, 111, 67, 111, 109, 109, 77, 111, 110, 111, 105, 100] -- CommRing.toCommMonoid
  , surfHashBytes [70, 105, 101, 108, 100, 46, 116, 111, 67, 111, 109, 109, 82, 105, 110, 103] -- Field.toCommRing
  , surfHashBytes [83, 101, 109, 105, 114, 105, 110, 103, 46, 116, 111, 65, 100, 100, 67, 111, 109, 109, 77, 111, 110, 111, 105, 100] -- Semiring.toAddCommMonoid
  ]

/-- `@tlean_surf_synth_bounded(%st, %goal_ty, %depth, %search_depth, %order) -> i64` (`0` = fail) -/
def lowerSurfSynthBounded : MLIRFunc :=
  { name := "tlean_surf_synth_bounded"
  , params := [(R "st", .ptr), (R "goal_ty", .i64), (R "depth", .i64), (R "search_depth", .i64), (R "order", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c5") 5
           , .constI64 (R "c8") 8
           , .constI64 (R "maxFrames") surfaceInstanceDepth
           , .constI64 (R "regularFrames") 12
           , .cmpi64 (R "regularOrder") .eq (R "order") (R "c0")
           , .selectI64 (R "deepLimit") (R "regularOrder") (R "regularFrames") (R "maxFrames")
           , .constI64 (R "baseFrames") 10
           , .cmpi64 (R "nestedGoal") .ugt (R "depth") (R "c2")
           , .selectI64 (R "extended") (R "nestedGoal") (R "deepLimit") (R "baseFrames")
           , .constI64 (R "c16") 16
           , .constI64 (R "c64") 64
           , .constI64 (R "mv_cap_sv") S_MVAR_CAP
           , .constI64 (R "c4096") 4096
           , .constI64 (R "ccap_si") C_CAP
           , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128
          , .constI64 (R "f512_si") 512
           , .constI64 (R "f64") 64
           , .constI64 (R "base") S_MVAR_BASE
           , .cmpi64 (R "d0_si") .eq (R "depth") (R "c0")
           ] ++
           stLoadSP (R "steps_in") S_INST_STEPS 2 ++
           [ .selectI64 (R "steps0") (R "d0_si") (R "c0") (R "steps_in") ] ++
           stStoreSP S_INST_STEPS (R "steps0") 6 ++
           [ .cmpi64 (R "d_ok") .ult (R "depth") (R "search_depth")
           , .cmpi64 (R "st_ok") .ult (R "steps0") (R "c4096")
           , .cmpi64 (R "g_ok") .ugt (R "goal_ty") (R "c0")
           , .andi1 (R "ds_ok") (R "d_ok") (R "st_ok")
           , .andi1 (R "go") (R "ds_ok") (R "g_ok")
           ])
      , .ifI64 (R "res") (R "go")
          [ .ops
              ([ .callI64 (R "gty") "tlean_surf_zonk" [R "st", R "goal_ty", R "f32"]
               , .addi64 (R "depth1") (R "depth") (R "c1")
               , .mulI64 (R "sv_off") (R "depth") (R "mv_cap_sv")
               , .mulI64 (R "sg_off") (R "depth") (R "c16")
               ] ++
               stLoadSP (R "nloc") S_NLOC 10 ++
               stLoadSP (R "saved_nmv0") S_NMVAR 20 ++
               stLoadSP (R "old_ntc") K_NO_TY_CACHE 25 ++
               stStoreSP K_NO_TY_CACHE (R "c1") 28)
          -- Step A: Search local context
          , .whileStmts "lc" [R "c0", R "c0"]
              [R "li", R "lfound"]
              [ .cmpi64 (R "l_nf") .eq (R "lfound") (R "c0")
              , .cmpi64 (R "l_lt") .ult (R "li") (R "nloc")
              , .andi1 (R "l_go") (R "l_nf") (R "l_lt")
              ]
              (R "l_go")
              [R "bli", R "blf"]
              [ .whileI64 "lsv" [R "c0"]
                  [R "j"]
                  [ .cmpi64 (R "jlt") .ult (R "j") (R "saved_nmv0") ]
                  (R "jlt")
                  [R "bj"]
                  (stLoadSPArr (R "mvv") OFF_S_MVAR_VAL (R "bj") 30 ++
                   [ .addi64 (R "sidx") (R "sv_off") (R "bj") ] ++
                   stStoreSPArr OFF_S_MVAR_SAVE (R "sidx") (R "mvv") 40 ++
                   [ .addi64 (R "bj1") (R "bj") (R "c1") ])
                  [R "bj1"]
              , .ops
                  ([ .subi64 (R "lidx1") (R "nloc") (R "bli")
                   , .subi64 (R "lidx") (R "lidx1") (R "c1")
                   , .addi64 (R "sh") (R "bli") (R "c1")
                   ] ++
                   stLoadSPArr (R "lty") OFF_S_LOC_TY (R "lidx") 50 ++
                   [ .callI64 (R "lty_l") "tlean_k_e_lift" [R "st", R "lty", R "c0", R "sh", R "f512_si"] ] ++
                   stLoadSP (R "l_unext") K_UNEXT 1210 ++
                   stLoadSP (R "l_enext") K_ENEXT 1220 ++
                   stLoadSP (R "l_pnext") K_PNEXT 1230 ++
                   stLoadSP (R "l_kerr") K_ERR 1235 ++
                   [ .constI64 (R "c16_lm") 16
                   , .constI64 (R "c2_lm") 2
                   , .constI64 (R "mbm1_lm") (S_MVAR_BASE - 1)
                   , .constI64 (R "mend_lm") (S_MVAR_BASE + S_MVAR_CAP)
                   , .callI64 (R "lty_d") "tlean_surf_mvar_deref" [R "st", R "lty_l", R "c16_lm"]
                   ] ++
                   stLoadSPArr (R "lty_tag") OFF_E_TAG (R "lty_d") 2760 ++
                   stLoadSPArr (R "lty_ea") OFF_E_A (R "lty_d") 2770 ++
                   [ .cmpi64 (R "lty_is_e2") .eq (R "lty_tag") (R "c2_lm")
                   , .cmpi64 (R "lty_ge") .slt (R "mbm1_lm") (R "lty_ea")
                   , .cmpi64 (R "lty_lt") .slt (R "lty_ea") (R "mend_lm")
                   , .andi1 (R "lty_in_rng") (R "lty_ge") (R "lty_lt")
                   , .andi1 (R "lty_is_mv") (R "lty_is_e2") (R "lty_in_rng")
                   , .selectI64 (R "lty_not_mv_i") (R "lty_is_mv") (R "c0") (R "c1")
                   , .cmpi64 (R "lty_not_mv") .eq (R "lty_not_mv_i") (R "c1")
                   ])
              , .ifI64 (R "lu") (R "lty_not_mv")
                  [ .ops [ .callI64 (R "lu_u") "tlean_surf_unify" [R "st", R "lty_l", R "gty", R "f64"] ] ]
                  (R "lu_u")
                  []
                  (R "c0")
              , .ops [ .cmpi64 (R "lu1") .eq (R "lu") (R "c1") ]
              , .ifI64 (R "nlf") (R "lu1")
                  [ .ops [ .callI64 (R "ebv") "tlean_k_alloc_e" [R "st", R "c0", R "bli", R "c0", R "c0"] ] ]
                  (R "ebv")
                  [ .whileI64 "lrs" [R "c0"]
                      [R "j"]
                      [ .cmpi64 (R "jlt") .ult (R "j") (R "saved_nmv0") ]
                      (R "jlt")
                      [R "bj"]
                      ([ .addi64 (R "sidx") (R "sv_off") (R "bj") ] ++
                       stLoadSPArr (R "mvv") OFF_S_MVAR_SAVE (R "sidx") 60 ++
                       stStoreSPArr OFF_S_MVAR_VAL (R "bj") (R "mvv") 70 ++
                       [ .addi64 (R "bj1") (R "bj") (R "c1") ])
                      [R "bj1"]
                  , .ops
                      (stStoreSP S_NMVAR (R "saved_nmv0") 1238 ++
                       stStoreSP K_UNEXT (R "l_unext") 1240 ++
                       stStoreSP K_ENEXT (R "l_enext") 1250 ++
                       stStoreSP K_PNEXT (R "l_pnext") 1260 ++
                       stStoreSP K_ERR (R "l_kerr") 1265 ++
                       stLoadSP (R "l_sug") K_SU_GEN 1270 ++
                       [ .addi64 (R "l_sug1") (R "l_sug") (R "c1") ] ++
                       stStoreSP K_SU_GEN (R "l_sug1") 1280 ++
                       bumpZonkGen 2500)
                  , .ops
                      (stLoadSPArr (R "ltg_p") OFF_E_TAG (R "lty_l") 2600 ++
                       [ .cmpi64 (R "lty_pi") .eq (R "ltg_p") (R "c5") ])
                  , .ifI64 (R "r_pi_loc") (R "lty_pi")
                      [ .ops [ .callI64 (R "ebv_p") "tlean_k_alloc_e" [R "st", R "c0", R "bli", R "c0", R "c0"] ]
                      , .whileI64 "lpi" [R "lty_l", R "ebv_p", R "c0"]
                          [R "lcur", R "lapp", R "lpc"]
                          (stLoadSPArr (R "lctg") OFF_E_TAG (R "lcur") 2610 ++
                           [ .cmpi64 (R "lc_pi") .eq (R "lctg") (R "c5")
                           , .cmpi64 (R "lpc_lt") .ult (R "lpc") (R "c8")
                           , .andi1 (R "lpi_go") (R "lc_pi") (R "lpc_lt")
                           ])
                          (R "lpi_go")
                          [R "blcur", R "blapp", R "blpc"]
                          (stLoadSPArr (R "ldom") OFF_E_A (R "blcur") 2620 ++
                           stLoadSPArr (R "lcod") OFF_E_B (R "blcur") 2630 ++
                           [ .callI64 (R "lmv") "tlean_surf_mvar_alloc" [R "st", R "ldom", R "c0"]
                           , .callI64 (R "lapp2") "tlean_k_alloc_e" [R "st", R "c3", R "blapp", R "lmv", R "c0"]
                           , .callI64 (R "lcur2") "tlean_k_e_inst" [R "st", R "lcod", R "lmv", R "c0", R "f512_si"]
                           , .addi64 (R "blpc1") (R "blpc") (R "c1")
                           ])
                          [R "lcur2", R "lapp2", R "blpc1"]
                      , .ops
                          ([ .constI64 (R "c16_lm2") 16
                           , .constI64 (R "c2_lm2") 2
                           , .constI64 (R "mbm1_lm2") (S_MVAR_BASE - 1)
                           , .constI64 (R "mend_lm2") (S_MVAR_BASE + S_MVAR_CAP)
                           , .callI64 (R "lpi_d") "tlean_surf_mvar_deref" [R "st", (.proj "lpi" 0), R "c16_lm2"]
                           ] ++
                           stLoadSPArr (R "lpi_tag") OFF_E_TAG (R "lpi_d") 2780 ++
                           stLoadSPArr (R "lpi_ea") OFF_E_A (R "lpi_d") 2790 ++
                           [ .cmpi64 (R "lpi_is_e2") .eq (R "lpi_tag") (R "c2_lm2")
                           , .cmpi64 (R "lpi_ge") .slt (R "mbm1_lm2") (R "lpi_ea")
                           , .cmpi64 (R "lpi_lt") .slt (R "lpi_ea") (R "mend_lm2")
                           , .andi1 (R "lpi_in_rng") (R "lpi_ge") (R "lpi_lt")
                           , .andi1 (R "lpi_is_mv") (R "lpi_is_e2") (R "lpi_in_rng")
                           , .selectI64 (R "lpi_not_mv_i") (R "lpi_is_mv") (R "c0") (R "c1")
                           , .cmpi64 (R "lpi_not_mv") .eq (R "lpi_not_mv_i") (R "c1")
                           ])
                      , .ifI64 (R "lu2") (R "lpi_not_mv")
                          [ .ops [ .callI64 (R "lu2_u") "tlean_surf_unify" [R "st", (.proj "lpi" 0), R "gty", R "f64"] ] ]
                          (R "lu2_u")
                          []
                          (R "c0")
                      , .ops [ .cmpi64 (R "lu2_ok") .eq (R "lu2") (R "c1") ]
                      , .ifI64 (R "lpi_ok") (R "lu2_ok")
                          [ .ops (stLoadSP (R "nmv_lp") S_NMVAR 2640)
                          , .whileI64 "lchk" [R "saved_nmv0", R "c1"]
                              [R "mi", R "ms"]
                              [ .cmpi64 (R "mi_lt") .ult (R "mi") (R "nmv_lp")
                              , .cmpi64 (R "ms_ok") .eq (R "ms") (R "c1")
                              , .andi1 (R "lchk_go") (R "mi_lt") (R "ms_ok")
                              ]
                              (R "lchk_go")
                              [R "bmi", R "bms"]
                              (stLoadSPArr (R "mval_lp") OFF_S_MVAR_VAL (R "bmi") 2650 ++
                               [ .cmpi64 (R "mv_slv") .ugt (R "mval_lp") (R "c0")
                               , .selectI64 (R "nms") (R "mv_slv") (R "c1") (R "c0")
                               , .addi64 (R "bmi1") (R "bmi") (R "c1")
                               ])
                              [R "bmi1", R "nms"]
                          , .ops [ .addi64 (R "lchk_res") (.proj "lchk" 1) (R "c0") ]
                          ]
                          (R "lchk_res")
                          []
                          (R "c0")
                      , .ops [ .cmpi64 (R "lpi_ok_b") .eq (R "lpi_ok") (R "c1") ]
                      , .ifI64 (R "r_lpi_fin") (R "lpi_ok_b")
                          [ .ops [ .callI64 (R "lapp_z") "tlean_surf_zonk" [R "st", (.proj "lpi" 1), R "f32"] ] ]
                          (R "lapp_z")
                          [ .whileI64 "lrs2" [R "c0"]
                              [R "j"]
                              [ .cmpi64 (R "jlt") .ult (R "j") (R "saved_nmv0") ]
                              (R "jlt")
                              [R "bj"]
                              ([ .addi64 (R "sidx") (R "sv_off") (R "bj") ] ++
                               stLoadSPArr (R "mvv") OFF_S_MVAR_SAVE (R "sidx") 2660 ++
                               stStoreSPArr OFF_S_MVAR_VAL (R "bj") (R "mvv") 2670 ++
                               [ .addi64 (R "bj1") (R "bj") (R "c1") ])
                              [R "bj1"]
                          , .ops
                              (stStoreSP S_NMVAR (R "saved_nmv0") 2680 ++
                               stStoreSP K_UNEXT (R "l_unext") 2690 ++
                               stStoreSP K_ENEXT (R "l_enext") 2700 ++
                               stStoreSP K_PNEXT (R "l_pnext") 2710 ++
                               stStoreSP K_ERR (R "l_kerr") 2720 ++
                               stLoadSP (R "l_sug2") K_SU_GEN 2730 ++
                               [ .addi64 (R "l_sug2_1") (R "l_sug2") (R "c1") ] ++
                               stStoreSP K_SU_GEN (R "l_sug2_1") 2740 ++
                               bumpZonkGen 2750)
                          ]
                          (R "c0")
                      ]
                      (R "r_lpi_fin")
                      []
                      (R "c0")
                  ]
                  (R "r_pi_loc")
              , .ops [ .addi64 (R "bli1") (R "bli") (R "c1") ]
              ]
              [R "bli1", R "nlf"]
          , .ops [ .cmpi64 (R "loc_hit") .ugt (.proj "lc" 1) (R "c0") ]
          , .ifI64 (R "r_loc") (R "loc_hit")
              [] (.proj "lc" 1)
              -- Step B/C: Extract goal head cid and search global instances
              [ .whileI64 "gh" [R "gty", R "c0"]
                  [R "gw", R "gc"]
                  (stLoadSPArr (R "gwtg") OFF_E_TAG (R "gw") 80 ++
                   [ .cmpi64 (R "gw_app") .eq (R "gwtg") (R "c3")
                   , .cmpi64 (R "gc_lt") .ult (R "gc") (R "c64")
                   , .andi1 (R "gh_go") (R "gw_app") (R "gc_lt")
                   ])
                  (R "gh_go")
                  [R "bgw", R "bgc"]
                  (stLoadSPArr (R "bgfn") OFF_E_A (R "bgw") 90 ++
                   [ .addi64 (R "bgc1") (R "bgc") (R "c1") ])
                  [R "bgfn", R "bgc1"]
              , .ops
                  (stLoadSPArr (R "htg") OFF_E_TAG (.proj "gh" 0) 100 ++
                   stLoadSPArr (R "hcid") OFF_E_A (.proj "gh" 0) 110 ++
                   [ .cmpi64 (R "hd_tg2") .eq (R "htg") (R "c2")
                   , .cmpi64 (R "hd_ltc") .ult (R "hcid") (R "ccap_si")
                   , .andi1 (R "hd_isc") (R "hd_tg2") (R "hd_ltc")
                   ])
              , .ifI64 (R "r_inst") (R "hd_isc")
                  [ .ops
                      (stLoadSPArr (R "head_cur0") OFF_S_INST_HEAD_FIRST (R "hcid") 120 ++
                       stLoadSPArr (R "hc_ty") OFF_C_TY (R "hcid") 2320 ++
                       stLoadSPArr (R "hc_tg0") OFF_E_TAG (R "hc_ty") 2330 ++
                       stLoadSPArr (R "hc_cod0") OFF_E_B (R "hc_ty") 2340 ++
                       [ .cmpi64 (R "hc_pi0") .eq (R "hc_tg0") (R "c5")
                       , .selectI64 (R "sh_cod0") (R "hc_pi0") (R "hc_cod0") (R "c0")
                       ] ++
                       stLoadSPArr (R "hc_tg1") OFF_E_TAG (R "sh_cod0") 2350 ++
                       stLoadSPArr (R "hc_dom1") OFF_E_A (R "sh_cod0") 2360 ++
                       [ .cmpi64 (R "hc_pi1") .eq (R "hc_tg1") (R "c5")
                       , .selectI64 (R "sh_dom1") (R "hc_pi1") (R "hc_dom1") (R "c0")
                       ] ++
                       stLoadSPArr (R "hc_d1tg") OFF_E_TAG (R "sh_dom1") 2370 ++
                       [ .constI64 (R "passLimit") 9
                       , .cmpi64 (R "hc_d1s") .eq (R "hc_d1tg") (R "c1")
                       , .andi1 (R "hc_pi01") (R "hc_pi0") (R "hc_pi1")
                       , .andi1 (R "a1_is_ty") (R "hc_pi01") (R "hc_d1s")
                       , .callI64 (R "g_a0_cid") "tlean_surf_arg0_cid" [R "st", R "gty", R "c1", R "c0"]
                       , .callI64 (R "g_a0_raw") "tlean_surf_arg0_raw_cid" [R "st", R "gty", R "c0"]
                       , .callI64 (R "g_a1_cid_0") "tlean_surf_arg0_cid" [R "st", R "gty", R "c1", R "c1"]
                       , .callI64 (R "g_a1_raw_0") "tlean_surf_arg0_raw_cid" [R "st", R "gty", R "c1"]
                       , .selectI64 (R "g_a1_cid") (R "a1_is_ty") (R "g_a1_cid_0") (R "c0")
                       , .selectI64 (R "g_a1_raw") (R "a1_is_ty") (R "g_a1_raw_0") (R "c0")
                       ])
                  , .ops (stLoadSPArr (R "proofClass") OFF_C_ISPROP (R "hcid") 5200 ++
                      [ .cmpi64 (R "propClass") .eq (R "proofClass") (R "c1")
                      , .cmpi64 (R "multi") .ugt (.proj "gh" 1) (R "c2")
                      , .andi1 (R "preferParam") (R "propClass") (R "multi")
                      , .selectI64 (R "beginPass") (R "preferParam") (R "c0") (R "c1")
                      ])
                  , .whileStmts "pwi" [R "beginPass", R "c0"]
                      [R "pass", R "pfound"]
                      [ .cmpi64 (R "passInRange") .ult (R "pass") (R "passLimit")
                      , .cmpi64 (R "p_nf") .eq (R "pfound") (R "c0")
                      , .andi1 (R "p_go") (R "passInRange") (R "p_nf")
                      ]
                      (R "p_go")
                      [R "bpass", R "bpf"]
                      [ .ops
                          [ .cmpi64 (R "paramPass") .eq (R "bpass") (R "c0")
                          , .selectI64 (R "safePass") (R "paramPass") (R "c2") (R "bpass")
                          , .subi64 (R "ord") (R "safePass") (R "c1")
                          , .shrui64 (R "hsg_want") (R "ord") (R "c1")
                          , .andi64 (R "pw_odd") (R "ord") (R "c1")
                          , .cmpi64 (R "raw_want_b") .eq (R "pw_odd") (R "c0")
                          , .selectI64 (R "raw_want") (R "raw_want_b") (R "c1") (R "c0")
                          , .cmpi64 (R "g_raw_nz") .ugt (R "g_a0_raw") (R "c0")
                          , .cmpi64 (R "unary") .eq (.proj "gh" 1) (R "c1")
                          , .cmpi64 (R "alternateOrder") .eq (R "order") (R "c1")
                          , .andi1 (R "single") (R "unary") (R "alternateOrder")
                          , .selectI64 (R "priority") (R "single") (R "c1") (R "g_a0_raw")
                          , .selectI64 (R "run_gi_i") (R "raw_want_b") (R "priority") (R "c1")
                          , .cmpi64 (R "run_gi") .ugt (R "run_gi_i") (R "c0")
                          ]
                      , .ifI64 (R "pw_res") (R "run_gi")
                          [ .whileStmts "gi" [R "head_cur0", R "c0"]
                              [R "cur", R "gfound"]
                              (stLoadSP (R "g_st") S_INST_STEPS 125 ++
                               stLoadSP (R "g_kerr") K_ERR 127 ++
                               [ .cmpi64 (R "g_nf") .eq (R "gfound") (R "c0")
                               , .cmpi64 (R "g_gt") .ugt (R "cur") (R "c0")
                               , .cmpi64 (R "g_sok") .ult (R "g_st") (R "c4096")
                               , .cmpi64 (R "g_k0") .eq (R "g_kerr") (R "c0")
                               , .andi1 (R "g_go0") (R "g_nf") (R "g_gt")
                               , .andi1 (R "g_go1") (R "g_go0") (R "g_sok")
                               , .andi1 (R "g_go") (R "g_go1") (R "g_k0")
                               ])
                              (R "g_go")
                              [R "bcur", R "bgf"]
                              [ .ops
                                  ([ .subi64 (R "idx") (R "bcur") (R "c1") ] ++
                                   stLoadSPArr (R "hsg") OFF_S_INST_HAS_SG (R "idx") 130 ++
                                   stLoadSPArr (R "inext") OFF_S_INST_NEXT (R "idx") 135 ++
                                   stLoadSPArr (R "icid_f") OFF_S_INST_CID (R "idx") 2300 ++
                                   stLoadSPArr (R "ity_f") OFF_C_TY (R "icid_f") 2310 ++
                                   -- Prefer Semigroup.toMul, Monoid.toSemigroup, DivInvMonoid.toMonoid,
                                   -- Group.toDivInvMonoid and QuotientGroup.Quotient.group for hidden heads.
                                   -- Hashes only order candidates. Unification and subgoals remain mandatory.
                                   stLoadSPArr (R "ihash") OFF_S_C_NAME_HASH (R "icid_f") 5300 ++
                                   [ .constI64 (R "chain") 4
                                   , .cmpi64 (R "topFour") .ult (R "depth") (R "chain")
                                   , .cmpi64 (R "mulGoal") .ugt (R "order") (R "c0")
                                   , .andi1 (R "preferParent") (R "mulGoal") (R "topFour")
                                   , .constI64 (R "parent0") (surfHashBytes [83, 101, 109, 105, 103, 114, 111, 117, 112, 46, 116, 111, 77, 117, 108])
                                   , .cmpi64 (R "hit0") .eq (R "ihash") (R "parent0")
                                   , .constI64 (R "parent1") (surfHashBytes [77, 111, 110, 111, 105, 100, 46, 116, 111, 83, 101, 109, 105, 103, 114, 111, 117, 112])
                                   , .cmpi64 (R "hit1") .eq (R "ihash") (R "parent1")
                                   , .ori1 (R "parents1") (R "hit0") (R "hit1")
                                   , .constI64 (R "parent2") (surfHashBytes [68, 105, 118, 73, 110, 118, 77, 111, 110, 111, 105, 100, 46, 116, 111, 77, 111, 110, 111, 105, 100])
                                   , .cmpi64 (R "hit2") .eq (R "ihash") (R "parent2")
                                   , .ori1 (R "parents2") (R "parents1") (R "hit2")
                                   , .constI64 (R "parent3") (surfHashBytes [71, 114, 111, 117, 112, 46, 116, 111, 68, 105, 118, 73, 110, 118, 77, 111, 110, 111, 105, 100])
                                   , .cmpi64 (R "hit3") .eq (R "ihash") (R "parent3")
                                   , .ori1 (R "parents3") (R "parents2") (R "hit3")
                                   , .andi1 (R "projection") (R "parents3") (R "preferParent")
                                   , .constI64 (R "quotientGroup") (surfHashBytes [81, 117, 111, 116, 105, 101, 110, 116, 71, 114, 111, 117, 112, 46, 81, 117, 111, 116, 105, 101, 110, 116, 46, 103, 114, 111, 117, 112])
                                   , .cmpi64 (R "quotientHit") .eq (R "ihash") (R "quotientGroup")
                                   , .cmpi64 (R "chainEnd") .eq (R "depth") (R "chain")
                                   , .andi1 (R "atGroup") (R "chainEnd") (R "mulGoal")
                                   , .andi1 (R "quotient") (R "atGroup") (R "quotientHit")
                                   , .ori1 (R "fastPath") (R "projection") (R "quotient")
                                   , .cmpi64 (R "sameHead") .eq (R "g_a0_raw") (R "g_a0_cid")
                                   , .andi1 (R "rigidGoal") (R "sameHead") (R "g_raw_nz")
                                   , .selectI64 (R "fastAllowed") (R "rigidGoal") (R "c0") (R "c1")
                                   , .cmpi64 (R "aliasGoal") .eq (R "fastAllowed") (R "c1")
                                   -- Local carriers have no rigid head. Try the standard group
                                   -- and unit projections before searching unrelated structures.
                                   , .constI64 (R "oneHash0") (surfHashBytes [79, 110, 101, 46, 116, 111, 79, 102, 78, 97, 116, 49])
                                   , .cmpi64 (R "oneHit0") .eq (R "ihash") (R "oneHash0")
                                   , .ori1 (R "localHits0") (R "parents3") (R "oneHit0")
                                   , .constI64 (R "oneHash1") (surfHashBytes [77, 117, 108, 79, 110, 101, 46, 116, 111, 79, 110, 101])
                                   , .cmpi64 (R "oneHit1") .eq (R "ihash") (R "oneHash1")
                                   , .ori1 (R "localHits1") (R "localHits0") (R "oneHit1")
                                   , .constI64 (R "oneHash2") (surfHashBytes [77, 117, 108, 79, 110, 101, 67, 108, 97, 115, 115, 46, 116, 111, 77, 117, 108, 79, 110, 101])
                                   , .cmpi64 (R "oneHit2") .eq (R "ihash") (R "oneHash2")
                                   , .ori1 (R "localHits2") (R "localHits1") (R "oneHit2")
                                   , .constI64 (R "oneHash3") (surfHashBytes [77, 111, 110, 111, 105, 100, 46, 116, 111, 77, 117, 108, 79, 110, 101, 67, 108, 97, 115, 115])
                                   , .cmpi64 (R "oneHit3") .eq (R "ihash") (R "oneHash3")
                                   , .ori1 (R "localHits3") (R "localHits2") (R "oneHit3")
                                   , .constI64 (R "oneHash4") (surfHashBytes [67, 111, 109, 109, 71, 114, 111, 117, 112, 46, 116, 111, 71, 114, 111, 117, 112])
                                   , .cmpi64 (R "oneHit4") .eq (R "ihash") (R "oneHash4")
                                   , .ori1 (R "localHits4") (R "localHits3") (R "oneHit4") ] ++
                                   projectionOps (R "localHits4") 6000 fieldProjections ++
                                   [ .cmpi64 (R "noRaw") .eq (R "g_a0_raw") (R "c0")
                                   , .andi1 (R "localPath") (R "noRaw") (R "localProjections")
                                   , .ori1 (R "preferredPath") (R "localPath") (R "fastPath")
                                   , .andi1 (R "parent") (R "preferredPath") (R "aliasGoal")
                                   , .constI64 (R "viaAlgebra") (surfHashBytes [65, 108, 103, 101, 98, 114, 97, 46, 116, 111, 77, 111, 100, 117, 108, 101]) -- Algebra.toModule
                                   , .cmpi64 (R "toModule") .eq (R "ihash") (R "viaAlgebra")
                                   , .constI64 (R "act0") (surfHashBytes [68, 105, 115, 116, 114, 105, 98, 77, 117, 108, 65, 99, 116, 105, 111, 110, 46, 116, 111, 77, 117, 108, 65, 99, 116, 105, 111, 110]) -- DistribMulAction.toMulAction
                                   , .cmpi64 (R "via0") .eq (R "ihash") (R "act0")
                                   , .ori1 (R "actions0") (R "via0") (R "parent")
                                   , .constI64 (R "act1") (surfHashBytes [73, 100, 101, 97, 108, 46, 112, 111, 105, 110, 116, 119, 105, 115, 101, 68, 105, 115, 116, 114, 105, 98, 77, 117, 108, 65, 99, 116, 105, 111, 110]) -- Ideal.pointwiseDistribMulAction
                                   , .cmpi64 (R "via1") .eq (R "ihash") (R "act1")
                                   , .ori1 (R "actions1") (R "via1") (R "actions0")
                                   , .constI64 (R "act2") (surfHashBytes [78, 117, 109, 98, 101, 114, 70, 105, 101, 108, 100, 46, 82, 105, 110, 103, 79, 102, 73, 110, 116, 101, 103, 101, 114, 115, 46, 105, 110, 115, 116, 77, 117, 108, 83, 101, 109, 105, 114, 105, 110, 103, 65, 99, 116, 105, 111, 110]) -- NumberField.RingOfIntegers.instMulSemiringAction
                                   , .cmpi64 (R "via2") .eq (R "ihash") (R "act2")
                                   , .ori1 (R "actions2") (R "via2") (R "actions1")
                                   , .constI64 (R "act3") (surfHashBytes [65, 108, 103, 69, 113, 117, 105, 118, 46, 97, 112, 112, 108, 121, 77, 117, 108, 83, 101, 109, 105, 114, 105, 110, 103, 65, 99, 116, 105, 111, 110]) -- AlgEquiv.applyMulSemiringAction
                                   , .cmpi64 (R "via3") .eq (R "ihash") (R "act3")
                                   , .ori1 (R "actions3") (R "via3") (R "actions2")
                                   , .constI64 (R "act4") (surfHashBytes [77, 117, 108, 83, 101, 109, 105, 114, 105, 110, 103, 65, 99, 116, 105, 111, 110, 46, 116, 111, 68, 105, 115, 116, 114, 105, 98, 77, 117, 108, 65, 99, 116, 105, 111, 110]) -- MulSemiringAction.toDistribMulAction
                                   , .cmpi64 (R "via4") .eq (R "ihash") (R "act4")
                                   , .ori1 (R "actions4") (R "via4") (R "actions3")
                                   , .constI64 (R "act5") (surfHashBytes [83, 101, 109, 105, 103, 114, 111, 117, 112, 65, 99, 116, 105, 111, 110, 46, 116, 111, 83, 77, 117, 108]) -- SemigroupAction.toSMul
                                   , .cmpi64 (R "via5") .eq (R "ihash") (R "act5")
                                   , .ori1 (R "actions5") (R "via5") (R "actions4")
                                   , .constI64 (R "act6") (surfHashBytes [77, 117, 108, 65, 99, 116, 105, 111, 110, 46, 116, 111, 83, 101, 109, 105, 103, 114, 111, 117, 112, 65, 99, 116, 105, 111, 110]) -- MulAction.toSemigroupAction
                                   , .cmpi64 (R "via6") .eq (R "ihash") (R "act6")
                                   , .ori1 (R "actions6") (R "via6") (R "actions5")
                                   , .ori1 (R "highRank") (R "toModule") (R "actions6")
                                   , .selectI64 (R "rank") (R "highRank") (R "c0") (R "hsg")
                                   , .cmpi64 (R "hd_m1") .eq (R "rank") (R "hsg_want")
                                   , .selectI64 (R "normalizeCandidate") (R "parent") (R "c1") (R "c0")
                                   , .callI64 (R "i_a0_cid") "tlean_surf_arg0_cid" [R "st", R "ity_f", R "normalizeCandidate", R "c0"]
                                   , .callI64 (R "i_a0_raw") "tlean_surf_arg0_raw_cid" [R "st", R "ity_f", R "c0"]
                                   , .callI64 (R "i_a1_cid") "tlean_surf_arg0_cid" [R "st", R "ity_f", R "c0", R "c1"]
                                   , .callI64 (R "i_a1_raw") "tlean_surf_arg0_raw_cid" [R "st", R "ity_f", R "c1"]
                                   , .cmpi64 (R "ga0_nz") .ugt (R "g_a0_cid") (R "c0")
                                   , .cmpi64 (R "ia0_nz") .ugt (R "i_a0_cid") (R "c0")
                                   , .cmpi64 (R "a0_eq") .eq (R "g_a0_cid") (R "i_a0_cid")
                                   , .selectI64 (R "a0_eqi") (R "a0_eq") (R "c0") (R "c1")
                                   , .cmpi64 (R "a0_ne") .eq (R "a0_eqi") (R "c1")
                                   , .andi1 (R "a0_m1") (R "ga0_nz") (R "ia0_nz")
                                   , .andi1 (R "a0_skip") (R "a0_m1") (R "a0_ne")
                                   , .cmpi64 (R "ia0_raw_nz") .ugt (R "i_a0_raw") (R "c0")
                                   , .cmpi64 (R "raw_eq") .eq (R "g_a0_raw") (R "i_a0_raw")
                                   , .selectI64 (R "raw_nei") (R "raw_eq") (R "c0") (R "c1")
                                   , .cmpi64 (R "raw_ne") .eq (R "raw_nei") (R "c1")
                                   , .andi1 (R "cid_match") (R "a0_m1") (R "a0_eq")
                                   , .selectI64 (R "cid_nomi") (R "cid_match") (R "c0") (R "c1")
                                   , .cmpi64 (R "cid_nomatch") .eq (R "cid_nomi") (R "c1")
                                   , .andi1 (R "ds0") (R "g_raw_nz") (R "ia0_raw_nz")
                                   , .andi1 (R "ds1") (R "ds0") (R "raw_ne")
                                   , .andi1 (R "def_skip") (R "ds1") (R "cid_nomatch")
                                   , .cmpi64 (R "ga1_nz") .ugt (R "g_a1_cid") (R "c0")
                                   , .cmpi64 (R "ia1_nz") .ugt (R "i_a1_cid") (R "c0")
                                   , .cmpi64 (R "a1_eq") .eq (R "g_a1_cid") (R "i_a1_cid")
                                   , .selectI64 (R "a1_eqi") (R "a1_eq") (R "c0") (R "c1")
                                   , .cmpi64 (R "a1_ne") .eq (R "a1_eqi") (R "c1")
                                   , .andi1 (R "a1_m1") (R "ga1_nz") (R "ia1_nz")
                                   , .andi1 (R "a1_skip") (R "a1_m1") (R "a1_ne")
                                   , .cmpi64 (R "g1_raw_nz") .ugt (R "g_a1_raw") (R "c0")
                                   , .cmpi64 (R "ia1_raw_nz") .ugt (R "i_a1_raw") (R "c0")
                                   , .cmpi64 (R "raw1_eq") .eq (R "g_a1_raw") (R "i_a1_raw")
                                   , .selectI64 (R "raw1_nei") (R "raw1_eq") (R "c0") (R "c1")
                                   , .cmpi64 (R "raw1_ne") .eq (R "raw1_nei") (R "c1")
                                   , .andi1 (R "cid1_match") (R "a1_m1") (R "a1_eq")
                                   , .selectI64 (R "cid1_nomi") (R "cid1_match") (R "c0") (R "c1")
                                   , .cmpi64 (R "cid1_nomatch") .eq (R "cid1_nomi") (R "c1")
                                   , .andi1 (R "ds1_0") (R "g1_raw_nz") (R "ia1_raw_nz")
                                   , .andi1 (R "ds1_1") (R "ds1_0") (R "raw1_ne")
                                   , .andi1 (R "def_skip1") (R "ds1_1") (R "cid1_nomatch")
                                   , .ori1 (R "any_skip0") (R "a0_skip") (R "def_skip")
                                   , .ori1 (R "any_skip1") (R "a1_skip") (R "def_skip1")
                                   , .ori1 (R "any_skip") (R "any_skip0") (R "any_skip1")
                                   , .selectI64 (R "a0_oki") (R "any_skip") (R "c0") (R "c1")
                                   , .cmpi64 (R "a0_ok") .eq (R "a0_oki") (R "c1")
                                   -- Prefer a matching rigid head after unfolding a type alias.
                                   , .ori1 (R "head_match") (R "raw_eq") (R "cid_match")
                                   , .ori1 (R "useHead") (R "g_raw_nz") (R "single")
                                   , .ori1 (R "candidateMatch") (R "head_match") (R "actions6")
                                   , .andi1 (R "raw_hit") (R "useHead") (R "candidateMatch")
                                   , .selectI64 (R "raw_hit_i") (R "raw_hit") (R "c1") (R "c0")
                                   , .cmpi64 (R "pm_ok") .eq (R "raw_hit_i") (R "raw_want")
                                   , .andi1 (R "hd_m2") (R "hd_m1") (R "a0_ok")
                                   , .andi1 (R "usual") (R "hd_m2") (R "pm_ok")
                                   , .selectI64 (R "regular") (R "usual") (R "c1") (R "c0")
                                   , .andi1 (R "tryParam") (R "paramPass") (R "a0_ok")
                                   ])
                              , .ifI64 (R "useCandidate") (R "tryParam")
                                  [ .ops [ .callI64 (R "paramMatch") "tlean_surf_final_parameter" [R "st", R "ity_f"] ] ]
                                  (R "paramMatch") [] (R "regular")
                              , .ops ([ .cmpi64 (R "hd_m") .eq (R "useCandidate") (R "c1")
                                   ])
                          , .ifI64 (R "ngf") (R "hd_m")
                              [ .ops
                                  (stLoadSP (R "cur_st") S_INST_STEPS 1300 ++
                                   [ .addi64 (R "nxt_st") (R "cur_st") (R "c1") ] ++
                                   stStoreSP S_INST_STEPS (R "nxt_st") 1310 ++
                                   stLoadSP (R "saved_nmv") S_NMVAR 140 ++
                                   stLoadSP (R "saved_unext") K_UNEXT 1320 ++
                                   stLoadSP (R "saved_enext") K_ENEXT 1330 ++
                                   stLoadSP (R "saved_pnext") K_PNEXT 1340 ++
                                   stLoadSP (R "saved_kerr") K_ERR 1345)
                              , .whileI64 "isv" [R "c0"]
                                  [R "j"]
                                  [ .cmpi64 (R "jlt") .ult (R "j") (R "saved_nmv") ]
                                  (R "jlt")
                                  [R "bj"]
                                  (stLoadSPArr (R "mvv") OFF_S_MVAR_VAL (R "bj") 150 ++
                                   [ .addi64 (R "sidx") (R "sv_off") (R "bj") ] ++
                                   stStoreSPArr OFF_S_MVAR_SAVE (R "sidx") (R "mvv") 160 ++
                                   [ .addi64 (R "bj1") (R "bj") (R "c1") ])
                                  [R "bj1"]
                              , .ops
                                  (stLoadSPArr (R "icid") OFF_S_INST_CID (R "idx") 170 ++
                                   stLoadSPArr (R "ibinfo") OFF_S_INST_BINFO (R "idx") 180 ++
                                   stLoadSPArr (R "inargs") OFF_S_INST_NARGS (R "idx") 190 ++
                                   stLoadSPArr (R "inuniv") OFF_S_INST_NUNIV (R "idx") 200 ++
                                   stLoadSPArr (R "ity0") OFF_C_TY (R "icid") 210 ++
                                   stLoadSPArr (R "iup_p") OFF_C_UPARAMS (R "icid") 215)
                              , .ops
                                  [ .callI64 (R "iup_l") "tlean_surf_inst_upool" [R "st", R "iup_p", R "inuniv", R "ity0", R "gty"]
                                  , .callI64 (R "ihd_e") "tlean_k_alloc_e" [R "st", R "c2", R "icid", R "iup_l", R "c0"]
                                  , .cmpi64 (R "has_iu") .ugt (R "inuniv") (R "c0")
                                  ]
                              , .ifI64 (R "ity_s") (R "has_iu")
                                  [ .ops
                                      [ .constI64 (R "f64_su") 512
                                      , .callI64 (R "ity_sub") "tlean_k_e_subst_u" [R "st", R "ity0", R "iup_p", R "iup_l", R "f64_su"]
                                      ]
                                  ]
                                  (R "ity_sub")
                                  []
                                  (R "ity0")
                              -- Apply inargs mvars, recording bi==2 subgoals
                              , .whileI64 "iab" [R "c0", R "ihd_e", R "ity_s", R "c0", R "c1"]
                              [R "bi_i", R "cterm", R "cty", R "nsub", R "aok"]
                              [ .cmpi64 (R "iab_lt") .ult (R "bi_i") (R "inargs")
                              , .cmpi64 (R "iab_ok") .eq (R "aok") (R "c1")
                              , .andi1 (R "iab_go") (R "iab_lt") (R "iab_ok")
                              ]
                              (R "iab_go")
                              [R "bbi_i", R "bcterm", R "bcty", R "bnsub", R "baok"]
                              ([ .callI64 (R "ctyw") "tlean_k_whnf" [R "st", R "bcty", R "f32"] ] ++
                               stLoadSPArr (R "cttg") OFF_E_TAG (R "ctyw") 220 ++
                               stLoadSPArr (R "ctdom") OFF_E_A (R "ctyw") 230 ++
                               stLoadSPArr (R "ctcod") OFF_E_B (R "ctyw") 240 ++
                               [ .cmpi64 (R "ct_pi") .eq (R "cttg") (R "c5")
                               , .shli64 (R "sh2") (R "bbi_i") (R "c1")
                               , .shrui64 (R "bsh") (R "ibinfo") (R "sh2")
                               , .andi64 (R "bi_v") (R "bsh") (R "c3")
                               , .cmpi64 (R "is_ins") .eq (R "bi_v") (R "c2")
                               , .selectI64 (R "ins_flag") (R "is_ins") (R "c1") (R "c0")
                               , .callI64 (R "bmv") "tlean_surf_mvar_alloc" [R "st", R "ctdom", R "ins_flag"]
                               , .cmpi64 (R "mv_nz") .ugt (R "bmv") (R "c0")
                               , .andi1 (R "step_ok") (R "ct_pi") (R "mv_nz")
                               , .cmpi64 (R "sg_lt") .ult (R "bnsub") (R "c16")
                               , .andi1 (R "rec_sg") (R "is_ins") (R "sg_lt")
                               , .addi64 (R "sg_i0") (R "sg_off") (R "bnsub")
                               , .selectI64 (R "sg_i") (R "rec_sg") (R "sg_i0") (R "c0")
                               ] ++
                               stLoadSPArr (R "old_sgmv") OFF_S_SUBGOAL_MV (R "sg_i") 250 ++
                               stLoadSPArr (R "old_sgty") OFF_S_SUBGOAL_TY (R "sg_i") 260 ++
                               [ .selectI64 (R "nsgmv") (R "rec_sg") (R "bmv") (R "old_sgmv")
                               , .selectI64 (R "nsgty") (R "rec_sg") (R "ctdom") (R "old_sgty")
                               ] ++
                               stStoreSPArr OFF_S_SUBGOAL_MV (R "sg_i") (R "nsgmv") 270 ++
                               stStoreSPArr OFF_S_SUBGOAL_TY (R "sg_i") (R "nsgty") 280 ++
                               [ .addi64 (R "bnsub1") (R "bnsub") (R "c1")
                               , .selectI64 (R "n_nsub") (R "rec_sg") (R "bnsub1") (R "bnsub")
                               , .callI64 (R "ncterm") "tlean_k_alloc_e" [R "st", R "c3", R "bcterm", R "bmv", R "c0"]
                               , .callI64 (R "ncty") "tlean_k_e_inst" [R "st", R "ctcod", R "bmv", R "c0", R "f512_si"]
                               , .addi64 (R "bbi_i1") (R "bbi_i") (R "c1")
                               , .selectI64 (R "naok") (R "step_ok") (R "c1") (R "c0")
                               ])
                              [R "bbi_i1", R "ncterm", R "ncty", R "n_nsub", R "naok"]
                          , .ops
                              [ .cmpi64 (R "iab_ok2") .eq (.proj "iab" 4) (R "c1")
                              , .cmpi64 (R "has_sg_u") .ugt (.proj "iab" 3) (R "c0")
                              , .andi1 (R "try_uch") (R "iab_ok2") (R "has_sg_u") ]
                          , .ifI64 (R "uch_res") (R "try_uch")
                              [ .ops [ .callI64 (R "uch_v") "tlean_surf_unify_class_head" [R "st", (.proj "iab" 2), R "gty", R "c2"] ] ]
                              (R "uch_v") [] (R "c0")
                          , .ops [ .cmpi64 (R "matched") .eq (R "uch_res") (R "c1") ]
                          , .ifI64 (R "iu") (R "matched")
                              [] (R "c0")
                              [ .ops [ .callI64 (R "full") "tlean_surf_unify" [R "st", (.proj "iab" 2), R "gty", R "f64"] ] ]
                              (R "full")
                          , .ops
                              [ .cmpi64 (R "iu1") .eq (R "iu") (R "c1")
                              , .cmpi64 (R "uch_ok") .eq (R "uch_res") (R "c1")
                              , .ori1 (R "iu_any") (R "iu1") (R "uch_ok")
                              , .andi1 (R "u_both") (R "iab_ok2") (R "iu_any")
                              ]
                          , .ifI64 (R "cand_res") (R "u_both")
                              [ .whileStmts "sgl" [R "c0", R "c1"]
                                  [R "si", R "sok"]
                                  [ .cmpi64 (R "si_lt") .ult (R "si") (.proj "iab" 3)
                                  , .cmpi64 (R "sok1") .eq (R "sok") (R "c1")
                                  , .andi1 (R "sg_go") (R "si_lt") (R "sok1")
                                  ]
                                  (R "sg_go")
                                  [R "bsi", R "bsok"]
                                  [ .ops
                                      ([ .addi64 (R "sgi") (R "sg_off") (R "bsi") ] ++
                                       stLoadSPArr (R "smv") OFF_S_SUBGOAL_MV (R "sgi") 290 ++
                                       stLoadSPArr (R "sty") OFF_S_SUBGOAL_TY (R "sgi") 300 ++
                                       stLoadSPArr (R "smv_a0") OFF_E_A (R "smv") 1410 ++
                                       [ .subi64 (R "smv_id0") (R "smv_a0") (R "base") ] ++
                                       stLoadSPArr (R "smv_cur") OFF_S_MVAR_VAL (R "smv_id0") 1420 ++
                                       [ .cmpi64 (R "already_sol") .ugt (R "smv_cur") (R "c0") ])
                                  , .ifI64 (R "nsok") (R "already_sol")
                                      []
                                      (R "c1")
                                      [ .ops
                                          [ .callI64 (R "styz") "tlean_surf_zonk" [R "st", R "sty", R "f512_si"]
                                          , .selectI64 (R "subLimit") (R "paramPass") (R "extended") (R "search_depth")
                                          , .callI64 (R "sres") "tlean_surf_synth_bounded" [R "st", R "styz", R "depth1", R "subLimit", R "order"]
                                          , .cmpi64 (R "s_ok") .ugt (R "sres") (R "c0")
                                          ]
                                      , .ifI64 (R "nsok2") (R "s_ok")
                                          [ .ops
                                              (stLoadSPArr (R "smv_a") OFF_E_A (R "smv") 310 ++
                                               [ .subi64 (R "smv_id") (R "smv_a") (R "base") ] ++
                                               stStoreSPArr OFF_S_MVAR_VAL (R "smv_id") (R "sres") 320 ++
                                               bumpZonkGen 2510)
                                          ]
                                          (R "c1")
                                          []
                                          (R "c0")
                                      ]
                                      (R "nsok2")
                                  , .ops [ .addi64 (R "bsi1") (R "bsi") (R "c1") ]
                                  ]
                                  [R "bsi1", R "nsok"]
                              , .ops [ .cmpi64 (R "all_sg") .eq (.proj "sgl" 1) (R "c1") ]
                              , .ifI64 (R "fin_cand") (R "all_sg")
                                  [ .ifI64 (R "post_ok") (R "uch_ok")
                                      [ .ops
                                          [ .callI64 (R "z_cty") "tlean_surf_zonk" [R "st", (.proj "iab" 2), R "f512_si"]
                                          , .callI64 (R "pu_res") "tlean_surf_unify" [R "st", R "z_cty", R "gty", R "f64"]
                                          ]
                                      ]
                                      (R "pu_res") [] (R "c1")
                                  , .ops [ .cmpi64 (R "post_ok1") .eq (R "post_ok") (R "c1") ]
                                  , .ifI64 (R "fin_cand2") (R "post_ok1")
                                      [ .ops [ .callI64 (R "zterm") "tlean_surf_zonk" [R "st", (.proj "iab" 1), R "f512_si"] ] ]
                                      (R "zterm") [] (R "c0")
                                  ]
                                  (R "fin_cand2")
                                  []
                                  (R "c0")
                              ]
                              (R "fin_cand")
                              []
                              (R "c0")
                          , .ops [ .cmpi64 (R "cand_fail") .eq (R "cand_res") (R "c0") ]
                          , .ifI64 (R "r_rst") (R "cand_fail")
                              [ .ops
                                  (stStoreSP S_NMVAR (R "saved_nmv") 330 ++
                                   stStoreSP K_UNEXT (R "saved_unext") 1350 ++
                                   stStoreSP K_ENEXT (R "saved_enext") 1360 ++
                                   stStoreSP K_PNEXT (R "saved_pnext") 1370 ++
                                   stStoreSP K_ERR (R "saved_kerr") 1375 ++
                                   stLoadSP (R "i_sug") K_SU_GEN 1380 ++
                                   [ .addi64 (R "i_sug1") (R "i_sug") (R "c1") ] ++
                                   stStoreSP K_SU_GEN (R "i_sug1") 1385 ++
                                   bumpZonkGen 2520)
                              , .whileI64 "irs" [R "c0"]
                                  [R "j"]
                                  [ .cmpi64 (R "jlt") .ult (R "j") (R "saved_nmv") ]
                                  (R "jlt")
                                  [R "bj"]
                                  ([ .addi64 (R "sidx") (R "sv_off") (R "bj") ] ++
                                   stLoadSPArr (R "mvv") OFF_S_MVAR_SAVE (R "sidx") 340 ++
                                   stStoreSPArr OFF_S_MVAR_VAL (R "bj") (R "mvv") 350 ++
                                   [ .addi64 (R "bj1") (R "bj") (R "c1") ])
                                  [R "bj1"]
                              ]
                              (R "c0")
                              []
                              (R "c0")
                          ]
                          (R "cand_res")
                          []
                          (R "c0")
                          ]
                          [R "inext", R "ngf"]
                          ]
                          (.proj "gi" 1)
                          []
                          (R "c0")
                      , .ops [ .addi64 (R "bpass1") (R "bpass") (R "c1") ]
                      ]
                      [R "bpass1", R "pw_res"]
                  ]
                  (.proj "pwi" 1)
                  []
                  (R "c0")
              ]
              (R "r_inst")
          , .ops (stStoreSP K_NO_TY_CACHE (R "old_ntc") 1390)
          ]
          (R "r_loc")
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_resolve_insts_from(%st, %start_id, %strict) -> i64` (`strict`: `0` = non-strict, `1` = strict, `2` = ready-only; returns `1` = ok/continue, `0` = strict fail) -/
def lowerSurfResolveInstsFrom : MLIRFunc :=
  { name := "tlean_surf_resolve_insts_from"
  , params := [(R "st", .ptr), (R "start_id", .i64), (R "strict", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c16") 16
           , .constI64 (R "f32") 32
           , .constI64 (R "f64_2") 64
           , .constI64 (R "any_mv2") 9999999
           , .constI64 (R "mbase") S_MVAR_BASE
           , .constI64 (R "mend") (S_MVAR_BASE + S_MVAR_CAP)
           ] ++
           stLoadSP (R "nmv0") S_NMVAR 5 ++
           [ .cmpi64 (R "is_rdy") .eq (R "strict") (R "c2")
           , .selectI64 (R "rr_init") (R "is_rdy") (R "start_id") (R "nmv0")
           ])
      -- Pass 1 (reverse): solve dependent classes whose args are concrete or instance mvars first to avoid superclass diamonds (skipped in ready-only mode)
      , .whileStmts "rr" [R "rr_init"]
          [R "rid"]
          [ .cmpi64 (R "rgt") .ugt (R "rid") (R "start_id") ]
          (R "rgt")
          [R "brid"]
          [ .ops
              ([ .subi64 (R "rbid") (R "brid") (R "c1") ] ++
               stLoadSPArr (R "r_in") OFF_S_MVAR_INST (R "rbid") 110 ++
               stLoadSPArr (R "r_val") OFF_S_MVAR_VAL (R "rbid") 120 ++
               [ .cmpi64 (R "r_in1") .eq (R "r_in") (R "c1")
               , .cmpi64 (R "r_v0") .eq (R "r_val") (R "c0")
               , .andi1 (R "r_need") (R "r_in1") (R "r_v0")
               ])
          , .ifI64 (R "r_step") (R "r_need")
              [ .ops
                  (stLoadSPArr (R "r_mty") OFF_S_MVAR_TY (R "rbid") 130 ++
                   stLoadSPArr (R "r_mnl") OFF_S_MVAR_NLOC (R "rbid") 2320 ++
                   stLoadSP (R "r_snl") S_NLOC 2330 ++
                   stLoadSP (R "r_kcl") K_CTX_LEN 2340 ++
                   [ .cmpi64 (R "r_dwn") .ult (R "r_mnl") (R "r_snl")
                   , .selectI64 (R "r_enl") (R "r_dwn") (R "r_mnl") (R "r_snl")
                   , .callI64 (R "r_mtyz") "tlean_surf_zonk_ctx" [R "st", R "r_mty", R "r_enl", R "f32"]
                   ])
              , .whileI64 "rsp" [R "r_mtyz", R "c0", R "c0", R "c0"]
                  [R "se", R "sc", R "hi", R "ni"]
                  (stLoadSPArr (R "stg") OFF_E_TAG (R "se") 140 ++
                   [ .cmpi64 (R "s_ap") .eq (R "stg") (R "c3")
                   , .cmpi64 (R "s_lt") .ult (R "sc") (R "c16")
                   , .andi1 (R "s_go") (R "s_ap") (R "s_lt")
                   ])
                  (R "s_go")
                  [R "bse", R "bsc", R "bhi", R "bni"]
                  (stLoadSPArr (R "sfn") OFF_E_A (R "bse") 150 ++
                   stLoadSPArr (R "sag") OFF_E_B (R "bse") 160 ++
                   [ .callI64 (R "sag_d") "tlean_surf_mvar_deref" [R "st", R "sag", R "c16"] ] ++
                   stLoadSPArr (R "atg") OFF_E_TAG (R "sag_d") 170 ++
                   stLoadSPArr (R "aa") OFF_E_A (R "sag_d") 180 ++
                   [ .cmpi64 (R "a_c2") .eq (R "atg") (R "c2")
                   , .cmpi64 (R "a_ltb") .ult (R "aa") (R "mbase")
                   , .selectI64 (R "a_gei") (R "a_ltb") (R "c0") (R "c1")
                   , .cmpi64 (R "a_ge") .eq (R "a_gei") (R "c1")
                   , .cmpi64 (R "a_lt") .ult (R "aa") (R "mend")
                   , .andi1 (R "a_m0") (R "a_c2") (R "a_ge")
                   , .andi1 (R "is_mv") (R "a_m0") (R "a_lt")
                   , .subi64 (R "mid0") (R "aa") (R "mbase")
                   , .selectI64 (R "mid_s") (R "is_mv") (R "mid0") (R "c0")
                   ] ++
                   stLoadSPArr (R "mi_fl") OFF_S_MVAR_INST (R "mid_s") 190 ++
                   [ .cmpi64 (R "mi1") .eq (R "mi_fl") (R "c1")
                   , .andi1 (R "mv_in") (R "is_mv") (R "mi1")
                   , .selectI64 (R "mi0") (R "mi1") (R "c0") (R "c1")
                   , .cmpi64 (R "mi0_b") .eq (R "mi0") (R "c1")
                   , .andi1 (R "mv_ni") (R "is_mv") (R "mi0_b")
                   , .selectI64 (R "nhi") (R "mv_in") (R "c1") (R "bhi")
                   , .selectI64 (R "nni") (R "mv_ni") (R "c1") (R "bni")
                   , .addi64 (R "bsc1") (R "bsc") (R "c1")
                   ])
                  [R "sfn", R "bsc1", R "nhi", R "nni"]
              , .ops
                  [ .cmpi64 (R "hi1") .eq (.proj "rsp" 2) (R "c1")
                  , .cmpi64 (R "ni0") .eq (.proj "rsp" 3) (R "c0")
                  , .andi1 (R "try_p1") (R "hi1") (R "ni0")
                  ]
              , .ifI64 (R "r_p1") (R "try_p1")
                  [ .ops
                      (stStoreSP S_NLOC (R "r_enl") 2350 ++
                       stStoreSP K_CTX_LEN (R "r_enl") 2360 ++
                       [ .callI64 (R "rs1") "tlean_surf_synth_inst" [R "st", R "r_mtyz", R "c0"]
                       , .cmpi64 (R "rs1_ok") .ugt (R "rs1") (R "c0")
                       ] ++
                       stStoreSP S_NLOC (R "r_snl") 2370 ++
                       stStoreSP K_CTX_LEN (R "r_kcl") 2380)
                  , .ifI64 (R "r_sv1") (R "rs1_ok")
                      [ .ops (stStoreSPArr OFF_S_MVAR_VAL (R "rbid") (R "rs1") 200 ++ bumpZonkGen 2500) ]
                      (R "c1") [] (R "c0")
                  ]
                  (R "r_sv1") [] (R "c0")
              ]
              (R "r_p1") [] (R "c0")
          ]
          [R "rbid"]
      , .whileStmts "ri" [R "start_id", R "c1"]
          [R "id", R "ok"]
          (stLoadSP (R "nmv") S_NMVAR 10 ++
           [ .cmpi64 (R "lt") .ult (R "id") (R "nmv")
           , .cmpi64 (R "ok1") .eq (R "ok") (R "c1")
           , .andi1 (R "go") (R "lt") (R "ok1")
           ])
          (R "go")
          [R "bid", R "bok"]
          [ .ops
              (stLoadSPArr (R "is_in") OFF_S_MVAR_INST (R "bid") 20 ++
               stLoadSPArr (R "mval") OFF_S_MVAR_VAL (R "bid") 30 ++
               [ .cmpi64 (R "in1") .eq (R "is_in") (R "c1")
               , .cmpi64 (R "v0") .eq (R "mval") (R "c0")
               , .andi1 (R "need") (R "in1") (R "v0")
               ])
          , .ifI64 (R "nok") (R "need")
              [ .ops
                  (stLoadSPArr (R "mty") OFF_S_MVAR_TY (R "bid") 40 ++
                   stLoadSPArr (R "mnl2") OFF_S_MVAR_NLOC (R "bid") 2420 ++
                   stLoadSP (R "snl2") S_NLOC 2430 ++
                   stLoadSP (R "kcl2") K_CTX_LEN 2440 ++
                   [ .cmpi64 (R "dwn2") .ult (R "mnl2") (R "snl2")
                   , .selectI64 (R "enl2") (R "dwn2") (R "mnl2") (R "snl2")
                   , .callI64 (R "mtyz") "tlean_surf_zonk_ctx" [R "st", R "mty", R "enl2", R "f32"]
                   ])
              , .ifI64 (R "hm_r") (R "is_rdy")
                  [ .ops [ .callI64 (R "hm_rv") "tlean_surf_has_mvar" [R "st", R "mtyz", R "any_mv2", R "f64_2"] ] ]
                  (R "hm_rv")
                  []
                  (R "c0")
              , .ops [ .cmpi64 (R "do_syn") .eq (R "hm_r") (R "c0") ]
              , .ifI64 (R "r_syn") (R "do_syn")
                  [ .ops
                      (stStoreSP S_NLOC (R "enl2") 2450 ++
                       stStoreSP K_CTX_LEN (R "enl2") 2460 ++
                       [ .callI64 (R "sres") "tlean_surf_synth_inst" [R "st", R "mtyz", R "c0"]
                       , .cmpi64 (R "sok") .ugt (R "sres") (R "c0")
                       ] ++
                       stStoreSP S_NLOC (R "snl2") 2470 ++
                       stStoreSP K_CTX_LEN (R "kcl2") 2480)
                  , .ifI64 (R "r_sv") (R "sok")
                      [ .ops (stStoreSPArr OFF_S_MVAR_VAL (R "bid") (R "sres") 50 ++ bumpZonkGen 2510) ]
                      (R "c1")
                      [ .ops [ .cmpi64 (R "is_st") .eq (R "strict") (R "c1") ]
                      , .ifI64 (R "r_err") (R "is_st")
                          [ .ops (stStoreSP S_ERR (R "c1") 60) ] (R "c0")
                          [] (R "c1")
                      ]
                      (R "r_err")
                  ]
                  (R "r_sv")
                  []
                  (R "c1")
              ]
              (R "r_syn")
              []
              (R "c1")
          , .ops [ .addi64 (R "bid1") (R "bid") (R "c1") ]
          ]
          [R "bid1", R "nok"]
      , .ops [ .addi64 (R "res") (.proj "ri" 1) (R "c0") ]
      ]
  }

/-- `@tlean_surf_resolve_insts(%st) -> i64` (`1` = all resolved, `0` = missing instance) -/
def lowerSurfResolveInsts : MLIRFunc :=
  { name := "tlean_surf_resolve_insts"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .callI64 (R "res") "tlean_surf_resolve_insts_from" [R "st", R "c0", R "c1"]
          ]
      ]
  }

/-- `@tlean_surf_is_pi_binder(%st) -> i64` (`1` iff binder group followed by `->` or another binder) -/
def lowerSurfIsPiBinder : MLIRFunc :=
  { name := "tlean_surf_is_pi_binder"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c30") 30
          , .constI64 (R "c31") 31
          , .constI64 (R "c32") 32
          , .constI64 (R "c34") 34
          , .constI64 (R "c39") 39
          , .constI64 (R "c128") 128
          , .constI64 (R "c999") 999
          , .callI64 (R "isb") "tlean_surf_is_binder" [R "st"]
          , .cmpi64 (R "isb1") .eq (R "isb") (R "c1")
          ]
      , .ifI64 (R "res") (R "isb1")
          [ .ops
              [ .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "is_lp0") .eq (R "k0") (R "c30")
              ]
          , .ifI64 (R "r_lp") (R "is_lp0")
              [ .whileI64 "names" [R "c1"]
                  [R "pos"]
                  [ .callI64 (R "token") "tlean_surf_peek_kind_at" [R "st", R "pos"]
                  , .cmpi64 (R "name") .eq (R "token") (R "c1")
                  , .cmpi64 (R "bounded") .ult (R "pos") (R "c128")
                  , .andi1 (R "another") (R "name") (R "bounded") ]
                  (R "another") [R "here"]
                  [ .addi64 (R "next") (R "here") (R "c1") ] [R "next"]
              , .ops
                  [ .constI64 (R "colon") 37
                  , .callI64 (R "sep") "tlean_surf_peek_kind_at" [R "st", (.proj "names" 0)]
                  , .cmpi64 (R "typed") .eq (R "sep") (R "colon") ]
              , .whileI64 "pb" [R "c1", R "c1"]
                  [R "off", R "dp"]
                  [ .cmpi64 (R "dg0") .ugt (R "dp") (R "c0")
                  , .cmpi64 (R "dlt") .ult (R "dp") (R "c999")
                  , .cmpi64 (R "olt") .ult (R "off") (R "c128")
                  , .andi1 (R "go1") (R "dg0") (R "dlt")
                  , .andi1 (R "go") (R "go1") (R "olt")
                  ]
                  (R "go")
                  [R "boff", R "bdp"]
                  [ .callI64 (R "pk") "tlean_surf_peek_kind_at" [R "st", R "boff"]
                  , .cmpi64 (R "ieof") .eq (R "pk") (R "c0")
                  , .cmpi64 (R "ilp") .eq (R "pk") (R "c30")
                  , .cmpi64 (R "irp") .eq (R "pk") (R "c31")
                  , .addi64 (R "dp_p1") (R "bdp") (R "c1")
                  , .subi64 (R "dp_m1") (R "bdp") (R "c1")
                  , .selectI64 (R "nd0") (R "ieof") (R "c999") (R "bdp")
                  , .selectI64 (R "nd1") (R "ilp") (R "dp_p1") (R "nd0")
                  , .selectI64 (R "nd") (R "irp") (R "dp_m1") (R "nd1")
                  , .addi64 (R "noff") (R "boff") (R "c1")
                  ]
                  [R "noff", R "nd"]
              , .ops
                  [ .callI64 (R "ka") "tlean_surf_peek_kind_at" [R "st", (.proj "pb" 0)]
                  , .cmpi64 (R "dp0") .eq (.proj "pb" 1) (R "c0")
                  , .cmpi64 (R "ka39") .eq (R "ka") (R "c39")
                  , .cmpi64 (R "ka30") .eq (R "ka") (R "c30")
                  , .cmpi64 (R "ka32") .eq (R "ka") (R "c32")
                  , .cmpi64 (R "ka34") .eq (R "ka") (R "c34")
                  , .ori1 (R "kao1") (R "ka39") (R "ka30")
                  , .ori1 (R "kao2") (R "ka32") (R "ka34")
                  , .ori1 (R "kao") (R "kao1") (R "kao2")
                  , .andi1 (R "closed") (R "dp0") (R "kao")
                  , .andi1 (R "piok") (R "closed") (R "typed")
                  , .selectI64 (R "r_pi") (R "piok") (R "c1") (R "c0")
                  ]
              ]
              (R "r_pi")
              []
              (R "c1")
          ]
          (R "r_lp")
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_dot_proj(%st, %e_base, %sfx_off, %sfx_len) -> i64` (`0` if not found/ill-typed) -/
def lowerSurfDotProj : MLIRFunc :=
  { name := "tlean_surf_dot_proj"
  , params := [(R "st", .ptr), (R "e_base", .i64), (R "sfx_off", .i64), (R "sfx_len", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c32") 32
          , .constI64 (R "c64") 64
          , .constI64 (R "f512_dp") 512
          , .constI64 (R "c2048") S_SYM_CAP
          , .constI64 (R "ccap") C_CAP
          , .constI64 (R "nf") 9999999
          , .callI64 (R "sc_dp") "tlean_surf_sync_ctx" [R "st"]
          , .callI64 (R "bt_r") "tlean_surf_infer_m" [R "st", R "e_base", R "c32"]
          , .callI64 (R "bt") "tlean_surf_zonk" [R "st", R "bt_r", R "c32"]
          ]
      , .whileI64 "dphd0" [R "bt", R "c0"]
          [R "ph0_cur", R "ph0_cnt"]
          (stLoadSPArr (R "ph0_tg") OFF_E_TAG (R "ph0_cur") 1005 ++
           [ .cmpi64 (R "ph0_app") .eq (R "ph0_tg") (R "c3")
           , .cmpi64 (R "ph0_lt") .ult (R "ph0_cnt") (R "c64")
           , .andi1 (R "ph0_go") (R "ph0_app") (R "ph0_lt")
           ])
          (R "ph0_go")
          [R "bph0_cur", R "bph0_cnt"]
          (stLoadSPArr (R "bph0_fn") OFF_E_A (R "bph0_cur") 1015 ++
           [ .addi64 (R "bph0_cnt1") (R "bph0_cnt") (R "c1") ])
          [R "bph0_fn", R "bph0_cnt1"]
      , .ops
          (stLoadSPArr (R "hdt0") OFF_E_TAG (.proj "dphd0" 0) 1025 ++
           stLoadSPArr (R "hdc0") OFF_E_A (.proj "dphd0" 0) 1030 ++
           stLoadSPArr (R "hdlvls0") OFF_E_B (.proj "dphd0" 0) 1035 ++
           [ .cmpi64 (R "hd0_is_c") .eq (R "hdt0") (R "c2")
           , .cmpi64 (R "c0_lt") .ult (R "hdc0") (R "ccap")
           , .andi1 (R "hd0_ok1") (R "hd0_is_c") (R "c0_lt")
           , .selectI64 (R "scid0") (R "hd0_ok1") (R "hdc0") (R "c0")
           ] ++
           stLoadSPArr (R "hd0_nh") OFF_S_C_NAME_HASH (R "scid0") 1040 ++
           stLoadSPArr (R "hd0_nu") OFF_C_NPARAMS (R "scid0") 1045 ++
           [ .cmpi64 (R "nh0_ok") .ugt (R "hd0_nh") (R "c0")
           , .andi1 (R "hd0_ok") (R "hd0_ok1") (R "nh0_ok")
           ])
      , .ifI64 (R "msi0") (R "hd0_ok")
          [ .ops
              [ .callI64 (R "meth_h0") "tlean_surf_hash_join" [R "st", R "hd0_nh", R "sfx_off", R "sfx_len"]
              , .callI64 (R "msi0_l") "tlean_surf_lookup_sym" [R "st", R "meth_h0"]
              ]
          ]
          (R "msi0_l")
          []
          (R "nf")
      , .ops [ .cmpi64 (R "m0_found") .ult (R "msi0") (R "nf") ]
      , .ifI64 (R "res") (R "m0_found")
          [ .ops
              (stLoadSPArr (R "mcid0") OFF_S_SYM_CID (R "msi0") 1050 ++
               stLoadSPArr (R "mnu0") OFF_S_SYM_NUNIV (R "msi0") 1055 ++
               [ .cmpi64 (R "nu0_eq") .eq (R "mnu0") (R "hd0_nu")
               , .cmpi64 (R "hl0_nz") .ugt (R "hdlvls0") (R "c0")
               , .andi1 (R "reuse0_lv") (R "nu0_eq") (R "hl0_nz")
               ])
          , .ifI64 (R "mlvls0") (R "reuse0_lv")
              [] (R "hdlvls0")
              [ .whileI64 "mzp0" [R "mnu0", R "c0"]
                  [R "zi0", R "zp0"]
                  [ .cmpi64 (R "zg00") .ugt (R "zi0") (R "c0") ]
                  (R "zg00")
                  [R "bzi0", R "bzp0"]
                  [ .subi64 (R "bzi01") (R "bzi0") (R "c1")
                  , .callI64 (R "nzp0") "tlean_k_pool_cons" [R "st", R "c0", R "bzp0"]
                  ]
                  [R "bzi01", R "nzp0"]
              ]
              (.proj "mzp0" 1)
          , .ops
              ([ .callI64 (R "ec_m0") "tlean_k_alloc_e" [R "st", R "c2", R "mcid0", R "mlvls0", R "c0"]
               , .cmpi64 (R "mc0_lt") .ult (R "mcid0") (R "c2048")
               , .selectI64 (R "mscid0") (R "mc0_lt") (R "mcid0") (R "c0")
               ] ++
               stLoadSPArr (R "sbinfo0") OFF_S_SYM_BINFO (R "mscid0") 1060 ++
               stLoadSPArr (R "snargs0") OFF_S_SYM_NARGS (R "mscid0") 1065 ++
               [ .cmpi64 (R "has_bi0") .ugt (R "sbinfo0") (R "c0")
               , .andi1 (R "do_bi0") (R "mc0_lt") (R "has_bi0")
               ])
          , .ifI64 (R "r_bi0") (R "do_bi0")
              [ .ops [ .callI64 (R "mty00") "tlean_surf_infer_m" [R "st", R "ec_m0", R "c32"] ]
              , .whileI64 "abi0" [R "c0", R "ec_m0", R "mty00", R "c1"]
                  [R "ai0", R "acur0", R "aty0", R "ago0"]
                  ([ .cmpi64 (R "ai0_lt") .ult (R "ai0") (R "snargs0")
                   , .cmpi64 (R "ago01") .eq (R "ago0") (R "c1")
                   , .andi1 (R "a0_go1") (R "ai0_lt") (R "ago01")
                   , .shli64 (R "ash0") (R "ai0") (R "c1")
                   , .shrui64 (R "abv0") (R "sbinfo0") (R "ash0")
                   , .andi64 (R "abi0_v") (R "abv0") (R "c3")
                   , .cmpi64 (R "abi0_nz") .ugt (R "abi0_v") (R "c0")
                   , .andi1 (R "a0_go") (R "a0_go1") (R "abi0_nz")
                   ])
                  (R "a0_go")
                  [R "bai0", R "bacur0", R "baty0", R "bago0"]
                  ([ .callI64 (R "batyw0") "tlean_k_whnf" [R "st", R "baty0", R "c32"] ] ++
                   stLoadSPArr (R "batg0") OFF_E_TAG (R "batyw0") 1070 ++
                   stLoadSPArr (R "badom0") OFF_E_A (R "batyw0") 1075 ++
                   stLoadSPArr (R "bacod0") OFF_E_B (R "batyw0") 1080 ++
                   [ .cmpi64 (R "ba0_pi") .eq (R "batg0") (R "c5")
                   , .shli64 (R "bash0") (R "bai0") (R "c1")
                   , .shrui64 (R "babv0") (R "sbinfo0") (R "bash0")
                   , .andi64 (R "babi0") (R "babv0") (R "c3")
                   , .cmpi64 (R "ba0_ins") .eq (R "babi0") (R "c2")
                   , .selectI64 (R "ba0_iflg") (R "ba0_ins") (R "c1") (R "c0")
                   , .callI64 (R "bamv0") "tlean_surf_mvar_alloc" [R "st", R "badom0", R "ba0_iflg"]
                   , .callI64 (R "nacur0") "tlean_k_alloc_e" [R "st", R "c3", R "bacur0", R "bamv0", R "c0"]
                   , .callI64 (R "naty0") "tlean_k_e_inst" [R "st", R "bacod0", R "bamv0", R "c0", R "f512_dp"]
                   , .addi64 (R "bai01") (R "bai0") (R "c1")
                   , .selectI64 (R "nago0") (R "ba0_pi") (R "c1") (R "c0")
                   ])
                  [R "bai01", R "nacur0", R "naty0", R "nago0"]
              ]
              (.proj "abi0" 1)
              []
              (R "ec_m0")
          , .ops
              ([ .callI64 (R "cur_ty0") "tlean_surf_infer_m" [R "st", R "r_bi0", R "c32"]
               , .callI64 (R "ctw0") "tlean_k_whnf" [R "st", R "cur_ty0", R "c32"]
               ] ++
               stLoadSPArr (R "ct0_tg") OFF_E_TAG (R "ctw0") 1085 ++
               stLoadSPArr (R "ct0_dom") OFF_E_A (R "ctw0") 1090 ++
               [ .cmpi64 (R "is_pi0") .eq (R "ct0_tg") (R "c5") ])
          , .ifI64 (R "r_app0") (R "is_pi0")
              [ .ops
                      [ .callI64 (R "shape") "tlean_surf_unify_class_head" [R "st", R "ct0_dom", R "bt", R "c5"]
                      , .cmpi64 (R "aligned") .eq (R "shape") (R "c1") ]
                  , .ifI64 (R "refined") (R "aligned")
                      [ .ops
                          [ .callI64 (R "readyArgs") "tlean_surf_resolve_insts_from" [R "st", R "c0", R "c2"]
                          , .callI64 (R "domain") "tlean_surf_zonk" [R "st", R "ct0_dom", R "f512_dp"] ] ]
                      (R "domain") [] (R "ct0_dom")
                  , .ops
                      [ .callI64 (R "leftZ") "tlean_surf_zonk" [R "st", R "bt", R "f512_dp"]
                      , .callI64 (R "rightZ") "tlean_surf_zonk" [R "st", R "refined", R "f512_dp"]
                      , .callI64 (R "hasL") "tlean_surf_has_mvar" [R "st", R "leftZ", R "nf", R "f512_dp"]
                      , .callI64 (R "hasR") "tlean_surf_has_mvar" [R "st", R "rightZ", R "nf", R "f512_dp"]
                      , .cmpi64 (R "groundL") .eq (R "hasL") (R "c0")
                      , .cmpi64 (R "groundR") .eq (R "hasR") (R "c0")
                      , .andi1 (R "fixedDom") (R "groundL") (R "groundR") ]
                  , .ifI64 (R "uok0") (R "fixedDom")
                      [ .ops [ .callI64 (R "defEqDom") "tlean_k_is_def_eq" [R "st", R "leftZ", R "rightZ", R "f512_dp"] ] ]
                      (R "defEqDom")
                      [ .ops [ .callI64 (R "unifyDom") "tlean_surf_unify" [R "st", R "rightZ", R "leftZ", R "c32"] ] ]
                      (R "unifyDom")
                  , .ops [ .cmpi64 (R "u0_good") .eq (R "uok0") (R "c1") ]
              , .ifI64 (R "r_ug0") (R "u0_good")
                  [ .ops [ .callI64 (R "app_e0") "tlean_k_alloc_e" [R "st", R "c3", R "r_bi0", R "e_base", R "c0"] ] ]
                  (R "app_e0")
                  [ .ops
                      (stLoadSPArr (R "firstTag") OFF_E_TAG (R "ct0_dom") 5900 ++
                       [ .callI64 (R "peek") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                       , .callI64 (R "idVal") "tlean_surf_peek_val_at" [R "st", R "c0"]
                       , .callI64 (R "scope") "tlean_surf_lookup_loc" [R "st", R "idVal"]
                       , .callI64 (R "idSym") "tlean_surf_lookup_sym" [R "st", R "idVal"]
                       , .cmpi64 (R "imported") .ult (R "idSym") (R "nf")
                       , .selectI64 (R "idSafe") (R "imported") (R "idSym") (R "c0") ] ++
                       stLoadSPArr (R "argId") OFF_S_SYM_CID (R "idSafe") 5910 ++
                       stLoadSPArr (R "argNu") OFF_S_SYM_NUNIV (R "idSafe") 5920 ++
                       [ .cmpi64 (R "unshadowed") .eq (R "scope") (R "nf")
                       , .cmpi64 (R "identifier") .eq (R "peek") (R "c1")
                       , .cmpi64 (R "mono") .eq (R "argNu") (R "c0")
                       , .cmpi64 (R "sortFirst") .eq (R "firstTag") (R "c1")
                       , .cmpi64 (R "twoLevels") .eq (R "mnu0") (R "c2")
                       , .cmpi64 (R "oneLevel") .eq (R "hd0_nu") (R "c1")
                       , .andi1 (R "pair") (R "twoLevels") (R "oneLevel")
                       , .andi1 (R "leading") (R "sortFirst") (R "pair")
                       , .andi1 (R "known") (R "mono") (R "imported")
                       , .andi1 (R "global") (R "unshadowed") (R "identifier")
                       , .andi1 (R "argReady") (R "known") (R "global")
                       , .andi1 (R "delayed") (R "argReady") (R "leading") ])
                  , .ifI64 (R "method") (R "delayed")
                      [ .ops [ .callI64 (R "consume") "tlean_surf_bump" [R "st"]
                             , .callI64 (R "first") "tlean_k_alloc_e" [R "st", R "c2", R "argId", R "c0", R "c0"]
                             , .callI64 (R "receiverLevel") "tlean_k_pool_nth" [R "st", R "hdlvls0", R "c0"]
                             , .callI64 (R "second") "tlean_surf_apply_at_level"
                                 [R "st", R "mcid0", R "mnu0", R "first", R "e_base", R "c2", R "c0", R "receiverLevel"] ] ]
                      (R "second")
                  []
                  (R "c0")
                  ]
                  (R "method")
              ]
              (R "r_ug0")
              []
              (R "c0")
          ]
          (R "r_app0")
          [ .ops [ .callI64 (R "btw") "tlean_k_whnf" [R "st", R "bt", R "c32"] ]
      , .whileI64 "dphd" [R "btw", R "c0"]
          [R "ph_cur", R "ph_cnt"]
          (stLoadSPArr (R "ph_tg") OFF_E_TAG (R "ph_cur") 10 ++
           [ .cmpi64 (R "ph_app") .eq (R "ph_tg") (R "c3")
           , .cmpi64 (R "ph_lt") .ult (R "ph_cnt") (R "c64")
           , .andi1 (R "ph_go") (R "ph_app") (R "ph_lt")
           ])
          (R "ph_go")
          [R "bph_cur", R "bph_cnt"]
          (stLoadSPArr (R "bph_fn") OFF_E_A (R "bph_cur") 20 ++
           [ .addi64 (R "bph_cnt1") (R "bph_cnt") (R "c1") ])
          [R "bph_fn", R "bph_cnt1"]
      , .ops
          (stLoadSPArr (R "hdt") OFF_E_TAG (.proj "dphd" 0) 30 ++
           stLoadSPArr (R "hdc") OFF_E_A (.proj "dphd" 0) 40 ++
           stLoadSPArr (R "hdlvls") OFF_E_B (.proj "dphd" 0) 50 ++
           [ .cmpi64 (R "hd_is_c") .eq (R "hdt") (R "c2")
           , .cmpi64 (R "c_lt") .ult (R "hdc") (R "ccap")
           , .andi1 (R "hd_ok1") (R "hd_is_c") (R "c_lt")
           , .selectI64 (R "scid") (R "hd_ok1") (R "hdc") (R "c0")
           ] ++
           stLoadSPArr (R "hd_nh") OFF_S_C_NAME_HASH (R "scid") 60 ++
           stLoadSPArr (R "hd_nu") OFF_C_NPARAMS (R "scid") 70 ++
           [ .cmpi64 (R "nh_ok") .ugt (R "hd_nh") (R "c0")
           , .andi1 (R "hd_ok") (R "hd_ok1") (R "nh_ok")
           ])
      , .ifI64 (R "res1") (R "hd_ok")
          [ .ops
              [ .callI64 (R "meth_h") "tlean_surf_hash_join" [R "st", R "hd_nh", R "sfx_off", R "sfx_len"]
              , .callI64 (R "msi") "tlean_surf_lookup_sym" [R "st", R "meth_h"]
              , .cmpi64 (R "m_found") .ult (R "msi") (R "nf")
              ]
          , .ifI64 (R "r_mf") (R "m_found")
              [ .ops
                  (stLoadSPArr (R "mcid") OFF_S_SYM_CID (R "msi") 80 ++
                   stLoadSPArr (R "mnu") OFF_S_SYM_NUNIV (R "msi") 90 ++
                   [ .cmpi64 (R "nu_eq") .eq (R "mnu") (R "hd_nu")
                   , .cmpi64 (R "hl_nz") .ugt (R "hdlvls") (R "c0")
                   , .andi1 (R "reuse_lv") (R "nu_eq") (R "hl_nz")
                   ])
              , .ifI64 (R "mlvls") (R "reuse_lv")
                  [] (R "hdlvls")
                  [ .whileI64 "mzp" [R "mnu", R "c0"]
                      [R "zi", R "zp"]
                      [ .cmpi64 (R "zg0") .ugt (R "zi") (R "c0") ]
                      (R "zg0")
                      [R "bzi", R "bzp"]
                      [ .subi64 (R "bzi1") (R "bzi") (R "c1")
                      , .callI64 (R "nzp") "tlean_k_pool_cons" [R "st", R "c0", R "bzp"]
                      ]
                      [R "bzi1", R "nzp"]
                  ]
                  (.proj "mzp" 1)
              , .ops
                  ([ .callI64 (R "ec_m") "tlean_k_alloc_e" [R "st", R "c2", R "mcid", R "mlvls", R "c0"]
                   , .cmpi64 (R "mc_lt") .ult (R "mcid") (R "c2048")
                   , .selectI64 (R "mscid") (R "mc_lt") (R "mcid") (R "c0")
                   ] ++
                   stLoadSPArr (R "sbinfo") OFF_S_SYM_BINFO (R "mscid") 100 ++
                   stLoadSPArr (R "snargs") OFF_S_SYM_NARGS (R "mscid") 110 ++
                   [ .cmpi64 (R "has_bi") .ugt (R "sbinfo") (R "c0")
                   , .andi1 (R "do_bi") (R "mc_lt") (R "has_bi")
                   ])
              , .ifI64 (R "r_bi") (R "do_bi")
                  [ .ops [ .callI64 (R "mty0") "tlean_surf_infer_m" [R "st", R "ec_m", R "c32"] ]
                  , .whileI64 "abi" [R "c0", R "ec_m", R "mty0", R "c1"]
                      [R "ai", R "acur", R "aty", R "ago"]
                      ([ .cmpi64 (R "ai_lt") .ult (R "ai") (R "snargs")
                       , .cmpi64 (R "ago1") .eq (R "ago") (R "c1")
                       , .andi1 (R "a_go1") (R "ai_lt") (R "ago1")
                       , .shli64 (R "ash") (R "ai") (R "c1")
                       , .shrui64 (R "abv") (R "sbinfo") (R "ash")
                       , .andi64 (R "abi_v") (R "abv") (R "c3")
                       , .cmpi64 (R "abi_nz") .ugt (R "abi_v") (R "c0")
                       , .andi1 (R "a_go") (R "a_go1") (R "abi_nz")
                       ])
                      (R "a_go")
                      [R "bai", R "bacur", R "baty", R "bago"]
                      ([ .callI64 (R "batyw") "tlean_k_whnf" [R "st", R "baty", R "c32"] ] ++
                       stLoadSPArr (R "batg") OFF_E_TAG (R "batyw") 120 ++
                       stLoadSPArr (R "badom") OFF_E_A (R "batyw") 130 ++
                       stLoadSPArr (R "bacod") OFF_E_B (R "batyw") 140 ++
                       [ .cmpi64 (R "ba_pi") .eq (R "batg") (R "c5")
                       , .shli64 (R "bash") (R "bai") (R "c1")
                       , .shrui64 (R "babv") (R "sbinfo") (R "bash")
                       , .andi64 (R "babi") (R "babv") (R "c3")
                       , .cmpi64 (R "ba_ins") .eq (R "babi") (R "c2")
                       , .selectI64 (R "ba_iflg") (R "ba_ins") (R "c1") (R "c0")
                       , .callI64 (R "bamv") "tlean_surf_mvar_alloc" [R "st", R "badom", R "ba_iflg"]
                       , .callI64 (R "nacur") "tlean_k_alloc_e" [R "st", R "c3", R "bacur", R "bamv", R "c0"]
                       , .callI64 (R "naty") "tlean_k_e_inst" [R "st", R "bacod", R "bamv", R "c0", R "f512_dp"]
                       , .addi64 (R "bai1") (R "bai") (R "c1")
                       , .selectI64 (R "nago") (R "ba_pi") (R "c1") (R "c0")
                       ])
                      [R "bai1", R "nacur", R "naty", R "nago"]
                  ]
                  (.proj "abi" 1)
                  []
                  (R "ec_m")
              , .ops
                  ([ .callI64 (R "cur_ty") "tlean_surf_infer_m" [R "st", R "r_bi", R "c32"]
                   , .callI64 (R "ctw") "tlean_k_whnf" [R "st", R "cur_ty", R "c32"]
                   ] ++
                   stLoadSPArr (R "ct_tg") OFF_E_TAG (R "ctw") 150 ++
                   stLoadSPArr (R "ct_dom") OFF_E_A (R "ctw") 160 ++
                   [ .cmpi64 (R "is_pi") .eq (R "ct_tg") (R "c5") ])
              , .ifI64 (R "r_app") (R "is_pi")
                  [ .ops
                      [ .callI64 (R "uok") "tlean_surf_unify" [R "st", R "ct_dom", R "bt", R "c32"]
                      , .cmpi64 (R "u_good") .eq (R "uok") (R "c1")
                      ]
                  , .ifI64 (R "r_ug") (R "u_good")
                      [ .ops [ .callI64 (R "app_e") "tlean_k_alloc_e" [R "st", R "c3", R "r_bi", R "e_base", R "c0"] ] ]
                      (R "app_e")
                      []
                      (R "c0")
                  ]
                  (R "r_ug")
                  []
                  (R "c0")
              ]
              (R "r_app")
              []
              (R "c0")
          ]
          (R "r_mf")
          []
          (R "c0")
          ]
          (R "res1")
      ]
  }

/-- `@tlean_surf_resolve_dotted(%st, %tidx) -> i64` (`0` if not resolvable) -/
def lowerSurfResolveDotted : MLIRFunc :=
  { name := "tlean_surf_resolve_dotted"
  , params := [(R "st", .ptr), (R "tidx", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c46") 46
           , .constI64 (R "c131") 131
           , .constI64 (R "c1024") 1024
           , .constI64 (R "c5381") 5381
           , .constI64 (R "nf") 9999999
           ] ++
           stLoadSPArr (R "soff") OFF_S_TOK_SOFF (R "tidx") 10 ++
           stLoadSPArr (R "slen") OFF_S_TOK_SLEN (R "tidx") 20)
      , .whileStmts "dp_p" [R "c0", R "c5381", R "c0", R "c0"]
          [R "i", R "h", R "best_pos", R "best_e"]
          [ .cmpi64 (R "ilt") .ult (R "i") (R "slen")
          , .cmpi64 (R "i1024") .ult (R "i") (R "c1024")
          , .andi1 (R "pgo") (R "ilt") (R "i1024")
          ]
          (R "pgo")
          [R "bi", R "bh", R "bbp", R "bbe"]
          [ .ops
              ([ .addi64 (R "idx") (R "soff") (R "bi") ] ++
               stLoadSPArr (R "b") OFF_S_STR_BUF (R "idx") 30 ++
               [ .cmpi64 (R "is_d") .eq (R "b") (R "c46")
               , .cmpi64 (R "ig0") .ugt (R "bi") (R "c0")
               , .andi1 (R "is_dot") (R "is_d") (R "ig0")
               ])
          , .ifI64 (R "cand_e") (R "is_dot")
              [ .ops
                  [ .callI64 (R "lidx") "tlean_surf_lookup_loc" [R "st", R "bh"]
                  , .cmpi64 (R "is_loc") .ult (R "lidx") (R "nf")
                  ]
              , .ifI64 (R "rlc") (R "is_loc")
                  [ .ops [ .callI64 (R "ebv") "tlean_k_alloc_e" [R "st", R "c0", R "lidx", R "c0", R "c0"] ] ]
                  (R "ebv")
                  [ .ops
                      [ .callI64 (R "si") "tlean_surf_lookup_sym_open" [R "st", R "bh", R "soff", R "bi"]
                      , .cmpi64 (R "is_sym") .ult (R "si") (R "nf")
                      ]
                  , .ifI64 (R "rsy") (R "is_sym")
                      [ .ops
                          (stLoadSPArr (R "cid") OFF_S_SYM_CID (R "si") 40 ++
                           stLoadSPArr (R "nu") OFF_S_SYM_NUNIV (R "si") 50)
                      , .whileI64 "dzp" [R "nu", R "c0"]
                          [R "zi", R "zp"]
                          [ .cmpi64 (R "zg0") .ugt (R "zi") (R "c0") ]
                          (R "zg0")
                          [R "bzi", R "bzp"]
                          [ .subi64 (R "bzi1") (R "bzi") (R "c1")
                          , .callI64 (R "nzp") "tlean_k_pool_cons" [R "st", R "c0", R "bzp"]
                          ]
                          [R "bzi1", R "nzp"]
                      , .ops
                          ([ .callI64 (R "ec") "tlean_k_alloc_e" [R "st", R "c2", R "cid", (.proj "dzp" 1), R "c0"]
                           , .constI64 (R "c2048_rd") S_SYM_CAP
                           , .constI64 (R "c3_rd") 3
                           , .constI64 (R "c5_rd") 5
                           , .constI64 (R "c32_rd") 32
                           , .constI64 (R "f512_rd") 512
                           , .cmpi64 (R "cid_lt_rd") .ult (R "cid") (R "c2048_rd")
                           , .selectI64 (R "scid_rd") (R "cid_lt_rd") (R "cid") (R "c0")
                           ] ++
                           stLoadSPArr (R "sbi_rd") OFF_S_SYM_BINFO (R "scid_rd") 1100 ++
                           stLoadSPArr (R "sna_rd") OFF_S_SYM_NARGS (R "scid_rd") 1105 ++
                           [ .cmpi64 (R "hbi_rd") .ugt (R "sbi_rd") (R "c0")
                           , .andi1 (R "do_bi_rd") (R "cid_lt_rd") (R "hbi_rd")
                           ])
                      , .ifI64 (R "ec_inst") (R "do_bi_rd")
                          [ .ops [ .callI64 (R "rty0") "tlean_surf_infer_m" [R "st", R "ec", R "c32_rd"] ]
                          , .whileI64 "rdbi" [R "c0", R "ec", R "rty0", R "c1"]
                              [R "ri_d", R "rcur_d", R "rty_d", R "rgo_d"]
                              ([ .cmpi64 (R "ri_lt") .ult (R "ri_d") (R "sna_rd")
                               , .cmpi64 (R "rgo1") .eq (R "rgo_d") (R "c1")
                               , .andi1 (R "rd_go1") (R "ri_lt") (R "rgo1")
                               , .shli64 (R "rsh") (R "ri_d") (R "c1")
                               , .shrui64 (R "rbv") (R "sbi_rd") (R "rsh")
                               , .andi64 (R "rbi_v") (R "rbv") (R "c3_rd")
                               , .cmpi64 (R "rbi_nz") .ugt (R "rbi_v") (R "c0")
                               , .andi1 (R "rd_go") (R "rd_go1") (R "rbi_nz")
                               ])
                              (R "rd_go")
                              [R "bri_d", R "brcur_d", R "brty_d", R "brgo_d"]
                              ([ .callI64 (R "brtyw") "tlean_k_whnf" [R "st", R "brty_d", R "c32_rd"] ] ++
                               stLoadSPArr (R "brtg") OFF_E_TAG (R "brtyw") 1110 ++
                               stLoadSPArr (R "brdom") OFF_E_A (R "brtyw") 1115 ++
                               stLoadSPArr (R "brcod") OFF_E_B (R "brtyw") 1120 ++
                               [ .cmpi64 (R "br_pi") .eq (R "brtg") (R "c5_rd")
                               , .shli64 (R "brsh") (R "bri_d") (R "c1")
                               , .shrui64 (R "brbv") (R "sbi_rd") (R "brsh")
                               , .andi64 (R "brbi") (R "brbv") (R "c3_rd")
                               , .cmpi64 (R "br_ins") .eq (R "brbi") (R "c2")
                               , .selectI64 (R "br_iflg") (R "br_ins") (R "c1") (R "c0")
                               , .callI64 (R "brmv") "tlean_surf_mvar_alloc" [R "st", R "brdom", R "br_iflg"]
                               , .callI64 (R "nrcur_d") "tlean_k_alloc_e" [R "st", R "c3_rd", R "brcur_d", R "brmv", R "c0"]
                               , .callI64 (R "nrty_d") "tlean_k_e_inst" [R "st", R "brcod", R "brmv", R "c0", R "f512_rd"]
                               , .addi64 (R "bri_d1") (R "bri_d") (R "c1")
                               , .selectI64 (R "nrgo_d") (R "br_pi") (R "c1") (R "c0")
                               ])
                              [R "bri_d1", R "nrcur_d", R "nrty_d", R "nrgo_d"]
                          ]
                          (.proj "rdbi" 1)
                          []
                          (R "ec")
                      ]
                      (R "ec_inst")
                      []
                      (R "c0")
                  ]
                  (R "rsy")
              ]
              (R "rlc")
              []
              (R "c0")
          , .ops
              [ .cmpi64 (R "has_cand") .ugt (R "cand_e") (R "c0")
              , .selectI64 (R "nbp") (R "has_cand") (R "bi") (R "bbp")
              , .selectI64 (R "nbe") (R "has_cand") (R "cand_e") (R "bbe")
              , .mulI64 (R "hm") (R "bh") (R "c131")
              , .addi64 (R "nh") (R "hm") (R "b")
              , .addi64 (R "bi1") (R "bi") (R "c1")
              ]
          ]
          [R "bi1", R "nh", R "nbp", R "nbe"]
      , .ops
          [ .addi64 (R "best_pos_f") (.proj "dp_p" 2) (R "c0")
          , .addi64 (R "best_e_f") (.proj "dp_p" 3) (R "c0")
          , .cmpi64 (R "has_best") .ugt (R "best_e_f") (R "c0")
          ]
      , .ifI64 (R "res") (R "has_best")
          [ .ops [ .addi64 (R "start_i") (R "best_pos_f") (R "c1") ]
          , .whileStmts "dp_s" [R "start_i", R "best_e_f"]
              [R "cur_i", R "cur_e"]
              [ .cmpi64 (R "cilt") .ult (R "cur_i") (R "slen")
              , .cmpi64 (R "ci1024") .ult (R "cur_i") (R "c1024")
              , .cmpi64 (R "ce_nz") .ugt (R "cur_e") (R "c0")
              , .andi1 (R "sgo1") (R "cilt") (R "ci1024")
              , .andi1 (R "sgo") (R "sgo1") (R "ce_nz")
              ]
              (R "sgo")
              [R "bci", R "bce"]
              [ .whileI64 "dp_seg" [R "bci", R "c1"]
                  [R "j", R "sg"]
                  [ .cmpi64 (R "jlt") .ult (R "j") (R "slen")
                  , .cmpi64 (R "j1024") .ult (R "j") (R "c1024")
                  , .cmpi64 (R "sg1") .eq (R "sg") (R "c1")
                  , .andi1 (R "jgo1") (R "jlt") (R "j1024")
                  , .andi1 (R "jgo") (R "jgo1") (R "sg1")
                  ]
                  (R "jgo")
                  [R "bj", R "bsg"]
                  ([ .addi64 (R "sidx") (R "soff") (R "bj") ] ++
                   stLoadSPArr (R "sb") OFF_S_STR_BUF (R "sidx") 60 ++
                   [ .cmpi64 (R "is_sd") .eq (R "sb") (R "c46")
                   , .addi64 (R "bj1") (R "bj") (R "c1")
                   , .selectI64 (R "nj") (R "is_sd") (R "bj") (R "bj1")
                   , .selectI64 (R "nsg") (R "is_sd") (R "c0") (R "c1")
                   ])
                  [R "nj", R "nsg"]
              , .ops
                  [ .addi64 (R "seg_end") (.proj "dp_seg" 0) (R "c0")
                  , .subi64 (R "seg_len") (R "seg_end") (R "bci")
                  , .cmpi64 (R "seg_ok") .ugt (R "seg_len") (R "c0")
                  ]
              , .ifI64 (R "next_e") (R "seg_ok")
                  [ .ops
                      [ .addi64 (R "sfx_off") (R "soff") (R "bci")
                      , .callI64 (R "proj_e") "tlean_surf_dot_proj" [R "st", R "bce", R "sfx_off", R "seg_len"]
                      ]
                  ]
                  (R "proj_e")
                  []
                  (R "c0")
              , .ops [ .addi64 (R "ncur_i") (R "seg_end") (R "c1") ]
              ]
              [R "ncur_i", R "next_e"]
          ]
          (.proj "dp_s" 1)
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_synth_poly_op(%st, %cls_cid, %proj_cid, %ty, %a, %b, %is_bin) -> i64`
    Synthesizes `@cls_cid ty` and constructs `@proj_cid.{u} ty inst a [b]`.
    Sets `S_ERR = 1` and returns `0` if instance synthesis fails. -/
def lowerSurfSynthPolyOp : MLIRFunc :=
  { name := "tlean_surf_synth_poly_op"
  , params := [(R "st", .ptr), (R "cls_cid", .i64), (R "proj_cid", .i64), (R "ty", .i64), (R "a", .i64), (R "b", .i64), (R "is_bin", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128
           , .callI64 (R "tyz") "tlean_surf_zonk" [R "st", R "ty", R "f32"]
           , .callI64 (R "su") "tlean_surf_sort_level" [R "st", R "tyz"]
           ] ++
           stLoadSPArr (R "utg") OFF_U_TAG (R "su") 10 ++
           stLoadSPArr (R "ua") OFF_U_A (R "su") 20 ++
           [ .cmpi64 (R "iss") .eq (R "utg") (R "c1")
           , .selectI64 (R "u") (R "iss") (R "ua") (R "c0")
           , .callI64 (R "upool") "tlean_k_pool_cons" [R "st", R "u", R "c0"]
           , .callI64 (R "cls_c") "tlean_k_alloc_e" [R "st", R "c2", R "cls_cid", R "upool", R "c0"]
           , .callI64 (R "goal") "tlean_k_alloc_e" [R "st", R "c3", R "cls_c", R "tyz", R "c0"]
           , .callI64 (R "inst") "tlean_surf_synth_inst" [R "st", R "goal", R "c0"]
           , .cmpi64 (R "ok") .ugt (R "inst") (R "c0")
           ])
      , .ifI64 (R "res") (R "ok")
          [ .ops
              [ .callI64 (R "a_c") "tlean_surf_try_nat_cast" [R "st", R "a", R "tyz"]
              , .callI64 (R "proj_c") "tlean_k_alloc_e" [R "st", R "c2", R "proj_cid", R "upool", R "c0"]
              , .callI64 (R "p1") "tlean_k_alloc_e" [R "st", R "c3", R "proj_c", R "tyz", R "c0"]
              , .callI64 (R "p2") "tlean_k_alloc_e" [R "st", R "c3", R "p1", R "inst", R "c0"]
              , .callI64 (R "p3") "tlean_k_alloc_e" [R "st", R "c3", R "p2", R "a_c", R "c0"]
              , .cmpi64 (R "bin") .ugt (R "is_bin") (R "c0")
              ]
          , .ifI64 (R "out") (R "bin")
              [ .ops
                  [ .callI64 (R "b_c") "tlean_surf_try_nat_cast" [R "st", R "b", R "tyz"]
                  , .callI64 (R "p4") "tlean_k_alloc_e" [R "st", R "c3", R "p3", R "b_c", R "c0"]
                  ]
              ]
              (R "p4")
              []
              (R "p3")
          ]
          (R "out")
          [ .ops (stStoreSP S_ERR (R "c1") 30) ]
          (R "c0")
      ]
  }

/-- `@tlean_surf_synth_hpow(%st, %lhs, %rhs, %exp) -> i64` -/
def lowerSurfSynthHPow : MLIRFunc :=
  { name := "tlean_surf_synth_hpow"
  , params := [(R "st", .ptr), (R "lhs", .i64), (R "rhs", .i64), (R "exp", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "f32") 32
          , .constI64 (R "nf") 9999999
          , .constI64 (R "sc_nat") SCID_NAT
          , .constI64 (R "h_hpow") (surfHashBytes [72, 80, 111, 119])
          , .constI64 (R "h_hpow_f") (surfHashBytes [72, 80, 111, 119, 46, 104, 80, 111, 119])
          , .constI64 (R "h_npow") (surfHashBytes [78, 97, 116, 46, 112, 111, 119])
          , .callI64 (R "hp_si") "tlean_surf_lookup_sym" [R "st", R "h_hpow"]
          , .callI64 (R "hf_si") "tlean_surf_lookup_sym" [R "st", R "h_hpow_f"]
          , .cmpi64 (R "hp_ok") .ult (R "hp_si") (R "nf")
          , .cmpi64 (R "hf_ok") .ult (R "hf_si") (R "nf")
          , .andi1 (R "has_hp") (R "hp_ok") (R "hf_ok")
          , .callI64 (R "ty1_r") "tlean_surf_infer_m" [R "st", R "lhs", R "f32"]
          , .callI64 (R "ty1_z") "tlean_surf_zonk" [R "st", R "ty1_r", R "f32"]
          , .callI64 (R "ty1") "tlean_k_whnf" [R "st", R "ty1_z", R "f32"]
          , .callI64 (R "ty2_r") "tlean_surf_infer_m" [R "st", R "rhs", R "f32"]
          , .callI64 (R "ty2_z") "tlean_surf_zonk" [R "st", R "ty2_r", R "f32"]
          , .callI64 (R "ty2") "tlean_k_whnf" [R "st", R "ty2_z", R "f32"]
          , .cmpi64 (R "has_exp") .ugt (R "exp") (R "c0")
          , .selectI64 (R "ty3") (R "has_exp") (R "exp") (R "ty1")
          ]
      , .ifI64 (R "res") (R "has_hp")
          [ .ops
              (stLoadSPArr (R "hp_cid") OFF_S_SYM_CID (R "hp_si") 10 ++
               stLoadSPArr (R "hf_cid") OFF_S_SYM_CID (R "hf_si") 20 ++
               [ .callI64 (R "su1") "tlean_surf_sort_level" [R "st", R "ty1"]
               , .callI64 (R "su2") "tlean_surf_sort_level" [R "st", R "ty2"]
               , .callI64 (R "su3") "tlean_surf_sort_level" [R "st", R "ty3"]
               ] ++
               stLoadSPArr (R "u1t") OFF_U_TAG (R "su1") 30 ++
               stLoadSPArr (R "u1a") OFF_U_A (R "su1") 40 ++
               stLoadSPArr (R "u2t") OFF_U_TAG (R "su2") 50 ++
               stLoadSPArr (R "u2a") OFF_U_A (R "su2") 60 ++
               stLoadSPArr (R "u3t") OFF_U_TAG (R "su3") 70 ++
               stLoadSPArr (R "u3a") OFF_U_A (R "su3") 80 ++
               [ .cmpi64 (R "s1") .eq (R "u1t") (R "c1")
               , .selectI64 (R "u1") (R "s1") (R "u1a") (R "c0")
               , .cmpi64 (R "s2") .eq (R "u2t") (R "c1")
               , .selectI64 (R "u2") (R "s2") (R "u2a") (R "c0")
               , .cmpi64 (R "s3") .eq (R "u3t") (R "c1")
               , .selectI64 (R "u3") (R "s3") (R "u3a") (R "c0")
               , .callI64 (R "p3") "tlean_k_pool_cons" [R "st", R "u3", R "c0"]
               , .callI64 (R "p2") "tlean_k_pool_cons" [R "st", R "u2", R "p3"]
               , .callI64 (R "upool") "tlean_k_pool_cons" [R "st", R "u1", R "p2"]
               , .callI64 (R "hc") "tlean_k_alloc_e" [R "st", R "c2", R "hp_cid", R "upool", R "c0"]
               , .callI64 (R "hg1") "tlean_k_alloc_e" [R "st", R "c3", R "hc", R "ty1", R "c0"]
               , .callI64 (R "hg2") "tlean_k_alloc_e" [R "st", R "c3", R "hg1", R "ty2", R "c0"]
               , .callI64 (R "goal") "tlean_k_alloc_e" [R "st", R "c3", R "hg2", R "ty3", R "c0"]
               , .callI64 (R "inst") "tlean_surf_synth_inst" [R "st", R "goal", R "c0"]
               , .cmpi64 (R "i_ok") .ugt (R "inst") (R "c0")
               ])
          , .ifI64 (R "r_hp") (R "i_ok")
              [ .ops
                  [ .callI64 (R "fc") "tlean_k_alloc_e" [R "st", R "c2", R "hf_cid", R "upool", R "c0"]
                  , .callI64 (R "a1") "tlean_k_alloc_e" [R "st", R "c3", R "fc", R "ty1", R "c0"]
                  , .callI64 (R "a2") "tlean_k_alloc_e" [R "st", R "c3", R "a1", R "ty2", R "c0"]
                  , .callI64 (R "a3") "tlean_k_alloc_e" [R "st", R "c3", R "a2", R "ty3", R "c0"]
                  , .callI64 (R "a4") "tlean_k_alloc_e" [R "st", R "c3", R "a3", R "inst", R "c0"]
                  , .callI64 (R "a5") "tlean_k_alloc_e" [R "st", R "c3", R "a4", R "lhs", R "c0"]
                  , .callI64 (R "a6") "tlean_k_alloc_e" [R "st", R "c3", R "a5", R "rhs", R "c0"]
                  ]
              ]
              (R "a6")
              [ .ops (stStoreSP S_ERR (R "c1") 90) ]
              (R "c0")
          ]
          (R "r_hp")
          [ .ops
              (stLoadSPArr (R "t1g") OFF_E_TAG (R "ty1") 100 ++
               stLoadSPArr (R "t1a") OFF_E_A (R "ty1") 110 ++
               stLoadSPArr (R "t2g") OFF_E_TAG (R "ty2") 120 ++
               stLoadSPArr (R "t2a") OFF_E_A (R "ty2") 130 ++
               [ .callI64 (R "np_si") "tlean_surf_lookup_sym" [R "st", R "h_npow"]
               , .cmpi64 (R "np_ok") .ult (R "np_si") (R "nf")
               , .cmpi64 (R "n1c") .eq (R "t1g") (R "c2")
               , .cmpi64 (R "n1i") .eq (R "t1a") (R "sc_nat")
               , .cmpi64 (R "n2c") .eq (R "t2g") (R "c2")
               , .cmpi64 (R "n2i") .eq (R "t2a") (R "sc_nat")
               , .andi1 (R "n1") (R "n1c") (R "n1i")
               , .andi1 (R "n2") (R "n2c") (R "n2i")
               , .andi1 (R "nb") (R "n1") (R "n2")
               , .andi1 (R "do_np") (R "nb") (R "np_ok")
               ])
          , .ifI64 (R "r_np") (R "do_np")
              [ .ops
                  (stLoadSPArr (R "np_cid") OFF_S_SYM_CID (R "np_si") 140 ++
                   [ .callI64 (R "npc") "tlean_k_alloc_e" [R "st", R "c2", R "np_cid", R "c0", R "c0"]
                   , .callI64 (R "np1") "tlean_k_alloc_e" [R "st", R "c3", R "npc", R "lhs", R "c0"]
                   , .callI64 (R "np2") "tlean_k_alloc_e" [R "st", R "c3", R "np1", R "rhs", R "c0"]
                   ])
              ]
              (R "np2")
              [ .ops (stStoreSP S_ERR (R "c1") 150) ]
              (R "c0")
          ]
          (R "r_np")
      ]
  }

/-- `@tlean_surf_parse_anon_body(%st, %exp, %depth, %close) -> i64`
    Round parentheses require a product at every comma.
    Parses the interior and closing `⟩` of `⟨...⟩` for `And`/`Prod`/`Exists`
    (supporting right-nested tuples `⟨a, b, c, ...⟩`) and single-constructor
    structures/classes (`OFF_C_STRUCT == 1`, e.g., `Fact (Nat.Prime 7) := ⟨by norm_num⟩`). -/
def lowerSurfParseAnonBody : MLIRFunc :=
  { name := "tlean_surf_parse_anon_body"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64), (R "close", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c5") 5
           , .constI64 (R "c8") 8
           , .constI64 (R "c16") 16
           , .constI64 (R "c18") 18
           , .constI64 (R "c34") 34
           , .constI64 (R "c46") 46
           , .constI64 (R "c64") 64
           , .constI64 (R "c65") 65
           , .constI64 (R "c66") 66
           , .constI64 (R "f32") 32
           , .constI64 (R "f512_ab") 512
           , .constI64 (R "ccap") C_CAP
           , .constI64 (R "nf") 9999999
           , .addi64 (R "d1") (R "depth") (R "c1")
           , .callI64 (R "exw") "tlean_k_whnf" [R "st", R "exp", R "f32"]
           ] ++
           -- Walk spine to find head constant & count args
           [])
      , .whileI64 "ahd" [R "exw", R "c0"]
          [R "cur", R "cnt"]
          (stLoadSPArr (R "ctg") OFF_E_TAG (R "cur") 10 ++
           [ .cmpi64 (R "is_ap") .eq (R "ctg") (R "c3")
           , .cmpi64 (R "lt64") .ult (R "cnt") (R "c64")
           , .andi1 (R "go") (R "is_ap") (R "lt64")
           ])
          (R "go")
          [R "bcur", R "bcnt"]
          (stLoadSPArr (R "cfn") OFF_E_A (R "bcur") 20 ++
           [ .addi64 (R "bcnt1") (R "bcnt") (R "c1") ])
          [R "cfn", R "bcnt1"]
      , .ops
          (stLoadSPArr (R "htg") OFF_E_TAG (.proj "ahd" 0) 30 ++
           stLoadSPArr (R "hcid") OFF_E_A (.proj "ahd" 0) 40 ++
           stLoadSPArr (R "hlvls") OFF_E_B (.proj "ahd" 0) 50 ++
           [ .cmpi64 (R "h_cst") .eq (R "htg") (R "c2")
           , .cmpi64 (R "n2") .eq (.proj "ahd" 1) (R "c2")
           , .cmpi64 (R "h_and") .eq (R "hcid") (R "c16")
           , .cmpi64 (R "h_prd") .eq (R "hcid") (R "c18")
           , .cmpi64 (R "h_ex") .eq (R "hcid") (R "c34")
           , .andi1 (R "hc2") (R "h_cst") (R "n2")
           , .andi1 (R "is_and") (R "hc2") (R "h_and")
           , .andi1 (R "is_prd") (R "hc2") (R "h_prd")
           , .andi1 (R "is_exs") (R "hc2") (R "h_ex")
           , .ori1 (R "is_ap2") (R "is_and") (R "is_prd")
           , .cmpi64 (R "angle") .eq (R "close") (R "c66")
           , .ori1 (R "bin_head") (R "is_ap2") (R "is_exs")
           , .andi1 (R "angle_bin") (R "angle") (R "bin_head")
           , .ori1 (R "is_bin") (R "is_prd") (R "angle_bin")
           , .cmpi64 (R "hc_lt") .ult (R "hcid") (R "ccap")
           , .selectI64 (R "safe_h") (R "hc_lt") (R "hcid") (R "c0")
           ] ++
           stLoadSPArr (R "is_stf") OFF_C_STRUCT (R "safe_h") 60 ++
           stLoadSPArr (R "c_pool") OFF_C_CTORS (R "safe_h") 70 ++
           stLoadSPArr (R "cls_ct") OFF_S_CLASS_CTOR (R "safe_h") 75 ++
           stLoadSPArr (R "ind_np") OFF_C_IND_NP (R "safe_h") 80 ++
           [ .cmpi64 (R "st1") .eq (R "is_stf") (R "c1")
           , .cmpi64 (R "cp_nz") .ugt (R "c_pool") (R "c0")
           , .cmpi64 (R "cc_nz") .ugt (R "cls_ct") (R "c0")
           , .ori1 (R "has_ct") (R "cp_nz") (R "cc_nz")
           , .andi1 (R "st_a") (R "h_cst") (R "hc_lt")
           , .andi1 (R "st_b") (R "st1") (R "has_ct")
           , .andi1 (R "struct_head") (R "st_a") (R "st_b")
           , .andi1 (R "is_struct") (R "angle") (R "struct_head")
           ])
      , .ifI64 (R "res") (R "is_bin")
          [ .ops
              (stLoadSPArr (R "ef1") OFF_E_A (R "exw") 90 ++
               stLoadSPArr (R "eB") OFF_E_B (R "exw") 100 ++
               stLoadSPArr (R "eA") OFF_E_B (R "ef1") 110 ++
               [ .callI64 (R "ka") "tlean_surf_parse_expr" [R "st", R "eA", R "d1"]
               , .callI64 (R "ex_cm") "tlean_surf_expect" [R "st", R "c46"]
               , .selectI64 (R "pka_v") (R "is_exs") (R "c1") (R "c0")
               , .cmpi64 (R "do_pka") .eq (R "pka_v") (R "c1")
               ])
          , .ifI64 (R "bt_exp") (R "do_pka")
              [ .ops [ .callI64 (R "pka") "tlean_k_alloc_e" [R "st", R "c3", R "eB", R "ka", R "c0"] ] ]
              (R "pka")
              []
              (R "eB")
          , .ops
              ([ .callI64 (R "btw") "tlean_k_whnf" [R "st", R "bt_exp", R "f32"]
               , .callI64 (R "pk_b") "tlean_surf_peek_kind_at" [R "st", R "c0"]
               , .cmpi64 (R "b_is_la") .eq (R "pk_b") (R "c65")
               ] ++
               stLoadSP (R "sv_pos") S_POS 120 ++
               stLoadSP (R "sv_err") S_ERR 130 ++
               stLoadSP (R "sv_mv") S_NMVAR 140 ++
               [ .callI64 (R "kb_try") "tlean_surf_parse_expr" [R "st", R "bt_exp", R "d1"]
               , .callI64 (R "pk_after") "tlean_surf_peek_kind_at" [R "st", R "c0"]
               ] ++
               stLoadSP (R "err_after") S_ERR 150 ++
               [ .cmpi64 (R "ea0") .eq (R "err_after") (R "c0")
               , .cmpi64 (R "at_ra") .eq (R "pk_after") (R "close")
               , .andi1 (R "try_ok") (R "ea0") (R "at_ra")
               ])
          , .ifI64 (R "kb_fin") (R "try_ok")
              [ .ops [ .callI64 (R "ex_ra1") "tlean_surf_expect" [R "st", R "close"] ] ]
              (R "kb_try")
              [ .ops
                  (stStoreSP S_POS (R "sv_pos") 160 ++
                   stStoreSP S_ERR (R "sv_err") 170 ++
                   stStoreSP S_NMVAR (R "sv_mv") 180 ++
                   bumpZonkGen 2000 ++
                   [ .selectI64 (R "nba") (R "b_is_la") (R "c0") (R "c1")
                   , .cmpi64 (R "do_rec") .eq (R "nba") (R "c1")
                   ])
              , .ifI64 (R "kb_r") (R "do_rec")
                  [ .ops [ .callI64 (R "kb_rec") "tlean_surf_parse_anon_body" [R "st", R "bt_exp", R "d1", R "close"] ] ]
                  (R "kb_rec")
                  [ .ops (stStoreSP S_ERR (R "c1") 190) ]
                  (R "c0")
              ]
              (R "kb_r")
          , .ops
              [ .constI64 (R "cAI") SCID_AND_INTRO
              , .constI64 (R "cPM") SCID_PROD_MK
              , .constI64 (R "cEI") SCID_EXISTS_INTRO
              , .selectI64 (R "cc1") (R "is_and") (R "cAI") (R "cPM")
              , .selectI64 (R "cc_id") (R "is_exs") (R "cEI") (R "cc1")
              , .selectI64 (R "cc_lv") (R "is_and") (R "c0") (R "hlvls")
              , .callI64 (R "ec0") "tlean_k_alloc_e" [R "st", R "c2", R "cc_id", R "cc_lv", R "c0"]
              , .callI64 (R "ec1") "tlean_k_alloc_e" [R "st", R "c3", R "ec0", R "eA", R "c0"]
              , .callI64 (R "ec2") "tlean_k_alloc_e" [R "st", R "c3", R "ec1", R "eB", R "c0"]
              , .callI64 (R "ec3") "tlean_k_alloc_e" [R "st", R "c3", R "ec2", R "ka", R "c0"]
              , .callI64 (R "ec4") "tlean_k_alloc_e" [R "st", R "c3", R "ec3", R "kb_fin", R "c0"]
              ]
          ]
          (R "ec4")
          [ .ifI64 (R "r_st") (R "is_struct")
              [ .ifI64 (R "ctor_cid") (R "cp_nz")
                  [ .ops
                      (stLoadSPArr (R "ctor_nh") OFF_P_VAL (R "c_pool") 200 ++
                       [ .callI64 (R "csi") "tlean_surf_lookup_sym" [R "st", R "ctor_nh"]
                       , .cmpi64 (R "csi_ok") .ult (R "csi") (R "nf")
                       , .selectI64 (R "safe_csi") (R "csi_ok") (R "csi") (R "c0")
                       ] ++
                       stLoadSPArr (R "p_cid") OFF_S_SYM_CID (R "safe_csi") 205 ++
                       [ .selectI64 (R "out_pcid") (R "csi_ok") (R "p_cid") (R "c0") ])
                  ]
                  (R "out_pcid")
                  []
                  (R "cls_ct")
              , .ops [ .cmpi64 (R "csi_ok") .ugt (R "ctor_cid") (R "c0") ]
              , .ifI64 (R "r_cs") (R "csi_ok")
                  [ .ops
                      (stLoadSPArr (R "ctor_ty0") OFF_C_TY (R "ctor_cid") 220 ++
                       stLoadSPArr (R "ctor_up") OFF_C_UPARAMS (R "ctor_cid") 230 ++
                       [ .constI64 (R "f64_su") 512
                       , .callI64 (R "ctor_ty") "tlean_k_e_subst_u" [R "st", R "ctor_ty0", R "ctor_up", R "hlvls", R "f64_su"]
                       , .callI64 (R "ctor_e0") "tlean_k_alloc_e" [R "st", R "c2", R "ctor_cid", R "hlvls", R "c0"]
                       , .callExtern (R "abuf") "calloc" [R "c64", R "c8"] [.i64, .i64] .ptr
                       ])
                  , .whileI64 "acw" [R "exw", R "c0"]
                      [R "scur", R "scnt"]
                      (stLoadSPArr (R "stg") OFF_E_TAG (R "scur") 240 ++
                       [ .cmpi64 (R "sap") .eq (R "stg") (R "c3")
                       , .cmpi64 (R "slt") .ult (R "scnt") (R "c64")
                       , .andi1 (R "sgo") (R "sap") (R "slt")
                       ])
                      (R "sgo")
                      [R "bsc", R "bsn"]
                      (stLoadSPArr (R "sfn") OFF_E_A (R "bsc") 250 ++
                       stLoadSPArr (R "sarg") OFF_E_B (R "bsc") 260 ++
                       [ .gepI64 (R "awp") (R "abuf") (R "bsn")
                       , .storeI64Ptr (R "sarg") (R "awp")
                       , .addi64 (R "bsn1") (R "bsn") (R "c1")
                       ])
                      [R "sfn", R "bsn1"]
                  , .ops [ .addi64 (R "nargs") (.proj "acw" 1) (R "c0") ]
                  , .whileI64 "apw" [R "c0", R "ctor_e0", R "ctor_ty"]
                      [R "pi", R "pe", R "pty"]
                      (stLoadSPArr (R "ptg") OFF_E_TAG (R "pty") 270 ++
                       [ .cmpi64 (R "plt_np") .ult (R "pi") (R "ind_np")
                       , .cmpi64 (R "plt_na") .ult (R "pi") (R "nargs")
                       , .cmpi64 (R "p_ispi") .eq (R "ptg") (R "c5")
                       , .andi1 (R "pg1") (R "plt_np") (R "plt_na")
                       , .andi1 (R "pgo") (R "pg1") (R "p_ispi")
                       ])
                      (R "pgo")
                      [R "bpi", R "bpe", R "bpty"]
                      ([ .subi64 (R "ridx0") (R "nargs") (R "c1")
                       , .subi64 (R "ridx") (R "ridx0") (R "bpi")
                       , .gepI64 (R "arp") (R "abuf") (R "ridx")
                       , .loadI64Ptr (R "parg") (R "arp")
                       , .callI64 (R "npe") "tlean_k_alloc_e" [R "st", R "c3", R "bpe", R "parg", R "c0"]
                       ] ++
                       stLoadSPArr (R "pcod") OFF_E_B (R "bpty") 280 ++
                       [ .callI64 (R "npty") "tlean_k_e_inst" [R "st", R "pcod", R "parg", R "c0", R "f512_ab"]
                       , .addi64 (R "bpi1") (R "bpi") (R "c1")
                       ])
                      [R "bpi1", R "npe", R "npty"]
                  , .ops [ .callVoidExtern "free" [R "abuf"] [.ptr] ]
                  , .whileStmts "flw" [R "c0", (.proj "apw" 1), (.proj "apw" 2)]
                      [R "fi", R "fe", R "fty"]
                      (stLoadSPArr (R "ftg") OFF_E_TAG (R "fty") 290 ++
                       [ .cmpi64 (R "f_ispi") .eq (R "ftg") (R "c5")
                       , .cmpi64 (R "f_lt") .ult (R "fi") (R "c64")
                       , .andi1 (R "fgo") (R "f_ispi") (R "f_lt")
                       ])
                      (R "fgo")
                      [R "bfi", R "bfe", R "bfty"]
                      [ .ops [ .cmpi64 (R "fi_gt0") .ugt (R "bfi") (R "c0") ]
                      , .ifI64 (R "r_cmf") (R "fi_gt0")
                          [ .ops [ .callI64 (R "ex_cmf") "tlean_surf_expect" [R "st", R "c46"] ] ]
                          (R "ex_cmf") [] (R "c1")
                      , .ops
                          (stLoadSPArr (R "fdom") OFF_E_A (R "bfty") 300 ++
                           stLoadSPArr (R "fcod") OFF_E_B (R "bfty") 310 ++
                           [ .callI64 (R "fval") "tlean_surf_parse_expr" [R "st", R "fdom", R "d1"]
                           , .callI64 (R "nfe") "tlean_k_alloc_e" [R "st", R "c3", R "bfe", R "fval", R "c0"]
                           , .callI64 (R "nfty") "tlean_k_e_inst" [R "st", R "fcod", R "fval", R "c0", R "f512_ab"]
                           , .addi64 (R "bfi1") (R "bfi") (R "c1")
                           ])
                      ]
                      [R "bfi1", R "nfe", R "nfty"]
                  , .ops [ .callI64 (R "ex_ras") "tlean_surf_expect" [R "st", R "c66"] ]
                  ]
                  (.proj "flw" 1)
                  [ .ops (stStoreSP S_ERR (R "c1") 320) ]
                  (R "c0")
              ]
              (R "r_cs")
              [ .ops (stStoreSP S_ERR (R "c1") 330) ]
              (R "c0")
          ]
          (R "r_st")
      ]
  }

/-- Replay a fully applied structure spine on an imported projection. -/
def lowerSurfProjectStructure : MLIRFunc :=
  { name := "tlean_surf_project_structure"
  , params := [(R "st", .ptr), (R "fn", .i64), (R "ty", .i64), (R "algH", .i64), (R "equivH", .i64), (R "arity", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops
          [ .constI64 (R "z") 0, .constI64 (R "o") 1, .constI64 (R "two") 2
          , .constI64 (R "app") 3
          , .constI64 (R "absent") 9999999
          , .callI64 (R "alg") "tlean_surf_lookup_sym" [R "st", R "algH"]
          , .callI64 (R "equiv") "tlean_surf_lookup_sym" [R "st", R "equivH"] ]
      , .whileI64 "spine" [R "ty", R "z"]
          [R "cur", R "n"]
          (stLoadSPArr (R "tag") OFF_E_TAG (R "cur") 10 ++
           [ .cmpi64 (R "isApp") .eq (R "tag") (R "app")
           , .cmpi64 (R "more") .ult (R "n") (R "arity")
           , .andi1 (R "go") (R "isApp") (R "more") ])
          (R "go") [R "node", R "pos"]
          (stLoadSPArr (R "head") OFF_E_A (R "node") 20 ++
           [ .addi64 (R "inc") (R "pos") (R "o") ])
          [R "head", R "inc"]
      , .ops
          (stLoadSPArr (R "ht") OFF_E_TAG (.proj "spine" 0) 30 ++
           stLoadSPArr (R "hc") OFF_E_A (.proj "spine" 0) 40 ++
           stLoadSPArr (R "levels") OFF_E_B (.proj "spine" 0) 50 ++
           [ .cmpi64 (R "complete") .eq (.proj "spine" 1) (R "arity")
           , .cmpi64 (R "constant") .eq (R "ht") (R "two")
           , .cmpi64 (R "a") .ult (R "alg") (R "absent")
           , .cmpi64 (R "b") .ult (R "equiv") (R "absent")
           , .selectI64 (R "safe") (R "a") (R "alg") (R "z") ] ++
           stLoadSPArr (R "algId") OFF_S_SYM_CID (R "safe") 60 ++
           [ .cmpi64 (R "same") .eq (R "hc") (R "algId")
           , .andi1 (R "matched") (R "same") (R "constant")
           , .andi1 (R "shape") (R "complete") (R "matched")
           , .andi1 (R "known") (R "a") (R "b")
           , .andi1 (R "ok") (R "known") (R "shape") ])
      , .ifI64 (R "result") (R "ok")
          [ .ops
              (stLoadSPArr (R "ec") OFF_S_SYM_CID (R "equiv") 70 ++
               [ .callI64 (R "proj") "tlean_k_alloc_e" [R "st", R "two", R "ec", R "levels", R "z"] ])
          , .whileI64 "args" [R "ty", R "arity", R "z"]
              [R "t", R "i", R "p"] [ .cmpi64 (R "run") .ugt (R "i") (R "z") ]
              (R "run") [R "nt", R "ni", R "np"]
              (stLoadSPArr (R "pre") OFF_E_A (R "nt") 90 ++
               stLoadSPArr (R "arg") OFF_E_B (R "nt") 100 ++
               [ .callI64 (R "pool") "tlean_k_pool_cons" [R "st", R "arg", R "np"]
               , .subi64 (R "dec") (R "ni") (R "o") ])
              [R "pre", R "dec", R "pool"]
          , .whileI64 "apply" [R "proj", R "z"]
              [R "term", R "j"] [ .cmpi64 (R "again") .ult (R "j") (R "arity") ]
              (R "again") [R "acc", R "ix"]
              [ .callI64 (R "item") "tlean_k_pool_nth" [R "st", (.proj "args" 2), R "ix"]
              , .callI64 (R "next") "tlean_k_alloc_e" [R "st", R "app", R "acc", R "item", R "z"]
              , .addi64 (R "advance") (R "ix") (R "o") ]
              [R "next", R "advance"]
          , .ops
              [ .callI64 (R "e") "tlean_k_alloc_e" [R "st", R "app", (.proj "apply" 0), R "fn", R "z"] ] ]
          (R "e") [] (R "z")
      ]
  }

/-- Recover a function through two imported projections. Check the intermediate
    structure by inference before applying its own projection. -/
def lowerSurfEquivFunction : MLIRFunc :=
  { name := "tlean_surf_equiv_function"
  , params := [(R "st", .ptr), (R "fn", .i64), (R "ty", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops
          [ .constI64 (R "z") 0, .constI64 (R "two") 2, .constI64 (R "four") 4
          , .constI64 (R "eight") 8, .constI64 (R "fuel") 128
          , .constI64 (R "h0") (surfHashBytes [65,108,103,69,113,117,105,118]) -- AlgEquiv
          , .constI64 (R "h1") (surfHashBytes [65,108,103,69,113,117,105,118,46,116,111,69,113,117,105,118]) -- AlgEquiv.toEquiv
          , .constI64 (R "h2") (surfHashBytes [69,113,117,105,118]) -- Equiv
          , .constI64 (R "h3") (surfHashBytes [69,113,117,105,118,46,116,111,70,117,110]) -- Equiv.toFun
          , .constI64 (R "h4") (surfHashBytes [77,111,110,111,105,100,72,111,109]) -- MonoidHom
          , .constI64 (R "h5") (surfHashBytes [77,111,110,111,105,100,72,111,109,46,116,111,77,117,108,72,111,109]) -- MonoidHom.toMulHom
          , .constI64 (R "h6") (surfHashBytes [77,117,108,72,111,109]) -- MulHom
          , .constI64 (R "h7") (surfHashBytes [77,117,108,72,111,109,46,116,111,70,117,110]) -- MulHom.toFun
          , .callI64 (R "eqv") "tlean_surf_project_structure" [R "st", R "fn", R "ty", R "h0", R "h1", R "eight"]
          , .cmpi64 (R "hasEq") .ugt (R "eqv") (R "z") ]
      , .ifI64 (R "mid") (R "hasEq")
          [] (R "eqv")
          [ .ops [ .callI64 (R "hom") "tlean_surf_project_structure" [R "st", R "fn", R "ty", R "h4", R "h5", R "four"] ] ]
          (R "hom")
      , .ops [ .cmpi64 (R "ready") .ugt (R "mid") (R "z") ]
      , .ifI64 (R "result") (R "ready")
          [ .ops
              [ .callI64 (R "midTy") "tlean_surf_infer_m" [R "st", R "mid", R "fuel"]
              , .selectI64 (R "struct") (R "hasEq") (R "h2") (R "h6")
              , .selectI64 (R "field") (R "hasEq") (R "h3") (R "h7")
              , .selectI64 (R "arity") (R "hasEq") (R "two") (R "four")
              , .callI64 (R "out") "tlean_surf_project_structure" [R "st", R "mid", R "midTy", R "struct", R "field", R "arity"] ] ]
          (R "out") [] (R "z")
      ]
  }

/-- `@tlean_surf_try_coe_fun(%st, %fn, %fn_ty) -> i64` (`0` if no `CoeFun` instance) -/
def lowerSurfTryCoeFun : MLIRFunc :=
  { name := "tlean_surf_try_coe_fun"
  , params := [(R "st", .ptr), (R "fn", .i64), (R "fn_ty", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c5") 5
           , .constI64 (R "f32") 32
           , .constI64 (R "nf") 9999999
           , .constI64 (R "h_cf") (surfHashBytes [67, 111, 101, 70, 117, 110])
           , .constI64 (R "h_cfc") (surfHashBytes [67, 111, 101, 70, 117, 110, 46, 99, 111, 101])
           , .callI64 (R "cf_si") "tlean_surf_lookup_sym" [R "st", R "h_cf"]
           , .callI64 (R "cfc_si") "tlean_surf_lookup_sym" [R "st", R "h_cfc"]
           , .cmpi64 (R "cf_ok") .ult (R "cf_si") (R "nf")
           , .cmpi64 (R "cfc_ok") .ult (R "cfc_si") (R "nf")
           , .andi1 (R "has_cf") (R "cf_ok") (R "cfc_ok")
           ])
      , .ifI64 (R "res") (R "has_cf")
          [ .ops
              (stLoadSP (R "sv_se") S_ERR 10 ++
               stLoadSP (R "sv_ke") K_ERR 15 ++
               stLoadSP (R "sv_mv") S_NMVAR 20 ++
               stLoadSPArr (R "cf_cid") OFF_S_SYM_CID (R "cf_si") 25 ++
               stLoadSPArr (R "cfc_cid") OFF_S_SYM_CID (R "cfc_si") 30 ++
               [ .callI64 (R "su1") "tlean_surf_sort_level" [R "st", R "fn_ty"]
               , .callI64 (R "p2") "tlean_k_pool_cons" [R "st", R "su1", R "c0"]
               , .callI64 (R "upool") "tlean_k_pool_cons" [R "st", R "su1", R "p2"]
               , .callI64 (R "srt_e") "tlean_k_alloc_e" [R "st", R "c1", R "su1", R "c0", R "c0"]
               , .callI64 (R "out_ty") "tlean_k_alloc_e" [R "st", R "c5", R "fn_ty", R "srt_e", R "c0"]
               , .callI64 (R "mv_g") "tlean_surf_mvar_alloc" [R "st", R "out_ty", R "c0"]
               , .callI64 (R "cf_e") "tlean_k_alloc_e" [R "st", R "c2", R "cf_cid", R "upool", R "c0"]
               , .callI64 (R "g1") "tlean_k_alloc_e" [R "st", R "c3", R "cf_e", R "fn_ty", R "c0"]
               , .callI64 (R "goal") "tlean_k_alloc_e" [R "st", R "c3", R "g1", R "mv_g", R "c0"]
               , .callI64 (R "inst") "tlean_surf_synth_inst" [R "st", R "goal", R "c0"]
               , .cmpi64 (R "i_ok") .ugt (R "inst") (R "c0")
               ])
          , .ifI64 (R "r_cf") (R "i_ok")
              [ .ops
                  [ .callI64 (R "gz") "tlean_surf_zonk" [R "st", R "mv_g", R "f32"]
                  , .callI64 (R "cfc_e") "tlean_k_alloc_e" [R "st", R "c2", R "cfc_cid", R "upool", R "c0"]
                  , .callI64 (R "a1") "tlean_k_alloc_e" [R "st", R "c3", R "cfc_e", R "fn_ty", R "c0"]
                  , .callI64 (R "a2") "tlean_k_alloc_e" [R "st", R "c3", R "a1", R "gz", R "c0"]
                  , .callI64 (R "a3") "tlean_k_alloc_e" [R "st", R "c3", R "a2", R "inst", R "c0"]
                  , .callI64 (R "a4") "tlean_k_alloc_e" [R "st", R "c3", R "a3", R "fn", R "c0"]
                  ]
              ]
              (R "a4")
              [ .ops
                  (stStoreSP S_ERR (R "sv_se") 50 ++
                   stStoreSP K_ERR (R "sv_ke") 55 ++
                   stStoreSP S_NMVAR (R "sv_mv") 60 ++
                   bumpZonkGen 2000 ++
                   [ .callI64 (R "asEquiv") "tlean_surf_equiv_function" [R "st", R "fn", R "fn_ty"] ])
              ]
              (R "asEquiv")
          ]
          (R "r_cf")
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_apply_implicit_const(%st, %cid, %nu, %a1, %a2, %n_exp) -> i64` -/
def lowerSurfApplyImplicitConst : MLIRFunc :=
  { name := "tlean_surf_apply_implicit_const"
  , params := [(R "st", .ptr), (R "cid", .i64), (R "nu", .i64), (R "a1", .i64), (R "a2", .i64), (R "n_exp", .i64)]
  , retTy := .i64, retVal := R "term"
  , ops := [ .constI64 (R "zero") 0
           , .callI64 (R "term") "tlean_surf_apply_at_level" [R "st", R "cid", R "nu", R "a1", R "a2", R "n_exp", R "zero", R "zero"] ]
  }

/-- Parse Gal(L/K) as AlgEquiv K L L. Both carrier levels come from the
    parsed types. The shared application routine checks the class arguments. -/
def lowerSurfGalois : MLIRFunc :=
  { name := "tlean_surf_galois"
  , params := [(R "st", .ptr), (R "name", .i64), (R "depth", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops
          [ .constI64 (R "zero") 0, .constI64 (R "one") 1
          , .constI64 (R "three") 3, .constI64 (R "absent") 9999999
          , .constI64 (R "open") 30, .constI64 (R "close") 31, .constI64 (R "slash") 69
          , .constI64 (R "gal") (surfHashBytes [71,97,108])
          , .constI64 (R "equiv") (surfHashBytes [65,108,103,69,113,117,105,118])
          , .callI64 (R "si") "tlean_surf_lookup_sym" [R "st", R "equiv"]
          , .cmpi64 (R "found") .ult (R "si") (R "absent")
          , .cmpi64 (R "syntax") .eq (R "name") (R "gal")
          , .andi1 (R "valid") (R "found") (R "syntax") ]
      , .ifI64 (R "result") (R "valid")
          [ .ops
              (stLoadSPArr (R "cid") OFF_S_SYM_CID (R "si") 10 ++
               stLoadSPArr (R "nu") OFF_S_SYM_NUNIV (R "si") 20 ++
               [ .callI64 (R "lp") "tlean_surf_expect" [R "st", R "open"]
               , .callI64 (R "ext") "tlean_surf_parse_app" [R "st", R "zero", R "depth"]
               , .callI64 (R "sep") "tlean_surf_expect" [R "st", R "slash"]
               , .callI64 (R "base") "tlean_surf_parse_expr" [R "st", R "zero", R "depth"]
               , .callI64 (R "rp") "tlean_surf_expect" [R "st", R "close"]
               , .callI64 (R "su") "tlean_surf_sort_level" [R "st", R "base"]
               , .callI64 (R "sv") "tlean_surf_sort_level" [R "st", R "ext"] ] ++
               stLoadSPArr (R "ut") OFF_U_TAG (R "su") 30 ++
               stLoadSPArr (R "vt") OFF_U_TAG (R "sv") 40 ++
               stLoadSPArr (R "u") OFF_U_A (R "su") 50 ++
               stLoadSPArr (R "v") OFF_U_A (R "sv") 60 ++
               [ .cmpi64 (R "uok") .eq (R "ut") (R "one")
               , .cmpi64 (R "vok") .eq (R "vt") (R "one")
               , .cmpi64 (R "arity") .eq (R "nu") (R "three")
               , .andi1 (R "levels") (R "uok") (R "vok")
               , .andi1 (R "ready") (R "levels") (R "arity") ])
          , .ifI64 (R "term") (R "ready")
              [ .ops [ .callI64 (R "aut") "tlean_surf_apply_at_level"
                         [R "st", R "cid", R "nu", R "base", R "ext", R "three", R "u", R "v"] ] ]
              (R "aut")
              [ .ops (stStoreSP S_ERR (R "one") 70) ] (R "zero") ]
          (R "term")
          [ .ops (stStoreSP S_ERR (R "one") 80) ] (R "zero")
      ]
  }

/-- Instantiate the first universe separately. Gal repeats the extension type
    for its second and third explicit arguments, with equal universe levels. -/
def lowerSurfApplyAtLevel : MLIRFunc :=
  { name := "tlean_surf_apply_at_level"
  , params := [(R "st", .ptr), (R "cid", .i64), (R "nu", .i64), (R "a1", .i64), (R "a2", .i64), (R "n_exp", .i64), (R "firstLevel", .i64), (R "level", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c5") 5
           , .constI64 (R "c64") 64
           , .constI64 (R "f32") 32
           , .constI64 (R "f512_ai") 512
           ] ++
           stLoadSP (R "mv_start") S_NMVAR 5 ++
           stLoadSPArr (R "binfo") OFF_S_SYM_BINFO (R "cid") 10 ++
           stLoadSPArr (R "nargs") OFF_S_SYM_NARGS (R "cid") 15 ++
           stLoadSPArr (R "cty0") OFF_C_TY (R "cid") 20 ++
           stLoadSPArr (R "cup") OFF_C_UPARAMS (R "cid") 25)
      , .whileI64 "upw" [R "nu", R "c0"]
          [R "ui", R "up"]
          [ .cmpi64 (R "ugt") .ugt (R "ui") (R "c0") ]
          (R "ugt")
          [R "bui", R "bup"]
          [ .subi64 (R "bui1") (R "bui") (R "c1")
          , .cmpi64 (R "isFirst") .eq (R "bui1") (R "c0")
          , .selectI64 (R "atLevel") (R "isFirst") (R "firstLevel") (R "level")
          , .callI64 (R "nup") "tlean_k_pool_cons" [R "st", R "atLevel", R "bup"]
          ]
          [R "bui1", R "nup"]
      , .ops
          [ .callI64 (R "e0") "tlean_k_alloc_e" [R "st", R "c2", R "cid", (.proj "upw" 1), R "c0"]
          , .constI64 (R "f64_su") 512
          , .callI64 (R "ty0") "tlean_k_e_subst_u" [R "st", R "cty0", R "cup", (.proj "upw" 1), R "f64_su"]
          ]
      , .whileStmts "aiw" [R "c0", R "c0", R "e0", R "ty0", R "c1"]
          [R "i", R "ei", R "cur", R "cty", R "go"]
          [ .cmpi64 (R "g1") .eq (R "go") (R "c1")
          , .cmpi64 (R "i64") .ult (R "i") (R "c64")
          , .andi1 (R "ago") (R "g1") (R "i64")
          ]
          (R "ago")
          [R "bi", R "bei", R "bcur", R "bcty", R "bgo"]
          [ .ops
              ([ .callI64 (R "ctyw") "tlean_k_whnf" [R "st", R "bcty", R "f32"] ] ++
               stLoadSPArr (R "tg") OFF_E_TAG (R "ctyw") 30 ++
               stLoadSPArr (R "dom") OFF_E_A (R "ctyw") 35 ++
               stLoadSPArr (R "cod") OFF_E_B (R "ctyw") 40 ++
               [ .cmpi64 (R "is_pi") .eq (R "tg") (R "c5")
               , .cmpi64 (R "in_n") .ult (R "bi") (R "nargs")
               , .shli64 (R "sh") (R "bi") (R "c1")
               , .shrui64 (R "shv") (R "binfo") (R "sh")
               , .andi64 (R "raw_bi") (R "shv") (R "c3")
               , .cmpi64 (R "bi_nz") .ugt (R "raw_bi") (R "c0")
               , .andi1 (R "do_mv") (R "in_n") (R "bi_nz")
               , .cmpi64 (R "ei_lt") .ult (R "bei") (R "n_exp")
               , .andi1 (R "st_mv") (R "is_pi") (R "do_mv")
               ])
          , .ifI64 (R "r_step") (R "st_mv")
              [ .ops
                  ([ .cmpi64 (R "is_in") .eq (R "raw_bi") (R "c2")
                   , .selectI64 (R "in_fl") (R "is_in") (R "c1") (R "c0")
                   , .callI64 (R "mv") "tlean_surf_mvar_alloc" [R "st", R "dom", R "in_fl"]
                   , .callI64 (R "ncur_m") "tlean_k_alloc_e" [R "st", R "c3", R "bcur", R "mv", R "c0"]
                   , .callI64 (R "nty_m") "tlean_k_e_inst" [R "st", R "cod", R "mv", R "c0", R "f512_ai"]
                   ] ++
                   stStoreSPArr OFF_S_IAP_SCRATCH (R "c0") (R "nty_m") 50)
              ]
              (R "ncur_m")
              [ .ops [ .andi1 (R "st_ex") (R "is_pi") (R "ei_lt") ]
              , .ifI64 (R "r_ex") (R "st_ex")
                  [ .ops
                      [ .cmpi64 (R "is_e0") .eq (R "bei") (R "c0")
                      , .selectI64 (R "arg") (R "is_e0") (R "a1") (R "a2")
                      , .callI64 (R "aty") "tlean_surf_infer_m" [R "st", R "arg", R "f32"]
                      , .callI64 (R "uok") "tlean_surf_unify" [R "st", R "aty", R "dom", R "f32"]
                      , .cmpi64 (R "ubad") .eq (R "uok") (R "c0")
                      ]
                  , .ifI64 (R "r_ub") (R "ubad")
                      [ .ops (stStoreSP S_ERR (R "c1") 45) ]
                      (R "c0") [] (R "c0")
                  , .ops
                      ([ .callI64 (R "ncur_e") "tlean_k_alloc_e" [R "st", R "c3", R "bcur", R "arg", R "c0"]
                       , .callI64 (R "nty_e") "tlean_k_e_inst" [R "st", R "cod", R "arg", R "c0", R "f512_ai"]
                       ] ++
                       stStoreSPArr OFF_S_IAP_SCRATCH (R "c0") (R "nty_e") 55)
                  ]
                  (R "ncur_e")
                  [ .ops (stStoreSPArr OFF_S_IAP_SCRATCH (R "c0") (R "bcty") 60) ]
                  (R "bcur")
              ]
              (R "r_ex")
          , .ops
              (stLoadSPArr (R "nnty_out") OFF_S_IAP_SCRATCH (R "c0") 65 ++
               [ .addi64 (R "bi1") (R "bi") (R "c1")
               , .addi64 (R "bei1") (R "bei") (R "c1")
               , .selectI64 (R "nbei") (R "st_mv") (R "bei") (R "bei1")
               , .andi1 (R "keep_e") (R "is_pi") (R "ei_lt")
               , .ori1 (R "keep_g") (R "st_mv") (R "keep_e")
               , .selectI64 (R "ngo") (R "keep_g") (R "c1") (R "c0")
               ])
          ]
          [R "bi1", R "nbei", R "r_step", R "nnty_out", R "ngo"]
      , .ops
          [ .callI64 (R "ri") "tlean_surf_resolve_insts_from" [R "st", R "mv_start", R "c2"]
          , .callI64 (R "res") "tlean_surf_zonk" [R "st", (.proj "aiw" 2), R "f32"]
          ]
      ]
  }

/-- `@tlean_surf_parse_floor(%st, %exp, %depth) -> i64` (`⌊e⌋₊` -> `Nat.floor e`, `⌊e⌋` -> `Int.floor e`) -/
def lowerSurfParseFloor : MLIRFunc :=
  { name := "tlean_surf_parse_floor"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c86") 86
          , .constI64 (R "c87") 87
          , .constI64 (R "nf") 9999999
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "bm") "tlean_surf_bump" [R "st"]
          , .callI64 (R "arg") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
          , .callI64 (R "ex_rf") "tlean_surf_expect" [R "st", R "c86"]
          , .callI64 (R "k_sub") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_subp") .eq (R "k_sub") (R "c87")
          ]
      , .ifI64 (R "r_sp") (R "is_subp")
          [ .ops [ .callI64 (R "bm_sp") "tlean_surf_bump" [R "st"] ] ]
          (R "c1") [] (R "c0")
      , .ops
          [ .constI64 (R "h_nf") (surfHashBytes [78, 97, 116, 46, 102, 108, 111, 111, 114])
          , .constI64 (R "h_if") (surfHashBytes [73, 110, 116, 46, 102, 108, 111, 111, 114])
          , .selectI64 (R "fh") (R "is_subp") (R "h_nf") (R "h_if")
          , .callI64 (R "si") "tlean_surf_lookup_sym" [R "st", R "fh"]
          , .cmpi64 (R "ok") .ult (R "si") (R "nf")
          ]
      , .ifI64 (R "res") (R "ok")
          [ .ops
              (stLoadSPArr (R "cid") OFF_S_SYM_CID (R "si") 10 ++
               stLoadSPArr (R "nu") OFF_S_SYM_NUNIV (R "si") 20 ++
               [ .callI64 (R "fe") "tlean_surf_apply_implicit_const" [R "st", R "cid", R "nu", R "arg", R "c0", R "c1"] ])
          ]
          (R "fe")
          [ .ops (stStoreSP S_ERR (R "c1") 30) ]
          (R "c0")
      ]
  }

/-- `@tlean_surf_parse_sum(%st, %exp, %depth) -> i64` (`∑ x ∈ s, body` or `∑ x, body` -> `Finset.sum s (fun x => body)`) -/
def lowerSurfParseSum : MLIRFunc :=
  { name := "tlean_surf_parse_sum"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c46") 46
           , .constI64 (R "c84") 84
           , .constI64 (R "f32") 32
           , .constI64 (R "nf") 9999999
           , .addi64 (R "d1") (R "depth") (R "c1")
           , .callI64 (R "bm") "tlean_surf_bump" [R "st"]
           , .callI64 (R "id_h") "tlean_surf_peek_val_at" [R "st", R "c0"]
           , .callI64 (R "ex_id") "tlean_surf_expect" [R "st", R "c1"]
           ] ++
           stLoadSP (R "mv_s") S_NMVAR 5 ++
           [ .callI64 (R "k_after") "tlean_surf_peek_kind_at" [R "st", R "c0"]
           , .cmpi64 (R "has_mem") .eq (R "k_after") (R "c84")
           ])
      , .ifI64 (R "s_e") (R "has_mem")
          [ .ops
              [ .callI64 (R "bm_mem") "tlean_surf_bump" [R "st"]
              , .callI64 (R "s_e1") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
              , .callI64 (R "ex_cm1") "tlean_surf_expect" [R "st", R "c46"]
              , .callI64 (R "ri_s") "tlean_surf_resolve_insts_from" [R "st", R "mv_s", R "c1"]
              , .callI64 (R "s_ez1") "tlean_surf_zonk" [R "st", R "s_e1", R "f32"]
              ]
          ]
          (R "s_ez1")
          [ .ops
              [ .callI64 (R "ex_cm0") "tlean_surf_expect" [R "st", R "c46"]
              , .constI64 (R "h_univ") (surfHashBytes [70, 105, 110, 115, 101, 116, 46, 117, 110, 105, 118])
              , .constI64 (R "h_ft") (surfHashBytes [70, 105, 110, 116, 121, 112, 101])
              , .callI64 (R "usi") "tlean_surf_lookup_sym" [R "st", R "h_univ"]
              , .callI64 (R "ftsi") "tlean_surf_lookup_sym" [R "st", R "h_ft"]
              , .cmpi64 (R "uok0") .ult (R "usi") (R "nf")
              , .cmpi64 (R "ftok") .ult (R "ftsi") (R "nf")
              , .andi1 (R "uok") (R "uok0") (R "ftok")
              ]
          , .ifI64 (R "s_eu") (R "uok")
              [ .ops
                  (stLoadSPArr (R "ucid") OFF_S_SYM_CID (R "usi") 70 ++
                   stLoadSPArr (R "ftcid") OFF_S_SYM_CID (R "ftsi") 80 ++
                   [ .callI64 (R "u1_u") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
                   , .callI64 (R "t0_u") "tlean_k_alloc_e" [R "st", R "c1", R "u1_u", R "c0", R "c0"]
                   , .callI64 (R "mv_a") "tlean_surf_mvar_alloc" [R "st", R "t0_u", R "c0"]
                   , .callI64 (R "up0_u") "tlean_k_pool_cons" [R "st", R "c0", R "c0"]
                   , .callI64 (R "ft_cls") "tlean_k_alloc_e" [R "st", R "c2", R "ftcid", R "up0_u", R "c0"]
                   , .callI64 (R "ft_goal") "tlean_k_alloc_e" [R "st", R "c3", R "ft_cls", R "mv_a", R "c0"]
                   , .callI64 (R "mv_ft") "tlean_surf_mvar_alloc" [R "st", R "ft_goal", R "c1"]
                   , .callI64 (R "univ_c") "tlean_k_alloc_e" [R "st", R "c2", R "ucid", R "up0_u", R "c0"]
                   , .callI64 (R "univ_1") "tlean_k_alloc_e" [R "st", R "c3", R "univ_c", R "mv_a", R "c0"]
                   , .callI64 (R "ue") "tlean_k_alloc_e" [R "st", R "c3", R "univ_1", R "mv_ft", R "c0"]
                   ])
              ]
              (R "ue")
              [ .ops (stStoreSP S_ERR (R "c1") 90) ]
              (R "c0")
          ]
          (R "s_eu")
      , .ops
          [ .callI64 (R "s_tyr") "tlean_surf_infer_m" [R "st", R "s_e", R "f32"]
          , .callI64 (R "s_tyw") "tlean_k_whnf" [R "st", R "s_tyr", R "f32"]
          ]
      , .ops
          (stLoadSPArr (R "stg") OFF_E_TAG (R "s_tyw") 10 ++
           stLoadSPArr (R "sarg") OFF_E_B (R "s_tyw") 20 ++
           [ .cmpi64 (R "s_ap") .eq (R "stg") (R "c3") ])
      , .ifI64 (R "elem_ty") (R "s_ap")
          []
          (R "sarg")
          [ .ops
              [ .callI64 (R "u1") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
              , .callI64 (R "t0") "tlean_k_alloc_e" [R "st", R "c1", R "u1", R "c0", R "c0"]
              , .callI64 (R "mv_el") "tlean_surf_mvar_alloc" [R "st", R "t0", R "c0"]
              ]
          ]
          (R "mv_el")
      , .ops
          (stLoadSP (R "sv_nloc") S_NLOC 30 ++
           stLoadSP (R "mv_b") S_NMVAR 35 ++
           [ .callI64 (R "pl") "tlean_surf_push_loc" [R "st", R "id_h", R "elem_ty"]
           , .callI64 (R "body") "tlean_surf_parse_add" [R "st", R "exp", R "d1"]
           , .callI64 (R "ri_b") "tlean_surf_resolve_insts_from" [R "st", R "mv_b", R "c0"]
           , .callI64 (R "bodyz") "tlean_surf_zonk" [R "st", R "body", R "f32"]
           , .callI64 (R "pp") "tlean_surf_pop_locs" [R "st", R "sv_nloc"]
           , .callI64 (R "ri_s2") "tlean_surf_resolve_insts_from" [R "st", R "mv_s", R "c0"]
           , .callI64 (R "elem_tyz") "tlean_surf_zonk" [R "st", R "elem_ty", R "f32"]
           , .callI64 (R "s_ez") "tlean_surf_zonk" [R "st", R "s_e", R "f32"]
           , .callI64 (R "lam") "tlean_k_alloc_e" [R "st", R "c4", R "elem_tyz", R "bodyz", R "c0"]
           , .constI64 (R "h_fsum") (surfHashBytes [70, 105, 110, 115, 101, 116, 46, 115, 117, 109])
           , .callI64 (R "si") "tlean_surf_lookup_sym" [R "st", R "h_fsum"]
           , .cmpi64 (R "ok") .ult (R "si") (R "nf")
           ])
      , .ifI64 (R "res") (R "ok")
          [ .ops
              (stLoadSPArr (R "cid") OFF_S_SYM_CID (R "si") 40 ++
               stLoadSPArr (R "nu") OFF_S_SYM_NUNIV (R "si") 50 ++
               [ .callI64 (R "se") "tlean_surf_apply_implicit_const" [R "st", R "cid", R "nu", R "s_ez", R "lam", R "c2"] ])
          ]
          (R "se")
          [ .ops (stStoreSP S_ERR (R "c1") 60) ]
          (R "c0")
      ]
  }

/-- `@tlean_surf_parse_integral(%st, %exp, %depth) -> i64`: parses `∫ x in a..b, body` or `∫ x in S, body`. -/
def lowerSurfParseIntegral : MLIRFunc :=
  { name := "tlean_surf_parse_integral"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "c46") 46
           , .constI64 (R "c76") 76
           , .constI64 (R "c89") 89
           , .constI64 (R "f32") 32
           , .constI64 (R "f128") 128
           , .constI64 (R "nf") 9999999
           , .addi64 (R "d1") (R "depth") (R "c1")
           , .callI64 (R "bm") "tlean_surf_bump" [R "st"]
           , .callI64 (R "var_h") "tlean_surf_peek_val_at" [R "st", R "c0"]
           , .callI64 (R "ex_id") "tlean_surf_expect" [R "st", R "c1"]
           , .callI64 (R "ex_in") "tlean_surf_expect" [R "st", R "c76"]
           ] ++
           stLoadSP (R "mv_int") S_NMVAR 5 ++
           stLoadSP (R "sv_nloc") S_NLOC 10 ++
           [ .callI64 (R "a_e") "tlean_surf_parse_app" [R "st", R "c0", R "d1"]
           , .callI64 (R "k_sep") "tlean_surf_peek_kind_at" [R "st", R "c0"]
           , .cmpi64 (R "is_ii") .eq (R "k_sep") (R "c89")
           , .constI64 (R "h_ms") (surfHashBytes [77, 101, 97, 115, 117, 114, 101, 84, 104, 101, 111, 114, 121, 46, 77, 101, 97, 115, 117, 114, 101, 83, 112, 97, 99, 101])
           , .constI64 (R "h_msv") (surfHashBytes [77, 101, 97, 115, 117, 114, 101, 84, 104, 101, 111, 114, 121, 46, 77, 101, 97, 115, 117, 114, 101, 83, 112, 97, 99, 101, 46, 118, 111, 108, 117, 109, 101])
           , .callI64 (R "ms_si") "tlean_surf_lookup_sym" [R "st", R "h_ms"]
           , .callI64 (R "msv_si") "tlean_surf_lookup_sym" [R "st", R "h_msv"]
           , .cmpi64 (R "ms_ok") .ult (R "ms_si") (R "nf")
           , .cmpi64 (R "msv_ok") .ult (R "msv_si") (R "nf")
           , .andi1 (R "has_ms") (R "ms_ok") (R "msv_ok")
           ])
      , .ifI64 (R "res") (R "is_ii")
          [ .ops
              [ .callI64 (R "bm_dd") "tlean_surf_bump" [R "st"]
              , .callI64 (R "ri_a") "tlean_surf_resolve_insts_from" [R "st", R "mv_int", R "c0"]
              , .callI64 (R "a_ez") "tlean_surf_zonk" [R "st", R "a_e", R "f32"]
              , .callI64 (R "a_ty0") "tlean_surf_infer_m" [R "st", R "a_ez", R "f32"]
              , .callI64 (R "a_ty") "tlean_surf_zonk" [R "st", R "a_ty0", R "f32"]
              , .callI64 (R "b_e") "tlean_surf_parse_add" [R "st", R "a_ty", R "d1"]
              , .callI64 (R "ex_cm1") "tlean_surf_expect" [R "st", R "c46"]
              , .callI64 (R "ri_b") "tlean_surf_resolve_insts_from" [R "st", R "mv_int", R "c0"]
              , .callI64 (R "b_ez") "tlean_surf_zonk" [R "st", R "b_e", R "f32"]
              ]
          , .ops
              (stLoadSP (R "mv_ib") S_NMVAR 20 ++
               [ .callI64 (R "pl_i") "tlean_surf_push_loc" [R "st", R "var_h", R "a_ty"]
               , .callI64 (R "body_i") "tlean_surf_parse_add" [R "st", R "exp", R "d1"]
               , .callI64 (R "ri_ib") "tlean_surf_resolve_insts_from" [R "st", R "mv_ib", R "c0"]
               , .callI64 (R "body_iz") "tlean_surf_zonk" [R "st", R "body_i", R "f32"]
               , .callI64 (R "pp_i") "tlean_surf_pop_locs" [R "st", R "sv_nloc"]
               , .callI64 (R "lam_i") "tlean_k_alloc_e" [R "st", R "c4", R "a_ty", R "body_iz", R "c0"]
               , .constI64 (R "h_ii") (surfHashBytes [105, 110, 116, 101, 114, 118, 97, 108, 73, 110, 116, 101, 103, 114, 97, 108])
               , .callI64 (R "ii_si") "tlean_surf_lookup_sym" [R "st", R "h_ii"]
               , .cmpi64 (R "ii_ok") .ult (R "ii_si") (R "nf")
               , .andi1 (R "go_ii") (R "ii_ok") (R "has_ms")
               ])
          , .ifI64 (R "r_ii") (R "go_ii")
              [ .ops
                  (stLoadSPArr (R "ms_cid") OFF_S_SYM_CID (R "ms_si") 30 ++
                   stLoadSPArr (R "msv_cid") OFF_S_SYM_CID (R "msv_si") 40 ++
                   stLoadSPArr (R "ii_cid") OFF_S_SYM_CID (R "ii_si") 50 ++
                   stLoadSPArr (R "ii_nu") OFF_S_SYM_NUNIV (R "ii_si") 60 ++
                   [ .callI64 (R "su_i") "tlean_surf_sort_level" [R "st", R "a_ty"] ] ++
                   stLoadSPArr (R "sut_i") OFF_U_TAG (R "su_i") 70 ++
                   stLoadSPArr (R "sua_i") OFF_U_A (R "su_i") 80 ++
                   [ .cmpi64 (R "su1_i") .eq (R "sut_i") (R "c1")
                   , .selectI64 (R "u_i") (R "su1_i") (R "sua_i") (R "c0")
                   , .callI64 (R "up_i") "tlean_k_pool_cons" [R "st", R "u_i", R "c0"]
                   , .callI64 (R "ms_cls") "tlean_k_alloc_e" [R "st", R "c2", R "ms_cid", R "up_i", R "c0"]
                   , .callI64 (R "ms_goal") "tlean_k_alloc_e" [R "st", R "c3", R "ms_cls", R "a_ty", R "c0"]
                   , .callI64 (R "ms_inst") "tlean_surf_synth_inst" [R "st", R "ms_goal", R "c0"]
                   , .callI64 (R "vol_fn") "tlean_k_alloc_e" [R "st", R "c2", R "msv_cid", R "up_i", R "c0"]
                   , .callI64 (R "vol_1") "tlean_k_alloc_e" [R "st", R "c3", R "vol_fn", R "a_ty", R "c0"]
                   , .callI64 (R "vol_i") "tlean_k_alloc_e" [R "st", R "c3", R "vol_1", R "ms_inst", R "c0"]
                   , .callI64 (R "ii0") "tlean_surf_apply_implicit_const" [R "st", R "ii_cid", R "ii_nu", R "lam_i", R "a_ez", R "c2"]
                   , .callI64 (R "ii1") "tlean_k_alloc_e" [R "st", R "c3", R "ii0", R "b_ez", R "c0"]
                   , .callI64 (R "ii2") "tlean_k_alloc_e" [R "st", R "c3", R "ii1", R "vol_i", R "c0"]
                   , .callI64 (R "ri_ii") "tlean_surf_resolve_insts_from" [R "st", R "mv_int", R "c0"]
                   , .callI64 (R "ii_res") "tlean_surf_zonk" [R "st", R "ii2", R "f128"]
                   ])
              ]
              (R "ii_res")
              [ .ops (stStoreSP S_ERR (R "c1") 90) ]
              (R "c0")
          ]
          (R "r_ii")
          [ .ops
              ([ .callI64 (R "ex_cm2") "tlean_surf_expect" [R "st", R "c46"]
               , .callI64 (R "ri_s") "tlean_surf_resolve_insts_from" [R "st", R "mv_int", R "c0"]
               , .callI64 (R "s_ez") "tlean_surf_zonk" [R "st", R "a_e", R "f32"]
               , .callI64 (R "s_tyr") "tlean_surf_infer_m" [R "st", R "s_ez", R "f32"]
               , .callI64 (R "s_tyz") "tlean_surf_zonk" [R "st", R "s_tyr", R "f32"]
               , .callI64 (R "s_tyw") "tlean_k_whnf" [R "st", R "s_tyz", R "f32"]
               ] ++
               stLoadSPArr (R "stg") OFF_E_TAG (R "s_tyw") 100 ++
               stLoadSPArr (R "sa") OFF_E_A (R "s_tyw") 110 ++
               stLoadSPArr (R "sb") OFF_E_B (R "s_tyw") 120 ++
               [ .cmpi64 (R "s_ap") .eq (R "stg") (R "c3")
               , .cmpi64 (R "s_pi") .eq (R "stg") (R "c5")
               ])
          , .ifI64 (R "elem_ty") (R "s_ap")
              []
              (R "sb")
              [ .ifI64 (R "r_spi") (R "s_pi")
                  []
                  (R "sa")
                  [ .ops
                      [ .callI64 (R "u1") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
                      , .callI64 (R "t0") "tlean_k_alloc_e" [R "st", R "c1", R "u1", R "c0", R "c0"]
                      , .callI64 (R "mv_el") "tlean_surf_mvar_alloc" [R "st", R "t0", R "c0"]
                      ]
                  ]
                  (R "mv_el")
              ]
              (R "r_spi")
          , .ops
              (stLoadSP (R "mv_sb") S_NMVAR 130 ++
               [ .callI64 (R "pl_s") "tlean_surf_push_loc" [R "st", R "var_h", R "elem_ty"]
               , .callI64 (R "body_s") "tlean_surf_parse_add" [R "st", R "exp", R "d1"]
               , .callI64 (R "ri_sb") "tlean_surf_resolve_insts_from" [R "st", R "mv_sb", R "c0"]
               , .callI64 (R "body_sz") "tlean_surf_zonk" [R "st", R "body_s", R "f32"]
               , .callI64 (R "pp_s") "tlean_surf_pop_locs" [R "st", R "sv_nloc"]
               , .callI64 (R "elem_tyz") "tlean_surf_zonk" [R "st", R "elem_ty", R "f32"]
               , .callI64 (R "lam_s") "tlean_k_alloc_e" [R "st", R "c4", R "elem_tyz", R "body_sz", R "c0"]
               , .constI64 (R "h_rstr") (surfHashBytes [77, 101, 97, 115, 117, 114, 101, 84, 104, 101, 111, 114, 121, 46, 77, 101, 97, 115, 117, 114, 101, 46, 114, 101, 115, 116, 114, 105, 99, 116])
               , .constI64 (R "h_intg") (surfHashBytes [77, 101, 97, 115, 117, 114, 101, 84, 104, 101, 111, 114, 121, 46, 105, 110, 116, 101, 103, 114, 97, 108])
               , .callI64 (R "rstr_si") "tlean_surf_lookup_sym" [R "st", R "h_rstr"]
               , .callI64 (R "intg_si") "tlean_surf_lookup_sym" [R "st", R "h_intg"]
               , .cmpi64 (R "rstr_ok") .ult (R "rstr_si") (R "nf")
               , .cmpi64 (R "intg_ok") .ult (R "intg_si") (R "nf")
               , .andi1 (R "ri_ok") (R "rstr_ok") (R "intg_ok")
               , .andi1 (R "go_si") (R "ri_ok") (R "has_ms")
               ])
          , .ifI64 (R "r_si") (R "go_si")
              [ .ops
                  (stLoadSPArr (R "ms_cid_s") OFF_S_SYM_CID (R "ms_si") 140 ++
                   stLoadSPArr (R "msv_cid_s") OFF_S_SYM_CID (R "msv_si") 150 ++
                   stLoadSPArr (R "rstr_cid") OFF_S_SYM_CID (R "rstr_si") 160 ++
                   stLoadSPArr (R "rstr_nu") OFF_S_SYM_NUNIV (R "rstr_si") 170 ++
                   stLoadSPArr (R "intg_cid") OFF_S_SYM_CID (R "intg_si") 180 ++
                   stLoadSPArr (R "intg_nu") OFF_S_SYM_NUNIV (R "intg_si") 190 ++
                   [ .callI64 (R "su_s") "tlean_surf_sort_level" [R "st", R "elem_tyz"] ] ++
                   stLoadSPArr (R "sut_s") OFF_U_TAG (R "su_s") 200 ++
                   stLoadSPArr (R "sua_s") OFF_U_A (R "su_s") 210 ++
                   [ .cmpi64 (R "su1_s") .eq (R "sut_s") (R "c1")
                   , .selectI64 (R "u_s") (R "su1_s") (R "sua_s") (R "c0")
                   , .callI64 (R "up_s") "tlean_k_pool_cons" [R "st", R "u_s", R "c0"]
                   , .callI64 (R "ms_cls_s") "tlean_k_alloc_e" [R "st", R "c2", R "ms_cid_s", R "up_s", R "c0"]
                   , .callI64 (R "ms_goal_s") "tlean_k_alloc_e" [R "st", R "c3", R "ms_cls_s", R "elem_tyz", R "c0"]
                   , .callI64 (R "ms_inst_s") "tlean_surf_synth_inst" [R "st", R "ms_goal_s", R "c0"]
                   , .callI64 (R "vol_fn_s") "tlean_k_alloc_e" [R "st", R "c2", R "msv_cid_s", R "up_s", R "c0"]
                   , .callI64 (R "vol_1_s") "tlean_k_alloc_e" [R "st", R "c3", R "vol_fn_s", R "elem_tyz", R "c0"]
                   , .callI64 (R "vol_s") "tlean_k_alloc_e" [R "st", R "c3", R "vol_1_s", R "ms_inst_s", R "c0"]
                   , .callI64 (R "rmu") "tlean_surf_apply_implicit_const" [R "st", R "rstr_cid", R "rstr_nu", R "vol_s", R "s_ez", R "c2"]
                   , .callI64 (R "ires") "tlean_surf_apply_implicit_const" [R "st", R "intg_cid", R "intg_nu", R "rmu", R "lam_s", R "c2"]
                   , .callI64 (R "ri_si") "tlean_surf_resolve_insts_from" [R "st", R "mv_int", R "c0"]
                   , .callI64 (R "si_res") "tlean_surf_zonk" [R "st", R "ires", R "f128"]
                   ])
              ]
              (R "si_res")
              [ .ops (stStoreSP S_ERR (R "c1") 220) ]
              (R "c0")
          ]
          (R "r_si")
      ]
  }

/-- Single binders for ExistsUnique and unconditional tsum. Both require the
    corresponding declaration in the imported environment. -/
def lowerSurfSingleBinder : MLIRFunc :=
  { name := "tlean_surf_single_binder"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64), (R "kind", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "z") 0, .constI64 (R "one") 1, .constI64 (R "two") 2
           , .constI64 (R "lamTag") 4, .constI64 (R "colon") 37, .constI64 (R "comma") 46
           , .constI64 (R "fuel") 64, .constI64 (R "uniqueKind") 94, .constI64 (R "nf") 9999999
           , .constI64 (R "uniqueHash") (surfHashBytes [69, 120, 105, 115, 116, 115, 85, 110, 105, 113, 117, 101])
           , .constI64 (R "sumHash") (surfHashBytes [116, 115, 117, 109])
           , .constI64 (R "filterHash") (surfHashBytes [83, 117, 109, 109, 97, 116, 105, 111, 110, 70, 105, 108, 116, 101, 114, 46, 117, 110, 99, 111, 110, 100, 105, 116, 105, 111, 110, 97, 108])
           , .cmpi64 (R "unique") .eq (R "kind") (R "uniqueKind")
           , .selectI64 (R "hash") (R "unique") (R "uniqueHash") (R "sumHash")
           , .callI64 (R "si") "tlean_surf_lookup_sym" [R "st", R "hash"]
           , .callI64 (R "fi") "tlean_surf_lookup_sym" [R "st", R "filterHash"]
           , .cmpi64 (R "found") .ult (R "si") (R "nf")
           , .cmpi64 (R "hasFilter") .ult (R "fi") (R "nf")
           , .ori1 (R "ready") (R "unique") (R "hasFilter")
           , .andi1 (R "ok") (R "found") (R "ready")
           ] ++ stLoadSP (R "locals") S_NLOC 10)
      , .ifI64 (R "res") (R "ok")
          [ .ops
              [ .callI64 (R "skip") "tlean_surf_bump" [R "st"]
              , .callI64 (R "id") "tlean_surf_peek_val_at" [R "st", R "z"]
              , .callI64 (R "nameOK") "tlean_surf_expect" [R "st", R "one"]
              , .callI64 (R "next") "tlean_surf_peek_kind_at" [R "st", R "z"]
              , .cmpi64 (R "typed") .eq (R "next") (R "colon")
              ]
          , .ifI64 (R "dom") (R "typed")
              [ .ops [ .callI64 (R "skipColon") "tlean_surf_bump" [R "st"]
                     , .callI64 (R "ty") "tlean_surf_parse_expr" [R "st", R "z", R "depth"] ] ]
              (R "ty")
              [ .ops [ .callI64 (R "u") "tlean_k_alloc_u" [R "st", R "one", R "z", R "z"]
                     , .callI64 (R "type") "tlean_k_alloc_e" [R "st", R "one", R "u", R "z", R "z"]
                     , .callI64 (R "mv") "tlean_surf_mvar_alloc" [R "st", R "type", R "z"] ] ]
              (R "mv")
          , .ops
              [ .callI64 (R "sep") "tlean_surf_expect" [R "st", R "comma"]
              , .callI64 (R "push") "tlean_surf_push_loc" [R "st", R "id", R "dom"]
              ]
          , .ifI64 (R "body") (R "unique")
              [ .ops [ .callI64 (R "prop") "tlean_k_alloc_e" [R "st", R "one", R "z", R "z", R "z"]
                     , .callI64 (R "pred") "tlean_surf_parse_expr" [R "st", R "prop", R "depth"] ] ]
              (R "pred")
              [ .ops [ .callI64 (R "lift") "tlean_k_e_lift" [R "st", R "exp", R "z", R "one", R "fuel"]
                     , .callI64 (R "term") "tlean_surf_parse_product" [R "st", R "lift", R "depth"] ] ]
              (R "term")
          , .ops
              ([ .callI64 (R "bodyZ") "tlean_surf_zonk" [R "st", R "body", R "fuel"]
               , .callI64 (R "pop") "tlean_surf_pop_locs" [R "st", R "locals"]
               , .callI64 (R "domZ") "tlean_surf_zonk" [R "st", R "dom", R "fuel"]
               , .callI64 (R "lam") "tlean_k_alloc_e" [R "st", R "lamTag", R "domZ", R "bodyZ", R "z"]
               ] ++ stLoadSPArr (R "cid") OFF_S_SYM_CID (R "si") 20 ++
               stLoadSPArr (R "nu") OFF_S_SYM_NUNIV (R "si") 30)
          , .ifI64 (R "out") (R "unique")
              [ .ops
                  [ .constI64 (R "app") 3
                  , .callI64 (R "level") "tlean_surf_sort_level" [R "st", R "domZ"]
                  , .callI64 (R "levels") "tlean_k_pool_cons" [R "st", R "level", R "z"]
                  , .callI64 (R "head") "tlean_k_alloc_e" [R "st", R "two", R "cid", R "levels", R "z"]
                  , .callI64 (R "applied") "tlean_k_alloc_e" [R "st", R "app", R "head", R "domZ", R "z"]
                  , .callI64 (R "ex") "tlean_k_alloc_e" [R "st", R "app", R "applied", R "lam", R "z"]
                  ] ]
              (R "ex")
              [ .ops
                  (stLoadSPArr (R "fc") OFF_S_SYM_CID (R "fi") 40 ++
                   stLoadSPArr (R "fu") OFF_S_SYM_NUNIV (R "fi") 50 ++
                   [ .callI64 (R "filter") "tlean_surf_apply_implicit_const" [R "st", R "fc", R "fu", R "domZ", R "z", R "one"]
                   , .callI64 (R "sum") "tlean_surf_apply_implicit_const" [R "st", R "cid", R "nu", R "lam", R "filter", R "two"] ])
              ] (R "sum")
          ] (R "out")
          [ .ops (stStoreSP S_ERR (R "one") 60) ] (R "z")
      ]
  }

/-- Parse a comma and the remaining components when no product type is available.
    Each recursive call consumes a comma before constructing the right child. -/
def lowerSurfTupleTail : MLIRFunc :=
  { name := "tlean_surf_tuple_tail"
  , params := [(R "st", .ptr), (R "lhs", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1
          , .constI64 (R "c2") 2, .constI64 (R "c3") 3
          , .constI64 (R "rp") 31, .constI64 (R "comma") 46
          , .constI64 (R "limit") 64, .constI64 (R "pm") SCID_PROD_MK
          , .cmpi64 (R "ok") .ult (R "depth") (R "limit")
          ]
      , .ifI64 (R "res") (R "ok")
          [ .ops
              [ .addi64 (R "d1") (R "depth") (R "c1")
              , .callI64 (R "sep") "tlean_surf_expect" [R "st", R "comma"]
              , .callI64 (R "item") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
              , .callI64 (R "next") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "more") .eq (R "next") (R "comma")
              ]
          , .ifI64 (R "rhs") (R "more")
              [ .ops [ .callI64 (R "tail") "tlean_surf_tuple_tail" [R "st", R "item", R "d1"] ] ]
              (R "tail")
              [ .ops [ .callI64 (R "end") "tlean_surf_expect" [R "st", R "rp"] ] ]
              (R "item")
          , .ops
              ([ .callI64 (R "a") "tlean_surf_infer_m" [R "st", R "lhs", R "limit"]
               , .callI64 (R "b") "tlean_surf_infer_m" [R "st", R "rhs", R "limit"]
               , .callI64 (R "sa") "tlean_surf_sort_level" [R "st", R "a"]
               , .callI64 (R "sb") "tlean_surf_sort_level" [R "st", R "b"]
               ] ++
               stLoadSPArr (R "u") OFF_U_A (R "sa") 10 ++
               stLoadSPArr (R "v") OFF_U_A (R "sb") 20 ++
               [ .callI64 (R "vs") "tlean_k_pool_cons" [R "st", R "v", R "c0"]
               , .callI64 (R "uv") "tlean_k_pool_cons" [R "st", R "u", R "vs"]
               , .callI64 (R "ctor") "tlean_k_alloc_e" [R "st", R "c2", R "pm", R "uv", R "c0"]
               , .callI64 (R "p1") "tlean_k_alloc_e" [R "st", R "c3", R "ctor", R "a", R "c0"]
               , .callI64 (R "p2") "tlean_k_alloc_e" [R "st", R "c3", R "p1", R "b", R "c0"]
               , .callI64 (R "p3") "tlean_k_alloc_e" [R "st", R "c3", R "p2", R "lhs", R "c0"]
               , .callI64 (R "pair") "tlean_k_alloc_e" [R "st", R "c3", R "p3", R "rhs", R "c0"]
               ])
          ] (R "pair")
          [ .ops (stStoreSP S_ERR (R "c1") 30) ] (R "c0")
      ]
  }

/-- Parse a nonempty brace collection from the opening brace or preceding comma.
    Build right-nested Insert.insert applications ending in Singleton.singleton. -/
def lowerSurfCollection : MLIRFunc :=
  { name := "tlean_surf_collection"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops
          [ .constI64 (R "zero") 0, .constI64 (R "one") 1, .constI64 (R "two") 2
          , .constI64 (R "comma") 46, .constI64 (R "close") 33
          , .constI64 (R "bound") 64, .constI64 (R "limit") S_SYM_CAP
          , .constI64 (R "insert") (surfHashBytes [73, 110, 115, 101, 114, 116, 46, 105, 110, 115, 101, 114, 116])
          , .constI64 (R "singleton") (surfHashBytes [83, 105, 110, 103, 108, 101, 116, 111, 110, 46, 115, 105, 110, 103, 108, 101, 116, 111, 110])
          , .callI64 (R "skip") "tlean_surf_bump" [R "st"]
          , .addi64 (R "next") (R "depth") (R "one")
          , .callI64 (R "elem") "tlean_surf_parse_expr" [R "st", R "zero", R "next"]
          , .callI64 (R "kind") "tlean_surf_peek_kind_at" [R "st", R "zero"]
          , .cmpi64 (R "more") .eq (R "kind") (R "comma")
          , .cmpi64 (R "room") .ult (R "next") (R "bound")
          , .andi1 (R "recurse") (R "more") (R "room")
          , .selectI64 (R "hash") (R "more") (R "insert") (R "singleton")
          , .selectI64 (R "arity") (R "more") (R "two") (R "one")
          , .callI64 (R "idx") "tlean_surf_lookup_sym" [R "st", R "hash"]
          , .cmpi64 (R "found") .ult (R "idx") (R "limit") ]
      , .ops
          (stLoadSPArr (R "targetTag") OFF_E_TAG (R "exp") 100 ++
           stLoadSPArr (R "targetFn") OFF_E_A (R "exp") 110 ++
           stLoadSPArr (R "carrier") OFF_E_B (R "exp") 120 ++
           [ .constI64 (R "app") 3
           , .cmpi64 (R "applied") .eq (R "targetTag") (R "app")
           , .selectI64 (R "safeFn") (R "applied") (R "targetFn") (R "zero") ] ++
           stLoadSPArr (R "fnTag") OFF_E_TAG (R "safeFn") 130 ++
           stLoadSPArr (R "fnId") OFF_E_A (R "safeFn") 140 ++
           [ .constI64 (R "setHash") (surfHashBytes [83, 101, 116])
           , .callI64 (R "setIdx") "tlean_surf_lookup_sym" [R "st", R "setHash"]
           , .cmpi64 (R "known") .ult (R "setIdx") (R "limit")
           , .selectI64 (R "safeSet") (R "known") (R "setIdx") (R "zero") ] ++
           stLoadSPArr (R "setId") OFF_S_SYM_CID (R "safeSet") 150 ++
           [ .cmpi64 (R "constant") .eq (R "fnTag") (R "two")
           , .cmpi64 (R "same") .eq (R "fnId") (R "setId")
           , .andi1 (R "sameSet") (R "known") (R "same")
           , .andi1 (R "setTarget") (R "constant") (R "sameSet") ])
      , .ifI64 (R "constrain") (R "setTarget")
          [ .ops
              [ .callI64 (R "elemTy") "tlean_surf_infer_m" [R "st", R "elem", R "bound"]
              , .callI64 (R "u") "tlean_surf_unify" [R "st", R "carrier", R "elemTy", R "bound"]
              , .cmpi64 (R "bad") .eq (R "u") (R "zero") ]
          , .ifI64 (R "validElem") (R "bad")
              [ .ops (stStoreSP S_ERR (R "one") 160) ] (R "zero") [] (R "one")
          ] (R "validElem") [] (R "one")
      , .ifI64 (R "tail") (R "recurse")
          [ .ops [ .callI64 (R "rest") "tlean_surf_collection" [R "st", R "exp", R "next"] ] ]
          (R "rest")
          [ .ops [ .callI64 (R "end") "tlean_surf_expect" [R "st", R "close"] ] ]
          (R "zero")
      , .ifI64 (R "result") (R "found")
          [ .ops
              (stLoadSPArr (R "cid") OFF_S_SYM_CID (R "idx") 10 ++
               stLoadSPArr (R "nu") OFF_S_SYM_NUNIV (R "idx") 20 ++
               [ .callI64 (R "et") "tlean_surf_infer_m" [R "st", R "elem", R "bound"]
               , .callI64 (R "es") "tlean_surf_sort_level" [R "st", R "et"] ] ++
               stLoadSPArr (R "est") OFF_U_TAG (R "es") 300 ++
               stLoadSPArr (R "esa") OFF_U_A (R "es") 310 ++
               [ .cmpi64 (R "isSuccessor") .eq (R "est") (R "one")
               , .selectI64 (R "elementLevel") (R "isSuccessor") (R "esa") (R "zero")
               , .callI64 (R "term") "tlean_surf_apply_at_level"
                   [R "st", R "cid", R "nu", R "elem", R "tail", R "arity", R "elementLevel", R "elementLevel"]
               , .cmpi64 (R "hint") .ugt (R "exp") (R "zero") ])
          , .ifI64 (R "check") (R "hint")
              [ .ops
                  [ .callI64 (R "ty") "tlean_surf_infer_m" [R "st", R "term", R "bound"]
                  , .callI64 (R "match") "tlean_surf_unify" [R "st", R "ty", R "exp", R "bound"]
                  , .cmpi64 (R "fail") .eq (R "match") (R "zero") ]
              , .ifI64 (R "ok") (R "fail")
                  [ .ops (stStoreSP S_ERR (R "one") 30) ] (R "zero") [] (R "one")
              ] (R "ok") [] (R "one")
          ] (R "term")
          [ .ops (stStoreSP S_ERR (R "one") 40) ] (R "zero")
      ]
  }

/-- Register the imported scoped commutator instance only while elaborating
    a bracket in its open scope. Restore both list roots before returning. -/
def lowerSurfBracket : MLIRFunc :=
  { name := "tlean_surf_bracket"
  , params := [(R "st", .ptr), (R "cid", .i64), (R "nu", .i64),
               (R "x", .i64), (R "y", .i64), (R "arity", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops
          (stLoadSP (R "n") S_NOPEN 10 ++
           [ .constI64 (R "zero") 0, .constI64 (R "one") 1
           , .constI64 (R "absent") 9999999
           , .constI64 (R "scope") (surfHashBytes [99,111,109,109,117,116,97,116,111,114,69,108,101,109,101,110,116,46])
           , .constI64 (R "instName") (surfHashBytes [99,111,109,109,117,116,97,116,111,114,69,108,101,109,101,110,116])
           , .constI64 (R "className") (surfHashBytes [66,114,97,99,107,101,116]) ])
      , .whileI64 "scan" [R "zero", R "zero"] [R "pos", R "found"]
          [ .cmpi64 (R "more") .ult (R "pos") (R "n")
          , .cmpi64 (R "search") .eq (R "found") (R "zero")
          , .andi1 (R "go") (R "more") (R "search") ]
          (R "go") [R "i", R "prior"]
          (stLoadSPArr (R "entry") OFF_S_OPEN_DOT_H (R "i") 20 ++
           [ .cmpi64 (R "same") .eq (R "entry") (R "scope")
           , .selectI64 (R "hit") (R "same") (R "one") (R "prior")
           , .addi64 (R "next") (R "i") (R "one") ])
          [R "next", R "hit"]
      , .ops [ .callI64 (R "isym") "tlean_surf_lookup_sym" [R "st", R "instName"]
             , .callI64 (R "csym") "tlean_surf_lookup_sym" [R "st", R "className"]
             , .cmpi64 (R "hasInst") .ult (R "isym") (R "absent")
             , .cmpi64 (R "hasClass") .ult (R "csym") (R "absent")
             , .cmpi64 (R "opened") .eq (.proj "scan" 1) (R "one")
             , .andi1 (R "known") (R "hasInst") (R "hasClass")
             , .andi1 (R "active") (R "known") (R "opened") ]
      , .ifI64 (R "result") (R "active")
          [ .ops
              (stLoadSPArr (R "rawIc") OFF_S_SYM_CID (R "isym") 30 ++
               stLoadSPArr (R "rawHc") OFF_S_SYM_CID (R "csym") 40 ++
               [ .constI64 (R "cap") C_CAP
               , .cmpi64 (R "icOk") .ult (R "rawIc") (R "cap")
               , .cmpi64 (R "hcOk") .ult (R "rawHc") (R "cap")
               , .andi1 (R "inRange") (R "icOk") (R "hcOk")
               , .selectI64 (R "ic") (R "icOk") (R "rawIc") (R "zero")
               , .selectI64 (R "hc") (R "hcOk") (R "rawHc") (R "zero") ] ++
               stLoadSPArr (R "iu") OFF_S_SYM_NUNIV (R "isym") 50 ++
               stLoadSPArr (R "ib") OFF_S_SYM_BINFO (R "ic") 60 ++
               stLoadSPArr (R "ia") OFF_S_SYM_NARGS (R "ic") 70 ++
               stLoadSP (R "count") S_NINST 80 ++
               stLoadSPArr (R "head") OFF_S_INST_HEAD_FIRST (R "hc") 90)
          , .ifI64 (R "registered") (R "inRange")
              [ .ops [ .callI64 (R "added") "tlean_surf_reg_inst" [R "st", R "ic", R "hc", R "ib", R "ia", R "iu"] ] ]
              (R "added") [] (R "zero")
          , .ops
              ([ .callI64 (R "term") "tlean_surf_apply_implicit_const" [R "st", R "cid", R "nu", R "x", R "y", R "arity"] ] ++
               stStoreSPArr OFF_S_INST_HEAD_FIRST (R "hc") (R "head") 100 ++
               stStoreSP S_NINST (R "count") 110) ]
          (R "term")
          [ .ops [ .callI64 (R "plain") "tlean_surf_apply_implicit_const" [R "st", R "cid", R "nu", R "x", R "y", R "arity"] ] ]
          (R "plain")
      ]
  }

def lowerSurfPointwise : MLIRFunc :=
  { name := "tlean_surf_synth_inst"
  , params := [(R "st", .ptr), (R "goal", .i64), (R "depth", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops
          (stLoadSP (R "n") S_NOPEN 10 ++
           [ .constI64 (R "zero") 0, .constI64 (R "one") 1
           , .constI64 (R "absent") 9999999
           , .constI64 (R "scope") (surfHashBytes [80, 111, 105, 110, 116, 119, 105, 115, 101, 46])
           , .constI64 (R "instName") (surfHashBytes [73, 100, 101, 97, 108, 46, 112, 111, 105, 110, 116, 119, 105, 115, 101, 68, 105, 115, 116, 114, 105, 98, 77, 117, 108, 65, 99, 116, 105, 111, 110])
           , .constI64 (R "className") (surfHashBytes [68, 105, 115, 116, 114, 105, 98, 77, 117, 108, 65, 99, 116, 105, 111, 110]) ])
      , .whileI64 "scan" [R "zero", R "zero"] [R "pos", R "found"]
          [ .cmpi64 (R "more") .ult (R "pos") (R "n")
          , .cmpi64 (R "search") .eq (R "found") (R "zero")
          , .andi1 (R "go") (R "more") (R "search") ]
          (R "go") [R "i", R "prior"]
          (stLoadSPArr (R "entry") OFF_S_OPEN_DOT_H (R "i") 20 ++
           [ .cmpi64 (R "same") .eq (R "entry") (R "scope")
           , .selectI64 (R "hit") (R "same") (R "one") (R "prior")
           , .addi64 (R "next") (R "i") (R "one") ])
          [R "next", R "hit"]
      , .ops [ .callI64 (R "isym") "tlean_surf_lookup_sym" [R "st", R "instName"]
             , .callI64 (R "csym") "tlean_surf_lookup_sym" [R "st", R "className"]
             , .cmpi64 (R "hasInst") .ult (R "isym") (R "absent")
             , .cmpi64 (R "hasClass") .ult (R "csym") (R "absent")
             , .cmpi64 (R "opened") .eq (.proj "scan" 1) (R "one")
             , .andi1 (R "known") (R "hasInst") (R "hasClass")
             , .andi1 (R "active") (R "known") (R "opened") ]
      , .ifI64 (R "result") (R "active")
          [ .ops
              (stLoadSPArr (R "rawIc") OFF_S_SYM_CID (R "isym") 30 ++
               stLoadSPArr (R "rawHc") OFF_S_SYM_CID (R "csym") 40 ++
               [ .constI64 (R "cap") C_CAP
               , .cmpi64 (R "icOk") .ult (R "rawIc") (R "cap")
               , .cmpi64 (R "hcOk") .ult (R "rawHc") (R "cap")
               , .andi1 (R "inRange") (R "icOk") (R "hcOk")
               , .selectI64 (R "ic") (R "icOk") (R "rawIc") (R "zero")
               , .selectI64 (R "hc") (R "hcOk") (R "rawHc") (R "zero") ] ++
               stLoadSPArr (R "iu") OFF_S_SYM_NUNIV (R "isym") 50 ++
               stLoadSPArr (R "ib") OFF_S_SYM_BINFO (R "ic") 60 ++
               stLoadSPArr (R "ia") OFF_S_SYM_NARGS (R "ic") 70 ++
               stLoadSP (R "count") S_NINST 80 ++
               stLoadSPArr (R "head") OFF_S_INST_HEAD_FIRST (R "hc") 90)
          , .ifI64 (R "registered") (R "inRange")
              [ .ops [ .callI64 (R "added") "tlean_surf_reg_inst" [R "st", R "ic", R "hc", R "ib", R "ia", R "iu"] ] ]
              (R "added") [] (R "zero")
          , .ops
              ([ .callI64 (R "term") "tlean_surf_synth_core" [R "st", R "goal", R "depth"] ] ++
               stStoreSPArr OFF_S_INST_HEAD_FIRST (R "hc") (R "head") 100 ++
               stStoreSP S_NINST (R "count") 110) ]
          (R "term")
          [ .ops [ .callI64 (R "plain") "tlean_surf_synth_core" [R "st", R "goal", R "depth"] ] ]
          (R "plain")
      ]
  }

/-- A local value of an applied type can determine a single hidden carrier
    universe. Lift its type into the current context before taking its sort. -/
def lowerSurfAppliedLevel : MLIRFunc :=
  { name := "tlean_surf_applied_level"
  , params := [(R "st", .ptr), (R "ty", .i64), (R "db", .i64), (R "try", .i64), (R "fallback", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops [ .constI64 (R "one") 1, .constI64 (R "zero") 0, .constI64 (R "limit") 128
             , .cmpi64 (R "active") .eq (R "try") (R "one") ]
      , .ifI64 (R "result") (R "active")
          [ .ops
              ([ .addi64 (R "shift") (R "db") (R "one")
               , .callI64 (R "lifted") "tlean_k_e_lift" [R "st", R "ty", R "zero", R "shift", R "limit"]
               , .callI64 (R "rawSort") "tlean_surf_sort_level" [R "st", R "lifted"]
               , .callI64 (R "sort") "tlean_k_u_norm" [R "st", R "rawSort", R "limit"] ] ++
               stLoadSPArr (R "tag") OFF_U_TAG (R "sort") 10 ++
               stLoadSPArr (R "arg") OFF_U_A (R "sort") 20 ++
               [ .cmpi64 (R "succ") .eq (R "tag") (R "one")
               , .selectI64 (R "level") (R "succ") (R "arg") (R "fallback") ]) ]
          (R "level") [] (R "fallback")
      ]
  }

/-- An unannotated universe used directly by a leading Sort binder defaults
    to Type. A different universe under a successor keeps its own default. -/
def lowerSurfSortDefault : MLIRFunc :=
  { name := "tlean_surf_sort_default"
  , params := [(R "st", .ptr), (R "cid", .i64), (R "index", .i64), (R "count", .i64),
               (R "fallback", .i64), (R "typeLevel", .i64)]
  , retTy := .i64, ops := [], retVal := .proj "scan" 2
  , stmts :=
      [ .ops
          (stLoadSPArr (R "params") OFF_C_UPARAMS (R "cid") 10 ++
           stLoadSPArr (R "decl") OFF_C_TY (R "cid") 20 ++
           [ .constI64 (R "zero") 0, .constI64 (R "one") 1
           , .constI64 (R "param") 4, .constI64 (R "pi") 5
           , .callI64 (R "key") "tlean_k_pool_nth" [R "st", R "params", R "index"] ])
      , .whileI64 "scan" [R "decl", R "count", R "fallback", R "zero"]
          [R "term", R "left", R "level", R "scanPos"]
          [ .cmpi64 (R "more") .ugt (R "left") (R "zero")
          , .cmpi64 (R "pending") .eq (R "level") (R "zero")
          , .andi1 (R "go") (R "more") (R "pending") ]
          (R "go") [R "cur", R "rem", R "prior", R "binderPos"]
          (stLoadSPArr (R "tag") OFF_E_TAG (R "cur") 30 ++
           stLoadSPArr (R "a") OFF_E_A (R "cur") 40 ++
           stLoadSPArr (R "b") OFF_E_B (R "cur") 50 ++
           [ .cmpi64 (R "isPi") .eq (R "tag") (R "pi")
           , .selectI64 (R "dom") (R "isPi") (R "a") (R "zero") ] ++
           stLoadSPArr (R "dt") OFF_E_TAG (R "dom") 60 ++
           stLoadSPArr (R "da") OFF_E_A (R "dom") 70 ++
           [ .cmpi64 (R "sort") .eq (R "dt") (R "one")
           , .andi1 (R "binder") (R "isPi") (R "sort")
           , .selectI64 (R "u") (R "binder") (R "da") (R "zero") ] ++
           stLoadSPArr (R "ut") OFF_U_TAG (R "u") 80 ++
           stLoadSPArr (R "ua") OFF_U_A (R "u") 90 ++
           [ .cmpi64 (R "direct") .eq (R "ut") (R "param")
           , .cmpi64 (R "same") .eq (R "ua") (R "key")
           , .andi1 (R "match") (R "direct") (R "same")
           , .selectI64 (R "ordinary") (R "match") (R "typeLevel") (R "prior")
           , .cmpi64 (R "succ") .eq (R "ut") (R "one")
           , .selectI64 (R "base") (R "succ") (R "ua") (R "zero") ] ++
           stLoadSPArr (R "bt") OFF_U_TAG (R "base") 100 ++
           stLoadSPArr (R "ba") OFF_U_A (R "base") 110 ++
           stLoadSP (R "locals") S_NLOC 120 ++
           stLoadSPArr (R "info") OFF_S_SYM_BINFO (R "cid") 130 ++
           [ .constI64 (R "mask") 3, .constI64 (R "limit") 31
           , .subi64 (R "pos") (R "count") (R "rem")
           , .cmpi64 (R "fits") .ult (R "binderPos") (R "limit")
           , .selectI64 (R "offset") (R "fits") (R "pos") (R "zero")
           , .addi64 (R "shift") (R "binderPos") (R "binderPos")
           , .shrui64 (R "bits") (R "info") (R "shift")
           , .andi64 (R "kind") (R "bits") (R "mask")
           , .cmpi64 (R "explicit") .eq (R "kind") (R "zero")
           , .callI64 (R "tok") "tlean_surf_peek_kind_at" [R "st", R "offset"]
           , .callI64 (R "name") "tlean_surf_peek_val_at" [R "st", R "offset"]
           , .callI64 (R "db") "tlean_surf_lookup_loc" [R "st", R "name"]
           , .cmpi64 (R "ident") .eq (R "tok") (R "one")
           , .cmpi64 (R "known") .ult (R "db") (R "locals")
           , .subi64 (R "idx1") (R "locals") (R "db")
           , .subi64 (R "idx") (R "idx1") (R "one")
           , .selectI64 (R "safe") (R "known") (R "idx") (R "zero") ] ++
           stLoadSPArr (R "localTy") OFF_S_LOC_TY (R "safe") 140 ++
           stLoadSPArr (R "localTag") OFF_E_TAG (R "localTy") 150 ++
           stLoadSPArr (R "localVal") OFF_E_A (R "localTy") 160 ++
           [ .cmpi64 (R "isSort") .eq (R "localTag") (R "one")
           , .selectI64 (R "localU") (R "isSort") (R "localVal") (R "zero") ] ++
           stLoadSPArr (R "lt") OFF_U_TAG (R "localU") 170 ++
           stLoadSPArr (R "la") OFF_U_A (R "localU") 180 ++
           [ .cmpi64 (R "localSucc") .eq (R "lt") (R "one")
           , .cmpi64 (R "isKey") .eq (R "bt") (R "param")
           , .cmpi64 (R "sameKey") .eq (R "ba") (R "key")
           , .andi1 (R "named") (R "sameKey") (R "isKey")
           , .andi1 (R "typeParam") (R "named") (R "succ")
           , .andi1 (R "seen") (R "known") (R "ident")
           , .andi1 (R "localType") (R "seen") (R "localSucc")
           , .andi1 (R "valid") (R "explicit") (R "fits")
           , .andi1 (R "arg") (R "valid") (R "localType")
           , .andi1 (R "hit") (R "arg") (R "typeParam")
           , .selectI64 (R "explicitLevel") (R "hit") (R "la") (R "ordinary")
           , .constI64 (R "braceToken") 32
           , .cmpi64 (R "brace") .eq (R "tok") (R "braceToken")
           , .addi64 (R "afterBrace") (R "offset") (R "one")
           , .selectI64 (R "argPos") (R "brace") (R "afterBrace") (R "offset")
           , .callI64 (R "argKind") "tlean_surf_peek_kind_at" [R "st", R "argPos"]
           , .callI64 (R "argName") "tlean_surf_peek_val_at" [R "st", R "argPos"]
           , .callI64 (R "varIdx") "tlean_surf_lookup_loc" [R "st", R "argName"]
           , .cmpi64 (R "localArg") .ult (R "varIdx") (R "locals")
           , .subi64 (R "ahead") (R "locals") (R "varIdx")
           , .subi64 (R "slot") (R "ahead") (R "one")
           , .selectI64 (R "slotOK") (R "localArg") (R "slot") (R "zero") ] ++
           stLoadSPArr (R "varTy") OFF_S_LOC_TY (R "slotOK") 190 ++
           stLoadSPArr (R "varTag") OFF_E_TAG (R "varTy") 200 ++
           stLoadSPArr (R "varA") OFF_E_A (R "varTy") 210 ++
           [ .cmpi64 (R "bv") .eq (R "varTag") (R "zero")
           , .cmpi64 (R "inside") .ult (R "varA") (R "slotOK")
           , .andi1 (R "bounded") (R "inside") (R "bv")
           , .subi64 (R "pre") (R "slotOK") (R "varA")
           , .subi64 (R "origin") (R "pre") (R "one")
           , .selectI64 (R "source") (R "bounded") (R "origin") (R "zero") ] ++
           stLoadSPArr (R "carrier") OFF_S_LOC_TY (R "source") 220 ++
           stLoadSPArr (R "carrierTag") OFF_E_TAG (R "carrier") 230 ++
           stLoadSPArr (R "carrierA") OFF_E_A (R "carrier") 240 ++
           [ .cmpi64 (R "carrierSort") .eq (R "carrierTag") (R "one")
           , .selectI64 (R "carrierU") (R "carrierSort") (R "carrierA") (R "zero") ] ++
           stLoadSPArr (R "carrierUt") OFF_U_TAG (R "carrierU") 250 ++
           stLoadSPArr (R "carrierUa") OFF_U_A (R "carrierU") 260 ++
           [ .cmpi64 (R "uSucc") .eq (R "carrierUt") (R "one")
           , .cmpi64 (R "hidden") .eq (R "kind") (R "one")
           , .cmpi64 (R "simple") .eq (R "argKind") (R "one")
           , .andi1 (R "found") (R "simple") (R "bounded")
           , .andi1 (R "hiddenSort") (R "hidden") (R "typeParam")
           , .andi1 (R "eligible") (R "found") (R "hiddenSort")
           , .andi1 (R "useCarrier") (R "eligible") (R "uSucc")
           , .selectI64 (R "baseValue") (R "useCarrier") (R "carrierUa") (R "explicitLevel")
           , .cmpi64 (R "app") .eq (R "varTag") (R "mask")
           , .cmpi64 (R "single") .eq (R "count") (R "one")
           , .andi1 (R "ground") (R "simple") (R "localArg")
           , .andi1 (R "applied") (R "ground") (R "app")
           , .andi1 (R "guess") (R "single") (R "hiddenSort")
           , .andi1 (R "enabled") (R "applied") (R "guess")
           , .selectI64 (R "tryU") (R "enabled") (R "one") (R "zero")
           , .callI64 (R "value") "tlean_surf_applied_level" [R "st", R "varTy", R "varIdx", R "tryU", R "baseValue"]
           , .subi64 (R "dec") (R "rem") (R "one")
           , .selectI64 (R "sortNext") (R "binder") (R "dec") (R "zero")
           , .constI64 (R "instKind") 2
           , .cmpi64 (R "inst") .eq (R "kind") (R "instKind")
           , .andi1 (R "skip") (R "inst") (R "isPi")
           , .selectI64 (R "keep") (R "skip") (R "rem") (R "sortNext")
           , .addi64 (R "advance") (R "binderPos") (R "one")
           , .selectI64 (R "next") (R "fits") (R "keep") (R "zero") ])
          [R "b", R "next", R "value", R "advance"]
      ]
  }

/-- `@tlean_surf_parse_atom(%st, %exp, %depth) -> i64` -/
def lowerSurfParseAtom : MLIRFunc :=
  { name := "tlean_surf_parse_atom"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c9") 9
          , .constI64 (R "c16") 16
          , .constI64 (R "c18") 18
          , .constI64 (R "c19") 19
          , .constI64 (R "c20") 20
          , .constI64 (R "c21") 21
          , .constI64 (R "c22") 22
          , .constI64 (R "c30") 30
          , .constI64 (R "c31") 31
          , .constI64 (R "c33") 33
          , .constI64 (R "c34") 34
          , .constI64 (R "c36") 36
          , .constI64 (R "c42") 42
          , .constI64 (R "c46") 46
          , .constI64 (R "c48") 48
          , .constI64 (R "c49") 49
          , .constI64 (R "c56") 56
          , .constI64 (R "c57") 57
          , .constI64 (R "c58") 58
          , .constI64 (R "c59") 59
          , .constI64 (R "c61") 61
          , .constI64 (R "c62") 62
          , .constI64 (R "c64") 64
          , .constI64 (R "c65") 65
          , .constI64 (R "c66") 66
          , .constI64 (R "c67") 67
          , .constI64 (R "c75") 75
          , .constI64 (R "c81") 81
          , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128
          , .constI64 (R "nf") 9999999
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .callI64 (R "v0") "tlean_surf_peek_val_at" [R "st", R "c0"]
          ]
      , .ifI64 (R "res") (R "dok")
          [ .ops
              [ .cmpi64 (R "is_nat") .eq (R "k0") (R "c2")
              , .cmpi64 (R "is_str") .eq (R "k0") (R "c3")
              , .cmpi64 (R "is_prop") .eq (R "k0") (R "c20")
              , .cmpi64 (R "is_sort") .eq (R "k0") (R "c22")
              , .cmpi64 (R "is_type") .eq (R "k0") (R "c21")
              , .cmpi64 (R "is_lp") .eq (R "k0") (R "c30")
              , .cmpi64 (R "is_id") .eq (R "k0") (R "c1")
              , .cmpi64 (R "is_if") .eq (R "k0") (R "c57")
              , .cmpi64 (R "is_by") .eq (R "k0") (R "c56")
              , .cmpi64 (R "is_not") .eq (R "k0") (R "c62")
              , .cmpi64 (R "is_at") .eq (R "k0") (R "c75")
              , .cmpi64 (R "is_la") .eq (R "k0") (R "c65")
              , .cmpi64 (R "is_neg") .eq (R "k0") (R "c67")
              , .constI64 (R "c83_a") 83
              , .constI64 (R "c85_a") 85
              , .constI64 (R "c88_a") 88
              , .constI64 (R "c47_a") 47
              , .constI64 (R "c90_a") 90
              , .constI64 (R "tsumKind") 93
              , .constI64 (R "uniqueKind") 94
              , .cmpi64 (R "is_tsum") .eq (R "k0") (R "tsumKind")
              , .cmpi64 (R "is_unique") .eq (R "k0") (R "uniqueKind")
              , .ori1 (R "singleBinder") (R "is_tsum") (R "is_unique")
              , .cmpi64 (R "finiteSum") .eq (R "k0") (R "c83_a")
              , .ori1 (R "is_sum") (R "finiteSum") (R "singleBinder")
              , .cmpi64 (R "is_flr") .eq (R "k0") (R "c85_a")
              , .cmpi64 (R "is_int") .eq (R "k0") (R "c88_a")
              , .cmpi64 (R "is_bar") .eq (R "k0") (R "c47_a")
              , .cmpi64 (R "is_nrm") .eq (R "k0") (R "c90_a")
              ]
          , .ifI64 (R "r1") (R "is_nat")
              [ .ops
                  [ .callI64 (R "bm") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "enat") "tlean_k_alloc_e" [R "st", R "c7", R "v0", R "c0", R "c0"]
                  , .cmpi64 (R "has_exp_n") .ugt (R "exp") (R "c0")
                  ]
              , .ifI64 (R "r_nat_fin") (R "has_exp_n")
                  [ .ops
                      ([ .constI64 (R "f32_n") 32
                       , .constI64 (R "c2_n") 2
                       , .constI64 (R "c3_n") 3
                       , .constI64 (R "mv_bm1") (S_MVAR_BASE - 1)
                       , .constI64 (R "mv_e") (S_MVAR_BASE + S_MVAR_CAP)
                       , .constI64 (R "sc_nat") SCID_NAT
                       , .callI64 (R "expz_n") "tlean_surf_zonk" [R "st", R "exp", R "f32_n"]
                       , .callI64 (R "expw_n") "tlean_k_whnf" [R "st", R "expz_n", R "f32_n"]
                       ] ++
                       stLoadSPArr (R "etg_n") OFF_E_TAG (R "expw_n") 40 ++
                       stLoadSPArr (R "ea_n") OFF_E_A (R "expw_n") 50 ++
                       [ .cmpi64 (R "is_c_n") .eq (R "etg_n") (R "c2_n")
                       , .cmpi64 (R "ge_mv") .ugt (R "ea_n") (R "mv_bm1")
                       , .cmpi64 (R "lt_mv") .ult (R "ea_n") (R "mv_e")
                       , .andi1 (R "is_mv_n0") (R "ge_mv") (R "lt_mv")
                       , .andi1 (R "is_mv_n") (R "is_c_n") (R "is_mv_n0")
                       , .cmpi64 (R "is_nat_c") .eq (R "ea_n") (R "sc_nat")
                       , .andi1 (R "is_nat_ty") (R "is_c_n") (R "is_nat_c")
                       , .cmpi64 (R "is_srt_n") .eq (R "etg_n") (R "c1")
                       , .ori1 (R "keep_nat0") (R "is_mv_n") (R "is_nat_ty")
                       , .ori1 (R "keep_nat") (R "keep_nat0") (R "is_srt_n")
                       , .selectI64 (R "keep_nat64") (R "keep_nat") (R "c1") (R "c0")
                       , .cmpi64 (R "try_ofnat") .eq (R "keep_nat64") (R "c0")
                       ])
                  , .ifI64 (R "rn_ofn") (R "try_ofnat")
                      [ .ops
                          ([ .callI64 (R "su_n") "tlean_surf_sort_level" [R "st", R "expw_n"] ] ++
                           stLoadSPArr (R "utg_n") OFF_U_TAG (R "su_n") 60 ++
                           stLoadSPArr (R "ua_n") OFF_U_A (R "su_n") 70 ++
                           [ .cmpi64 (R "iss_n") .eq (R "utg_n") (R "c1")
                           , .selectI64 (R "u_n") (R "iss_n") (R "ua_n") (R "c0")
                           , .callI64 (R "up_n") "tlean_k_pool_cons" [R "st", R "u_n", R "c0"]
                           , .constI64 (R "sc_on") SCID_OF_NAT
                           , .constI64 (R "sc_onf") SCID_OF_NAT_OF_NAT
                           , .callI64 (R "on_cls") "tlean_k_alloc_e" [R "st", R "c2_n", R "sc_on", R "up_n", R "c0"]
                           , .callI64 (R "on_g1") "tlean_k_alloc_e" [R "st", R "c3_n", R "on_cls", R "expw_n", R "c0"]
                           , .callI64 (R "on_g2") "tlean_k_alloc_e" [R "st", R "c3_n", R "on_g1", R "enat", R "c0"]
                           , .callI64 (R "hmv_on") "tlean_surf_has_mvar" [R "st", R "expw_n", R "nf", R "f32_n"]
                           , .cmpi64 (R "hmv_on1") .eq (R "hmv_on") (R "c1")
                           ])
                      , .ifI64 (R "rn_hmv") (R "hmv_on1")
                          [ .ops
                              [ .cmpi64 (R "hm_is1") .eq (R "v0") (R "c1")
                              , .constI64 (R "h_one_hm") (surfHashBytes [79, 110, 101])
                              , .constI64 (R "h_oneo_hm") (surfHashBytes [79, 110, 101, 46, 111, 110, 101])
                              , .callI64 (R "osi_hm") "tlean_surf_lookup_sym" [R "st", R "h_one_hm"]
                              , .callI64 (R "oosi_hm") "tlean_surf_lookup_sym" [R "st", R "h_oneo_hm"]
                              , .cmpi64 (R "osih_ok") .ult (R "osi_hm") (R "nf")
                              , .cmpi64 (R "oosih_ok") .ult (R "oosi_hm") (R "nf")
                              , .andi1 (R "ohm1") (R "hm_is1") (R "osih_ok")
                              , .andi1 (R "use_one_hm") (R "ohm1") (R "oosih_ok")
                              ]
                          , .ifI64 (R "rhm_ok") (R "use_one_hm")
                              [ .ops
                                  (stLoadSPArr (R "oc_hm") OFF_S_SYM_CID (R "osi_hm") 750 ++
                                   stLoadSPArr (R "on_hm") OFF_S_SYM_NUNIV (R "osi_hm") 754 ++
                                   stLoadSPArr (R "ooc_hm") OFF_S_SYM_CID (R "oosi_hm") 758 ++
                                   stLoadSPArr (R "oon_hm") OFF_S_SYM_NUNIV (R "oosi_hm") 762 ++
                                   [ .cmpi64 (R "oh_hu") .ugt (R "on_hm") (R "c0")
                                   , .cmpi64 (R "ooh_hu") .ugt (R "oon_hm") (R "c0")
                                   , .selectI64 (R "oh_up") (R "oh_hu") (R "up_n") (R "c0")
                                   , .selectI64 (R "ooh_up") (R "ooh_hu") (R "up_n") (R "c0")
                                   , .callI64 (R "oh_cls") "tlean_k_alloc_e" [R "st", R "c2_n", R "oc_hm", R "oh_up", R "c0"]
                                   , .callI64 (R "oh_g1") "tlean_k_alloc_e" [R "st", R "c3_n", R "oh_cls", R "expw_n", R "c0"]
                                   , .callI64 (R "oh_mv") "tlean_surf_mvar_alloc" [R "st", R "oh_g1", R "c1"]
                                   , .cmpi64 (R "oh_ok") .ugt (R "oh_mv") (R "c0")
                                   ])
                              , .ifI64 (R "roh_ok") (R "oh_ok")
                                  [ .ops
                                      [ .callI64 (R "oh_fn") "tlean_k_alloc_e" [R "st", R "c2_n", R "ooc_hm", R "ooh_up", R "c0"]
                                      , .callI64 (R "oh_a1") "tlean_k_alloc_e" [R "st", R "c3_n", R "oh_fn", R "expw_n", R "c0"]
                                      , .callI64 (R "oh_a2") "tlean_k_alloc_e" [R "st", R "c3_n", R "oh_a1", R "oh_mv", R "c0"]
                                      ]
                                  ]
                                  (R "oh_a2") [] (R "enat")
                              ]
                              (R "roh_ok")
                              [ .ops
                                  [ .callI64 (R "hm_mv") "tlean_surf_mvar_alloc" [R "st", R "on_g2", R "c1"]
                                  , .cmpi64 (R "hm_ok") .ugt (R "hm_mv") (R "c0")
                                  ]
                              , .ifI64 (R "rhm2_ok") (R "hm_ok")
                                  [ .ops
                                      [ .callI64 (R "hm_fn") "tlean_k_alloc_e" [R "st", R "c2_n", R "sc_onf", R "up_n", R "c0"]
                                      , .callI64 (R "hm_a1") "tlean_k_alloc_e" [R "st", R "c3_n", R "hm_fn", R "expw_n", R "c0"]
                                      , .callI64 (R "hm_a2") "tlean_k_alloc_e" [R "st", R "c3_n", R "hm_a1", R "enat", R "c0"]
                                      , .callI64 (R "hm_a3") "tlean_k_alloc_e" [R "st", R "c3_n", R "hm_a2", R "hm_mv", R "c0"]
                                      ]
                                  ]
                                  (R "hm_a3") [] (R "enat")
                              ]
                              (R "rhm2_ok")
                          ]
                          (R "rhm_ok")
                          [ .ops
                              [ .callI64 (R "on_inst") "tlean_surf_synth_inst" [R "st", R "on_g2", R "c0"]
                              , .cmpi64 (R "on_ok") .ugt (R "on_inst") (R "c0")
                              ]
                          , .ifI64 (R "rn_onok") (R "on_ok")
                          [ .ops
                              [ .callI64 (R "on_fn") "tlean_k_alloc_e" [R "st", R "c2_n", R "sc_onf", R "up_n", R "c0"]
                              , .callI64 (R "on_a1") "tlean_k_alloc_e" [R "st", R "c3_n", R "on_fn", R "expw_n", R "c0"]
                              , .callI64 (R "on_a2") "tlean_k_alloc_e" [R "st", R "c3_n", R "on_a1", R "enat", R "c0"]
                              , .callI64 (R "on_a3") "tlean_k_alloc_e" [R "st", R "c3_n", R "on_a2", R "on_inst", R "c0"]
                              ]
                          ]
                          (R "on_a3")
                          [ .ops
                              [ .cmpi64 (R "is_v0z") .eq (R "v0") (R "c0")
                              , .constI64 (R "h_zero") (surfHashBytes [90, 101, 114, 111])
                              , .constI64 (R "h_zeroz") (surfHashBytes [90, 101, 114, 111, 46, 122, 101, 114, 111])
                              , .callI64 (R "zsi") "tlean_surf_lookup_sym" [R "st", R "h_zero"]
                              , .callI64 (R "zzsi") "tlean_surf_lookup_sym" [R "st", R "h_zeroz"]
                              , .cmpi64 (R "zsi_ok") .ult (R "zsi") (R "nf")
                              , .cmpi64 (R "zzsi_ok") .ult (R "zzsi") (R "nf")
                              , .andi1 (R "z_1") (R "is_v0z") (R "zsi_ok")
                              , .andi1 (R "try_z") (R "z_1") (R "zzsi_ok")
                              ]
                          , .ifI64 (R "ez_res") (R "try_z")
                              [ .ops
                                  (stLoadSPArr (R "zcid") OFF_S_SYM_CID (R "zsi") 710 ++
                                   stLoadSPArr (R "znu") OFF_S_SYM_NUNIV (R "zsi") 715 ++
                                   stLoadSPArr (R "zzcid") OFF_S_SYM_CID (R "zzsi") 720 ++
                                   stLoadSPArr (R "zznu") OFF_S_SYM_NUNIV (R "zzsi") 725 ++
                                   [ .cmpi64 (R "z_hu") .ugt (R "znu") (R "c0")
                                   , .cmpi64 (R "zz_hu") .ugt (R "zznu") (R "c0")
                                   , .selectI64 (R "zup") (R "z_hu") (R "up_n") (R "c0")
                                   , .selectI64 (R "zzup") (R "zz_hu") (R "up_n") (R "c0")
                                   , .callI64 (R "z_cls") "tlean_k_alloc_e" [R "st", R "c2_n", R "zcid", R "zup", R "c0"]
                                   , .callI64 (R "z_g1") "tlean_k_alloc_e" [R "st", R "c3_n", R "z_cls", R "expw_n", R "c0"]
                                   , .callI64 (R "z_inst") "tlean_surf_synth_inst" [R "st", R "z_g1", R "c0"]
                                   , .cmpi64 (R "z_ok") .ugt (R "z_inst") (R "c0")
                                   ])
                              , .ifI64 (R "rz_ok") (R "z_ok")
                                  [ .ops
                                      [ .callI64 (R "z_fn") "tlean_k_alloc_e" [R "st", R "c2_n", R "zzcid", R "zzup", R "c0"]
                                      , .callI64 (R "z_a1") "tlean_k_alloc_e" [R "st", R "c3_n", R "z_fn", R "expw_n", R "c0"]
                                      , .callI64 (R "z_a2") "tlean_k_alloc_e" [R "st", R "c3_n", R "z_a1", R "z_inst", R "c0"]
                                      ]
                                  ]
                                  (R "z_a2") [] (R "c0")
                              ]
                              (R "rz_ok") [] (R "c0")
                          , .ops
                              [ .cmpi64 (R "need_o") .eq (R "ez_res") (R "c0")
                              , .cmpi64 (R "is_v01") .eq (R "v0") (R "c1")
                              , .constI64 (R "h_one") (surfHashBytes [79, 110, 101])
                              , .constI64 (R "h_oneo") (surfHashBytes [79, 110, 101, 46, 111, 110, 101])
                              , .callI64 (R "osi") "tlean_surf_lookup_sym" [R "st", R "h_one"]
                              , .callI64 (R "oosi") "tlean_surf_lookup_sym" [R "st", R "h_oneo"]
                              , .cmpi64 (R "osi_ok") .ult (R "osi") (R "nf")
                              , .cmpi64 (R "oosi_ok") .ult (R "oosi") (R "nf")
                              , .andi1 (R "o_1") (R "need_o") (R "is_v01")
                              , .andi1 (R "o_2") (R "osi_ok") (R "oosi_ok")
                              , .andi1 (R "try_o") (R "o_1") (R "o_2")
                              ]
                          , .ifI64 (R "eo_res") (R "try_o")
                              [ .ops
                                  (stLoadSPArr (R "ocid") OFF_S_SYM_CID (R "osi") 730 ++
                                   stLoadSPArr (R "onu") OFF_S_SYM_NUNIV (R "osi") 735 ++
                                   stLoadSPArr (R "oocid") OFF_S_SYM_CID (R "oosi") 740 ++
                                   stLoadSPArr (R "oonu") OFF_S_SYM_NUNIV (R "oosi") 745 ++
                                   [ .cmpi64 (R "o_hu") .ugt (R "onu") (R "c0")
                                   , .cmpi64 (R "oo_hu") .ugt (R "oonu") (R "c0")
                                   , .selectI64 (R "oup") (R "o_hu") (R "up_n") (R "c0")
                                   , .selectI64 (R "ooup") (R "oo_hu") (R "up_n") (R "c0")
                                   , .callI64 (R "o_cls") "tlean_k_alloc_e" [R "st", R "c2_n", R "ocid", R "oup", R "c0"]
                                   , .callI64 (R "o_g1") "tlean_k_alloc_e" [R "st", R "c3_n", R "o_cls", R "expw_n", R "c0"]
                                   , .callI64 (R "o_inst") "tlean_surf_synth_inst" [R "st", R "o_g1", R "c0"]
                                   , .cmpi64 (R "o_ok") .ugt (R "o_inst") (R "c0")
                                   ])
                              , .ifI64 (R "ro_ok") (R "o_ok")
                                  [ .ops
                                      [ .callI64 (R "o_fn") "tlean_k_alloc_e" [R "st", R "c2_n", R "oocid", R "ooup", R "c0"]
                                      , .callI64 (R "o_a1") "tlean_k_alloc_e" [R "st", R "c3_n", R "o_fn", R "expw_n", R "c0"]
                                      , .callI64 (R "o_a2") "tlean_k_alloc_e" [R "st", R "c3_n", R "o_a1", R "o_inst", R "c0"]
                                      ]
                                  ]
                                  (R "o_a2") [] (R "ez_res")
                              ]
                              (R "ro_ok") [] (R "ez_res")
                          , .ops
                              [ .cmpi64 (R "need_nc") .eq (R "eo_res") (R "c0")
                              , .constI64 (R "h_nc") (surfHashBytes [78, 97, 116, 67, 97, 115, 116])
                              , .constI64 (R "h_ncf") (surfHashBytes [78, 97, 116, 46, 99, 97, 115, 116])
                              , .callI64 (R "ncsi") "tlean_surf_lookup_sym" [R "st", R "h_nc"]
                              , .callI64 (R "ncfsi") "tlean_surf_lookup_sym" [R "st", R "h_ncf"]
                              , .cmpi64 (R "ncsi_ok") .ult (R "ncsi") (R "nf")
                              , .cmpi64 (R "ncfsi_ok") .ult (R "ncfsi") (R "nf")
                              , .andi1 (R "nc_1") (R "ncsi_ok") (R "ncfsi_ok")
                              , .andi1 (R "try_nc") (R "need_nc") (R "nc_1")
                              ]
                          , .ifI64 (R "enc_res") (R "try_nc")
                              [ .ops
                                  (stLoadSPArr (R "nccid") OFF_S_SYM_CID (R "ncsi") 750 ++
                                   stLoadSPArr (R "ncnu") OFF_S_SYM_NUNIV (R "ncsi") 755 ++
                                   stLoadSPArr (R "ncfcid") OFF_S_SYM_CID (R "ncfsi") 760 ++
                                   stLoadSPArr (R "ncfnu") OFF_S_SYM_NUNIV (R "ncfsi") 765 ++
                                   [ .cmpi64 (R "nc_hu") .ugt (R "ncnu") (R "c0")
                                   , .cmpi64 (R "ncf_hu") .ugt (R "ncfnu") (R "c0")
                                   , .selectI64 (R "ncup") (R "nc_hu") (R "up_n") (R "c0")
                                   , .selectI64 (R "ncfup") (R "ncf_hu") (R "up_n") (R "c0")
                                   , .callI64 (R "nc_cls") "tlean_k_alloc_e" [R "st", R "c2_n", R "nccid", R "ncup", R "c0"]
                                   , .callI64 (R "nc_g1") "tlean_k_alloc_e" [R "st", R "c3_n", R "nc_cls", R "expw_n", R "c0"]
                                   , .callI64 (R "nc_inst") "tlean_surf_synth_inst" [R "st", R "nc_g1", R "c0"]
                                   , .cmpi64 (R "nc_ok") .ugt (R "nc_inst") (R "c0")
                                   ])
                              , .ifI64 (R "rnc_ok") (R "nc_ok")
                                  [ .ops
                                      [ .callI64 (R "nc_fn") "tlean_k_alloc_e" [R "st", R "c2_n", R "ncfcid", R "ncfup", R "c0"]
                                      , .callI64 (R "nc_a1") "tlean_k_alloc_e" [R "st", R "c3_n", R "nc_fn", R "expw_n", R "c0"]
                                      , .callI64 (R "nc_a2") "tlean_k_alloc_e" [R "st", R "c3_n", R "nc_a1", R "nc_inst", R "c0"]
                                      , .callI64 (R "nc_a3") "tlean_k_alloc_e" [R "st", R "c3_n", R "nc_a2", R "enat", R "c0"]
                                      ]
                                  ]
                                  (R "nc_a3") [] (R "eo_res")
                              ]
                              (R "rnc_ok") [] (R "eo_res")
                          , .ops [ .cmpi64 (R "has_fb") .ugt (R "enc_res") (R "c0") ]
                          , .ifI64 (R "nat_fb") (R "has_fb")
                              [] (R "enc_res")
                              [ .ops
                                  [ .callI64 (R "df_mv") "tlean_surf_mvar_alloc" [R "st", R "on_g2", R "c1"]
                                  , .cmpi64 (R "df_ok") .ugt (R "df_mv") (R "c0")
                                  ]
                              , .ifI64 (R "rdf_ok") (R "df_ok")
                                  [ .ops
                                      [ .callI64 (R "df_fn") "tlean_k_alloc_e" [R "st", R "c2_n", R "sc_onf", R "up_n", R "c0"]
                                      , .callI64 (R "df_a1") "tlean_k_alloc_e" [R "st", R "c3_n", R "df_fn", R "expw_n", R "c0"]
                                      , .callI64 (R "df_a2") "tlean_k_alloc_e" [R "st", R "c3_n", R "df_a1", R "enat", R "c0"]
                                      , .callI64 (R "df_a3") "tlean_k_alloc_e" [R "st", R "c3_n", R "df_a2", R "df_mv", R "c0"]
                                      ]
                                  ]
                                  (R "df_a3") [] (R "enat")
                              ]
                              (R "rdf_ok")
                          ]
                          (R "nat_fb")
                      ]
                      (R "rn_onok")
                          ]
                          (R "rn_hmv")
                      []
                      (R "enat")
                  ]
                  (R "rn_ofn")
                  []
                  (R "enat")
              ]
              (R "r_nat_fin")
              [ .ifI64 (R "r2") (R "is_str")
                  [ .ops
                      [ .callI64 (R "bm2") "tlean_surf_bump" [R "st"]
                      , .callI64 (R "estr") "tlean_k_alloc_e" [R "st", R "c8", R "c0", R "c0", R "c0"]
                      ]
                  ]
                  (R "estr")
                  [ .ifI64 (R "r3") (R "is_prop")
                      [ .ops
                          [ .callI64 (R "bm3") "tlean_surf_bump" [R "st"]
                          , .callI64 (R "eprp") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
                          ]
                      ]
                      (R "eprp")
                      [ .ifI64 (R "r4") (R "is_sort")
                          [ .ops
                              [ .callI64 (R "bm4") "tlean_surf_bump" [R "st"]
                              , .callI64 (R "slv") "tlean_surf_parse_level" [R "st"]
                              , .callI64 (R "esrt") "tlean_k_alloc_e" [R "st", R "c1", R "slv", R "c0", R "c0"]
                              ]
                          ]
                          (R "esrt")
                          [ .ifI64 (R "r5") (R "is_type")
                              [ .ops
                                  [ .callI64 (R "bm5") "tlean_surf_bump" [R "st"]
                                  , .callI64 (R "kt") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                  , .callI64 (R "vt") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                  , .callI64 (R "ut_chk") "tlean_surf_lookup_univ" [R "st", R "vt"]
                                  , .cmpi64 (R "ht1") .eq (R "kt") (R "c2")
                                  , .cmpi64 (R "ht2_id") .eq (R "kt") (R "c1")
                                  , .cmpi64 (R "ht2_u") .ugt (R "ut_chk") (R "c0")
                                  , .andi1 (R "ht2") (R "ht2_id") (R "ht2_u")
                                  , .cmpi64 (R "ht3") .eq (R "kt") (R "c30")
                                  , .ori1 (R "ht12") (R "ht1") (R "ht2")
                                  , .ori1 (R "has_lv") (R "ht12") (R "ht3")
                                  ]
                              , .ifI64 (R "rt5") (R "has_lv")
                                  [ .ops
                                      [ .callI64 (R "tlv") "tlean_surf_parse_level" [R "st"]
                                      , .callI64 (R "tslv") "tlean_k_alloc_u" [R "st", R "c1", R "tlv", R "c0"]
                                      , .callI64 (R "etp1") "tlean_k_alloc_e" [R "st", R "c1", R "tslv", R "c0", R "c0"]
                                      ]
                                  ]
                                  (R "etp1")
                                  [ .ops
                                      [ .callI64 (R "u1") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
                                      , .callI64 (R "etp0") "tlean_k_alloc_e" [R "st", R "c1", R "u1", R "c0", R "c0"]
                                      ]
                                  ]
                                  (R "etp0")
                              ]
                              (R "rt5")
                              [ .ifI64 (R "r6") (R "is_lp")
                                  [ .ops
                                      [ .callI64 (R "bm6") "tlean_surf_bump" [R "st"]
                                      , .callI64 (R "ka") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      , .callI64 (R "kb") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                                      , .callI64 (R "kc") "tlean_surf_peek_kind_at" [R "st", R "c2"]
                                      , .callI64 (R "vc") "tlean_surf_peek_val_at" [R "st", R "c2"]
                                      , .cmpi64 (R "sa1") .eq (R "ka") (R "c49")
                                      , .cmpi64 (R "sa2") .eq (R "kb") (R "c42")
                                      , .cmpi64 (R "sa3") .eq (R "kc") (R "c2")
                                      , .andi1 (R "sa12") (R "sa1") (R "sa2")
                                      , .andi1 (R "is_sec") (R "sa12") (R "sa3")
                                      ]
                                  , .ifI64 (R "rsec") (R "is_sec")
                                      [ .ops
                                          [ .callI64 (R "b1") "tlean_surf_bump" [R "st"]
                                          , .callI64 (R "b2") "tlean_surf_bump" [R "st"]
                                          , .callI64 (R "b3") "tlean_surf_bump" [R "st"]
                                          , .callI64 (R "ex") "tlean_surf_expect" [R "st", R "c31"]
                                          , .constI64 (R "cnat") SCID_NAT
                                          , .constI64 (R "csucc") SCID_NAT_SUCC
                                          , .callI64 (R "enat_t") "tlean_k_alloc_e" [R "st", R "c2", R "cnat", R "c0", R "c0"]
                                          , .callI64 (R "esuc") "tlean_k_alloc_e" [R "st", R "c2", R "csucc", R "c0", R "c0"]
                                          , .callI64 (R "eb0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                                          ]
                                      , .whileI64 "sec" [R "vc", R "eb0"]
                                          [R "cnt", R "acc"]
                                          [ .cmpi64 (R "gt0") .ugt (R "cnt") (R "c0") ]
                                          (R "gt0")
                                          [R "bcnt", R "bacc"]
                                          [ .subi64 (R "bcnt1") (R "bcnt") (R "c1")
                                          , .callI64 (R "nacc") "tlean_k_alloc_e" [R "st", R "c3", R "esuc", R "bacc", R "c0"]
                                          ]
                                          [R "bcnt1", R "nacc"]
                                      , .ops [ .callI64 (R "esec") "tlean_k_alloc_e" [R "st", R "c4", R "enat_t", (.proj "sec" 1), R "c0"] ]
                                      ]
                                      (R "esec")
                                      [ .ops
                                          (stLoadSP (R "lp_pos") S_POS 1010 ++
                                           stLoadSP (R "lp_mvars") S_NMVAR 4100 ++
                                           stLoadSP (R "pre_lp_err") S_ERR 1130 ++
                                           [ .callI64 (R "ka_lp") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                           , .constI64 (R "c17_lp") 17
                                           , .constI64 (R "c18_lp") 18
                                           , .constI64 (R "c19_lp") 19
                                           , .constI64 (R "c30_lp") 30
                                           , .constI64 (R "c31_lp") 31
                                           , .constI64 (R "c37_lp") 37
                                           , .constI64 (R "c48_lp") 48
                                           , .constI64 (R "c61_lp") 61
                                           , .constI64 (R "c83_lp") 83
                                           , .constI64 (R "c256_lp") 256
                                           , .cmpi64 (R "kb_17") .eq (R "ka_lp") (R "c17_lp")
                                           , .cmpi64 (R "kb_18") .eq (R "ka_lp") (R "c18_lp")
                                           , .cmpi64 (R "kb_19") .eq (R "ka_lp") (R "c19_lp")
                                           , .cmpi64 (R "kb_61") .eq (R "ka_lp") (R "c61_lp")
                                           , .cmpi64 (R "kb_83") .eq (R "ka_lp") (R "c83_lp")
                                           , .ori1 (R "kb_a") (R "kb_17") (R "kb_18")
                                           , .ori1 (R "kb_b") (R "kb_19") (R "kb_61")
                                           , .ori1 (R "kb_c") (R "kb_a") (R "kb_b")
                                           , .ori1 (R "is_bnd_lp") (R "kb_c") (R "kb_83")
                                           ])
                                      , .whileI64 "lps" [R "c0", R "c1", R "c0", R "c0"]
                                          [R "li_p", R "ld_p", R "lco_p", R "comma_p"]
                                          [ .cmpi64 (R "ld_gt") .ugt (R "ld_p") (R "c0")
                                          , .cmpi64 (R "li_lt") .ult (R "li_p") (R "c256_lp")
                                          , .callI64 (R "lk_p") "tlean_surf_peek_kind_at" [R "st", R "li_p"]
                                          , .cmpi64 (R "lk_nz") .ugt (R "lk_p") (R "c0")
                                          , .andi1 (R "lp_a0") (R "ld_gt") (R "li_lt")
                                          , .andi1 (R "lp_go") (R "lp_a0") (R "lk_nz")
                                          ]
                                          (R "lp_go")
                                          [R "bli_p", R "bld_p", R "blco_p", R "bcomma_p"]
                                          [ .callI64 (R "blk_p") "tlean_surf_peek_kind_at" [R "st", R "bli_p"]
                                          , .cmpi64 (R "is_o_p") .eq (R "blk_p") (R "c30_lp")
                                          , .cmpi64 (R "is_c_p") .eq (R "blk_p") (R "c31_lp")
                                          , .cmpi64 (R "at_d1") .eq (R "bld_p") (R "c1")
                                          , .cmpi64 (R "is_co_p") .eq (R "blk_p") (R "c37_lp")
                                          , .andi1 (R "hit_co") (R "at_d1") (R "is_co_p")
                                          , .cmpi64 (R "at_d2") .eq (R "bld_p") (R "c2")
                                          , .cmpi64 (R "isComma") .eq (R "blk_p") (R "c46")
                                          , .andi1 (R "innerComma") (R "isComma") (R "at_d2")
                                          , .cmpi64 (R "beforeType") .eq (R "blco_p") (R "c0")
                                          , .andi1 (R "valueComma") (R "beforeType") (R "innerComma")
                                          , .selectI64 (R "newComma") (R "valueComma") (R "c1") (R "bcomma_p")
                                          , .addi64 (R "dp1_p") (R "bld_p") (R "c1")
                                          , .subi64 (R "dm1_p") (R "bld_p") (R "c1")
                                          , .selectI64 (R "nd0_p") (R "is_o_p") (R "dp1_p") (R "bld_p")
                                          , .selectI64 (R "nd1_p") (R "is_c_p") (R "dm1_p") (R "nd0_p")
                                          , .addi64 (R "nli_p") (R "bli_p") (R "c1")
                                          , .selectI64 (R "nlco") (R "hit_co") (R "nli_p") (R "blco_p")
                                          ]
                                          [R "nli_p", R "nd1_p", R "nlco", R "newComma"]
                                      , .ops
                                          [ .callI64 (R "kaft_p") "tlean_surf_peek_kind_at" [R "st", (.proj "lps" 0)]
                                          , .cmpi64 (R "ld0_p") .eq (.proj "lps" 1) (R "c0")
                                          , .cmpi64 (R "lco1") .ugt (.proj "lps" 2) (R "c0")
                                          , .selectI64 (R "nbnd_i") (R "is_bnd_lp") (R "c0") (R "c1")
                                          , .cmpi64 (R "not_bnd_lp") .eq (R "nbnd_i") (R "c1")
                                          , .andi1 (R "has_in_co") (R "lco1") (R "not_bnd_lp")
                                          , .cmpi64 (R "af_dt") .eq (R "kaft_p") (R "c48_lp")
                                          , .cmpi64 (R "af_co") .eq (R "kaft_p") (R "c37_lp")
                                          , .ori1 (R "af_dc0") (R "af_dt") (R "af_co")
                                          , .ori1 (R "af_dc") (R "af_dc0") (R "has_in_co")
                                          , .andi1 (R "drop_exp") (R "ld0_p") (R "af_dc")
                                          , .selectI64 (R "outerExp") (R "drop_exp") (R "c0") (R "exp")
                                          , .cmpi64 (R "tupleStart") .eq (R "ka_lp") (R "c30_lp")
                                          , .cmpi64 (R "sawComma") .eq (.proj "lps" 3) (R "c1")
                                          , .andi1 (R "tupleLike") (R "tupleStart") (R "sawComma")
                                          , .andi1 (R "closedType") (R "ld0_p") (R "has_in_co")
                                          , .constI64 (R "negTok") 67
                                          , .cmpi64 (R "signedTerm") .eq (R "ka_lp") (R "negTok")
                                          , .ori1 (R "needsHint") (R "tupleLike") (R "signedTerm")
                                          , .andi1 (R "typedTerm") (R "needsHint") (R "closedType")
                                          ]
                                      -- Elaborate the annotation before a tuple or a leading minus.
                                      , .ifI64 (R "ein_exp") (R "typedTerm")
                                          [ .ops
                                              ([ .addi64 (R "annStart") (R "lp_pos") (.proj "lps" 2) ] ++
                                               stStoreSP S_POS (R "annStart") 4200 ++
                                               [ .callI64 (R "annHint") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"] ] ++
                                               stStoreSP S_POS (R "lp_pos") 4210)
                                          ] (R "annHint") [] (R "outerExp")
                                      , .ops
                                          [ .callI64 (R "ein") "tlean_surf_parse_expr" [R "st", R "ein_exp", R "d1"]
                                          , .callI64 (R "knx") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .constI64 (R "c37p") 37
                                          , .cmpi64 (R "is_ann") .eq (R "knx") (R "c37p")
                                          ]
                                      , .ifI64 (R "ein_fin") (R "is_ann")
                                          [ .ops
                                              ([ .callI64 (R "bm_an") "tlean_surf_bump" [R "st"]
                                               , .callI64 (R "aty") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                               , .callI64 (R "exrp_a") "tlean_surf_expect" [R "st", R "c31"]
                                               ] ++
                                               stLoadSP (R "ein_err_a") S_ERR 1140 ++
                                               [ .callI64 (R "eity") "tlean_surf_infer_m" [R "st", R "ein", R "f32"]
                                               , .callI64 (R "auok") "tlean_surf_unify" [R "st", R "eity", R "aty", R "f32"]
                                               , .cmpi64 (R "au_zero") .eq (R "auok") (R "c0")
                                               , .cmpi64 (R "ein_erred") .ugt (R "ein_err_a") (R "pre_lp_err")
                                               , .ori1 (R "au_bad") (R "au_zero") (R "ein_erred")
                                               ])
                                          , .ifI64 (R "rau") (R "au_bad")
                                              [ .ops
                                                  (stLoadSP (R "after_rp") S_POS 1015 ++
                                                   stLoadSP (R "old_err_a") S_ERR 1020 ++
                                                   stLoadSP (R "sv_nmv_a") S_NMVAR 1150 ++
                                                   stStoreSP S_POS (R "lp_pos") 1025 ++
                                                   stStoreSP S_ERR (R "pre_lp_err") 1030 ++
                                                   [ .callI64 (R "ein2") "tlean_surf_parse_expr" [R "st", R "aty", R "d1"] ] ++
                                                   stLoadSP (R "new_err_a") S_ERR 1035 ++
                                                   stStoreSP S_POS (R "after_rp") 1040 ++
                                                   [ .callI64 (R "e2ty") "tlean_surf_infer_m" [R "st", R "ein2", R "f32"]
                                                   , .callI64 (R "au2") "tlean_surf_unify" [R "st", R "e2ty", R "aty", R "f32"]
                                                   , .cmpi64 (R "ne0_a") .eq (R "new_err_a") (R "pre_lp_err")
                                                   , .cmpi64 (R "e2_nz") .ugt (R "ein2") (R "c0")
                                                   , .cmpi64 (R "au2_ok") .eq (R "au2") (R "c1")
                                                   , .andi1 (R "rep_a1") (R "ne0_a") (R "e2_nz")
                                                   , .andi1 (R "rep_ok") (R "rep_a1") (R "au2_ok")
                                                   ])
                                              , .ifI64 (R "r_rep") (R "rep_ok")
                                                  []
                                                  (R "ein2")
                                                  [ .ops
                                                      (stStoreSP S_ERR (R "old_err_a") 1045 ++
                                                       stStoreSP S_NMVAR (R "sv_nmv_a") 1160 ++
                                                       [ .constI64 (R "c2_c") 2
                                                       , .constI64 (R "c3_c") 3
                                                       , .callI64 (R "su_c") "tlean_surf_sort_level" [R "st", R "eity"]
                                                       , .callI64 (R "sv_c") "tlean_surf_sort_level" [R "st", R "aty"]
                                                       , .callI64 (R "up2_c") "tlean_k_pool_cons" [R "st", R "sv_c", R "c0"]
                                                       , .callI64 (R "up1_c") "tlean_k_pool_cons" [R "st", R "su_c", R "up2_c"]
                                                       , .constI64 (R "sc_coe") SCID_COE
                                                       , .constI64 (R "sc_coec") SCID_COE_COE
                                                       , .callI64 (R "coe_cls") "tlean_k_alloc_e" [R "st", R "c2_c", R "sc_coe", R "up1_c", R "c0"]
                                                       , .callI64 (R "cg1") "tlean_k_alloc_e" [R "st", R "c3_c", R "coe_cls", R "eity", R "c0"]
                                                       , .callI64 (R "cg2") "tlean_k_alloc_e" [R "st", R "c3_c", R "cg1", R "aty", R "c0"]
                                                       , .callI64 (R "cinst") "tlean_surf_synth_inst" [R "st", R "cg2", R "c0"]
                                                       , .cmpi64 (R "coe_ok") .ugt (R "cinst") (R "c0")
                                                       ])
                                                  , .ifI64 (R "r_coe") (R "coe_ok")
                                                      [ .ops
                                                          [ .callI64 (R "coe_fn") "tlean_k_alloc_e" [R "st", R "c2_c", R "sc_coec", R "up1_c", R "c0"]
                                                          , .callI64 (R "cf1") "tlean_k_alloc_e" [R "st", R "c3_c", R "coe_fn", R "eity", R "c0"]
                                                          , .callI64 (R "cf2") "tlean_k_alloc_e" [R "st", R "c3_c", R "cf1", R "aty", R "c0"]
                                                          , .callI64 (R "cf3") "tlean_k_alloc_e" [R "st", R "c3_c", R "cf2", R "cinst", R "c0"]
                                                          , .callI64 (R "cf4") "tlean_k_alloc_e" [R "st", R "c3_c", R "cf3", R "ein", R "c0"]
                                                          ]
                                                      ]
                                                      (R "cf4")
                                                      [ .ops
                                                          ([ .callI64 (R "eityw_c") "tlean_k_whnf" [R "st", R "eity", R "f32"] ] ++
                                                           stLoadSPArr (R "etg_c") OFF_E_TAG (R "eityw_c") 1050 ++
                                                           stLoadSPArr (R "ea_c") OFF_E_A (R "eityw_c") 1060 ++
                                                           [ .constI64 (R "sc_natc") SCID_NAT
                                                           , .cmpi64 (R "isc_nc") .eq (R "etg_c") (R "c2_c")
                                                           , .cmpi64 (R "isn_nc") .eq (R "ea_c") (R "sc_natc")
                                                           , .andi1 (R "is_nat_src") (R "isc_nc") (R "isn_nc")
                                                           , .constI64 (R "h_ncc") (surfHashBytes [78, 97, 116, 67, 97, 115, 116])
                                                           , .constI64 (R "h_ncfc") (surfHashBytes [78, 97, 116, 46, 99, 97, 115, 116])
                                                           , .callI64 (R "ncsi_c") "tlean_surf_lookup_sym" [R "st", R "h_ncc"]
                                                           , .callI64 (R "ncfsi_c") "tlean_surf_lookup_sym" [R "st", R "h_ncfc"]
                                                           , .cmpi64 (R "ncsi_cok") .ult (R "ncsi_c") (R "nf")
                                                           , .cmpi64 (R "ncfsi_cok") .ult (R "ncfsi_c") (R "nf")
                                                           , .andi1 (R "nc_c1") (R "ncsi_cok") (R "ncfsi_cok")
                                                           , .andi1 (R "try_ncc") (R "is_nat_src") (R "nc_c1")
                                                           ])
                                                      , .ifI64 (R "r_ncc") (R "try_ncc")
                                                          [ .ops
                                                              (stLoadSPArr (R "utg_nc") OFF_U_TAG (R "sv_c") 1070 ++
                                                               stLoadSPArr (R "ua_nc") OFF_U_A (R "sv_c") 1080 ++
                                                               stLoadSPArr (R "nccid_c") OFF_S_SYM_CID (R "ncsi_c") 1100 ++
                                                               stLoadSPArr (R "ncfnu_c") OFF_S_SYM_NUNIV (R "ncfsi_c") 1105 ++
                                                               stLoadSPArr (R "ncfcid_c") OFF_S_SYM_CID (R "ncfsi_c") 1110 ++
                                                               stLoadSPArr (R "ncnu_c") OFF_S_SYM_NUNIV (R "ncsi_c") 1115 ++
                                                               [ .cmpi64 (R "iss_nc") .eq (R "utg_nc") (R "c1")
                                                               , .selectI64 (R "u_nc") (R "iss_nc") (R "ua_nc") (R "c0")
                                                               , .callI64 (R "up_nc") "tlean_k_pool_cons" [R "st", R "u_nc", R "c0"]
                                                               , .cmpi64 (R "nc_chu") .ugt (R "ncnu_c") (R "c0")
                                                               , .cmpi64 (R "ncf_chu") .ugt (R "ncfnu_c") (R "c0")
                                                               , .selectI64 (R "nc_cup") (R "nc_chu") (R "up_nc") (R "c0")
                                                               , .selectI64 (R "ncf_cup") (R "ncf_chu") (R "up_nc") (R "c0")
                                                               , .callI64 (R "nc_clsc") "tlean_k_alloc_e" [R "st", R "c2_c", R "nccid_c", R "nc_cup", R "c0"]
                                                               , .callI64 (R "nc_cg1") "tlean_k_alloc_e" [R "st", R "c3_c", R "nc_clsc", R "aty", R "c0"]
                                                               , .callI64 (R "nc_instc") "tlean_surf_synth_inst" [R "st", R "nc_cg1", R "c0"]
                                                               , .cmpi64 (R "nc_cok") .ugt (R "nc_instc") (R "c0")
                                                               ])
                                                          , .ifI64 (R "r_ncc2") (R "nc_cok")
                                                              [ .ops
                                                                  [ .callI64 (R "nc_fnc") "tlean_k_alloc_e" [R "st", R "c2_c", R "ncfcid_c", R "ncf_cup", R "c0"]
                                                                  , .callI64 (R "nc_ca1") "tlean_k_alloc_e" [R "st", R "c3_c", R "nc_fnc", R "aty", R "c0"]
                                                                  , .callI64 (R "nc_ca2") "tlean_k_alloc_e" [R "st", R "c3_c", R "nc_ca1", R "nc_instc", R "c0"]
                                                                  , .callI64 (R "nc_ca3") "tlean_k_alloc_e" [R "st", R "c3_c", R "nc_ca2", R "ein", R "c0"]
                                                                  ]
                                                              ]
                                                              (R "nc_ca3")
                                                              [ .ops (stStoreSP S_ERR (R "c1") 109) ]
                                                              (R "ein")
                                                          ]
                                                          (R "r_ncc2")
                                                          [ .ops
                                                              [ .callI64 (R "co_a") "tlean_surf_try_nat_cast" [R "st", R "ein", R "aty"]
                                                              , .cmpi64 (R "co_a_same") .eq (R "co_a") (R "ein")
                                                              ]
                                                          , .ifI64 (R "r_coa") (R "co_a_same")
                                                              [ .ops (stStoreSP S_ERR (R "c1") 112) ]
                                                              (R "ein")
                                                              []
                                                              (R "co_a")
                                                          ]
                                                          (R "r_coa")
                                                      ]
                                                      (R "r_ncc")
                                                  ]
                                                  (R "r_coe")
                                              ]
                                              (R "r_rep")
                                              []
                                              (R "ein")
                                          ]
                                          (R "rau")
                                          [ .ops [ .cmpi64 (R "tuple_sep") .eq (R "knx") (R "c46") ]
                                          , .ifI64 (R "paren_val") (R "tuple_sep")
                                              [ .ops [ .cmpi64 (R "infer_tuple") .eq (R "exp") (R "c0") ]
                                              , .ifI64 (R "tuple_out") (R "infer_tuple")
                                                [ .ops [ .callI64 (R "inferred") "tlean_surf_tuple_tail" [R "st", R "ein", R "d1"] ] ]
                                                (R "inferred")
                                                [ .ops
                                                  (stStoreSP S_POS (R "lp_pos") 4110 ++
                                                   stStoreSP S_ERR (R "pre_lp_err") 4120 ++
                                                   stStoreSP S_NMVAR (R "lp_mvars") 4130 ++
                                                   bumpZonkGen 4140 ++
                                                   [ .callI64 (R "tuple_val") "tlean_surf_parse_anon_body" [R "st", R "exp", R "d1", R "c31"] ])
                                                ] (R "tuple_val")
                                              ] (R "tuple_out")
                                              [ .ops [ .callI64 (R "exrp") "tlean_surf_expect" [R "st", R "c31"] ] ]
                                              (R "ein")
                                          ] (R "paren_val")
                                      ]
                                      (R "ein_fin")
                                  ]
                                  (R "rsec")
                                  [ .ifI64 (R "r7") (R "is_id")
                                      [ .ops
                                          ([ .callI64 (R "bm7") "tlean_surf_bump" [R "st"]
                                           , .constI64 (R "h_hole") (surfHashBytes [95])
                                           , .cmpi64 (R "is_hole") .eq (R "v0") (R "h_hole")
                                           ] ++
                                           stLoadSP (R "no_impl") S_NO_IMPL 5 ++
                                           stStoreSP S_NO_IMPL (R "c0") 7)
                                      , .ifI64 (R "rlc") (R "is_hole")
                                          [ .ops
                                              [ .callI64 (R "u1h") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
                                              , .callI64 (R "t0h") "tlean_k_alloc_e" [R "st", R "c1", R "u1h", R "c0", R "c0"]
                                              , .cmpi64 (R "hexp_h") .ugt (R "exp") (R "c0")
                                              , .selectI64 (R "hty") (R "hexp_h") (R "exp") (R "t0h")
                                              , .callI64 (R "emv_h") "tlean_surf_mvar_alloc" [R "st", R "hty", R "c0"]
                                              ]
                                          ]
                                          (R "emv_h")
                                          [ .ops
                                              ([ .constI64 (R "h_nhds_u") (surfHashBytes [240, 157, 147, 157])
                                               , .callI64 (R "pk_nw") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                               , .cmpi64 (R "v_nhds_u") .eq (R "v0") (R "h_nhds_u")
                                               , .cmpi64 (R "k_nw_lb") .eq (R "pk_nw") (R "c34")
                                               , .andi1 (R "is_nhds_w") (R "v_nhds_u") (R "k_nw_lb")
                                               ])
                                          , .ifI64 (R "r_nw") (R "is_nhds_w")
                                              [ .ops
                                                  [ .callI64 (R "bm_nw") "tlean_surf_bump" [R "st"]
                                                  , .callI64 (R "k_nw_in") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                                  , .constI64 (R "c63_nw") 63
                                                  , .constI64 (R "c35_nw") 35
                                                  , .cmpi64 (R "is_nw_ne") .eq (R "k_nw_in") (R "c63_nw")
                                                  ]
                                              , .ifI64 (R "nw_fin") (R "is_nw_ne")
                                                  [ .ops
                                                      ([ .callI64 (R "bm_nw_ne") "tlean_surf_bump" [R "st"]
                                                       , .callI64 (R "ex_nw_rb1") "tlean_surf_expect" [R "st", R "c35_nw"]
                                                       , .callI64 (R "nw_x1") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                                                       , .callI64 (R "nwx_ty_r") "tlean_surf_infer_m" [R "st", R "nw_x1", R "f32"]
                                                       , .callI64 (R "nwx_ty") "tlean_surf_zonk" [R "st", R "nwx_ty_r", R "f32"]
                                                       , .callI64 (R "nwx_su") "tlean_surf_sort_level" [R "st", R "nwx_ty"]
                                                       ] ++
                                                       stLoadSPArr (R "nwx_ut") OFF_U_TAG (R "nwx_su") 3100 ++
                                                       stLoadSPArr (R "nwx_ua") OFF_U_A (R "nwx_su") 3104 ++
                                                       [ .cmpi64 (R "nwx_su1") .eq (R "nwx_ut") (R "c1")
                                                       , .selectI64 (R "nwx_u") (R "nwx_su1") (R "nwx_ua") (R "c0")
                                                       , .callI64 (R "nwx_up1") "tlean_k_pool_cons" [R "st", R "nwx_u", R "c0"]
                                                       , .callI64 (R "nwx_up2") "tlean_k_pool_cons" [R "st", R "nwx_u", R "nwx_up1"]
                                                       , .constI64 (R "h_set_nw") (surfHashBytes [83, 101, 116])
                                                       , .constI64 (R "h_sng_nw") (surfHashBytes [83, 105, 110, 103, 108, 101, 116, 111, 110])
                                                       , .constI64 (R "h_sngf_nw") (surfHashBytes [83, 105, 110, 103, 108, 101, 116, 111, 110, 46, 115, 105, 110, 103, 108, 101, 116, 111, 110])
                                                       , .constI64 (R "h_cmp_nw") (surfHashBytes [67, 111, 109, 112, 108])
                                                       , .constI64 (R "h_cmpf_nw") (surfHashBytes [67, 111, 109, 112, 108, 46, 99, 111, 109, 112, 108])
                                                       , .constI64 (R "h_nhdsw") (surfHashBytes [110, 104, 100, 115, 87, 105, 116, 104, 105, 110])
                                                       , .callI64 (R "si_set_nw") "tlean_surf_lookup_sym" [R "st", R "h_set_nw"]
                                                       , .callI64 (R "si_sng_nw") "tlean_surf_lookup_sym" [R "st", R "h_sng_nw"]
                                                       , .callI64 (R "si_sngf_nw") "tlean_surf_lookup_sym" [R "st", R "h_sngf_nw"]
                                                       , .callI64 (R "si_cmp_nw") "tlean_surf_lookup_sym" [R "st", R "h_cmp_nw"]
                                                       , .callI64 (R "si_cmpf_nw") "tlean_surf_lookup_sym" [R "st", R "h_cmpf_nw"]
                                                       , .callI64 (R "si_nw") "tlean_surf_lookup_sym" [R "st", R "h_nhdsw"]
                                                       , .cmpi64 (R "ok_nw1") .ult (R "si_set_nw") (R "nf")
                                                       , .cmpi64 (R "ok_nw2") .ult (R "si_sng_nw") (R "nf")
                                                       , .cmpi64 (R "ok_nw3") .ult (R "si_sngf_nw") (R "nf")
                                                       , .cmpi64 (R "ok_nw4") .ult (R "si_cmp_nw") (R "nf")
                                                       , .cmpi64 (R "ok_nw5") .ult (R "si_cmpf_nw") (R "nf")
                                                       , .cmpi64 (R "ok_nw6") .ult (R "si_nw") (R "nf")
                                                       , .andi1 (R "ok_nwa") (R "ok_nw1") (R "ok_nw2")
                                                       , .andi1 (R "ok_nwb") (R "ok_nw3") (R "ok_nw4")
                                                       , .andi1 (R "ok_nwc") (R "ok_nw5") (R "ok_nw6")
                                                       , .andi1 (R "ok_nwab") (R "ok_nwa") (R "ok_nwb")
                                                       , .andi1 (R "ok_nw_all") (R "ok_nwab") (R "ok_nwc")
                                                       ])
                                                  , .ifI64 (R "nw_ne_e") (R "ok_nw_all")
                                                      [ .ops
                                                          (stLoadSPArr (R "cid_set_nw") OFF_S_SYM_CID (R "si_set_nw") 3108 ++
                                                           stLoadSPArr (R "cid_sng_nw") OFF_S_SYM_CID (R "si_sng_nw") 3112 ++
                                                           stLoadSPArr (R "cid_sngf_nw") OFF_S_SYM_CID (R "si_sngf_nw") 3116 ++
                                                           stLoadSPArr (R "cid_cmp_nw") OFF_S_SYM_CID (R "si_cmp_nw") 3120 ++
                                                           stLoadSPArr (R "cid_cmpf_nw") OFF_S_SYM_CID (R "si_cmpf_nw") 3124 ++
                                                           stLoadSPArr (R "cid_nw") OFF_S_SYM_CID (R "si_nw") 3128 ++
                                                           stLoadSPArr (R "nu_nw") OFF_S_SYM_NUNIV (R "si_nw") 3132 ++
                                                           [ .callI64 (R "set_c_nw") "tlean_k_alloc_e" [R "st", R "c2", R "cid_set_nw", R "nwx_up1", R "c0"]
                                                           , .callI64 (R "set_ty_nw") "tlean_k_alloc_e" [R "st", R "c3", R "set_c_nw", R "nwx_ty", R "c0"]
                                                           , .callI64 (R "sng_c_nw") "tlean_k_alloc_e" [R "st", R "c2", R "cid_sng_nw", R "nwx_up2", R "c0"]
                                                           , .callI64 (R "sng_g1_nw") "tlean_k_alloc_e" [R "st", R "c3", R "sng_c_nw", R "nwx_ty", R "c0"]
                                                           , .callI64 (R "sng_g2_nw") "tlean_k_alloc_e" [R "st", R "c3", R "sng_g1_nw", R "set_ty_nw", R "c0"]
                                                           , .callI64 (R "sng_inst_nw") "tlean_surf_synth_inst" [R "st", R "sng_g2_nw", R "c0"]
                                                           , .callI64 (R "sngf_c_nw") "tlean_k_alloc_e" [R "st", R "c2", R "cid_sngf_nw", R "nwx_up2", R "c0"]
                                                           , .callI64 (R "sng_e1") "tlean_k_alloc_e" [R "st", R "c3", R "sngf_c_nw", R "nwx_ty", R "c0"]
                                                           , .callI64 (R "sng_e2") "tlean_k_alloc_e" [R "st", R "c3", R "sng_e1", R "set_ty_nw", R "c0"]
                                                           , .callI64 (R "sng_e3") "tlean_k_alloc_e" [R "st", R "c3", R "sng_e2", R "sng_inst_nw", R "c0"]
                                                           , .callI64 (R "sng_e") "tlean_k_alloc_e" [R "st", R "c3", R "sng_e3", R "nw_x1", R "c0"]
                                                           , .callI64 (R "cmp_c_nw") "tlean_k_alloc_e" [R "st", R "c2", R "cid_cmp_nw", R "nwx_up1", R "c0"]
                                                           , .callI64 (R "cmp_g_nw") "tlean_k_alloc_e" [R "st", R "c3", R "cmp_c_nw", R "set_ty_nw", R "c0"]
                                                           , .callI64 (R "cmp_inst_nw") "tlean_surf_synth_inst" [R "st", R "cmp_g_nw", R "c0"]
                                                           , .callI64 (R "cmpf_c_nw") "tlean_k_alloc_e" [R "st", R "c2", R "cid_cmpf_nw", R "nwx_up1", R "c0"]
                                                           , .callI64 (R "cmp_e1") "tlean_k_alloc_e" [R "st", R "c3", R "cmpf_c_nw", R "set_ty_nw", R "c0"]
                                                           , .callI64 (R "cmp_e2") "tlean_k_alloc_e" [R "st", R "c3", R "cmp_e1", R "cmp_inst_nw", R "c0"]
                                                           , .callI64 (R "cmp_e") "tlean_k_alloc_e" [R "st", R "c3", R "cmp_e2", R "sng_e", R "c0"]
                                                           , .callI64 (R "nw_res1") "tlean_surf_apply_implicit_const" [R "st", R "cid_nw", R "nu_nw", R "nw_x1", R "cmp_e", R "c2"]
                                                           ])
                                                      ]
                                                      (R "nw_res1")
                                                      [ .ops (stStoreSP S_ERR (R "c1") 3136) ]
                                                      (R "c0")
                                                  ]
                                                  (R "nw_ne_e")
                                                  [ .ops
                                                      [ .callI64 (R "nw_s2") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                                      , .callI64 (R "ex_nw_rb2") "tlean_surf_expect" [R "st", R "c35_nw"]
                                                      , .callI64 (R "nw_x2") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                                                      , .constI64 (R "h_nhdsw2") (surfHashBytes [110, 104, 100, 115, 87, 105, 116, 104, 105, 110])
                                                      , .callI64 (R "si_nw2") "tlean_surf_lookup_sym" [R "st", R "h_nhdsw2"]
                                                      , .cmpi64 (R "ok_nw2_s") .ult (R "si_nw2") (R "nf")
                                                      ]
                                                  , .ifI64 (R "nw_s_e") (R "ok_nw2_s")
                                                      [ .ops
                                                          (stLoadSPArr (R "cid_nw2") OFF_S_SYM_CID (R "si_nw2") 3140 ++
                                                           stLoadSPArr (R "nu_nw2") OFF_S_SYM_NUNIV (R "si_nw2") 3144 ++
                                                           [ .callI64 (R "nw_res2") "tlean_surf_apply_implicit_const" [R "st", R "cid_nw2", R "nu_nw2", R "nw_x2", R "nw_s2", R "c2"] ])
                                                      ]
                                                      (R "nw_res2")
                                                      [ .ops (stStoreSP S_ERR (R "c1") 3148) ]
                                                      (R "c0")
                                                  ]
                                                  (R "nw_s_e")
                                              ]
                                              (R "nw_fin")
                                              [ .ops
                                                  ([ .constI64 (R "h_show") (surfHashBytes [115, 104, 111, 119])
                                                   , .cmpi64 (R "is_show") .eq (R "v0") (R "h_show")
                                                   ])
                                          , .ifI64 (R "r_show") (R "is_show")
                                              [ .ops
                                                  [ .callI64 (R "sh_ty") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                                  , .callI64 (R "sh_exf") "tlean_surf_expect" [R "st", R "c81"]
                                                  , .callI64 (R "sh_e") "tlean_surf_parse_expr" [R "st", R "sh_ty", R "d1"]
                                                  , .callI64 (R "sh_it") "tlean_surf_infer_m" [R "st", R "sh_e", R "f32"]
                                                  , .callI64 (R "sh_uok") "tlean_surf_unify" [R "st", R "sh_it", R "sh_ty", R "f32"]
                                                  , .cmpi64 (R "sh_ubad") .eq (R "sh_uok") (R "c0")
                                                  ]
                                              , .ifI64 (R "r_shu") (R "sh_ubad")
                                                  [ .ops (stStoreSP S_ERR (R "c1") 121) ]
                                                  (R "c0")
                                                  []
                                                  (R "sh_e")
                                              ]
                                              (R "r_shu")
                                              [ .ops
                                                  [ .callI64 (R "lidx") "tlean_surf_lookup_loc" [R "st", R "v0"]
                                                  , .cmpi64 (R "is_loc") .ult (R "lidx") (R "nf")
                                                  ]
                                              , .ifI64 (R "rlc2") (R "is_loc")
                                                  [ .ops [ .callI64 (R "ebv") "tlean_k_alloc_e" [R "st", R "c0", R "lidx", R "c0", R "c0"] ] ]
                                                  (R "ebv")
                                                  [ .ops
                                                      (stLoadSPArr (R "id_so") OFF_S_TOK_SOFF (R "bm7") 1810 ++
                                                       stLoadSPArr (R "id_sl") OFF_S_TOK_SLEN (R "bm7") 1820 ++
                                                       [ .callI64 (R "si") "tlean_surf_lookup_sym_open" [R "st", R "v0", R "id_so", R "id_sl"]
                                                       , .cmpi64 (R "s_ok") .ult (R "si") (R "nf")
                                                       ])
                                                  , .ifI64 (R "rsy") (R "s_ok")
                                                      [ .ops
                                                          (stLoadSPArr (R "cid") OFF_S_SYM_CID (R "si") 10 ++
                                                           stLoadSPArr (R "nu") OFF_S_SYM_NUNIV (R "si") 20 ++
                                                           [ .constI64 (R "crfl") SCID_RFL
                                                           , .cmpi64 (R "is_rfl") .eq (R "cid") (R "crfl")
                                                           , .cmpi64 (R "has_exp") .ugt (R "exp") (R "c0")
                                                           , .andi1 (R "do_rfl") (R "is_rfl") (R "has_exp")
                                                           ])
                                                      , .ifI64 (R "rrfl") (R "do_rfl")
                                                          [ .ops
                                                              ([ .callI64 (R "expw") "tlean_k_whnf" [R "st", R "exp", R "f32"] ] ++
                                                               stLoadSPArr (R "efn") OFF_E_A (R "expw") 30 ++
                                                               stLoadSPArr (R "ea") OFF_E_B (R "expw") 40 ++
                                                               stLoadSPArr (R "ef1") OFF_E_A (R "efn") 50 ++
                                                               stLoadSPArr (R "eaa") OFF_E_B (R "efn") 60 ++
                                                               stLoadSPArr (R "ef2") OFF_E_A (R "ef1") 70 ++
                                                               stLoadSPArr (R "ealp") OFF_E_B (R "ef1") 80 ++
                                                               stLoadSPArr (R "eq_lvs") OFF_E_B (R "ef2") 90 ++
                                                               [ .callI64 (R "ecst") "tlean_k_alloc_e" [R "st", R "c2", R "crfl", R "eq_lvs", R "c0"]
                                                               , .callI64 (R "er1") "tlean_k_alloc_e" [R "st", R "c3", R "ecst", R "ealp", R "c0"]
                                                               , .callI64 (R "er2") "tlean_k_alloc_e" [R "st", R "c3", R "er1", R "eaa", R "c0"]
                                                               ])
                                                          ]
                                                          (R "er2")
                                                          [ .ops
                                                              [ .callI64 (R "kbr") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                                              , .cmpi64 (R "has_br") .eq (R "kbr") (R "c36")
                                                              ]
                                                          , .ifI64 (R "rbr") (R "has_br")
                                                              [ .ops
                                                                  [ .callI64 (R "bbr") "tlean_surf_bump" [R "st"]
                                                                  , .constI64 (R "c64b") 64
                                                                  ]
                                                              , .whileI64 "ul" [R "c0", R "c1"]
                                                                  [R "ucnt", R "ugo"]
                                                                  [ .cmpi64 (R "ult") .ult (R "ucnt") (R "c64b")
                                                                  , .cmpi64 (R "ug1") .eq (R "ugo") (R "c1")
                                                                  , .andi1 (R "uk") (R "ult") (R "ug1")
                                                                  ]
                                                                  (R "uk")
                                                                  [R "buc", R "bugo"]
                                                                  ([ .callI64 (R "ulv") "tlean_surf_parse_level" [R "st"] ] ++
                                                                   stStoreSPArr OFF_S_TMP_U (R "buc") (R "ulv") 100 ++
                                                                   [ .addi64 (R "buc1") (R "buc") (R "c1")
                                                                   , .callI64 (R "kd") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                                                   , .cmpi64 (R "is_cm") .eq (R "kd") (R "c46")
                                                                   ] ++
                                                                   stLoadSP (R "upos") S_POS 105 ++
                                                                   [ .addi64 (R "upos1") (R "upos") (R "c1")
                                                                   , .selectI64 (R "nupos") (R "is_cm") (R "upos1") (R "upos")
                                                                   ] ++
                                                                   stStoreSP S_POS (R "nupos") 108 ++
                                                                   [ .selectI64 (R "nugo") (R "is_cm") (R "c1") (R "c0") ])
                                                                  [R "buc1", R "nugo"]
                                                              , .ops [ .callI64 (R "exrb") "tlean_surf_expect" [R "st", R "c33"] ]
                                                              , .whileI64 "upl" [(.proj "ul" 0), R "c0"]
                                                                  [R "pi", R "pp"]
                                                                  [ .cmpi64 (R "pg0") .ugt (R "pi") (R "c0") ]
                                                                  (R "pg0")
                                                                  [R "bpi", R "bpp"]
                                                                  ([ .subi64 (R "bpi1") (R "bpi") (R "c1") ] ++
                                                                   stLoadSPArr (R "plv") OFF_S_TMP_U (R "bpi1") 110 ++
                                                                   [ .callI64 (R "npp") "tlean_k_pool_cons" [R "st", R "plv", R "bpp"] ])
                                                                  [R "bpi1", R "npp"]
                                                              , .ops [ .callI64 (R "ec_u") "tlean_k_alloc_e" [R "st", R "c2", R "cid", (.proj "upl" 1), R "c0"] ]
                                                              ]
                                                              (R "ec_u")
                                                              [ .ops
                                                                  [ .cmpi64 (R "polymorphic") .ugt (R "nu") (R "c0") ]
                                                                  , .ifI64 (R "defaults") (R "polymorphic")
                                                                      [ .ops
                                                                          (stLoadSPArr (R "piA") OFF_C_TY (R "cid") 4010 ++
                                                                           [ .constI64 (R "paramTag") 4, .constI64 (R "piTag") 5 ])
                                                                      , .whileI64 "sorts" [R "piA", R "c0", R "c1"]
                                                                          [R "pi", R "index", R "valid"]
                                                                          [ .cmpi64 (R "lt") .ult (R "index") (R "nu")
                                                                          , .cmpi64 (R "yes") .eq (R "valid") (R "c1")
                                                                          , .andi1 (R "more") (R "lt") (R "yes") ]
                                                                          (R "more") [R "curPi", R "position", R "prior"]
                                                                          (stLoadSPArr (R "pt") OFF_E_TAG (R "curPi") 4020 ++
                                                                           stLoadSPArr (R "pd") OFF_E_A (R "curPi") 4030 ++
                                                                           stLoadSPArr (R "pb") OFF_E_B (R "curPi") 4040 ++
                                                                           [ .cmpi64 (R "isPi") .eq (R "pt") (R "piTag")
                                                                           , .selectI64 (R "dom") (R "isPi") (R "pd") (R "c0") ] ++
                                                                           stLoadSPArr (R "dt") OFF_E_TAG (R "dom") 4050 ++
                                                                           stLoadSPArr (R "du") OFF_E_A (R "dom") 4060 ++
                                                                           [ .cmpi64 (R "isSort") .eq (R "dt") (R "c1")
                                                                           , .selectI64 (R "level") (R "isSort") (R "du") (R "c0") ] ++
                                                                           stLoadSPArr (R "ut") OFF_U_TAG (R "level") 4070 ++
                                                                           [ .cmpi64 (R "isParam") .eq (R "ut") (R "paramTag")
                                                                           , .andi1 (R "sortPi") (R "isPi") (R "isSort")
                                                                           , .andi1 (R "suitable") (R "sortPi") (R "isParam")
                                                                           , .selectI64 (R "pass") (R "suitable") (R "c1") (R "c0")
                                                                           , .addi64 (R "position1") (R "position") (R "c1") ])
                                                                          [R "pb", R "position1", R "pass"]
                                                                      ] (.proj "sorts" 2) [] (R "c0")
                                                                  , .ops
                                                                      [ .cmpi64 (R "defaultType") .eq (R "defaults") (R "c1")
                                                                  , .constI64 (R "c_coe0") SCID_COE
                                                                  , .constI64 (R "c_coem") SCID_COE_MK
                                                                  , .constI64 (R "c_coec") SCID_COE_COE
                                                                  , .cmpi64 (R "z_c0") .eq (R "cid") (R "c_coe0")
                                                                  , .cmpi64 (R "z_c1") .eq (R "cid") (R "c_coem")
                                                                  , .cmpi64 (R "z_c2") .eq (R "cid") (R "c_coec")
                                                                  , .ori1 (R "z_ca") (R "z_c0") (R "z_c1")
                                                                  , .ori1 (R "is_coe_z") (R "z_ca") (R "z_c2")
                                                                  , .callI64 (R "u1_z") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
                                                                  , .ori1 (R "typeDefault") (R "defaultType") (R "is_coe_z")
                                                                  , .selectI64 (R "def_u") (R "typeDefault") (R "u1_z") (R "c0")
                                                                  ]
                                                              , .ops
                                                                  [ .constI64 (R "topName") (surfHashBytes [84,111,112,46,116,111,112])
                                                                  , .constI64 (R "botName") (surfHashBytes [66,111,116,46,98,111,116])
                                                                  , .cmpi64 (R "top") .eq (R "v0") (R "topName")
                                                                  , .cmpi64 (R "bot") .eq (R "v0") (R "botName")
                                                                  , .ori1 (R "lattice") (R "top") (R "bot")
                                                                  , .cmpi64 (R "hinted") .ugt (R "exp") (R "c0")
                                                                  , .andi1 (R "useHint") (R "lattice") (R "hinted") ]
                                                              , .ifI64 (R "hintLevel") (R "useHint")
                                                                  [ .ops
                                                                      ([ .callI64 (R "hintU") "tlean_surf_sort_level" [R "st", R "exp"] ] ++
                                                                       stLoadSPArr (R "hintTag") OFF_U_TAG (R "hintU") 4560 ++
                                                                       stLoadSPArr (R "hintA") OFF_U_A (R "hintU") 4570 ++
                                                                       [ .cmpi64 (R "hintSucc") .eq (R "hintTag") (R "c1")
                                                                       , .selectI64 (R "hintBase") (R "hintSucc") (R "hintA") (R "def_u") ]) ]
                                                                  (R "hintBase") [] (R "def_u")
                                                              , .whileI64 "zpl" [R "nu", R "c0"]
                                                                  [R "zi", R "zp"]
                                                                  [ .cmpi64 (R "zg0") .ugt (R "zi") (R "c0") ]
                                                                  (R "zg0")
                                                                  [R "bzi", R "bzp"]
                                                                  [ .subi64 (R "bzi1") (R "bzi") (R "c1")
                                                                  , .callI64 (R "uArg") "tlean_surf_sort_default" [R "st", R "cid", R "bzi1", R "nu", R "hintLevel", R "u1_z"]
                                                                  , .callI64 (R "nzp") "tlean_k_pool_cons" [R "st", R "uArg", R "bzp"]
                                                                  ]
                                                                  [R "bzi1", R "nzp"]
                                                              , .ops [ .callI64 (R "ec_z") "tlean_k_alloc_e" [R "st", R "c2", R "cid", (.proj "zpl" 1), R "c0"] ]
                                                              ]
                                                              (R "ec_z")
                                                          ]
                                                          (R "rbr")
                                                      , .ops
                                                          ([ .constI64 (R "c2048") S_SYM_CAP
                                                           , .cmpi64 (R "cid_lt") .ult (R "cid") (R "c2048")
                                                           , .selectI64 (R "scid") (R "cid_lt") (R "cid") (R "c0")
                                                           ] ++
                                                           stLoadSPArr (R "sbinfo") OFF_S_SYM_BINFO (R "scid") 1120 ++
                                                           stLoadSPArr (R "snargs") OFF_S_SYM_NARGS (R "scid") 1130 ++
                                                           [ .cmpi64 (R "has_bi") .ugt (R "sbinfo") (R "c0")
                                                           , .cmpi64 (R "allow_bi") .eq (R "no_impl") (R "c0")
                                                           , .andi1 (R "do_bi1") (R "cid_lt") (R "has_bi")
                                                           , .andi1 (R "do_bi") (R "do_bi1") (R "allow_bi")
                                                           ])
                                                      , .ifI64 (R "r_sym_fin") (R "do_bi")
                                                          [ .ops [ .callI64 (R "hdty0") "tlean_surf_infer_m" [R "st", R "rrfl", R "f32"] ]
                                                          , .whileI64 "abi" [R "c0", R "rrfl", R "hdty0", R "c1"]
                                                              [R "ai", R "acur", R "aty", R "ago"]
                                                              ([ .cmpi64 (R "ai_lt") .ult (R "ai") (R "snargs")
                                                               , .cmpi64 (R "ago1") .eq (R "ago") (R "c1")
                                                               , .andi1 (R "a_go1") (R "ai_lt") (R "ago1")
                                                               , .shli64 (R "ash") (R "ai") (R "c1")
                                                               , .shrui64 (R "abv") (R "sbinfo") (R "ash")
                                                               , .andi64 (R "abi_v") (R "abv") (R "c3")
                                                               , .cmpi64 (R "abi_nz") .ugt (R "abi_v") (R "c0")
                                                               , .andi1 (R "a_go") (R "a_go1") (R "abi_nz")
                                                               ])
                                                              (R "a_go")
                                                              [R "bai", R "bacur", R "baty", R "bago"]
                                                              ([ .callI64 (R "batyw") "tlean_k_whnf" [R "st", R "baty", R "f32"] ] ++
                                                               stLoadSPArr (R "batg") OFF_E_TAG (R "batyw") 1160 ++
                                                               stLoadSPArr (R "badom") OFF_E_A (R "batyw") 1170 ++
                                                               stLoadSPArr (R "bacod") OFF_E_B (R "batyw") 1180 ++
                                                               [ .cmpi64 (R "ba_pi") .eq (R "batg") (R "c5")
                                                               , .shli64 (R "bash") (R "bai") (R "c1")
                                                               , .shrui64 (R "babv") (R "sbinfo") (R "bash")
                                                               , .andi64 (R "babi") (R "babv") (R "c3")
                                                               , .cmpi64 (R "ba_ins") .eq (R "babi") (R "c2")
                                                               , .selectI64 (R "ba_iflg") (R "ba_ins") (R "c1") (R "c0")
                                                               , .callI64 (R "bamv") "tlean_surf_mvar_alloc" [R "st", R "badom", R "ba_iflg"]
                                                               , .callI64 (R "nacur") "tlean_k_alloc_e" [R "st", R "c3", R "bacur", R "bamv", R "c0"]
                                                               , .callI64 (R "naty") "tlean_k_e_inst" [R "st", R "bacod", R "bamv", R "c0", R "f32"]
                                                               , .addi64 (R "bai1") (R "bai") (R "c1")
                                                               , .selectI64 (R "nago") (R "ba_pi") (R "c1") (R "c0")
                                                               ])
                                                              [R "bai1", R "nacur", R "naty", R "nago"]
                                                          , .ops
                                                              [ .cmpi64 (R "has_ex_a") .ugt (R "exp") (R "c0") ]
                                                          , .ifI64 (R "r_uex") (R "has_ex_a")
                                                              [ .ops
                                                                  [ .callI64 (R "uex_ok") "tlean_surf_unify" [R "st", (.proj "abi" 2), R "exp", R "f32"]
                                                                  , .cmpi64 (R "uex_bad") .eq (R "uex_ok") (R "c0")
                                                                  ]
                                                              , .ifI64 (R "r_ubd") (R "uex_bad")
                                                                  [ .ops (stStoreSP S_ERR (R "c1") 119) ]
                                                                  (.proj "abi" 1)
                                                                  []
                                                                  (.proj "abi" 1)
                                                              ]
                                                              (R "r_ubd")
                                                              []
                                                              (.proj "abi" 1)
                                                          ]
                                                          (R "r_uex")
                                                          []
                                                          (R "rrfl")
                                                      ]
                                                      (R "r_sym_fin")
                                                      [ .ops
                                                          [ .callI64 (R "dot_e") "tlean_surf_resolve_dotted" [R "st", R "bm7"]
                                                          , .cmpi64 (R "dot_ok") .ugt (R "dot_e") (R "c0")
                                                          ]
                                                      , .ifI64 (R "r_dotf") (R "dot_ok")
                                                          []
                                                          (R "dot_e")
                                                          [ .ops [ .callI64 (R "galTerm") "tlean_surf_galois" [R "st", R "v0", R "d1"] ] ]
                                                          (R "galTerm")
                                                      ]
                                                      (R "r_dotf")
                                                  ]
                                                  (R "rsy")
                                              ]
                                              (R "rlc2")
                                          ]
                                          (R "r_show")
                                      ]
                                      (R "r_nw")
                                      ]
                                      (R "rlc")
                                      [ .ifI64 (R "rif") (R "is_if")
                                          [ .ops
                                              [ .callI64 (R "bm_if") "tlean_surf_bump" [R "st"]
                                              , .callI64 (R "if_k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                              , .callI64 (R "if_k1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                                              , .constI64 (R "c37_if") 37
                                              , .cmpi64 (R "ik0_id") .eq (R "if_k0") (R "c1")
                                              , .cmpi64 (R "ik1_cl") .eq (R "if_k1") (R "c37_if")
                                              , .andi1 (R "is_dite") (R "ik0_id") (R "ik1_cl")
                                              ]
                                          , .ifI64 (R "r_if_fin") (R "is_dite")
                                              -- Dependent if h : c then t else e -> @dite
                                              [ .ops
                                                  ([ .callI64 (R "dh_hash") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                                   , .callI64 (R "bm_dh") "tlean_surf_bump" [R "st"]
                                                   , .callI64 (R "bm_dcl") "tlean_surf_bump" [R "st"]
                                                   , .callI64 (R "eProp_d") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
                                                   , .callI64 (R "dkc") "tlean_surf_parse_expr" [R "st", R "eProp_d", R "d1"]
                                                   , .callI64 (R "ex_dth") "tlean_surf_expect" [R "st", R "c58"]
                                                   , .cmpi64 (R "hexp_d") .ugt (R "exp") (R "c0")
                                                   ] ++
                                                   stLoadSP (R "sv_nl_d") S_NLOC 3200)
                                              , .ifI64 (R "dexp_l1") (R "hexp_d")
                                                  [ .ops [ .callI64 (R "dexp_lf") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"] ] ]
                                                  (R "dexp_lf") [] (R "c0")
                                              , .ops
                                                  [ .callI64 (R "pl_dt") "tlean_surf_push_loc" [R "st", R "dh_hash", R "dkc"]
                                                  , .callI64 (R "dkt") "tlean_surf_parse_expr" [R "st", R "dexp_l1", R "d1"]
                                                  , .callI64 (R "pp_dt") "tlean_surf_pop_locs" [R "st", R "sv_nl_d"]
                                                  , .callI64 (R "ex_del") "tlean_surf_expect" [R "st", R "c59"]
                                                  , .constI64 (R "cNot_d") SCID_NOT
                                                  , .callI64 (R "ec_not_d") "tlean_k_alloc_e" [R "st", R "c2", R "cNot_d", R "c0", R "c0"]
                                                  , .callI64 (R "not_dkc") "tlean_k_alloc_e" [R "st", R "c3", R "ec_not_d", R "dkc", R "c0"]
                                                  , .callI64 (R "pl_de") "tlean_surf_push_loc" [R "st", R "dh_hash", R "not_dkc"]
                                                  , .callI64 (R "dke") "tlean_surf_parse_expr" [R "st", R "dexp_l1", R "d1"]
                                                  , .callI64 (R "pp_de") "tlean_surf_pop_locs" [R "st", R "sv_nl_d"]
                                                  , .callI64 (R "lam_dt") "tlean_k_alloc_e" [R "st", R "c4", R "dkc", R "dkt", R "c0"]
                                                  , .callI64 (R "lam_de") "tlean_k_alloc_e" [R "st", R "c4", R "not_dkc", R "dke", R "c0"]
                                                  ]
                                              , .ifI64 (R "dif_ty") (R "hexp_d")
                                                  [] (R "exp")
                                                  [ .ops
                                                      ([ .callI64 (R "lt_ty_r") "tlean_surf_infer_m" [R "st", R "lam_dt", R "f32"]
                                                       , .callI64 (R "lt_ty_w") "tlean_k_whnf" [R "st", R "lt_ty_r", R "f32"]
                                                       ] ++
                                                       stLoadSPArr (R "lt_cod") OFF_E_B (R "lt_ty_w") 3204 ++
                                                       [ .callI64 (R "lt_inst") "tlean_k_e_inst" [R "st", R "lt_cod", R "eProp_d", R "c0", R "f32"]
                                                       , .callI64 (R "lt_ty_z") "tlean_surf_zonk" [R "st", R "lt_inst", R "f32"]
                                                       ])
                                                  ]
                                                  (R "lt_ty_z")
                                              , .ops
                                                  [ .constI64 (R "h_dec_d") (surfHashBytes [68, 101, 99, 105, 100, 97, 98, 108, 101])
                                                  , .constI64 (R "h_cpd_d") (surfHashBytes [67, 108, 97, 115, 115, 105, 99, 97, 108, 46, 112, 114, 111, 112, 68, 101, 99, 105, 100, 97, 98, 108, 101])
                                                  , .constI64 (R "h_dite") (surfHashBytes [100, 105, 116, 101])
                                                  , .callI64 (R "si_dec_d") "tlean_surf_lookup_sym" [R "st", R "h_dec_d"]
                                                  , .callI64 (R "si_cpd_d") "tlean_surf_lookup_sym" [R "st", R "h_cpd_d"]
                                                  , .callI64 (R "si_dite") "tlean_surf_lookup_sym" [R "st", R "h_dite"]
                                                  , .cmpi64 (R "ok_d1") .ult (R "si_dec_d") (R "nf")
                                                  , .cmpi64 (R "ok_d2") .ult (R "si_dite") (R "nf")
                                                  , .andi1 (R "ok_d_all") (R "ok_d1") (R "ok_d2")
                                                  ]
                                              , .ifI64 (R "dite_res") (R "ok_d_all")
                                                  [ .ops
                                                      (stLoadSPArr (R "cid_dec_d") OFF_S_SYM_CID (R "si_dec_d") 3208 ++
                                                       stLoadSPArr (R "cid_dite") OFF_S_SYM_CID (R "si_dite") 3212 ++
                                                       [ .callI64 (R "dec_c_d") "tlean_k_alloc_e" [R "st", R "c2", R "cid_dec_d", R "c0", R "c0"]
                                                       , .callI64 (R "dec_g_d") "tlean_k_alloc_e" [R "st", R "c3", R "dec_c_d", R "dkc", R "c0"]
                                                       , .callI64 (R "dec_inst_d") "tlean_surf_synth_inst" [R "st", R "dec_g_d", R "c0"]
                                                       , .cmpi64 (R "dec_ok_d") .ugt (R "dec_inst_d") (R "c0")
                                                       , .cmpi64 (R "has_cpd_d") .ult (R "si_cpd_d") (R "nf")
                                                       ])
                                                  , .ifI64 (R "dec_fin_d") (R "dec_ok_d")
                                                      [] (R "dec_inst_d")
                                                      [ .ifI64 (R "dec_fb_d") (R "has_cpd_d")
                                                          [ .ops
                                                              (stLoadSPArr (R "cid_cpd_d") OFF_S_SYM_CID (R "si_cpd_d") 3216 ++
                                                               [ .callI64 (R "cpd_c_d") "tlean_k_alloc_e" [R "st", R "c2", R "cid_cpd_d", R "c0", R "c0"]
                                                               , .callI64 (R "cpd_a_d") "tlean_k_alloc_e" [R "st", R "c3", R "cpd_c_d", R "dkc", R "c0"]
                                                               ])
                                                          ]
                                                          (R "cpd_a_d") [] (R "c0")
                                                      ]
                                                      (R "dec_fb_d")
                                                  , .ops
                                                      [ .callI64 (R "dif_u") "tlean_surf_sort_level" [R "st", R "dif_ty"]
                                                      , .callI64 (R "dup") "tlean_k_pool_cons" [R "st", R "dif_u", R "c0"]
                                                      , .callI64 (R "dt0") "tlean_k_alloc_e" [R "st", R "c2", R "cid_dite", R "dup", R "c0"]
                                                      , .callI64 (R "dt1") "tlean_k_alloc_e" [R "st", R "c3", R "dt0", R "dif_ty", R "c0"]
                                                      , .callI64 (R "dt2") "tlean_k_alloc_e" [R "st", R "c3", R "dt1", R "dkc", R "c0"]
                                                      , .callI64 (R "dt3") "tlean_k_alloc_e" [R "st", R "c3", R "dt2", R "dec_fin_d", R "c0"]
                                                      , .callI64 (R "dt4") "tlean_k_alloc_e" [R "st", R "c3", R "dt3", R "lam_dt", R "c0"]
                                                      , .callI64 (R "dt5") "tlean_k_alloc_e" [R "st", R "c3", R "dt4", R "lam_de", R "c0"]
                                                      ]
                                                  ]
                                                  (R "dt5")
                                                  [ .ops (stStoreSP S_ERR (R "c1") 3220) ]
                                                  (R "c0")
                                              ]
                                              (R "dite_res")
                                              -- Non-dependent if c then t else e: Bool.rec or @ite
                                              [ .ops
                                                  ([ .constI64 (R "cBool") SCID_BOOL
                                                   , .constI64 (R "cBRec") SCID_BOOL_REC
                                                   , .callI64 (R "eBool") "tlean_k_alloc_e" [R "st", R "c2", R "cBool", R "c0", R "c0"]
                                                   , .callI64 (R "kc") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                                   , .callI64 (R "ex_th") "tlean_surf_expect" [R "st", R "c58"]
                                                   , .callI64 (R "kt") "tlean_surf_parse_expr" [R "st", R "exp", R "d1"]
                                                   , .callI64 (R "ex_el") "tlean_surf_expect" [R "st", R "c59"]
                                                   , .callI64 (R "ke") "tlean_surf_parse_expr" [R "st", R "exp", R "d1"]
                                                   , .cmpi64 (R "has_ex") .ugt (R "exp") (R "c0")
                                                   , .callI64 (R "it_tb_r") "tlean_surf_infer_m" [R "st", R "kt", R "f32"]
                                                   , .callI64 (R "it_tb") "tlean_surf_zonk" [R "st", R "it_tb_r", R "f32"]
                                                   , .selectI64 (R "if_ty") (R "has_ex") (R "exp") (R "it_tb")
                                                   , .callI64 (R "kcty_r") "tlean_surf_infer_m" [R "st", R "kc", R "f32"]
                                                   , .callI64 (R "kcty_z") "tlean_surf_zonk" [R "st", R "kcty_r", R "f32"]
                                                   , .callI64 (R "kcty_w") "tlean_k_whnf" [R "st", R "kcty_z", R "f32"]
                                                   ] ++
                                                   stLoadSPArr (R "kc_tg") OFF_E_TAG (R "kcty_w") 3224 ++
                                                   stLoadSPArr (R "kc_a") OFF_E_A (R "kcty_w") 3228 ++
                                                   [ .cmpi64 (R "kc_isc") .eq (R "kc_tg") (R "c2")
                                                   , .cmpi64 (R "kc_isb") .eq (R "kc_a") (R "cBool")
                                                   , .andi1 (R "is_bool_c") (R "kc_isc") (R "kc_isb")
                                                   ])
                                              , .ifI64 (R "r_ndif") (R "is_bool_c")
                                                  [ .ops
                                                      [ .callI64 (R "if_u") "tlean_surf_sort_level" [R "st", R "if_ty"]
                                                      , .callI64 (R "ty_l1") "tlean_k_e_lift" [R "st", R "if_ty", R "c0", R "c1", R "f32"]
                                                      , .callI64 (R "mot") "tlean_k_alloc_e" [R "st", R "c4", R "eBool", R "ty_l1", R "c0"]
                                                      , .callI64 (R "up") "tlean_k_pool_cons" [R "st", R "if_u", R "c0"]
                                                      , .callI64 (R "br0") "tlean_k_alloc_e" [R "st", R "c2", R "cBRec", R "up", R "c0"]
                                                      , .callI64 (R "br1") "tlean_k_alloc_e" [R "st", R "c3", R "br0", R "mot", R "c0"]
                                                      , .callI64 (R "br2") "tlean_k_alloc_e" [R "st", R "c3", R "br1", R "ke", R "c0"]
                                                      , .callI64 (R "br3") "tlean_k_alloc_e" [R "st", R "c3", R "br2", R "kt", R "c0"]
                                                      , .callI64 (R "br4") "tlean_k_alloc_e" [R "st", R "c3", R "br3", R "kc", R "c0"]
                                                      ]
                                                  ]
                                                  (R "br4")
                                                  [ .ops
                                                      [ .callI64 (R "kt_c") "tlean_surf_try_nat_cast" [R "st", R "kt", R "if_ty"]
                                                      , .callI64 (R "ke_c") "tlean_surf_try_nat_cast" [R "st", R "ke", R "if_ty"]
                                                      , .constI64 (R "h_dec_i") (surfHashBytes [68, 101, 99, 105, 100, 97, 98, 108, 101])
                                                      , .constI64 (R "h_cpd_i") (surfHashBytes [67, 108, 97, 115, 115, 105, 99, 97, 108, 46, 112, 114, 111, 112, 68, 101, 99, 105, 100, 97, 98, 108, 101])
                                                      , .constI64 (R "h_ite") (surfHashBytes [105, 116, 101])
                                                      , .callI64 (R "si_dec_i") "tlean_surf_lookup_sym" [R "st", R "h_dec_i"]
                                                      , .callI64 (R "si_cpd_i") "tlean_surf_lookup_sym" [R "st", R "h_cpd_i"]
                                                      , .callI64 (R "si_ite") "tlean_surf_lookup_sym" [R "st", R "h_ite"]
                                                      , .cmpi64 (R "ok_i1") .ult (R "si_dec_i") (R "nf")
                                                      , .cmpi64 (R "ok_i2") .ult (R "si_ite") (R "nf")
                                                      , .andi1 (R "ok_i_all") (R "ok_i1") (R "ok_i2")
                                                      ]
                                                  , .ifI64 (R "ite_res") (R "ok_i_all")
                                                      [ .ops
                                                          (stLoadSPArr (R "cid_dec_i") OFF_S_SYM_CID (R "si_dec_i") 3232 ++
                                                           stLoadSPArr (R "cid_ite") OFF_S_SYM_CID (R "si_ite") 3236 ++
                                                           [ .callI64 (R "dec_c_i") "tlean_k_alloc_e" [R "st", R "c2", R "cid_dec_i", R "c0", R "c0"]
                                                           , .callI64 (R "dec_g_i") "tlean_k_alloc_e" [R "st", R "c3", R "dec_c_i", R "kc", R "c0"]
                                                           , .callI64 (R "dec_inst_i") "tlean_surf_synth_inst" [R "st", R "dec_g_i", R "c0"]
                                                           , .cmpi64 (R "dec_ok_i") .ugt (R "dec_inst_i") (R "c0")
                                                           , .cmpi64 (R "has_cpd_i") .ult (R "si_cpd_i") (R "nf")
                                                           ])
                                                      , .ifI64 (R "dec_fin_i") (R "dec_ok_i")
                                                          [] (R "dec_inst_i")
                                                          [ .ifI64 (R "dec_fb_i") (R "has_cpd_i")
                                                              [ .ops
                                                                  (stLoadSPArr (R "cid_cpd_i") OFF_S_SYM_CID (R "si_cpd_i") 3240 ++
                                                                   [ .callI64 (R "cpd_c_i") "tlean_k_alloc_e" [R "st", R "c2", R "cid_cpd_i", R "c0", R "c0"]
                                                                   , .callI64 (R "cpd_a_i") "tlean_k_alloc_e" [R "st", R "c3", R "cpd_c_i", R "kc", R "c0"]
                                                                   ])
                                                              ]
                                                              (R "cpd_a_i") [] (R "c0")
                                                          ]
                                                          (R "dec_fb_i")
                                                      , .ops
                                                          [ .callI64 (R "if_ui") "tlean_surf_sort_level" [R "st", R "if_ty"]
                                                          , .callI64 (R "upi") "tlean_k_pool_cons" [R "st", R "if_ui", R "c0"]
                                                          , .callI64 (R "it0") "tlean_k_alloc_e" [R "st", R "c2", R "cid_ite", R "upi", R "c0"]
                                                          , .callI64 (R "it1") "tlean_k_alloc_e" [R "st", R "c3", R "it0", R "if_ty", R "c0"]
                                                          , .callI64 (R "it2") "tlean_k_alloc_e" [R "st", R "c3", R "it1", R "kc", R "c0"]
                                                          , .callI64 (R "it3") "tlean_k_alloc_e" [R "st", R "c3", R "it2", R "dec_fin_i", R "c0"]
                                                          , .callI64 (R "it4") "tlean_k_alloc_e" [R "st", R "c3", R "it3", R "kt_c", R "c0"]
                                                          , .callI64 (R "it5") "tlean_k_alloc_e" [R "st", R "c3", R "it4", R "ke_c", R "c0"]
                                                          ]
                                                      ]
                                                      (R "it5")
                                                      [ .ops (stStoreSP S_ERR (R "c1") 3244) ]
                                                      (R "c0")
                                                  ]
                                                  (R "ite_res")
                                              ]
                                              (R "r_ndif")
                                          ]
                                          (R "r_if_fin")
                                          [ .ifI64 (R "rby") (R "is_by")
                                              [ .ops
                                                  [ .callI64 (R "bm_by") "tlean_surf_bump" [R "st"]
                                                  , .callI64 (R "t_res") "tlean_surf_parse_tactic" [R "st", R "exp", R "d1"]
                                                  ]
                                              ]
                                              (R "t_res")
                                              [ .ifI64 (R "rnot") (R "is_not")
                                                  [ .ops
                                                      [ .callI64 (R "bm_not") "tlean_surf_bump" [R "st"]
                                                      , .callI64 (R "eprp_n") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
                                                      , .callI64 (R "nk_not") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                                      , .cmpi64 (R "n_ex") .eq (R "nk_not") (R "c61")
                                                      , .cmpi64 (R "n_fa") .eq (R "nk_not") (R "c19")
                                                      , .ori1 (R "is_nquant") (R "n_ex") (R "n_fa")
                                                      ]
                                                  , .ifI64 (R "en_arg") (R "is_nquant")
                                                      [ .ops [ .callI64 (R "en_q") "tlean_surf_parse_expr" [R "st", R "eprp_n", R "d1"] ] ]
                                                      (R "en_q")
                                                      [ .ops [ .callI64 (R "en_a") "tlean_surf_parse_atom" [R "st", R "eprp_n", R "d1"] ] ]
                                                      (R "en_a")
                                                  , .ops
                                                      [ .constI64 (R "cNot") SCID_NOT
                                                      , .callI64 (R "ec_not") "tlean_k_alloc_e" [R "st", R "c2", R "cNot", R "c0", R "c0"]
                                                      , .callI64 (R "e_not") "tlean_k_alloc_e" [R "st", R "c3", R "ec_not", R "en_arg", R "c0"]
                                                      ]
                                                  ]
                                                  (R "e_not")
                                                  [ .ifI64 (R "rat") (R "is_at")
                                                      [ .ops
                                                          ([ .callI64 (R "bm_at") "tlean_surf_bump" [R "st"] ] ++
                                                           stStoreSP S_NO_IMPL (R "c1") 190 ++
                                                           [ .callI64 (R "e_at") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"] ] ++
                                                           stStoreSP S_NO_IMPL (R "c0") 195)
                                                      ]
                                                      (R "e_at")
                                                      [ .ifI64 (R "rla") (R "is_la")
                                                          [ .ops
                                                              [ .callI64 (R "bm_la") "tlean_surf_bump" [R "st"]
                                                              , .cmpi64 (R "has_exla") .ugt (R "exp") (R "c0")
                                                              ]
                                                          , .ifI64 (R "r_laex") (R "has_exla")
                                                              [ .ops [ .callI64 (R "ab_res") "tlean_surf_parse_anon_body" [R "st", R "exp", R "d1", R "c66"] ] ]
                                                              (R "ab_res")
                                                              [ .ops
                                                                  ([ .callI64 (R "ka_0") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                                                   , .callI64 (R "ex_cm0") "tlean_surf_expect" [R "st", R "c46"]
                                                                   , .callI64 (R "kb_0") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                                                   , .callI64 (R "ex_ra0") "tlean_surf_expect" [R "st", R "c66"]
                                                                   , .callI64 (R "tA0") "tlean_k_infer_type" [R "st", R "ka_0", R "f32"]
                                                                   , .callI64 (R "tB0") "tlean_k_infer_type" [R "st", R "kb_0", R "f32"]
                                                                   , .callI64 (R "su0") "tlean_surf_sort_level" [R "st", R "tA0"]
                                                                   , .callI64 (R "sv0") "tlean_surf_sort_level" [R "st", R "tB0"]
                                                                   ] ++
                                                                   stLoadSPArr (R "u0") OFF_U_A (R "su0") 250 ++
                                                                   stLoadSPArr (R "v0p") OFF_U_A (R "sv0") 255 ++
                                                                   [ .callI64 (R "vp0") "tlean_k_pool_cons" [R "st", R "v0p", R "c0"]
                                                                   , .callI64 (R "uvp0") "tlean_k_pool_cons" [R "st", R "u0", R "vp0"]
                                                                   , .constI64 (R "cPM0") SCID_PROD_MK
                                                                   , .callI64 (R "ep0") "tlean_k_alloc_e" [R "st", R "c2", R "cPM0", R "uvp0", R "c0"]
                                                                   , .callI64 (R "ep1") "tlean_k_alloc_e" [R "st", R "c3", R "ep0", R "tA0", R "c0"]
                                                                   , .callI64 (R "ep2") "tlean_k_alloc_e" [R "st", R "c3", R "ep1", R "tB0", R "c0"]
                                                                   , .callI64 (R "ep3") "tlean_k_alloc_e" [R "st", R "c3", R "ep2", R "ka_0", R "c0"]
                                                                   , .callI64 (R "ep4") "tlean_k_alloc_e" [R "st", R "c3", R "ep3", R "kb_0", R "c0"]
                                                                   ])
                                                              ]
                                                              (R "ep4")
                                                          ]
                                                          (R "r_laex")
                                                          [ .ifI64 (R "rneg") (R "is_neg")
                                                              [ .ops
                                                                  [ .callI64 (R "bm_neg") "tlean_surf_bump" [R "st"]
                                                                  , .callI64 (R "neg_arg") "tlean_surf_parse_pow" [R "st", R "exp", R "d1"]
                                                                  , .constI64 (R "h_neg") (surfHashBytes [78, 101, 103, 46, 110, 101, 103])
                                                                  , .callI64 (R "nsi") "tlean_surf_lookup_sym" [R "st", R "h_neg"]
                                                                  , .cmpi64 (R "n_ok") .ult (R "nsi") (R "nf")
                                                                  ]
                                                              , .ifI64 (R "rn_ok") (R "n_ok")
                                                                  [ .ops
                                                                      (stLoadSPArr (R "ncid") OFF_S_SYM_CID (R "nsi") 2610 ++
                                                                       stLoadSPArr (R "nnu") OFF_S_SYM_NUNIV (R "nsi") 2620 ++
                                                                       [ .callI64 (R "neg_at") "tlean_surf_infer_m" [R "st", R "neg_arg", R "f32"]
                                                                       , .callI64 (R "negSort") "tlean_surf_sort_level" [R "st", R "neg_at"] ] ++
                                                                       stLoadSPArr (R "negTag") OFF_U_TAG (R "negSort") 2750 ++
                                                                       stLoadSPArr (R "negBase") OFF_U_A (R "negSort") 2760 ++
                                                                       [ .cmpi64 (R "negSucc") .eq (R "negTag") (R "c1")
                                                                       , .selectI64 (R "negLevel") (R "negSucc") (R "negBase") (R "c0") ])
                                                                  , .whileI64 "nzp" [R "nnu", R "c0"]
                                                                      [R "nzi", R "nzp_a"]
                                                                      [ .cmpi64 (R "nzg0") .ugt (R "nzi") (R "c0") ]
                                                                      (R "nzg0")
                                                                      [R "nbzi", R "nbzp"]
                                                                      [ .subi64 (R "nbzi1") (R "nbzi") (R "c1")
                                                                      , .callI64 (R "nnzp") "tlean_k_pool_cons" [R "st", R "negLevel", R "nbzp"]
                                                                      ]
                                                                      [R "nbzi1", R "nnzp"]
                                                                  , .ops
                                                                      ([ .callI64 (R "ec_neg") "tlean_k_alloc_e" [R "st", R "c2", R "ncid", (.proj "nzp" 1), R "c0"]
                                                                       , .constI64 (R "c2048n") S_SYM_CAP
                                                                       , .cmpi64 (R "nc_lt") .ult (R "ncid") (R "c2048n")
                                                                       , .selectI64 (R "nscid") (R "nc_lt") (R "ncid") (R "c0")
                                                                       ] ++
                                                                       stLoadSPArr (R "nsbi") OFF_S_SYM_BINFO (R "nscid") 2630 ++
                                                                       stLoadSPArr (R "nsna") OFF_S_SYM_NARGS (R "nscid") 2640 ++
                                                                       [ .cmpi64 (R "nhbi") .ugt (R "nsbi") (R "c0")
                                                                       , .andi1 (R "ndo_bi") (R "nc_lt") (R "nhbi")
                                                                       ])
                                                                  , .ifI64 (R "rn_bi") (R "ndo_bi")
                                                                      [ .ops [ .callI64 (R "nty0") "tlean_surf_infer_m" [R "st", R "ec_neg", R "f32"] ]
                                                                      , .whileI64 "nabi" [R "c0", R "ec_neg", R "nty0", R "c1"]
                                                                          [R "nai", R "nacur", R "naty", R "nago"]
                                                                          ([ .cmpi64 (R "nai_lt") .ult (R "nai") (R "nsna")
                                                                           , .cmpi64 (R "nago1") .eq (R "nago") (R "c1")
                                                                           , .andi1 (R "na_go1") (R "nai_lt") (R "nago1")
                                                                           , .shli64 (R "nash") (R "nai") (R "c1")
                                                                           , .shrui64 (R "nabv") (R "nsbi") (R "nash")
                                                                           , .andi64 (R "nabi_v") (R "nabv") (R "c3")
                                                                           , .cmpi64 (R "nabi_nz") .ugt (R "nabi_v") (R "c0")
                                                                           , .andi1 (R "na_go") (R "na_go1") (R "nabi_nz")
                                                                           ])
                                                                          (R "na_go")
                                                                          [R "nbai", R "nbacur", R "nbaty", R "nbago"]
                                                                          ([ .callI64 (R "nbatyw") "tlean_k_whnf" [R "st", R "nbaty", R "f32"] ] ++
                                                                           stLoadSPArr (R "nbatg") OFF_E_TAG (R "nbatyw") 2650 ++
                                                                           stLoadSPArr (R "nbadom") OFF_E_A (R "nbatyw") 2660 ++
                                                                           stLoadSPArr (R "nbacod") OFF_E_B (R "nbatyw") 2670 ++
                                                                           [ .cmpi64 (R "nba_pi") .eq (R "nbatg") (R "c5")
                                                                           , .shli64 (R "nbash") (R "nbai") (R "c1")
                                                                           , .shrui64 (R "nbabv") (R "nsbi") (R "nbash")
                                                                           , .andi64 (R "nbabi") (R "nbabv") (R "c3")
                                                                           , .cmpi64 (R "nba_ins") .eq (R "nbabi") (R "c2")
                                                                           , .selectI64 (R "nba_iflg") (R "nba_ins") (R "c1") (R "c0")
                                                                           , .callI64 (R "nbamv") "tlean_surf_mvar_alloc" [R "st", R "nbadom", R "nba_iflg"]
                                                                           , .callI64 (R "nnacur") "tlean_k_alloc_e" [R "st", R "c3", R "nbacur", R "nbamv", R "c0"]
                                                                           , .callI64 (R "nnaty") "tlean_k_e_inst" [R "st", R "nbacod", R "nbamv", R "c0", R "f32"]
                                                                           , .addi64 (R "nbai1") (R "nbai") (R "c1")
                                                                           , .selectI64 (R "nnago") (R "nba_pi") (R "c1") (R "c0")
                                                                           ])
                                                                          [R "nbai1", R "nnacur", R "nnaty", R "nnago"]
                                                                      ]
                                                                      (.proj "nabi" 1)
                                                                      []
                                                                      (R "ec_neg")
                                                                  , .ops
                                                                      ([ .callI64 (R "ncur_ty") "tlean_surf_infer_m" [R "st", R "rn_bi", R "f32"]
                                                                       , .callI64 (R "nctw") "tlean_k_whnf" [R "st", R "ncur_ty", R "f32"]
                                                                       ] ++
                                                                       stLoadSPArr (R "nct_tg") OFF_E_TAG (R "nctw") 2680 ++
                                                                       stLoadSPArr (R "nct_dom") OFF_E_A (R "nctw") 2690 ++
                                                                       [ .cmpi64 (R "nct_pi") .eq (R "nct_tg") (R "c5") ])
                                                                  , .ifI64 (R "rn_pi") (R "nct_pi")
                                                                      [ .ops
                                                                          [ .callI64 (R "nuok") "tlean_surf_unify" [R "st", R "nct_dom", R "neg_at", R "f32"]
                                                                          ]
                                                                      ]
                                                                      (R "nuok")
                                                                      []
                                                                      (R "c1")
                                                                  , .ops [ .callI64 (R "e_neg") "tlean_k_alloc_e" [R "st", R "c3", R "rn_bi", R "neg_arg", R "c0"] ]
                                                                  ]
                                                                  (R "e_neg")
                                                                  [ .ops (stStoreSP S_ERR (R "c1") 2590) ]
                                                                  (R "c0")
                                                              ]
                                                              (R "rn_ok")
                                                              [ .ifI64 (R "r_sum") (R "is_sum")
                                                                  [ .ifI64 (R "e_sum") (R "singleBinder")
                                                                      [ .ops [ .callI64 (R "bound") "tlean_surf_single_binder" [R "st", R "exp", R "d1", R "k0"] ] ]
                                                                      (R "bound")
                                                                      [ .ops [ .callI64 (R "finite") "tlean_surf_parse_sum" [R "st", R "exp", R "d1"] ] ]
                                                                      (R "finite")
                                                                  ]
                                                                  (R "e_sum")
                                                                  [ .ifI64 (R "r_flr") (R "is_flr")
                                                                      [ .ops [ .callI64 (R "e_flr") "tlean_surf_parse_floor" [R "st", R "exp", R "d1"] ] ]
                                                                      (R "e_flr")
                                                                      [ .ifI64 (R "r_int") (R "is_int")
                                                                          [ .ops [ .callI64 (R "e_int") "tlean_surf_parse_integral" [R "st", R "exp", R "d1"] ] ]
                                                                          (R "e_int")
                                                                          [ .ifI64 (R "r_bar") (R "is_bar")
                                                                              [ .ops
                                                                                  [ .callI64 (R "bm_bar") "tlean_surf_bump" [R "st"]
                                                                                  , .callI64 (R "ae_bar") "tlean_surf_parse_add" [R "st", R "exp", R "d1"]
                                                                                  , .callI64 (R "ex_bar") "tlean_surf_expect" [R "st", R "c47_a"]
                                                                                  , .constI64 (R "h_abs") (surfHashBytes [97, 98, 115])
                                                                                  , .callI64 (R "abs_si") "tlean_surf_lookup_sym" [R "st", R "h_abs"]
                                                                                  , .cmpi64 (R "abs_ok") .ult (R "abs_si") (R "nf")
                                                                                  ]
                                                                              , .ifI64 (R "r_abs") (R "abs_ok")
                                                                                  [ .ops
                                                                                      (stLoadSPArr (R "abs_cid") OFF_S_SYM_CID (R "abs_si") 262 ++
                                                                                       stLoadSPArr (R "abs_nu") OFF_S_SYM_NUNIV (R "abs_si") 265 ++
                                                                                       [ .callI64 (R "e_abs") "tlean_surf_apply_implicit_const" [R "st", R "abs_cid", R "abs_nu", R "ae_bar", R "c0", R "c1"] ])
                                                                                  ]
                                                                                  (R "e_abs")
                                                                                  [ .ops (stStoreSP S_ERR (R "c1") 268) ]
                                                                                  (R "c0")
                                                                              ]
                                                                              (R "r_abs")
                                                                              [ .ifI64 (R "r_nrm") (R "is_nrm")
                                                                                  [ .ops
                                                                                      [ .callI64 (R "bm_nrm") "tlean_surf_bump" [R "st"]
                                                                                      , .callI64 (R "ae_nrm") "tlean_surf_parse_add" [R "st", R "c0", R "d1"]
                                                                                      , .callI64 (R "ex_nrm") "tlean_surf_expect" [R "st", R "c90_a"]
                                                                                      , .constI64 (R "h_nrm") (surfHashBytes [78, 111, 114, 109, 46, 110, 111, 114, 109])
                                                                                      , .callI64 (R "nrm_si") "tlean_surf_lookup_sym" [R "st", R "h_nrm"]
                                                                                      , .cmpi64 (R "nrm_ok") .ult (R "nrm_si") (R "nf")
                                                                                      ]
                                                                                  , .ifI64 (R "r_nrm_f") (R "nrm_ok")
                                                                                      [ .ops
                                                                                          (stLoadSPArr (R "nrm_cid") OFF_S_SYM_CID (R "nrm_si") 3300 ++
                                                                                           stLoadSPArr (R "nrm_nu") OFF_S_SYM_NUNIV (R "nrm_si") 3304 ++
                                                                                           [ .callI64 (R "e_nrm") "tlean_surf_apply_implicit_const" [R "st", R "nrm_cid", R "nrm_nu", R "ae_nrm", R "c0", R "c1"] ])
                                                                                      ]
                                                                                      (R "e_nrm")
                                                                                      [ .ops (stStoreSP S_ERR (R "c1") 3308) ]
                                                                                      (R "c0")
                                                                                  ]
                                                                                  (R "r_nrm_f")
                                                                                      [ .ops [ .constI64 (R "brace") 32
                                                                                             , .cmpi64 (R "collection") .eq (R "k0") (R "brace") ]
                                                                                      , .ifI64 (R "literal") (R "collection")
                                                                                          [ .ops [ .callI64 (R "items") "tlean_surf_collection" [R "st", R "exp", R "d1"] ] ]
                                                                                          (R "items")
                                      [ .ops [ .constI64 (R "lbKind") 101
                                             , .cmpi64 (R "hasBracket") .eq (R "k0") (R "lbKind") ]
                                      , .ifI64 (R "bracketTerm") (R "hasBracket")
                                          [ .ops
                                              [ .constI64 (R "rbKind") 102
                                              , .constI64 (R "brComma") 46
                                              , .constI64 (R "brAbsent") 9999999
                                              , .constI64 (R "brHash") (surfHashBytes [66, 114, 97, 99, 107, 101, 116, 46, 98, 114, 97, 99, 107, 101, 116])
                                              , .callI64 (R "brStart") "tlean_surf_bump" [R "st"]
                                              , .callI64 (R "brFirst") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                              , .callI64 (R "brSep") "tlean_surf_expect" [R "st", R "brComma"]
                                              , .callI64 (R "brSecond") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                              , .callI64 (R "brEnd") "tlean_surf_expect" [R "st", R "rbKind"]
                                              , .callI64 (R "brSym") "tlean_surf_lookup_sym" [R "st", R "brHash"]
                                              , .cmpi64 (R "brKnown") .ult (R "brSym") (R "brAbsent") ]
                                          , .ifI64 (R "brValue") (R "brKnown")
                                              [ .ops
                                                  (stLoadSPArr (R "brCid") OFF_S_SYM_CID (R "brSym") 4800 ++
                                                   stLoadSPArr (R "brNu") OFF_S_SYM_NUNIV (R "brSym") 4810 ++
                                                   [ .callI64 (R "brApp") "tlean_surf_bracket" [R "st", R "brCid", R "brNu", R "brFirst", R "brSecond", R "c2"] ]) ]
                                              (R "brApp")
                                              [ .ops (stStoreSP S_ERR (R "c1") 4820) ] (R "c0")
                                          ] (R "brValue")
                                          [ .ops (stStoreSP S_ERR (R "c1") 261) ] (R "c0")
                                      ] (R "bracketTerm")
                                                                                      ] (R "literal")
                                                                              ]
                                                                              (R "r_nrm")
                                                                          ]
                                                                          (R "r_bar")
                                                                      ]
                                                                      (R "r_int")
                                                                  ]
                                                                  (R "r_flr")
                                                              ]
                                                              (R "r_sum")
                                                          ]
                                                          (R "rneg")
                                                      ]
                                                      (R "rla")
                                                  ]
                                                  (R "rat")
                                              ]
                                              (R "rnot")
                                          ]
                                          (R "rby")
                                      ]
                                      (R "rif")
                                  ]
                                  (R "r7")
                              ]
                              (R "r6")
                          ]
                          (R "r5")
                      ]
                      (R "r4")
                  ]
                  (R "r3")
              ]
              (R "r2")
          , .whileStmts "pj" [R "r1"]
              [R "cur_pj"]
              [ .cmpi64 (R "pj_nz") .ugt (R "cur_pj") (R "c0")
              , .callI64 (R "pjk0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .callI64 (R "pjk1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
              , .callI64 (R "pjv1") "tlean_surf_peek_val_at" [R "st", R "c1"]
              , .cmpi64 (R "pj_dt") .eq (R "pjk0") (R "c48")
              , .cmpi64 (R "pj_nat") .eq (R "pjk1") (R "c2")
              , .cmpi64 (R "pj_ge1") .ugt (R "pjv1") (R "c0")
              , .cmpi64 (R "pj_id") .eq (R "pjk1") (R "c1")
              , .andi1 (R "pj_num") (R "pj_nat") (R "pj_ge1")
              , .ori1 (R "pj_rhs") (R "pj_num") (R "pj_id")
              , .andi1 (R "pj_a") (R "pj_nz") (R "pj_dt")
              , .andi1 (R "pj_go") (R "pj_a") (R "pj_rhs")
              ]
              (R "pj_go")
              [R "bcur_pj"]
              [ .ops
                  [ .callI64 (R "bm_pjd") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "pjk_b") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                  , .cmpi64 (R "pj_is_id") .eq (R "pjk_b") (R "c1")
                  ]
              , .ifI64 (R "np_pj") (R "pj_is_id")
                  [ .ops
                      ([ .callI64 (R "fld_tidx") "tlean_surf_bump" [R "st"] ] ++
                       stLoadSPArr (R "fsoff") OFF_S_TOK_SOFF (R "fld_tidx") 2960 ++
                       stLoadSPArr (R "fslen") OFF_S_TOK_SLEN (R "fld_tidx") 2970 ++
                       [ .callI64 (R "dp_e") "tlean_surf_dot_proj" [R "st", R "bcur_pj", R "fsoff", R "fslen"]
                       , .cmpi64 (R "dp_bad") .eq (R "dp_e") (R "c0")
                       ])
                  , .ifI64 (R "r_dpb") (R "dp_bad")
                      [ .ops (stStoreSP S_ERR (R "c1") 2980) ]
                      (R "c0")
                      []
                      (R "dp_e")
                  ]
                  (R "r_dpb")
                  [ .ops
                      [ .callI64 (R "pidx1") "tlean_surf_peek_val_at" [R "st", R "c0"]
                      , .callI64 (R "bm_pjn") "tlean_surf_bump" [R "st"]
                      , .callI64 (R "syncProj") "tlean_surf_sync_ctx" [R "st"]
                      , .subi64 (R "pidx") (R "pidx1") (R "c1")
                      , .callI64 (R "pjty") "tlean_k_infer_type" [R "st", R "bcur_pj", R "f32"]
                      , .callI64 (R "pjtyw") "tlean_k_whnf" [R "st", R "pjty", R "f32"]
                      ]
                  , .whileI64 "pjhd" [R "pjtyw", R "c0"]
                      [R "ph_cur", R "ph_cnt"]
                      (stLoadSPArr (R "ph_tg") OFF_E_TAG (R "ph_cur") 270 ++
                       [ .cmpi64 (R "ph_app") .eq (R "ph_tg") (R "c3")
                       , .cmpi64 (R "ph_lt") .ult (R "ph_cnt") (R "c64")
                       , .andi1 (R "ph_go") (R "ph_app") (R "ph_lt")
                       ])
                      (R "ph_go")
                      [R "bph_cur", R "bph_cnt"]
                      (stLoadSPArr (R "bph_fn") OFF_E_A (R "bph_cur") 275 ++
                       [ .addi64 (R "bph_cnt1") (R "bph_cnt") (R "c1") ])
                      [R "bph_fn", R "bph_cnt1"]
                  , .ops
                      (stLoadSPArr (R "hdt") OFF_E_TAG (.proj "pjhd" 0) 280 ++
                       stLoadSPArr (R "hdc") OFF_E_A (.proj "pjhd" 0) 285 ++
                       [ .constI64 (R "ccap_pj") C_CAP
                       , .cmpi64 (R "hd_c") .eq (R "hdt") (R "c2")
                       , .cmpi64 (R "hdc_in") .ult (R "hdc") (R "ccap_pj")
                       , .andi1 (R "hdc_ok") (R "hd_c") (R "hdc_in")
                       ])
                  , .ifI64 (R "hdst") (R "hdc_ok")
                      [ .ops (stLoadSPArr (R "hdst_l") OFF_C_STRUCT (R "hdc") 290) ]
                      (R "hdst_l")
                      []
                      (R "c0")
                  , .ops
                      [ .cmpi64 (R "hd_s") .eq (R "hdst") (R "c1")
                      , .andi1 (R "pj_ok") (R "hd_c") (R "hd_s")
                      ]
                  , .ifI64 (R "np_pjn") (R "pj_ok")
                      [ .ops [ .callI64 (R "e_pj") "tlean_k_alloc_e" [R "st", R "c9", R "hdc", R "pidx", R "bcur_pj"] ] ]
                      (R "e_pj")
                      [ .ops (stStoreSP S_ERR (R "c1") 295) ]
                      (R "c0")
                  ]
                  (R "np_pjn")
              ]
              [R "np_pj"]
          ]
          (.proj "pj" 0)
          [ .ops (stStoreSP S_ERR (R "c1") 140) ]
          (R "c0")
      ]
  }

/-- `@tlean_surf_skip_atom(%st) -> i64`: skips one atom (balanced `(...)` or single token) -/
def lowerSurfSkipAtom : MLIRFunc :=
  { name := "tlean_surf_skip_atom"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c30") 30
          , .constI64 (R "c31") 31
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_lp") .eq (R "k0") (R "c30")
          ]
      , .ifI64 (R "res") (R "is_lp")
          [ .ops [ .callI64 (R "b0") "tlean_surf_bump" [R "st"] ]
          , .whileI64 "sk" [R "c1"]
              [R "d"]
              [ .cmpi64 (R "dg0") .ugt (R "d") (R "c0")
              , .callI64 (R "pk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "ne0") .ugt (R "pk") (R "c0")
              , .andi1 (R "go") (R "dg0") (R "ne0")
              ]
              (R "go")
              [R "bd"]
              [ .callI64 (R "k") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .callI64 (R "bm") "tlean_surf_bump" [R "st"]
              , .cmpi64 (R "lp") .eq (R "k") (R "c30")
              , .cmpi64 (R "rp") .eq (R "k") (R "c31")
              , .addi64 (R "dp1") (R "bd") (R "c1")
              , .subi64 (R "dm1") (R "bd") (R "c1")
              , .selectI64 (R "nd1") (R "lp") (R "dp1") (R "bd")
              , .selectI64 (R "nd") (R "rp") (R "dm1") (R "nd1")
              ]
              [R "nd"]
          ]
          (.proj "sk" 0)
          [ .ops [ .callI64 (R "b1") "tlean_surf_bump" [R "st"] ] ]
          (R "c1")
      ]
  }

/-- `@tlean_surf_parse_app(%st, %exp, %depth) -> i64` -/
def lowerSurfParseApp : MLIRFunc :=
  { name := "tlean_surf_parse_app"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c64") 64
          , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .callI64 (R "v0") "tlean_surf_peek_val_at" [R "st", R "c0"]
          , .callI64 (R "k1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
          , .callI64 (R "k1s") "tlean_surf_can_start_atom" [R "k1"]
          , .cmpi64 (R "is_id") .eq (R "k0") (R "c1")
          , .cmpi64 (R "has_a1") .eq (R "k1s") (R "c1")
          , .andi1 (R "chk_sp") (R "is_id") (R "has_a1")
          , .constI64 (R "hFE") (surfHashBytes [70, 97, 108, 115, 101, 46, 101, 108, 105, 109])
          , .constI64 (R "hOI") (surfHashBytes [79, 114, 46, 105, 110, 108])
          , .constI64 (R "hOR") (surfHashBytes [79, 114, 46, 105, 110, 114])
          , .constI64 (R "hOE") (surfHashBytes [79, 114, 46, 101, 108, 105, 109])
          , .constI64 (R "hCA") (surfHashBytes [99, 111, 110, 103, 114, 65, 114, 103])
          , .constI64 (R "hQM") (surfHashBytes [81, 117, 111, 116, 46, 109, 107])
          , .constI64 (R "hQL") (surfHashBytes [81, 117, 111, 116, 46, 108, 105, 102, 116])
          , .constI64 (R "hPR") (surfHashBytes [80, 114, 111, 100])
          , .constI64 (R "hEQ") (surfHashBytes [69, 113])
          , .cmpi64 (R "iFE") .eq (R "v0") (R "hFE")
          , .cmpi64 (R "iOI") .eq (R "v0") (R "hOI")
          , .cmpi64 (R "iOR") .eq (R "v0") (R "hOR")
          , .cmpi64 (R "iOE") .eq (R "v0") (R "hOE")
          , .cmpi64 (R "iCA") .eq (R "v0") (R "hCA")
          , .cmpi64 (R "iQM") .eq (R "v0") (R "hQM")
          , .cmpi64 (R "iQL") .eq (R "v0") (R "hQL")
          , .cmpi64 (R "iPR") .eq (R "v0") (R "hPR")
          , .andi1 (R "sFE") (R "chk_sp") (R "iFE")
          , .andi1 (R "sOI") (R "chk_sp") (R "iOI")
          , .andi1 (R "sOR") (R "chk_sp") (R "iOR")
          , .andi1 (R "sOE") (R "chk_sp") (R "iOE")
          , .andi1 (R "sCA") (R "chk_sp") (R "iCA")
          , .andi1 (R "sQM") (R "chk_sp") (R "iQM")
          , .andi1 (R "sQL") (R "chk_sp") (R "iQL")
          , .andi1 (R "sPR") (R "chk_sp") (R "iPR")
          ]
      -- False.elim h
      , .ifI64 (R "res") (R "sFE")
          [ .ops
              [ .callI64 (R "bm") "tlean_surf_bump" [R "st"]
              , .callI64 (R "u") "tlean_surf_sort_level" [R "st", R "exp"]
              , .constI64 (R "cFa") SCID_FALSE
              , .constI64 (R "cFE") SCID_FALSE_ELIM
              , .callI64 (R "eFa") "tlean_k_alloc_e" [R "st", R "c2", R "cFa", R "c0", R "c0"]
              , .callI64 (R "kh") "tlean_surf_parse_atom" [R "st", R "eFa", R "d1"]
              , .callI64 (R "up") "tlean_k_pool_cons" [R "st", R "u", R "c0"]
              , .callI64 (R "efe") "tlean_k_alloc_e" [R "st", R "c2", R "cFE", R "up", R "c0"]
              , .callI64 (R "fe1") "tlean_k_alloc_e" [R "st", R "c3", R "efe", R "exp", R "c0"]
              , .callI64 (R "fe2") "tlean_k_alloc_e" [R "st", R "c3", R "fe1", R "kh", R "c0"]
              ]
          ]
          (R "fe2")
          -- Or.inl / Or.inr
          [ .ops [ .ori1 (R "sOIU") (R "sOI") (R "sOR") ]
          , .ifI64 (R "r_oi") (R "sOIU")
              [ .ops
                  ([ .callI64 (R "bm2") "tlean_surf_bump" [R "st"]
                   , .callI64 (R "expw") "tlean_k_whnf" [R "st", R "exp", R "f32"]
                   ] ++
                   stLoadSPArr (R "ofn") OFF_E_A (R "expw") 10 ++
                   stLoadSPArr (R "ob") OFF_E_B (R "expw") 20 ++
                   stLoadSPArr (R "oa") OFF_E_B (R "ofn") 30 ++
                   [ .selectI64 (R "oexp") (R "sOI") (R "oa") (R "ob")
                   , .callI64 (R "kh2") "tlean_surf_parse_atom" [R "st", R "oexp", R "d1"]
                   , .constI64 (R "cOI") SCID_OR_INL
                   , .constI64 (R "cOR") SCID_OR_INR
                   , .selectI64 (R "ocid") (R "sOI") (R "cOI") (R "cOR")
                   , .callI64 (R "eoi") "tlean_k_alloc_e" [R "st", R "c2", R "ocid", R "c0", R "c0"]
                   , .callI64 (R "oi1") "tlean_k_alloc_e" [R "st", R "c3", R "eoi", R "oa", R "c0"]
                   , .callI64 (R "oi2") "tlean_k_alloc_e" [R "st", R "c3", R "oi1", R "ob", R "c0"]
                   , .callI64 (R "oi3") "tlean_k_alloc_e" [R "st", R "c3", R "oi2", R "kh2", R "c0"]
                   ])
              ]
              (R "oi3")
              -- Or.elim h f g
              [ .ifI64 (R "r_oe") (R "sOE")
                  [ .ops
                      ([ .callI64 (R "bm3") "tlean_surf_bump" [R "st"]
                       , .callI64 (R "kh3") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                       , .callI64 (R "hty") "tlean_k_infer_type" [R "st", R "kh3", R "f32"]
                       , .callI64 (R "htyw") "tlean_k_whnf" [R "st", R "hty", R "f32"]
                       ] ++
                       stLoadSPArr (R "oefn") OFF_E_A (R "htyw") 40 ++
                       stLoadSPArr (R "oeb") OFF_E_B (R "htyw") 50 ++
                       stLoadSPArr (R "oea") OFF_E_B (R "oefn") 60 ++
                       [ .callI64 (R "cl1") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                       , .callI64 (R "fexp") "tlean_k_alloc_e" [R "st", R "c5", R "oea", R "cl1", R "c0"]
                       , .callI64 (R "gexp") "tlean_k_alloc_e" [R "st", R "c5", R "oeb", R "cl1", R "c0"]
                       , .callI64 (R "kf") "tlean_surf_parse_atom" [R "st", R "fexp", R "d1"]
                       , .callI64 (R "kg") "tlean_surf_parse_atom" [R "st", R "gexp", R "d1"]
                       , .constI64 (R "cOE") SCID_OR_ELIM
                       , .callI64 (R "eoe") "tlean_k_alloc_e" [R "st", R "c2", R "cOE", R "c0", R "c0"]
                       , .callI64 (R "oe1") "tlean_k_alloc_e" [R "st", R "c3", R "eoe", R "oea", R "c0"]
                       , .callI64 (R "oe2") "tlean_k_alloc_e" [R "st", R "c3", R "oe1", R "oeb", R "c0"]
                       , .callI64 (R "oe3") "tlean_k_alloc_e" [R "st", R "c3", R "oe2", R "exp", R "c0"]
                       , .callI64 (R "oe4") "tlean_k_alloc_e" [R "st", R "c3", R "oe3", R "kh3", R "c0"]
                       , .callI64 (R "oe5") "tlean_k_alloc_e" [R "st", R "c3", R "oe4", R "kf", R "c0"]
                       , .callI64 (R "oe6") "tlean_k_alloc_e" [R "st", R "c3", R "oe5", R "kg", R "c0"]
                       ])
                  ]
                  (R "oe6")
                  -- congrArg f h
                  [ .ifI64 (R "r_ca") (R "sCA")
                      [ .ops
                          ([ .callI64 (R "bm4") "tlean_surf_bump" [R "st"]
                           , .callI64 (R "ckf") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                           , .callI64 (R "fty") "tlean_k_infer_type" [R "st", R "ckf", R "f32"]
                           , .callI64 (R "ftyw") "tlean_k_whnf" [R "st", R "fty", R "f32"]
                           ] ++
                           stLoadSPArr (R "ca_a") OFF_E_A (R "ftyw") 70 ++
                           stLoadSPArr (R "ca_b0") OFF_E_B (R "ftyw") 80 ++
                           [ .callI64 (R "eb0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                           , .callI64 (R "ca_b") "tlean_k_e_inst" [R "st", R "ca_b0", R "eb0", R "c0", R "f32"]
                           , .callI64 (R "cu") "tlean_surf_sort_level" [R "st", R "ca_a"]
                           , .callI64 (R "cv") "tlean_surf_sort_level" [R "st", R "ca_b"]
                           , .callI64 (R "ckh") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                           , .callI64 (R "chty") "tlean_k_infer_type" [R "st", R "ckh", R "f32"]
                           , .callI64 (R "chtyw") "tlean_k_whnf" [R "st", R "chty", R "f32"]
                           ] ++
                           stLoadSPArr (R "ceq1") OFF_E_A (R "chtyw") 90 ++
                           stLoadSPArr (R "ca2") OFF_E_B (R "chtyw") 100 ++
                           stLoadSPArr (R "ca1") OFF_E_B (R "ceq1") 110 ++
                           [ .constI64 (R "cCA") SCID_CONGR_ARG
                           , .callI64 (R "upv") "tlean_k_pool_cons" [R "st", R "cv", R "c0"]
                           , .callI64 (R "upuv") "tlean_k_pool_cons" [R "st", R "cu", R "upv"]
                           , .callI64 (R "eca") "tlean_k_alloc_e" [R "st", R "c2", R "cCA", R "upuv", R "c0"]
                           , .callI64 (R "ca_1") "tlean_k_alloc_e" [R "st", R "c3", R "eca", R "ca_a", R "c0"]
                           , .callI64 (R "ca_2") "tlean_k_alloc_e" [R "st", R "c3", R "ca_1", R "ca_b", R "c0"]
                           , .callI64 (R "ca_3") "tlean_k_alloc_e" [R "st", R "c3", R "ca_2", R "ca1", R "c0"]
                           , .callI64 (R "ca_4") "tlean_k_alloc_e" [R "st", R "c3", R "ca_3", R "ca2", R "c0"]
                           , .callI64 (R "ca_5") "tlean_k_alloc_e" [R "st", R "c3", R "ca_4", R "ckf", R "c0"]
                           , .callI64 (R "ca_6") "tlean_k_alloc_e" [R "st", R "c3", R "ca_5", R "ckh", R "c0"]
                           ])
                      ]
                      (R "ca_6")
                      -- Quot.mk r a
                      [ .ifI64 (R "r_qm") (R "sQM")
                          [ .ops
                              [ .callI64 (R "bm5") "tlean_surf_bump" [R "st"]
                              , .callI64 (R "rk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                              , .callI64 (R "rv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                              , .cmpi64 (R "rk1") .eq (R "rk") (R "c1")
                              , .cmpi64 (R "rveq") .eq (R "rv") (R "hEQ")
                              , .andi1 (R "is_qeq") (R "rk1") (R "rveq")
                              ]
                          , .ifI64 (R "rqm2") (R "is_qeq")
                              [ .ops
                                  [ .callI64 (R "bm5b") "tlean_surf_bump" [R "st"]
                                  , .callI64 (R "qka") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                                  , .callI64 (R "qa") "tlean_k_infer_type" [R "st", R "qka", R "f32"]
                                  , .callI64 (R "qu") "tlean_surf_sort_level" [R "st", R "qa"]
                                  , .callI64 (R "qup") "tlean_k_pool_cons" [R "st", R "qu", R "c0"]
                                  , .constI64 (R "cEq") SCID_EQ
                                  , .callI64 (R "eeqc") "tlean_k_alloc_e" [R "st", R "c2", R "cEq", R "qup", R "c0"]
                                  , .callI64 (R "qkr") "tlean_k_alloc_e" [R "st", R "c3", R "eeqc", R "qa", R "c0"]
                                  , .constI64 (R "cQM") SCID_QUOT_MK
                                  , .callI64 (R "eqmc") "tlean_k_alloc_e" [R "st", R "c2", R "cQM", R "qup", R "c0"]
                                  , .callI64 (R "qm1") "tlean_k_alloc_e" [R "st", R "c3", R "eqmc", R "qa", R "c0"]
                                  , .callI64 (R "qm2") "tlean_k_alloc_e" [R "st", R "c3", R "qm1", R "qkr", R "c0"]
                                  , .callI64 (R "qm3") "tlean_k_alloc_e" [R "st", R "c3", R "qm2", R "qka", R "c0"]
                                  ]
                              ]
                              (R "qm3")
                              [ .ops
                                  ([ .callI64 (R "qkr2") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                                   , .callI64 (R "qrty") "tlean_k_infer_type" [R "st", R "qkr2", R "f32"]
                                   , .callI64 (R "qrtyw") "tlean_k_whnf" [R "st", R "qrty", R "f32"]
                                   ] ++
                                   stLoadSPArr (R "qa2") OFF_E_A (R "qrtyw") 120 ++
                                   [ .callI64 (R "qu2") "tlean_surf_sort_level" [R "st", R "qa2"]
                                   , .callI64 (R "qka2") "tlean_surf_parse_atom" [R "st", R "qa2", R "d1"]
                                   , .callI64 (R "qup2") "tlean_k_pool_cons" [R "st", R "qu2", R "c0"]
                                   , .constI64 (R "cQM2") SCID_QUOT_MK
                                   , .callI64 (R "eqmc2") "tlean_k_alloc_e" [R "st", R "c2", R "cQM2", R "qup2", R "c0"]
                                   , .callI64 (R "qm21") "tlean_k_alloc_e" [R "st", R "c3", R "eqmc2", R "qa2", R "c0"]
                                   , .callI64 (R "qm22") "tlean_k_alloc_e" [R "st", R "c3", R "qm21", R "qkr2", R "c0"]
                                   , .callI64 (R "qm23") "tlean_k_alloc_e" [R "st", R "c3", R "qm22", R "qka2", R "c0"]
                                   ])
                              ]
                              (R "qm23")
                          ]
                          (R "rqm2")
                          -- Quot.lift f h q
                          [ .ifI64 (R "r_ql") (R "sQL")
                              [ .ops
                                  ([ .callI64 (R "bm6") "tlean_surf_bump" [R "st"]
                                   , .callI64 (R "qlf") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                                   , .callI64 (R "qlfty") "tlean_k_infer_type" [R "st", R "qlf", R "f32"]
                                   , .callI64 (R "qlftyw") "tlean_k_whnf" [R "st", R "qlfty", R "f32"]
                                   ] ++
                                   stLoadSPArr (R "ql_b0") OFF_E_B (R "qlftyw") 130 ++
                                   [ .callI64 (R "eb0_2") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                                   , .callI64 (R "eb1_2") "tlean_k_alloc_e" [R "st", R "c0", R "c1", R "c0", R "c0"]
                                   , .callI64 (R "eb2_2") "tlean_k_alloc_e" [R "st", R "c0", R "c2", R "c0", R "c0"]
                                   , .callI64 (R "ql_b") "tlean_k_e_inst" [R "st", R "ql_b0", R "eb0_2", R "c0", R "f32"]
                                   , .callI64 (R "qlv") "tlean_surf_sort_level" [R "st", R "ql_b"]
                                   ] ++
                                   stLoadSP (R "pos_h") S_POS 140 ++
                                   [ .callI64 (R "sk1") "tlean_surf_skip_atom" [R "st"]
                                   , .callI64 (R "qlq") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                                   ] ++
                                   stLoadSP (R "pos_end") S_POS 150 ++
                                   [ .callI64 (R "qlqty") "tlean_k_infer_type" [R "st", R "qlq", R "f32"]
                                   , .callI64 (R "qlqtyw") "tlean_k_whnf" [R "st", R "qlqty", R "f32"]
                                   ] ++
                                   stLoadSPArr (R "qhd1") OFF_E_A (R "qlqtyw") 160 ++
                                   stLoadSPArr (R "ql_r") OFF_E_B (R "qlqtyw") 170 ++
                                   stLoadSPArr (R "qhd2") OFF_E_A (R "qhd1") 180 ++
                                   stLoadSPArr (R "ql_a") OFF_E_B (R "qhd1") 190 ++
                                   stLoadSPArr (R "ql_ulvs") OFF_E_B (R "qhd2") 200 ++
                                   stLoadSPArr (R "qlu") OFF_P_VAL (R "ql_ulvs") 210 ++
                                   -- Build hExp = forall (a : ql_a) (b : lift 1 ql_a) (_ : lift 2 ql_r b1 b0), Eq v (lift 3 ql_b) (lift 3 qlf b2) (lift 3 qlf b1)
                                   [ .callI64 (R "a_l1") "tlean_k_e_lift" [R "st", R "ql_a", R "c0", R "c1", R "f32"]
                                   , .callI64 (R "r_l2") "tlean_k_e_lift" [R "st", R "ql_r", R "c0", R "c2", R "f32"]
                                   , .callI64 (R "b_l3") "tlean_k_e_lift" [R "st", R "ql_b", R "c0", R "c3", R "f32"]
                                   , .callI64 (R "f_l3") "tlean_k_e_lift" [R "st", R "qlf", R "c0", R "c3", R "f32"]
                                   , .callI64 (R "r1") "tlean_k_alloc_e" [R "st", R "c3", R "r_l2", R "eb1_2", R "c0"]
                                   , .callI64 (R "r10") "tlean_k_alloc_e" [R "st", R "c3", R "r1", R "eb0_2", R "c0"]
                                   , .callI64 (R "f2") "tlean_k_alloc_e" [R "st", R "c3", R "f_l3", R "eb2_2", R "c0"]
                                   , .callI64 (R "f1") "tlean_k_alloc_e" [R "st", R "c3", R "f_l3", R "eb1_2", R "c0"]
                                   , .constI64 (R "cEq2") SCID_EQ
                                   , .callI64 (R "vp") "tlean_k_pool_cons" [R "st", R "qlv", R "c0"]
                                   , .callI64 (R "eeq2") "tlean_k_alloc_e" [R "st", R "c2", R "cEq2", R "vp", R "c0"]
                                   , .callI64 (R "eqb1") "tlean_k_alloc_e" [R "st", R "c3", R "eeq2", R "b_l3", R "c0"]
                                   , .callI64 (R "eqb2") "tlean_k_alloc_e" [R "st", R "c3", R "eqb1", R "f2", R "c0"]
                                   , .callI64 (R "eqb3") "tlean_k_alloc_e" [R "st", R "c3", R "eqb2", R "f1", R "c0"]
                                   , .callI64 (R "he0") "tlean_k_alloc_e" [R "st", R "c5", R "r10", R "eqb3", R "c0"]
                                   , .callI64 (R "he1") "tlean_k_alloc_e" [R "st", R "c5", R "a_l1", R "he0", R "c0"]
                                   , .callI64 (R "hexp") "tlean_k_alloc_e" [R "st", R "c5", R "ql_a", R "he1", R "c0"]
                                   ] ++
                                   stStoreSP S_POS (R "pos_h") 220 ++
                                   [ .callI64 (R "qlh") "tlean_surf_parse_atom" [R "st", R "hexp", R "d1"] ] ++
                                   stStoreSP S_POS (R "pos_end") 230 ++
                                   [ .constI64 (R "cQL") SCID_QUOT_LIFT
                                   , .callI64 (R "uvp") "tlean_k_pool_cons" [R "st", R "qlu", R "vp"]
                                   , .callI64 (R "eqlc") "tlean_k_alloc_e" [R "st", R "c2", R "cQL", R "uvp", R "c0"]
                                   , .callI64 (R "ql1") "tlean_k_alloc_e" [R "st", R "c3", R "eqlc", R "ql_a", R "c0"]
                                   , .callI64 (R "ql2") "tlean_k_alloc_e" [R "st", R "c3", R "ql1", R "ql_r", R "c0"]
                                   , .callI64 (R "ql3") "tlean_k_alloc_e" [R "st", R "c3", R "ql2", R "ql_b", R "c0"]
                                   , .callI64 (R "ql4") "tlean_k_alloc_e" [R "st", R "c3", R "ql3", R "qlf", R "c0"]
                                   , .callI64 (R "ql5") "tlean_k_alloc_e" [R "st", R "c3", R "ql4", R "qlh", R "c0"]
                                   , .callI64 (R "ql6") "tlean_k_alloc_e" [R "st", R "c3", R "ql5", R "qlq", R "c0"]
                                   ])
                              ]
                              (R "ql6")
                              -- Prod a b
                              [ .ifI64 (R "r_pr") (R "sPR")
                                  [ .ops
                                      ([ .callI64 (R "bm7") "tlean_surf_bump" [R "st"]
                                       , .callI64 (R "pa1") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                                       , .callI64 (R "pa2") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                                       , .callI64 (R "psu") "tlean_surf_sort_level" [R "st", R "pa1"]
                                       , .callI64 (R "psv") "tlean_surf_sort_level" [R "st", R "pa2"]
                                       ] ++
                                       stLoadSPArr (R "pu_in") OFF_U_A (R "psu") 240 ++
                                       stLoadSPArr (R "pv_in") OFF_U_A (R "psv") 250 ++
                                       [ .callI64 (R "pvp") "tlean_k_pool_cons" [R "st", R "pv_in", R "c0"]
                                       , .callI64 (R "puvp") "tlean_k_pool_cons" [R "st", R "pu_in", R "pvp"]
                                       , .constI64 (R "cPR") SCID_PROD
                                       , .callI64 (R "epr") "tlean_k_alloc_e" [R "st", R "c2", R "cPR", R "puvp", R "c0"]
                                       , .callI64 (R "pr1") "tlean_k_alloc_e" [R "st", R "c3", R "epr", R "pa1", R "c0"]
                                       , .callI64 (R "pr2") "tlean_k_alloc_e" [R "st", R "c3", R "pr1", R "pa2", R "c0"]
                                       ])
                                  ]
                                  (R "pr2")
                                  -- Implicit/instance app chain vs Normal app chain
                                  [ .ops
                                      ([ .constI64 (R "c2048p") S_SYM_CAP
                                       , .constI64 (R "nfp") 9999999
                                       , .callI64 (R "lidx_p") "tlean_surf_lookup_loc" [R "st", R "v0"]
                                       ] ++
                                       stLoadSP (R "pos_p") S_POS 1830 ++
                                       stLoadSPArr (R "soff_p") OFF_S_TOK_SOFF (R "pos_p") 1835 ++
                                       stLoadSPArr (R "slen_p") OFF_S_TOK_SLEN (R "pos_p") 1840 ++
                                       [ .callI64 (R "si_p") "tlean_surf_lookup_sym_open" [R "st", R "v0", R "soff_p", R "slen_p"]
                                       , .cmpi64 (R "noloc_p") .eq (R "lidx_p") (R "nfp")
                                       , .cmpi64 (R "hassy_p") .ult (R "si_p") (R "nfp")
                                       , .selectI64 (R "safe_si") (R "hassy_p") (R "si_p") (R "c0")
                                       ] ++
                                       stLoadSPArr (R "cid_p") OFF_S_SYM_CID (R "safe_si") 1250 ++
                                       [ .cmpi64 (R "cidlt_p") .ult (R "cid_p") (R "c2048p")
                                       , .selectI64 (R "safe_cidp") (R "cidlt_p") (R "cid_p") (R "c0")
                                       ] ++
                                       stLoadSPArr (R "sbi_p") OFF_S_SYM_BINFO (R "safe_cidp") 1260 ++
                                       stLoadSPArr (R "sna_p") OFF_S_SYM_NARGS (R "safe_cidp") 1270 ++
                                       [ .cmpi64 (R "hasbi_p") .ugt (R "sbi_p") (R "c0")
                                       , .andi1 (R "di1") (R "chk_sp") (R "noloc_p")
                                       , .andi1 (R "di2") (R "hassy_p") (R "cidlt_p")
                                       , .andi1 (R "di3") (R "di1") (R "di2")
                                       , .andi1 (R "do_imp_ap") (R "di3") (R "hasbi_p")
                                       ])
                                  , .ifI64 (R "r_iap") (R "do_imp_ap")
                                      [ .ops
                                          (stStoreSP S_NO_IMPL (R "c1") 1280 ++
                                           [ .callI64 (R "hd_sp") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"] ] ++
                                           stLoadSP (R "callStart") S_NMVAR 3950 ++
                                           stStoreSP S_NO_IMPL (R "c0") 1285 ++
                                           [ .callI64 (R "hd_ty") "tlean_surf_infer_m" [R "st", R "hd_sp", R "f32"] ])
                                      , .whileStmts "iap" [R "c0", R "hd_sp", R "hd_ty", R "c1"]
                                          [R "bi_i", R "cur", R "cur_ty", R "go"]
                                          [ .cmpi64 (R "go1") .eq (R "go") (R "c1")
                                          , .cmpi64 (R "lt64") .ult (R "bi_i") (R "c64")
                                          , .andi1 (R "iap_go") (R "go1") (R "lt64")
                                          ]
                                          (R "iap_go")
                                          [R "bbi_i", R "bcur", R "bcur_ty", R "bgo"]
                                          [ .ops
                                              ([ .cmpi64 (R "in_n") .ult (R "bbi_i") (R "sna_p")
                                               , .shli64 (R "sh_i") (R "bbi_i") (R "c1")
                                               , .shrui64 (R "sh_v") (R "sbi_p") (R "sh_i")
                                               , .andi64 (R "raw_bi") (R "sh_v") (R "c3")
                                               , .selectI64 (R "bi_v") (R "in_n") (R "raw_bi") (R "c0")
                                               , .cmpi64 (R "bi1") .eq (R "bi_v") (R "c1")
                                               , .cmpi64 (R "bi2") .eq (R "bi_v") (R "c2")
                                               , .ori1 (R "is_im") (R "bi1") (R "bi2")
                                               , .cmpi64 (R "has_ty") .ugt (R "bcur_ty") (R "c0")
                                               , .constI64 (R "c4_s") 4
                                               , .mulI64 (R "slot0") (R "depth") (R "c4_s")
                                               , .addi64 (R "slot1") (R "slot0") (R "c1")
                                               , .addi64 (R "slot2") (R "slot0") (R "c2")
                                               ] ++
                                               [ .callI64 (R "ctw") "tlean_k_whnf" [R "st", R "bcur_ty", R "f32"] ] ++
                                               stLoadSPArr (R "ct_tg") OFF_E_TAG (R "ctw") 1300 ++
                                               stLoadSPArr (R "ct_dom") OFF_E_A (R "ctw") 1310 ++
                                               stLoadSPArr (R "ct_cod") OFF_E_B (R "ctw") 1320 ++
                                               [ .cmpi64 (R "ct_pi0") .eq (R "ct_tg") (R "c5")
                                               , .andi1 (R "ct_pi") (R "has_ty") (R "ct_pi0")
                                               , .andi1 (R "implicitPi") (R "is_im") (R "ct_pi")
                                               , .constI64 (R "lpNamed") 30
                                               , .constI64 (R "rpNamed") 31
                                               , .constI64 (R "assignNamed") 38
                                               , .callI64 (R "nextNamed") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                               , .cmpi64 (R "parenNamed") .eq (R "nextNamed") (R "lpNamed")
                                               , .andi1 (R "maybeNamed") (R "implicitPi") (R "parenNamed")
                                               ])
                                          , .ifI64 (R "namedArg") (R "maybeNamed")
                                              [ .ops
                                                  (stLoadSPArr (R "binderName") OFF_E_C (R "ctw") 1325 ++
                                                   [ .callI64 (R "argName") "tlean_surf_peek_val_at" [R "st", R "c1"]
                                                   , .callI64 (R "argKind") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                                                   , .callI64 (R "argSep") "tlean_surf_peek_kind_at" [R "st", R "c2"]
                                                   , .cmpi64 (R "idNamed") .eq (R "argKind") (R "c1")
                                                   , .cmpi64 (R "sepNamed") .eq (R "argSep") (R "assignNamed")
                                                   , .cmpi64 (R "sameNamed") .eq (R "argName") (R "binderName")
                                                   , .cmpi64 (R "hasName") .ugt (R "binderName") (R "c0")
                                                   , .andi1 (R "matchesNamed") (R "sameNamed") (R "hasName")
                                                   , .andi1 (R "syntaxNamed") (R "idNamed") (R "sepNamed")
                                                   , .andi1 (R "acceptNamed") (R "matchesNamed") (R "syntaxNamed")
                                                   , .selectI64 (R "isNamed") (R "acceptNamed") (R "c1") (R "c0") ]) ]
                                              (R "isNamed") [] (R "c0")
                                          , .ops [ .cmpi64 (R "insertImplicit") .eq (R "namedArg") (R "c0")
                                                 , .andi1 (R "do_mv") (R "implicitPi") (R "insertImplicit") ]
                                          , .ifI64 (R "iap_step") (R "do_mv")
                                              [ .ops
                                                  ([ .selectI64 (R "iflg") (R "bi2") (R "c1") (R "c0")
                                                   , .callI64 (R "mv") "tlean_surf_mvar_alloc" [R "st", R "ct_dom", R "iflg"]
                                                   , .callI64 (R "nc_mv") "tlean_k_alloc_e" [R "st", R "c3", R "bcur", R "mv", R "c0"]
                                                   , .callI64 (R "nty_mv") "tlean_k_e_inst" [R "st", R "ct_cod", R "mv", R "c0", R "f32"]
                                                   , .addi64 (R "nbi_mv") (R "bbi_i") (R "c1")
                                                   ] ++
                                                   stStoreSPArr OFF_S_IAP_SCRATCH (R "slot0") (R "nty_mv") 1330 ++
                                                   stStoreSPArr OFF_S_IAP_SCRATCH (R "slot1") (R "nbi_mv") 1340 ++
                                                   stStoreSPArr OFF_S_IAP_SCRATCH (R "slot2") (R "c1") 1350)
                                              ]
                                              (R "nc_mv")
                                              [ .ops
                                                  [ .callI64 (R "pk_i") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                                  , .callI64 (R "cs_i") "tlean_surf_can_start_atom" [R "pk_i"]
                                                  , .cmpi64 (R "has_arg") .eq (R "cs_i") (R "c1")
                                                  ]
                                              , .ifI64 (R "iap_arg") (R "has_arg")
                                                  [ .ops
                                                      [ .cmpi64 (R "has_ex_ip") .ugt (R "exp") (R "c0")
                                                      , .andi1 (R "positionalPi") (R "ct_pi") (R "insertImplicit")
                                                      , .andi1 (R "chk_ep_ip") (R "positionalPi") (R "has_ex_ip")
                                                      , .constI64 (R "nf_ep") 9999999
                                                      , .selectI64 (R "adom_raw") (R "ct_pi") (R "ct_dom") (R "c0")
                                                      ]
                                                  , .ifI64 (R "adom_fb") (R "ct_pi")
                                                      [ .ops [ .callI64 (R "adom_fb_z") "tlean_surf_zonk" [R "st", R "ct_dom", R "f32"] ] ]
                                                      (R "adom_fb_z") [] (R "adom_raw")
                                                  , .ifI64 (R "adom_z") (R "chk_ep_ip")
                                                      [ .ops
                                                          ([ .callI64 (R "expw_ip") "tlean_surf_zonk" [R "st", R "exp", R "f32"] ] ++
                                                           stLoadSPArr (R "exptg_ip") OFF_E_TAG (R "expw_ip") 3400 ++
                                                           [ .cmpi64 (R "exp_ispi") .eq (R "exptg_ip") (R "c5")
                                                           , .selectI64 (R "exp_npi_i") (R "exp_ispi") (R "c0") (R "c1")
                                                           , .cmpi64 (R "exp_npi") .eq (R "exp_npi_i") (R "c1")
                                                           , .callI64 (R "hmv_dom") "tlean_surf_has_mvar" [R "st", R "ct_dom", R "nf_ep", R "f32"]
                                                           , .cmpi64 (R "dom_hmv") .eq (R "hmv_dom") (R "c1")
                                                           , .andi1 (R "do_ep_ip") (R "exp_npi") (R "dom_hmv")
                                                           ])
                                                      , .ifI64 (R "r_ep_ip") (R "do_ep_ip")
                                                          [ .ops [ .callI64 (R "eProp_ep") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"] ]
                                                          , .whileI64 "ep_pl" [R "ctw", R "c0"]
                                                              [R "ep_c", R "ep_i"]
                                                              (stLoadSPArr (R "eptg") OFF_E_TAG (R "ep_c") 3404 ++
                                                               [ .cmpi64 (R "ep_pi") .eq (R "eptg") (R "c5")
                                                               , .constI64 (R "c8_ep") 8
                                                               , .cmpi64 (R "ep_lt") .ult (R "ep_i") (R "c8_ep")
                                                               , .andi1 (R "ep_go") (R "ep_pi") (R "ep_lt")
                                                               ])
                                                              (R "ep_go")
                                                              [R "bep_c", R "bep_i"]
                                                              (stLoadSPArr (R "bep_cod") OFF_E_B (R "bep_c") 3408 ++
                                                               [ .callI64 (R "nepc") "tlean_k_e_inst" [R "st", R "bep_cod", R "eProp_ep", R "c0", R "f32"]
                                                               , .addi64 (R "bepi1") (R "bep_i") (R "c1")
                                                               ])
                                                              [R "nepc", R "bepi1"]
                                                          , .ops
                                                              [ .callI64 (R "hmv_ret") "tlean_surf_has_mvar" [R "st", (.proj "ep_pl" 0), R "nf_ep", R "f32"]
                                                              , .cmpi64 (R "ret_hmv") .eq (R "hmv_ret") (R "c1")
                                                              ]
                                                          , .ifI64 (R "r_uep") (R "ret_hmv")
                                                              [ .ops [ .callI64 (R "uok_ep") "tlean_surf_unify" [R "st", (.proj "ep_pl" 0), R "exp", R "f32"] ] ]
                                                              (R "c1") [] (R "c0")
                                                          , .ops [ .callI64 (R "ct_dom_z") "tlean_surf_zonk" [R "st", R "ct_dom", R "f32"] ]
                                                          ]
                                                          (R "ct_dom_z") [] (R "adom_fb")
                                                      ]
                                                      (R "r_ep_ip") [] (R "adom_fb")
                                                  , .ifI64 (R "barg_i") (R "insertImplicit")
                                                      [ .ops [ .callI64 (R "posArg") "tlean_surf_parse_atom" [R "st", R "adom_z", R "d1"] ] ]
                                                      (R "posArg")
                                                      [ .ops
                                                          [ .callI64 (R "expectLP") "tlean_surf_expect" [R "st", R "lpNamed"]
                                                          , .callI64 (R "expectId") "tlean_surf_expect" [R "st", R "c1"]
                                                          , .callI64 (R "expectSep") "tlean_surf_expect" [R "st", R "assignNamed"]
                                                          , .callI64 (R "namedValue") "tlean_surf_parse_expr" [R "st", R "adom_z", R "d1"]
                                                          , .callI64 (R "expectRP") "tlean_surf_expect" [R "st", R "rpNamed"] ] ]
                                                      (R "namedValue")
                                                  , .ifI64 (R "barg_fin_i") (R "ct_pi")
                                                      [ .ops
                                                          [ .callI64 (R "bty_i") "tlean_surf_infer_m" [R "st", R "barg_i", R "f32"]
                                                          , .callI64 (R "uok_i") "tlean_surf_unify" [R "st", R "bty_i", R "ct_dom", R "f32"]
                                                          , .cmpi64 (R "ubad_i") .eq (R "uok_i") (R "c0")
                                                          ]
                                                      , .ifI64 (R "r_ub_i") (R "ubad_i")
                                                          [ .ops
                                                              [ .callI64 (R "bc_try_i") "tlean_surf_try_nat_cast" [R "st", R "barg_i", R "ct_dom"]
                                                              , .cmpi64 (R "bc_diff_i") .eq (R "bc_try_i") (R "barg_i")
                                                              ]
                                                          , .ifI64 (R "r_ub_i2") (R "bc_diff_i")
                                              [ .ops
                                                  ([ .callI64 (R "wantFn") "tlean_k_whnf" [R "st", R "ct_dom", R "f32"] ] ++
                                                   stLoadSPArr (R "wantTag") OFF_E_TAG (R "wantFn") 4400 ++
                                                   [ .cmpi64 (R "wantPi") .eq (R "wantTag") (R "c5") ])
                                              , .ifI64 (R "funArg") (R "wantPi")
                                                  [ .ops [ .callI64 (R "fnTyZ") "tlean_surf_zonk" [R "st", R "bty_i", R "f32"]
                                                         , .callI64 (R "fnTyWh") "tlean_k_whnf" [R "st", R "fnTyZ", R "f32"]
                                                         , .callI64 (R "converted") "tlean_surf_try_coe_fun" [R "st", R "barg_i", R "fnTyWh"]
                                                         , .cmpi64 (R "coerced") .ugt (R "converted") (R "c0") ]
                                                  , .ifI64 (R "fitsPi") (R "coerced")
                                                      [ .ops [ .callI64 (R "actualFn") "tlean_surf_infer_m" [R "st", R "converted", R "f32"]
                                                             , .callI64 (R "actualWh") "tlean_k_whnf" [R "st", R "actualFn", R "f32"] ]
                                                      , .ops (stLoadSPArr (R "actualTag") OFF_E_TAG (R "actualWh") 4410 ++
                                                              stLoadSPArr (R "actualDom") OFF_E_A (R "actualWh") 4420 ++
                                                              stLoadSPArr (R "actualCod") OFF_E_B (R "actualWh") 4430 ++
                                                              [ .cmpi64 (R "actualPi") .eq (R "actualTag") (R "c5") ])
                                                      , .ifI64 (R "fits") (R "actualPi")
                                                          [ .ops [ .callI64 (R "reducedCod") "tlean_k_whnf" [R "st", R "actualCod", R "f32"]
                                                                 , .callI64 (R "arrowTy") "tlean_k_alloc_e" [R "st", R "c5", R "actualDom", R "reducedCod", R "c0"]
                                                                 , .callI64 (R "matchArrow") "tlean_surf_unify" [R "st", R "arrowTy", R "wantFn", R "f32"] ] ]
                                                          (R "matchArrow") [] (R "c0")
                                                      ]
                                                      (R "fits") [] (R "c0")
                                                  , .ops [ .cmpi64 (R "validFn") .eq (R "fitsPi") (R "c1") ]
                                                  , .ifI64 (R "checkedFn") (R "validFn")
                                                      [] (R "converted")
                                                      [ .ops (stStoreSP S_ERR (R "c1") 4405) ] (R "c0")
                                                  ] (R "checkedFn")
                                                  [ .ops (stStoreSP S_ERR (R "c1") 1360) ] (R "c0")
                                              ]
                                              (R "funArg")
                                                              [ .ops
                                                                  [ .callI64 (R "bcty_i") "tlean_surf_infer_m" [R "st", R "bc_try_i", R "f32"]
                                                                  , .callI64 (R "uok_bci") "tlean_surf_unify" [R "st", R "bcty_i", R "ct_dom", R "f32"]
                                                                  , .cmpi64 (R "ubad_bci") .eq (R "uok_bci") (R "c0")
                                                                  ]
                                                              , .ifI64 (R "r_ub_bci") (R "ubad_bci")
                                                                  [ .ops (stStoreSP S_ERR (R "c1") 1362) ]
                                                                  (R "bc_try_i")
                                                                  []
                                                                  (R "bc_try_i")
                                                              ]
                                                              (R "r_ub_bci")
                                                          ]
                                                          (R "r_ub_i2")
                                                          []
                                                          (R "barg_i")
                                                      ]
                                                      (R "r_ub_i")
                                                      []
                                                      (R "barg_i")
                                                  , .ifI64 (R "currentFn") (R "ct_pi")
                                                      [] (R "bcur")
                                                      [ .ops
                                                          [ .callI64 (R "readyFn") "tlean_surf_resolve_insts_from" [R "st", R "callStart", R "c2"]
                                                          , .callI64 (R "valueFn") "tlean_surf_zonk" [R "st", R "bcur", R "f32"]
                                                          , .callI64 (R "typeFn") "tlean_surf_zonk" [R "st", R "ctw", R "f32"]
                                                          , .callI64 (R "function") "tlean_surf_try_coe_fun" [R "st", R "valueFn", R "typeFn"]
                                                          , .cmpi64 (R "isFunction") .ugt (R "function") (R "c0")
                                                          , .selectI64 (R "asFn") (R "isFunction") (R "function") (R "bcur") ] ]
                                                      (R "asFn")
                                                  , .ops [ .callI64 (R "nc_ag") "tlean_k_alloc_e" [R "st", R "c3", R "currentFn", R "barg_fin_i", R "c0"] ]
                                                  , .ifI64 (R "u_arg") (R "ct_pi")
                                                      [ .ops [ .callI64 (R "nty_ag") "tlean_k_e_inst" [R "st", R "ct_cod", R "barg_fin_i", R "c0", R "f32"] ] ]
                                                      (R "nty_ag")
                                                      [ .ops [ .callI64 (R "resultType") "tlean_surf_infer_m" [R "st", R "nc_ag", R "f32"] ] ]
                                                      (R "resultType")
                                                  , .ops
                                                       ([ .addi64 (R "nbi_ag") (R "bbi_i") (R "c1")
                                                       ] ++
                                                       stStoreSPArr OFF_S_IAP_SCRATCH (R "slot0") (R "u_arg") 1370 ++
                                                       stStoreSPArr OFF_S_IAP_SCRATCH (R "slot1") (R "nbi_ag") 1380 ++
                                                       stStoreSPArr OFF_S_IAP_SCRATCH (R "slot2") (R "c1") 1390)
                                                  ]
                                                  (R "nc_ag")
                                                  [ .ifI64 (R "r_ap_vol") (R "ct_pi")
                                                      [ .ops
                                                          ([ .constI64 (R "nf_apv") 9999999
                                                           , .constI64 (R "h_ap_v") (surfHashBytes [97, 117, 116, 111, 80, 97, 114, 97, 109])
                                                           , .constI64 (R "h_meas_v") (surfHashBytes [77, 101, 97, 115, 117, 114, 101, 84, 104, 101, 111, 114, 121, 46, 77, 101, 97, 115, 117, 114, 101])
                                                           , .constI64 (R "h_ms_v") (surfHashBytes [77, 101, 97, 115, 117, 114, 101, 84, 104, 101, 111, 114, 121, 46, 77, 101, 97, 115, 117, 114, 101, 83, 112, 97, 99, 101])
                                                           , .constI64 (R "h_msv_v") (surfHashBytes [77, 101, 97, 115, 117, 114, 101, 84, 104, 101, 111, 114, 121, 46, 77, 101, 97, 115, 117, 114, 101, 83, 112, 97, 99, 101, 46, 118, 111, 108, 117, 109, 101])
                                                           , .callI64 (R "ap_si_v") "tlean_surf_lookup_sym" [R "st", R "h_ap_v"]
                                                           , .callI64 (R "meas_si_v") "tlean_surf_lookup_sym" [R "st", R "h_meas_v"]
                                                           , .callI64 (R "ms_si_v") "tlean_surf_lookup_sym" [R "st", R "h_ms_v"]
                                                           , .callI64 (R "msv_si_v") "tlean_surf_lookup_sym" [R "st", R "h_msv_v"]
                                                           , .cmpi64 (R "v_ok1") .ult (R "ap_si_v") (R "nf_apv")
                                                           , .cmpi64 (R "v_ok2") .ult (R "meas_si_v") (R "nf_apv")
                                                           , .cmpi64 (R "v_ok3") .ult (R "ms_si_v") (R "nf_apv")
                                                           , .cmpi64 (R "v_ok4") .ult (R "msv_si_v") (R "nf_apv")
                                                           , .andi1 (R "v_oka") (R "v_ok1") (R "v_ok2")
                                                           , .andi1 (R "v_okb") (R "v_ok3") (R "v_ok4")
                                                           , .andi1 (R "v_ok_s") (R "v_oka") (R "v_okb")
                                                           ] ++
                                                           stLoadSPArr (R "dom_tg_v") OFF_E_TAG (R "ct_dom") 3412 ++
                                                           stLoadSPArr (R "dom_fn1_v") OFF_E_A (R "ct_dom") 3416 ++
                                                           [ .cmpi64 (R "d_is_a1") .eq (R "dom_tg_v") (R "c3")
                                                           , .selectI64 (R "s_fn1_v") (R "d_is_a1") (R "dom_fn1_v") (R "c0")
                                                           ] ++
                                                           stLoadSPArr (R "fn1_tg_v") OFF_E_TAG (R "s_fn1_v") 3420 ++
                                                           stLoadSPArr (R "fn1_hd_v") OFF_E_A (R "s_fn1_v") 3424 ++
                                                           stLoadSPArr (R "fn1_in_v") OFF_E_B (R "s_fn1_v") 3428 ++
                                                           [ .cmpi64 (R "fn1_is_a") .eq (R "fn1_tg_v") (R "c3")
                                                           , .selectI64 (R "s_hd1_v") (R "fn1_is_a") (R "fn1_hd_v") (R "c0")
                                                           , .selectI64 (R "s_in1_v") (R "fn1_is_a") (R "fn1_in_v") (R "c0")
                                                           ] ++
                                                           stLoadSPArr (R "hd1_tg_v") OFF_E_TAG (R "s_hd1_v") 3432 ++
                                                           stLoadSPArr (R "hd1_c_v") OFF_E_A (R "s_hd1_v") 3436 ++
                                                           stLoadSPArr (R "in_tg_v") OFF_E_TAG (R "s_in1_v") 3440 ++
                                                           stLoadSPArr (R "in_fn_v") OFF_E_A (R "s_in1_v") 3444 ++
                                                           [ .cmpi64 (R "in_is_a") .eq (R "in_tg_v") (R "c3")
                                                           , .selectI64 (R "s_ma_v") (R "in_is_a") (R "in_fn_v") (R "c0")
                                                           ] ++
                                                           stLoadSPArr (R "ma_tg_v") OFF_E_TAG (R "s_ma_v") 3448 ++
                                                           stLoadSPArr (R "ma_hd_v") OFF_E_A (R "s_ma_v") 3452 ++
                                                           stLoadSPArr (R "ma_el_v") OFF_E_B (R "s_ma_v") 3456 ++
                                                           [ .cmpi64 (R "ma_is_a") .eq (R "ma_tg_v") (R "c3")
                                                           , .selectI64 (R "s_mh_v") (R "ma_is_a") (R "ma_hd_v") (R "c0")
                                                           ] ++
                                                           stLoadSPArr (R "mh_tg_v") OFF_E_TAG (R "s_mh_v") 3460 ++
                                                           stLoadSPArr (R "mh_c_v") OFF_E_A (R "s_mh_v") 3464 ++
                                                           [ .selectI64 (R "s_ap_si") (R "v_ok_s") (R "ap_si_v") (R "c0")
                                                           , .selectI64 (R "s_me_si") (R "v_ok_s") (R "meas_si_v") (R "c0")
                                                           ] ++
                                                           stLoadSPArr (R "ap_cid_v") OFF_S_SYM_CID (R "s_ap_si") 3468 ++
                                                           stLoadSPArr (R "meas_cid_v") OFF_S_SYM_CID (R "s_me_si") 3472 ++
                                                           [ .cmpi64 (R "m_ap1") .eq (R "hd1_tg_v") (R "c2")
                                                           , .cmpi64 (R "m_ap2") .eq (R "hd1_c_v") (R "ap_cid_v")
                                                           , .cmpi64 (R "m_me1") .eq (R "mh_tg_v") (R "c2")
                                                           , .cmpi64 (R "m_me2") .eq (R "mh_c_v") (R "meas_cid_v")
                                                           , .andi1 (R "m_a1") (R "d_is_a1") (R "fn1_is_a")
                                                           , .andi1 (R "m_a2") (R "in_is_a") (R "ma_is_a")
                                                           , .andi1 (R "m_a3") (R "m_ap1") (R "m_ap2")
                                                           , .andi1 (R "m_a4") (R "m_me1") (R "m_me2")
                                                           , .andi1 (R "m_a12") (R "m_a1") (R "m_a2")
                                                           , .andi1 (R "m_a34") (R "m_a3") (R "m_a4")
                                                           , .andi1 (R "m_a14") (R "m_a12") (R "m_a34")
                                                           , .andi1 (R "do_ap_vol") (R "v_ok_s") (R "m_a14")
                                                           ])
                                                      , .ifI64 (R "r_apv_done") (R "do_ap_vol")
                                                          [ .ops
                                                              (stLoadSPArr (R "ms_cid_v") OFF_S_SYM_CID (R "ms_si_v") 3476 ++
                                                               stLoadSPArr (R "msv_cid_v") OFF_S_SYM_CID (R "msv_si_v") 3480 ++
                                                               [ .callI64 (R "el_ty_v") "tlean_surf_zonk" [R "st", R "ma_el_v", R "f32"]
                                                               , .callI64 (R "su_v") "tlean_surf_sort_level" [R "st", R "el_ty_v"]
                                                               ] ++
                                                               stLoadSPArr (R "sut_v") OFF_U_TAG (R "su_v") 3484 ++
                                                               stLoadSPArr (R "sua_v") OFF_U_A (R "su_v") 3488 ++
                                                               [ .cmpi64 (R "su1_v") .eq (R "sut_v") (R "c1")
                                                               , .selectI64 (R "u_v") (R "su1_v") (R "sua_v") (R "c0")
                                                               , .callI64 (R "up_v") "tlean_k_pool_cons" [R "st", R "u_v", R "c0"]
                                                               , .callI64 (R "ms_cls_v") "tlean_k_alloc_e" [R "st", R "c2", R "ms_cid_v", R "up_v", R "c0"]
                                                               , .callI64 (R "ms_g_v") "tlean_k_alloc_e" [R "st", R "c3", R "ms_cls_v", R "el_ty_v", R "c0"]
                                                               , .callI64 (R "ms_i_v") "tlean_surf_synth_inst" [R "st", R "ms_g_v", R "c0"]
                                                               , .cmpi64 (R "ms_i_ok") .ugt (R "ms_i_v") (R "c0")
                                                               ])
                                                          , .ifI64 (R "r_apv_ms") (R "ms_i_ok")
                                                              [ .ops
                                                                  ([ .callI64 (R "vol_fn_v") "tlean_k_alloc_e" [R "st", R "c2", R "msv_cid_v", R "up_v", R "c0"]
                                                                   , .callI64 (R "vol_1_v") "tlean_k_alloc_e" [R "st", R "c3", R "vol_fn_v", R "el_ty_v", R "c0"]
                                                                   , .callI64 (R "vol_v") "tlean_k_alloc_e" [R "st", R "c3", R "vol_1_v", R "ms_i_v", R "c0"]
                                                                   , .callI64 (R "vol_ty_v") "tlean_surf_infer_m" [R "st", R "vol_v", R "f32"]
                                                                   , .callI64 (R "uok_vol_v") "tlean_surf_unify" [R "st", R "vol_ty_v", R "fn1_in_v", R "f32"]
                                                                   , .callI64 (R "nty_v") "tlean_k_e_inst" [R "st", R "ct_cod", R "vol_v", R "c0", R "f32"]
                                                                   , .callI64 (R "nc_v") "tlean_k_alloc_e" [R "st", R "c3", R "bcur", R "vol_v", R "c0"]
                                                                   , .addi64 (R "nbi_v") (R "bbi_i") (R "c1")
                                                                   ] ++
                                                                   stStoreSPArr OFF_S_IAP_SCRATCH (R "slot0") (R "nty_v") 3492 ++
                                                                   stStoreSPArr OFF_S_IAP_SCRATCH (R "slot1") (R "nbi_v") 3496 ++
                                                                   stStoreSPArr OFF_S_IAP_SCRATCH (R "slot2") (R "c1") 3500)
                                                              ]
                                                              (R "nc_v")
                                                              [ .ops
                                                                  (stStoreSPArr OFF_S_IAP_SCRATCH (R "slot0") (R "bcur_ty") 3504 ++
                                                                   stStoreSPArr OFF_S_IAP_SCRATCH (R "slot1") (R "bbi_i") 3508 ++
                                                                   stStoreSPArr OFF_S_IAP_SCRATCH (R "slot2") (R "c0") 3512)
                                                              ]
                                                              (R "bcur")
                                                          ]
                                                          (R "r_apv_ms")
                                                          [ .ops
                                                              (stStoreSPArr OFF_S_IAP_SCRATCH (R "slot0") (R "bcur_ty") 3516 ++
                                                               stStoreSPArr OFF_S_IAP_SCRATCH (R "slot1") (R "bbi_i") 3520 ++
                                                               stStoreSPArr OFF_S_IAP_SCRATCH (R "slot2") (R "c0") 3524)
                                                          ]
                                                          (R "bcur")
                                                      ]
                                                      (R "r_apv_done")
                                                      [ .ops
                                                          (stStoreSPArr OFF_S_IAP_SCRATCH (R "slot0") (R "bcur_ty") 1400 ++
                                                           stStoreSPArr OFF_S_IAP_SCRATCH (R "slot1") (R "bbi_i") 1410 ++
                                                           stStoreSPArr OFF_S_IAP_SCRATCH (R "slot2") (R "c0") 1420)
                                                      ]
                                                      (R "bcur")
                                                  ]
                                                  (R "r_ap_vol")
                                              ]
                                              (R "iap_arg")
                                          , .ops
                                              (stLoadSPArr (R "f_cur_ty2") OFF_S_IAP_SCRATCH (R "slot0") 1430 ++
                                               stLoadSPArr (R "f_bi_i2") OFF_S_IAP_SCRATCH (R "slot1") 1440 ++
                                               stLoadSPArr (R "n_go") OFF_S_IAP_SCRATCH (R "slot2") 1450)
                                          ]
                                          [R "f_bi_i2", R "iap_step", R "f_cur_ty2", R "n_go"]
                                      , .ops [ .cmpi64 (R "has_exp_i") .ugt (R "exp") (R "c0") ]
                                      , .ifI64 (R "r_uex_i") (R "has_exp_i")
                                          [ .ops
                                              [ .callI64 (R "uok_ex") "tlean_surf_unify" [R "st", (.proj "iap" 2), R "exp", R "f32"]
                                              , .cmpi64 (R "ubad_ex") .eq (R "uok_ex") (R "c0")
                                              ]
                                          , .ifI64 (R "r_ub_ex") (R "ubad_ex")
                                          [ .ops
                                              [ .callI64 (R "readyEx") "tlean_surf_resolve_insts_from" [R "st", R "c0", R "c2"]
                                              , .callI64 (R "castEx") "tlean_surf_try_nat_cast" [R "st", (.proj "iap" 1), R "exp"]
                                              , .callI64 (R "castType") "tlean_surf_infer_m" [R "st", R "castEx", R "f32"]
                                              , .callI64 (R "matchEx") "tlean_surf_unify" [R "st", R "castType", R "exp", R "f32"]
                                              , .cmpi64 (R "fitsEx") .eq (R "matchEx") (R "c1") ]
                                          , .ifI64 (R "checkedEx") (R "fitsEx")
                                              [] (R "castEx")
                                              [ .ops (stStoreSP S_ERR (R "c1") 268) ] (R "c0")
                                          ]
                                          (R "checkedEx") [] (.proj "iap" 1)
                                          ]
                                          (R "r_ub_ex")
                                          []
                                          (.proj "iap" 1)
                                      ]
                                      (R "r_uex_i")
                                      [ .ops
                                          [ .constI64 (R "c30p") 30
                                          , .constI64 (R "c56p") 56
                                          , .constI64 (R "c57p") 57
                                          , .constI64 (R "c62p") 62
                                          , .constI64 (R "c65p") 65
                                          , .constI64 (R "c67p") 67
                                          , .cmpi64 (R "is_lpp") .eq (R "k0") (R "c30p")
                                          , .cmpi64 (R "is_byp") .eq (R "k0") (R "c56p")
                                          , .cmpi64 (R "is_ifp") .eq (R "k0") (R "c57p")
                                          , .cmpi64 (R "is_ntp") .eq (R "k0") (R "c62p")
                                          , .cmpi64 (R "is_lap") .eq (R "k0") (R "c65p")
                                          , .cmpi64 (R "is_ngp") .eq (R "k0") (R "c67p")
                                          , .ori1 (R "is_kwp1") (R "is_byp") (R "is_ifp")
                                          , .ori1 (R "is_kwp2") (R "is_ntp") (R "is_lap")
                                          , .ori1 (R "is_kwp3") (R "is_lpp") (R "is_ngp")
                                          , .ori1 (R "is_kwp0") (R "is_kwp1") (R "is_kwp2")
                                          , .ori1 (R "other_kwp") (R "is_kwp0") (R "is_kwp3")
                                      , .constI64 (R "braceStart") 32
                                      , .cmpi64 (R "isBrace") .eq (R "k0") (R "braceStart")
                                      , .ori1 (R "is_kwp") (R "other_kwp") (R "isBrace")
                                          , .selectI64 (R "fn_exp0") (R "has_a1") (R "c0") (R "exp")
                                          , .selectI64 (R "fn_exp") (R "is_kwp") (R "exp") (R "fn_exp0")
                                          , .callI64 (R "fn0") "tlean_surf_parse_atom" [R "st", R "fn_exp", R "d1"]
                                          ]
                                      , .whileStmts "ap" [R "fn0", R "c0", R "c1"]
                                          [R "cur", R "cnt", R "keep"]
                                          [ .callI64 (R "pk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .callI64 (R "cs") "tlean_surf_can_start_atom" [R "pk"]
                                          , .cmpi64 (R "cs1") .eq (R "cs") (R "c1")
                                          , .cmpi64 (R "clt") .ult (R "cnt") (R "c64")
                                          , .cmpi64 (R "kp1") .eq (R "keep") (R "c1")
                                          , .andi1 (R "go0") (R "cs1") (R "clt")
                                          , .andi1 (R "go") (R "go0") (R "kp1")
                                          ]
                                          (R "go")
                                          [R "bcur", R "bcnt", R "bkeep"]
                                          [ .ops
                                              ([ .callI64 (R "bfty") "tlean_surf_infer_m" [R "st", R "bcur", R "f32"]
                                               , .callI64 (R "bftyw") "tlean_k_whnf" [R "st", R "bfty", R "f32"]
                                               ] ++
                                               stLoadSPArr (R "btg") OFF_E_TAG (R "bftyw") 260 ++
                                               [ .constI64 (R "c10_ap") 10
                                               , .cmpi64 (R "ap_pi") .eq (R "btg") (R "c5")
                                               , .cmpi64 (R "ap_mv") .eq (R "btg") (R "c10_ap")
                                               , .ori1 (R "ap_fn") (R "ap_pi") (R "ap_mv")
                                               ])
                                          , .ifI64 (R "eff_cur") (R "ap_fn")
                                              []
                                              (R "bcur")
                                              [ .ops [ .callI64 (R "cf_fn") "tlean_surf_try_coe_fun" [R "st", R "bcur", R "bftyw"] ] ]
                                              (R "cf_fn")
                                          , .ops [ .cmpi64 (R "has_ec") .ugt (R "eff_cur") (R "c0") ]
                                          , .ifI64 (R "ncur_fin") (R "has_ec")
                                              [ .ops
                                                  ([ .callI64 (R "efty") "tlean_surf_infer_m" [R "st", R "eff_cur", R "f32"]
                                                   , .callI64 (R "eftyw") "tlean_k_whnf" [R "st", R "efty", R "f32"]
                                                   ] ++
                                                   stLoadSPArr (R "etg") OFF_E_TAG (R "eftyw") 265 ++
                                                   stLoadSPArr (R "bdom") OFF_E_A (R "eftyw") 270 ++
                                                   [ .cmpi64 (R "is_pi") .eq (R "etg") (R "c5")
                                                   , .cmpi64 (R "has_ex_ap") .ugt (R "exp") (R "c0")
                                                   , .andi1 (R "chk_ep_ap") (R "is_pi") (R "has_ex_ap")
                                                   , .constI64 (R "nf_ep_ap") 9999999
                                                   , .selectI64 (R "dom_raw") (R "is_pi") (R "bdom") (R "c0")
                                                   ])
                                              , .ifI64 (R "dom_fb") (R "is_pi")
                                                  [ .ops [ .callI64 (R "bdom_fb_z") "tlean_surf_zonk" [R "st", R "bdom", R "f32"] ] ]
                                                  (R "bdom_fb_z") [] (R "dom_raw")
                                              , .ifI64 (R "dom_z") (R "chk_ep_ap")
                                                  [ .ops
                                                      ([ .callI64 (R "expw_ap") "tlean_surf_zonk" [R "st", R "exp", R "f32"] ] ++
                                                       stLoadSPArr (R "exptg_ap") OFF_E_TAG (R "expw_ap") 3530 ++
                                                       [ .cmpi64 (R "exp_ispi_ap") .eq (R "exptg_ap") (R "c5")
                                                       , .selectI64 (R "exp_npi_api") (R "exp_ispi_ap") (R "c0") (R "c1")
                                                       , .cmpi64 (R "exp_npi_ap") .eq (R "exp_npi_api") (R "c1")
                                                       , .callI64 (R "hmv_dom_ap") "tlean_surf_has_mvar" [R "st", R "bdom", R "nf_ep_ap", R "f32"]
                                                       , .cmpi64 (R "dom_hmv_ap") .eq (R "hmv_dom_ap") (R "c1")
                                                       , .andi1 (R "do_ep_ap") (R "exp_npi_ap") (R "dom_hmv_ap")
                                                       ])
                                                  , .ifI64 (R "r_ep_ap") (R "do_ep_ap")
                                                      [ .ops [ .callI64 (R "eProp_ep_ap") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"] ]
                                                      , .whileI64 "ep_pl_ap" [R "eftyw", R "c0"]
                                                          [R "ep_c_ap", R "ep_i_ap"]
                                                          (stLoadSPArr (R "eptg_ap") OFF_E_TAG (R "ep_c_ap") 3534 ++
                                                           [ .cmpi64 (R "ep_pi_ap") .eq (R "eptg_ap") (R "c5")
                                                           , .constI64 (R "c8_ep_ap") 8
                                                           , .cmpi64 (R "ep_lt_ap") .ult (R "ep_i_ap") (R "c8_ep_ap")
                                                           , .andi1 (R "ep_go_ap") (R "ep_pi_ap") (R "ep_lt_ap")
                                                           ])
                                                          (R "ep_go_ap")
                                                          [R "bep_c_ap", R "bep_i_ap"]
                                                          (stLoadSPArr (R "bep_cod_ap") OFF_E_B (R "bep_c_ap") 3538 ++
                                                           [ .callI64 (R "nepc_ap") "tlean_k_e_inst" [R "st", R "bep_cod_ap", R "eProp_ep_ap", R "c0", R "f32"]
                                                           , .addi64 (R "bepi1_ap") (R "bep_i_ap") (R "c1")
                                                           ])
                                                          [R "nepc_ap", R "bepi1_ap"]
                                                      , .ops
                                                          [ .callI64 (R "hmv_ret_ap") "tlean_surf_has_mvar" [R "st", (.proj "ep_pl_ap" 0), R "nf_ep_ap", R "f32"]
                                                          , .cmpi64 (R "ret_hmv_ap") .eq (R "hmv_ret_ap") (R "c1")
                                                          ]
                                                      , .ifI64 (R "r_uep_ap") (R "ret_hmv_ap")
                                                          [ .ops [ .callI64 (R "uok_ep_ap") "tlean_surf_unify" [R "st", (.proj "ep_pl_ap" 0), R "exp", R "f32"] ] ]
                                                          (R "c1") [] (R "c0")
                                                      , .ops [ .callI64 (R "bdom_z") "tlean_surf_zonk" [R "st", R "bdom", R "f32"] ]
                                                      ]
                                                      (R "bdom_z") [] (R "dom_fb")
                                                  ]
                                                  (R "r_ep_ap") [] (R "dom_fb")
                                              , .ops [ .callI64 (R "barg") "tlean_surf_parse_atom" [R "st", R "dom_z", R "d1"] ]
                                              , .ifI64 (R "barg_fin") (R "is_pi")
                                                  [ .ops
                                                      [ .callI64 (R "bag_ty") "tlean_surf_infer_m" [R "st", R "barg", R "f32"]
                                                      , .callI64 (R "uok_ap") "tlean_surf_unify" [R "st", R "bag_ty", R "bdom", R "f32"]
                                                      , .cmpi64 (R "ubad_ap") .eq (R "uok_ap") (R "c0")
                                                      ]
                                                  , .ifI64 (R "barg_c") (R "ubad_ap")
                                                      [ .ops
                                                          [ .callI64 (R "bc_try") "tlean_surf_try_nat_cast" [R "st", R "barg", R "bdom"]
                                                          , .cmpi64 (R "bc_diff") .eq (R "bc_try") (R "barg")
                                                          ]
                                                      , .ifI64 (R "r_ub_ap") (R "bc_diff")
                                                          [ .ops (stStoreSP S_ERR (R "c1") 275) ]
                                                          (R "barg")
                                                          [ .ops
                                                              [ .callI64 (R "bcty") "tlean_surf_infer_m" [R "st", R "bc_try", R "f32"]
                                                              , .callI64 (R "uok_bc") "tlean_surf_unify" [R "st", R "bcty", R "bdom", R "f32"]
                                                              , .cmpi64 (R "ubad_bc") .eq (R "uok_bc") (R "c0")
                                                              ]
                                                          , .ifI64 (R "r_ub_bc") (R "ubad_bc")
                                                              [ .ops (stStoreSP S_ERR (R "c1") 276) ]
                                                              (R "bc_try")
                                                              []
                                                              (R "bc_try")
                                                          ]
                                                          (R "r_ub_bc")
                                                      ]
                                                      (R "r_ub_ap")
                                                      []
                                                      (R "barg")
                                                  ]
                                                  (R "barg_c")
                                                  []
                                                  (R "barg")
                                              , .ops [ .callI64 (R "ncur") "tlean_k_alloc_e" [R "st", R "c3", R "eff_cur", R "barg_fin", R "c0"] ]
                                              ]
                                              (R "ncur")
                                              []
                                              (R "bcur")
                                          , .ops
                                              [ .addi64 (R "bcnt1") (R "bcnt") (R "c1")
                                              , .selectI64 (R "nkeep") (R "has_ec") (R "c1") (R "c0")
                                              ]
                                          ]
                                          [R "ncur_fin", R "bcnt1", R "nkeep"]
                                      ]
                                      (.proj "ap" 0)
                                  ]
                                  (R "r_iap")
                              ]
                              (R "r_pr")
                          ]
                          (R "r_ql")
                      ]
                      (R "r_qm")
                  ]
                  (R "r_ca")
              ]
              (R "r_oe")
          ]
          (R "r_oi")
      ]
  }

/-- `@tlean_surf_parse_pow(%st, %exp, %depth) -> i64` -/
def lowerSurfParsePow : MLIRFunc :=
  { name := "tlean_surf_parse_pow"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c82") 82
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "lhs") "tlean_surf_parse_app" [R "st", R "exp", R "d1"]
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_pow") .eq (R "k0") (R "c82")
          ]
      , .ifI64 (R "res") (R "is_pow")
          [ .ops
              [ .callI64 (R "bm") "tlean_surf_bump" [R "st"]
              , .callI64 (R "rhs") "tlean_surf_parse_pow" [R "st", R "c0", R "d1"]
              , .callI64 (R "po") "tlean_surf_synth_hpow" [R "st", R "lhs", R "rhs", R "exp"]
              ]
          ]
          (R "po")
          []
          (R "lhs")
      ]
  }

/-- Elaborate one arithmetic step. A multiplicative operator consumes one power. -/
def lowerSurfArithmeticStep : MLIRFunc :=
  { name := "tlean_surf_arithmetic_step"
  , params := [(R "st", .ptr), (R "lhs", .i64), (R "lhs_pos_a", .i64),
               (R "op", .i64), (R "d1", .i64), (R "index", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "r_nop_k"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1
           , .constI64 (R "c2") 2, .constI64 (R "c3") 3
           , .constI64 (R "minus") 67, .constI64 (R "slash") 69, .constI64 (R "percent") 96
           , .cmpi64 (R "is_sb") .eq (R "op") (R "minus")
           , .cmpi64 (R "is_dv") .eq (R "op") (R "slash")
           , .cmpi64 (R "is_mod") .eq (R "op") (R "percent")
           , .callI64 (R "bmn") "tlean_surf_bump" [R "st"]
           , .constI64 (R "f32_n") 32
           , .constI64 (R "mv_bn") (S_MVAR_BASE - 1)
           , .constI64 (R "mv_en") (S_MVAR_BASE + S_MVAR_CAP)
           , .constI64 (R "sc_natn") SCID_NAT
           , .callI64 (R "ltyn") "tlean_surf_infer_m" [R "st", R "lhs", R "f32_n"]
           , .callI64 (R "ltyzn") "tlean_surf_zonk" [R "st", R "ltyn", R "f32_n"]
           , .callI64 (R "ltywn") "tlean_k_whnf" [R "st", R "ltyzn", R "f32_n"]
           ] ++
           stLoadSPArr (R "tg_n") OFF_E_TAG (R "ltywn") 50 ++
           stLoadSPArr (R "a_n") OFF_E_A (R "ltywn") 60 ++
           [ .cmpi64 (R "isc_n") .eq (R "tg_n") (R "c2")
           , .cmpi64 (R "ge_mvn") .ugt (R "a_n") (R "mv_bn")
           , .cmpi64 (R "lt_mvn") .ult (R "a_n") (R "mv_en")
           , .andi1 (R "is_mvn0") (R "ge_mvn") (R "lt_mvn")
           , .andi1 (R "is_mvn") (R "isc_n") (R "is_mvn0")
           , .cmpi64 (R "isn_n") .eq (R "a_n") (R "sc_natn")
           , .andi1 (R "is_nat_n0") (R "isc_n") (R "isn_n")
           , .ori1 (R "is_nat_n") (R "is_nat_n0") (R "is_mvn")
           , .selectI64 (R "rhsn_exp") (R "is_nat_n") (R "c0") (R "ltywn")
           ])
      , .ifI64 (R "rhsn") (R "is_sb")
          [ .ops [ .callI64 (R "subArg") "tlean_surf_parse_join" [R "st", R "rhsn_exp", R "d1"] ] ]
          (R "subArg")
          [ .ops [ .callI64 (R "factor") "tlean_surf_parse_pow" [R "st", R "rhsn_exp", R "d1"] ] ]
          (R "factor")
      , .ops
          ([ .constI64 (R "modCid") SCID_NAT_MOD
           , .callI64 (R "rtyn") "tlean_surf_infer_m" [R "st", R "rhsn", R "f32_n"]
           , .callI64 (R "rtyzn") "tlean_surf_zonk" [R "st", R "rtyn", R "f32_n"]
           , .callI64 (R "rtywn") "tlean_k_whnf" [R "st", R "rtyzn", R "f32_n"]
           ] ++
           stLoadSPArr (R "tg_rn") OFF_E_TAG (R "rtywn") 370 ++
           stLoadSPArr (R "a_rn") OFF_E_A (R "rtywn") 380 ++
           [ .cmpi64 (R "isc_rn") .eq (R "tg_rn") (R "c2")
           , .cmpi64 (R "ge_mvrn") .ugt (R "a_rn") (R "mv_bn")
           , .cmpi64 (R "lt_mvrn") .ult (R "a_rn") (R "mv_en")
           , .andi1 (R "is_mvrn0") (R "ge_mvrn") (R "lt_mvrn")
           , .andi1 (R "is_mvrn") (R "isc_rn") (R "is_mvrn0")
           , .cmpi64 (R "isn_rn") .eq (R "a_rn") (R "sc_natn")
           , .andi1 (R "is_nat_rn0") (R "isc_rn") (R "isn_rn")
           , .ori1 (R "rn_nat_or_mv") (R "is_nat_rn0") (R "is_mvrn")
           , .selectI64 (R "rn_nmv64") (R "rn_nat_or_mv") (R "c1") (R "c0")
           , .cmpi64 (R "r_nonnat_n") .eq (R "rn_nmv64") (R "c0")
           , .cmpi64 (R "r_nz_n") .ugt (R "rtywn") (R "c0")
           , .andi1 (R "re_n0") (R "is_nat_n") (R "r_nz_n")
           , .andi1 (R "can_retry") (R "re_n0") (R "r_nonnat_n")
           , .cmpi64 (R "at_first") .eq (R "index") (R "c0")
           , .andi1 (R "reparse_n") (R "can_retry") (R "at_first")
           ])
      , .ifI64 (R "lhs_nf") (R "reparse_n")
          [ .ops
              (stLoadSP (R "after_rhs_n") S_POS 390 ++
               stStoreSP S_POS (R "lhs_pos_a") 395 ++
               [ .callI64 (R "lhs_n2") "tlean_surf_parse_pow" [R "st", R "rtywn", R "d1"] ] ++
               stStoreSP S_POS (R "after_rhs_n") 400)
          ]
          (R "lhs_n2")
          []
          (R "lhs")
      , .ops
          [ .selectI64 (R "ty_nf") (R "reparse_n") (R "rtywn") (R "ltywn")
          , .selectI64 (R "rep_n64") (R "reparse_n") (R "c0") (R "c1")
          , .cmpi64 (R "not_rep_n") .eq (R "rep_n64") (R "c1")
          , .andi1 (R "use_nat_n") (R "is_nat_n") (R "not_rep_n")
          ]
      , .ifI64 (R "r_nop_k") (R "use_nat_n")
          [ .ops
              [ .constI64 (R "csub") SCID_NAT_SUB
              , .constI64 (R "cmul") SCID_NAT_MUL
              , .constI64 (R "cdiv") SCID_NAT_DIV
              , .selectI64 (R "noc1") (R "is_sb") (R "csub") (R "cmul")
              , .selectI64 (R "noc2") (R "is_dv") (R "cdiv") (R "noc1")
              , .selectI64 (R "natOp") (R "is_mod") (R "modCid") (R "noc2")
              , .callI64 (R "enop") "tlean_k_alloc_e" [R "st", R "c2", R "natOp", R "c0", R "c0"]
              , .callI64 (R "no1") "tlean_k_alloc_e" [R "st", R "c3", R "enop", R "lhs_nf", R "c0"]
              , .callI64 (R "no2") "tlean_k_alloc_e" [R "st", R "c3", R "no1", R "rhsn", R "c0"]
              ]
          ]
          (R "no2")
          [ .ifI64 (R "poly") (R "is_mod")
              [ .ops (stStoreSP S_ERR (R "c1") 420) ] (R "c0")
              [ .ops
              [ .constI64 (R "c_subc") SCID_SUB
              , .constI64 (R "c_mulc") SCID_MUL
              , .constI64 (R "c_divc") SCID_DIV
              , .selectI64 (R "pc_1") (R "is_sb") (R "c_subc") (R "c_mulc")
              , .selectI64 (R "pc_2") (R "is_dv") (R "c_divc") (R "pc_1")
              , .constI64 (R "c_subf") SCID_SUB_SUB
              , .constI64 (R "c_mulf") SCID_MUL_MUL
              , .constI64 (R "c_divf") SCID_DIV_DIV
              , .selectI64 (R "pf_1") (R "is_sb") (R "c_subf") (R "c_mulf")
              , .selectI64 (R "pf_2") (R "is_dv") (R "c_divf") (R "pf_1")
              , .callI64 (R "po2") "tlean_surf_synth_poly_op" [R "st", R "pc_2", R "pf_2", R "ty_nf", R "lhs_nf", R "rhsn", R "c1"]
              ]
              ] (R "po2")
          ]
          (R "poly")
      ]
  }

/-- Left-associative *, / and % between powers and addition. -/
def lowerSurfParseProduct : MLIRFunc :=
  { name := "tlean_surf_parse_product"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "chain" 0
  , stmts :=
      [ .ops
          (stLoadSP (R "start") S_POS 10 ++
           [ .constI64 (R "z") 0, .constI64 (R "one") 1
           , .constI64 (R "mul") 68, .constI64 (R "div") 69, .constI64 (R "rem") 96
           , .constI64 (R "scalar") 103
           , .callI64 (R "first") "tlean_surf_parse_pow" [R "st", R "exp", R "depth"]
           ])
      , .whileStmts "chain" [R "first", R "z"]
          [R "acc", R "i"]
          (stLoadSP (R "err") S_ERR 20 ++
           [ .callI64 (R "k") "tlean_surf_peek_kind_at" [R "st", R "z"]
           , .cmpi64 (R "m") .eq (R "k") (R "mul")
           , .cmpi64 (R "d") .eq (R "k") (R "div")
           , .cmpi64 (R "r") .eq (R "k") (R "rem")
           , .ori1 (R "md") (R "m") (R "d")
           , .ori1 (R "ordinary") (R "md") (R "r")
           , .cmpi64 (R "s") .eq (R "k") (R "scalar")
           , .ori1 (R "operator") (R "ordinary") (R "s")
           , .cmpi64 (R "ok") .eq (R "err") (R "z")
           , .andi1 (R "go") (R "ok") (R "operator")
           ])
          (R "go")
          [R "lhs", R "idx"]
          [ .ops [ .callI64 (R "op") "tlean_surf_peek_kind_at" [R "st", R "z"]
          , .cmpi64 (R "smul") .eq (R "op") (R "scalar")
          , .addi64 (R "j") (R "idx") (R "one") ]
      , .ifI64 (R "next") (R "smul")
          [ .ops [ .callI64 (R "skip") "tlean_surf_bump" [R "st"]
                 , .callI64 (R "rhs") "tlean_surf_parse_pow" [R "st", R "z", R "depth"]
                 , .constI64 (R "smulHash") (surfHashBytes [83, 77, 117, 108, 46, 115, 109, 117, 108])
                 , .constI64 (R "limit") 9999999, .constI64 (R "two") 2
                 , .callI64 (R "index") "tlean_surf_lookup_sym" [R "st", R "smulHash"]
                 , .cmpi64 (R "known") .ult (R "index") (R "limit") ]
          , .ifI64 (R "value") (R "known")
              [ .ops (stLoadSPArr (R "cid") OFF_S_SYM_CID (R "index") 30 ++
                      stLoadSPArr (R "nu") OFF_S_SYM_NUNIV (R "index") 40 ++
                      [ .callI64 (R "term") "tlean_surf_apply_implicit_const" [R "st", R "cid", R "nu", R "lhs", R "rhs", R "two"] ]) ]
              (R "term") [ .ops (stStoreSP S_ERR (R "one") 50) ] (R "z")
          ] (R "value")
          [ .ops [ .callI64 (R "arith") "tlean_surf_arithmetic_step" [R "st", R "lhs", R "start", R "op", R "depth", R "idx"] ] ]
          (R "arith")
      ]
          [R "next", R "j"]
      ]
  }

/-- Left associative lattice operators between additive and multiplicative precedence. -/
def lowerSurfLattice (fn child : String) (token hash : Nat) : MLIRFunc :=
  { name := fn
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64, ops := [], retVal := .proj "chain" 0
  , stmts :=
      [ .ops
          [ .constI64 (R "zero") 0, .constI64 (R "one") 1, .constI64 (R "two") 2
          , .constI64 (R "op") token, .constI64 (R "hash") hash
          , .constI64 (R "limit") S_SYM_CAP
          , .callI64 (R "first") child [R "st", R "exp", R "depth"] ]
      , .whileStmts "chain" [R "first"]
          [R "acc"]
          (stLoadSP (R "err") S_ERR 10 ++
           [ .callI64 (R "kind") "tlean_surf_peek_kind_at" [R "st", R "zero"]
           , .cmpi64 (R "same") .eq (R "kind") (R "op")
           , .cmpi64 (R "ok") .eq (R "err") (R "zero")
           , .andi1 (R "go") (R "ok") (R "same") ])
          (R "go") [R "lhs"]
          [ .ops
              [ .callI64 (R "skip") "tlean_surf_bump" [R "st"]
              , .callI64 (R "index") "tlean_surf_lookup_sym" [R "st", R "hash"]
              , .cmpi64 (R "known") .ult (R "index") (R "limit") ]
          , .ifI64 (R "next") (R "known")
              [ .ops
                  (stLoadSPArr (R "cid") OFF_S_SYM_CID (R "index") 20 ++
                   stLoadSPArr (R "nu") OFF_S_SYM_NUNIV (R "index") 30 ++
                   [ .constI64 (R "fuel") 32
                   , .callI64 (R "ty") "tlean_surf_infer_m" [R "st", R "lhs", R "fuel"]
                   , .callI64 (R "rhs") child [R "st", R "ty", R "depth"]
                   , .callI64 (R "term") "tlean_surf_apply_implicit_const"
                       [R "st", R "cid", R "nu", R "lhs", R "rhs", R "two"] ]) ]
              (R "term")
              [ .ops (stStoreSP S_ERR (R "one") 40) ] (R "zero")
          ] [R "next"]
      ]
  }

def lowerSurfMeet : MLIRFunc :=
  lowerSurfLattice "tlean_surf_parse_meet" "tlean_surf_parse_product" 98
    (surfHashBytes [77, 105, 110, 46, 109, 105, 110])

def lowerSurfJoin : MLIRFunc :=
  lowerSurfLattice "tlean_surf_parse_join" "tlean_surf_parse_meet" 99
    (surfHashBytes [77, 97, 120, 46, 109, 97, 120])

/-- `@tlean_surf_parse_add(%st, %exp, %depth) -> i64` -/
def lowerSurfParseAdd : MLIRFunc :=
  { name := "tlean_surf_parse_add"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c17") 17
           , .constI64 (R "c42") 42
           , .constI64 (R "c67") 67
           , .constI64 (R "c68") 68
           , .constI64 (R "c69") 69
           , .constI64 (R "c74") 74
           , .addi64 (R "d1") (R "depth") (R "c1")
           ] ++
           stLoadSP (R "lhs_pos_a") S_POS 5 ++
           [ .callI64 (R "first") "tlean_surf_parse_join" [R "st", R "exp", R "d1"] ])
      , .whileStmts "sumChain" [R "first", R "c0"]
          [R "sumAcc", R "step"]
          (stLoadSP (R "err") S_ERR 700 ++
           [ .callI64 (R "kind") "tlean_surf_peek_kind_at" [R "st", R "c0"]
           , .cmpi64 (R "plus") .eq (R "kind") (R "c42")
           , .cmpi64 (R "minus") .eq (R "kind") (R "c67")
           , .ori1 (R "operator") (R "plus") (R "minus")
           , .cmpi64 (R "ok") .eq (R "err") (R "c0")
           , .andi1 (R "go") (R "ok") (R "operator") ])
          (R "go")
          [R "lhs", R "idx"]
          [ .ops
              [ .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "is_pl") .eq (R "k0") (R "c42")
              , .addi64 (R "nextIdx") (R "idx") (R "c1") ]
          , .ifI64 (R "next") (R "is_pl")
              [ .ops
                  ([ .callI64 (R "bm") "tlean_surf_bump" [R "st"]
                   , .constI64 (R "f32_p") 32
                   , .constI64 (R "mv_bp") (S_MVAR_BASE - 1)
                   , .constI64 (R "mv_ep") (S_MVAR_BASE + S_MVAR_CAP)
                   , .constI64 (R "sc_natp") SCID_NAT
                   , .callI64 (R "ltyp") "tlean_surf_infer_m" [R "st", R "lhs", R "f32_p"]
                   , .callI64 (R "ltyzp") "tlean_surf_zonk" [R "st", R "ltyp", R "f32_p"]
                   , .callI64 (R "ltywp") "tlean_k_whnf" [R "st", R "ltyzp", R "f32_p"]
                   ] ++
                   stLoadSPArr (R "tg_p") OFF_E_TAG (R "ltywp") 30 ++
                   stLoadSPArr (R "a_p") OFF_E_A (R "ltywp") 40 ++
                   [ .cmpi64 (R "isc_p") .eq (R "tg_p") (R "c2")
                   , .cmpi64 (R "ge_mvp") .ugt (R "a_p") (R "mv_bp")
                   , .cmpi64 (R "lt_mvp") .ult (R "a_p") (R "mv_ep")
                   , .andi1 (R "is_mvp0") (R "ge_mvp") (R "lt_mvp")
                   , .andi1 (R "is_mvp") (R "isc_p") (R "is_mvp0")
                   , .cmpi64 (R "isn_p") .eq (R "a_p") (R "sc_natp")
                   , .andi1 (R "is_nat_p0") (R "isc_p") (R "isn_p")
                   , .ori1 (R "is_nat_p") (R "is_nat_p0") (R "is_mvp")
                   ])
              , .ifI64 (R "r_pl_kind") (R "is_nat_p")
                  [ .ops
                      [ .callI64 (R "k1") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                      , .callI64 (R "v1") "tlean_surf_peek_val_at" [R "st", R "c0"]
                      , .cmpi64 (R "is_n") .eq (R "k1") (R "c2")
                      , .cmpi64 (R "sm") .ult (R "v1") (R "c17")
                      , .callI64 (R "afterNum") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                      , .constI64 (R "percent") 96, .constI64 (R "caret") 82
                      , .cmpi64 (R "ml") .eq (R "afterNum") (R "c68")
                      , .cmpi64 (R "dv") .eq (R "afterNum") (R "c69")
                      , .cmpi64 (R "md") .eq (R "afterNum") (R "percent")
                      , .cmpi64 (R "pw") .eq (R "afterNum") (R "caret")
                      , .ori1 (R "md1") (R "ml") (R "dv")
                      , .ori1 (R "md2") (R "md") (R "pw")
                      , .ori1 (R "continued") (R "md1") (R "md2")
                      , .selectI64 (R "atomic") (R "continued") (R "c0") (R "c1")
                      , .cmpi64 (R "bare") .eq (R "atomic") (R "c1")
                      , .andi1 (R "small") (R "is_n") (R "sm")
                      , .andi1 (R "fold_s") (R "small") (R "bare")
                      ]
                  , .ifI64 (R "r2") (R "fold_s")
                      [ .ops
                          [ .callI64 (R "bm2") "tlean_surf_bump" [R "st"]
                          , .constI64 (R "csuc") SCID_NAT_SUCC
                          , .callI64 (R "esuc") "tlean_k_alloc_e" [R "st", R "c2", R "csuc", R "c0", R "c0"]
                          ]
                      , .whileI64 "ad" [R "v1", R "lhs"]
                          [R "cnt", R "acc"]
                          [ .cmpi64 (R "gt0") .ugt (R "cnt") (R "c0") ]
                          (R "gt0")
                          [R "bcnt", R "bacc"]
                          [ .subi64 (R "bcnt1") (R "bcnt") (R "c1")
                          , .callI64 (R "nacc") "tlean_k_alloc_e" [R "st", R "c3", R "esuc", R "bacc", R "c0"]
                          ]
                          [R "bcnt1", R "nacc"]
                      ]
                      (.proj "ad" 1)
                      [ .ops
                          ([ .callI64 (R "rhs_p2") "tlean_surf_parse_join" [R "st", R "c0", R "d1"]
                           , .callI64 (R "rty_p") "tlean_surf_infer_m" [R "st", R "rhs_p2", R "f32_p"]
                           , .callI64 (R "rty_pz") "tlean_surf_zonk" [R "st", R "rty_p", R "f32_p"]
                           , .callI64 (R "rty_pw") "tlean_k_whnf" [R "st", R "rty_pz", R "f32_p"]
                           ] ++
                           stLoadSPArr (R "tg_rp") OFF_E_TAG (R "rty_pw") 330 ++
                           stLoadSPArr (R "a_rp") OFF_E_A (R "rty_pw") 340 ++
                           [ .cmpi64 (R "isc_rp") .eq (R "tg_rp") (R "c2")
                           , .cmpi64 (R "ge_mvrp") .ugt (R "a_rp") (R "mv_bp")
                           , .cmpi64 (R "lt_mvrp") .ult (R "a_rp") (R "mv_ep")
                           , .andi1 (R "is_mvrp0") (R "ge_mvrp") (R "lt_mvrp")
                           , .andi1 (R "is_mvrp") (R "isc_rp") (R "is_mvrp0")
                           , .cmpi64 (R "isn_rp") .eq (R "a_rp") (R "sc_natp")
                           , .andi1 (R "is_nat_rp0") (R "isc_rp") (R "isn_rp")
                           , .ori1 (R "rp_nat_or_mv") (R "is_nat_rp0") (R "is_mvrp")
                           , .selectI64 (R "rp_nmv64") (R "rp_nat_or_mv") (R "c1") (R "c0")
                           , .cmpi64 (R "r_nonnat_p") .eq (R "rp_nmv64") (R "c0")
                           , .cmpi64 (R "r_nz_p") .ugt (R "rty_pw") (R "c0")
                           , .andi1 (R "retry") (R "r_nz_p") (R "r_nonnat_p")
                           , .cmpi64 (R "firstOp") .eq (R "idx") (R "c0")
                           , .andi1 (R "reparse_p") (R "retry") (R "firstOp")
                           ])
                      , .ifI64 (R "r2_np") (R "reparse_p")
                          [ .ops
                              (stLoadSP (R "after_rhs_p") S_POS 350 ++
                               stStoreSP S_POS (R "lhs_pos_a") 355 ++
                               [ .callI64 (R "lhs_p2") "tlean_surf_parse_join" [R "st", R "rty_pw", R "d1"] ] ++
                               stStoreSP S_POS (R "after_rhs_p") 360 ++
                               [ .constI64 (R "c_addc_p") SCID_ADD
                               , .constI64 (R "c_addf_p") SCID_ADD_ADD
                               , .callI64 (R "pa_rp") "tlean_surf_synth_poly_op" [R "st", R "c_addc_p", R "c_addf_p", R "rty_pw", R "lhs_p2", R "rhs_p2", R "c1"]
                               ])
                          ]
                          (R "pa_rp")
                          [ .ops
                              [ .constI64 (R "cadd2") SCID_NAT_ADD
                              , .callI64 (R "eadd2") "tlean_k_alloc_e" [R "st", R "c2", R "cadd2", R "c0", R "c0"]
                              , .callI64 (R "a1_2") "tlean_k_alloc_e" [R "st", R "c3", R "eadd2", R "lhs", R "c0"]
                              , .callI64 (R "a2_2") "tlean_k_alloc_e" [R "st", R "c3", R "a1_2", R "rhs_p2", R "c0"]
                              ]
                          ]
                          (R "a2_2")
                      ]
                      (R "r2_np")
                  ]
                  (R "r2")
                  [ .ops
                      [ .callI64 (R "rhs_p") "tlean_surf_parse_join" [R "st", R "ltywp", R "d1"]
                      , .constI64 (R "c_addc") SCID_ADD
                      , .constI64 (R "c_addf") SCID_ADD_ADD
                      , .callI64 (R "pa2") "tlean_surf_synth_poly_op" [R "st", R "c_addc", R "c_addf", R "ltywp", R "lhs", R "rhs_p", R "c1"]
                      ]
                  ]
                  (R "pa2")
              ]
              (R "r_pl_kind")
              [ .ops [ .callI64 (R "sub") "tlean_surf_arithmetic_step" [R "st", R "lhs", R "lhs_pos_a", R "k0", R "d1", R "idx"] ] ]
              (R "sub")
          ]
          [R "next", R "nextIdx"]
      , .ops
          [ .callI64 (R "after") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_tm") .eq (R "after") (R "c74") ]
      , .ifI64 (R "res") (R "is_tm")
          [ .ops
              ([ .callI64 (R "bmt") "tlean_surf_bump" [R "st"]
               , .callI64 (R "rhst") "tlean_surf_parse_add" [R "st", R "c0", R "d1"]
               , .callI64 (R "sut") "tlean_surf_sort_level" [R "st", (.proj "sumChain" 0)]
               , .callI64 (R "svt") "tlean_surf_sort_level" [R "st", R "rhst"]
               ] ++
               stLoadSPArr (R "ut_in") OFF_U_A (R "sut") 10 ++
               stLoadSPArr (R "vt_in") OFF_U_A (R "svt") 20 ++
               [ .callI64 (R "pvt") "tlean_k_pool_cons" [R "st", R "vt_in", R "c0"]
               , .callI64 (R "puvt") "tlean_k_pool_cons" [R "st", R "ut_in", R "pvt"]
               , .constI64 (R "cPRt") SCID_PROD
               , .callI64 (R "eprt") "tlean_k_alloc_e" [R "st", R "c2", R "cPRt", R "puvt", R "c0"]
               , .callI64 (R "prt1") "tlean_k_alloc_e" [R "st", R "c3", R "eprt", (.proj "sumChain" 0), R "c0"]
               , .callI64 (R "prt2") "tlean_k_alloc_e" [R "st", R "c3", R "prt1", R "rhst", R "c0"]
               ])
          ]
          (R "prt2")
          []
          ((.proj "sumChain" 0))
      ]
  }

/-- `@tlean_surf_parse_eq(%st, %exp, %depth) -> i64` -/
def lowerSurfParseEq : MLIRFunc :=
  { name := "tlean_surf_parse_eq"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c41") 41
          , .constI64 (R "c43") 43
          , .constI64 (R "c44") 44
          , .constI64 (R "c63") 63
          , .constI64 (R "c64") 64
          , .constI64 (R "c70") 70
          , .constI64 (R "c71") 71
          , .constI64 (R "c72") 72
          , .constI64 (R "c73") 73
          , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128
          , .addi64 (R "d1") (R "depth") (R "c1")
          ] ++
          stLoadSP (R "lhs_pos") S_POS 5 ++
          [ .cmpi64 (R "has_exp_q") .ugt (R "exp") (R "c0")
          , .selectI64 (R "sexp_q") (R "has_exp_q") (R "exp") (R "c0")
          ] ++
          stLoadSPArr (R "etg_q") OFF_E_TAG (R "sexp_q") 110 ++
          stLoadSPArr (R "ea_q") OFF_E_A (R "sexp_q") 120 ++
          [ .cmpi64 (R "is_srt_q") .eq (R "etg_q") (R "c1")
          , .cmpi64 (R "is_u0_q") .eq (R "ea_q") (R "c0")
          , .andi1 (R "is_prp_q0") (R "has_exp_q") (R "is_srt_q")
          , .andi1 (R "is_prp_q") (R "is_prp_q0") (R "is_u0_q")
          , .selectI64 (R "lhs_exp_q") (R "is_prp_q") (R "c0") (R "exp")
          , .callI64 (R "left") "tlean_surf_parse_add" [R "st", R "lhs_exp_q", R "d1"]
          , .callI64 (R "next") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .constI64 (R "quotTk") 97
          , .cmpi64 (R "hasQuot") .eq (R "next") (R "quotTk")
          ])
      , .ifI64 (R "lhs") (R "hasQuot")
          [ .ops
              [ .callI64 (R "advanceQ") "tlean_surf_bump" [R "st"]
              , .callI64 (R "divisor") "tlean_surf_parse_add" [R "st", R "c0", R "d1"]
              , .constI64 (R "quotHash") (surfHashBytes [72, 97, 115, 81, 117, 111, 116, 105, 101, 110, 116, 46, 81, 117, 111, 116, 105, 101, 110, 116])
              , .callI64 (R "qi") "tlean_surf_lookup_sym" [R "st", R "quotHash"]
              , .constI64 (R "noSym") 9999999
              , .cmpi64 (R "qOk") .ult (R "qi") (R "noSym") ]
          , .ifI64 (R "quot") (R "qOk")
              [ .ops
                  (stLoadSPArr (R "qcid") OFF_S_SYM_CID (R "qi") 4100 ++
                   stLoadSPArr (R "qnu") OFF_S_SYM_NUNIV (R "qi") 4110 ++
                   [ .callI64 (R "qexpr") "tlean_surf_apply_implicit_const"
                       [R "st", R "qcid", R "qnu", R "left", R "divisor", R "c2"] ])
              ] (R "qexpr")
              [ .ops (stStoreSP S_ERR (R "c1") 4120) ] (R "c0")
          ] (R "quot") [] (R "left")
      , .ops
          ([
            .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_eq") .eq (R "k0") (R "c41")
          , .cmpi64 (R "is_ne") .eq (R "k0") (R "c63")
          , .constI64 (R "semi") 45
          , .callI64 (R "secondToken") "tlean_surf_peek_kind_at" [R "st", R "c1"]
          , .cmpi64 (R "isSemi") .eq (R "secondToken") (R "semi")
          , .selectI64 (R "ltToken") (R "isSemi") (R "c0") (R "k0")
          , .cmpi64 (R "is_lt") .eq (R "ltToken") (R "c70")
          , .cmpi64 (R "is_gt") .eq (R "k0") (R "c71")
          , .cmpi64 (R "is_le") .eq (R "k0") (R "c72")
          , .cmpi64 (R "is_ge") .eq (R "k0") (R "c73")
          , .constI64 (R "c84_eq") 84
          , .cmpi64 (R "is_mem") .eq (R "k0") (R "c84_eq")
          , .ori1 (R "eq_or_ne") (R "is_eq") (R "is_ne")
          , .ori1 (R "cmp12") (R "is_lt") (R "is_gt")
          , .ori1 (R "cmp34") (R "is_le") (R "is_ge")
          , .ori1 (R "is_cmp") (R "cmp12") (R "cmp34")
          ])
      , .ifI64 (R "cmp_res") (R "eq_or_ne")
          [ .ops
              ([ .callI64 (R "bm") "tlean_surf_bump" [R "st"]
               , .constI64 (R "mv_be") (S_MVAR_BASE - 1)
               , .constI64 (R "mv_ee") (S_MVAR_BASE + S_MVAR_CAP)
               , .constI64 (R "sc_nate") SCID_NAT
               , .callI64 (R "lty_e0") "tlean_surf_infer_m" [R "st", R "lhs", R "f32"]
               , .callI64 (R "lty_ez") "tlean_surf_zonk" [R "st", R "lty_e0", R "f32"]
               , .callI64 (R "lty_ew") "tlean_k_whnf" [R "st", R "lty_ez", R "f32"]
               ] ++
               stLoadSPArr (R "tg_el") OFF_E_TAG (R "lty_ew") 10 ++
               stLoadSPArr (R "a_el") OFF_E_A (R "lty_ew") 15 ++
               [ .cmpi64 (R "isc_el") .eq (R "tg_el") (R "c2")
               , .cmpi64 (R "isn_el") .eq (R "a_el") (R "sc_nate")
               , .andi1 (R "is_nat_el") (R "isc_el") (R "isn_el")
               , .selectI64 (R "rhs_exp_e") (R "is_nat_el") (R "c0") (R "lty_ez")
               , .callI64 (R "rhs") "tlean_surf_parse_add" [R "st", R "rhs_exp_e", R "d1"]
               , .callI64 (R "rty_e0") "tlean_surf_infer_m" [R "st", R "rhs", R "f32"]
               , .callI64 (R "rty_ez") "tlean_surf_zonk" [R "st", R "rty_e0", R "f32"]
               , .callI64 (R "rty_ew") "tlean_k_whnf" [R "st", R "rty_ez", R "f32"]
               ] ++
               stLoadSPArr (R "tg_er") OFF_E_TAG (R "rty_ew") 20 ++
               stLoadSPArr (R "a_er") OFF_E_A (R "rty_ew") 25 ++
               [ .cmpi64 (R "isc_er") .eq (R "tg_er") (R "c2")
               , .cmpi64 (R "ge_mver") .ugt (R "a_er") (R "mv_be")
               , .cmpi64 (R "lt_mver") .ult (R "a_er") (R "mv_ee")
               , .andi1 (R "is_mver0") (R "ge_mver") (R "lt_mver")
               , .andi1 (R "is_mver") (R "isc_er") (R "is_mver0")
               , .cmpi64 (R "isn_er") .eq (R "a_er") (R "sc_nate")
               , .andi1 (R "is_nat_er0") (R "isc_er") (R "isn_er")
               , .ori1 (R "er_nat_or_mv") (R "is_nat_er0") (R "is_mver")
               , .selectI64 (R "er_nmv64") (R "er_nat_or_mv") (R "c1") (R "c0")
               , .cmpi64 (R "r_nonnat_e") .eq (R "er_nmv64") (R "c0")
               , .cmpi64 (R "r_nz_e") .ugt (R "rty_ew") (R "c0")
               , .andi1 (R "re_e0") (R "is_nat_el") (R "r_nz_e")
               , .andi1 (R "reparse_e") (R "re_e0") (R "r_nonnat_e")
               ])
          , .ifI64 (R "lhs_ef") (R "reparse_e")
              [ .ops
                  (stLoadSP (R "after_rhs_e") S_POS 30 ++
                   stStoreSP S_POS (R "lhs_pos") 35 ++
                   [ .callI64 (R "lhs2_e") "tlean_surf_parse_add" [R "st", R "rty_ez", R "d1"] ] ++
                   stStoreSP S_POS (R "after_rhs_e") 40)
              ]
              (R "lhs2_e")
              []
              (R "lhs")
          , .ops
              [ .selectI64 (R "ty") (R "reparse_e") (R "rty_ez") (R "lty_ez")
              , .callI64 (R "u") "tlean_surf_sort_level" [R "st", R "ty"]
              , .constI64 (R "cEq") SCID_EQ
              , .callI64 (R "up") "tlean_k_pool_cons" [R "st", R "u", R "c0"]
              , .callI64 (R "eeq") "tlean_k_alloc_e" [R "st", R "c2", R "cEq", R "up", R "c0"]
              , .callI64 (R "eq1") "tlean_k_alloc_e" [R "st", R "c3", R "eeq", R "ty", R "c0"]
              , .callI64 (R "eq2") "tlean_k_alloc_e" [R "st", R "c3", R "eq1", R "lhs_ef", R "c0"]
              , .callI64 (R "eq3") "tlean_k_alloc_e" [R "st", R "c3", R "eq2", R "rhs", R "c0"]
              , .constI64 (R "cNot") SCID_NOT
              , .callI64 (R "enot") "tlean_k_alloc_e" [R "st", R "c2", R "cNot", R "c0", R "c0"]
              , .callI64 (R "neq3") "tlean_k_alloc_e" [R "st", R "c3", R "enot", R "eq3", R "c0"]
              , .selectI64 (R "eqres") (R "is_ne") (R "neq3") (R "eq3")
              ]
          ]
          (R "eqres")
          [ .ifI64 (R "rcmp") (R "is_cmp")
              [ .ops
                  ([ .callI64 (R "bm_c") "tlean_surf_bump" [R "st"]
                   , .constI64 (R "f32_c") 32
                   , .constI64 (R "mv_bc") (S_MVAR_BASE - 1)
                   , .constI64 (R "mv_ec") (S_MVAR_BASE + S_MVAR_CAP)
                   , .constI64 (R "sc_natc") SCID_NAT
                   , .callI64 (R "ltyc") "tlean_surf_infer_m" [R "st", R "lhs", R "f32_c"]
                   , .callI64 (R "ltyzc") "tlean_surf_zonk" [R "st", R "ltyc", R "f32_c"]
                   , .callI64 (R "ltywc") "tlean_k_whnf" [R "st", R "ltyzc", R "f32_c"]
                   ] ++
                   stLoadSPArr (R "tg_cl") OFF_E_TAG (R "ltywc") 50 ++
                   stLoadSPArr (R "a_cl") OFF_E_A (R "ltywc") 55 ++
                   [ .cmpi64 (R "isc_cl") .eq (R "tg_cl") (R "c2")
                   , .cmpi64 (R "isn_cl") .eq (R "a_cl") (R "sc_natc")
                   , .andi1 (R "is_nat_cl") (R "isc_cl") (R "isn_cl")
                   , .selectI64 (R "rhs_exp_c") (R "is_nat_cl") (R "c0") (R "ltywc")
                   , .callI64 (R "rhs_c") "tlean_surf_parse_add" [R "st", R "rhs_exp_c", R "d1"]
                   , .callI64 (R "rtyc") "tlean_surf_infer_m" [R "st", R "rhs_c", R "f32_c"]
                   , .callI64 (R "rtyzc") "tlean_surf_zonk" [R "st", R "rtyc", R "f32_c"]
                   , .callI64 (R "rtywc") "tlean_k_whnf" [R "st", R "rtyzc", R "f32_c"]
                   ] ++
                   stLoadSPArr (R "tg_cr") OFF_E_TAG (R "rtywc") 60 ++
                   stLoadSPArr (R "a_cr") OFF_E_A (R "rtywc") 65 ++
                   [ .cmpi64 (R "isc_cr") .eq (R "tg_cr") (R "c2")
                   , .cmpi64 (R "ge_mvcr") .ugt (R "a_cr") (R "mv_bc")
                   , .cmpi64 (R "lt_mvcr") .ult (R "a_cr") (R "mv_ec")
                   , .andi1 (R "is_mvcr0") (R "ge_mvcr") (R "lt_mvcr")
                   , .andi1 (R "is_mvcr") (R "isc_cr") (R "is_mvcr0")
                   , .cmpi64 (R "isn_cr") .eq (R "a_cr") (R "sc_natc")
                   , .andi1 (R "is_nat_cr0") (R "isc_cr") (R "isn_cr")
                   , .ori1 (R "cr_nat_or_mv") (R "is_nat_cr0") (R "is_mvcr")
                   , .selectI64 (R "cr_nmv64") (R "cr_nat_or_mv") (R "c1") (R "c0")
                   , .cmpi64 (R "r_nonnat_c") .eq (R "cr_nmv64") (R "c0")
                   , .cmpi64 (R "r_nz_c") .ugt (R "rtywc") (R "c0")
                   , .andi1 (R "re_c0") (R "is_nat_cl") (R "r_nz_c")
                   , .andi1 (R "reparse_c") (R "re_c0") (R "r_nonnat_c")
                   ])
              , .ifI64 (R "lhs_cf") (R "reparse_c")
                  [ .ops
                      (stLoadSP (R "after_rhs_c") S_POS 660 ++
                       stStoreSP S_POS (R "lhs_pos") 670 ++
                       [ .callI64 (R "lhs2_c") "tlean_surf_parse_add" [R "st", R "rtywc", R "d1"] ] ++
                       stStoreSP S_POS (R "after_rhs_c") 680)
                  ]
                  (R "lhs2_c")
                  []
                  (R "lhs")
              , .ops
                  ([ .selectI64 (R "ty_cf") (R "reparse_c") (R "rtywc") (R "ltywc")
                   , .ori1 (R "is_gtge") (R "is_gt") (R "is_ge")
                   , .ori1 (R "is_lele") (R "is_le") (R "is_ge")
                   , .selectI64 (R "c_a") (R "is_gtge") (R "rhs_c") (R "lhs_cf")
                   , .selectI64 (R "c_b") (R "is_gtge") (R "lhs_cf") (R "rhs_c")
                   ] ++
                   stLoadSPArr (R "tg_c") OFF_E_TAG (R "ty_cf") 70 ++
                   stLoadSPArr (R "a_c") OFF_E_A (R "ty_cf") 80 ++
                   [ .cmpi64 (R "isc_c") .eq (R "tg_c") (R "c2")
                   , .cmpi64 (R "ge_mvc") .ugt (R "a_c") (R "mv_bc")
                   , .cmpi64 (R "lt_mvc") .ult (R "a_c") (R "mv_ec")
                   , .andi1 (R "is_mvc0") (R "ge_mvc") (R "lt_mvc")
                   , .andi1 (R "is_mvc") (R "isc_c") (R "is_mvc0")
                   , .cmpi64 (R "isn_c") .eq (R "a_c") (R "sc_natc")
                   , .andi1 (R "is_nat_c0") (R "isc_c") (R "isn_c")
                   , .ori1 (R "is_nat_c") (R "is_nat_c0") (R "is_mvc")
                   ])
              , .ifI64 (R "r_cmp_k") (R "is_nat_c")
                  [ .ops
                      [ .constI64 (R "cNLt") SCID_NAT_LT
                      , .constI64 (R "cNLe") SCID_NAT_LE
                      , .selectI64 (R "ccid") (R "is_lele") (R "cNLe") (R "cNLt")
                      , .callI64 (R "ecmp") "tlean_k_alloc_e" [R "st", R "c2", R "ccid", R "c0", R "c0"]
                      , .callI64 (R "cm1") "tlean_k_alloc_e" [R "st", R "c3", R "ecmp", R "c_a", R "c0"]
                      , .callI64 (R "cm2") "tlean_k_alloc_e" [R "st", R "c3", R "cm1", R "c_b", R "c0"]
                      ]
                  ]
                  (R "cm2")
                  [ .ops
                      [ .constI64 (R "c_ltc") SCID_LT
                      , .constI64 (R "c_lec") SCID_LE
                      , .selectI64 (R "cm_cls") (R "is_lele") (R "c_lec") (R "c_ltc")
                      , .constI64 (R "c_ltf") SCID_LT_LT
                      , .constI64 (R "c_lef") SCID_LE_LE
                      , .selectI64 (R "cm_fn") (R "is_lele") (R "c_lef") (R "c_ltf")
                      , .callI64 (R "pcm2") "tlean_surf_synth_poly_op" [R "st", R "cm_cls", R "cm_fn", R "ty_cf", R "c_a", R "c_b", R "c1"]
                      ]
                  ]
                  (R "pcm2")
              ]
              (R "r_cmp_k")
              [ .ifI64 (R "r_mem") (R "is_mem")
                  [ .ops
                      [ .callI64 (R "bm_mem") "tlean_surf_bump" [R "st"]
                      , .callI64 (R "rhs_m") "tlean_surf_parse_add" [R "st", R "c0", R "d1"]
                      , .constI64 (R "nf_m") 9999999
                      , .constI64 (R "h_mem") (surfHashBytes [77, 101, 109, 98, 101, 114, 115, 104, 105, 112, 46, 109, 101, 109])
                      , .callI64 (R "mem_si") "tlean_surf_lookup_sym" [R "st", R "h_mem"]
                      , .cmpi64 (R "mem_ok") .ult (R "mem_si") (R "nf_m")
                      ]
                  , .ifI64 (R "r_mem_f") (R "mem_ok")
                      [ .ops
                          (stLoadSPArr (R "mem_cid") OFF_S_SYM_CID (R "mem_si") 3600 ++
                           stLoadSPArr (R "mem_nu") OFF_S_SYM_NUNIV (R "mem_si") 3604 ++
                           [ .callI64 (R "e_mem") "tlean_surf_apply_implicit_const" [R "st", R "mem_cid", R "mem_nu", R "rhs_m", R "lhs", R "c2"] ])
                      ]
                      (R "e_mem")
                      [ .ops (stStoreSP S_ERR (R "c1") 3608) ]
                      (R "c0")
                  ]
                  (R "r_mem_f")
                  []
                  (R "lhs")
              ]
              (R "r_mem")
          ]
          (R "rcmp")
      , .ops
          [ .callI64 (R "k1") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_or") .eq (R "k1") (R "c43")
          , .cmpi64 (R "is_an") .eq (R "k1") (R "c44")
          , .cmpi64 (R "is_if") .eq (R "k1") (R "c64")
          , .ori1 (R "is_lg1") (R "is_or") (R "is_an")
          , .ori1 (R "is_lg") (R "is_lg1") (R "is_if")
          ]
      , .ifI64 (R "res") (R "is_lg")
          [ .ops
              [ .callI64 (R "bm2") "tlean_surf_bump" [R "st"]
              , .callI64 (R "kr2") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .constI64 (R "c17_r") 17
              , .constI64 (R "c18_r") 18
              , .constI64 (R "c19_r") 19
              , .constI64 (R "c61_r") 61
              , .cmpi64 (R "r_fn") .eq (R "kr2") (R "c17_r")
              , .cmpi64 (R "r_lt") .eq (R "kr2") (R "c18_r")
              , .cmpi64 (R "r_fa") .eq (R "kr2") (R "c19_r")
              , .cmpi64 (R "r_ex") .eq (R "kr2") (R "c61_r")
              , .ori1 (R "r_e1") (R "r_fn") (R "r_lt")
              , .ori1 (R "r_e2") (R "r_fa") (R "r_ex")
              , .ori1 (R "r_expr") (R "r_e1") (R "r_e2")
              ]
          , .ifI64 (R "rhs2") (R "r_expr")
              [ .ops [ .callI64 (R "rhs2_e") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"] ] ]
              (R "rhs2_e")
              [ .ops [ .callI64 (R "rhs2_q") "tlean_surf_parse_eq" [R "st", R "c0", R "d1"] ] ]
              (R "rhs2_q")
          , .ops
              [ .constI64 (R "cOr") SCID_OR
              , .constI64 (R "cAn") SCID_AND
              , .constI64 (R "cIf") SCID_IFF
              , .selectI64 (R "lcid0") (R "is_or") (R "cOr") (R "cAn")
              , .selectI64 (R "lcid") (R "is_if") (R "cIf") (R "lcid0")
              , .callI64 (R "elg") "tlean_k_alloc_e" [R "st", R "c2", R "lcid", R "c0", R "c0"]
              , .callI64 (R "lg1") "tlean_k_alloc_e" [R "st", R "c3", R "elg", R "cmp_res", R "c0"]
              , .callI64 (R "lg2") "tlean_k_alloc_e" [R "st", R "c3", R "lg1", R "rhs2", R "c0"]
              ]
          ]
          (R "lg2")
          []
          (R "cmp_res")
      ]
  }

/-- `@tlean_surf_parse_expr(%st, %exp, %depth) -> i64` -/
def lowerSurfParseExpr : MLIRFunc :=
  { name := "tlean_surf_parse_expr"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "c6") 6
           , .constI64 (R "c17") 17
           , .constI64 (R "c18") 18
           , .constI64 (R "c19") 19
           , .constI64 (R "c30") 30
           , .constI64 (R "c31") 31
           , .constI64 (R "c32") 32
           , .constI64 (R "f128") 128
           , .constI64 (R "c33") 33
           , .constI64 (R "c34") 34
           , .constI64 (R "c35") 35
           , .constI64 (R "c37") 37
           , .constI64 (R "c38") 38
           , .constI64 (R "c39") 39
           , .constI64 (R "c40") 40
           , .constI64 (R "c45") 45
           , .constI64 (R "c46") 46
           , .constI64 (R "c61") 61
           , .constI64 (R "c64") 64
           , .constI64 (R "f32") 32
           , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
           , .addi64 (R "d1") (R "depth") (R "c1")
           , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
           , .cmpi64 (R "is_fa") .eq (R "k0") (R "c19")
           , .cmpi64 (R "is_ex") .eq (R "k0") (R "c61")
           , .cmpi64 (R "is_fn") .eq (R "k0") (R "c17")
           , .cmpi64 (R "is_lt") .eq (R "k0") (R "c18")
           ] ++
           stLoadSP (R "saved_nloc") S_NLOC 10)
      , .ifI64 (R "res") (R "dok")
          [ .ifI64 (R "r_fn") (R "is_fn")
              [ .ops [ .callI64 (R "bmfn") "tlean_surf_bump" [R "st"] ]
              -- Loop collecting fun binders up to `=>` (40)
              , .whileStmts "fnb" [R "c0", R "exp", R "c1"]
                  [R "nb", R "cexp", R "go"]
                  [ .cmpi64 (R "g1") .eq (R "go") (R "c1")
                  , .cmpi64 (R "nlt") .ult (R "nb") (R "c64")
                  , .andi1 (R "fgo") (R "g1") (R "nlt")
                  ]
                  (R "fgo")
                  [R "bnb", R "bcexp", R "bgo"]
                  [ .ops
                      (stLoadSP (R "fprev_pos") S_POS 1200 ++
                       [ .callI64 (R "fk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                       , .callI64 (R "fv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                       , .cmpi64 (R "is_fat") .eq (R "fk") (R "c40")
                       ])
                  , .ifI64 (R "rf") (R "is_fat")
                      [ .ops [ .callI64 (R "bmf") "tlean_surf_bump" [R "st"] ] ]
                      (R "bcexp")
                      [ .ops [ .cmpi64 (R "is_lp") .eq (R "fk") (R "c30") ]
                      , .ifI64 (R "rlp") (R "is_lp")
                              [ .ops
                                  ([ .callI64 (R "bml") "tlean_surf_bump" [R "st"]
                                   , .callI64 (R "bnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                   , .callI64 (R "ex1") "tlean_surf_expect" [R "st", R "c1"]
                                   , .callI64 (R "ex2") "tlean_surf_expect" [R "st", R "c37"]
                                   , .callI64 (R "bty") "tlean_surf_binder_type" [R "st", R "c0", R "d1"]
                                   , .callI64 (R "ex3") "tlean_surf_expect" [R "st", R "c31"]
                                   ] ++
                                   stStoreSPArr OFF_S_BIND_HASH (R "bnb") (R "bnm") 20 ++
                                   stStoreSPArr OFF_S_BIND_TY (R "bnb") (R "bty") 30 ++
                                   [ .callI64 (R "pl") "tlean_surf_push_loc" [R "st", R "bnm", R "bty"]
                                   , .cmpi64 (R "he") .ugt (R "bcexp") (R "c0")
                                   ])
                              , .ifI64 (R "rcd") (R "he")
                                  [ .ops
                                      ([ .callI64 (R "cw") "tlean_k_whnf" [R "st", R "bcexp", R "f32"] ] ++
                                       stLoadSPArr (R "ctg") OFF_E_TAG (R "cw") 40 ++
                                       stLoadSPArr (R "ccod") OFF_E_B (R "cw") 50 ++
                                       [ .cmpi64 (R "cpi") .eq (R "ctg") (R "c5")
                                       , .selectI64 (R "nc") (R "cpi") (R "ccod") (R "c0")
                                       ])
                                  ]
                                  (R "nc")
                                  []
                                  (R "c0")
                              ]
                              (R "rcd")
                              [ .ops
                                  [ .callI64 (R "bmv") "tlean_surf_bump" [R "st"]
                                  , .callI64 (R "fk2") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                  , .cmpi64 (R "has_cl") .eq (R "fk2") (R "c37")
                                  ]
                              , .ifI64 (R "rcl") (R "has_cl")
                                  [ .ops
                                      [ .callI64 (R "bmc") "tlean_surf_bump" [R "st"]
                                      , .callI64 (R "uty") "tlean_surf_binder_type" [R "st", R "c0", R "d1"]
                                      ]
                                  ]
                                  (R "uty")
                                  [ .ops
                                      ([ .callI64 (R "cw2") "tlean_k_whnf" [R "st", R "bcexp", R "f32"] ] ++
                                       stLoadSPArr (R "dtg") OFF_E_TAG (R "cw2") 60 ++
                                       stLoadSPArr (R "ddm") OFF_E_A (R "cw2") 70 ++
                                       [ .cmpi64 (R "dpi") .eq (R "dtg") (R "c5")
                                       , .selectI64 (R "dm") (R "dpi") (R "ddm") (R "c0")
                                       ])
                                  ]
                                  (R "dm")
                              , .ops
                                  (stStoreSPArr OFF_S_BIND_HASH (R "bnb") (R "fv") 80 ++
                                   stStoreSPArr OFF_S_BIND_TY (R "bnb") (R "rcl") 90 ++
                                   [ .callI64 (R "pl2") "tlean_surf_push_loc" [R "st", R "fv", R "rcl"]
                                   , .cmpi64 (R "he2") .ugt (R "bcexp") (R "c0")
                                   ])
                              , .ifI64 (R "rcd2") (R "he2")
                                  [ .ops
                                      ([ .callI64 (R "cw3") "tlean_k_whnf" [R "st", R "bcexp", R "f32"] ] ++
                                       stLoadSPArr (R "ctg2") OFF_E_TAG (R "cw3") 100 ++
                                       stLoadSPArr (R "ccod2") OFF_E_B (R "cw3") 110 ++
                                       [ .cmpi64 (R "cpi2") .eq (R "ctg2") (R "c5")
                                       , .selectI64 (R "nc2") (R "cpi2") (R "ccod2") (R "c0")
                                       ])
                                  ]
                                  (R "nc2")
                                  []
                                  (R "c0")
                              ]
                              (R "rcd2")
                          ]
                      (R "rlp")
                  , .ops
                      (stLoadSP (R "fcur_pos") S_POS 1120 ++
                       stLoadSP (R "fse_cur") S_ERR 1140 ++
                       [ .cmpi64 (R "fpos_adv") .ugt (R "fcur_pos") (R "fprev_pos")
                       , .cmpi64 (R "fse_ok") .eq (R "fse_cur") (R "c0")
                       , .andi1 (R "fprog_ok") (R "fpos_adv") (R "fse_ok")
                       , .ori1 (R "f_ok") (R "is_fat") (R "fprog_ok")
                       , .selectI64 (R "nfse") (R "f_ok") (R "fse_cur") (R "c1")
                       ] ++
                       stStoreSP S_ERR (R "nfse") 1160 ++
                       [ .addi64 (R "bnb1") (R "bnb") (R "c1")
                       , .selectI64 (R "nnb") (R "is_fat") (R "bnb") (R "bnb1")
                       , .selectI64 (R "ngo_raw") (R "is_fat") (R "c0") (R "c1")
                       , .selectI64 (R "ngo") (R "f_ok") (R "ngo_raw") (R "c0")
                       ])
                  ]
                  [R "nnb", R "rf", R "ngo"]
              , .ops
                  (stLoadSP (R "fn_nmv0") S_NMVAR 2100 ++
                   [ .callI64 (R "fbody") "tlean_surf_parse_expr" [R "st", (.proj "fnb" 1), R "d1"]
                   , .callI64 (R "fn_ri") "tlean_surf_resolve_insts_from" [R "st", R "fn_nmv0", R "c0"]
                   , .callI64 (R "pp") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                   ])
              , .whileI64 "fnw" [(.proj "fnb" 0), R "fbody"]
                  [R "wi", R "wacc"]
                  [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                  (R "wg0")
                  [R "bwi", R "bwacc"]
                  ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                   , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                   ] ++
                   stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 120 ++
                   [ .callI64 (R "nwacc") "tlean_k_alloc_e" [R "st", R "c4", R "wty", R "bwacc", R "c0"] ])
                  [R "bwi1", R "nwacc"]
              ]
              (.proj "fnw" 1)
              -- let x [: T] := v; body
              [ .ifI64 (R "r_lt") (R "is_lt")
                  [ .ops
                      [ .callI64 (R "bmlt") "tlean_surf_bump" [R "st"]
                      , .callI64 (R "lnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                      , .callI64 (R "exid") "tlean_surf_expect" [R "st", R "c1"]
                      , .callI64 (R "kl1") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                      , .cmpi64 (R "has_lty") .eq (R "kl1") (R "c37")
                      ]
                  , .ifI64 (R "rlty") (R "has_lty")
                      [ .ops
                          [ .callI64 (R "bmcl") "tlean_surf_bump" [R "st"]
                          , .callI64 (R "lty") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                          , .callI64 (R "exce") "tlean_surf_expect" [R "st", R "c38"]
                          , .callI64 (R "lval") "tlean_surf_parse_expr" [R "st", R "lty", R "d1"]
                          ]
                      ]
                      (R "lval")
                      [ .ops
                          [ .callI64 (R "exce2") "tlean_surf_expect" [R "st", R "c38"]
                          , .callI64 (R "lval2") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                          , .callI64 (R "sc_lt2") "tlean_surf_sync_ctx" [R "st"]
                          , .callI64 (R "lval2z") "tlean_surf_zonk" [R "st", R "lval2", R "f32"]
                          , .callI64 (R "ity") "tlean_k_infer_type" [R "st", R "lval2z", R "f32"]
                          ]
                      ]
                      (R "lval2z")
                  , .ops
                      (stLoadSP (R "lt_nmv0") S_NMVAR 2110 ++
                       [ .callI64 (R "sc_lt") "tlean_surf_sync_ctx" [R "st"]
                       , .callI64 (R "rltyz") "tlean_surf_zonk" [R "st", R "rlty", R "f32"]
                       , .callI64 (R "fin_lty") "tlean_k_infer_type" [R "st", R "rltyz", R "f32"]
                       , .callI64 (R "exsc") "tlean_surf_expect" [R "st", R "c45"]
                       , .callI64 (R "pll") "tlean_surf_push_loc" [R "st", R "lnm", R "fin_lty"]
                       , .callI64 (R "lbody") "tlean_surf_parse_expr" [R "st", R "exp", R "d1"]
                       , .callI64 (R "lt_ri") "tlean_surf_resolve_insts_from" [R "st", R "lt_nmv0", R "c0"]
                       , .callI64 (R "ppl") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                       , .callI64 (R "elet") "tlean_k_alloc_e" [R "st", R "c6", R "fin_lty", R "rltyz", R "lbody"]
                       ])
                  ]
                  (R "elet")
                  -- forall / exists / binder-pi / eq-or-arrow
                  [ .ops [ .callI64 (R "is_bd") "tlean_surf_is_pi_binder" [R "st"] ]
                  , .ifI64 (R "r_ex") (R "is_ex")
                      [ .ops [ .callI64 (R "bmex") "tlean_surf_bump" [R "st"]
                             , .constI64 (R "c32_exb") 32
                             , .constI64 (R "c40_exb") 40
                             ]
                      , .whileStmts "exb" [R "c0", R "c1"]
                          [R "nb", R "go"]
                          [ .cmpi64 (R "g1") .eq (R "go") (R "c1")
                          , .cmpi64 (R "nlt") .ult (R "nb") (R "c32_exb")
                          , .andi1 (R "exgo") (R "g1") (R "nlt")
                          ]
                          (R "exgo")
                          [R "bnb", R "bgo"]
                          [ .ops
                              (stLoadSP (R "ex_prev") S_POS 2200 ++
                               [ .callI64 (R "pk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                               , .cmpi64 (R "is_cm") .eq (R "pk") (R "c46")
                               ])
                          , .ifI64 (R "rcm") (R "is_cm")
                              [ .ops [ .callI64 (R "bmc") "tlean_surf_bump" [R "st"] ] ]
                              (R "bnb")
                              [ .ops
                                  [ .callI64 (R "isb") "tlean_surf_is_binder" [R "st"]
                                  , .cmpi64 (R "isb1") .eq (R "isb") (R "c1")
                                  ]
                              , .ifI64 (R "rbg") (R "isb1")
                                  [ .ops
                                      [ .callI64 (R "ex_k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      , .callI64 (R "ex_k1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                                      , .callI64 (R "ex_k2") "tlean_surf_peek_kind_at" [R "st", R "c2"]
                                      , .cmpi64 (R "ex_ibk") .eq (R "ex_k0") (R "c34")
                                      , .cmpi64 (R "ex_k1id") .eq (R "ex_k1") (R "c1")
                                      , .cmpi64 (R "ex_k2co") .eq (R "ex_k2") (R "c37")
                                      , .andi1 (R "ex_nbk") (R "ex_k1id") (R "ex_k2co")
                                      , .selectI64 (R "ex_nnbk") (R "ex_nbk") (R "c0") (R "c1")
                                      , .cmpi64 (R "ex_an0") .eq (R "ex_nnbk") (R "c1")
                                      , .andi1 (R "ex_anon_bk") (R "ex_ibk") (R "ex_an0")
                                      , .callI64 (R "open_k") "tlean_surf_bump" [R "st"]
                                      ]
                                  , .ifI64 (R "r_exb_bk") (R "ex_anon_bk")
                                      [ .ops
                                          [ .callI64 (R "ex_abty") "tlean_surf_binder_type" [R "st", R "c0", R "d1"]
                                          , .callI64 (R "ex_exrb") "tlean_surf_expect" [R "st", R "c35"]
                                          , .callI64 (R "ex_pab") "tlean_surf_push_loc" [R "st", R "c0", R "ex_abty"]
                                          , .addi64 (R "ex_bnb1") (R "bnb") (R "c1")
                                          ]
                                      ]
                                      (R "ex_bnb1")
                                      [ .whileI64 "ex_bnm" [R "bnb"]
                                          [R "ni"]
                                          [ .callI64 (R "nk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .cmpi64 (R "nid") .eq (R "nk") (R "c1")
                                          , .cmpi64 (R "nlt2") .ult (R "ni") (R "c32_exb")
                                          , .andi1 (R "ngo") (R "nid") (R "nlt2")
                                          ]
                                          (R "ngo")
                                          [R "bni"]
                                          ([ .callI64 (R "nv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                           , .callI64 (R "bmn") "tlean_surf_bump" [R "st"]
                                           , .addi64 (R "bni_off") (R "bni") (R "c40_exb")
                                           ] ++
                                           stStoreSPArr OFF_S_BIND_HASH (R "bni_off") (R "nv") 2210 ++
                                           [ .addi64 (R "bni1") (R "bni") (R "c1") ])
                                          [R "bni1"]
                                      , .ops
                                          [ .callI64 (R "excl") "tlean_surf_expect" [R "st", R "c37"]
                                          , .callI64 (R "bty") "tlean_surf_binder_type" [R "st", R "c0", R "d1"]
                                          , .callI64 (R "pkc") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .cmpi64 (R "ic31") .eq (R "pkc") (R "c31")
                                          , .cmpi64 (R "ic33") .eq (R "pkc") (R "c33")
                                          , .cmpi64 (R "ic35") .eq (R "pkc") (R "c35")
                                          , .ori1 (R "icok0") (R "ic31") (R "ic33")
                                          , .ori1 (R "icok") (R "icok0") (R "ic35")
                                          , .callI64 (R "bmc2") "tlean_surf_bump" [R "st"]
                                          ]
                                      , .whileI64 "ex_bps" [R "bnb"]
                                          [R "pi"]
                                          [ .cmpi64 (R "plt") .ult (R "pi") (.proj "ex_bnm" 0) ]
                                          (R "plt")
                                          [R "bpi"]
                                          ([ .addi64 (R "bpi_off") (R "bpi") (R "c40_exb") ] ++
                                           stLoadSPArr (R "ph") OFF_S_BIND_HASH (R "bpi_off") 2220 ++
                                           [ .subi64 (R "lsh") (R "bpi") (R "bnb")
                                           , .callI64 (R "bty_l") "tlean_k_e_lift" [R "st", R "bty", R "c0", R "lsh", R "f32"]
                                           , .callI64 (R "plb") "tlean_surf_push_loc" [R "st", R "ph", R "bty_l"]
                                           , .addi64 (R "bpi1") (R "bpi") (R "c1")
                                           ])
                                          [R "bpi1"]
                                      ]
                                      (.proj "ex_bnm" 0)
                                  ]
                                  (R "r_exb_bk")
                                  [ .ops [ .cmpi64 (R "is_bare") .eq (R "pk") (R "c1") ]
                                  , .ifI64 (R "r_bare") (R "is_bare")
                                      [ .whileI64 "ex_bnm_b" [R "bnb"]
                                          [R "ni_b"]
                                          [ .callI64 (R "nk_b") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .cmpi64 (R "nid_b") .eq (R "nk_b") (R "c1")
                                          , .cmpi64 (R "nlt2_b") .ult (R "ni_b") (R "c32_exb")
                                          , .andi1 (R "ngo_b") (R "nid_b") (R "nlt2_b")
                                          ]
                                          (R "ngo_b")
                                          [R "bni_b"]
                                          ([ .callI64 (R "nv_b") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                           , .callI64 (R "bmn_b") "tlean_surf_bump" [R "st"]
                                           , .addi64 (R "bnib_off") (R "bni_b") (R "c40_exb")
                                           ] ++
                                           stStoreSPArr OFF_S_BIND_HASH (R "bnib_off") (R "nv_b") 2230 ++
                                           [ .addi64 (R "bni1_b") (R "bni_b") (R "c1") ])
                                          [R "bni1_b"]
                                      , .ops
                                          [ .callI64 (R "pk_cl") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .cmpi64 (R "has_cl_b") .eq (R "pk_cl") (R "c37")
                                          ]
                                      , .ifI64 (R "bty_b") (R "has_cl_b")
                                          [ .ops
                                              [ .callI64 (R "bm_clb") "tlean_surf_bump" [R "st"]
                                              , .callI64 (R "bty_ex") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                              ]
                                          ]
                                          (R "bty_ex")
                                          [ .ops
                                              [ .callI64 (R "u1b") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
                                              , .callI64 (R "t0b") "tlean_k_alloc_e" [R "st", R "c1", R "u1b", R "c0", R "c0"]
                                              , .callI64 (R "bty_mv") "tlean_surf_mvar_alloc" [R "st", R "t0b", R "c0"]
                                              ]
                                          ]
                                          (R "bty_mv")
                                      , .whileI64 "ex_bps_b" [R "bnb"]
                                          [R "pi_b"]
                                          [ .cmpi64 (R "plt_b") .ult (R "pi_b") (.proj "ex_bnm_b" 0) ]
                                          (R "plt_b")
                                          [R "bpi_b"]
                                          ([ .addi64 (R "bpib_off") (R "bpi_b") (R "c40_exb") ] ++
                                           stLoadSPArr (R "ph_b") OFF_S_BIND_HASH (R "bpib_off") 2240 ++
                                           [ .subi64 (R "lsh_b") (R "bpi_b") (R "bnb")
                                           , .callI64 (R "bty_lb") "tlean_k_e_lift" [R "st", R "bty_b", R "c0", R "lsh_b", R "f32"]
                                           , .callI64 (R "plb_b") "tlean_surf_push_loc" [R "st", R "ph_b", R "bty_lb"]
                                           , .addi64 (R "bpi1_b") (R "bpi_b") (R "c1")
                                           ])
                                          [R "bpi1_b"]
                                      ]
                                      (.proj "ex_bnm_b" 0)
                                      [ .ops (stStoreSP S_ERR (R "c1") 2250) ]
                                      (R "bnb")
                                  ]
                                  (R "r_bare")
                              ]
                              (R "rbg")
                          , .ops
                              (stLoadSP (R "ex_cur") S_POS 2260 ++
                               stLoadSP (R "ex_se") S_ERR 2270 ++
                               [ .cmpi64 (R "ex_adv") .ugt (R "ex_cur") (R "ex_prev")
                               , .cmpi64 (R "ex_se0") .eq (R "ex_se") (R "c0")
                               , .andi1 (R "ex_pok") (R "ex_adv") (R "ex_se0")
                               , .ori1 (R "ex_ok") (R "is_cm") (R "ex_pok")
                               , .selectI64 (R "ex_nse") (R "ex_ok") (R "ex_se") (R "c1")
                               ] ++
                               stStoreSP S_ERR (R "ex_nse") 2280 ++
                               [ .selectI64 (R "nnb") (R "is_cm") (R "bnb") (R "rcm")
                               , .selectI64 (R "ngo_raw") (R "is_cm") (R "c0") (R "c1")
                               , .selectI64 (R "ngo") (R "ex_ok") (R "ngo_raw") (R "c0")
                               ])
                          ]
                          [R "nnb", R "ngo"]
                      , .ops
                          (stLoadSP (R "ex_nmv0") S_NMVAR 2120 ++
                           [ .callI64 (R "eprp_ex") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
                           , .callI64 (R "ex_bd") "tlean_surf_parse_expr" [R "st", R "eprp_ex", R "d1"]
                           , .callI64 (R "ex_ri") "tlean_surf_resolve_insts_from" [R "st", R "ex_nmv0", R "c0"]
                           ])
                      , .whileI64 "exw" [(.proj "exb" 0), R "ex_bd"]
                          [R "wi", R "wacc"]
                          [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                          (R "wg0")
                          [R "bwi", R "bwacc"]
                          ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                           , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                           ] ++
                           stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 2290 ++
                           [ .callI64 (R "pp_exw") "tlean_surf_pop_locs" [R "st", R "lwidx"]
                           , .callI64 (R "wtyz") "tlean_surf_zonk_ctx" [R "st", R "wty", R "lwidx", R "f128"]
                           , .callI64 (R "u_ex") "tlean_surf_sort_level" [R "st", R "wtyz"]
                           , .callI64 (R "ex_lam") "tlean_k_alloc_e" [R "st", R "c4", R "wtyz", R "bwacc", R "c0"]
                           , .callI64 (R "ex_up") "tlean_k_pool_cons" [R "st", R "u_ex", R "c0"]
                           , .constI64 (R "c2_ex") 2
                           , .constI64 (R "c3_ex") 3
                           , .constI64 (R "cExs") SCID_EXISTS
                           , .callI64 (R "ex_c") "tlean_k_alloc_e" [R "st", R "c2_ex", R "cExs", R "ex_up", R "c0"]
                           , .callI64 (R "ex_1") "tlean_k_alloc_e" [R "st", R "c3_ex", R "ex_c", R "wtyz", R "c0"]
                           , .callI64 (R "nwacc") "tlean_k_alloc_e" [R "st", R "c3_ex", R "ex_1", R "ex_lam", R "c0"]
                           ])
                          [R "bwi1", R "nwacc"]
                      , .ops [ .callI64 (R "ppex") "tlean_surf_pop_locs" [R "st", R "saved_nloc"] ]
                      ]
                      (.proj "exw" 1)
                  [ .ifI64 (R "r_fa") (R "is_fa")
                      [ .ops [ .callI64 (R "bmfa") "tlean_surf_bump" [R "st"] ]
                      -- Parse binder groups until `,` (46)
                      , .whileStmts "fab" [R "c0", R "c1"]
                          [R "nb", R "go"]
                          [ .cmpi64 (R "g1") .eq (R "go") (R "c1")
                          , .cmpi64 (R "nlt") .ult (R "nb") (R "c64")
                          , .andi1 (R "fago") (R "g1") (R "nlt")
                          ]
                          (R "fago")
                          [R "bnb", R "bgo"]
                          [ .ops
                              (stLoadSP (R "fa_prev") S_POS 1250 ++
                               [ .callI64 (R "pk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                               , .cmpi64 (R "is_cm") .eq (R "pk") (R "c46")
                               ])
                          , .ifI64 (R "rcm") (R "is_cm")
                              [ .ops [ .callI64 (R "bmc") "tlean_surf_bump" [R "st"] ] ]
                              (R "bnb")
                              [ .ops
                                  [ .callI64 (R "isb") "tlean_surf_is_binder" [R "st"]
                                  , .cmpi64 (R "isb1") .eq (R "isb") (R "c1")
                                  ]
                              , .ifI64 (R "rbg") (R "isb1")
                                  [ .ops
                                      [ .callI64 (R "fa_k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      , .callI64 (R "fa_k1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                                      , .callI64 (R "fa_k2") "tlean_surf_peek_kind_at" [R "st", R "c2"]
                                      , .cmpi64 (R "fa_ibk") .eq (R "fa_k0") (R "c34")
                                      , .cmpi64 (R "fa_k1id") .eq (R "fa_k1") (R "c1")
                                      , .cmpi64 (R "fa_k2co") .eq (R "fa_k2") (R "c37")
                                      , .andi1 (R "fa_nbk") (R "fa_k1id") (R "fa_k2co")
                                      , .selectI64 (R "fa_nnbk") (R "fa_nbk") (R "c0") (R "c1")
                                      , .cmpi64 (R "fa_an0") .eq (R "fa_nnbk") (R "c1")
                                      , .andi1 (R "fa_anon_bk") (R "fa_ibk") (R "fa_an0")
                                      , .callI64 (R "open_k") "tlean_surf_bump" [R "st"]
                                      ]
                                  , .ifI64 (R "r_fab_bk") (R "fa_anon_bk")
                                      [ .ops
                                          [ .callI64 (R "fa_abty") "tlean_surf_binder_type" [R "st", R "c0", R "d1"]
                                          , .callI64 (R "fa_exrb") "tlean_surf_expect" [R "st", R "c35"]
                                          , .callI64 (R "fa_pab") "tlean_surf_push_loc" [R "st", R "c0", R "fa_abty"]
                                          , .addi64 (R "fa_bnb1") (R "bnb") (R "c1")
                                          ]
                                      ]
                                      (R "fa_bnb1")
                                      [ .whileI64 "bnm" [R "bnb"]
                                          [R "ni"]
                                          [ .callI64 (R "nk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .cmpi64 (R "nid") .eq (R "nk") (R "c1")
                                          , .cmpi64 (R "nlt2") .ult (R "ni") (R "c64")
                                          , .andi1 (R "ngo") (R "nid") (R "nlt2")
                                          ]
                                          (R "ngo")
                                          [R "bni"]
                                          ([ .callI64 (R "nv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                           , .callI64 (R "bmn") "tlean_surf_bump" [R "st"]
                                           ] ++
                                           stStoreSPArr OFF_S_BIND_HASH (R "bni") (R "nv") 130 ++
                                           [ .addi64 (R "bni1") (R "bni") (R "c1") ])
                                          [R "bni1"]
                                      , .ops
                                          (stLoadSP (R "fab_bt_nmv") S_NMVAR 2160 ++
                                           [ .callI64 (R "excl") "tlean_surf_expect" [R "st", R "c37"]
                                           , .callI64 (R "bty") "tlean_surf_binder_type" [R "st", R "c0", R "d1"]
                                           , .callI64 (R "pkc") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .cmpi64 (R "ic31") .eq (R "pkc") (R "c31")
                                          , .cmpi64 (R "ic33") .eq (R "pkc") (R "c33")
                                          , .cmpi64 (R "ic35") .eq (R "pkc") (R "c35")
                                          , .ori1 (R "icok0") (R "ic31") (R "ic33")
                                          , .ori1 (R "icok") (R "icok0") (R "ic35")
                                          , .callI64 (R "bmc2") "tlean_surf_bump" [R "st"]
                                          ])
                                      , .whileI64 "bps" [R "bnb"]
                                          [R "pi"]
                                          [ .cmpi64 (R "plt") .ult (R "pi") (.proj "bnm" 0) ]
                                          (R "plt")
                                          [R "bpi"]
                                          (stLoadSPArr (R "ph") OFF_S_BIND_HASH (R "bpi") 140 ++
                                           [ .subi64 (R "lsh") (R "bpi") (R "bnb")
                                           , .callI64 (R "bty_l") "tlean_k_e_lift" [R "st", R "bty", R "c0", R "lsh", R "f32"]
                                           , .callI64 (R "plb") "tlean_surf_push_loc" [R "st", R "ph", R "bty_l"]
                                           , .addi64 (R "bpi1") (R "bpi") (R "c1")
                                           ])
                                          [R "bpi1"]
                                      ]
                                      (.proj "bnm" 0)
                                  ]
                                  (R "r_fab_bk")
                                  [ .ops [ .cmpi64 (R "is_bare") .eq (R "pk") (R "c1") ]
                                  , .ifI64 (R "r_bare") (R "is_bare")
                                      [ .whileI64 "bnm_b" [R "bnb"]
                                          [R "ni_b"]
                                          [ .callI64 (R "nk_b") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .cmpi64 (R "nid_b") .eq (R "nk_b") (R "c1")
                                          , .cmpi64 (R "nlt2_b") .ult (R "ni_b") (R "c64")
                                          , .andi1 (R "ngo_b") (R "nid_b") (R "nlt2_b")
                                          ]
                                          (R "ngo_b")
                                          [R "bni_b"]
                                          ([ .callI64 (R "nv_b") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                           , .callI64 (R "bmn_b") "tlean_surf_bump" [R "st"]
                                           ] ++
                                           stStoreSPArr OFF_S_BIND_HASH (R "bni_b") (R "nv_b") 1450 ++
                                           [ .addi64 (R "bni1_b") (R "bni_b") (R "c1") ])
                                          [R "bni1_b"]
                                      , .ops
                                          [ .callI64 (R "pk_cl") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .constI64 (R "c84_fa") 84
                                          , .cmpi64 (R "has_cl_b") .eq (R "pk_cl") (R "c37")
                                          , .cmpi64 (R "has_mem_b") .eq (R "pk_cl") (R "c84_fa")
                                          ]
                                      , .ifI64 (R "r_bare_fin") (R "has_mem_b")
                                          [ .ops
                                              ([ .callI64 (R "bm_mfa") "tlean_surf_bump" [R "st"]
                                               , .callI64 (R "s_mfa") "tlean_surf_parse_add" [R "st", R "c0", R "d1"]
                                               , .constI64 (R "nf_mfa") 9999999
                                               , .constI64 (R "c2_mfa") 2
                                               , .constI64 (R "c3_mfa") 3
                                               , .callI64 (R "readyContainer") "tlean_surf_resolve_insts_from" [R "st", R "c0", R "c2"]
                                              , .callI64 (R "smfa_ty") "tlean_surf_infer_m" [R "st", R "s_mfa", R "f32"]
                                               , .callI64 (R "smfa_tyz") "tlean_surf_zonk" [R "st", R "smfa_ty", R "f32"]
                                               , .callI64 (R "smfa_tyw") "tlean_k_whnf" [R "st", R "smfa_tyz", R "f32"]
                                               ] ++
                                               stLoadSPArr (R "mfa_tg") OFF_E_TAG (R "smfa_tyw") 3700 ++
                                               stLoadSPArr (R "mfa_a") OFF_E_A (R "smfa_tyw") 3704 ++
                                               stLoadSPArr (R "mfa_b") OFF_E_B (R "smfa_tyw") 3708 ++
                                               [ .cmpi64 (R "mfa_ap") .eq (R "mfa_tg") (R "c3_mfa")
                                               , .cmpi64 (R "mfa_pi") .eq (R "mfa_tg") (R "c5")
                                               ])
                                          , .ifI64 (R "el_ty_mfa") (R "mfa_ap")
                                              [ .ops
                                                  ([ .callI64 (R "lastTy") "tlean_surf_infer_m" [R "st", R "mfa_b", R "f32"]
                                                   , .callI64 (R "lastWh") "tlean_k_whnf" [R "st", R "lastTy", R "f32"] ] ++
                                                   stLoadSPArr (R "lastTag") OFF_E_TAG (R "lastWh") 3800 ++
                                                   stLoadSPArr (R "priorTag") OFF_E_TAG (R "mfa_a") 3804 ++
                                                   stLoadSPArr (R "priorArg") OFF_E_B (R "mfa_a") 3808 ++
                                                   [ .cmpi64 (R "instanceArg") .eq (R "lastTag") (R "c3_mfa")
                                                   , .cmpi64 (R "hasPrior") .eq (R "priorTag") (R "c3_mfa")
                                                   , .andi1 (R "skipLast") (R "instanceArg") (R "hasPrior")
                                                   , .selectI64 (R "element") (R "skipLast") (R "priorArg") (R "mfa_b") ]) ]
                                              (R "element")
                                              [ .ifI64 (R "r_mfapi") (R "mfa_pi")
                                                  [] (R "mfa_a")
                                                  [ .ops
                                                      [ .callI64 (R "u1_mfa") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
                                                      , .callI64 (R "t0_mfa") "tlean_k_alloc_e" [R "st", R "c1", R "u1_mfa", R "c0", R "c0"]
                                                      , .callI64 (R "mv_mfa") "tlean_surf_mvar_alloc" [R "st", R "t0_mfa", R "c0"]
                                                      ]
                                                  ]
                                                  (R "mv_mfa")
                                              ]
                                              (R "r_mfapi")
                                          , .ops
                                              [ .constI64 (R "h_mem_fa") (surfHashBytes [77, 101, 109, 98, 101, 114, 115, 104, 105, 112, 46, 109, 101, 109])
                                              , .callI64 (R "mem_si_fa") "tlean_surf_lookup_sym" [R "st", R "h_mem_fa"]
                                              , .cmpi64 (R "mem_ok_fa") .ult (R "mem_si_fa") (R "nf_mfa")
                                              ]
                                          , .ifI64 (R "r_mfa_fin") (R "mem_ok_fa")
                                              [ .ops
                                                  (stLoadSPArr (R "mem_cid_fa") OFF_S_SYM_CID (R "mem_si_fa") 3712 ++
                                                   stLoadSPArr (R "mem_nu_fa") OFF_S_SYM_NUNIV (R "mem_si_fa") 3716)
                                              , .whileI64 "bps_mfa" [R "bnb"]
                                                  [R "pi_m"]
                                                  [ .cmpi64 (R "plt_m") .ult (R "pi_m") (.proj "bnm_b" 0) ]
                                                  (R "plt_m")
                                                  [R "bpi_m"]
                                                  (stLoadSPArr (R "ph_m") OFF_S_BIND_HASH (R "bpi_m") 3720 ++
                                                   [ .subi64 (R "dlt_m") (R "bpi_m") (R "bnb")
                                                   , .mulI64 (R "lsh_m") (R "dlt_m") (R "c2_mfa")
                                                   , .callI64 (R "el_ty_l") "tlean_k_e_lift" [R "st", R "el_ty_mfa", R "c0", R "lsh_m", R "f32"]
                                                   , .callI64 (R "pl_m1") "tlean_surf_push_loc" [R "st", R "ph_m", R "el_ty_l"]
                                                   , .addi64 (R "lsh_mp1") (R "lsh_m") (R "c1")
                                                   , .callI64 (R "s_mfa_l") "tlean_k_e_lift" [R "st", R "s_mfa", R "c0", R "lsh_mp1", R "f32"]
                                                   , .callI64 (R "eb0_m") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                                                   , .callI64 (R "mem_ty_m") "tlean_surf_apply_implicit_const" [R "st", R "mem_cid_fa", R "mem_nu_fa", R "s_mfa_l", R "eb0_m", R "c2_mfa"]
                                                   , .callI64 (R "pl_m2") "tlean_surf_push_loc" [R "st", R "c0", R "mem_ty_m"]
                                                   , .addi64 (R "bpi1_m") (R "bpi_m") (R "c1")
                                                   ])
                                                  [R "bpi1_m"]
                                              , .ops
                                                  [ .subi64 (R "nb_cnt") (.proj "bnm_b" 0) (R "bnb")
                                                  , .mulI64 (R "nb_cnt2") (R "nb_cnt") (R "c2_mfa")
                                                  , .addi64 (R "nb_tot_m") (R "bnb") (R "nb_cnt2")
                                                  ]
                                              ]
                                              (R "nb_tot_m")
                                              [ .ops (stStoreSP S_ERR (R "c1") 3724) ]
                                              (R "bnb")
                                          ]
                                          (R "r_mfa_fin")
                                          [ .ifI64 (R "bty_b") (R "has_cl_b")
                                              [ .ops
                                                  [ .callI64 (R "bm_clb") "tlean_surf_bump" [R "st"]
                                                  , .callI64 (R "bty_ex") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                                  ]
                                              ]
                                              (R "bty_ex")
                                              [ .ops
                                                  [ .callI64 (R "u1b") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
                                                  , .callI64 (R "t0b") "tlean_k_alloc_e" [R "st", R "c1", R "u1b", R "c0", R "c0"]
                                                  , .callI64 (R "bty_mv") "tlean_surf_mvar_alloc" [R "st", R "t0b", R "c0"]
                                                  ]
                                              ]
                                              (R "bty_mv")
                                          , .whileI64 "bps_b" [R "bnb"]
                                              [R "pi_b"]
                                              [ .cmpi64 (R "plt_b") .ult (R "pi_b") (.proj "bnm_b" 0) ]
                                              (R "plt_b")
                                              [R "bpi_b"]
                                              (stLoadSPArr (R "ph_b") OFF_S_BIND_HASH (R "bpi_b") 1500 ++
                                               [ .subi64 (R "lsh_b") (R "bpi_b") (R "bnb")
                                               , .callI64 (R "bty_lb") "tlean_k_e_lift" [R "st", R "bty_b", R "c0", R "lsh_b", R "f32"]
                                               , .callI64 (R "plb_b") "tlean_surf_push_loc" [R "st", R "ph_b", R "bty_lb"]
                                               , .addi64 (R "bpi1_b") (R "bpi_b") (R "c1")
                                               ])
                                              [R "bpi1_b"]
                                          ]
                                          (.proj "bnm_b" 0)
                                      ]
                                      (R "r_bare_fin")
                                      [ .ops (stStoreSP S_ERR (R "c1") 1550) ]
                                      (R "bnb")
                                  ]
                                  (R "r_bare")
                              ]
                              (R "rbg")
                          , .ops
                              (stLoadSP (R "fa_cur") S_POS 1560 ++
                               stLoadSP (R "fa_se") S_ERR 1570 ++
                               [ .cmpi64 (R "fa_adv") .ugt (R "fa_cur") (R "fa_prev")
                               , .cmpi64 (R "fa_se0") .eq (R "fa_se") (R "c0")
                               , .andi1 (R "fa_pok") (R "fa_adv") (R "fa_se0")
                               , .ori1 (R "fa_ok") (R "is_cm") (R "fa_pok")
                               , .selectI64 (R "fa_nse") (R "fa_ok") (R "fa_se") (R "c1")
                               ] ++
                               stStoreSP S_ERR (R "fa_nse") 1580 ++
                               [ .selectI64 (R "nnb") (R "is_cm") (R "bnb") (R "rcm")
                               , .selectI64 (R "ngo_raw") (R "is_cm") (R "c0") (R "c1")
                               , .selectI64 (R "ngo") (R "fa_ok") (R "ngo_raw") (R "c0")
                               ])
                          ]
                          [R "nnb", R "ngo"]
                      , .ops
                          (stLoadSP (R "fa_nmv0") S_NMVAR 2130 ++
                           [ .callI64 (R "fabody") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                           , .callI64 (R "fa_ri") "tlean_surf_resolve_insts_from" [R "st", R "fa_nmv0", R "c0"]
                           , .callI64 (R "ppfa") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                           ])
                      , .whileI64 "faw" [(.proj "fab" 0), R "fabody"]
                          [R "wi", R "wacc"]
                          [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                          (R "wg0")
                          [R "bwi", R "bwacc"]
                          ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                           , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                           ] ++
                           stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 160 ++
                           [ .callI64 (R "nwacc") "tlean_k_alloc_e" [R "st", R "c5", R "wty", R "bwacc", R "c0"] ])
                          [R "bwi1", R "nwacc"]
                      ]
                      (.proj "faw" 1)
                      [ .ops [ .cmpi64 (R "is_bd1") .eq (R "is_bd") (R "c1") ]
                      , .ifI64 (R "r_bd") (R "is_bd1")
                          -- (x : T) -> B or {x : T} -> B
                          [ .whileStmts "pib" [R "c0", R "c1"]
                              [R "nb", R "go"]
                              [ .cmpi64 (R "g1") .eq (R "go") (R "c1")
                              , .cmpi64 (R "nlt") .ult (R "nb") (R "c64")
                              , .andi1 (R "pigo") (R "g1") (R "nlt")
                              ]
                              (R "pigo")
                              [R "bnb", R "bgo"]
                              [ .ops
                                  (stLoadSP (R "pi_prev") S_POS 1650 ++
                                   [ .callI64 (R "isb") "tlean_surf_is_binder" [R "st"]
                                   , .cmpi64 (R "isb1") .eq (R "isb") (R "c1")
                                   ])
                              , .ifI64 (R "rbg2") (R "isb1")
                                  [ .ops
                                      [ .callI64 (R "pi_k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      , .callI64 (R "pi_k1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                                      , .callI64 (R "pi_k2") "tlean_surf_peek_kind_at" [R "st", R "c2"]
                                      , .cmpi64 (R "pi_ibk") .eq (R "pi_k0") (R "c34")
                                      , .cmpi64 (R "pi_k1id") .eq (R "pi_k1") (R "c1")
                                      , .cmpi64 (R "pi_k2co") .eq (R "pi_k2") (R "c37")
                                      , .andi1 (R "pi_nbk") (R "pi_k1id") (R "pi_k2co")
                                      , .selectI64 (R "pi_nnbk") (R "pi_nbk") (R "c0") (R "c1")
                                      , .cmpi64 (R "pi_an0") .eq (R "pi_nnbk") (R "c1")
                                      , .andi1 (R "pi_anon_bk") (R "pi_ibk") (R "pi_an0")
                                      , .callI64 (R "opk") "tlean_surf_bump" [R "st"]
                                      ]
                                  , .ifI64 (R "r_pib_bk") (R "pi_anon_bk")
                                      [ .ops
                                          [ .callI64 (R "pi_abty") "tlean_surf_binder_type" [R "st", R "c0", R "d1"]
                                          , .callI64 (R "pi_exrb") "tlean_surf_expect" [R "st", R "c35"]
                                          , .callI64 (R "pi_pab") "tlean_surf_push_loc" [R "st", R "c0", R "pi_abty"]
                                          , .addi64 (R "pi_bnb1") (R "bnb") (R "c1")
                                          ]
                                      ]
                                      (R "pi_bnb1")
                                      [ .whileI64 "bnm2" [R "bnb"]
                                          [R "ni"]
                                          [ .callI64 (R "nk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                          , .cmpi64 (R "nid") .eq (R "nk") (R "c1")
                                          , .cmpi64 (R "nlt2") .ult (R "ni") (R "c64")
                                          , .andi1 (R "ngo") (R "nid") (R "nlt2")
                                          ]
                                          (R "ngo")
                                          [R "bni"]
                                          ([ .callI64 (R "nv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                           , .callI64 (R "bmn") "tlean_surf_bump" [R "st"]
                                           ] ++
                                           stStoreSPArr OFF_S_BIND_HASH (R "bni") (R "nv") 170 ++
                                           [ .addi64 (R "bni1") (R "bni") (R "c1") ])
                                          [R "bni1"]
                                      , .ops
                                          (stLoadSP (R "pib_bt_nmv") S_NMVAR 2170 ++
                                           [ .callI64 (R "excl") "tlean_surf_expect" [R "st", R "c37"]
                                           , .callI64 (R "bty") "tlean_surf_binder_type" [R "st", R "c0", R "d1"]
                                           , .callI64 (R "bmc2") "tlean_surf_bump" [R "st"]
                                           ])
                                      , .whileI64 "bps2" [R "bnb"]
                                          [R "pi"]
                                          [ .cmpi64 (R "plt") .ult (R "pi") (.proj "bnm2" 0) ]
                                          (R "plt")
                                          [R "bpi"]
                                          (stLoadSPArr (R "ph") OFF_S_BIND_HASH (R "bpi") 180 ++
                                           [ .subi64 (R "lsh") (R "bpi") (R "bnb")
                                           , .callI64 (R "bty_l") "tlean_k_e_lift" [R "st", R "bty", R "c0", R "lsh", R "f32"]
                                           , .callI64 (R "plb") "tlean_surf_push_loc" [R "st", R "ph", R "bty_l"]
                                           , .addi64 (R "bpi1") (R "bpi") (R "c1")
                                           ])
                                          [R "bpi1"]
                                      ]
                                      (.proj "bnm2" 0)
                                  ]
                                  (R "r_pib_bk")
                                  [ .ops [ .addi64 (R "z") (R "bnb") (R "c0") ] ]
                                  (R "z")
                              , .ops
                                  (stLoadSP (R "pi_cur") S_POS 1900 ++
                                   stLoadSP (R "pi_se") S_ERR 1910 ++
                                   [ .cmpi64 (R "pi_adv") .ugt (R "pi_cur") (R "pi_prev")
                                   , .cmpi64 (R "pi_se0") .eq (R "pi_se") (R "c0")
                                   , .andi1 (R "pi_pok") (R "pi_adv") (R "pi_se0")
                                   , .andi1 (R "pi_good") (R "isb1") (R "pi_pok")
                                   , .selectI64 (R "pi_err_v") (R "pi_pok") (R "pi_se") (R "c1")
                                   , .selectI64 (R "pi_nse") (R "isb1") (R "pi_err_v") (R "pi_se")
                                   ] ++
                                   stStoreSP S_ERR (R "pi_nse") 1920 ++
                                   [ .selectI64 (R "ngo") (R "pi_good") (R "c1") (R "c0") ])
                              ]
                              [R "rbg2", R "ngo"]
                          , .ops
                              (stLoadSP (R "pi_nmv0") S_NMVAR 2140 ++
                               [ .callI64 (R "exar") "tlean_surf_expect" [R "st", R "c39"]
                               , .callI64 (R "pibody") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                               , .callI64 (R "pi_ri") "tlean_surf_resolve_insts_from" [R "st", R "pi_nmv0", R "c0"]
                               , .callI64 (R "pppi") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                               ])
                          , .whileI64 "piw" [(.proj "pib" 0), R "pibody"]
                              [R "wi", R "wacc"]
                              [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                              (R "wg0")
                              [R "bwi", R "bwacc"]
                              ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                               , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                               ] ++
                               stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 200 ++
                               [ .callI64 (R "nwacc") "tlean_k_alloc_e" [R "st", R "c5", R "wty", R "bwacc", R "c0"] ])
                              [R "bwi1", R "nwacc"]
                          ]
                          (.proj "piw" 1)
                          -- eq (-> expr)?
                          [ .ops
                              [ .callI64 (R "lhs") "tlean_surf_parse_eq" [R "st", R "exp", R "d1"]
                              , .callI64 (R "ka") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                              , .cmpi64 (R "is_ar") .eq (R "ka") (R "c39")
                              , .callI64 (R "ka1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                              , .constI64 (R "mulTk") 68
                              , .cmpi64 (R "star") .eq (R "ka1") (R "mulTk")
                                 , .constI64 (R "equivToken") 100
                                 , .cmpi64 (R "equiv") .eq (R "ka") (R "equivToken")
                                 , .ori1 (R "homOp") (R "is_ar") (R "equiv")
                                 , .andi1 (R "mulArrow") (R "homOp") (R "star")
                                 , .constI64 (R "addTk") 42
                                 , .cmpi64 (R "plus") .eq (R "ka1") (R "addTk")
                                 , .callI64 (R "ka2") "tlean_surf_peek_kind_at" [R "st", R "c2"]
                                 , .cmpi64 (R "ringStar") .eq (R "ka2") (R "mulTk")
                                 , .andi1 (R "addMul") (R "plus") (R "ringStar")
                                 , .andi1 (R "ringArrow") (R "is_ar") (R "addMul")
                                 , .ori1 (R "homArrow") (R "mulArrow") (R "ringArrow")
                              ]
                          , .ifI64 (R "arrowResult") (R "homArrow")
                            [ .ops
                                  [ .callI64 (R "advanceArrow") "tlean_surf_bump" [R "st"] ]
                              , .ifI64 (R "skipPlus") (R "ringArrow")
                                  [ .ops [ .callI64 (R "advancePlus") "tlean_surf_bump" [R "st"] ] ]
                                  (R "advancePlus") [] (R "c0")
                              , .ops
                                [ .callI64 (R "advanceStar") "tlean_surf_bump" [R "st"]
                                , .callI64 (R "codomain") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                , .constI64 (R "monoidHash") (surfHashBytes [77, 111, 110, 111, 105, 100, 72, 111, 109])
                                     , .constI64 (R "equivHash") (surfHashBytes [77, 117, 108, 69, 113, 117, 105, 118])
                                   , .constI64 (R "ringHash") (surfHashBytes [82, 105, 110, 103, 72, 111, 109]) -- RingHom
                                   , .selectI64 (R "mapHash") (R "ringArrow") (R "ringHash") (R "monoidHash")
                                   , .selectI64 (R "homHash") (R "equiv") (R "equivHash") (R "mapHash")
                                , .callI64 (R "homIndex") "tlean_surf_lookup_sym" [R "st", R "homHash"]
                                , .constI64 (R "absent") 9999999
                                , .cmpi64 (R "homKnown") .ult (R "homIndex") (R "absent") ]
                            , .ifI64 (R "homResult") (R "homKnown")
                                [ .ops
                                    (stLoadSPArr (R "homCid") OFF_S_SYM_CID (R "homIndex") 2700 ++
                                     stLoadSPArr (R "homNu") OFF_S_SYM_NUNIV (R "homIndex") 2710)
                                , .ifI64 (R "source") (R "equiv")
                                    [ .ops [ .callI64 (R "sourceTy") "tlean_surf_carrier" [R "st", R "lhs"] ] ]
                                    (R "sourceTy") [] (R "lhs")
                                , .ifI64 (R "target") (R "equiv")
                                    [ .ops [ .callI64 (R "targetTy") "tlean_surf_carrier" [R "st", R "codomain"] ] ]
                                    (R "targetTy") [] (R "codomain")
                                 , .ops
                                     ([ .callI64 (R "sourceSort") "tlean_surf_sort_level" [R "st", R "source"]
                                      , .callI64 (R "targetSort") "tlean_surf_sort_level" [R "st", R "target"] ] ++
                                      stLoadSPArr (R "sTag") OFF_U_TAG (R "sourceSort") 2760 ++
                                      stLoadSPArr (R "sBase") OFF_U_A (R "sourceSort") 2770 ++
                                      stLoadSPArr (R "tTag") OFF_U_TAG (R "targetSort") 2780 ++
                                      stLoadSPArr (R "tBase") OFF_U_A (R "targetSort") 2790 ++
                                      [ .cmpi64 (R "sSucc") .eq (R "sTag") (R "c1")
                                      , .cmpi64 (R "tSucc") .eq (R "tTag") (R "c1")
                                      , .selectI64 (R "sU") (R "sSucc") (R "sBase") (R "c0")
                                      , .selectI64 (R "tU") (R "tSucc") (R "tBase") (R "c0")
                                      , .callI64 (R "homType") "tlean_surf_apply_at_level"
                                          [R "st", R "homCid", R "homNu", R "source", R "target", R "c2", R "sU", R "tU"] ])
                                ] (R "homType")
                                [ .ops (stStoreSP S_ERR (R "c1") 2720) ] (R "c0")
                            ] (R "homResult")
                            [ .ifI64 (R "r_ar") (R "is_ar")
                              [ .ops
                                  (stLoadSP (R "ar_nmv0") S_NMVAR 2150 ++
                                   [ .callI64 (R "bmar") "tlean_surf_bump" [R "st"]
                                   , .callI64 (R "pla") "tlean_surf_push_loc" [R "st", R "c0", R "lhs"]
                                   , .callI64 (R "rhs") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                   , .callI64 (R "ar_ri") "tlean_surf_resolve_insts_from" [R "st", R "ar_nmv0", R "c0"]
                                   , .callI64 (R "ppa") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                                   , .callI64 (R "ear") "tlean_k_alloc_e" [R "st", R "c5", R "lhs", R "rhs", R "c0"]
                                   ])
                              ]
                              (R "ear")
                              []
                              (R "lhs")
                          ]
                            (R "r_ar")
                          ] (R "arrowResult")
                      ]
                      (R "r_bd")
                  ]
                  (R "r_fa")
              ]
              (R "r_ex")
              ]
              (R "r_lt")
          ]
          (R "r_fn")
          [ .ops (stStoreSP S_ERR (R "c1") 210) ]
          (R "c0")
      ]
  }

/-- `@tlean_surf_skip_tac_sep(%st) -> i64` -/
def lowerSurfSkipTacSep : MLIRFunc :=
  { name := "tlean_surf_skip_tac_sep"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "c1"
  , stmts :=
      [ .ops [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c45") 45, .constI64 (R "c49") 49 ]
      , .whileI64 "sk" [R "c1"]
          [R "go"]
          [ .callI64 (R "k") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_sc") .eq (R "k") (R "c45")
          , .cmpi64 (R "is_cd") .eq (R "k") (R "c49")
          , .ori1 (R "is_sep") (R "is_sc") (R "is_cd")
          ]
          (R "is_sep")
          [R "bgo"]
          [ .callI64 (R "bm") "tlean_surf_bump" [R "st"] ]
          [R "c1"]
      ]
  }

/-- `@tlean_surf_is_tac_start(%st) -> i64` -/
def lowerSurfIsTacStart : MLIRFunc :=
  let hRfl := surfHashBytes [114, 102, 108]
  let hAsm := surfHashBytes [97, 115, 115, 117, 109, 112, 116, 105, 111, 110]
  let hExact := surfHashBytes [101, 120, 97, 99, 116]
  let hIntro := surfHashBytes [105, 110, 116, 114, 111]
  let hApply := surfHashBytes [97, 112, 112, 108, 121]
  let hHave := surfHashBytes [104, 97, 118, 101]
  let hCtor := surfHashBytes [99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114]
  let hLeft := surfHashBytes [108, 101, 102, 116]
  let hRight := surfHashBytes [114, 105, 103, 104, 116]
  let hUse := surfHashBytes [117, 115, 101]
  let hRefine := surfHashBytes [114, 101, 102, 105, 110, 101]
  let hTrivial := surfHashBytes [116, 114, 105, 118, 105, 97, 108]
  let hContra := surfHashBytes [99, 111, 110, 116, 114, 97, 100, 105, 99, 116, 105, 111, 110]
  let hCases := surfHashBytes [99, 97, 115, 101, 115]
  let hRw := surfHashBytes [114, 119]
  let hSimp := surfHashBytes [115, 105, 109, 112]
  let hExt := surfHashBytes [101, 120, 116]
  let hObtain := surfHashBytes [111, 98, 116, 97, 105, 110]
  let hRcases := surfHashBytes [114, 99, 97, 115, 101, 115]
  let hUnfold := surfHashBytes [117, 110, 102, 111, 108, 100]
  let hShow := surfHashBytes [115, 104, 111, 119]
  let hByCases := surfHashBytes [98, 121, 95, 99, 97, 115, 101, 115]
  let hByContra := surfHashBytes [98, 121, 95, 99, 111, 110, 116, 114, 97]
  let hPushNeg := surfHashBytes [112, 117, 115, 104, 95, 110, 101, 103]
  let hSubst := surfHashBytes [115, 117, 98, 115, 116]
  let hCongr := surfHashBytes [99, 111, 110, 103, 114]
  let hSpec := surfHashBytes [115, 112, 101, 99, 105, 97, 108, 105, 122, 101]
  let hClear := surfHashBytes [99, 108, 101, 97, 114]
  let hExfalso := surfHashBytes [101, 120, 102, 97, 108, 115, 111]
  let hNormNum := surfHashBytes [110, 111, 114, 109, 95, 110, 117, 109]
  let hOmega := surfHashBytes [111, 109, 101, 103, 97]
  let hLinarith := surfHashBytes [108, 105, 110, 97, 114, 105, 116, 104]
  let hRing := surfHashBytes [114, 105, 110, 103]
  { name := "tlean_surf_is_tac_start"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c18") 18, .constI64 (R "c45") 45, .constI64 (R "c49") 49, .constI64 (R "c61") 61 ]
      , .whileI64 "it" [R "c0"]
          [R "idx"]
          [ .callI64 (R "k") "tlean_surf_peek_kind_at" [R "st", R "idx"]
          , .cmpi64 (R "is_sc") .eq (R "k") (R "c45")
          , .cmpi64 (R "is_cd") .eq (R "k") (R "c49")
          , .ori1 (R "is_sep") (R "is_sc") (R "is_cd")
          ]
          (R "is_sep")
          [R "bidx"]
          [ .addi64 (R "nidx") (R "bidx") (R "c1") ]
          [R "nidx"]
      , .ops
          [ .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", (.proj "it" 0)]
          , .callI64 (R "v0") "tlean_surf_peek_val_at" [R "st", (.proj "it" 0)]
          , .cmpi64 (R "is_let") .eq (R "k0") (R "c18")
          , .cmpi64 (R "is_exs") .eq (R "k0") (R "c61")
          , .cmpi64 (R "is_id") .eq (R "k0") (R "c1")
          , .ori1 (R "is_kw") (R "is_let") (R "is_exs")
          ]
      , .ifI64 (R "res") (R "is_kw")
          [] (R "c1")
          [ .ifI64 (R "rid") (R "is_id")
              [ .ops
                  [ .constI64 (R "h1") hRfl, .constI64 (R "h2") hAsm, .constI64 (R "h3") hExact
                  , .constI64 (R "h4") hIntro, .constI64 (R "h5") hApply, .constI64 (R "h6") hHave
                  , .constI64 (R "h7") hCtor, .constI64 (R "h8") hLeft, .constI64 (R "h9") hRight
                  , .constI64 (R "h10") hUse, .constI64 (R "h11") hRefine, .constI64 (R "h12") hTrivial
                  , .constI64 (R "h13") hContra, .constI64 (R "h14") hCases, .constI64 (R "h15") hRw
                  , .constI64 (R "h16") hSimp, .constI64 (R "h17") hExt
                  , .constI64 (R "h18") hObtain, .constI64 (R "h19") hRcases
                  , .constI64 (R "h20") hUnfold, .constI64 (R "h21") hShow
                  , .constI64 (R "h22") hByCases, .constI64 (R "h23") hByContra
                  , .constI64 (R "h24") hPushNeg, .constI64 (R "h25") hSubst
                  , .constI64 (R "h26") hCongr, .constI64 (R "h27") hSpec
                  , .constI64 (R "h28") hClear, .constI64 (R "h29") hExfalso
                  , .constI64 (R "h30") hNormNum, .constI64 (R "h31") hOmega
                  , .constI64 (R "h32") hLinarith, .constI64 (R "h33") hRing
                  , .cmpi64 (R "m1") .eq (R "v0") (R "h1"), .cmpi64 (R "m2") .eq (R "v0") (R "h2")
                  , .cmpi64 (R "m3") .eq (R "v0") (R "h3"), .cmpi64 (R "m4") .eq (R "v0") (R "h4")
                  , .cmpi64 (R "m5") .eq (R "v0") (R "h5"), .cmpi64 (R "m6") .eq (R "v0") (R "h6")
                  , .cmpi64 (R "m7") .eq (R "v0") (R "h7"), .cmpi64 (R "m8") .eq (R "v0") (R "h8")
                  , .cmpi64 (R "m9") .eq (R "v0") (R "h9"), .cmpi64 (R "m10") .eq (R "v0") (R "h10")
                  , .cmpi64 (R "m11") .eq (R "v0") (R "h11"), .cmpi64 (R "m12") .eq (R "v0") (R "h12")
                  , .cmpi64 (R "m13") .eq (R "v0") (R "h13"), .cmpi64 (R "m14") .eq (R "v0") (R "h14")
                  , .cmpi64 (R "m15") .eq (R "v0") (R "h15"), .cmpi64 (R "m16") .eq (R "v0") (R "h16")
                  , .cmpi64 (R "m17") .eq (R "v0") (R "h17"), .cmpi64 (R "m18") .eq (R "v0") (R "h18")
                  , .cmpi64 (R "m19") .eq (R "v0") (R "h19"), .cmpi64 (R "m20") .eq (R "v0") (R "h20")
                  , .cmpi64 (R "m21") .eq (R "v0") (R "h21"), .cmpi64 (R "m22") .eq (R "v0") (R "h22")
                  , .cmpi64 (R "m23") .eq (R "v0") (R "h23"), .cmpi64 (R "m24") .eq (R "v0") (R "h24")
                  , .cmpi64 (R "m25") .eq (R "v0") (R "h25"), .cmpi64 (R "m26") .eq (R "v0") (R "h26")
                  , .cmpi64 (R "m27") .eq (R "v0") (R "h27"), .cmpi64 (R "m28") .eq (R "v0") (R "h28")
                  , .cmpi64 (R "m29") .eq (R "v0") (R "h29"), .cmpi64 (R "m30") .eq (R "v0") (R "h30")
                  , .cmpi64 (R "m31") .eq (R "v0") (R "h31"), .cmpi64 (R "m32") .eq (R "v0") (R "h32")
                  , .cmpi64 (R "m33") .eq (R "v0") (R "h33")
                  , .ori1 (R "o1") (R "m1") (R "m2"), .ori1 (R "o2") (R "m3") (R "m4")
                  , .ori1 (R "o3") (R "m5") (R "m6"), .ori1 (R "o4") (R "m7") (R "m8")
                  , .ori1 (R "o5") (R "m9") (R "m10"), .ori1 (R "o6") (R "m11") (R "m12")
                  , .ori1 (R "o7") (R "m13") (R "m14"), .ori1 (R "o8") (R "m15") (R "m16")
                  , .ori1 (R "o9") (R "m17") (R "m18"), .ori1 (R "o10") (R "m19") (R "m20")
                  , .ori1 (R "o11") (R "m21") (R "m22"), .ori1 (R "o12") (R "m23") (R "m24")
                  , .ori1 (R "o13") (R "m25") (R "m26"), .ori1 (R "o14") (R "m27") (R "m28")
                  , .ori1 (R "o15") (R "m29") (R "m30"), .ori1 (R "o16") (R "m31") (R "m32")
                  , .ori1 (R "p1") (R "o1") (R "o2"), .ori1 (R "p2") (R "o3") (R "o4")
                  , .ori1 (R "p3") (R "o5") (R "o6"), .ori1 (R "p4") (R "o7") (R "o8")
                  , .ori1 (R "p5") (R "o9") (R "o10"), .ori1 (R "p6") (R "o11") (R "o12")
                  , .ori1 (R "p7") (R "o13") (R "o14"), .ori1 (R "p8") (R "o15") (R "o16")
                  , .ori1 (R "q1") (R "p1") (R "p2"), .ori1 (R "q2") (R "p3") (R "p4")
                  , .ori1 (R "q3") (R "p5") (R "p6"), .ori1 (R "q4") (R "p7") (R "p8")
                  , .ori1 (R "q12") (R "q1") (R "q2"), .ori1 (R "q34") (R "q3") (R "q4")
                  , .ori1 (R "qall") (R "q12") (R "q34"), .ori1 (R "mall") (R "qall") (R "m33")
                  , .selectI64 (R "idv") (R "mall") (R "c1") (R "c0")
                  ]
              ] (R "idv") [] (R "c0")
          ] (R "rid")
      ]
  }

/-- `@tlean_surf_e_eq(%st, %e1, %e2, %fuel) -> i64` -/
def lowerSurfEEq : MLIRFunc :=
  { name := "tlean_surf_e_eq"
  , params := [(R "st", .ptr), (R "e1", .i64), (R "e2", .i64), (R "fuel", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
          , .constI64 (R "c4") 4, .constI64 (R "c5") 5, .constI64 (R "c6") 6, .constI64 (R "c7") 7
          , .constI64 (R "c8") 8, .constI64 (R "c9") 9
          , .constI64 (R "f16") 16, .constI64 (R "f8") 8
          , .cmpi64 (R "same") .eq (R "e1") (R "e2")
          ]
      , .ifI64 (R "res") (R "same")
          [] (R "c1")
          [ .ops [ .cmpi64 (R "hasf") .ugt (R "fuel") (R "c0") ]
          , .ifI64 (R "r_f") (R "hasf")
              [ .ops
                  ([ .subi64 (R "nf") (R "fuel") (R "c1") ] ++
                   stLoadSPArr (R "t1") OFF_E_TAG (R "e1") 10 ++
                   stLoadSPArr (R "t2") OFF_E_TAG (R "e2") 20 ++
                   [ .cmpi64 (R "teq") .eq (R "t1") (R "t2") ])
              , .ifI64 (R "r_t") (R "teq")
                  [ .ops
                      (stLoadSPArr (R "a1") OFF_E_A (R "e1") 30 ++
                       stLoadSPArr (R "b1") OFF_E_B (R "e1") 40 ++
                       stLoadSPArr (R "c1v") OFF_E_C (R "e1") 50 ++
                       stLoadSPArr (R "a2") OFF_E_A (R "e2") 60 ++
                       stLoadSPArr (R "b2") OFF_E_B (R "e2") 70 ++
                       stLoadSPArr (R "c2v") OFF_E_C (R "e2") 80 ++
                       [ .cmpi64 (R "is0") .eq (R "t1") (R "c0")
                       , .cmpi64 (R "is7") .eq (R "t1") (R "c7")
                       , .cmpi64 (R "is8") .eq (R "t1") (R "c8")
                       , .ori1 (R "is07") (R "is0") (R "is7")
                       , .ori1 (R "is_atom") (R "is07") (R "is8")
                       , .cmpi64 (R "is1") .eq (R "t1") (R "c1")
                       , .cmpi64 (R "is2") .eq (R "t1") (R "c2")
                       , .cmpi64 (R "is6") .eq (R "t1") (R "c6")
                       , .cmpi64 (R "is9") .eq (R "t1") (R "c9")
                       ])
                  , .ifI64 (R "r_at") (R "is_atom")
                      [ .ops [ .cmpi64 (R "aeq") .eq (R "a1") (R "a2"), .selectI64 (R "av") (R "aeq") (R "c1") (R "c0") ] ]
                      (R "av")
                      [ .ifI64 (R "r_s") (R "is1")
                          [ .ops [ .callI64 (R "ueq") "tlean_k_u_eq" [R "st", R "a1", R "a2"] ] ]
                          (R "ueq")
                          [ .ifI64 (R "r_c") (R "is2")
                              [ .ops [ .cmpi64 (R "ceq") .eq (R "a1") (R "a2") ]
                              , .ifI64 (R "rc2") (R "ceq")
                                  [ .ops [ .cmpi64 (R "beq") .eq (R "b1") (R "b2") ]
                                  , .ifI64 (R "rc3") (R "beq")
                                      [] (R "c1")
                                      [ .ops [ .callI64 (R "deqc") "tlean_k_is_def_eq" [R "st", R "e1", R "e2", R "f8"] ] ]
                                      (R "deqc")
                                  ] (R "rc3") [] (R "c0")
                              ] (R "rc2")
                              [ .ifI64 (R "r_6") (R "is6")
                                  [ .ops
                                      [ .callI64 (R "eq7a") "tlean_surf_e_eq" [R "st", R "a1", R "a2", R "nf"]
                                      , .callI64 (R "eq7b") "tlean_surf_e_eq" [R "st", R "b1", R "b2", R "nf"]
                                      , .callI64 (R "eq7c") "tlean_surf_e_eq" [R "st", R "c1v", R "c2v", R "nf"]
                                      , .cmpi64 (R "o7a") .eq (R "eq7a") (R "c1")
                                      , .cmpi64 (R "o7b") .eq (R "eq7b") (R "c1")
                                      , .cmpi64 (R "o7c") .eq (R "eq7c") (R "c1")
                                      , .andi1 (R "o7ab") (R "o7a") (R "o7b")
                                      , .andi1 (R "o7abc") (R "o7ab") (R "o7c")
                                      , .selectI64 (R "v7") (R "o7abc") (R "c1") (R "c0")
                                      ]
                                  ] (R "v7")
                                  [ .ifI64 (R "r_9") (R "is9")
                                      [ .ops
                                          [ .cmpi64 (R "p9a") .eq (R "a1") (R "a2")
                                          , .cmpi64 (R "p9b") .eq (R "b1") (R "b2")
                                          , .callI64 (R "eq9c") "tlean_surf_e_eq" [R "st", R "c1v", R "c2v", R "nf"]
                                          , .cmpi64 (R "p9c") .eq (R "eq9c") (R "c1")
                                          , .andi1 (R "p9ab") (R "p9a") (R "p9b")
                                          , .andi1 (R "p9all") (R "p9ab") (R "p9c")
                                          , .selectI64 (R "v9") (R "p9all") (R "c1") (R "c0")
                                          ]
                                      ] (R "v9")
                                      [ .ops
                                          [ .callI64 (R "eq2a") "tlean_surf_e_eq" [R "st", R "a1", R "a2", R "nf"]
                                          , .callI64 (R "eq2b") "tlean_surf_e_eq" [R "st", R "b1", R "b2", R "nf"]
                                          , .cmpi64 (R "o2a") .eq (R "eq2a") (R "c1")
                                          , .cmpi64 (R "o2b") .eq (R "eq2b") (R "c1")
                                          , .andi1 (R "o2ab") (R "o2a") (R "o2b")
                                          , .selectI64 (R "v2") (R "o2ab") (R "c1") (R "c0")
                                          ]
                                      ] (R "v2")
                                  ] (R "r_9")
                              ] (R "r_6")
                          ] (R "r_c")
                      ] (R "r_s")
                  ] (R "r_at")
                  [] (R "c0")
              ] (R "r_t")
              [] (R "c0")
          ] (R "r_f")
      ]
  }

/-- `@tlean_surf_replace_expr(%st, %pat, %repl, %target, %fuel) -> i64` -/
def lowerSurfReplaceExpr : MLIRFunc :=
  { name := "tlean_surf_replace_expr"
  , params := [(R "st", .ptr), (R "pat", .i64), (R "repl", .i64), (R "target", .i64), (R "fuel", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c3") 3
          , .constI64 (R "c4") 4, .constI64 (R "c5") 5, .constI64 (R "c6") 6, .constI64 (R "c9") 9
          , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128
          , .cmpi64 (R "hasf") .ugt (R "fuel") (R "c0")
          ]
      , .ifI64 (R "res") (R "hasf")
          [ .ops
              [ .subi64 (R "nf") (R "fuel") (R "c1")
              , .callI64 (R "hit") "tlean_surf_e_eq" [R "st", R "pat", R "target", R "f32"]
              , .cmpi64 (R "is_hit") .eq (R "hit") (R "c1")
              ]
          , .ifI64 (R "r_h") (R "is_hit")
              [] (R "repl")
              [ .ops
                  (stLoadSPArr (R "tg") OFF_E_TAG (R "target") 10 ++
                   stLoadSPArr (R "ea") OFF_E_A (R "target") 20 ++
                   stLoadSPArr (R "eb") OFF_E_B (R "target") 30 ++
                   stLoadSPArr (R "ec") OFF_E_C (R "target") 40 ++
                   [ .cmpi64 (R "is_app") .eq (R "tg") (R "c3")
                   , .cmpi64 (R "is_lam") .eq (R "tg") (R "c4")
                   , .cmpi64 (R "is_all") .eq (R "tg") (R "c5")
                   , .ori1 (R "is_bind") (R "is_lam") (R "is_all")
                   , .cmpi64 (R "is_let") .eq (R "tg") (R "c6")
                   , .cmpi64 (R "is_prj") .eq (R "tg") (R "c9")
                   ])
              , .ifI64 (R "r_a") (R "is_app")
                  [ .ops
                      [ .callI64 (R "na") "tlean_surf_replace_expr" [R "st", R "pat", R "repl", R "ea", R "nf"]
                      , .callI64 (R "nb") "tlean_surf_replace_expr" [R "st", R "pat", R "repl", R "eb", R "nf"]
                      , .callI64 (R "app_e") "tlean_k_alloc_e" [R "st", R "c3", R "na", R "nb", R "c0"]
                      ]
                  ] (R "app_e")
                  [ .ifI64 (R "r_b") (R "is_bind")
                      [ .ops
                          [ .callI64 (R "na_b") "tlean_surf_replace_expr" [R "st", R "pat", R "repl", R "ea", R "nf"]
                          , .callI64 (R "pat1") "tlean_k_e_lift" [R "st", R "pat", R "c0", R "c1", R "f32"]
                          , .callI64 (R "repl1") "tlean_k_e_lift" [R "st", R "repl", R "c0", R "c1", R "f32"]
                          , .callI64 (R "nb_b") "tlean_surf_replace_expr" [R "st", R "pat1", R "repl1", R "eb", R "nf"]
                          , .callI64 (R "bind_e") "tlean_k_alloc_e" [R "st", R "tg", R "na_b", R "nb_b", R "c0"]
                          ]
                      ] (R "bind_e")
                      [ .ifI64 (R "r_l") (R "is_let")
                          [ .ops
                              [ .callI64 (R "na_l") "tlean_surf_replace_expr" [R "st", R "pat", R "repl", R "ea", R "nf"]
                              , .callI64 (R "nb_l") "tlean_surf_replace_expr" [R "st", R "pat", R "repl", R "eb", R "nf"]
                              , .callI64 (R "pat1l") "tlean_k_e_lift" [R "st", R "pat", R "c0", R "c1", R "f32"]
                              , .callI64 (R "repl1l") "tlean_k_e_lift" [R "st", R "repl", R "c0", R "c1", R "f32"]
                              , .callI64 (R "nc_l") "tlean_surf_replace_expr" [R "st", R "pat1l", R "repl1l", R "ec", R "nf"]
                              , .callI64 (R "let_e") "tlean_k_alloc_e" [R "st", R "c6", R "na_l", R "nb_l", R "nc_l"]
                              ]
                          ] (R "let_e")
                          [ .ifI64 (R "r_p") (R "is_prj")
                              [ .ops
                                  [ .callI64 (R "nc_p") "tlean_surf_replace_expr" [R "st", R "pat", R "repl", R "ec", R "nf"]
                                  , .callI64 (R "prj_e") "tlean_k_alloc_e" [R "st", R "c9", R "ea", R "eb", R "nc_p"]
                                  ]
                              ] (R "prj_e")
                              [] (R "target")
                          ] (R "r_p")
                      ] (R "r_l")
                  ] (R "r_b")
              ] (R "r_a")
          ] (R "r_h")
          [] (R "target")
      ]
  }

/-- `@tlean_surf_find_assumption(%st, %goal) -> i64` -/
def lowerSurfFindAssumption : MLIRFunc :=
  { name := "tlean_surf_find_assumption"
  , params := [(R "st", .ptr), (R "goal", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "fa" 1
  , stmts :=
      [ .ops (stLoadSP (R "nloc") S_NLOC 10 ++ [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "f32") 32 ])
      , .whileStmts "fa" [R "c0", R "c0", R "c1"]
          [R "idx", R "found", R "ago"]
          [ .cmpi64 (R "alt") .ult (R "idx") (R "nloc")
          , .cmpi64 (R "ag1") .eq (R "ago") (R "c1")
          , .andi1 (R "ag") (R "alt") (R "ag1")
          ]
          (R "ag")
          [R "bidx", R "bfnd", R "bago"]
          [ .ops
              ([ .subi64 (R "n_m1") (R "nloc") (R "c1")
               , .subi64 (R "li") (R "n_m1") (R "bidx")
               , .addi64 (R "bidx1") (R "bidx") (R "c1")
               ] ++
               stLoadSPArr (R "lty") OFF_S_LOC_TY (R "li") 20 ++
               [ .callI64 (R "lifted") "tlean_k_e_lift" [R "st", R "lty", R "c0", R "bidx1", R "f32"]
               , .callI64 (R "deq") "tlean_k_is_def_eq" [R "st", R "lifted", R "goal", R "f32"]
               , .cmpi64 (R "hit") .eq (R "deq") (R "c1")
               ])
          , .ifI64 (R "nfnd") (R "hit")
              [ .ops [ .callI64 (R "bv") "tlean_k_alloc_e" [R "st", R "c0", R "bidx", R "c0", R "c0"] ] ]
              (R "bv")
              [] (R "bfnd")
          , .ops [ .selectI64 (R "nago") (R "hit") (R "c0") (R "c1") ]
          ]
          [R "bidx1", R "nfnd", R "nago"]
      ]
  }

/-- `@tlean_surf_find_false(%st) -> i64` -/
def lowerSurfFindFalse : MLIRFunc :=
  { name := "tlean_surf_find_false"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "ff" 1
  , stmts :=
      [ .ops (stLoadSP (R "nloc") S_NLOC 10 ++ [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "f32") 32, .constI64 (R "cf") SCID_FALSE ])
      , .whileStmts "ff" [R "c0", R "c0", R "c1"]
          [R "idx", R "found", R "ago"]
          [ .cmpi64 (R "alt") .ult (R "idx") (R "nloc")
          , .cmpi64 (R "ag1") .eq (R "ago") (R "c1")
          , .andi1 (R "ag") (R "alt") (R "ag1")
          ]
          (R "ag")
          [R "bidx", R "bfnd", R "bago"]
          [ .ops
              ([ .subi64 (R "n_m1") (R "nloc") (R "c1")
               , .subi64 (R "li") (R "n_m1") (R "bidx")
               , .addi64 (R "bidx1") (R "bidx") (R "c1")
               ] ++
               stLoadSPArr (R "lty") OFF_S_LOC_TY (R "li") 20 ++
               [ .callI64 (R "lifted") "tlean_k_e_lift" [R "st", R "lty", R "c0", R "bidx1", R "f32"]
               , .callI64 (R "wl") "tlean_k_whnf" [R "st", R "lifted", R "f32"]
               ] ++
               stLoadSPArr (R "tg") OFF_E_TAG (R "wl") 30 ++
               stLoadSPArr (R "cid") OFF_E_A (R "wl") 40 ++
               [ .cmpi64 (R "is_c") .eq (R "tg") (R "c2")
               , .cmpi64 (R "is_f") .eq (R "cid") (R "cf")
               , .andi1 (R "hit") (R "is_c") (R "is_f")
               ])
          , .ifI64 (R "nfnd") (R "hit")
              [ .ops [ .callI64 (R "bv") "tlean_k_alloc_e" [R "st", R "c0", R "bidx", R "c0", R "c0"] ] ]
              (R "bv")
              [] (R "bfnd")
          , .ops [ .selectI64 (R "nago") (R "hit") (R "c0") (R "c1") ]
          ]
          [R "bidx1", R "nfnd", R "nago"]
      ]
  }

/-- `@tlean_surf_find_contra(%st) -> i64` -/
def lowerSurfFindContra : MLIRFunc :=
  { name := "tlean_surf_find_contra"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "fc" 1
  , stmts :=
      [ .ops (stLoadSP (R "nloc") S_NLOC 10 ++ [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3, .constI64 (R "c5") 5, .constI64 (R "f32") 32, .constI64 (R "cf") SCID_FALSE ])
      , .whileStmts "fc" [R "c0", R "c0", R "c1"]
          [R "idx", R "found", R "ago"]
          [ .cmpi64 (R "alt") .ult (R "idx") (R "nloc")
          , .cmpi64 (R "ag1") .eq (R "ago") (R "c1")
          , .andi1 (R "ag") (R "alt") (R "ag1")
          ]
          (R "ag")
          [R "bidx", R "bfnd", R "bago"]
          [ .ops
              ([ .subi64 (R "n_m1") (R "nloc") (R "c1")
               , .subi64 (R "li") (R "n_m1") (R "bidx")
               , .addi64 (R "bidx1") (R "bidx") (R "c1")
               ] ++
               stLoadSPArr (R "lty") OFF_S_LOC_TY (R "li") 20 ++
               [ .callI64 (R "lifted") "tlean_k_e_lift" [R "st", R "lty", R "c0", R "bidx1", R "f32"]
               , .callI64 (R "wl") "tlean_k_whnf" [R "st", R "lifted", R "f32"]
               ] ++
               stLoadSPArr (R "tg") OFF_E_TAG (R "wl") 30 ++
               stLoadSPArr (R "dom") OFF_E_A (R "wl") 40 ++
               stLoadSPArr (R "cod") OFF_E_B (R "wl") 50 ++
               [ .cmpi64 (R "is_pi") .eq (R "tg") (R "c5") ])
          , .ifI64 (R "pi_res") (R "is_pi")
              [ .ops
                  ([ .callI64 (R "wcod") "tlean_k_whnf" [R "st", R "cod", R "f32"] ] ++
                   stLoadSPArr (R "ctg") OFF_E_TAG (R "wcod") 60 ++
                   stLoadSPArr (R "ccid") OFF_E_A (R "wcod") 70 ++
                   [ .cmpi64 (R "is_c") .eq (R "ctg") (R "c2")
                   , .cmpi64 (R "is_f") .eq (R "ccid") (R "cf")
                   , .andi1 (R "is_neg") (R "is_c") (R "is_f")
                   ])
              , .ifI64 (R "neg_res") (R "is_neg")
                  [ .ops
                      [ .callI64 (R "h2") "tlean_surf_find_assumption" [R "st", R "dom"]
                      , .cmpi64 (R "has_h2") .ugt (R "h2") (R "c0")
                      ]
                  , .ifI64 (R "mk_c") (R "has_h2")
                      [ .ops
                          [ .callI64 (R "bv1") "tlean_k_alloc_e" [R "st", R "c0", R "bidx", R "c0", R "c0"]
                          , .callI64 (R "app_c") "tlean_k_alloc_e" [R "st", R "c3", R "bv1", R "h2", R "c0"]
                          ]
                      ] (R "app_c") [] (R "c0")
                  ] (R "mk_c") [] (R "c0")
              ] (R "neg_res") [] (R "c0")
          , .ops
              [ .cmpi64 (R "hit") .ugt (R "pi_res") (R "c0")
              , .selectI64 (R "nfnd") (R "hit") (R "pi_res") (R "bfnd")
              , .selectI64 (R "nago") (R "hit") (R "c0") (R "c1")
              ]
          ]
          [R "bidx1", R "nfnd", R "nago"]
      ]
  }

/-- `@tlean_surf_tac_trivial(%st, %exp) -> i64` -/
def lowerSurfTacTrivial : MLIRFunc :=
  { name := "tlean_surf_tac_trivial"
  , params := [(R "st", .ptr), (R "exp", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
           , .constI64 (R "f128") 128
           , .constI64 (R "f256_tt") 256
           , .constI64 (R "ctrue") SCID_TRUE, .constI64 (R "cti") SCID_TRUE_INTRO
           , .constI64 (R "ceq") SCID_EQ, .constI64 (R "crfl") SCID_RFL, .constI64 (R "cfe") SCID_FALSE_ELIM
           , .callI64 (R "wexp") "tlean_k_whnf" [R "st", R "exp", R "f128"]
           ] ++
           stLoadSPArr (R "wtg") OFF_E_TAG (R "wexp") 10 ++
           stLoadSPArr (R "wa") OFF_E_A (R "wexp") 20 ++
           stLoadSPArr (R "wb") OFF_E_B (R "wexp") 30 ++
           [ .cmpi64 (R "is_c") .eq (R "wtg") (R "c2")
           , .cmpi64 (R "is_tr") .eq (R "wa") (R "ctrue")
           , .andi1 (R "hit_tr") (R "is_c") (R "is_tr")
           ])
      , .ifI64 (R "res") (R "hit_tr")
          [ .ops [ .callI64 (R "ti") "tlean_k_alloc_e" [R "st", R "c2", R "cti", R "c0", R "c0"] ] ]
          (R "ti")
          [ .ops [ .cmpi64 (R "is_ap") .eq (R "wtg") (R "c3") ]
          , .ifI64 (R "r_eq") (R "is_ap")
              [ .ops
                  (stLoadSPArr (R "f2") OFF_E_A (R "wa") 40 ++
                   stLoadSPArr (R "eq_a") OFF_E_B (R "wa") 50 ++
                   [ .cmpi64 (R "f2_ap") .ugt (R "f2") (R "c0") ] ++
                   stLoadSPArr (R "f2tg") OFF_E_TAG (R "f2") 60 ++
                   [ .cmpi64 (R "f2_is3") .eq (R "f2tg") (R "c3") ])
              , .ifI64 (R "r_eq2") (R "f2_is3")
                  [ .ops
                      (stLoadSPArr (R "hd") OFF_E_A (R "f2") 70 ++
                       stLoadSPArr (R "eq_al") OFF_E_B (R "f2") 80 ++
                       stLoadSPArr (R "hdtg") OFF_E_TAG (R "hd") 90 ++
                       stLoadSPArr (R "hdcid") OFF_E_A (R "hd") 100 ++
                       stLoadSPArr (R "eqlv") OFF_E_B (R "hd") 110 ++
                       [ .cmpi64 (R "h_is2") .eq (R "hdtg") (R "c2")
                       , .cmpi64 (R "h_iseq") .eq (R "hdcid") (R "ceq")
                       , .andi1 (R "is_eq") (R "h_is2") (R "h_iseq")
                       ])
                  , .ifI64 (R "r_eq3") (R "is_eq")
                      [ .ops
                          [ .callI64 (R "deq") "tlean_k_is_def_eq" [R "st", R "eq_a", R "wb", R "f256_tt"]
                          , .cmpi64 (R "eq_hit") .eq (R "deq") (R "c1")
                          ]
                      , .ifI64 (R "r_rfl") (R "eq_hit")
                          [ .ops
                              [ .callI64 (R "rc") "tlean_k_alloc_e" [R "st", R "c2", R "crfl", R "eqlv", R "c0"]
                              , .callI64 (R "r1") "tlean_k_alloc_e" [R "st", R "c3", R "rc", R "eq_al", R "c0"]
                              , .callI64 (R "r2") "tlean_k_alloc_e" [R "st", R "c3", R "r1", R "eq_a", R "c0"]
                              ]
                          ] (R "r2") [] (R "c0")
                      ] (R "r_rfl") [] (R "c0")
                  ] (R "r_eq3") [] (R "c0")
              ] (R "r_eq2") [] (R "c0")
          , .ops [ .cmpi64 (R "got_eq") .ugt (R "r_eq") (R "c0") ]
          , .ifI64 (R "r_rest") (R "got_eq")
              [] (R "r_eq")
              [ .ops
                  [ .callI64 (R "ha") "tlean_surf_find_assumption" [R "st", R "exp"]
                  , .cmpi64 (R "got_ha") .ugt (R "ha") (R "c0")
                  ]
              , .ifI64 (R "r_ha") (R "got_ha")
                  [] (R "ha")
                  [ .ops
                      [ .callI64 (R "hf") "tlean_surf_find_false" [R "st"]
                      , .cmpi64 (R "got_hf") .ugt (R "hf") (R "c0")
                      ]
                  , .ifI64 (R "r_hf") (R "got_hf")
                      [ .ops
                          [ .callI64 (R "sl") "tlean_surf_sort_level" [R "st", R "exp"]
                          , .callI64 (R "ul") "tlean_k_pool_cons" [R "st", R "sl", R "c0"]
                          , .callI64 (R "fc") "tlean_k_alloc_e" [R "st", R "c2", R "cfe", R "ul", R "c0"]
                          , .callI64 (R "fe1") "tlean_k_alloc_e" [R "st", R "c3", R "fc", R "exp", R "c0"]
                          , .callI64 (R "fe2") "tlean_k_alloc_e" [R "st", R "c3", R "fe1", R "hf", R "c0"]
                          ]
                      ] (R "fe2") [] (R "c0")
                  ] (R "r_hf")
              ] (R "r_ha")
          ] (R "r_rest")
      ]
  }

/-- `@tlean_surf_tac_contradiction(%st, %exp) -> i64` -/
def lowerSurfTacContradiction : MLIRFunc :=
  { name := "tlean_surf_tac_contradiction"
  , params := [(R "st", .ptr), (R "exp", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3, .constI64 (R "cfe") SCID_FALSE_ELIM
          , .callI64 (R "hf") "tlean_surf_find_false" [R "st"]
          , .cmpi64 (R "got_hf") .ugt (R "hf") (R "c0")
          ]
      , .ifI64 (R "pf") (R "got_hf")
          [] (R "hf")
          [ .ops [ .callI64 (R "hc") "tlean_surf_find_contra" [R "st"] ] ]
          (R "hc")
      , .ops [ .cmpi64 (R "got_pf") .ugt (R "pf") (R "c0") ]
      , .ifI64 (R "res") (R "got_pf")
          [ .ops
              [ .callI64 (R "sl") "tlean_surf_sort_level" [R "st", R "exp"]
              , .callI64 (R "ul") "tlean_k_pool_cons" [R "st", R "sl", R "c0"]
              , .callI64 (R "fc") "tlean_k_alloc_e" [R "st", R "c2", R "cfe", R "ul", R "c0"]
              , .callI64 (R "fe1") "tlean_k_alloc_e" [R "st", R "c3", R "fc", R "exp", R "c0"]
              , .callI64 (R "fe2") "tlean_k_alloc_e" [R "st", R "c3", R "fe1", R "pf", R "c0"]
              ]
          ] (R "fe2")
          [ .ops (stStoreSP S_ERR (R "c1") 10) ] (R "c0")
      ]
  }

/-- `@tlean_surf_tac_intro_loop(%st, %exp, %depth) -> i64` -/
def lowerSurfTacIntroLoop : MLIRFunc :=
  { name := "tlean_surf_tac_intro_loop"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c4") 4, .constI64 (R "c5") 5
          , .constI64 (R "c64") 64, .constI64 (R "f32") 32
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_id") .eq (R "k0") (R "c1")
          , .callI64 (R "is_th") "tlean_surf_is_tac_start" [R "st"]
          , .cmpi64 (R "not_th") .eq (R "is_th") (R "c0")
          , .andi1 (R "id_ok") (R "is_id") (R "not_th")
          , .andi1 (R "has_more") (R "dok") (R "id_ok")
          ]
      , .ifI64 (R "res") (R "has_more")
          [ .ops
              ([ .callI64 (R "in_nm") "tlean_surf_peek_val_at" [R "st", R "c0"]
               , .callI64 (R "bm") "tlean_surf_bump" [R "st"]
               , .callI64 (R "wexp") "tlean_k_whnf" [R "st", R "exp", R "f32"]
               ] ++
               stLoadSPArr (R "wtg") OFF_E_TAG (R "wexp") 10 ++
               stLoadSPArr (R "wdom") OFF_E_A (R "wexp") 20 ++
               stLoadSPArr (R "wcod") OFF_E_B (R "wexp") 30 ++
               [ .cmpi64 (R "is_pi") .eq (R "wtg") (R "c5") ])
          , .ifI64 (R "r_pi") (R "is_pi")
              [ .ops
                  (stLoadSP (R "snl") S_NLOC 40 ++
                   [ .callI64 (R "pl") "tlean_surf_push_loc" [R "st", R "in_nm", R "wdom"]
                   , .callI64 (R "kb") "tlean_surf_tac_intro_loop" [R "st", R "wcod", R "d1"]
                   , .callI64 (R "ppl") "tlean_surf_pop_locs" [R "st", R "snl"]
                   , .callI64 (R "lam") "tlean_k_alloc_e" [R "st", R "c4", R "wdom", R "kb", R "c0"]
                   ])
              ] (R "lam")
              [ .ops (stStoreSP S_ERR (R "c1") 50) ] (R "c0")
          ] (R "r_pi")
          [ .ops [ .callI64 (R "sub") "tlean_surf_parse_tactic" [R "st", R "exp", R "d1"] ] ] (R "sub")
      ]
  }

/-- `@tlean_surf_tac_refine_subs(%st, %start_mv, %depth) -> i64` -/
def lowerSurfTacRefineSubs : MLIRFunc :=
  { name := "tlean_surf_tac_refine_subs"
  , params := [(R "st", .ptr), (R "start_mv", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "rs" 1
  , stmts :=
      [ .ops
          (stLoadSP (R "nmv") S_NMVAR 10 ++
           stLoadSP (R "before") S_POS 80 ++
           [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "f32") 32
           , .constI64 (R "two") 2, .constI64 (R "three") 3
           , .constI64 (R "ltToken") 70, .constI64 (R "semi") 45, .constI64 (R "gtToken") 71
           , .callI64 (R "first") "tlean_surf_peek_kind_at" [R "st", R "c0"]
           , .callI64 (R "second") "tlean_surf_peek_kind_at" [R "st", R "c1"]
           , .callI64 (R "third") "tlean_surf_peek_kind_at" [R "st", R "two"]
           , .cmpi64 (R "ltHead") .eq (R "first") (R "ltToken")
           , .cmpi64 (R "semiMid") .eq (R "second") (R "semi")
           , .cmpi64 (R "gtEnd") .eq (R "third") (R "gtToken")
           , .andi1 (R "prefix") (R "ltHead") (R "semiMid")
           , .andi1 (R "broadcast") (R "prefix") (R "gtEnd")
           , .addi64 (R "body") (R "before") (R "three") ])
      , .whileStmts "rs" [R "start_mv", R "c1"]
          [R "id", R "ok"]
          [ .cmpi64 (R "lt") .ult (R "id") (R "nmv")
          , .cmpi64 (R "ok1") .eq (R "ok") (R "c1")
          , .andi1 (R "go") (R "lt") (R "ok1")
          ]
          (R "go")
          [R "bid", R "bok"]
          [ .ops
              (stLoadSPArr (R "is_in") OFF_S_MVAR_INST (R "bid") 20 ++
               stLoadSPArr (R "mval") OFF_S_MVAR_VAL (R "bid") 30 ++
               [ .cmpi64 (R "ni") .eq (R "is_in") (R "c0")
               , .cmpi64 (R "nv") .eq (R "mval") (R "c0")
               , .andi1 (R "need") (R "ni") (R "nv")
               , .addi64 (R "bid1") (R "bid") (R "c1")
               ])
          , .ifI64 (R "nok") (R "need")
              [ .ops
                  (stLoadSPArr (R "mty") OFF_S_MVAR_TY (R "bid") 40 ++
                   stLoadSP (R "current") S_POS 90 ++
                   [ .selectI64 (R "resume") (R "broadcast") (R "body") (R "current") ] ++
                   stStoreSP S_POS (R "resume") 100 ++
                   [ .callI64 (R "zty") "tlean_surf_zonk" [R "st", R "mty", R "f32"]
                   , .callI64 (R "sol") "tlean_surf_parse_tactic" [R "st", R "zty", R "depth"]
                   ] ++
                   stLoadSP (R "err") S_ERR 50 ++
                   [ .cmpi64 (R "no_e") .eq (R "err") (R "c0")
                   , .cmpi64 (R "sol_nz") .ugt (R "sol") (R "c0")
                   , .andi1 (R "sok") (R "no_e") (R "sol_nz")
                   ])
              , .ifI64 (R "s_res") (R "sok")
                  [ .ops (stStoreSPArr OFF_S_MVAR_VAL (R "bid") (R "sol") 60 ++ bumpZonkGen 2000) ] (R "c1")
                  [] (R "c0")
              ] (R "s_res") [] (R "c1")
          ]
          [R "bid1", R "nok"]
      ]
  }

/-- `@tlean_surf_tac_ext(%st, %exp, %depth) -> i64` -/
def lowerSurfTacExt : MLIRFunc :=
  { name := "tlean_surf_tac_ext"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
          , .constI64 (R "c4") 4, .constI64 (R "c5") 5, .constI64 (R "f32") 32, .constI64 (R "f128") 128
          , .constI64 (R "ceq") SCID_EQ, .constI64 (R "cfx") SCID_FUNEXT
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "xnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
          , .callI64 (R "ex_x") "tlean_surf_expect" [R "st", R "c1"]
          , .cmpi64 (R "x_ok") .eq (R "ex_x") (R "c1")
          , .callI64 (R "wexp") "tlean_k_whnf" [R "st", R "exp", R "f128"]
          ]
      , .ifI64 (R "res") (R "x_ok")
          [ .ops
              (stLoadSPArr (R "ef1") OFF_E_A (R "wexp") 10 ++
               stLoadSPArr (R "g") OFF_E_B (R "wexp") 20 ++
               stLoadSPArr (R "ef2") OFF_E_A (R "ef1") 30 ++
               stLoadSPArr (R "f") OFF_E_B (R "ef1") 40 ++
               stLoadSPArr (R "hd") OFF_E_A (R "ef2") 50 ++
               stLoadSPArr (R "fnTy") OFF_E_B (R "ef2") 60 ++
               stLoadSPArr (R "hdtg") OFF_E_TAG (R "hd") 70 ++
               stLoadSPArr (R "hdcid") OFF_E_A (R "hd") 80 ++
               [ .cmpi64 (R "h_is2") .eq (R "hdtg") (R "c2")
               , .cmpi64 (R "h_iseq") .eq (R "hdcid") (R "ceq")
               , .andi1 (R "is_eq") (R "h_is2") (R "h_iseq")
               , .callI64 (R "wfnty") "tlean_k_whnf" [R "st", R "fnTy", R "f128"]
               ] ++
               stLoadSPArr (R "ftg") OFF_E_TAG (R "wfnty") 90 ++
               stLoadSPArr (R "al") OFF_E_A (R "wfnty") 100 ++
               stLoadSPArr (R "be") OFF_E_B (R "wfnty") 110 ++
               [ .cmpi64 (R "is_pi") .eq (R "ftg") (R "c5")
               , .andi1 (R "all_ok") (R "is_eq") (R "is_pi")
               ])
          , .ifI64 (R "r_ok") (R "all_ok")
              [ .ops
                  (stLoadSP (R "snl") S_NLOC 120 ++
                   [ .callI64 (R "u") "tlean_surf_sort_level" [R "st", R "al"]
                   , .callI64 (R "pl") "tlean_surf_push_loc" [R "st", R "xnm", R "al"]
                   , .callI64 (R "v") "tlean_surf_sort_level" [R "st", R "be"]
                   , .callI64 (R "f1") "tlean_k_e_lift" [R "st", R "f", R "c0", R "c1", R "f32"]
                   , .callI64 (R "g1") "tlean_k_e_lift" [R "st", R "g", R "c0", R "c1", R "f32"]
                   , .callI64 (R "bv0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                   , .callI64 (R "fx0") "tlean_k_alloc_e" [R "st", R "c3", R "f1", R "bv0", R "c0"]
                   , .callI64 (R "gx0") "tlean_k_alloc_e" [R "st", R "c3", R "g1", R "bv0", R "c0"]
                   , .callI64 (R "pv") "tlean_k_pool_cons" [R "st", R "v", R "c0"]
                   , .callI64 (R "puv") "tlean_k_pool_cons" [R "st", R "u", R "pv"]
                   , .callI64 (R "eqvc") "tlean_k_alloc_e" [R "st", R "c2", R "ceq", R "pv", R "c0"]
                   , .callI64 (R "eq1") "tlean_k_alloc_e" [R "st", R "c3", R "eqvc", R "be", R "c0"]
                   , .callI64 (R "eq2") "tlean_k_alloc_e" [R "st", R "c3", R "eq1", R "fx0", R "c0"]
                   , .callI64 (R "subg") "tlean_k_alloc_e" [R "st", R "c3", R "eq2", R "gx0", R "c0"]
                   , .callI64 (R "kb") "tlean_surf_parse_tactic" [R "st", R "subg", R "d1"]
                   , .callI64 (R "ppl") "tlean_surf_pop_locs" [R "st", R "snl"]
                   , .callI64 (R "bfun") "tlean_k_alloc_e" [R "st", R "c4", R "al", R "be", R "c0"]
                   , .callI64 (R "kblam") "tlean_k_alloc_e" [R "st", R "c4", R "al", R "kb", R "c0"]
                   , .callI64 (R "fxc") "tlean_k_alloc_e" [R "st", R "c2", R "cfx", R "puv", R "c0"]
                   , .callI64 (R "fx1") "tlean_k_alloc_e" [R "st", R "c3", R "fxc", R "al", R "c0"]
                   , .callI64 (R "fx2") "tlean_k_alloc_e" [R "st", R "c3", R "fx1", R "bfun", R "c0"]
                   , .callI64 (R "fx3") "tlean_k_alloc_e" [R "st", R "c3", R "fx2", R "f", R "c0"]
                   , .callI64 (R "fx4") "tlean_k_alloc_e" [R "st", R "c3", R "fx3", R "g", R "c0"]
                   , .callI64 (R "fx5") "tlean_k_alloc_e" [R "st", R "c3", R "fx4", R "kblam", R "c0"]
                   ])
              ] (R "fx5")
              [ .ops (stStoreSP S_ERR (R "c1") 130) ] (R "c0")
          ] (R "r_ok")
          [ .ops (stStoreSP S_ERR (R "c1") 140) ] (R "c0")
      ]
  }

/-- `@tlean_surf_tac_rw_loop(%st, %goal, %depth, %is_simp) -> i64` -/
def lowerSurfTacRwLoop : MLIRFunc :=
  { name := "tlean_surf_tac_rw_loop"
  , params := [(R "st", .ptr), (R "goal", .i64), (R "depth", .i64), (R "is_simp", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
          , .constI64 (R "c4") 4, .constI64 (R "c35") 35, .constI64 (R "c46") 46, .constI64 (R "c80") 80
          , .constI64 (R "c64") 64, .constI64 (R "f32") 32, .constI64 (R "f64") 64, .constI64 (R "f128") 128
          , .constI64 (R "ceq") SCID_EQ, .constI64 (R "ceqs") SCID_EQ_SYMM, .constI64 (R "cequ") SCID_EQ_SUBST
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .addi64 (R "d1") (R "depth") (R "c1")
          ]
      , .ifI64 (R "res") (R "dok")
          [ .ops
              [ .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "is_rev") .eq (R "k0") (R "c80")
              ]
          , .ifI64 (R "rv_b") (R "is_rev")
              [ .ops [ .callI64 (R "bmr") "tlean_surf_bump" [R "st"] ] ] (R "c1")
              [] (R "c0")
          , .ops
              ([ .callI64 (R "kh") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
               , .callI64 (R "hty") "tlean_k_infer_type" [R "st", R "kh", R "f32"]
               , .callI64 (R "whty") "tlean_k_whnf" [R "st", R "hty", R "f128"]
               ] ++
               stLoadSPArr (R "ef1") OFF_E_A (R "whty") 10 ++
               stLoadSPArr (R "rhs") OFF_E_B (R "whty") 20 ++
               stLoadSPArr (R "ef2") OFF_E_A (R "ef1") 30 ++
               stLoadSPArr (R "lhs") OFF_E_B (R "ef1") 40 ++
               stLoadSPArr (R "hd") OFF_E_A (R "ef2") 50 ++
               stLoadSPArr (R "al") OFF_E_B (R "ef2") 60 ++
               stLoadSPArr (R "hdtg") OFF_E_TAG (R "hd") 70 ++
               stLoadSPArr (R "hdcid") OFF_E_A (R "hd") 80 ++
               stLoadSPArr (R "ulv") OFF_E_B (R "hd") 90 ++
               [ .cmpi64 (R "h_is2") .eq (R "hdtg") (R "c2")
               , .cmpi64 (R "h_iseq") .eq (R "hdcid") (R "ceq")
               , .andi1 (R "is_eq") (R "h_is2") (R "h_iseq")
               ])
          , .ifI64 (R "r_eq") (R "is_eq")
              [ .ops
                  [ .selectI64 (R "src") (R "is_rev") (R "rhs") (R "lhs")
                  , .selectI64 (R "dst") (R "is_rev") (R "lhs") (R "rhs")
                  , .callI64 (R "next_g") "tlean_surf_replace_expr" [R "st", R "src", R "dst", R "goal", R "f64"]
                  , .callI64 (R "ks") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                  , .cmpi64 (R "is_cm") .eq (R "ks") (R "c46")
                  , .cmpi64 (R "is_rb") .eq (R "ks") (R "c35")
                  ]
              , .ifI64 (R "ksub") (R "is_cm")
                  [ .ops
                      [ .callI64 (R "bmc") "tlean_surf_bump" [R "st"]
                      , .callI64 (R "nx") "tlean_surf_tac_rw_loop" [R "st", R "next_g", R "d1", R "is_simp"]
                      ]
                  ] (R "nx")
                  [ .ifI64 (R "r_rb") (R "is_rb")
                      [ .ops
                          [ .callI64 (R "bmrb") "tlean_surf_bump" [R "st"]
                          , .callI64 (R "has_t") "tlean_surf_is_tac_start" [R "st"]
                          , .cmpi64 (R "ht1_b") .eq (R "has_t") (R "c1")
                          ]
                      , .ifI64 (R "r_sub") (R "ht1_b")
                          [ .ops [ .callI64 (R "pt") "tlean_surf_parse_tactic" [R "st", R "next_g", R "d1"] ] ] (R "pt")
                          [ .ops
                              [ .callI64 (R "tr") "tlean_surf_tac_trivial" [R "st", R "next_g"]
                              , .cmpi64 (R "tr_z") .eq (R "tr") (R "c0")
                              ]
                          , .ifI64 (R "tr_e") (R "tr_z")
                              [ .ops (stStoreSP S_ERR (R "c1") 100) ] (R "c0")
                              [] (R "tr")
                          ] (R "tr_e")
                      ] (R "r_sub")
                      [ .ops (stStoreSP S_ERR (R "c1") 110) ] (R "c0")
                  ] (R "r_rb")
              , .ops
                  [ .callI64 (R "g1") "tlean_k_e_lift" [R "st", R "goal", R "c0", R "c1", R "f32"]
                  , .callI64 (R "s1") "tlean_k_e_lift" [R "st", R "src", R "c0", R "c1", R "f32"]
                  , .callI64 (R "bv0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                  , .callI64 (R "mot_b") "tlean_surf_replace_expr" [R "st", R "s1", R "bv0", R "g1", R "f64"]
                  , .callI64 (R "mot") "tlean_k_alloc_e" [R "st", R "c4", R "al", R "mot_b", R "c0"]
                  ]
              , .ifI64 (R "hrev") (R "is_rev")
                  [] (R "kh")
                  [ .ops
                      [ .callI64 (R "syc") "tlean_k_alloc_e" [R "st", R "c2", R "ceqs", R "ulv", R "c0"]
                      , .callI64 (R "sy1") "tlean_k_alloc_e" [R "st", R "c3", R "syc", R "al", R "c0"]
                      , .callI64 (R "sy2") "tlean_k_alloc_e" [R "st", R "c3", R "sy1", R "lhs", R "c0"]
                      , .callI64 (R "sy3") "tlean_k_alloc_e" [R "st", R "c3", R "sy2", R "rhs", R "c0"]
                      , .callI64 (R "sy4") "tlean_k_alloc_e" [R "st", R "c3", R "sy3", R "kh", R "c0"]
                      ]
                  ] (R "sy4")
              , .ops
                  [ .callI64 (R "suc") "tlean_k_alloc_e" [R "st", R "c2", R "cequ", R "ulv", R "c0"]
                  , .callI64 (R "su1") "tlean_k_alloc_e" [R "st", R "c3", R "suc", R "al", R "c0"]
                  , .callI64 (R "su2") "tlean_k_alloc_e" [R "st", R "c3", R "su1", R "mot", R "c0"]
                  , .callI64 (R "su3") "tlean_k_alloc_e" [R "st", R "c3", R "su2", R "dst", R "c0"]
                  , .callI64 (R "su4") "tlean_k_alloc_e" [R "st", R "c3", R "su3", R "src", R "c0"]
                  , .callI64 (R "su5") "tlean_k_alloc_e" [R "st", R "c3", R "su4", R "hrev", R "c0"]
                  , .callI64 (R "su6") "tlean_k_alloc_e" [R "st", R "c3", R "su5", R "ksub", R "c0"]
                  ]
              ] (R "su6")
              [ .ops (stStoreSP S_ERR (R "c1") 120) ] (R "c0")
          ] (R "r_eq")
          [ .ops (stStoreSP S_ERR (R "c1") 130) ] (R "c0")
      ]
  }

/-- `@tlean_surf_tac_rw_at_loop(%st, %exp, %depth, %hnm) -> i64` -/
def lowerSurfTacRwAtLoop : MLIRFunc :=
  { name := "tlean_surf_tac_rw_at_loop"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64), (R "hnm", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
          , .constI64 (R "c4") 4, .constI64 (R "c6") 6, .constI64 (R "c35") 35, .constI64 (R "c46") 46
          , .constI64 (R "c80") 80, .constI64 (R "c64") 64, .constI64 (R "f32") 32, .constI64 (R "f64") 64
          , .constI64 (R "f128") 128, .constI64 (R "nf") 9999999
          , .constI64 (R "ceq") SCID_EQ, .constI64 (R "ceqs") SCID_EQ_SYMM, .constI64 (R "cequ") SCID_EQ_SUBST
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "idx") "tlean_surf_lookup_loc" [R "st", R "hnm"]
          , .cmpi64 (R "idx_ok") .ult (R "idx") (R "nf")
          , .andi1 (R "go") (R "dok") (R "idx_ok")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              [ .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "is_rev") .eq (R "k0") (R "c80")
              ]
          , .ifI64 (R "rv_b") (R "is_rev")
              [ .ops [ .callI64 (R "bmr") "tlean_surf_bump" [R "st"] ] ] (R "c1")
              [] (R "c0")
          , .ops
              ([ .callI64 (R "kh") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
               , .callI64 (R "hty") "tlean_k_infer_type" [R "st", R "kh", R "f32"]
               , .callI64 (R "whty") "tlean_k_whnf" [R "st", R "hty", R "f128"]
               ] ++
               stLoadSPArr (R "ef1") OFF_E_A (R "whty") 10 ++
               stLoadSPArr (R "rhs") OFF_E_B (R "whty") 20 ++
               stLoadSPArr (R "ef2") OFF_E_A (R "ef1") 30 ++
               stLoadSPArr (R "lhs") OFF_E_B (R "ef1") 40 ++
               stLoadSPArr (R "hd") OFF_E_A (R "ef2") 50 ++
               stLoadSPArr (R "al") OFF_E_B (R "ef2") 60 ++
               stLoadSPArr (R "hdtg") OFF_E_TAG (R "hd") 70 ++
               stLoadSPArr (R "hdcid") OFF_E_A (R "hd") 80 ++
               stLoadSPArr (R "ulv") OFF_E_B (R "hd") 90 ++
               [ .cmpi64 (R "h_is2") .eq (R "hdtg") (R "c2")
               , .cmpi64 (R "h_iseq") .eq (R "hdcid") (R "ceq")
               , .andi1 (R "is_eq") (R "h_is2") (R "h_iseq")
               ])
          , .ifI64 (R "r_eq") (R "is_eq")
              [ .ops
                  (stLoadSP (R "nloc") S_NLOC 100 ++
                   [ .subi64 (R "nm1") (R "nloc") (R "c1")
                   , .subi64 (R "li") (R "nm1") (R "idx")
                   , .addi64 (R "idx1") (R "idx") (R "c1")
                   ] ++
                   stLoadSPArr (R "rawty") OFF_S_LOC_TY (R "li") 110 ++
                   [ .callI64 (R "hyp_ty") "tlean_k_e_lift" [R "st", R "rawty", R "c0", R "idx1", R "f32"]
                   , .selectI64 (R "src") (R "is_rev") (R "rhs") (R "lhs")
                   , .selectI64 (R "dst") (R "is_rev") (R "lhs") (R "rhs")
                   , .callI64 (R "new_hty") "tlean_surf_replace_expr" [R "st", R "src", R "dst", R "hyp_ty", R "f64"]
                   , .callI64 (R "ht1") "tlean_k_e_lift" [R "st", R "hyp_ty", R "c0", R "c1", R "f32"]
                   , .callI64 (R "s1") "tlean_k_e_lift" [R "st", R "src", R "c0", R "c1", R "f32"]
                   , .callI64 (R "bv0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                   , .callI64 (R "mot_b") "tlean_surf_replace_expr" [R "st", R "s1", R "bv0", R "ht1", R "f64"]
                   , .callI64 (R "mot") "tlean_k_alloc_e" [R "st", R "c4", R "al", R "mot_b", R "c0"]
                   ])
              , .ifI64 (R "hfwd") (R "is_rev")
                  [ .ops
                      [ .callI64 (R "syc") "tlean_k_alloc_e" [R "st", R "c2", R "ceqs", R "ulv", R "c0"]
                      , .callI64 (R "sy1") "tlean_k_alloc_e" [R "st", R "c3", R "syc", R "al", R "c0"]
                      , .callI64 (R "sy2") "tlean_k_alloc_e" [R "st", R "c3", R "sy1", R "lhs", R "c0"]
                      , .callI64 (R "sy3") "tlean_k_alloc_e" [R "st", R "c3", R "sy2", R "rhs", R "c0"]
                      , .callI64 (R "sy4") "tlean_k_alloc_e" [R "st", R "c3", R "sy3", R "kh", R "c0"]
                      ]
                  ] (R "sy4")
                  [] (R "kh")
              , .ops
                  [ .callI64 (R "hbv") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                  , .callI64 (R "suc") "tlean_k_alloc_e" [R "st", R "c2", R "cequ", R "ulv", R "c0"]
                  , .callI64 (R "su1") "tlean_k_alloc_e" [R "st", R "c3", R "suc", R "al", R "c0"]
                  , .callI64 (R "su2") "tlean_k_alloc_e" [R "st", R "c3", R "su1", R "mot", R "c0"]
                  , .callI64 (R "su3") "tlean_k_alloc_e" [R "st", R "c3", R "su2", R "src", R "c0"]
                  , .callI64 (R "su4") "tlean_k_alloc_e" [R "st", R "c3", R "su3", R "dst", R "c0"]
                  , .callI64 (R "su5") "tlean_k_alloc_e" [R "st", R "c3", R "su4", R "hfwd", R "c0"]
                  , .callI64 (R "proof") "tlean_k_alloc_e" [R "st", R "c3", R "su5", R "hbv", R "c0"]
                  , .callI64 (R "pl") "tlean_surf_push_loc" [R "st", R "hnm", R "new_hty"]
                  , .callI64 (R "exp_n") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                  , .callI64 (R "ks") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                  , .cmpi64 (R "is_cm") .eq (R "ks") (R "c46")
                  , .cmpi64 (R "is_rb") .eq (R "ks") (R "c35")
                  ]
              , .ifI64 (R "ksub") (R "is_cm")
                  [ .ops
                      [ .callI64 (R "bmc") "tlean_surf_bump" [R "st"]
                      , .callI64 (R "nx") "tlean_surf_tac_rw_at_loop" [R "st", R "exp_n", R "d1", R "hnm"]
                      ]
                  ] (R "nx")
                  [ .ifI64 (R "r_rb") (R "is_rb")
                      [ .ops
                          [ .callI64 (R "bmrb") "tlean_surf_bump" [R "st"]
                          , .callI64 (R "bmat") "tlean_surf_bump" [R "st"]
                          , .callI64 (R "bmhy") "tlean_surf_bump" [R "st"]
                          , .callI64 (R "has_t") "tlean_surf_is_tac_start" [R "st"]
                          , .cmpi64 (R "ht1_b") .eq (R "has_t") (R "c1")
                          ]
                      , .ifI64 (R "r_sub") (R "ht1_b")
                          [ .ops [ .callI64 (R "pt") "tlean_surf_parse_tactic" [R "st", R "exp_n", R "d1"] ] ] (R "pt")
                          [ .ops
                              [ .callI64 (R "tr") "tlean_surf_tac_trivial" [R "st", R "exp_n"]
                              , .cmpi64 (R "tr_z") .eq (R "tr") (R "c0")
                              ]
                          , .ifI64 (R "tr_e") (R "tr_z")
                              [ .ops (stStoreSP S_ERR (R "c1") 120) ] (R "c0")
                              [] (R "tr")
                          ] (R "tr_e")
                      ] (R "r_sub")
                      [ .ops (stStoreSP S_ERR (R "c1") 130) ] (R "c0")
                  ] (R "r_rb")
              , .ops
                  [ .callI64 (R "ppl") "tlean_surf_pop_locs" [R "st", R "nloc"]
                  , .callI64 (R "let_e") "tlean_k_alloc_e" [R "st", R "c6", R "new_hty", R "proof", R "ksub"]
                  ]
              ] (R "let_e")
              [ .ops (stStoreSP S_ERR (R "c1") 140) ] (R "c0")
          ] (R "r_eq")
          [ .ops (stStoreSP S_ERR (R "c1") 150) ] (R "c0")
      ]
  }

/-- `@tlean_surf_tac_rw(%st, %exp, %depth, %is_simp) -> i64` -/
def lowerSurfTacRw : MLIRFunc :=
  let hAt := surfHashBytes [97, 116]
  { name := "tlean_surf_tac_rw"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64), (R "is_simp", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c34") 34, .constI64 (R "c35") 35
          , .constI64 (R "c256") 256, .constI64 (R "h_at") hAt
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "has_lb") .eq (R "k0") (R "c34")
          ]
      , .ifI64 (R "res") (R "has_lb")
          [ .whileI64 "sc" [R "c1", R "c1"]
              [R "idx", R "dep"]
              [ .cmpi64 (R "dgt") .ugt (R "dep") (R "c0")
              , .cmpi64 (R "ilt") .ult (R "idx") (R "c256")
              , .andi1 (R "sgo") (R "dgt") (R "ilt")
              ]
              (R "sgo")
              [R "bi", R "bd"]
              [ .callI64 (R "kt") "tlean_surf_peek_kind_at" [R "st", R "bi"]
              , .cmpi64 (R "islb") .eq (R "kt") (R "c34")
              , .cmpi64 (R "isrb") .eq (R "kt") (R "c35")
              , .cmpi64 (R "iseof") .eq (R "kt") (R "c0")
              , .addi64 (R "bdp1") (R "bd") (R "c1")
              , .subi64 (R "bdm1") (R "bd") (R "c1")
              , .selectI64 (R "d_1") (R "islb") (R "bdp1") (R "bd")
              , .selectI64 (R "d_2") (R "isrb") (R "bdm1") (R "d_1")
              , .selectI64 (R "nd") (R "iseof") (R "c0") (R "d_2")
              , .addi64 (R "ni") (R "bi") (R "c1")
              ]
              [R "ni", R "nd"]
          , .ops
              [ .callI64 (R "kat") "tlean_surf_peek_kind_at" [R "st", (.proj "sc" 0)]
              , .callI64 (R "vat") "tlean_surf_peek_val_at" [R "st", (.proj "sc" 0)]
              , .addi64 (R "hy_i") (.proj "sc" 0) (R "c1")
              , .callI64 (R "khy") "tlean_surf_peek_kind_at" [R "st", R "hy_i"]
              , .callI64 (R "hnm") "tlean_surf_peek_val_at" [R "st", R "hy_i"]
              , .cmpi64 (R "at1") .eq (R "kat") (R "c1")
              , .cmpi64 (R "at2") .eq (R "vat") (R "h_at")
              , .cmpi64 (R "hy1") .eq (R "khy") (R "c1")
              , .andi1 (R "at12") (R "at1") (R "at2")
              , .andi1 (R "is_at") (R "at12") (R "hy1")
              , .callI64 (R "bm") "tlean_surf_bump" [R "st"]
              ]
          , .ifI64 (R "rw_out") (R "is_at")
              [ .ops [ .callI64 (R "rwat") "tlean_surf_tac_rw_at_loop" [R "st", R "exp", R "d1", R "hnm"] ] ] (R "rwat")
              [ .ops [ .callI64 (R "rwv") "tlean_surf_tac_rw_loop" [R "st", R "exp", R "d1", R "is_simp"] ] ] (R "rwv")
          ] (R "rw_out")
          [ .ops [ .cmpi64 (R "simp1") .eq (R "is_simp") (R "c1") ]
          , .ifI64 (R "r_s") (R "simp1")
              [ .ops
                  [ .callI64 (R "ht") "tlean_surf_is_tac_start" [R "st"]
                  , .cmpi64 (R "ht1") .eq (R "ht") (R "c1")
                  ]
              , .ifI64 (R "r_st") (R "ht1")
                  [ .ops [ .callI64 (R "pt") "tlean_surf_parse_tactic" [R "st", R "exp", R "d1"] ] ] (R "pt")
                  [ .ops
                      [ .callI64 (R "tr") "tlean_surf_tac_trivial" [R "st", R "exp"]
                      , .cmpi64 (R "tr_z") .eq (R "tr") (R "c0")
                      ]
                  , .ifI64 (R "tr_e") (R "tr_z")
                      [ .ops (stStoreSP S_ERR (R "c1") 10) ] (R "c0")
                      [] (R "tr")
                  ] (R "tr_e")
              ] (R "r_st")
              [ .ops (stStoreSP S_ERR (R "c1") 20) ] (R "c0")
          ] (R "r_s")
      ]
  }

/-- `@tlean_surf_tac_cases(%st, %exp, %depth) -> i64` -/
def lowerSurfTacCases : MLIRFunc :=
  let hWith := surfHashBytes [119, 105, 116, 104]
  let hInl := surfHashBytes [105, 110, 108]
  let hInr := surfHashBytes [105, 110, 114]
  let hIntro := surfHashBytes [105, 110, 116, 114, 111]
  let hFalse := surfHashBytes [102, 97, 108, 115, 101]
  let hTrue := surfHashBytes [116, 114, 117, 101]
  { name := "tlean_surf_tac_cases"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
          , .constI64 (R "c4") 4, .constI64 (R "c6") 6, .constI64 (R "c9") 9
          , .constI64 (R "c16") 16, .constI64 (R "c40") 40, .constI64 (R "c47") 47
          , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128, .constI64 (R "nf") 9999999
          , .constI64 (R "h_with") hWith, .constI64 (R "h_inl") hInl, .constI64 (R "h_inr") hInr
          , .constI64 (R "h_intro") hIntro, .constI64 (R "h_false") hFalse, .constI64 (R "h_true") hTrue
          , .constI64 (R "cand") SCID_AND, .constI64 (R "cor") SCID_OR, .constI64 (R "corel") SCID_OR_ELIM
          , .constI64 (R "cbool") SCID_BOOL, .constI64 (R "cboolr") SCID_BOOL_REC
          , .constI64 (R "cfal") SCID_FALSE, .constI64 (R "cfe") SCID_FALSE_ELIM
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "hnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
          , .callI64 (R "ex_h") "tlean_surf_expect" [R "st", R "c1"]
          , .cmpi64 (R "h_ok") .eq (R "ex_h") (R "c1")
          , .callI64 (R "idx") "tlean_surf_lookup_loc" [R "st", R "hnm"]
          , .cmpi64 (R "idx_ok") .ult (R "idx") (R "nf")
          , .andi1 (R "go") (R "h_ok") (R "idx_ok")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              (stLoadSP (R "nloc") S_NLOC 10 ++
               [ .subi64 (R "nm1") (R "nloc") (R "c1")
               , .subi64 (R "li") (R "nm1") (R "idx")
               , .addi64 (R "idx1") (R "idx") (R "c1")
               ] ++
               stLoadSPArr (R "rawty") OFF_S_LOC_TY (R "li") 20 ++
               [ .callI64 (R "lifted") "tlean_k_e_lift" [R "st", R "rawty", R "c0", R "idx1", R "f32"]
               , .callI64 (R "hty") "tlean_k_whnf" [R "st", R "lifted", R "f128"]
               , .callI64 (R "kw") "tlean_surf_peek_kind_at" [R "st", R "c0"]
               , .callI64 (R "vw") "tlean_surf_peek_val_at" [R "st", R "c0"]
               , .cmpi64 (R "kw16") .eq (R "kw") (R "c16")
               , .cmpi64 (R "kw1") .eq (R "kw") (R "c1")
               , .cmpi64 (R "vw_w") .eq (R "vw") (R "h_with")
               , .andi1 (R "id_w") (R "kw1") (R "vw_w")
               , .ori1 (R "has_w") (R "kw16") (R "id_w")
               ])
          , .ifI64 (R "bw") (R "has_w")
              [ .ops [ .callI64 (R "bmw") "tlean_surf_bump" [R "st"] ] ] (R "c1")
              [] (R "c0")
          , .ops
              (stLoadSPArr (R "tg") OFF_E_TAG (R "hty") 30 ++
               stLoadSPArr (R "ha") OFF_E_A (R "hty") 40 ++
               stLoadSPArr (R "hb") OFF_E_B (R "hty") 50 ++
               [ .cmpi64 (R "is_c") .eq (R "tg") (R "c2")
               , .cmpi64 (R "is_ap") .eq (R "tg") (R "c3")
               , .cmpi64 (R "is_fal") .eq (R "ha") (R "cfal")
               , .cmpi64 (R "is_boo") .eq (R "ha") (R "cbool")
               , .andi1 (R "hit_fal") (R "is_c") (R "is_fal")
               , .andi1 (R "hit_boo") (R "is_c") (R "is_boo")
               ])
          , .ifI64 (R "r_fal") (R "hit_fal")
              [ .ops
                  [ .callI64 (R "uf") "tlean_surf_sort_level" [R "st", R "exp"]
                  , .callI64 (R "ulf") "tlean_k_pool_cons" [R "st", R "uf", R "c0"]
                  , .callI64 (R "fec") "tlean_k_alloc_e" [R "st", R "c2", R "cfe", R "ulf", R "c0"]
                  , .callI64 (R "fe1") "tlean_k_alloc_e" [R "st", R "c3", R "fec", R "exp", R "c0"]
                  , .callI64 (R "hbv") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                  , .callI64 (R "fe2") "tlean_k_alloc_e" [R "st", R "c3", R "fe1", R "hbv", R "c0"]
                  ]
              ] (R "fe2")
              [ .ifI64 (R "r_boo") (R "hit_boo")
                  [ .ops
                      [ .callI64 (R "ub") "tlean_surf_sort_level" [R "st", R "exp"]
                      , .callI64 (R "ex_p1") "tlean_surf_expect" [R "st", R "c47"]
                      , .callI64 (R "cn1") "tlean_surf_peek_val_at" [R "st", R "c0"]
                      , .callI64 (R "ex_c1") "tlean_surf_expect" [R "st", R "c1"]
                      , .callI64 (R "ex_f1") "tlean_surf_expect" [R "st", R "c40"]
                      , .callI64 (R "tb1") "tlean_surf_parse_tactic" [R "st", R "exp", R "d1"]
                      , .callI64 (R "ex_p2") "tlean_surf_expect" [R "st", R "c47"]
                      , .callI64 (R "cn2") "tlean_surf_peek_val_at" [R "st", R "c0"]
                      , .callI64 (R "ex_c2") "tlean_surf_expect" [R "st", R "c1"]
                      , .callI64 (R "ex_f2") "tlean_surf_expect" [R "st", R "c40"]
                      , .callI64 (R "tb2") "tlean_surf_parse_tactic" [R "st", R "exp", R "d1"]
                      , .cmpi64 (R "c1_is_f") .eq (R "cn1") (R "h_false")
                      , .selectI64 (R "kF") (R "c1_is_f") (R "tb1") (R "tb2")
                      , .selectI64 (R "kT") (R "c1_is_f") (R "tb2") (R "tb1")
                      , .callI64 (R "bty") "tlean_k_alloc_e" [R "st", R "c2", R "cbool", R "c0", R "c0"]
                      , .callI64 (R "exp1") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                      , .callI64 (R "mot") "tlean_k_alloc_e" [R "st", R "c4", R "bty", R "exp1", R "c0"]
                      , .callI64 (R "ulb") "tlean_k_pool_cons" [R "st", R "ub", R "c0"]
                      , .callI64 (R "brc") "tlean_k_alloc_e" [R "st", R "c2", R "cboolr", R "ulb", R "c0"]
                      , .callI64 (R "br1") "tlean_k_alloc_e" [R "st", R "c3", R "brc", R "mot", R "c0"]
                      , .callI64 (R "br2") "tlean_k_alloc_e" [R "st", R "c3", R "br1", R "kF", R "c0"]
                      , .callI64 (R "br3") "tlean_k_alloc_e" [R "st", R "c3", R "br2", R "kT", R "c0"]
                      , .callI64 (R "hbvb") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                      , .callI64 (R "br4") "tlean_k_alloc_e" [R "st", R "c3", R "br3", R "hbvb", R "c0"]
                      ]
                  ] (R "br4")
                  [ .ifI64 (R "r_ap") (R "is_ap")
                      [ .ops
                          (stLoadSPArr (R "hd") OFF_E_A (R "ha") 60 ++
                           stLoadSPArr (R "arg_a") OFF_E_B (R "ha") 70 ++
                           stLoadSPArr (R "hdtg") OFF_E_TAG (R "hd") 80 ++
                           stLoadSPArr (R "hdcid") OFF_E_A (R "hd") 90 ++
                           [ .cmpi64 (R "hd2") .eq (R "hdtg") (R "c2")
                           , .cmpi64 (R "is_and") .eq (R "hdcid") (R "cand")
                           , .cmpi64 (R "is_or") .eq (R "hdcid") (R "cor")
                           , .andi1 (R "hit_and") (R "hd2") (R "is_and")
                           , .andi1 (R "hit_or") (R "hd2") (R "is_or")
                           ])
                      , .ifI64 (R "r_and") (R "hit_and")
                          [ .ops
                              [ .callI64 (R "ep") "tlean_surf_expect" [R "st", R "c47"]
                              , .callI64 (R "ec") "tlean_surf_expect" [R "st", R "c1"]
                              , .callI64 (R "x1") "tlean_surf_peek_val_at" [R "st", R "c0"]
                              , .callI64 (R "ex1") "tlean_surf_expect" [R "st", R "c1"]
                              , .callI64 (R "x2") "tlean_surf_peek_val_at" [R "st", R "c0"]
                              , .callI64 (R "ex2") "tlean_surf_expect" [R "st", R "c1"]
                              , .callI64 (R "efa") "tlean_surf_expect" [R "st", R "c40"]
                              , .callI64 (R "hb1") "tlean_k_e_lift" [R "st", R "hb", R "c0", R "c1", R "f32"]
                              , .callI64 (R "exp2") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c2", R "f32"]
                              , .callI64 (R "p1") "tlean_surf_push_loc" [R "st", R "x1", R "arg_a"]
                              , .callI64 (R "p2") "tlean_surf_push_loc" [R "st", R "x2", R "hb1"]
                              , .callI64 (R "kt") "tlean_surf_parse_tactic" [R "st", R "exp2", R "d1"]
                              , .callI64 (R "pp") "tlean_surf_pop_locs" [R "st", R "nloc"]
                              , .callI64 (R "hbv0") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                              , .callI64 (R "hbv1") "tlean_k_alloc_e" [R "st", R "c0", R "idx1", R "c0", R "c0"]
                              , .callI64 (R "pr0") "tlean_k_alloc_e" [R "st", R "c9", R "cand", R "c0", R "hbv0"]
                              , .callI64 (R "pr1") "tlean_k_alloc_e" [R "st", R "c9", R "cand", R "c1", R "hbv1"]
                              , .callI64 (R "lt2") "tlean_k_alloc_e" [R "st", R "c6", R "hb1", R "pr1", R "kt"]
                              , .callI64 (R "lt1") "tlean_k_alloc_e" [R "st", R "c6", R "arg_a", R "pr0", R "lt2"]
                              ]
                          ] (R "lt1")
                          [ .ifI64 (R "r_or") (R "hit_or")
                              [ .ops
                                  [ .callI64 (R "ep1") "tlean_surf_expect" [R "st", R "c47"]
                                  , .callI64 (R "cn1") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                  , .callI64 (R "ec1") "tlean_surf_expect" [R "st", R "c1"]
                                  , .callI64 (R "bv1n") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                  , .callI64 (R "ex1") "tlean_surf_expect" [R "st", R "c1"]
                                  , .callI64 (R "efa1") "tlean_surf_expect" [R "st", R "c40"]
                                  , .cmpi64 (R "is_inl1") .eq (R "cn1") (R "h_inl")
                                  , .selectI64 (R "ty1") (R "is_inl1") (R "arg_a") (R "hb")
                                  , .selectI64 (R "ty2") (R "is_inl1") (R "hb") (R "arg_a")
                                  , .callI64 (R "exp_l") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                                  , .callI64 (R "p1o") "tlean_surf_push_loc" [R "st", R "bv1n", R "ty1"]
                                  , .callI64 (R "kt1") "tlean_surf_parse_tactic" [R "st", R "exp_l", R "d1"]
                                  , .callI64 (R "pp1") "tlean_surf_pop_locs" [R "st", R "nloc"]
                                  , .callI64 (R "ep2") "tlean_surf_expect" [R "st", R "c47"]
                                  , .callI64 (R "cn2") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                  , .callI64 (R "ec2") "tlean_surf_expect" [R "st", R "c1"]
                                  , .callI64 (R "bv2n") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                  , .callI64 (R "ex2") "tlean_surf_expect" [R "st", R "c1"]
                                  , .callI64 (R "efa2") "tlean_surf_expect" [R "st", R "c40"]
                                  , .callI64 (R "p2o") "tlean_surf_push_loc" [R "st", R "bv2n", R "ty2"]
                                  , .callI64 (R "kt2") "tlean_surf_parse_tactic" [R "st", R "exp_l", R "d1"]
                                  , .callI64 (R "pp2") "tlean_surf_pop_locs" [R "st", R "nloc"]
                                  , .callI64 (R "lam1") "tlean_k_alloc_e" [R "st", R "c4", R "ty1", R "kt1", R "c0"]
                                  , .callI64 (R "lam2") "tlean_k_alloc_e" [R "st", R "c4", R "ty2", R "kt2", R "c0"]
                                  , .selectI64 (R "fl") (R "is_inl1") (R "lam1") (R "lam2")
                                  , .selectI64 (R "fr") (R "is_inl1") (R "lam2") (R "lam1")
                                  , .callI64 (R "oec") "tlean_k_alloc_e" [R "st", R "c2", R "corel", R "c0", R "c0"]
                                  , .callI64 (R "oe1") "tlean_k_alloc_e" [R "st", R "c3", R "oec", R "arg_a", R "c0"]
                                  , .callI64 (R "oe2") "tlean_k_alloc_e" [R "st", R "c3", R "oe1", R "hb", R "c0"]
                                  , .callI64 (R "oe3") "tlean_k_alloc_e" [R "st", R "c3", R "oe2", R "exp", R "c0"]
                                  , .callI64 (R "hbvo") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                                  , .callI64 (R "oe4") "tlean_k_alloc_e" [R "st", R "c3", R "oe3", R "hbvo", R "c0"]
                                  , .callI64 (R "oe5") "tlean_k_alloc_e" [R "st", R "c3", R "oe4", R "fl", R "c0"]
                                  , .callI64 (R "oe6") "tlean_k_alloc_e" [R "st", R "c3", R "oe5", R "fr", R "c0"]
                                  ]
                              ] (R "oe6")
                              [ .ops (stStoreSP S_ERR (R "c1") 100) ] (R "c0")
                          ] (R "r_or")
                      ] (R "r_and")
                      [ .ops (stStoreSP S_ERR (R "c1") 110) ] (R "c0")
                  ] (R "r_ap")
              ] (R "r_boo")
          ] (R "r_fal")
          [ .ops (stStoreSP S_ERR (R "c1") 120) ] (R "c0")
      ]
  }

/-- `@tlean_surf_tac_elim_pair(%st, %exp, %depth, %xnm, %ynm, %kv, %wvty) -> i64` -/
def lowerSurfTacElimPair : MLIRFunc :=
  { name := "tlean_surf_tac_elim_pair"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64), (R "xnm", .i64), (R "ynm", .i64), (R "kv", .i64), (R "wvty", .i64), (R "names", .i64), (R "remaining", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
           , .constI64 (R "c4") 4, .constI64 (R "c6") 6, .constI64 (R "c9") 9, .constI64 (R "f32") 32, .constI64 (R "f128") 128
           , .constI64 (R "cand") SCID_AND, .constI64 (R "cprod") SCID_PROD
           , .constI64 (R "cexs") SCID_EXISTS, .constI64 (R "ceel") SCID_EXISTS_ELIM
           , .addi64 (R "d1") (R "depth") (R "c1")
           ] ++
           stLoadSPArr (R "outer") OFF_E_TAG (R "wvty") 1000 ++
           stLoadSPArr (R "rawOuter") OFF_E_A (R "wvty") 10 ++
           [ .cmpi64 (R "isOuter") .eq (R "outer") (R "c3")
           , .selectI64 (R "ef1") (R "isOuter") (R "rawOuter") (R "c0") ] ++
           stLoadSPArr (R "hb") OFF_E_B (R "wvty") 20 ++
           stLoadSPArr (R "inner") OFF_E_TAG (R "ef1") 1010 ++
           stLoadSPArr (R "rawInner") OFF_E_A (R "ef1") 30 ++
           [ .cmpi64 (R "isInner") .eq (R "inner") (R "c3")
           , .andi1 (R "twoApps") (R "isOuter") (R "isInner")
           , .selectI64 (R "hd") (R "twoApps") (R "rawInner") (R "c0") ] ++
           stLoadSPArr (R "ha") OFF_E_B (R "ef1") 40 ++
           stLoadSPArr (R "htg") OFF_E_TAG (R "hd") 50 ++
           stLoadSPArr (R "hcid") OFF_E_A (R "hd") 60 ++
           stLoadSPArr (R "ulv") OFF_E_B (R "hd") 70 ++
           stLoadSP (R "nloc") S_NLOC 80 ++
           [ .cmpi64 (R "headConst") .eq (R "htg") (R "c2")
           , .andi1 (R "h2") (R "twoApps") (R "headConst")
           , .cmpi64 (R "is_and") .eq (R "hcid") (R "cand")
           , .cmpi64 (R "is_prd") .eq (R "hcid") (R "cprod")
           , .cmpi64 (R "is_exs") .eq (R "hcid") (R "cexs")
           , .ori1 (R "is_ap") (R "is_and") (R "is_prd")
           , .andi1 (R "hit_ap") (R "h2") (R "is_ap")
           , .cmpi64 (R "last") .eq (R "remaining") (R "c0")
           , .andi1 (R "exShape") (R "h2") (R "is_exs")
           , .andi1 (R "hit_ex") (R "exShape") (R "last")
           ])
      , .ifI64 (R "res") (R "hit_ap")
          [ .ops
              [ .callI64 (R "hb1") "tlean_k_e_lift" [R "st", R "hb", R "c0", R "c1", R "f32"]
              , .callI64 (R "exp2") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c2", R "f32"]
              , .callI64 (R "p1") "tlean_surf_push_loc" [R "st", R "xnm", R "ha"]
              , .cmpi64 (R "splitMore") .ugt (R "remaining") (R "c0")
              , .selectI64 (R "rightName") (R "splitMore") (R "c0") (R "ynm")
              , .callI64 (R "p2") "tlean_surf_push_loc" [R "st", R "rightName", R "hb1"] ]
          , .ifI64 (R "kb") (R "splitMore")
              [ .ops
                  [ .subi64 (R "left") (R "remaining") (R "c1")
                  , .callI64 (R "name") "tlean_k_pool_nth" [R "st", R "names", R "left"]
                  , .callI64 (R "pair") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                  , .callI64 (R "pairType") "tlean_k_e_lift" [R "st", R "hb1", R "c0", R "c1", R "f32"]
                  , .callI64 (R "pairWhnf") "tlean_k_whnf" [R "st", R "pairType", R "f32"]
                  , .callI64 (R "sub") "tlean_surf_tac_elim_pair"
                      [R "st", R "exp2", R "d1", R "ynm", R "name", R "pair", R "pairWhnf", R "names", R "left"] ] ]
              (R "sub")
              [ .ops [ .callI64 (R "body") "tlean_surf_parse_tactic" [R "st", R "exp2", R "d1"] ] ]
              (R "body")
          , .ops
              [ .callI64 (R "kbf") "tlean_surf_zonk" [R "st", R "kb", R "f128"]
              , .callI64 (R "pp") "tlean_surf_pop_locs" [R "st", R "nloc"]
              , .callI64 (R "bv0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
              , .callI64 (R "bv1") "tlean_k_alloc_e" [R "st", R "c0", R "c1", R "c0", R "c0"]
              , .callI64 (R "pr0") "tlean_k_alloc_e" [R "st", R "c9", R "hcid", R "c0", R "bv0"]
              , .callI64 (R "pr1") "tlean_k_alloc_e" [R "st", R "c9", R "hcid", R "c1", R "bv1"]
              , .callI64 (R "ha1") "tlean_k_e_lift" [R "st", R "ha", R "c0", R "c1", R "f32"]
              , .callI64 (R "hb2") "tlean_k_e_lift" [R "st", R "hb", R "c0", R "c2", R "f32"]
              , .callI64 (R "kb1") "tlean_k_e_lift" [R "st", R "kbf", R "c2", R "c1", R "f128"]
              , .callI64 (R "l2") "tlean_k_alloc_e" [R "st", R "c6", R "hb2", R "pr1", R "kb1"]
              , .callI64 (R "l1") "tlean_k_alloc_e" [R "st", R "c6", R "ha1", R "pr0", R "l2"]
              , .callI64 (R "l0") "tlean_k_alloc_e" [R "st", R "c6", R "wvty", R "kv", R "l1"]
              ]
          ] (R "l0")
          [ .ifI64 (R "r_ex") (R "hit_ex")
              [ .ops
                  [ .callI64 (R "bv0e") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                  , .callI64 (R "p_l") "tlean_k_e_lift" [R "st", R "hb", R "c0", R "c1", R "f32"]
                  , .callI64 (R "p1e") "tlean_k_alloc_e" [R "st", R "c3", R "p_l", R "bv0e", R "c0"]
                  , .callI64 (R "exp2e") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c2", R "f32"]
                  , .callI64 (R "pe1") "tlean_surf_push_loc" [R "st", R "xnm", R "ha"]
                  , .callI64 (R "pe2") "tlean_surf_push_loc" [R "st", R "ynm", R "p1e"]
                  , .callI64 (R "kbe") "tlean_surf_parse_tactic" [R "st", R "exp2e", R "d1"]
                  , .callI64 (R "ppe") "tlean_surf_pop_locs" [R "st", R "nloc"]
                  , .callI64 (R "lam_in") "tlean_k_alloc_e" [R "st", R "c4", R "p1e", R "kbe", R "c0"]
                  , .callI64 (R "lam_out") "tlean_k_alloc_e" [R "st", R "c4", R "ha", R "lam_in", R "c0"]
                  , .callI64 (R "eec") "tlean_k_alloc_e" [R "st", R "c2", R "ceel", R "ulv", R "c0"]
                  , .callI64 (R "ee1") "tlean_k_alloc_e" [R "st", R "c3", R "eec", R "ha", R "c0"]
                  , .callI64 (R "ee2") "tlean_k_alloc_e" [R "st", R "c3", R "ee1", R "hb", R "c0"]
                  , .callI64 (R "ee3") "tlean_k_alloc_e" [R "st", R "c3", R "ee2", R "exp", R "c0"]
                  , .callI64 (R "ee4") "tlean_k_alloc_e" [R "st", R "c3", R "ee3", R "kv", R "c0"]
                  , .callI64 (R "ee5") "tlean_k_alloc_e" [R "st", R "c3", R "ee4", R "lam_out", R "c0"]
                  ]
              ] (R "ee5")
              [ .ops (stStoreSP S_ERR (R "c1") 90) ] (R "c0")
          ] (R "r_ex")
      ]
  }

/-- `@tlean_surf_tac_obtain(%st, %exp, %depth, %mode) -> i64` (`mode=0` obtain, `1` rcases) -/
def lowerSurfTacObtain : MLIRFunc :=
  let hWith := surfHashBytes [119, 105, 116, 104]
  { name := "tlean_surf_tac_obtain"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64), (R "mode", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
          , .constI64 (R "c4") 4, .constI64 (R "c38") 38, .constI64 (R "c46") 46, .constI64 (R "c47") 47
          , .constI64 (R "c65") 65, .constI64 (R "c66") 66, .constI64 (R "c64") 64
          , .constI64 (R "f32") 32
          , .constI64 (R "f128") 128, .constI64 (R "nf") 9999999
          , .constI64 (R "h_with") hWith, .constI64 (R "cor") SCID_OR, .constI64 (R "corel") SCID_OR_ELIM
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .cmpi64 (R "is_obt") .eq (R "mode") (R "c0")
          ]
      , .ifI64 (R "res") (R "dok")
          [ .ifI64 (R "r_mode") (R "is_obt")
              [ .ops
                  [ .callI64 (R "ex1") "tlean_surf_expect" [R "st", R "c65"]
                  , .callI64 (R "xnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "ex2") "tlean_surf_expect" [R "st", R "c1"]
                  , .callI64 (R "ex3") "tlean_surf_expect" [R "st", R "c46"]
                  , .callI64 (R "ynm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "ex4") "tlean_surf_expect" [R "st", R "c1"] ]
              , .whileI64 "extra" [R "c0", R "c0"]
                  [R "n", R "pool"]
                  [ .callI64 (R "nextToken") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                  , .cmpi64 (R "comma") .eq (R "nextToken") (R "c46")
                  , .cmpi64 (R "room") .ult (R "n") (R "c64")
                  , .andi1 (R "more") (R "comma") (R "room") ]
                  (R "more") [R "count", R "prior"]
                  [ .callI64 (R "skipComma") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "name") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "consume") "tlean_surf_expect" [R "st", R "c1"]
                  , .callI64 (R "cons") "tlean_k_pool_cons" [R "st", R "name", R "prior"]
                  , .addi64 (R "inc") (R "count") (R "c1") ]
                  [R "inc", R "cons"]
              , .ops
                  [ .callI64 (R "ex5") "tlean_surf_expect" [R "st", R "c66"]
                  , .callI64 (R "ex6") "tlean_surf_expect" [R "st", R "c38"]
                  , .cmpi64 (R "e1") .eq (R "ex1") (R "c1")
                  , .cmpi64 (R "e2") .eq (R "ex2") (R "c1")
                  , .cmpi64 (R "e3") .eq (R "ex3") (R "c1")
                  , .cmpi64 (R "e4") .eq (R "ex4") (R "c1")
                  , .cmpi64 (R "e5") .eq (R "ex5") (R "c1")
                  , .cmpi64 (R "e6") .eq (R "ex6") (R "c1")
                  , .andi1 (R "o1") (R "e1") (R "e2")
                  , .andi1 (R "o2") (R "e3") (R "e4")
                  , .andi1 (R "o3") (R "e5") (R "e6")
                  , .andi1 (R "o12") (R "o1") (R "o2")
                  , .andi1 (R "ok_o") (R "o12") (R "o3")
                  ]
              , .ifI64 (R "r_o") (R "ok_o")
                  [ .ops
                      [ .callI64 (R "kv") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                      , .callI64 (R "vty0") "tlean_k_infer_type" [R "st", R "kv", R "f32"]
                      , .callI64 (R "wvty") "tlean_k_whnf" [R "st", R "vty0", R "f128"]
                      , .callI64 (R "ep_o") "tlean_surf_tac_elim_pair" [R "st", R "exp", R "d1", R "xnm", R "ynm", R "kv", R "wvty", (.proj "extra" 1), (.proj "extra" 0)]
                      ]
                  ] (R "ep_o")
                  [ .ops (stStoreSP S_ERR (R "c1") 10) ] (R "c0")
              ] (R "r_o")
              [ .ops
                  [ .callI64 (R "hnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "ex_h") "tlean_surf_expect" [R "st", R "c1"]
                  , .callI64 (R "wv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "ex_w") "tlean_surf_expect" [R "st", R "c1"]
                  , .cmpi64 (R "w_ok") .eq (R "wv") (R "h_with")
                  , .callI64 (R "idx") "tlean_surf_lookup_loc" [R "st", R "hnm"]
                  , .cmpi64 (R "idx_ok") .ult (R "idx") (R "nf")
                  , .andi1 (R "hw_ok") (R "w_ok") (R "idx_ok")
                  , .callI64 (R "k1") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                  , .cmpi64 (R "is_la") .eq (R "k1") (R "c65")
                  ]
              , .ifI64 (R "r_rc") (R "hw_ok")
                  [ .ifI64 (R "r_la") (R "is_la")
                      [ .ops
                          (stLoadSP (R "nloc0") S_NLOC 20 ++
                           [ .callI64 (R "bm1") "tlean_surf_bump" [R "st"]
                           , .callI64 (R "xnm_r") "tlean_surf_peek_val_at" [R "st", R "c0"]
                           , .callI64 (R "ex_x") "tlean_surf_expect" [R "st", R "c1"]
                           , .callI64 (R "ex_cm") "tlean_surf_expect" [R "st", R "c46"]
                           , .callI64 (R "ynm_r") "tlean_surf_peek_val_at" [R "st", R "c0"]
                           , .callI64 (R "ex_y") "tlean_surf_expect" [R "st", R "c1"]
                           , .callI64 (R "ex_ra") "tlean_surf_expect" [R "st", R "c66"]
                           , .subi64 (R "nm1") (R "nloc0") (R "c1")
                           , .subi64 (R "li") (R "nm1") (R "idx")
                           , .addi64 (R "idx1") (R "idx") (R "c1")
                           ] ++
                           stLoadSPArr (R "rawty") OFF_S_LOC_TY (R "li") 30 ++
                           [ .callI64 (R "lifted") "tlean_k_e_lift" [R "st", R "rawty", R "c0", R "idx1", R "f32"]
                           , .callI64 (R "wvty_r") "tlean_k_whnf" [R "st", R "lifted", R "f128"]
                           , .callI64 (R "kv_r") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                           , .callI64 (R "ep_r") "tlean_surf_tac_elim_pair" [R "st", R "exp", R "d1", R "xnm_r", R "ynm_r", R "kv_r", R "wvty_r", R "c0", R "c0"]
                           ])
                      ] (R "ep_r")
                      [ .ops
                          (stLoadSP (R "nloc_or") S_NLOC 40 ++
                           [ .callI64 (R "xn_o") "tlean_surf_peek_val_at" [R "st", R "c0"]
                           , .callI64 (R "ex_xo") "tlean_surf_expect" [R "st", R "c1"]
                           , .callI64 (R "ex_po") "tlean_surf_expect" [R "st", R "c47"]
                           , .callI64 (R "yn_o") "tlean_surf_peek_val_at" [R "st", R "c0"]
                           , .callI64 (R "ex_yo") "tlean_surf_expect" [R "st", R "c1"]
                           , .subi64 (R "nm1_o") (R "nloc_or") (R "c1")
                           , .subi64 (R "li_o") (R "nm1_o") (R "idx")
                           , .addi64 (R "idx1_o") (R "idx") (R "c1")
                           ] ++
                           stLoadSPArr (R "rawty_o") OFF_S_LOC_TY (R "li_o") 50 ++
                           [ .callI64 (R "lifted_o") "tlean_k_e_lift" [R "st", R "rawty_o", R "c0", R "idx1_o", R "f32"]
                           , .callI64 (R "hty_o") "tlean_k_whnf" [R "st", R "lifted_o", R "f128"]
                           ] ++
                           stLoadSPArr (R "ef1_o") OFF_E_A (R "hty_o") 60 ++
                           stLoadSPArr (R "ob_o") OFF_E_B (R "hty_o") 70 ++
                           stLoadSPArr (R "hd_o") OFF_E_A (R "ef1_o") 80 ++
                           stLoadSPArr (R "oa_o") OFF_E_B (R "ef1_o") 90 ++
                           stLoadSPArr (R "htg_o") OFF_E_TAG (R "hd_o") 100 ++
                           stLoadSPArr (R "hcid_o") OFF_E_A (R "hd_o") 110 ++
                           [ .cmpi64 (R "o_is2") .eq (R "htg_o") (R "c2")
                           , .cmpi64 (R "o_isor") .eq (R "hcid_o") (R "cor")
                           , .andi1 (R "or_ok") (R "o_is2") (R "o_isor")
                           ])
                      , .ifI64 (R "or_res") (R "or_ok")
                          [ .ops
                              [ .callI64 (R "exp_l") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                              , .callI64 (R "p1o") "tlean_surf_push_loc" [R "st", R "xn_o", R "oa_o"]
                              , .callI64 (R "kt1") "tlean_surf_parse_tactic" [R "st", R "exp_l", R "d1"]
                              , .callI64 (R "pp1") "tlean_surf_pop_locs" [R "st", R "nloc_or"]
                              , .callI64 (R "p2o") "tlean_surf_push_loc" [R "st", R "yn_o", R "ob_o"]
                              , .callI64 (R "kt2") "tlean_surf_parse_tactic" [R "st", R "exp_l", R "d1"]
                              , .callI64 (R "pp2") "tlean_surf_pop_locs" [R "st", R "nloc_or"]
                              , .callI64 (R "lam1") "tlean_k_alloc_e" [R "st", R "c4", R "oa_o", R "kt1", R "c0"]
                              , .callI64 (R "lam2") "tlean_k_alloc_e" [R "st", R "c4", R "ob_o", R "kt2", R "c0"]
                              , .callI64 (R "hbvo") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                              , .callI64 (R "oec") "tlean_k_alloc_e" [R "st", R "c2", R "corel", R "c0", R "c0"]
                              , .callI64 (R "oe1") "tlean_k_alloc_e" [R "st", R "c3", R "oec", R "oa_o", R "c0"]
                              , .callI64 (R "oe2") "tlean_k_alloc_e" [R "st", R "c3", R "oe1", R "ob_o", R "c0"]
                              , .callI64 (R "oe3") "tlean_k_alloc_e" [R "st", R "c3", R "oe2", R "exp", R "c0"]
                              , .callI64 (R "oe4") "tlean_k_alloc_e" [R "st", R "c3", R "oe3", R "hbvo", R "c0"]
                              , .callI64 (R "oe5") "tlean_k_alloc_e" [R "st", R "c3", R "oe4", R "lam1", R "c0"]
                              , .callI64 (R "oe6") "tlean_k_alloc_e" [R "st", R "c3", R "oe5", R "lam2", R "c0"]
                              ]
                          ] (R "oe6")
                          [ .ops (stStoreSP S_ERR (R "c1") 120) ] (R "c0")
                      ] (R "or_res")
                  ] (R "r_la")
                  [ .ops (stStoreSP S_ERR (R "c1") 130) ] (R "c0")
              ] (R "r_rc")
          ] (R "r_mode")
          [] (R "c0")
      ]
  }

/-- `@tlean_surf_tac_unfold(%st, %exp, %depth) -> i64` -/
def lowerSurfTacUnfold : MLIRFunc :=
  let hAt := surfHashBytes [97, 116]
  { name := "tlean_surf_tac_unfold"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c6") 6
          , .constI64 (R "c64") 64, .constI64 (R "f32") 32, .constI64 (R "f64") 64, .constI64 (R "nf") 9999999
          , .constI64 (R "h_at") hAt
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .callI64 (R "fnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
          , .callI64 (R "exf") "tlean_surf_expect" [R "st", R "c1"]
          , .cmpi64 (R "exf1") .eq (R "exf") (R "c1")
          , .callI64 (R "si") "tlean_surf_lookup_sym" [R "st", R "fnm"]
          , .cmpi64 (R "si_ok") .ult (R "si") (R "nf")
          , .andi1 (R "go0") (R "dok") (R "exf1")
          , .andi1 (R "go") (R "go0") (R "si_ok")
          ]
      , .ifI64 (R "res") (R "go")
          [ .ops
              (stLoadSPArr (R "fcid") OFF_S_SYM_CID (R "si") 10 ++
               stLoadSPArr (R "fnu") OFF_S_SYM_NUNIV (R "si") 20 ++
               stLoadSPArr (R "fval") OFF_C_VAL (R "fcid") 30 ++
               [ .cmpi64 (R "fv_nz") .ugt (R "fval") (R "c0") ])
          , .whileI64 "ufup" [R "fnu", R "c0"]
              [R "ui", R "up"]
              [ .cmpi64 (R "ug0") .ugt (R "ui") (R "c0") ]
              (R "ug0")
              [R "bui", R "bup"]
              [ .subi64 (R "bui1") (R "bui") (R "c1")
              , .callI64 (R "nup") "tlean_k_pool_cons" [R "st", R "c0", R "bup"]
              ]
              [R "bui1", R "nup"]
          , .ops
              [ .callI64 (R "fcst") "tlean_k_alloc_e" [R "st", R "c2", R "fcid", (.proj "ufup" 1), R "c0"]
              , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .callI64 (R "v0") "tlean_surf_peek_val_at" [R "st", R "c0"]
              , .cmpi64 (R "ka1") .eq (R "k0") (R "c1")
              , .cmpi64 (R "va1") .eq (R "v0") (R "h_at")
              , .andi1 (R "has_at") (R "ka1") (R "va1")
              ]
          , .ifI64 (R "r_fv") (R "fv_nz")
              [ .ifI64 (R "r_at") (R "has_at")
                  [ .ops
                      (stLoadSP (R "nloc") S_NLOC 40 ++
                       [ .callI64 (R "bma") "tlean_surf_bump" [R "st"]
                       , .callI64 (R "hnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                       , .callI64 (R "exh") "tlean_surf_expect" [R "st", R "c1"]
                       , .cmpi64 (R "exh1") .eq (R "exh") (R "c1")
                       , .callI64 (R "idx") "tlean_surf_lookup_loc" [R "st", R "hnm"]
                       , .cmpi64 (R "idx_ok") .ult (R "idx") (R "nf")
                       , .andi1 (R "hy_ok") (R "exh1") (R "idx_ok")
                       ])
                  , .ifI64 (R "r_hy") (R "hy_ok")
                      [ .ops
                          ([ .subi64 (R "nm1") (R "nloc") (R "c1")
                           , .subi64 (R "li") (R "nm1") (R "idx")
                           , .addi64 (R "idx1") (R "idx") (R "c1")
                           ] ++
                           stLoadSPArr (R "rawty") OFF_S_LOC_TY (R "li") 50 ++
                           [ .callI64 (R "hty") "tlean_k_e_lift" [R "st", R "rawty", R "c0", R "idx1", R "f32"]
                           , .callI64 (R "hty_u") "tlean_surf_replace_expr" [R "st", R "fcst", R "fval", R "hty", R "f64"]
                           , .callI64 (R "pl") "tlean_surf_push_loc" [R "st", R "hnm", R "hty_u"]
                           , .callI64 (R "exp1") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                           , .callI64 (R "kb") "tlean_surf_parse_tactic" [R "st", R "exp1", R "d1"]
                           , .callI64 (R "pp") "tlean_surf_pop_locs" [R "st", R "nloc"]
                           , .callI64 (R "hbv") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                           , .callI64 (R "lt") "tlean_k_alloc_e" [R "st", R "c6", R "hty_u", R "hbv", R "kb"]
                           ])
                      ] (R "lt")
                      [ .ops (stStoreSP S_ERR (R "c1") 60) ] (R "c0")
                  ] (R "r_hy")
                  [ .ops
                      [ .callI64 (R "exp_u") "tlean_surf_replace_expr" [R "st", R "fcst", R "fval", R "exp", R "f64"]
                      , .callI64 (R "pt") "tlean_surf_parse_tactic" [R "st", R "exp_u", R "d1"]
                      ]
                  ] (R "pt")
              ] (R "r_at")
              [ .ops (stStoreSP S_ERR (R "c1") 70) ] (R "c0")
          ] (R "r_fv")
          [ .ops (stStoreSP S_ERR (R "c1") 80) ] (R "c0")
      ]
  }

/-- `@tlean_surf_tac_by_cases(%st, %exp, %depth, %is_contra) -> i64` -/
def lowerSurfTacByCases : MLIRFunc :=
  { name := "tlean_surf_tac_by_cases"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64), (R "is_contra", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
           , .constI64 (R "c4") 4, .constI64 (R "c37") 37, .constI64 (R "c64") 64, .constI64 (R "f32") 32
           , .constI64 (R "cnot") SCID_NOT, .constI64 (R "cfal") SCID_FALSE
           , .constI64 (R "corel") SCID_OR_ELIM, .constI64 (R "cem") SCID_CLASSICAL_EM
           , .constI64 (R "cbc") SCID_CLASSICAL_BY_CONTRA, .constI64 (R "dh") 104
           , .addi64 (R "d1") (R "depth") (R "c1")
           , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
           , .cmpi64 (R "do_bc") .eq (R "is_contra") (R "c1")
           ] ++ stLoadSP (R "nloc") S_NLOC 10)
      , .ifI64 (R "res") (R "dok")
          [ .ifI64 (R "r_op") (R "do_bc")
              [ .ops
                  [ .callI64 (R "ht") "tlean_surf_is_tac_start" [R "st"]
                  , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                  , .cmpi64 (R "ht0") .eq (R "ht") (R "c0")
                  , .cmpi64 (R "k01") .eq (R "k0") (R "c1")
                  , .andi1 (R "has_h") (R "ht0") (R "k01")
                  ]
              , .ifI64 (R "hnm_c") (R "has_h")
                  [ .ops
                      [ .callI64 (R "hv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                      , .callI64 (R "bmh") "tlean_surf_bump" [R "st"]
                      ]
                  ] (R "hv")
                  [] (R "dh")
              , .ops
                  [ .callI64 (R "enot") "tlean_k_alloc_e" [R "st", R "c2", R "cnot", R "c0", R "c0"]
                  , .callI64 (R "nexp") "tlean_k_alloc_e" [R "st", R "c3", R "enot", R "exp", R "c0"]
                  , .callI64 (R "efal") "tlean_k_alloc_e" [R "st", R "c2", R "cfal", R "c0", R "c0"]
                  , .callI64 (R "pl") "tlean_surf_push_loc" [R "st", R "hnm_c", R "nexp"]
                  , .callI64 (R "kb") "tlean_surf_parse_tactic" [R "st", R "efal", R "d1"]
                  , .callI64 (R "pp") "tlean_surf_pop_locs" [R "st", R "nloc"]
                  , .callI64 (R "lam") "tlean_k_alloc_e" [R "st", R "c4", R "nexp", R "kb", R "c0"]
                  , .callI64 (R "bcc") "tlean_k_alloc_e" [R "st", R "c2", R "cbc", R "c0", R "c0"]
                  , .callI64 (R "bc1") "tlean_k_alloc_e" [R "st", R "c3", R "bcc", R "exp", R "c0"]
                  , .callI64 (R "bc2") "tlean_k_alloc_e" [R "st", R "c3", R "bc1", R "lam", R "c0"]
                  ]
              ] (R "bc2")
              [ .ops
                  [ .callI64 (R "hnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "ex_h") "tlean_surf_expect" [R "st", R "c1"]
                  , .callI64 (R "ex_c") "tlean_surf_expect" [R "st", R "c37"]
                  , .cmpi64 (R "eh1") .eq (R "ex_h") (R "c1")
                  , .cmpi64 (R "ec1") .eq (R "ex_c") (R "c1")
                  , .andi1 (R "hc_ok") (R "eh1") (R "ec1")
                  ]
              , .ifI64 (R "r_hc") (R "hc_ok")
                  [ .ops
                      [ .callI64 (R "kp") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                      , .callI64 (R "enot") "tlean_k_alloc_e" [R "st", R "c2", R "cnot", R "c0", R "c0"]
                      , .callI64 (R "nkp") "tlean_k_alloc_e" [R "st", R "c3", R "enot", R "kp", R "c0"]
                      , .callI64 (R "exp1") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                      , .callI64 (R "p1") "tlean_surf_push_loc" [R "st", R "hnm", R "kp"]
                      , .callI64 (R "kb1") "tlean_surf_parse_tactic" [R "st", R "exp1", R "d1"]
                      , .callI64 (R "pp1") "tlean_surf_pop_locs" [R "st", R "nloc"]
                      , .callI64 (R "p2") "tlean_surf_push_loc" [R "st", R "hnm", R "nkp"]
                      , .callI64 (R "kb2") "tlean_surf_parse_tactic" [R "st", R "exp1", R "d1"]
                      , .callI64 (R "pp2") "tlean_surf_pop_locs" [R "st", R "nloc"]
                      , .callI64 (R "lam1") "tlean_k_alloc_e" [R "st", R "c4", R "kp", R "kb1", R "c0"]
                      , .callI64 (R "lam2") "tlean_k_alloc_e" [R "st", R "c4", R "nkp", R "kb2", R "c0"]
                      , .callI64 (R "emc") "tlean_k_alloc_e" [R "st", R "c2", R "cem", R "c0", R "c0"]
                      , .callI64 (R "em") "tlean_k_alloc_e" [R "st", R "c3", R "emc", R "kp", R "c0"]
                      , .callI64 (R "oec") "tlean_k_alloc_e" [R "st", R "c2", R "corel", R "c0", R "c0"]
                      , .callI64 (R "oe1") "tlean_k_alloc_e" [R "st", R "c3", R "oec", R "kp", R "c0"]
                      , .callI64 (R "oe2") "tlean_k_alloc_e" [R "st", R "c3", R "oe1", R "nkp", R "c0"]
                      , .callI64 (R "oe3") "tlean_k_alloc_e" [R "st", R "c3", R "oe2", R "exp", R "c0"]
                      , .callI64 (R "oe4") "tlean_k_alloc_e" [R "st", R "c3", R "oe3", R "em", R "c0"]
                      , .callI64 (R "oe5") "tlean_k_alloc_e" [R "st", R "c3", R "oe4", R "lam1", R "c0"]
                      , .callI64 (R "oe6") "tlean_k_alloc_e" [R "st", R "c3", R "oe5", R "lam2", R "c0"]
                      ]
                  ] (R "oe6")
                  [ .ops (stStoreSP S_ERR (R "c1") 20) ] (R "c0")
              ] (R "r_hc")
          ] (R "r_op")
          [ .ops (stStoreSP S_ERR (R "c1") 30) ] (R "c0")
      ]
  }

/-- `@tlean_surf_unwrap_not(%st, %e) -> i64` (returns inner prop if `e` is `Not p` or whnf `p -> False`, else `0`) -/
def lowerSurfUnwrapNot : MLIRFunc :=
  { name := "tlean_surf_unwrap_not"
  , params := [(R "st", .ptr), (R "e", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c2") 2, .constI64 (R "c3") 3, .constI64 (R "c5") 5
           , .constI64 (R "f128") 128, .constI64 (R "cnot") SCID_NOT, .constI64 (R "cfal") SCID_FALSE
           ] ++
           stLoadSPArr (R "tg") OFF_E_TAG (R "e") 10 ++
           stLoadSPArr (R "hd") OFF_E_A (R "e") 20 ++
           stLoadSPArr (R "inn") OFF_E_B (R "e") 30 ++
           stLoadSPArr (R "hdt") OFF_E_TAG (R "hd") 40 ++
           stLoadSPArr (R "hdc") OFF_E_A (R "hd") 50 ++
           [ .cmpi64 (R "is3") .eq (R "tg") (R "c3")
           , .cmpi64 (R "is2") .eq (R "hdt") (R "c2")
           , .cmpi64 (R "isn") .eq (R "hdc") (R "cnot")
           , .andi1 (R "s1") (R "is3") (R "is2")
           , .andi1 (R "syn_not") (R "s1") (R "isn")
           ])
      , .ifI64 (R "res") (R "syn_not")
          [] (R "inn")
          [ .ops
              ([ .callI64 (R "w") "tlean_k_whnf" [R "st", R "e", R "f128"] ] ++
               stLoadSPArr (R "wt") OFF_E_TAG (R "w") 60 ++
               stLoadSPArr (R "wd") OFF_E_A (R "w") 70 ++
               stLoadSPArr (R "wc") OFF_E_B (R "w") 80 ++
               stLoadSPArr (R "wct") OFF_E_TAG (R "wc") 90 ++
               stLoadSPArr (R "wcc") OFF_E_A (R "wc") 100 ++
               [ .cmpi64 (R "w5") .eq (R "wt") (R "c5")
               , .cmpi64 (R "wc2") .eq (R "wct") (R "c2")
               , .cmpi64 (R "wcf") .eq (R "wcc") (R "cfal")
               , .andi1 (R "f1") (R "w5") (R "wc2")
               , .andi1 (R "is_fal") (R "f1") (R "wcf")
               , .selectI64 (R "w_out") (R "is_fal") (R "wd") (R "c0")
               ])
          ] (R "w_out")
      ]
  }

/-- `@tlean_surf_tac_push_neg(%st, %exp, %depth) -> i64` -/
def lowerSurfTacPushNeg : MLIRFunc :=
  let hAt := surfHashBytes [97, 116]
  { name := "tlean_surf_tac_push_neg"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
           , .constI64 (R "c4") 4, .constI64 (R "c6") 6, .constI64 (R "c64") 64, .constI64 (R "f32") 32
           , .constI64 (R "f128") 128, .constI64 (R "nf") 9999999
           , .constI64 (R "h_at") hAt, .constI64 (R "cnot") SCID_NOT, .constI64 (R "cbc") SCID_CLASSICAL_BY_CONTRA
           , .addi64 (R "d1") (R "depth") (R "c1")
           , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
           , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
           , .callI64 (R "v0") "tlean_surf_peek_val_at" [R "st", R "c0"]
           , .cmpi64 (R "ka1") .eq (R "k0") (R "c1")
           , .cmpi64 (R "va1") .eq (R "v0") (R "h_at")
           , .andi1 (R "has_at") (R "ka1") (R "va1")
           ] ++ stLoadSP (R "nloc") S_NLOC 10)
      , .ifI64 (R "res") (R "dok")
          [ .ifI64 (R "r_at") (R "has_at")
              [ .ops
                  [ .callI64 (R "bma") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "hnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "exh") "tlean_surf_expect" [R "st", R "c1"]
                  , .cmpi64 (R "exh1") .eq (R "exh") (R "c1")
                  , .callI64 (R "idx") "tlean_surf_lookup_loc" [R "st", R "hnm"]
                  , .cmpi64 (R "idx_ok") .ult (R "idx") (R "nf")
                  , .andi1 (R "hy_ok") (R "exh1") (R "idx_ok")
                  ]
              , .ifI64 (R "r_hy") (R "hy_ok")
                  [ .ops
                      ([ .subi64 (R "nm1") (R "nloc") (R "c1")
                       , .subi64 (R "li") (R "nm1") (R "idx")
                       , .addi64 (R "idx1") (R "idx") (R "c1")
                       ] ++
                       stLoadSPArr (R "rawty") OFF_S_LOC_TY (R "li") 20 ++
                       [ .callI64 (R "hty") "tlean_k_e_lift" [R "st", R "rawty", R "c0", R "idx1", R "f32"]
                       , .callI64 (R "in1") "tlean_surf_unwrap_not" [R "st", R "hty"]
                       , .cmpi64 (R "in1_ok") .ugt (R "in1") (R "c0")
                       , .selectI64 (R "in1_s") (R "in1_ok") (R "in1") (R "c0")
                       , .callI64 (R "p_ty") "tlean_surf_unwrap_not" [R "st", R "in1_s"]
                       , .cmpi64 (R "p_ok") .ugt (R "p_ty") (R "c0")
                       , .andi1 (R "is_nn") (R "in1_ok") (R "p_ok")
                       ])
                  , .ifI64 (R "r_nn") (R "is_nn")
                      [ .ops
                          [ .callI64 (R "hbv") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                          , .callI64 (R "bcc") "tlean_k_alloc_e" [R "st", R "c2", R "cbc", R "c0", R "c0"]
                          , .callI64 (R "bc1") "tlean_k_alloc_e" [R "st", R "c3", R "bcc", R "p_ty", R "c0"]
                          , .callI64 (R "proof") "tlean_k_alloc_e" [R "st", R "c3", R "bc1", R "hbv", R "c0"]
                          , .callI64 (R "pl") "tlean_surf_push_loc" [R "st", R "hnm", R "p_ty"]
                          , .callI64 (R "exp1") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                          , .callI64 (R "ht") "tlean_surf_is_tac_start" [R "st"]
                          , .cmpi64 (R "ht1") .eq (R "ht") (R "c1")
                          ]
                      , .ifI64 (R "kb") (R "ht1")
                          [ .ops [ .callI64 (R "pt") "tlean_surf_parse_tactic" [R "st", R "exp1", R "d1"] ] ] (R "pt")
                          [ .ops [ .callI64 (R "fa") "tlean_surf_find_assumption" [R "st", R "exp1"] ] ] (R "fa")
                      , .ops
                          [ .callI64 (R "pp") "tlean_surf_pop_locs" [R "st", R "nloc"]
                          , .callI64 (R "lt") "tlean_k_alloc_e" [R "st", R "c6", R "p_ty", R "proof", R "kb"]
                          ]
                      ] (R "lt")
                      [ .ops (stStoreSP S_ERR (R "c1") 110) ] (R "c0")
                  ] (R "r_nn")
                  [ .ops (stStoreSP S_ERR (R "c1") 120) ] (R "c0")
              ] (R "r_hy")
              [ .ops
                  [ .callI64 (R "in1") "tlean_surf_unwrap_not" [R "st", R "exp"]
                  , .cmpi64 (R "in1_ok") .ugt (R "in1") (R "c0")
                  , .selectI64 (R "in1_s") (R "in1_ok") (R "in1") (R "c0")
                  , .callI64 (R "p_ty") "tlean_surf_unwrap_not" [R "st", R "in1_s"]
                  , .cmpi64 (R "p_ok") .ugt (R "p_ty") (R "c0")
                  , .andi1 (R "is_nn") (R "in1_ok") (R "p_ok")
                  ]
              , .ifI64 (R "r_gnn") (R "is_nn")
                  [ .ops
                      [ .callI64 (R "htg") "tlean_surf_is_tac_start" [R "st"]
                      , .cmpi64 (R "htg1") .eq (R "htg") (R "c1")
                      ]
                  , .ifI64 (R "kp") (R "htg1")
                      [ .ops [ .callI64 (R "ptg") "tlean_surf_parse_tactic" [R "st", R "p_ty", R "d1"] ] ] (R "ptg")
                      [ .ops [ .callI64 (R "fag") "tlean_surf_find_assumption" [R "st", R "p_ty"] ] ] (R "fag")
                  , .ops
                      [ .callI64 (R "kp1") "tlean_k_e_lift" [R "st", R "kp", R "c0", R "c1", R "f32"]
                      , .callI64 (R "bv0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                      , .callI64 (R "ap") "tlean_k_alloc_e" [R "st", R "c3", R "bv0", R "kp1", R "c0"]
                      , .callI64 (R "enot") "tlean_k_alloc_e" [R "st", R "c2", R "cnot", R "c0", R "c0"]
                      , .callI64 (R "np_ty") "tlean_k_alloc_e" [R "st", R "c3", R "enot", R "p_ty", R "c0"]
                      , .callI64 (R "lam") "tlean_k_alloc_e" [R "st", R "c4", R "np_ty", R "ap", R "c0"]
                      ]
                  ] (R "lam")
                  [ .ops
                      [ .callI64 (R "htf") "tlean_surf_is_tac_start" [R "st"]
                      , .cmpi64 (R "htf1") .eq (R "htf") (R "c1")
                      ]
                  , .ifI64 (R "r_fb") (R "htf1")
                      [ .ops [ .callI64 (R "ptf") "tlean_surf_parse_tactic" [R "st", R "exp", R "d1"] ] ] (R "ptf")
                      [ .ops [ .callI64 (R "trf") "tlean_surf_tac_trivial" [R "st", R "exp"] ] ] (R "trf")
                  ] (R "r_fb")
              ] (R "r_gnn")
          ] (R "r_at")
          [ .ops (stStoreSP S_ERR (R "c1") 210) ] (R "c0")
      ]
  }

/-- `@tlean_surf_tac_congr_subst(%st, %exp, %depth, %op) -> i64`
(`0=subst`, `1=congr`, `2=specialize`, `3=clear`, `4=show`, `5=exfalso`) -/
def lowerSurfTacCongrSubst : MLIRFunc :=
  { name := "tlean_surf_tac_congr_subst"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64), (R "op", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
           , .constI64 (R "c4") 4, .constI64 (R "c5") 5, .constI64 (R "c6") 6, .constI64 (R "c64") 64
           , .constI64 (R "f32") 32
          , .constI64 (R "f64") 64, .constI64 (R "f128") 128, .constI64 (R "nf") 9999999
           , .constI64 (R "ceq") SCID_EQ, .constI64 (R "ceqs") SCID_EQ_SYMM, .constI64 (R "cequ") SCID_EQ_SUBST
           , .constI64 (R "ccga") SCID_CONGR_ARG, .constI64 (R "ccg") SCID_CONGR
           , .constI64 (R "cfal") SCID_FALSE, .constI64 (R "cfe") SCID_FALSE_ELIM
           , .addi64 (R "d1") (R "depth") (R "c1")
           , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
           , .cmpi64 (R "is0") .eq (R "op") (R "c0")
           , .cmpi64 (R "is1") .eq (R "op") (R "c1")
           , .cmpi64 (R "is2") .eq (R "op") (R "c2")
           , .cmpi64 (R "is3") .eq (R "op") (R "c3")
           , .cmpi64 (R "is4") .eq (R "op") (R "c4")
           ] ++ stLoadSP (R "nloc") S_NLOC 10)
      , .ifI64 (R "res") (R "dok")
          [ .ifI64 (R "r0") (R "is0")
              [ .ops
                  [ .callI64 (R "hnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "exh") "tlean_surf_expect" [R "st", R "c1"]
                  , .cmpi64 (R "exh1") .eq (R "exh") (R "c1")
                  , .callI64 (R "idx") "tlean_surf_lookup_loc" [R "st", R "hnm"]
                  , .cmpi64 (R "idx_ok") .ult (R "idx") (R "nf")
                  , .andi1 (R "go_s") (R "exh1") (R "idx_ok")
                  ]
              , .ifI64 (R "rs") (R "go_s")
                  [ .ops
                      ([ .subi64 (R "nm1") (R "nloc") (R "c1")
                       , .subi64 (R "li") (R "nm1") (R "idx")
                       , .addi64 (R "idx1") (R "idx") (R "c1")
                       ] ++
                       stLoadSPArr (R "rawty") OFF_S_LOC_TY (R "li") 20 ++
                       [ .callI64 (R "hty") "tlean_k_e_lift" [R "st", R "rawty", R "c0", R "idx1", R "f32"]
                       , .callI64 (R "whty") "tlean_k_whnf" [R "st", R "hty", R "f128"]
                       ] ++
                       stLoadSPArr (R "ef1") OFF_E_A (R "whty") 30 ++
                       stLoadSPArr (R "rhs") OFF_E_B (R "whty") 40 ++
                       stLoadSPArr (R "ef2") OFF_E_A (R "ef1") 50 ++
                       stLoadSPArr (R "lhs") OFF_E_B (R "ef1") 60 ++
                       stLoadSPArr (R "hd") OFF_E_A (R "ef2") 70 ++
                       stLoadSPArr (R "al") OFF_E_B (R "ef2") 80 ++
                       stLoadSPArr (R "hdtg") OFF_E_TAG (R "hd") 90 ++
                       stLoadSPArr (R "hdcid") OFF_E_A (R "hd") 100 ++
                       stLoadSPArr (R "ulv") OFF_E_B (R "hd") 110 ++
                       [ .cmpi64 (R "h2") .eq (R "hdtg") (R "c2")
                       , .cmpi64 (R "heq") .eq (R "hdcid") (R "ceq")
                       , .andi1 (R "eq_ok") (R "h2") (R "heq")
                       ])
                  , .ifI64 (R "rs_eq") (R "eq_ok")
                      [ .ops
                          [ .callI64 (R "ng") "tlean_surf_replace_expr" [R "st", R "lhs", R "rhs", R "exp", R "f64"]
                          , .callI64 (R "ht") "tlean_surf_is_tac_start" [R "st"]
                          , .cmpi64 (R "ht1") .eq (R "ht") (R "c1")
                          ]
                      , .ifI64 (R "ksub") (R "ht1")
                          [ .ops [ .callI64 (R "pt") "tlean_surf_parse_tactic" [R "st", R "ng", R "d1"] ] ] (R "pt")
                          [ .ops [ .callI64 (R "tr") "tlean_surf_tac_trivial" [R "st", R "ng"] ] ] (R "tr")
                      , .ops
                          [ .callI64 (R "g1") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                          , .callI64 (R "l1") "tlean_k_e_lift" [R "st", R "lhs", R "c0", R "c1", R "f32"]
                          , .callI64 (R "bv0") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                          , .callI64 (R "mot_b") "tlean_surf_replace_expr" [R "st", R "l1", R "bv0", R "g1", R "f64"]
                          , .callI64 (R "mot") "tlean_k_alloc_e" [R "st", R "c4", R "al", R "mot_b", R "c0"]
                          , .callI64 (R "hbv") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                          , .callI64 (R "syc") "tlean_k_alloc_e" [R "st", R "c2", R "ceqs", R "ulv", R "c0"]
                          , .callI64 (R "sy1") "tlean_k_alloc_e" [R "st", R "c3", R "syc", R "al", R "c0"]
                          , .callI64 (R "sy2") "tlean_k_alloc_e" [R "st", R "c3", R "sy1", R "lhs", R "c0"]
                          , .callI64 (R "sy3") "tlean_k_alloc_e" [R "st", R "c3", R "sy2", R "rhs", R "c0"]
                          , .callI64 (R "hrev") "tlean_k_alloc_e" [R "st", R "c3", R "sy3", R "hbv", R "c0"]
                          , .callI64 (R "suc") "tlean_k_alloc_e" [R "st", R "c2", R "cequ", R "ulv", R "c0"]
                          , .callI64 (R "su1") "tlean_k_alloc_e" [R "st", R "c3", R "suc", R "al", R "c0"]
                          , .callI64 (R "su2") "tlean_k_alloc_e" [R "st", R "c3", R "su1", R "mot", R "c0"]
                          , .callI64 (R "su3") "tlean_k_alloc_e" [R "st", R "c3", R "su2", R "rhs", R "c0"]
                          , .callI64 (R "su4") "tlean_k_alloc_e" [R "st", R "c3", R "su3", R "lhs", R "c0"]
                          , .callI64 (R "su5") "tlean_k_alloc_e" [R "st", R "c3", R "su4", R "hrev", R "c0"]
                          , .callI64 (R "su6") "tlean_k_alloc_e" [R "st", R "c3", R "su5", R "ksub", R "c0"]
                          ]
                      ] (R "su6")
                      [ .ops (stStoreSP S_ERR (R "c1") 120) ] (R "c0")
                  ] (R "rs_eq")
                  [ .ops (stStoreSP S_ERR (R "c1") 130) ] (R "c0")
              ] (R "rs")
              [ .ifI64 (R "r1") (R "is1")
                  [ .ops
                      ([ .callI64 (R "wexp") "tlean_k_whnf" [R "st", R "exp", R "f128"] ] ++
                       stLoadSPArr (R "ef1") OFF_E_A (R "wexp") 140 ++
                       stLoadSPArr (R "rhs") OFF_E_B (R "wexp") 150 ++
                       stLoadSPArr (R "ef2") OFF_E_A (R "ef1") 160 ++
                       stLoadSPArr (R "lhs") OFF_E_B (R "ef1") 170 ++
                       stLoadSPArr (R "hd") OFF_E_A (R "ef2") 180 ++
                       stLoadSPArr (R "bt") OFF_E_B (R "ef2") 190 ++
                       stLoadSPArr (R "ltg") OFF_E_TAG (R "lhs") 200 ++
                       stLoadSPArr (R "rtg") OFF_E_TAG (R "rhs") 210 ++
                       stLoadSPArr (R "fl") OFF_E_A (R "lhs") 220 ++
                       stLoadSPArr (R "al") OFF_E_B (R "lhs") 230 ++
                       stLoadSPArr (R "fr") OFF_E_A (R "rhs") 240 ++
                       stLoadSPArr (R "ar") OFF_E_B (R "rhs") 250 ++
                       [ .cmpi64 (R "la3") .eq (R "ltg") (R "c3")
                       , .cmpi64 (R "ra3") .eq (R "rtg") (R "c3")
                       , .andi1 (R "cg_ok") (R "la3") (R "ra3")
                       ])
                  , .ifI64 (R "rcg") (R "cg_ok")
                      [ .ops
                          [ .callI64 (R "at") "tlean_k_infer_type" [R "st", R "al", R "f32"]
                          , .callI64 (R "u") "tlean_surf_sort_level" [R "st", R "at"]
                          , .callI64 (R "v") "tlean_surf_sort_level" [R "st", R "bt"]
                          , .callI64 (R "uvp0") "tlean_k_pool_cons" [R "st", R "v", R "c0"]
                          , .callI64 (R "uvp") "tlean_k_pool_cons" [R "st", R "u", R "uvp0"]
                          , .callI64 (R "up0") "tlean_k_pool_cons" [R "st", R "u", R "c0"]
                          , .callI64 (R "eq_c") "tlean_k_alloc_e" [R "st", R "c2", R "ceq", R "up0", R "c0"]
                          , .callI64 (R "eq_a") "tlean_k_alloc_e" [R "st", R "c3", R "eq_c", R "at", R "c0"]
                          , .callI64 (R "eq_1") "tlean_k_alloc_e" [R "st", R "c3", R "eq_a", R "al", R "c0"]
                          , .callI64 (R "arg_g") "tlean_k_alloc_e" [R "st", R "c3", R "eq_1", R "ar", R "c0"]
                          , .callI64 (R "feq") "tlean_k_is_def_eq" [R "st", R "fl", R "fr", R "f64"]
                          , .cmpi64 (R "feq1") .eq (R "feq") (R "c1")
                          ]
                      , .ifI64 (R "rcg_out") (R "feq1")
                          [ .ops
                              [ .callI64 (R "htc") "tlean_surf_is_tac_start" [R "st"]
                              , .cmpi64 (R "htc1") .eq (R "htc") (R "c1")
                              ]
                          , .ifI64 (R "ka") (R "htc1")
                              [ .ops [ .callI64 (R "ptc") "tlean_surf_parse_tactic" [R "st", R "arg_g", R "d1"] ] ] (R "ptc")
                              [ .ops [ .callI64 (R "trc") "tlean_surf_tac_decision" [R "st", R "arg_g", R "d1"] ] ] (R "trc")
                          , .ops
                              [ .callI64 (R "cac") "tlean_k_alloc_e" [R "st", R "c2", R "ccga", R "uvp", R "c0"]
                              , .callI64 (R "ca1") "tlean_k_alloc_e" [R "st", R "c3", R "cac", R "at", R "c0"]
                              , .callI64 (R "ca2") "tlean_k_alloc_e" [R "st", R "c3", R "ca1", R "bt", R "c0"]
                              , .callI64 (R "ca3") "tlean_k_alloc_e" [R "st", R "c3", R "ca2", R "al", R "c0"]
                              , .callI64 (R "ca4") "tlean_k_alloc_e" [R "st", R "c3", R "ca3", R "ar", R "c0"]
                              , .callI64 (R "ca5") "tlean_k_alloc_e" [R "st", R "c3", R "ca4", R "fl", R "c0"]
                              , .callI64 (R "ca6") "tlean_k_alloc_e" [R "st", R "c3", R "ca5", R "ka", R "c0"]
                              ]
                          ] (R "ca6")
                          [ .ops
                              [ .callI64 (R "uiv") "tlean_k_alloc_u" [R "st", R "c3", R "u", R "v"]
                              , .callI64 (R "uivp") "tlean_k_pool_cons" [R "st", R "uiv", R "c0"]
                              , .callI64 (R "fnty") "tlean_k_alloc_e" [R "st", R "c5", R "at", R "bt", R "c0"]
                              , .callI64 (R "feqc") "tlean_k_alloc_e" [R "st", R "c2", R "ceq", R "uivp", R "c0"]
                              , .callI64 (R "feqa") "tlean_k_alloc_e" [R "st", R "c3", R "feqc", R "fnty", R "c0"]
                              , .callI64 (R "feq1_") "tlean_k_alloc_e" [R "st", R "c3", R "feqa", R "fl", R "c0"]
                              , .callI64 (R "fn_g") "tlean_k_alloc_e" [R "st", R "c3", R "feq1_", R "fr", R "c0"]
                              , .callI64 (R "ht1") "tlean_surf_is_tac_start" [R "st"]
                              , .cmpi64 (R "ht1b") .eq (R "ht1") (R "c1")
                              ]
                          , .ifI64 (R "kf") (R "ht1b")
                              [ .ops [ .callI64 (R "pt1") "tlean_surf_parse_tactic" [R "st", R "fn_g", R "d1"] ] ] (R "pt1")
                              [ .ops [ .callI64 (R "tr1") "tlean_surf_tac_decision" [R "st", R "fn_g", R "d1"] ] ] (R "tr1")
                          , .ops
                              [ .callI64 (R "ht2") "tlean_surf_is_tac_start" [R "st"]
                              , .cmpi64 (R "ht2b") .eq (R "ht2") (R "c1")
                              ]
                          , .ifI64 (R "ka2") (R "ht2b")
                              [ .ops [ .callI64 (R "pt2") "tlean_surf_parse_tactic" [R "st", R "arg_g", R "d1"] ] ] (R "pt2")
                              [ .ops [ .callI64 (R "tr2") "tlean_surf_tac_decision" [R "st", R "arg_g", R "d1"] ] ] (R "tr2")
                          , .ops
                              [ .callI64 (R "cgc") "tlean_k_alloc_e" [R "st", R "c2", R "ccg", R "uvp", R "c0"]
                              , .callI64 (R "cg1") "tlean_k_alloc_e" [R "st", R "c3", R "cgc", R "at", R "c0"]
                              , .callI64 (R "cg2") "tlean_k_alloc_e" [R "st", R "c3", R "cg1", R "bt", R "c0"]
                              , .callI64 (R "cg3") "tlean_k_alloc_e" [R "st", R "c3", R "cg2", R "fl", R "c0"]
                              , .callI64 (R "cg4") "tlean_k_alloc_e" [R "st", R "c3", R "cg3", R "fr", R "c0"]
                              , .callI64 (R "cg5") "tlean_k_alloc_e" [R "st", R "c3", R "cg4", R "al", R "c0"]
                              , .callI64 (R "cg6") "tlean_k_alloc_e" [R "st", R "c3", R "cg5", R "ar", R "c0"]
                              , .callI64 (R "cg7") "tlean_k_alloc_e" [R "st", R "c3", R "cg6", R "kf", R "c0"]
                              , .callI64 (R "cg8") "tlean_k_alloc_e" [R "st", R "c3", R "cg7", R "ka2", R "c0"]
                              ]
                          ] (R "cg8")
                      ] (R "rcg_out")
                      [ .ops (stStoreSP S_ERR (R "c1") 260) ] (R "c0")
                  ] (R "rcg")
                  [ .ifI64 (R "r2") (R "is2")
                      [ .ops
                          [ .callI64 (R "hnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                          , .callI64 (R "exh") "tlean_surf_expect" [R "st", R "c1"]
                          , .cmpi64 (R "exh1") .eq (R "exh") (R "c1")
                          , .callI64 (R "idx") "tlean_surf_lookup_loc" [R "st", R "hnm"]
                          , .cmpi64 (R "idx_ok") .ult (R "idx") (R "nf")
                          , .andi1 (R "go_sp") (R "exh1") (R "idx_ok")
                          ]
                      , .ifI64 (R "rsp") (R "go_sp")
                          [ .ops
                              ([ .subi64 (R "nm1") (R "nloc") (R "c1")
                               , .subi64 (R "li") (R "nm1") (R "idx")
                               , .addi64 (R "idx1") (R "idx") (R "c1")
                               ] ++
                               stLoadSPArr (R "rawty") OFF_S_LOC_TY (R "li") 270 ++
                               [ .callI64 (R "hty0") "tlean_k_e_lift" [R "st", R "rawty", R "c0", R "idx1", R "f32"]
                               , .callI64 (R "hbv0") "tlean_k_alloc_e" [R "st", R "c0", R "idx", R "c0", R "c0"]
                               ])
                          , .whileStmts "spw" [R "hbv0", R "hty0", R "c0"]
                              [R "cur_e", R "cur_ty", R "iter"]
                              [ .callI64 (R "pk_sp") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                              , .callI64 (R "ca") "tlean_surf_can_start_atom" [R "pk_sp"]
                              , .callI64 (R "ht_sp") "tlean_surf_is_tac_start" [R "st"]
                              , .cmpi64 (R "ca1") .eq (R "ca") (R "c1")
                              , .cmpi64 (R "ht0") .eq (R "ht_sp") (R "c0")
                              , .cmpi64 (R "ilt") .ult (R "iter") (R "c64")
                              , .andi1 (R "g1") (R "ca1") (R "ht0")
                              , .andi1 (R "go_w") (R "g1") (R "ilt")
                              ]
                              (R "go_w")
                              [R "bcur_e", R "bcur_ty", R "biter"]
                              [ .ops
                                  ([ .callI64 (R "wct") "tlean_k_whnf" [R "st", R "bcur_ty", R "f64"] ] ++
                                   stLoadSPArr (R "dom") OFF_E_A (R "wct") 280 ++
                                   stLoadSPArr (R "cod") OFF_E_B (R "wct") 290 ++
                                   [ .callI64 (R "ka") "tlean_surf_parse_atom" [R "st", R "dom", R "d1"]
                                   , .callI64 (R "ne") "tlean_k_alloc_e" [R "st", R "c3", R "bcur_e", R "ka", R "c0"]
                                   , .callI64 (R "nty") "tlean_k_e_inst" [R "st", R "cod", R "ka", R "c0", R "f32"]
                                   , .addi64 (R "biter1") (R "biter") (R "c1")
                                   ])
                              ]
                              [R "ne", R "nty", R "biter1"]
                          , .ops
                              [ .callI64 (R "pl") "tlean_surf_push_loc" [R "st", R "hnm", (.proj "spw" 1)]
                              , .callI64 (R "exp1") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                              , .callI64 (R "kb") "tlean_surf_parse_tactic" [R "st", R "exp1", R "d1"]
                              , .callI64 (R "pp") "tlean_surf_pop_locs" [R "st", R "nloc"]
                              , .callI64 (R "lt") "tlean_k_alloc_e" [R "st", R "c6", (.proj "spw" 1), (.proj "spw" 0), R "kb"]
                              ]
                          ] (R "lt")
                          [ .ops (stStoreSP S_ERR (R "c1") 300) ] (R "c0")
                      ] (R "rsp")
                      [ .ifI64 (R "r3") (R "is3")
                          [ .ops
                              [ .callI64 (R "hnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                              , .callI64 (R "exh") "tlean_surf_expect" [R "st", R "c1"]
                              , .cmpi64 (R "exh1") .eq (R "exh") (R "c1")
                              , .callI64 (R "idx") "tlean_surf_lookup_loc" [R "st", R "hnm"]
                              , .cmpi64 (R "idx_ok") .ult (R "idx") (R "nf")
                              , .andi1 (R "go_cl") (R "exh1") (R "idx_ok")
                              ]
                          , .ifI64 (R "rcl") (R "go_cl")
                              [ .ops
                                  ([ .subi64 (R "nm1") (R "nloc") (R "c1")
                                   , .subi64 (R "li") (R "nm1") (R "idx")
                                   ] ++
                                   stLoadSPArr (R "saved_h") OFF_S_LOC_HASH (R "li") 310 ++
                                   stStoreSPArr OFF_S_LOC_HASH (R "li") (R "c0") 320 ++
                                   [ .callI64 (R "kb") "tlean_surf_parse_tactic" [R "st", R "exp", R "d1"] ] ++
                                   stStoreSPArr OFF_S_LOC_HASH (R "li") (R "saved_h") 330)
                              ] (R "kb")
                              [ .ops (stStoreSP S_ERR (R "c1") 340) ] (R "c0")
                          ] (R "rcl")
                          [ .ifI64 (R "r4") (R "is4")
                              [ .ops
                                  [ .callI64 (R "kty") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                  , .callI64 (R "deq") "tlean_k_is_def_eq" [R "st", R "kty", R "exp", R "f128"]
                                  , .cmpi64 (R "deq1") .eq (R "deq") (R "c1")
                                  ]
                              , .ifI64 (R "rsh") (R "deq1")
                                  [ .ops [ .callI64 (R "kb") "tlean_surf_parse_tactic" [R "st", R "kty", R "d1"] ] ] (R "kb")
                                  [ .ops (stStoreSP S_ERR (R "c1") 350) ] (R "c0")
                              ] (R "rsh")
                              [ .ops
                                  [ .callI64 (R "u") "tlean_surf_sort_level" [R "st", R "exp"]
                                  , .callI64 (R "efal") "tlean_k_alloc_e" [R "st", R "c2", R "cfal", R "c0", R "c0"]
                                  , .callI64 (R "kf") "tlean_surf_parse_tactic" [R "st", R "efal", R "d1"]
                                  , .callI64 (R "up") "tlean_k_pool_cons" [R "st", R "u", R "c0"]
                                  , .callI64 (R "fec") "tlean_k_alloc_e" [R "st", R "c2", R "cfe", R "up", R "c0"]
                                  , .callI64 (R "fe1") "tlean_k_alloc_e" [R "st", R "c3", R "fec", R "exp", R "c0"]
                                  , .callI64 (R "fe2") "tlean_k_alloc_e" [R "st", R "c3", R "fe1", R "kf", R "c0"]
                                  ]
                              ] (R "fe2")
                          ] (R "r4")
                      ] (R "r3")
                  ] (R "r2")
              ] (R "r1")
          ] (R "r0")
          [ .ops (stStoreSP S_ERR (R "c1") 360) ] (R "c0")
      ]
  }

/-- `@tlean_surf_tac_nat_prime(%st, %exp) -> i64` (returns `Nat.prime_*` proof term for small prime `Nat.Prime p`, else `0`) -/
def lowerSurfTacNatPrime : MLIRFunc :=
  { name := "tlean_surf_tac_nat_prime"
  , params := [(R "st", .ptr), (R "exp", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c5") 5
           , .constI64 (R "c7") 7
           , .constI64 (R "c11") 11
           , .constI64 (R "f32") 32
           , .constI64 (R "f64") 64
           , .constI64 (R "nf") 9999999
           , .constI64 (R "h_np") (surfHashBytes [78, 97, 116, 46, 80, 114, 105, 109, 101])
           , .callI64 (R "ez") "tlean_surf_zonk" [R "st", R "exp", R "f32"]
           , .callI64 (R "npsi") "tlean_surf_lookup_sym" [R "st", R "h_np"]
           ] ++
           stLoadSPArr (R "etg") OFF_E_TAG (R "ez") 10 ++
           stLoadSPArr (R "fn") OFF_E_A (R "ez") 15 ++
           stLoadSPArr (R "arg") OFF_E_B (R "ez") 20 ++
           stLoadSPArr (R "fntg") OFF_E_TAG (R "fn") 25 ++
           stLoadSPArr (R "fcid") OFF_E_A (R "fn") 30 ++
           [ .cmpi64 (R "np_ok") .ult (R "npsi") (R "nf")
           , .selectI64 (R "npsi_s") (R "np_ok") (R "npsi") (R "c0")
           ] ++
           stLoadSPArr (R "npcid") OFF_S_SYM_CID (R "npsi_s") 35 ++
           [ .cmpi64 (R "e_ap") .eq (R "etg") (R "c3")
           , .cmpi64 (R "fn_c") .eq (R "fntg") (R "c2")
           , .cmpi64 (R "fn_np") .eq (R "fcid") (R "npcid")
           , .andi1 (R "p1") (R "e_ap") (R "fn_c")
           , .andi1 (R "p2") (R "np_ok") (R "fn_np")
           , .andi1 (R "is_np") (R "p1") (R "p2")
           ])
      , .ifI64 (R "res") (R "is_np")
          [ .ops
              ([ .callI64 (R "aw") "tlean_k_whnf" [R "st", R "arg", R "f64"] ] ++
               stLoadSPArr (R "atg") OFF_E_TAG (R "aw") 40 ++
               stLoadSPArr (R "pv") OFF_E_A (R "aw") 45 ++
               [ .cmpi64 (R "a_lit") .eq (R "atg") (R "c7")
               , .cmpi64 (R "is2") .eq (R "pv") (R "c2")
               , .cmpi64 (R "is3") .eq (R "pv") (R "c3")
               , .cmpi64 (R "is5") .eq (R "pv") (R "c5")
               , .cmpi64 (R "is7") .eq (R "pv") (R "c7")
               , .cmpi64 (R "is11") .eq (R "pv") (R "c11")
               , .constI64 (R "h2") (surfHashBytes [78, 97, 116, 46, 112, 114, 105, 109, 101, 95, 116, 119, 111])
               , .constI64 (R "h3") (surfHashBytes [78, 97, 116, 46, 112, 114, 105, 109, 101, 95, 116, 104, 114, 101, 101])
               , .constI64 (R "h5") (surfHashBytes [78, 97, 116, 46, 112, 114, 105, 109, 101, 95, 102, 105, 118, 101])
               , .constI64 (R "h7") (surfHashBytes [78, 97, 116, 46, 112, 114, 105, 109, 101, 95, 115, 101, 118, 101, 110])
               , .constI64 (R "h11") (surfHashBytes [78, 97, 116, 46, 112, 114, 105, 109, 101, 95, 101, 108, 101, 118, 101, 110])
               , .selectI64 (R "s1") (R "is2") (R "h2") (R "c0")
               , .selectI64 (R "s2") (R "is3") (R "h3") (R "s1")
               , .selectI64 (R "s3") (R "is5") (R "h5") (R "s2")
               , .selectI64 (R "s4") (R "is7") (R "h7") (R "s3")
               , .selectI64 (R "ph") (R "is11") (R "h11") (R "s4")
               , .cmpi64 (R "ph_nz") .ugt (R "ph") (R "c0")
               , .andi1 (R "try_lu") (R "a_lit") (R "ph_nz")
               ])
          , .ifI64 (R "pr_ok") (R "try_lu")
              [ .ops
                  [ .callI64 (R "psi") "tlean_surf_lookup_sym" [R "st", R "ph"]
                  , .cmpi64 (R "psi_ok") .ult (R "psi") (R "nf")
                  ]
              , .ifI64 (R "pr_e") (R "psi_ok")
                  [ .ops
                      (stLoadSPArr (R "pcid") OFF_S_SYM_CID (R "psi") 50 ++
                       [ .callI64 (R "pe") "tlean_k_alloc_e" [R "st", R "c2", R "pcid", R "c0", R "c0"] ])
                  ]
                  (R "pe")
                  []
                  (R "c0")
              ]
              (R "pr_e")
              []
              (R "c0")
          ]
          (R "pr_ok")
          []
          (R "c0")
      ]
  }

private def tacticSymbol (name found : String) (bytes : List Nat) (i : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp (i + 4)) (surfHashBytes bytes)
  , .callI64 (Reg.tmp (i + 5)) "tlean_surf_lookup_sym" [R "st", Reg.tmp (i + 4)]
  , .cmpi64 (R found) .ult (Reg.tmp (i + 5)) (R "nf")
  , .selectI64 (Reg.tmp (i + 6)) (R found) (Reg.tmp (i + 5)) (R "c0")
  ] ++ stLoadSPArr (R name) OFF_S_SYM_CID (Reg.tmp (i + 6)) i

private def tacticApp (dst fn arg : String) : MLIROp :=
  .callI64 (R dst) "tlean_k_alloc_e" [R "st", R "c3", R fn, R arg, R "c0"]


/-- Find a local proof of x % m = r with literal modulus and remainder.
    The returned term is a local variable, with a positive index offset. -/
def lowerSurfResidue : MLIRFunc :=
  { name := "tlean_surf_residue"
  , params := [(R "st", .ptr), (R "x", .i64), (R "modulus", .i64)]
  , retTy := .i64, ops := [], retVal := .proj "find" 1
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c7") 7
           , .constI64 (R "nf") 9999999
           , .constI64 (R "fuel") 128
           , .constI64 (R "cap") 64
           , .constI64 (R "modId") SCID_NAT_MOD
           , .constI64 (R "eqId") SCID_EQ
           , .constI64 (R "natId") SCID_NAT ] ++
           stLoadSP (R "count") S_NLOC 10)
      , .whileI64 "find" [R "count", R "c0"]
          [R "i", R "ans"]
          [ .cmpi64 (R "more") .ugt (R "i") (R "c0")
          , .cmpi64 (R "missing") .eq (R "ans") (R "c0")
          , .andi1 (R "scan") (R "more") (R "missing") ]
          (R "scan") [R "cursor", R "prior"]
          ([ .subi64 (R "slot") (R "cursor") (R "c1")
           , .subi64 (R "off") (R "count") (R "slot") ] ++
           stLoadSPArr (R "raw") OFF_S_LOC_TY (R "slot") 20 ++
           [ .callI64 (R "ty") "tlean_k_e_lift" [R "st", R "raw", R "c0", R "off", R "fuel"] ] ++
           stLoadSPArr (R "eq2T") OFF_E_TAG (R "ty") 110 ++
           stLoadSPArr (R "eq2V") OFF_E_A (R "ty") 120 ++
           [ .cmpi64 (R "eq2Ok") .eq (R "eq2T") (R "c3")
           , .selectI64 (R "eq2") (R "eq2Ok") (R "eq2V") (R "c0") ] ++
           stLoadSPArr (R "rhsT") OFF_E_TAG (R "ty") 130 ++
           stLoadSPArr (R "rhsV") OFF_E_B (R "ty") 140 ++
           [ .cmpi64 (R "rhsOk") .eq (R "rhsT") (R "c3")
           , .selectI64 (R "rhs") (R "rhsOk") (R "rhsV") (R "c0") ] ++
           stLoadSPArr (R "lhsT") OFF_E_TAG (R "eq2") 150 ++
           stLoadSPArr (R "lhsV") OFF_E_B (R "eq2") 160 ++
           [ .cmpi64 (R "lhsOk") .eq (R "lhsT") (R "c3")
           , .selectI64 (R "lhs") (R "lhsOk") (R "lhsV") (R "c0") ] ++
           stLoadSPArr (R "eq1T") OFF_E_TAG (R "eq2") 170 ++
           stLoadSPArr (R "eq1V") OFF_E_A (R "eq2") 180 ++
           [ .cmpi64 (R "eq1Ok") .eq (R "eq1T") (R "c3")
           , .selectI64 (R "eq1") (R "eq1Ok") (R "eq1V") (R "c0") ] ++
           stLoadSPArr (R "headT") OFF_E_TAG (R "eq1") 190 ++
           stLoadSPArr (R "headV") OFF_E_A (R "eq1") 200 ++
           [ .cmpi64 (R "headOk") .eq (R "headT") (R "c3")
           , .selectI64 (R "head") (R "headOk") (R "headV") (R "c0") ] ++
           stLoadSPArr (R "ht") OFF_E_TAG (R "head") 210 ++
           stLoadSPArr (R "hc") OFF_E_A (R "head") 220 ++
           [ .cmpi64 (R "hcst") .eq (R "ht") (R "c2")
           , .cmpi64 (R "eq") .eq (R "hc") (R "eqId") ] ++
           stLoadSPArr (R "op1T") OFF_E_TAG (R "lhs") 230 ++
           stLoadSPArr (R "op1V") OFF_E_A (R "lhs") 240 ++
           [ .cmpi64 (R "op1Ok") .eq (R "op1T") (R "c3")
           , .selectI64 (R "op1") (R "op1Ok") (R "op1V") (R "c0") ] ++
           stLoadSPArr (R "mT") OFF_E_TAG (R "lhs") 250 ++
           stLoadSPArr (R "mV") OFF_E_B (R "lhs") 260 ++
           [ .cmpi64 (R "mNode") .eq (R "mT") (R "c3")
           , .selectI64 (R "m") (R "mNode") (R "mV") (R "c0") ] ++
           stLoadSPArr (R "opT") OFF_E_TAG (R "op1") 270 ++
           stLoadSPArr (R "opV") OFF_E_A (R "op1") 280 ++
           [ .cmpi64 (R "opOk") .eq (R "opT") (R "c3")
           , .selectI64 (R "op") (R "opOk") (R "opV") (R "c0") ] ++
           stLoadSPArr (R "argT") OFF_E_TAG (R "op1") 290 ++
           stLoadSPArr (R "argV") OFF_E_B (R "op1") 300 ++
           [ .cmpi64 (R "argOk") .eq (R "argT") (R "c3")
           , .selectI64 (R "arg") (R "argOk") (R "argV") (R "c0") ] ++
           stLoadSPArr (R "ot") OFF_E_TAG (R "op") 310 ++
           stLoadSPArr (R "oc") OFF_E_A (R "op") 320 ++
           [ .cmpi64 (R "ocst") .eq (R "ot") (R "c2")
           , .cmpi64 (R "rem") .eq (R "oc") (R "modId") ] ++
           stLoadSPArr (R "mt") OFF_E_TAG (R "m") 330 ++
           stLoadSPArr (R "rt") OFF_E_TAG (R "rhs") 340 ++
           [ .cmpi64 (R "litM") .eq (R "mt") (R "c7")
           , .cmpi64 (R "litR") .eq (R "rt") (R "c7")
           , .cmpi64 (R "any") .eq (R "modulus") (R "c0")
           , .selectI64 (R "want") (R "any") (R "m") (R "modulus")
           , .callI64 (R "sameM") "tlean_k_is_def_eq" [R "st", R "m", R "want", R "fuel"]
           , .callI64 (R "sameX") "tlean_k_is_def_eq" [R "st", R "arg", R "x", R "fuel"]
           , .cmpi64 (R "modEq") .eq (R "sameM") (R "c1")
           , .cmpi64 (R "xOk") .eq (R "sameX") (R "c1")
           , .andi1 (R "match0") (R "hcst") (R "eq")
           , .andi1 (R "match1") (R "match0") (R "ocst")
           , .andi1 (R "match2") (R "match1") (R "rem")
           , .andi1 (R "match3") (R "match2") (R "litM")
           , .andi1 (R "match4") (R "match3") (R "litR")
           , .andi1 (R "match5") (R "match4") (R "modEq")
           , .andi1 (R "match") (R "match5") (R "xOk")
           , .selectI64 (R "answer") (R "match") (R "off") (R "prior") ])
          [R "slot", R "answer"]
      ]
  }

/-- Produce a proof of x ≠ y by transporting equal remainders along x = y.
    A literal right operand below the modulus uses Nat.mod_eq_of_lt. -/
def lowerSurfModNe : MLIRFunc :=
  { name := "tlean_surf_mod_ne"
  , params := [(R "st", .ptr), (R "goal", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c7") 7
           , .constI64 (R "nf") 9999999
           , .constI64 (R "fuel") 128
           , .constI64 (R "cap") 64
           , .constI64 (R "modId") SCID_NAT_MOD
           , .constI64 (R "eqId") SCID_EQ
           , .constI64 (R "natId") SCID_NAT
           , .constI64 (R "notId") SCID_NOT ] ++
           stLoadSPArr (R "notFnT") OFF_E_TAG (R "goal") 350 ++
           stLoadSPArr (R "notFnV") OFF_E_A (R "goal") 360 ++
           [ .cmpi64 (R "notFnOk") .eq (R "notFnT") (R "c3")
           , .selectI64 (R "notFn") (R "notFnOk") (R "notFnV") (R "c0") ] ++
           stLoadSPArr (R "eqnT") OFF_E_TAG (R "goal") 370 ++
           stLoadSPArr (R "eqnV") OFF_E_B (R "goal") 380 ++
           [ .cmpi64 (R "eqnOk") .eq (R "eqnT") (R "c3")
           , .selectI64 (R "eqn") (R "eqnOk") (R "eqnV") (R "c0") ] ++
           stLoadSPArr (R "nt") OFF_E_TAG (R "notFn") 390 ++
           stLoadSPArr (R "nc") OFF_E_A (R "notFn") 400 ++
           [ .cmpi64 (R "cn") .eq (R "nt") (R "c2")
           , .cmpi64 (R "neg") .eq (R "nc") (R "notId") ] ++
           stLoadSPArr (R "eq2T") OFF_E_TAG (R "eqn") 410 ++
           stLoadSPArr (R "eq2V") OFF_E_A (R "eqn") 420 ++
           [ .cmpi64 (R "eq2Ok") .eq (R "eq2T") (R "c3")
           , .selectI64 (R "eq2") (R "eq2Ok") (R "eq2V") (R "c0") ] ++
           stLoadSPArr (R "yT") OFF_E_TAG (R "eqn") 430 ++
           stLoadSPArr (R "yV") OFF_E_B (R "eqn") 440 ++
           [ .cmpi64 (R "yOk") .eq (R "yT") (R "c3")
           , .selectI64 (R "y") (R "yOk") (R "yV") (R "c0") ] ++
           stLoadSPArr (R "xT") OFF_E_TAG (R "eq2") 450 ++
           stLoadSPArr (R "xV") OFF_E_B (R "eq2") 460 ++
           [ .cmpi64 (R "xOk") .eq (R "xT") (R "c3")
           , .selectI64 (R "x") (R "xOk") (R "xV") (R "c0") ] ++
           stLoadSPArr (R "eq1T") OFF_E_TAG (R "eq2") 470 ++
           stLoadSPArr (R "eq1V") OFF_E_A (R "eq2") 480 ++
           [ .cmpi64 (R "eq1Ok") .eq (R "eq1T") (R "c3")
           , .selectI64 (R "eq1") (R "eq1Ok") (R "eq1V") (R "c0") ] ++
           stLoadSPArr (R "headT") OFF_E_TAG (R "eq1") 490 ++
           stLoadSPArr (R "headV") OFF_E_A (R "eq1") 500 ++
           [ .cmpi64 (R "headOk") .eq (R "headT") (R "c3")
           , .selectI64 (R "head") (R "headOk") (R "headV") (R "c0") ] ++
           stLoadSPArr (R "ht") OFF_E_TAG (R "head") 510 ++
           stLoadSPArr (R "hc") OFF_E_A (R "head") 520 ++
           [ .cmpi64 (R "hcst") .eq (R "ht") (R "c2")
           , .cmpi64 (R "eq") .eq (R "hc") (R "eqId")
           , .andi1 (R "shape0") (R "cn") (R "neg")
           , .andi1 (R "shape1") (R "shape0") (R "hcst")
           , .andi1 (R "shape") (R "shape1") (R "eq") ] ++
           stLoadSP (R "count") S_NLOC 10)
      , .ifI64 (R "result") (R "shape")
          [ .ops
              ([ .callI64 (R "i") "tlean_surf_residue" [R "st", R "x", R "c0"]
               , .cmpi64 (R "knownX") .ugt (R "i") (R "c0")
               , .subi64 (R "sx") (R "count") (R "i")
               , .selectI64 (R "ix") (R "knownX") (R "sx") (R "c0") ] ++
               stLoadSPArr (R "tx") OFF_S_LOC_TY (R "ix") 20 ++
               stLoadSPArr (R "exT") OFF_E_TAG (R "tx") 530 ++
               stLoadSPArr (R "exV") OFF_E_A (R "tx") 540 ++
               [ .cmpi64 (R "exOk") .eq (R "exT") (R "c3")
               , .selectI64 (R "ex") (R "exOk") (R "exV") (R "c0") ] ++
               stLoadSPArr (R "leftT") OFF_E_TAG (R "ex") 550 ++
               stLoadSPArr (R "leftV") OFF_E_B (R "ex") 560 ++
               [ .cmpi64 (R "leftOk") .eq (R "leftT") (R "c3")
               , .selectI64 (R "left") (R "leftOk") (R "leftV") (R "c0") ] ++
               stLoadSPArr (R "modT") OFF_E_TAG (R "left") 570 ++
               stLoadSPArr (R "modV") OFF_E_B (R "left") 580 ++
               [ .cmpi64 (R "modOk") .eq (R "modT") (R "c3")
               , .selectI64 (R "mod") (R "modOk") (R "modV") (R "c0") ] ++
               stLoadSPArr (R "aT") OFF_E_TAG (R "tx") 590 ++
               stLoadSPArr (R "aV") OFF_E_B (R "tx") 600 ++
               [ .cmpi64 (R "aOk") .eq (R "aT") (R "c3")
               , .selectI64 (R "a") (R "aOk") (R "aV") (R "c0") ] ++
               stLoadSPArr (R "an") OFF_E_A (R "a") 610 ++
               stLoadSPArr (R "mn") OFF_E_A (R "mod") 620 ++
               [ .callI64 (R "j") "tlean_surf_residue" [R "st", R "y", R "mod"]
               , .cmpi64 (R "knownY") .ugt (R "j") (R "c0")
               , .subi64 (R "sy") (R "count") (R "j")
               , .selectI64 (R "iy") (R "knownY") (R "sy") (R "c0") ] ++
               stLoadSPArr (R "ty") OFF_S_LOC_TY (R "iy") 30 ++
               stLoadSPArr (R "rightT") OFF_E_TAG (R "ty") 630 ++
               stLoadSPArr (R "rightV") OFF_E_B (R "ty") 640 ++
               [ .cmpi64 (R "rightOk") .eq (R "rightT") (R "c3")
               , .selectI64 (R "right") (R "rightOk") (R "rightV") (R "c0")
               , .selectI64 (R "b") (R "knownY") (R "right") (R "y") ] ++
               stLoadSPArr (R "bn") OFF_E_A (R "b") 650 ++
               stLoadSPArr (R "bt") OFF_E_TAG (R "b") 660 ++
               [ .cmpi64 (R "literal") .eq (R "bt") (R "c7")
               , .cmpi64 (R "below") .ult (R "bn") (R "mn")
               , .cmpi64 (R "small") .ult (R "mn") (R "cap")
               , .cmpi64 (R "aBelow") .ult (R "an") (R "mn")
               , .cmpi64 (R "lower") .ult (R "an") (R "bn")
               , .cmpi64 (R "higher") .ugt (R "an") (R "bn")
               , .ori1 (R "different") (R "lower") (R "higher") ] ++
               tacticSymbol "ltSelf" "ltSelfFound" [78, 97, 116, 46, 108, 116, 95, 115, 117, 99, 99, 95, 115, 101, 108, 102] 670 ++
               tacticSymbol "ltStep" "ltStepFound" [78, 97, 116, 46, 108, 116, 95, 115, 117, 99, 99, 95, 111, 102, 95, 108, 116] 680 ++
               tacticSymbol "modLt" "modLtFound" [78, 97, 116, 46, 109, 111, 100, 95, 101, 113, 95, 111, 102, 95, 108, 116] 690 ++
               tacticSymbol "inj" "injFound" [78, 97, 116, 46, 115, 117, 99, 99, 46, 105, 110, 106] 700 ++
               tacticSymbol "neZero" "neZeroFound" [78, 97, 116, 46, 115, 117, 99, 99, 95, 110, 101, 95, 122, 101, 114, 111] 710 ++
               [ .andi1 (R "ready0") (R "knownX") (R "literal")
               , .andi1 (R "ready1") (R "ready0") (R "below")
               , .andi1 (R "ready2") (R "ready1") (R "small")
               , .andi1 (R "ready3") (R "ready2") (R "aBelow")
               , .andi1 (R "ready4") (R "ready3") (R "different")
               , .andi1 (R "ready5") (R "ready4") (R "ltSelfFound")
               , .andi1 (R "ready6") (R "ready5") (R "ltStepFound")
               , .andi1 (R "ready7") (R "ready6") (R "modLtFound")
               , .andi1 (R "ready8") (R "ready7") (R "injFound")
               , .andi1 (R "ready") (R "ready8") (R "neZeroFound") ])
          , .ifI64 (R "proof") (R "ready")
              [ .ops
                  ([ .constI64 (R "symId") SCID_EQ_SYMM
                   , .constI64 (R "trId") SCID_EQ_TRANS
                   , .constI64 (R "caId") SCID_CONGR_ARG
                   , .callI64 (R "one") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
                   , .callI64 (R "us") "tlean_k_pool_cons" [R "st", R "one", R "c0"]
                   , .callI64 (R "uu") "tlean_k_pool_cons" [R "st", R "one", R "us"]
                   , .callI64 (R "nat") "tlean_k_alloc_e" [R "st", R "c2", R "natId", R "c0", R "c0"]
                   , .callI64 (R "mop") "tlean_k_alloc_e" [R "st", R "c2", R "modId", R "c0", R "c0"]
                   , .callI64 (R "sym") "tlean_k_alloc_e" [R "st", R "c2", R "symId", R "us", R "c0"]
                   , .callI64 (R "trans") "tlean_k_alloc_e" [R "st", R "c2", R "trId", R "us", R "c0"]
                   , .callI64 (R "cong") "tlean_k_alloc_e" [R "st", R "c2", R "caId", R "uu", R "c0"]
                   , .callI64 (R "injC") "tlean_k_alloc_e" [R "st", R "c2", R "inj", R "c0", R "c0"]
                   , .callI64 (R "neC") "tlean_k_alloc_e" [R "st", R "c2", R "neZero", R "c0", R "c0"]
                   , .callI64 (R "z") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"]
                   , tacticApp "remZ0" "mop" "z"
                   , tacticApp "remZ" "remZ0" "mod"
                   , .callI64 (R "remFn") "tlean_k_alloc_e" [R "st", R "c4", R "nat", R "remZ", R "c0"]
                   , .callI64 (R "xl") "tlean_k_e_lift" [R "st", R "x", R "c0", R "c1", R "fuel"]
                   , .callI64 (R "yl") "tlean_k_e_lift" [R "st", R "y", R "c0", R "c1", R "fuel"]
                   , tacticApp "rx0" "mop" "xl"
                   , tacticApp "rx" "rx0" "mod"
                   , tacticApp "ry0" "mop" "yl"
                   , tacticApp "ry" "ry0" "mod"
                   , .callI64 (R "px") "tlean_k_alloc_e" [R "st", R "c0", R "i", R "c0", R "c0"]
                   , tacticApp "rev0" "sym" "nat"
                   , tacticApp "rev1" "rev0" "rx"
                   , tacticApp "rev2" "rev1" "a"
                   , tacticApp "rev" "rev2" "px"
                   , tacticApp "same0" "cong" "nat"
                   , tacticApp "same1" "same0" "nat"
                   , tacticApp "same2" "same1" "xl"
                   , tacticApp "same3" "same2" "yl"
                   , tacticApp "same4" "same3" "remFn"
                   , tacticApp "same" "same4" "z"
                   , tacticApp "mid0" "trans" "nat"
                   , tacticApp "mid1" "mid0" "a"
                   , tacticApp "mid2" "mid1" "rx"
                   , tacticApp "mid3" "mid2" "ry"
                   , tacticApp "mid4" "mid3" "rev"
                   , tacticApp "mid" "mid4" "same" ])
              , .ifI64 (R "py") (R "knownY")
                  [ .ops [ .callI64 (R "hy") "tlean_k_alloc_e" [R "st", R "c0", R "j", R "c0", R "c0"] ] ] (R "hy")
                  [ .ops
                      ([ .callI64 (R "s") "tlean_k_alloc_e" [R "st", R "c2", R "ltSelf", R "c0", R "c0"]
                       , .callI64 (R "step") "tlean_k_alloc_e" [R "st", R "c2", R "ltStep", R "c0", R "c0"]
                       , .callI64 (R "ml") "tlean_k_alloc_e" [R "st", R "c2", R "modLt", R "c0", R "c0"]
                       , tacticApp "start" "s" "b"
                       , .addi64 (R "first") (R "bn") (R "c1") ])
                  , .whileI64 "grow" [R "first", R "start"]
                      [R "k", R "p"] [ .cmpi64 (R "more") .ult (R "k") (R "mn") ]
                      (R "more") [R "v", R "pf"]
                      ([ .callI64 (R "lit") "tlean_k_alloc_e" [R "st", R "c7", R "v", R "c0", R "c0"]
                       , tacticApp "up0" "step" "b"
                       , tacticApp "up1" "up0" "lit"
                       , tacticApp "up" "up1" "pf"
                       , .addi64 (R "inc") (R "v") (R "c1") ])
                      [R "inc", R "up"]
                  , .ops [ tacticApp "mb" "ml" "b", tacticApp "mm" "mb" "mod"
                         , .callI64 (R "mr") "tlean_k_alloc_e" [R "st", R "c3", R "mm", (.proj "grow" 1), R "c0"] ] ]
                  (R "mr")
              , .ops
                  ([ tacticApp "ab0" "trans" "nat"
                   , tacticApp "ab1" "ab0" "a"
                   , tacticApp "ab2" "ab1" "ry"
                   , tacticApp "ab3" "ab2" "b"
                   , tacticApp "ab4" "ab3" "mid"
                   , tacticApp "ab" "ab4" "py"
                   , tacticApp "ba0" "sym" "nat"
                   , tacticApp "ba1" "ba0" "a"
                   , tacticApp "ba2" "ba1" "b"
                   , tacticApp "ba" "ba2" "ab"
                   , .cmpi64 (R "gt") .ugt (R "an") (R "bn")
                   , .selectI64 (R "hi") (R "gt") (R "an") (R "bn")
                   , .selectI64 (R "lo") (R "gt") (R "bn") (R "an")
                   , .selectI64 (R "oriented") (R "gt") (R "ab") (R "ba") ])
              , .whileI64 "strip" [R "hi", R "lo", R "oriented"]
                  [R "u", R "v", R "p"] [ .cmpi64 (R "go") .ugt (R "v") (R "c0") ]
                  (R "go") [R "h", R "l", R "pf"]
                  ([ .subi64 (R "h1") (R "h") (R "c1")
                   , .subi64 (R "l1") (R "l") (R "c1")
                   , .callI64 (R "lh") "tlean_k_alloc_e" [R "st", R "c7", R "h1", R "c0", R "c0"]
                   , .callI64 (R "ll") "tlean_k_alloc_e" [R "st", R "c7", R "l1", R "c0", R "c0"]
                   , tacticApp "predEq0" "injC" "lh"
                   , tacticApp "predEq1" "predEq0" "ll"
                   , tacticApp "predEq" "predEq1" "pf" ])
                  [R "h1", R "l1", R "predEq"]
              , .ops
                  [ .subi64 (R "diff") (.proj "strip" 0) (R "c1")
                  , .callI64 (R "delta") "tlean_k_alloc_e" [R "st", R "c7", R "diff", R "c0", R "c0"]
                  , tacticApp "contra" "neC" "delta"
                  , .callI64 (R "absurd") "tlean_k_alloc_e" [R "st", R "c3", R "contra", (.proj "strip" 2), R "c0"]
                  , .callI64 (R "lambda") "tlean_k_alloc_e" [R "st", R "c4", R "eqn", R "absurd", R "c0"] ] ]
              (R "lambda") [] (R "c0") ]
          (R "proof") [] (R "c0")
      ]
  }

/-- Subtract the smaller literal and rebuild a certificate with Iff.mpr.
    Failed lookups and exhaustion return no proof. -/
def lowerSurfTacCoprime : MLIRFunc :=
  { name := "tlean_surf_tac_coprime"
  , params := [(R "st", .ptr), (R "goal", .i64), (R "fuel", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
    [ .ops
        ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2
         , .constI64 (R "c3") 3, .constI64 (R "c7") 7, .constI64 (R "nf") 9999999
         , .constI64 (R "f") 64
         , .callI64 (R "e") "tlean_surf_zonk" [R "st", R "goal", R "f"]
         ] ++
         stLoadSPArr (R "tag") OFF_E_TAG (R "e") 10 ++
         stLoadSPArr (R "fn") OFF_E_A (R "e") 20 ++
         stLoadSPArr (R "b") OFF_E_B (R "e") 30 ++
         [ .cmpi64 (R "app") .eq (R "tag") (R "c3")
         , .cmpi64 (R "hasFuel") .ugt (R "fuel") (R "c0")
         , .andi1 (R "canTry") (R "app") (R "hasFuel") ])
    , .ifI64 (R "result") (R "canTry")
      [ .ops
          (stLoadSPArr (R "ft") OFF_E_TAG (R "fn") 40 ++
           stLoadSPArr (R "rawHead") OFF_E_A (R "fn") 50 ++
           stLoadSPArr (R "a") OFF_E_B (R "fn") 60 ++
           [ .cmpi64 (R "fa") .eq (R "ft") (R "c3")
           , .selectI64 (R "hd") (R "fa") (R "rawHead") (R "c0") ] ++
           stLoadSPArr (R "ht") OFF_E_TAG (R "hd") 70 ++
           stLoadSPArr (R "hc") OFF_E_A (R "hd") 80 ++
           tacticSymbol "cp" "cpFound" [78, 97, 116, 46, 67, 111, 112, 114, 105, 109, 101] 90 ++
           [ .cmpi64 (R "constant") .eq (R "ht") (R "c2")
           , .cmpi64 (R "matches") .eq (R "hc") (R "cp")
           , .andi1 (R "named") (R "matches") (R "cpFound")
           , .andi1 (R "shape") (R "fa") (R "constant")
           , .andi1 (R "ok") (R "shape") (R "named") ])
      , .ifI64 (R "cert") (R "ok")
        [ .ops
            ([ .callI64 (R "aw") "tlean_k_whnf" [R "st", R "a", R "f"]
             , .callI64 (R "bw") "tlean_k_whnf" [R "st", R "b", R "f"] ] ++
             stLoadSPArr (R "at") OFF_E_TAG (R "aw") 100 ++
             stLoadSPArr (R "bt") OFF_E_TAG (R "bw") 110 ++
             stLoadSPArr (R "x") OFF_E_A (R "aw") 120 ++
             stLoadSPArr (R "y") OFF_E_A (R "bw") 130 ++
             [ .cmpi64 (R "al") .eq (R "at") (R "c7")
             , .cmpi64 (R "bl") .eq (R "bt") (R "c7")
             , .andi1 (R "lits") (R "al") (R "bl")
             , .cmpi64 (R "xl") .eq (R "x") (R "c1")
             , .cmpi64 (R "yl") .eq (R "y") (R "c1")
             , .ori1 (R "one") (R "xl") (R "yl")
             , .andi1 (R "base") (R "one") (R "lits") ])
        , .ifI64 (R "pf") (R "base")
          [ .ops
              (tacticSymbol "ol" "olFound" [78, 97, 116, 46, 99, 111, 112, 114, 105, 109, 101, 95, 111, 110, 101, 95, 108, 101, 102, 116] 140 ++
               tacticSymbol "oright" "orightFound" [78, 97, 116, 46, 99, 111, 112, 114, 105, 109, 101, 95, 111, 110, 101, 95, 114, 105, 103, 104, 116] 150 ++
               [ .selectI64 (R "cid") (R "xl") (R "ol") (R "oright")
               , .selectI64 (R "arg") (R "xl") (R "bw") (R "aw")
               , .callI64 (R "lemma") "tlean_k_alloc_e" [R "st", R "c2", R "cid", R "c0", R "c0"]
               , tacticApp "baseProof" "lemma" "arg"
               , .andi1 (R "both") (R "olFound") (R "orightFound")
               , .selectI64 (R "p") (R "both") (R "baseProof") (R "c0") ])
          ] (R "p")
          [ .ops
              (tacticSymbol "left" "leftFound" [78, 97, 116, 46, 99, 111, 112, 114, 105, 109, 101, 95, 97, 100, 100, 95, 115, 101, 108, 102, 95, 108, 101, 102, 116] 160 ++
               tacticSymbol "right" "rightFound" [78, 97, 116, 46, 99, 111, 112, 114, 105, 109, 101, 95, 97, 100, 100, 95, 115, 101, 108, 102, 95, 114, 105, 103, 104, 116] 170 ++
               tacticSymbol "mpr" "mprFound" [73, 102, 102, 46, 109, 112, 114] 180 ++
               [ .cmpi64 (R "posA") .ugt (R "x") (R "c0")
               , .cmpi64 (R "posB") .ugt (R "y") (R "c0")
               , .cmpi64 (R "more") .ugt (R "x") (R "y")
               , .cmpi64 (R "less") .ult (R "x") (R "y")
               , .ori1 (R "unequal") (R "more") (R "less")
               , .andi1 (R "positive") (R "posA") (R "posB")
               , .andi1 (R "valid") (R "unequal") (R "lits")
               , .andi1 (R "decrease") (R "positive") (R "valid")
               , .andi1 (R "rules") (R "leftFound") (R "rightFound")
               , .andi1 (R "allRules") (R "rules") (R "mprFound")
               , .andi1 (R "step") (R "decrease") (R "allRules") ])
          , .ifI64 (R "recProof") (R "step")
            [ .ops
                [ .cmpi64 (R "gt") .ugt (R "x") (R "y")
                , .selectI64 (R "big") (R "gt") (R "x") (R "y")
                , .selectI64 (R "small") (R "gt") (R "y") (R "x")
                , .subi64 (R "d") (R "big") (R "small")
                , .callI64 (R "lit") "tlean_k_alloc_e" [R "st", R "c7", R "d", R "c0", R "c0"]
                , .selectI64 (R "m") (R "gt") (R "lit") (R "aw")
                , .selectI64 (R "n") (R "gt") (R "bw") (R "lit")
                , tacticApp "cm" "hd" "m", tacticApp "subgoal" "cm" "n"
                , .subi64 (R "rest") (R "fuel") (R "c1")
                , .callI64 (R "sub") "tlean_surf_tac_coprime" [R "st", R "subgoal", R "rest"]
                , .cmpi64 (R "success") .ugt (R "sub") (R "c0") ]
            , .ifI64 (R "lifted") (R "success")
              [ .ops
                  [ .selectI64 (R "rule") (R "gt") (R "left") (R "right")
                  , .callI64 (R "r") "tlean_k_alloc_e" [R "st", R "c2", R "rule", R "c0", R "c0"]
                  , .callI64 (R "mp") "tlean_k_alloc_e" [R "st", R "c2", R "mpr", R "c0", R "c0"]
                  , tacticApp "rm" "r" "m", tacticApp "iff" "rm" "n"
                  , tacticApp "mp1" "mp" "e", tacticApp "mp2" "mp1" "subgoal"
                  , tacticApp "mp3" "mp2" "iff", tacticApp "proof" "mp3" "sub" ]
              ] (R "proof") [] (R "c0")
            ] (R "lifted") [] (R "c0")
          ] (R "recProof")
        ] (R "pf") [] (R "c0")
      ] (R "cert") [] (R "c0")
    ]
  }


/-- Strip matching Nat successors, then lift an assumption with Nat.succ_le_succ. -/
def lowerSurfLeSucc : MLIRFunc :=
  { name := "tlean_surf_le_succ"
  , params := [(R "st", .ptr), (R "x", .i64), (R "y", .i64), (R "fuel", .i64)]
  , retTy := .i64, ops := [], retVal := R "result"
  , stmts :=
    [ .ops
        ([ .constI64 (R "c0") 0, .constI64 (R "c2") 2, .constI64 (R "c3") 3
         , .constI64 (R "c1") 1, .constI64 (R "nf") 9999999
         , .constI64 (R "succ") SCID_NAT_SUCC, .constI64 (R "le") SCID_NAT_LE
         ] ++
         stLoadSPArr (R "xt") OFF_E_TAG (R "x") 10 ++
         stLoadSPArr (R "yt") OFF_E_TAG (R "y") 20 ++
         [ .cmpi64 (R "xa") .eq (R "xt") (R "c3")
         , .cmpi64 (R "ya") .eq (R "yt") (R "c3")
         , .andi1 (R "apps") (R "xa") (R "ya")
         , .cmpi64 (R "enough") .ugt (R "fuel") (R "c0")
         , .andi1 (R "ok") (R "apps") (R "enough") ])
    , .ifI64 (R "result") (R "ok")
      [ .ops
          (stLoadSPArr (R "xf") OFF_E_A (R "x") 30 ++
           stLoadSPArr (R "yf") OFF_E_A (R "y") 40 ++
           stLoadSPArr (R "a") OFF_E_B (R "x") 50 ++
           stLoadSPArr (R "b") OFF_E_B (R "y") 60 ++
           stLoadSPArr (R "xtag") OFF_E_TAG (R "xf") 70 ++
           stLoadSPArr (R "ytag") OFF_E_TAG (R "yf") 80 ++
           stLoadSPArr (R "xc") OFF_E_A (R "xf") 90 ++
           stLoadSPArr (R "yc") OFF_E_A (R "yf") 100 ++
           tacticSymbol "rule" "ruleFound" [78, 97, 116, 46, 115, 117, 99, 99, 95, 108, 101, 95, 115, 117, 99, 99] 110 ++
           [ .cmpi64 (R "xcst") .eq (R "xtag") (R "c2")
           , .cmpi64 (R "ycst") .eq (R "ytag") (R "c2")
           , .cmpi64 (R "xs") .eq (R "xc") (R "succ")
           , .cmpi64 (R "ys") .eq (R "yc") (R "succ")
           , .andi1 (R "cs") (R "xcst") (R "ycst")
           , .andi1 (R "ss") (R "xs") (R "ys")
           , .andi1 (R "pair") (R "cs") (R "ss")
           , .andi1 (R "go") (R "pair") (R "ruleFound") ])
      , .ifI64 (R "proof") (R "go")
        [ .ops
            [ .callI64 (R "lec") "tlean_k_alloc_e" [R "st", R "c2", R "le", R "c0", R "c0"]
            , tacticApp "lea" "lec" "a", tacticApp "goal" "lea" "b"
            , .callI64 (R "h") "tlean_surf_find_assumption" [R "st", R "goal"]
            , .cmpi64 (R "found") .ugt (R "h") (R "c0") ]
        , .ifI64 (R "sub") (R "found") [] (R "h")
            [ .ops [ .subi64 (R "rest") (R "fuel") (R "c1")
                   , .callI64 (R "rec") "tlean_surf_le_succ" [R "st", R "a", R "b", R "rest"] ] ]
            (R "rec")
        , .ops [ .cmpi64 (R "proved") .ugt (R "sub") (R "c0") ]
        , .ifI64 (R "lifted") (R "proved")
            [ .ops [ .callI64 (R "r") "tlean_k_alloc_e" [R "st", R "c2", R "rule", R "c0", R "c0"]
                   , tacticApp "ra" "r" "a", tacticApp "rab" "ra" "b", tacticApp "pf" "rab" "sub" ] ]
            (R "pf") [] (R "c0")
        ] (R "lifted") [] (R "c0")
      ] (R "proof") [] (R "c0")
    ]
  }


/-- `@tlean_surf_tac_decision(%st, %exp, %depth) -> i64` (`norm_num`/`omega`/`linarith`/`ring`) -/
def lowerSurfTacDecision : MLIRFunc :=
  { name := "tlean_surf_tac_decision"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
           , .constI64 (R "c64") 64, .constI64 (R "f32") 32, .constI64 (R "f64") 64, .constI64 (R "f128") 128
           , .constI64 (R "ceq") SCID_EQ, .constI64 (R "ceqs") SCID_EQ_SYMM, .constI64 (R "ceqt") SCID_EQ_TRANS
           , .constI64 (R "cnle") SCID_NAT_LE, .constI64 (R "cnlt") SCID_NAT_LT, .constI64 (R "cnadd") SCID_NAT_ADD
           , .constI64 (R "cnz") SCID_NAT_ZERO, .constI64 (R "cnlr") SCID_NAT_LE_REFL
           , .constI64 (R "cnlt2") SCID_NAT_LE_TRANS, .constI64 (R "cnli") SCID_NAT_LT_IRREFL
           , .constI64 (R "cnac") SCID_NAT_ADD_COMM, .constI64 (R "cnaz") SCID_NAT_ADD_ZERO
           , .constI64 (R "cnza") SCID_NAT_ZERO_ADD, .constI64 (R "cfe") SCID_FALSE_ELIM
           , .callI64 (R "cp_pf") "tlean_surf_tac_coprime" [R "st", R "exp", R "f32"]
           , .cmpi64 (R "cp_hit") .ugt (R "cp_pf") (R "c0")
           ] ++ stLoadSP (R "nloc") S_NLOC 10)
      , .ifI64 (R "tr") (R "cp_hit") [] (R "cp_pf")
          [ .ops [ .callI64 (R "tr0") "tlean_surf_tac_trivial" [R "st", R "exp"] ] ] (R "tr0")
      , .ops [ .cmpi64 (R "tr_ok") .ugt (R "tr") (R "c0") ]
      , .ifI64 (R "res") (R "tr_ok")
          [] (R "tr")
          [ .ops
              [ .callI64 (R "cn") "tlean_surf_find_contra" [R "st"]
              , .cmpi64 (R "cn_ok") .ugt (R "cn") (R "c0")
              ]
          , .ifI64 (R "r_cn") (R "cn_ok")
              [ .ops
                  [ .callI64 (R "uc") "tlean_surf_sort_level" [R "st", R "exp"]
                  , .callI64 (R "upc") "tlean_k_pool_cons" [R "st", R "uc", R "c0"]
                  , .callI64 (R "fec") "tlean_k_alloc_e" [R "st", R "c2", R "cfe", R "upc", R "c0"]
                  , .callI64 (R "fe1") "tlean_k_alloc_e" [R "st", R "c3", R "fec", R "exp", R "c0"]
                  , .callI64 (R "fe2") "tlean_k_alloc_e" [R "st", R "c3", R "fe1", R "cn", R "c0"]
                  ]
              ] (R "fe2")
              [ .whileStmts "ltw" [R "c0", R "c0"]
                  [R "idx", R "fnd"]
                  [ .cmpi64 (R "ilt") .ult (R "idx") (R "nloc")
                  , .cmpi64 (R "nf0") .eq (R "fnd") (R "c0")
                  , .andi1 (R "lgo") (R "ilt") (R "nf0")
                  ]
                  (R "lgo")
                  [R "bidx", R "bfnd"]
                  [ .ops
                      ([ .subi64 (R "nm1") (R "nloc") (R "c1")
                       , .subi64 (R "li") (R "nm1") (R "bidx")
                       , .addi64 (R "idx1") (R "bidx") (R "c1")
                       ] ++
                       stLoadSPArr (R "rawty") OFF_S_LOC_TY (R "li") 20 ++
                       [ .callI64 (R "lty") "tlean_k_e_lift" [R "st", R "rawty", R "c0", R "idx1", R "f32"]
                       , .callI64 (R "wlty") "tlean_k_whnf" [R "st", R "lty", R "f64"]
                       ] ++
                       stLoadSPArr (R "ltg") OFF_E_TAG (R "wlty") 30 ++
                       stLoadSPArr (R "lf1") OFF_E_A (R "wlty") 40 ++
                       stLoadSPArr (R "l_b") OFF_E_B (R "wlty") 50 ++
                       stLoadSPArr (R "lhd") OFF_E_A (R "lf1") 60 ++
                       stLoadSPArr (R "l_a") OFF_E_B (R "lf1") 70 ++
                       stLoadSPArr (R "htg") OFF_E_TAG (R "lhd") 80 ++
                       stLoadSPArr (R "hcid") OFF_E_A (R "lhd") 90 ++
                       [ .cmpi64 (R "a3") .eq (R "ltg") (R "c3")
                       , .cmpi64 (R "c2_") .eq (R "htg") (R "c2")
                       , .cmpi64 (R "is_lt") .eq (R "hcid") (R "cnlt")
                       , .andi1 (R "p1") (R "a3") (R "c2_")
                       , .andi1 (R "p2") (R "p1") (R "is_lt")
                       , .callI64 (R "ab_eq") "tlean_k_is_def_eq" [R "st", R "l_a", R "l_b", R "f64"]
                       , .cmpi64 (R "ab1") .eq (R "ab_eq") (R "c1")
                       , .andi1 (R "hit") (R "p2") (R "ab1")
                       ])
                  , .ifI64 (R "nfnd") (R "hit")
                      [ .ops
                          [ .callI64 (R "hbv") "tlean_k_alloc_e" [R "st", R "c0", R "bidx", R "c0", R "c0"]
                          , .callI64 (R "lic") "tlean_k_alloc_e" [R "st", R "c2", R "cnli", R "c0", R "c0"]
                          , .callI64 (R "li1") "tlean_k_alloc_e" [R "st", R "c3", R "lic", R "l_a", R "c0"]
                          , .callI64 (R "hlf") "tlean_k_alloc_e" [R "st", R "c3", R "li1", R "hbv", R "c0"]
                          ]
                      ] (R "hlf")
                      [] (R "c0")
                  , .ops [ .addi64 (R "bidx1") (R "bidx") (R "c1") ]
                  ]
                  [R "bidx1", R "nfnd"]
              , .ops [ .cmpi64 (R "lt_hit") .ugt (.proj "ltw" 1) (R "c0") ]
              , .ifI64 (R "r_lti") (R "lt_hit")
                  [ .ops
                      [ .callI64 (R "ul") "tlean_surf_sort_level" [R "st", R "exp"]
                      , .callI64 (R "upl") "tlean_k_pool_cons" [R "st", R "ul", R "c0"]
                      , .callI64 (R "fecl") "tlean_k_alloc_e" [R "st", R "c2", R "cfe", R "upl", R "c0"]
                      , .callI64 (R "fel1") "tlean_k_alloc_e" [R "st", R "c3", R "fecl", R "exp", R "c0"]
                      , .callI64 (R "fel2") "tlean_k_alloc_e" [R "st", R "c3", R "fel1", (.proj "ltw" 1), R "c0"]
                      ]
                  ] (R "fel2")
                  [ .ops
                      ([ .callI64 (R "wexp") "tlean_k_whnf" [R "st", R "exp", R "f128"] ] ++
                       stLoadSPArr (R "gtg") OFF_E_TAG (R "wexp") 100 ++
                       stLoadSPArr (R "gf1") OFF_E_A (R "wexp") 110 ++
                       stLoadSPArr (R "g_b") OFF_E_B (R "wexp") 120 ++
                       stLoadSPArr (R "gf2") OFF_E_A (R "gf1") 130 ++
                       stLoadSPArr (R "g_a") OFF_E_B (R "gf1") 140 ++
                       stLoadSPArr (R "gf3") OFF_E_A (R "gf2") 150 ++
                       stLoadSPArr (R "g_al") OFF_E_B (R "gf2") 160 ++
                       stLoadSPArr (R "gh2_tg") OFF_E_TAG (R "gf2") 170 ++
                       stLoadSPArr (R "gh2_c") OFF_E_A (R "gf2") 180 ++
                       stLoadSPArr (R "gh3_tg") OFF_E_TAG (R "gf3") 190 ++
                       stLoadSPArr (R "gh3_c") OFF_E_A (R "gf3") 200 ++
                       stLoadSPArr (R "gh3_u") OFF_E_B (R "gf3") 210 ++
                       [ .cmpi64 (R "g3") .eq (R "gtg") (R "c3")
                       , .cmpi64 (R "gh2_2") .eq (R "gh2_tg") (R "c2")
                       , .cmpi64 (R "gh2_le") .eq (R "gh2_c") (R "cnle")
                       , .andi1 (R "le1") (R "g3") (R "gh2_2")
                       , .andi1 (R "is_le") (R "le1") (R "gh2_le")
                       , .cmpi64 (R "gh3_2") .eq (R "gh3_tg") (R "c2")
                       , .cmpi64 (R "gh3_eq") .eq (R "gh3_c") (R "ceq")
                       , .andi1 (R "eq1") (R "g3") (R "gh3_2")
                       , .andi1 (R "is_eq") (R "eq1") (R "gh3_eq")
                       ])
                  , .ifI64 (R "r_goal") (R "is_le")
                      [ .ops
                          [ .callI64 (R "ab_deq") "tlean_k_is_def_eq" [R "st", R "g_a", R "g_b", R "f64"]
                          , .cmpi64 (R "ab_1") .eq (R "ab_deq") (R "c1")
                          ]
                      , .ifI64 (R "r_ler") (R "ab_1")
                          [ .ops
                              [ .callI64 (R "lrc") "tlean_k_alloc_e" [R "st", R "c2", R "cnlr", R "c0", R "c0"]
                              , .callI64 (R "lr1") "tlean_k_alloc_e" [R "st", R "c3", R "lrc", R "g_a", R "c0"]
                              ]
                          ] (R "lr1")
                          [ .whileStmts "lew1" [R "c0", R "c0"]
                              [R "i1", R "fnd"]
                              [ .cmpi64 (R "ilt1") .ult (R "i1") (R "nloc")
                              , .cmpi64 (R "nf1") .eq (R "fnd") (R "c0")
                              , .andi1 (R "go1") (R "ilt1") (R "nf1")
                              ]
                              (R "go1")
                              [R "bi1", R "bfnd1"]
                              [ .ops
                                  ([ .subi64 (R "nm1_1") (R "nloc") (R "c1")
                                   , .subi64 (R "li1") (R "nm1_1") (R "bi1")
                                   , .addi64 (R "idx1_1") (R "bi1") (R "c1")
                                   ] ++
                                   stLoadSPArr (R "rt1") OFF_S_LOC_TY (R "li1") 220 ++
                                   [ .callI64 (R "lt1") "tlean_k_e_lift" [R "st", R "rt1", R "c0", R "idx1_1", R "f32"]
                                   , .callI64 (R "wt1") "tlean_k_whnf" [R "st", R "lt1", R "f64"]
                                   ] ++
                                   stLoadSPArr (R "w1tg") OFF_E_TAG (R "wt1") 230 ++
                                   stLoadSPArr (R "w1f1") OFF_E_A (R "wt1") 240 ++
                                   stLoadSPArr (R "w1_m") OFF_E_B (R "wt1") 250 ++
                                   stLoadSPArr (R "w1hd") OFF_E_A (R "w1f1") 260 ++
                                   stLoadSPArr (R "w1_a") OFF_E_B (R "w1f1") 270 ++
                                   stLoadSPArr (R "w1ht") OFF_E_TAG (R "w1hd") 280 ++
                                   stLoadSPArr (R "w1hc") OFF_E_A (R "w1hd") 290 ++
                                   [ .cmpi64 (R "w1_3") .eq (R "w1tg") (R "c3")
                                   , .cmpi64 (R "w1_2") .eq (R "w1ht") (R "c2")
                                   , .cmpi64 (R "w1_le") .eq (R "w1hc") (R "cnle")
                                   , .callI64 (R "a_eq") "tlean_k_is_def_eq" [R "st", R "w1_a", R "g_a", R "f64"]
                                   , .cmpi64 (R "a_eq1") .eq (R "a_eq") (R "c1")
                                   , .andi1 (R "q1") (R "w1_3") (R "w1_2")
                                   , .andi1 (R "q2") (R "w1_le") (R "a_eq1")
                                   , .andi1 (R "hit1") (R "q1") (R "q2")
                                   ])
                              , .ifI64 (R "nfnd1") (R "hit1")
                                  [ .whileStmts "lew2" [R "c0", R "c0"]
                                      [R "i2", R "fnd2"]
                                      [ .cmpi64 (R "ilt2") .ult (R "i2") (R "nloc")
                                      , .cmpi64 (R "nf2") .eq (R "fnd2") (R "c0")
                                      , .andi1 (R "go2") (R "ilt2") (R "nf2")
                                      ]
                                      (R "go2")
                                      [R "bi2", R "bfnd2"]
                                      [ .ops
                                          ([ .subi64 (R "nm1_2") (R "nloc") (R "c1")
                                           , .subi64 (R "li2") (R "nm1_2") (R "bi2")
                                           , .addi64 (R "idx1_2") (R "bi2") (R "c1")
                                           ] ++
                                           stLoadSPArr (R "rt2") OFF_S_LOC_TY (R "li2") 300 ++
                                           [ .callI64 (R "lt2") "tlean_k_e_lift" [R "st", R "rt2", R "c0", R "idx1_2", R "f32"]
                                           , .callI64 (R "wt2") "tlean_k_whnf" [R "st", R "lt2", R "f64"]
                                           ] ++
                                           stLoadSPArr (R "w2tg") OFF_E_TAG (R "wt2") 310 ++
                                           stLoadSPArr (R "w2f1") OFF_E_A (R "wt2") 320 ++
                                           stLoadSPArr (R "w2_b") OFF_E_B (R "wt2") 330 ++
                                           stLoadSPArr (R "w2hd") OFF_E_A (R "w2f1") 340 ++
                                           stLoadSPArr (R "w2_m") OFF_E_B (R "w2f1") 350 ++
                                           stLoadSPArr (R "w2ht") OFF_E_TAG (R "w2hd") 360 ++
                                           stLoadSPArr (R "w2hc") OFF_E_A (R "w2hd") 370 ++
                                           [ .cmpi64 (R "w2_3") .eq (R "w2tg") (R "c3")
                                           , .cmpi64 (R "w2_2") .eq (R "w2ht") (R "c2")
                                           , .cmpi64 (R "w2_le") .eq (R "w2hc") (R "cnle")
                                           , .callI64 (R "m_eq") "tlean_k_is_def_eq" [R "st", R "w2_m", R "w1_m", R "f64"]
                                           , .callI64 (R "b_eq") "tlean_k_is_def_eq" [R "st", R "w2_b", R "g_b", R "f64"]
                                           , .cmpi64 (R "m_eq1") .eq (R "m_eq") (R "c1")
                                           , .cmpi64 (R "b_eq1") .eq (R "b_eq") (R "c1")
                                           , .andi1 (R "r1") (R "w2_3") (R "w2_2")
                                           , .andi1 (R "r2") (R "w2_le") (R "m_eq1")
                                           , .andi1 (R "r3") (R "r1") (R "r2")
                                           , .andi1 (R "hit2") (R "r3") (R "b_eq1")
                                           ])
                                      , .ifI64 (R "nfnd2") (R "hit2")
                                          [ .ops
                                              [ .callI64 (R "h1v") "tlean_k_alloc_e" [R "st", R "c0", R "bi1", R "c0", R "c0"]
                                              , .callI64 (R "h2v") "tlean_k_alloc_e" [R "st", R "c0", R "bi2", R "c0", R "c0"]
                                              , .callI64 (R "ltc") "tlean_k_alloc_e" [R "st", R "c2", R "cnlt2", R "c0", R "c0"]
                                              , .callI64 (R "lt1_") "tlean_k_alloc_e" [R "st", R "c3", R "ltc", R "g_a", R "c0"]
                                              , .callI64 (R "lt2_") "tlean_k_alloc_e" [R "st", R "c3", R "lt1_", R "w1_m", R "c0"]
                                              , .callI64 (R "lt3_") "tlean_k_alloc_e" [R "st", R "c3", R "lt2_", R "g_b", R "c0"]
                                              , .callI64 (R "lt4_") "tlean_k_alloc_e" [R "st", R "c3", R "lt3_", R "h1v", R "c0"]
                                              , .callI64 (R "lt5_") "tlean_k_alloc_e" [R "st", R "c3", R "lt4_", R "h2v", R "c0"]
                                              ]
                                          ] (R "lt5_")
                                          [] (R "c0")
                                      , .ops [ .addi64 (R "bi2_1") (R "bi2") (R "c1") ]
                                      ]
                                      [R "bi2_1", R "nfnd2"]
                                  ] (.proj "lew2" 1)
                                  [] (R "c0")
                              , .ops [ .addi64 (R "bi1_1") (R "bi1") (R "c1") ]
                              ]
                              [R "bi1_1", R "nfnd1"]
                          ] (.proj "lew1" 1)
                      , .ops [ .cmpi64 (R "leHit") .ugt (R "r_ler") (R "c0") ]
                      , .ifI64 (R "leFinal") (R "leHit") [] (R "r_ler")
                          [ .ops [ .callI64 (R "succpf") "tlean_surf_le_succ" [R "st", R "g_a", R "g_b", R "f32"] ] ] (R "succpf")
                      ] (R "leFinal")
                      [ .ifI64 (R "r_eqd") (R "is_eq")
                          [ .whileStmts "eqw" [R "c0", R "c0"]
                              [R "ie", R "fnd"]
                              [ .cmpi64 (R "ilt") .ult (R "ie") (R "nloc")
                              , .cmpi64 (R "nf0") .eq (R "fnd") (R "c0")
                              , .andi1 (R "ego") (R "ilt") (R "nf0")
                              ]
                              (R "ego")
                              [R "bie", R "bfnd"]
                              [ .ops
                                  ([ .subi64 (R "nm1") (R "nloc") (R "c1")
                                   , .subi64 (R "li") (R "nm1") (R "bie")
                                   , .addi64 (R "idx1") (R "bie") (R "c1")
                                   ] ++
                                   stLoadSPArr (R "rawty") OFF_S_LOC_TY (R "li") 380 ++
                                   [ .callI64 (R "lty") "tlean_k_e_lift" [R "st", R "rawty", R "c0", R "idx1", R "f32"]
                                   , .callI64 (R "wlty") "tlean_k_whnf" [R "st", R "lty", R "f64"]
                                   ] ++
                                   stLoadSPArr (R "wtg") OFF_E_TAG (R "wlty") 390 ++
                                   stLoadSPArr (R "wf1") OFF_E_A (R "wlty") 400 ++
                                   stLoadSPArr (R "w_r") OFF_E_B (R "wlty") 410 ++
                                   stLoadSPArr (R "wf2") OFF_E_A (R "wf1") 420 ++
                                   stLoadSPArr (R "w_l") OFF_E_B (R "wf1") 430 ++
                                   stLoadSPArr (R "whd") OFF_E_A (R "wf2") 440 ++
                                   stLoadSPArr (R "whtg") OFF_E_TAG (R "whd") 450 ++
                                   stLoadSPArr (R "whcid") OFF_E_A (R "whd") 460 ++
                                   [ .cmpi64 (R "w3") .eq (R "wtg") (R "c3")
                                   , .cmpi64 (R "wh2") .eq (R "whtg") (R "c2")
                                   , .cmpi64 (R "wheq") .eq (R "whcid") (R "ceq")
                                   , .callI64 (R "rl_eq") "tlean_k_is_def_eq" [R "st", R "w_l", R "g_b", R "f64"]
                                   , .callI64 (R "lr_eq") "tlean_k_is_def_eq" [R "st", R "w_r", R "g_a", R "f64"]
                                   , .cmpi64 (R "rl1") .eq (R "rl_eq") (R "c1")
                                   , .cmpi64 (R "lr1") .eq (R "lr_eq") (R "c1")
                                   , .andi1 (R "e1") (R "w3") (R "wh2")
                                   , .andi1 (R "e2") (R "wheq") (R "rl1")
                                   , .andi1 (R "e3") (R "e1") (R "e2")
                                   , .andi1 (R "ehit") (R "e3") (R "lr1")
                                   ])
                              , .ifI64 (R "enf") (R "ehit")
                                  [ .ops
                                      [ .callI64 (R "hbv") "tlean_k_alloc_e" [R "st", R "c0", R "bie", R "c0", R "c0"]
                                      , .callI64 (R "syc") "tlean_k_alloc_e" [R "st", R "c2", R "ceqs", R "gh3_u", R "c0"]
                                      , .callI64 (R "sy1") "tlean_k_alloc_e" [R "st", R "c3", R "syc", R "g_al", R "c0"]
                                      , .callI64 (R "sy2") "tlean_k_alloc_e" [R "st", R "c3", R "sy1", R "w_l", R "c0"]
                                      , .callI64 (R "sy3") "tlean_k_alloc_e" [R "st", R "c3", R "sy2", R "w_r", R "c0"]
                                      , .callI64 (R "sy4") "tlean_k_alloc_e" [R "st", R "c3", R "sy3", R "hbv", R "c0"]
                                      ]
                                  ] (R "sy4")
                                  [] (R "c0")
                              , .ops [ .addi64 (R "bie1") (R "bie") (R "c1") ]
                              ]
                              [R "bie1", R "enf"]
                          , .ops [ .cmpi64 (R "sym_hit") .ugt (.proj "eqw" 1) (R "c0") ]
                          , .ifI64 (R "r_sym") (R "sym_hit")
                              [] (.proj "eqw" 1)
                              [ .ops
                                  (stLoadSPArr (R "atg") OFF_E_TAG (R "g_a") 470 ++
                                   stLoadSPArr (R "af1") OFF_E_A (R "g_a") 480 ++
                                   stLoadSPArr (R "a2") OFF_E_B (R "g_a") 490 ++
                                   stLoadSPArr (R "ahd") OFF_E_A (R "af1") 500 ++
                                   stLoadSPArr (R "a1") OFF_E_B (R "af1") 510 ++
                                   stLoadSPArr (R "aht") OFF_E_TAG (R "ahd") 520 ++
                                   stLoadSPArr (R "ahc") OFF_E_A (R "ahd") 530 ++
                                   stLoadSPArr (R "btg") OFF_E_TAG (R "g_b") 540 ++
                                   stLoadSPArr (R "bf1") OFF_E_A (R "g_b") 550 ++
                                   stLoadSPArr (R "b2") OFF_E_B (R "g_b") 560 ++
                                   stLoadSPArr (R "bhd") OFF_E_A (R "bf1") 570 ++
                                   stLoadSPArr (R "b1") OFF_E_B (R "bf1") 580 ++
                                   stLoadSPArr (R "bht") OFF_E_TAG (R "bhd") 590 ++
                                   stLoadSPArr (R "bhc") OFF_E_A (R "bhd") 600 ++
                                   [ .cmpi64 (R "a3") .eq (R "atg") (R "c3")
                                   , .cmpi64 (R "ah2") .eq (R "aht") (R "c2")
                                   , .cmpi64 (R "ahad") .eq (R "ahc") (R "cnadd")
                                   , .andi1 (R "ap1") (R "a3") (R "ah2")
                                   , .andi1 (R "a_add") (R "ap1") (R "ahad")
                                   , .cmpi64 (R "b3") .eq (R "btg") (R "c3")
                                   , .cmpi64 (R "bh2") .eq (R "bht") (R "c2")
                                   , .cmpi64 (R "bhad") .eq (R "bhc") (R "cnadd")
                                   , .andi1 (R "bp1") (R "b3") (R "bh2")
                                   , .andi1 (R "b_add") (R "bp1") (R "bhad")
                                   , .callI64 (R "c12") "tlean_k_is_def_eq" [R "st", R "a1", R "b2", R "f64"]
                                   , .callI64 (R "c21") "tlean_k_is_def_eq" [R "st", R "a2", R "b1", R "f64"]
                                   , .cmpi64 (R "c12b") .eq (R "c12") (R "c1")
                                   , .cmpi64 (R "c21b") .eq (R "c21") (R "c1")
                                   , .andi1 (R "ab_add") (R "a_add") (R "b_add")
                                   , .andi1 (R "sw_ok") (R "c12b") (R "c21b")
                                   , .andi1 (R "is_cm") (R "ab_add") (R "sw_ok")
                                   ])
                              , .ifI64 (R "r_ring") (R "is_cm")
                                  [ .ops
                                      [ .callI64 (R "acc") "tlean_k_alloc_e" [R "st", R "c2", R "cnac", R "c0", R "c0"]
                                      , .callI64 (R "ac1") "tlean_k_alloc_e" [R "st", R "c3", R "acc", R "a1", R "c0"]
                                      , .callI64 (R "ac2") "tlean_k_alloc_e" [R "st", R "c3", R "ac1", R "a2", R "c0"]
                                      ]
                                  ] (R "ac2")
                                  [ .ops
                                      [ .callI64 (R "enz") "tlean_k_alloc_e" [R "st", R "c2", R "cnz", R "c0", R "c0"]
                                      , .callI64 (R "z2") "tlean_k_is_def_eq" [R "st", R "a2", R "enz", R "f64"]
                                      , .callI64 (R "z1") "tlean_k_is_def_eq" [R "st", R "a1", R "enz", R "f64"]
                                      , .callI64 (R "m1") "tlean_k_is_def_eq" [R "st", R "a1", R "g_b", R "f64"]
                                      , .callI64 (R "m2") "tlean_k_is_def_eq" [R "st", R "a2", R "g_b", R "f64"]
                                      , .cmpi64 (R "z2b") .eq (R "z2") (R "c1")
                                      , .cmpi64 (R "z1b") .eq (R "z1") (R "c1")
                                      , .cmpi64 (R "m1b") .eq (R "m1") (R "c1")
                                      , .cmpi64 (R "m2b") .eq (R "m2") (R "c1")
                                      , .andi1 (R "az0") (R "a_add") (R "z2b")
                                      , .andi1 (R "az_ok") (R "az0") (R "m1b")
                                      , .andi1 (R "za0") (R "a_add") (R "z1b")
                                      , .andi1 (R "za_ok") (R "za0") (R "m2b")
                                      ]
                                  , .ifI64 (R "r_z") (R "az_ok")
                                      [ .ops
                                          [ .callI64 (R "azc") "tlean_k_alloc_e" [R "st", R "c2", R "cnaz", R "c0", R "c0"]
                                          , .callI64 (R "az1") "tlean_k_alloc_e" [R "st", R "c3", R "azc", R "a1", R "c0"]
                                          ]
                                      ] (R "az1")
                                      [ .ifI64 (R "r_za") (R "za_ok")
                                          [ .ops
                                              [ .callI64 (R "zac") "tlean_k_alloc_e" [R "st", R "c2", R "cnza", R "c0", R "c0"]
                                              , .callI64 (R "za1") "tlean_k_alloc_e" [R "st", R "c3", R "zac", R "a2", R "c0"]
                                              ]
                                          ] (R "za1")
                                          [ .ops (stStoreSP S_ERR (R "c1") 610) ] (R "c0")
                                      ] (R "r_za")
                                  ] (R "r_z")
                              ] (R "r_ring")
                          ] (R "r_sym")
                          [ .ops
                              [ .callI64 (R "np_pf") "tlean_surf_tac_nat_prime" [R "st", R "exp"]
                              , .cmpi64 (R "np_hit") .ugt (R "np_pf") (R "c0")
                              ]
                          , .ifI64 (R "r_np_f") (R "np_hit")
                              [] (R "np_pf")
                              [ .ops [ .callI64 (R "modNe") "tlean_surf_mod_ne" [R "st", R "exp"]
                                     , .cmpi64 (R "missingMod") .eq (R "modNe") (R "c0") ]
                              , .ifI64 (R "miss") (R "missingMod")
                                  [ .ops (stStoreSP S_ERR (R "c1") 620) ] (R "c0") [] (R "modNe") ] (R "miss")
                          ] (R "r_np_f")
                      ] (R "r_eqd")
                  ] (R "r_goal")
              ] (R "r_lti")
          ] (R "r_cn")
      ]
  }

/-- `@tlean_surf_parse_tactic_ext(%st, %exp, %depth, %v0) -> i64` -/
def lowerSurfParseTacticExt : MLIRFunc :=
  let hObtain := surfHashBytes [111, 98, 116, 97, 105, 110]
  let hRcases := surfHashBytes [114, 99, 97, 115, 101, 115]
  let hUnfold := surfHashBytes [117, 110, 102, 111, 108, 100]
  let hShow := surfHashBytes [115, 104, 111, 119]
  let hByCases := surfHashBytes [98, 121, 95, 99, 97, 115, 101, 115]
  let hByContra := surfHashBytes [98, 121, 95, 99, 111, 110, 116, 114, 97]
  let hPushNeg := surfHashBytes [112, 117, 115, 104, 95, 110, 101, 103]
  let hSubst := surfHashBytes [115, 117, 98, 115, 116]
  let hCongr := surfHashBytes [99, 111, 110, 103, 114]
  let hSpec := surfHashBytes [115, 112, 101, 99, 105, 97, 108, 105, 122, 101]
  let hClear := surfHashBytes [99, 108, 101, 97, 114]
  let hExfalso := surfHashBytes [101, 120, 102, 97, 108, 115, 111]
  let hNormNum := surfHashBytes [110, 111, 114, 109, 95, 110, 117, 109]
  let hOmega := surfHashBytes [111, 109, 101, 103, 97]
  let hLinarith := surfHashBytes [108, 105, 110, 97, 114, 105, 116, 104]
  let hRing := surfHashBytes [114, 105, 110, 103]
  { name := "tlean_surf_parse_tactic_ext"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64), (R "v0", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
          , .constI64 (R "c4") 4, .constI64 (R "c5") 5
          , .constI64 (R "h_obt") hObtain, .constI64 (R "h_rcs") hRcases
          , .constI64 (R "h_unf") hUnfold, .constI64 (R "h_shw") hShow
          , .constI64 (R "h_bc") hByCases, .constI64 (R "h_bcn") hByContra
          , .constI64 (R "h_pn") hPushNeg, .constI64 (R "h_sub") hSubst
          , .constI64 (R "h_cng") hCongr, .constI64 (R "h_spc") hSpec
          , .constI64 (R "h_clr") hClear, .constI64 (R "h_exf") hExfalso
          , .constI64 (R "h_nn") hNormNum, .constI64 (R "h_omg") hOmega
          , .constI64 (R "h_lin") hLinarith, .constI64 (R "h_rng") hRing
          , .cmpi64 (R "is_obt") .eq (R "v0") (R "h_obt")
          , .cmpi64 (R "is_rcs") .eq (R "v0") (R "h_rcs")
          , .cmpi64 (R "is_unf") .eq (R "v0") (R "h_unf")
          , .cmpi64 (R "is_shw") .eq (R "v0") (R "h_shw")
          , .cmpi64 (R "is_bc") .eq (R "v0") (R "h_bc")
          , .cmpi64 (R "is_bcn") .eq (R "v0") (R "h_bcn")
          , .cmpi64 (R "is_pn") .eq (R "v0") (R "h_pn")
          , .cmpi64 (R "is_sub") .eq (R "v0") (R "h_sub")
          , .cmpi64 (R "is_cng") .eq (R "v0") (R "h_cng")
          , .cmpi64 (R "is_spc") .eq (R "v0") (R "h_spc")
          , .cmpi64 (R "is_clr") .eq (R "v0") (R "h_clr")
          , .cmpi64 (R "is_exf") .eq (R "v0") (R "h_exf")
          , .cmpi64 (R "is_nn") .eq (R "v0") (R "h_nn")
          , .cmpi64 (R "is_omg") .eq (R "v0") (R "h_omg")
          , .cmpi64 (R "is_lin") .eq (R "v0") (R "h_lin")
          , .cmpi64 (R "is_rng") .eq (R "v0") (R "h_rng")
          , .ori1 (R "is_obtr") (R "is_obt") (R "is_rcs")
          , .ori1 (R "is_bcc") (R "is_bc") (R "is_bcn")
          , .ori1 (R "d1") (R "is_nn") (R "is_omg")
          , .ori1 (R "d2") (R "is_lin") (R "is_rng")
          , .ori1 (R "is_dec") (R "d1") (R "d2")
          ]
      , .ifI64 (R "res") (R "is_obtr")
          [ .ops
              [ .selectI64 (R "om") (R "is_rcs") (R "c1") (R "c0")
              , .callI64 (R "ro") "tlean_surf_tac_obtain" [R "st", R "exp", R "depth", R "om"]
              ]
          ] (R "ro")
          [ .ifI64 (R "r1") (R "is_unf")
              [ .ops [ .callI64 (R "ru") "tlean_surf_tac_unfold" [R "st", R "exp", R "depth"] ] ] (R "ru")
              [ .ifI64 (R "r2") (R "is_bcc")
                  [ .ops
                      [ .selectI64 (R "bm") (R "is_bcn") (R "c1") (R "c0")
                      , .callI64 (R "rbc") "tlean_surf_tac_by_cases" [R "st", R "exp", R "depth", R "bm"]
                      ]
                  ] (R "rbc")
                  [ .ifI64 (R "r3") (R "is_pn")
                      [ .ops [ .callI64 (R "rpn") "tlean_surf_tac_push_neg" [R "st", R "exp", R "depth"] ] ] (R "rpn")
                      [ .ifI64 (R "r4") (R "is_dec")
                          [ .ops [ .callI64 (R "rdc") "tlean_surf_tac_decision" [R "st", R "exp", R "depth"] ] ] (R "rdc")
                          [ .ops
                              [ .ori1 (R "cs1") (R "is_sub") (R "is_cng")
                              , .ori1 (R "cs2") (R "is_spc") (R "is_clr")
                              , .ori1 (R "cs3") (R "is_shw") (R "is_exf")
                              , .ori1 (R "cs12") (R "cs1") (R "cs2")
                              , .ori1 (R "is_cs") (R "cs12") (R "cs3")
                              ]
                          , .ifI64 (R "r5") (R "is_cs")
                              [ .ops
                                  [ .selectI64 (R "op1") (R "is_cng") (R "c1") (R "c0")
                                  , .selectI64 (R "op2") (R "is_spc") (R "c2") (R "op1")
                                  , .selectI64 (R "op3") (R "is_clr") (R "c3") (R "op2")
                                  , .selectI64 (R "op4") (R "is_shw") (R "c4") (R "op3")
                                  , .selectI64 (R "op5") (R "is_exf") (R "c5") (R "op4")
                                  , .callI64 (R "rcs") "tlean_surf_tac_congr_subst" [R "st", R "exp", R "depth", R "op5"]
                                  ]
                              ] (R "rcs")
                              [ .ops (stStoreSP S_ERR (R "c1") 10) ] (R "c0")
                          ] (R "r5")
                      ] (R "r4")
                  ] (R "r3")
              ] (R "r2")
          ] (R "r1")
      ]
  }

/-- `@tlean_surf_parse_tactic(%st, %exp, %depth) -> i64` -/
def lowerSurfParseTactic : MLIRFunc :=
  let hRfl := surfHashBytes [114, 102, 108]
  let hAsm := surfHashBytes [97, 115, 115, 117, 109, 112, 116, 105, 111, 110]
  let hExact := surfHashBytes [101, 120, 97, 99, 116]
  let hIntro := surfHashBytes [105, 110, 116, 114, 111]
  let hApply := surfHashBytes [97, 112, 112, 108, 121]
  let hHave := surfHashBytes [104, 97, 118, 101]
  let hCtor := surfHashBytes [99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114]
  let hLeft := surfHashBytes [108, 101, 102, 116]
  let hRight := surfHashBytes [114, 105, 103, 104, 116]
  let hUse := surfHashBytes [117, 115, 101]
  let hRefine := surfHashBytes [114, 101, 102, 105, 110, 101]
  let hTrivial := surfHashBytes [116, 114, 105, 118, 105, 97, 108]
  let hContra := surfHashBytes [99, 111, 110, 116, 114, 97, 100, 105, 99, 116, 105, 111, 110]
  let hCases := surfHashBytes [99, 97, 115, 101, 115]
  let hRw := surfHashBytes [114, 119]
  let hSimp := surfHashBytes [115, 105, 109, 112]
  let hExt := surfHashBytes [101, 120, 116]
  { name := "tlean_surf_parse_tactic"
  , params := [(R "st", .ptr), (R "exp", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c2") 2, .constI64 (R "c3") 3
          , .constI64 (R "c4") 4, .constI64 (R "c5") 5, .constI64 (R "c6") 6
          , .constI64 (R "c18") 18, .constI64 (R "c37") 37, .constI64 (R "c38") 38, .constI64 (R "c61") 61
          , .constI64 (R "c64") 64, .constI64 (R "f32") 32, .constI64 (R "f128") 128
          , .callI64 (R "skp") "tlean_surf_skip_tac_sep" [R "st"]
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .callI64 (R "v0") "tlean_surf_peek_val_at" [R "st", R "c0"]
          , .cmpi64 (R "is_id") .eq (R "k0") (R "c1")
          , .cmpi64 (R "is_let") .eq (R "k0") (R "c18")
          , .cmpi64 (R "is_exs") .eq (R "k0") (R "c61")
          , .ori1 (R "is_kw") (R "is_let") (R "is_exs")
          , .ori1 (R "k_ok") (R "is_id") (R "is_kw")
          , .andi1 (R "go_ok") (R "dok") (R "k_ok")
          ]
      , .ifI64 (R "res") (R "go_ok")
          [ .ops
              [ .callI64 (R "bm0") "tlean_surf_bump" [R "st"]
              , .cmpi64 (R "has_exp") .ugt (R "exp") (R "c0")
              ]
          -- A. let x [: T] := v; body
          , .ifI64 (R "ra") (R "is_let")
              [ .ifI64 (R "r_let") (R "has_exp")
                  [ .ops
                      [ .callI64 (R "lnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                      , .callI64 (R "ex_lnm") "tlean_surf_expect" [R "st", R "c1"]
                      , .cmpi64 (R "lnm_ok") .eq (R "ex_lnm") (R "c1")
                      , .callI64 (R "ksep") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                      , .cmpi64 (R "has_ty") .eq (R "ksep") (R "c37")
                      , .cmpi64 (R "no_ty") .eq (R "ksep") (R "c38")
                      , .ori1 (R "sep_ok") (R "has_ty") (R "no_ty")
                      , .andi1 (R "let_ok") (R "lnm_ok") (R "sep_ok")
                      ]
                  , .ifI64 (R "l_res") (R "let_ok")
                      [ .ops [ .callI64 (R "bms") "tlean_surf_bump" [R "st"] ]
                      , .ifI64 (R "let_e") (R "has_ty")
                          [ .ops
                              ([ .callI64 (R "lty_p") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                               , .callI64 (R "ex_ce") "tlean_surf_expect" [R "st", R "c38"]
                               , .callI64 (R "lv_p") "tlean_surf_parse_expr" [R "st", R "lty_p", R "d1"]
                               ] ++
                               stLoadSP (R "snl_lp") S_NLOC 10 ++
                               [ .callI64 (R "pl_lp") "tlean_surf_push_loc" [R "st", R "lnm", R "lty_p"]
                               , .callI64 (R "exp_lp") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                               , .callI64 (R "kb_lp") "tlean_surf_parse_tactic" [R "st", R "exp_lp", R "d1"]
                               , .callI64 (R "ppl_lp") "tlean_surf_pop_locs" [R "st", R "snl_lp"]
                               , .callI64 (R "let_ep") "tlean_k_alloc_e" [R "st", R "c6", R "lty_p", R "lv_p", R "kb_lp"]
                               ])
                          ] (R "let_ep")
                          [ .ops
                              ([ .callI64 (R "lv_i") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                               , .callI64 (R "lty_i") "tlean_k_infer_type" [R "st", R "lv_i", R "f32"]
                               ] ++
                               stLoadSP (R "snl_li") S_NLOC 15 ++
                               [ .callI64 (R "pl_li") "tlean_surf_push_loc" [R "st", R "lnm", R "lty_i"]
                               , .callI64 (R "exp_li") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                               , .callI64 (R "kb_li") "tlean_surf_parse_tactic" [R "st", R "exp_li", R "d1"]
                               , .callI64 (R "ppl_li") "tlean_surf_pop_locs" [R "st", R "snl_li"]
                               , .callI64 (R "let_ei") "tlean_k_alloc_e" [R "st", R "c6", R "lty_i", R "lv_i", R "kb_li"]
                               ])
                          ] (R "let_ei")
                      ] (R "let_e")
                      [ .ops (stStoreSP S_ERR (R "c1") 20) ] (R "c0")
                  ] (R "l_res")
                  [ .ops (stStoreSP S_ERR (R "c1") 25) ] (R "c0")
              ] (R "r_let")
              -- B. exists w [; tac] / use w [; tac]
              [ .ops
                  [ .constI64 (R "h_use") hUse
                  , .cmpi64 (R "is_use0") .eq (R "v0") (R "h_use")
                  , .ori1 (R "is_use") (R "is_exs") (R "is_use0")
                  ]
              , .ifI64 (R "rb") (R "is_use")
                  [ .ifI64 (R "r_use") (R "has_exp")
                      [ .ops
                          ([ .callI64 (R "wex") "tlean_k_whnf" [R "st", R "exp", R "f128"]
                           , .constI64 (R "cexs") SCID_EXISTS
                           , .constI64 (R "cexi") SCID_EXISTS_INTRO
                           ] ++
                           stLoadSPArr (R "ef1") OFF_E_A (R "wex") 30 ++
                           stLoadSPArr (R "p_ex") OFF_E_B (R "wex") 40 ++
                           stLoadSPArr (R "hd") OFF_E_A (R "ef1") 50 ++
                           stLoadSPArr (R "al_ex") OFF_E_B (R "ef1") 60 ++
                           stLoadSPArr (R "hdtg") OFF_E_TAG (R "hd") 70 ++
                           stLoadSPArr (R "hdcid") OFF_E_A (R "hd") 80 ++
                           stLoadSPArr (R "ulv") OFF_E_B (R "hd") 90 ++
                           [ .cmpi64 (R "hd2") .eq (R "hdtg") (R "c2")
                           , .cmpi64 (R "hde") .eq (R "hdcid") (R "cexs")
                           , .andi1 (R "ex_ok") (R "hd2") (R "hde")
                           ])
                      , .ifI64 (R "u_res") (R "ex_ok")
                          [ .ops
                              [ .callI64 (R "kw") "tlean_surf_parse_expr" [R "st", R "al_ex", R "d1"]
                              , .callI64 (R "subg") "tlean_k_alloc_e" [R "st", R "c3", R "p_ex", R "kw", R "c0"]
                              , .callI64 (R "ht") "tlean_surf_is_tac_start" [R "st"]
                              , .cmpi64 (R "ht1") .eq (R "ht") (R "c1")
                              ]
                          , .ifI64 (R "ks_u") (R "ht1")
                              [ .ops [ .callI64 (R "pt") "tlean_surf_parse_tactic" [R "st", R "subg", R "d1"] ] ] (R "pt")
                              [ .ops
                                  [ .callI64 (R "tr") "tlean_surf_tac_trivial" [R "st", R "subg"]
                                  , .cmpi64 (R "tr_z") .eq (R "tr") (R "c0")
                                  ]
                              , .ifI64 (R "tr_e") (R "tr_z")
                                  [ .ops (stStoreSP S_ERR (R "c1") 100) ] (R "c0")
                                  [] (R "tr")
                              ] (R "tr_e")
                          , .ops
                              [ .callI64 (R "eic") "tlean_k_alloc_e" [R "st", R "c2", R "cexi", R "ulv", R "c0"]
                              , .callI64 (R "ei1") "tlean_k_alloc_e" [R "st", R "c3", R "eic", R "al_ex", R "c0"]
                              , .callI64 (R "ei2") "tlean_k_alloc_e" [R "st", R "c3", R "ei1", R "p_ex", R "c0"]
                              , .callI64 (R "ei3") "tlean_k_alloc_e" [R "st", R "c3", R "ei2", R "kw", R "c0"]
                              , .callI64 (R "ei4") "tlean_k_alloc_e" [R "st", R "c3", R "ei3", R "ks_u", R "c0"]
                              ]
                          ] (R "ei4")
                          [ .ops (stStoreSP S_ERR (R "c1") 110) ] (R "c0")
                      ] (R "u_res")
                      [ .ops (stStoreSP S_ERR (R "c1") 115) ] (R "c0")
                  ] (R "r_use")
                  -- C. Identifier-headed tactics
                  [ .ops
                      [ .constI64 (R "h_rfl") hRfl, .constI64 (R "h_asm") hAsm, .constI64 (R "h_ex") hExact
                      , .constI64 (R "h_in") hIntro, .constI64 (R "h_ap") hApply, .constI64 (R "h_hv") hHave
                      , .constI64 (R "h_ct") hCtor, .constI64 (R "h_lf") hLeft, .constI64 (R "h_rt") hRight
                      , .constI64 (R "h_rf") hRefine, .constI64 (R "h_tr") hTrivial, .constI64 (R "h_cn") hContra
                      , .constI64 (R "h_cs") hCases, .constI64 (R "h_rw") hRw, .constI64 (R "h_sp") hSimp
                      , .constI64 (R "h_xt") hExt
                      , .cmpi64 (R "is_rfl") .eq (R "v0") (R "h_rfl")
                      , .cmpi64 (R "is_asm") .eq (R "v0") (R "h_asm")
                      , .cmpi64 (R "is_ex") .eq (R "v0") (R "h_ex")
                      , .cmpi64 (R "is_in") .eq (R "v0") (R "h_in")
                      , .cmpi64 (R "is_ap") .eq (R "v0") (R "h_ap")
                      , .cmpi64 (R "is_hv") .eq (R "v0") (R "h_hv")
                      , .cmpi64 (R "is_ct") .eq (R "v0") (R "h_ct")
                      , .cmpi64 (R "is_lf") .eq (R "v0") (R "h_lf")
                      , .cmpi64 (R "is_rt") .eq (R "v0") (R "h_rt")
                      , .cmpi64 (R "is_rf") .eq (R "v0") (R "h_rf")
                      , .cmpi64 (R "is_tr") .eq (R "v0") (R "h_tr")
                      , .cmpi64 (R "is_cn") .eq (R "v0") (R "h_cn")
                      , .cmpi64 (R "is_cs") .eq (R "v0") (R "h_cs")
                      , .cmpi64 (R "is_rw") .eq (R "v0") (R "h_rw")
                      , .cmpi64 (R "is_sp") .eq (R "v0") (R "h_sp")
                      , .cmpi64 (R "is_xt") .eq (R "v0") (R "h_xt")
                      ]
                  -- 1. rfl
                  , .ifI64 (R "r1") (R "is_rfl")
                      [ .ifI64 (R "r_rfl") (R "has_exp")
                          [ .ops
                              ([ .callI64 (R "wexp") "tlean_k_whnf" [R "st", R "exp", R "f32"] ] ++
                               stLoadSPArr (R "ef1") OFF_E_A (R "wexp") 120 ++
                               stLoadSPArr (R "ef2") OFF_E_A (R "ef1") 130 ++
                               stLoadSPArr (R "eq_a") OFF_E_B (R "ef1") 140 ++
                               stLoadSPArr (R "eq_hd") OFF_E_A (R "ef2") 150 ++
                               stLoadSPArr (R "eq_al") OFF_E_B (R "ef2") 160 ++
                               stLoadSPArr (R "eh_tg") OFF_E_TAG (R "eq_hd") 170 ++
                               stLoadSPArr (R "eh_cid") OFF_E_A (R "eq_hd") 180 ++
                               stLoadSPArr (R "eq_lvs") OFF_E_B (R "eq_hd") 190 ++
                               [ .constI64 (R "ceq") SCID_EQ, .constI64 (R "crfl") SCID_RFL
                               , .cmpi64 (R "htg2") .eq (R "eh_tg") (R "c2")
                               , .cmpi64 (R "hceq") .eq (R "eh_cid") (R "ceq")
                               , .andi1 (R "eq_ok") (R "htg2") (R "hceq")
                               ])
                          , .ifI64 (R "rfl_v") (R "eq_ok")
                              [ .ops
                                  [ .callI64 (R "rcst") "tlean_k_alloc_e" [R "st", R "c2", R "crfl", R "eq_lvs", R "c0"]
                                  , .callI64 (R "ra1") "tlean_k_alloc_e" [R "st", R "c3", R "rcst", R "eq_al", R "c0"]
                                  , .callI64 (R "ra2") "tlean_k_alloc_e" [R "st", R "c3", R "ra1", R "eq_a", R "c0"]
                                  ]
                              ] (R "ra2")
                              [ .ops (stStoreSP S_ERR (R "c1") 200) ] (R "c0")
                          ] (R "rfl_v")
                          [ .ops (stStoreSP S_ERR (R "c1") 205) ] (R "c0")
                      ] (R "r_rfl")
                      -- 2. assumption
                      [ .ifI64 (R "r2") (R "is_asm")
                          [ .ifI64 (R "r_asm") (R "has_exp")
                              [ .ops
                                  [ .callI64 (R "fa") "tlean_surf_find_assumption" [R "st", R "exp"]
                                  , .cmpi64 (R "fa_ok") .ugt (R "fa") (R "c0")
                                  ]
                              , .ifI64 (R "asm_v") (R "fa_ok")
                                  [] (R "fa")
                                  [ .ops (stStoreSP S_ERR (R "c1") 210) ] (R "c0")
                              ] (R "asm_v")
                              [ .ops (stStoreSP S_ERR (R "c1") 215) ] (R "c0")
                          ] (R "r_asm")
                          -- 3. exact
                          [ .ifI64 (R "r3") (R "is_ex")
                              [ .ops [ .callI64 (R "exv") "tlean_surf_parse_expr" [R "st", R "exp", R "d1"] ] ] (R "exv")
                              -- 4. intro x1 x2 ...
                              [ .ifI64 (R "r4") (R "is_in")
                                  [ .ifI64 (R "r_in") (R "has_exp")
                                      [ .ops [ .callI64 (R "inv") "tlean_surf_tac_intro_loop" [R "st", R "exp", R "d1"] ] ] (R "inv")
                                      [ .ops (stStoreSP S_ERR (R "c1") 220) ] (R "c0")
                                  ] (R "r_in")
                                  -- 5. apply
                                  [ .ifI64 (R "r5") (R "is_ap")
                                      [ .ifI64 (R "r_ap") (R "has_exp")
                                          [ .ops
                                              [ .callI64 (R "kf") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                                              , .callI64 (R "fty") "tlean_k_infer_type" [R "st", R "kf", R "f32"]
                                              , .callI64 (R "deq_f") "tlean_k_is_def_eq" [R "st", R "fty", R "exp", R "f32"]
                                              , .cmpi64 (R "hit_f") .eq (R "deq_f") (R "c1")
                                              ]
                                          , .ifI64 (R "ap_v") (R "hit_f")
                                              [] (R "kf")
                                              [ .ops
                                                  ([ .callI64 (R "wfty") "tlean_k_whnf" [R "st", R "fty", R "f32"] ] ++
                                                   stLoadSPArr (R "ftg") OFF_E_TAG (R "wfty") 230 ++
                                                   stLoadSPArr (R "fdom") OFF_E_A (R "wfty") 240 ++
                                                   [ .cmpi64 (R "f_pi") .eq (R "ftg") (R "c5") ])
                                              , .ifI64 (R "ap_sub") (R "f_pi")
                                                  [ .ops
                                                      [ .callI64 (R "ksub") "tlean_surf_parse_tactic" [R "st", R "fdom", R "d1"]
                                                      , .callI64 (R "kap") "tlean_k_alloc_e" [R "st", R "c3", R "kf", R "ksub", R "c0"]
                                                      ]
                                                  ] (R "kap")
                                                  [ .ops (stStoreSP S_ERR (R "c1") 250) ] (R "c0")
                                              ] (R "ap_sub")
                                          ] (R "ap_v")
                                          [ .ops (stStoreSP S_ERR (R "c1") 255) ] (R "c0")
                                      ] (R "r_ap")
                                      -- 6. have h : T := v; body
                                      [ .ifI64 (R "r6") (R "is_hv")
                                          [ .ifI64 (R "r_hv") (R "has_exp")
                                              [ .ops
                                                  [ .callI64 (R "hnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                                  , .callI64 (R "ex_hn") "tlean_surf_expect" [R "st", R "c1"]
                                                  , .callI64 (R "ex_co") "tlean_surf_expect" [R "st", R "c37"]
                                                  , .cmpi64 (R "hn_ok") .eq (R "ex_hn") (R "c1")
                                                  , .cmpi64 (R "co_ok") .eq (R "ex_co") (R "c1")
                                                  , .andi1 (R "hv_ok") (R "hn_ok") (R "co_ok")
                                                  ]
                                              , .ifI64 (R "hv_v") (R "hv_ok")
                                                  [ .ops
                                                      ([ .callI64 (R "hty") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                                       , .callI64 (R "ex_ceh") "tlean_surf_expect" [R "st", R "c38"]
                                                       , .callI64 (R "hval") "tlean_surf_parse_expr" [R "st", R "hty", R "d1"]
                                                       ] ++
                                                       stLoadSP (R "snl_h") S_NLOC 260 ++
                                                       [ .callI64 (R "pl_h") "tlean_surf_push_loc" [R "st", R "hnm", R "hty"]
                                                       , .callI64 (R "exp_h") "tlean_k_e_lift" [R "st", R "exp", R "c0", R "c1", R "f32"]
                                                       , .callI64 (R "kb_h") "tlean_surf_parse_tactic" [R "st", R "exp_h", R "d1"]
                                                       , .callI64 (R "ppl_h") "tlean_surf_pop_locs" [R "st", R "snl_h"]
                                                       , .callI64 (R "lam_h") "tlean_k_alloc_e" [R "st", R "c4", R "hty", R "kb_h", R "c0"]
                                                       , .callI64 (R "app_h") "tlean_k_alloc_e" [R "st", R "c3", R "lam_h", R "hval", R "c0"]
                                                       ])
                                                  ] (R "app_h")
                                                  [ .ops (stStoreSP S_ERR (R "c1") 270) ] (R "c0")
                                              ] (R "hv_v")
                                              [ .ops (stStoreSP S_ERR (R "c1") 275) ] (R "c0")
                                          ] (R "r_hv")
                                          -- 7. constructor
                                          [ .ifI64 (R "r7") (R "is_ct")
                                              [ .ifI64 (R "r_ct") (R "has_exp")
                                                  [ .ops
                                                      ([ .callI64 (R "wct") "tlean_k_whnf" [R "st", R "exp", R "f128"]
                                                       , .constI64 (R "ctrue") SCID_TRUE, .constI64 (R "cti") SCID_TRUE_INTRO
                                                       , .constI64 (R "cand") SCID_AND, .constI64 (R "candi") SCID_AND_INTRO
                                                       , .constI64 (R "cprod") SCID_PROD, .constI64 (R "cprodm") SCID_PROD_MK
                                                       , .constI64 (R "cexs") SCID_EXISTS, .constI64 (R "cexsi") SCID_EXISTS_INTRO
                                                       ] ++
                                                       stLoadSPArr (R "ctg") OFF_E_TAG (R "wct") 280 ++
                                                       stLoadSPArr (R "ca") OFF_E_A (R "wct") 290 ++
                                                       stLoadSPArr (R "cb") OFF_E_B (R "wct") 300 ++
                                                       [ .cmpi64 (R "ct_c") .eq (R "ctg") (R "c2")
                                                       , .cmpi64 (R "ct_tr") .eq (R "ca") (R "ctrue")
                                                       , .andi1 (R "hit_tr") (R "ct_c") (R "ct_tr")
                                                       , .cmpi64 (R "ct_ap") .eq (R "ctg") (R "c3")
                                                       ])
                                                  , .ifI64 (R "ct_res") (R "hit_tr")
                                                      [ .ops [ .callI64 (R "ti") "tlean_k_alloc_e" [R "st", R "c2", R "cti", R "c0", R "c0"] ] ] (R "ti")
                                                      [ .ifI64 (R "ct_a") (R "ct_ap")
                                                          [ .ops
                                                              (stLoadSPArr (R "hd") OFF_E_A (R "ca") 310 ++
                                                               stLoadSPArr (R "aa") OFF_E_B (R "ca") 320 ++
                                                               stLoadSPArr (R "htg") OFF_E_TAG (R "hd") 330 ++
                                                               stLoadSPArr (R "hcid") OFF_E_A (R "hd") 340 ++
                                                               stLoadSPArr (R "hlv") OFF_E_B (R "hd") 350 ++
                                                               [ .cmpi64 (R "h2") .eq (R "htg") (R "c2")
                                                               , .cmpi64 (R "is_and") .eq (R "hcid") (R "cand")
                                                               , .cmpi64 (R "is_prd") .eq (R "hcid") (R "cprod")
                                                               , .cmpi64 (R "is_ex_c") .eq (R "hcid") (R "cexs")
                                                               , .andi1 (R "ha") (R "h2") (R "is_and")
                                                               , .andi1 (R "hp") (R "h2") (R "is_prd")
                                                               , .andi1 (R "he") (R "h2") (R "is_ex_c")
                                                               ])
                                                          , .ifI64 (R "ct_2") (R "ha")
                                                              [ .ops
                                                                  [ .callI64 (R "ka") "tlean_surf_parse_tactic" [R "st", R "aa", R "d1"]
                                                                  , .callI64 (R "kb") "tlean_surf_parse_tactic" [R "st", R "cb", R "d1"]
                                                                  , .callI64 (R "ac") "tlean_k_alloc_e" [R "st", R "c2", R "candi", R "c0", R "c0"]
                                                                  , .callI64 (R "a1") "tlean_k_alloc_e" [R "st", R "c3", R "ac", R "aa", R "c0"]
                                                                  , .callI64 (R "a2") "tlean_k_alloc_e" [R "st", R "c3", R "a1", R "cb", R "c0"]
                                                                  , .callI64 (R "a3") "tlean_k_alloc_e" [R "st", R "c3", R "a2", R "ka", R "c0"]
                                                                  , .callI64 (R "a4") "tlean_k_alloc_e" [R "st", R "c3", R "a3", R "kb", R "c0"]
                                                                  ]
                                                              ] (R "a4")
                                                              [ .ifI64 (R "ct_3") (R "hp")
                                                                  [ .ops
                                                                      [ .callI64 (R "kap") "tlean_surf_parse_tactic" [R "st", R "aa", R "d1"]
                                                                      , .callI64 (R "kbp") "tlean_surf_parse_tactic" [R "st", R "cb", R "d1"]
                                                                      , .callI64 (R "pc") "tlean_k_alloc_e" [R "st", R "c2", R "cprodm", R "hlv", R "c0"]
                                                                      , .callI64 (R "p1") "tlean_k_alloc_e" [R "st", R "c3", R "pc", R "aa", R "c0"]
                                                                      , .callI64 (R "p2") "tlean_k_alloc_e" [R "st", R "c3", R "p1", R "cb", R "c0"]
                                                                      , .callI64 (R "p3") "tlean_k_alloc_e" [R "st", R "c3", R "p2", R "kap", R "c0"]
                                                                      , .callI64 (R "p4") "tlean_k_alloc_e" [R "st", R "c3", R "p3", R "kbp", R "c0"]
                                                                      ]
                                                                  ] (R "p4")
                                                                  [ .ifI64 (R "ct_4") (R "he")
                                                                      [ .ops
                                                                          [ .callI64 (R "kwe") "tlean_surf_parse_tactic" [R "st", R "aa", R "d1"]
                                                                          , .callI64 (R "sube") "tlean_k_alloc_e" [R "st", R "c3", R "cb", R "kwe", R "c0"]
                                                                          , .callI64 (R "kse") "tlean_surf_parse_tactic" [R "st", R "sube", R "d1"]
                                                                          , .callI64 (R "ec") "tlean_k_alloc_e" [R "st", R "c2", R "cexsi", R "hlv", R "c0"]
                                                                          , .callI64 (R "e1") "tlean_k_alloc_e" [R "st", R "c3", R "ec", R "aa", R "c0"]
                                                                          , .callI64 (R "e2") "tlean_k_alloc_e" [R "st", R "c3", R "e1", R "cb", R "c0"]
                                                                          , .callI64 (R "e3") "tlean_k_alloc_e" [R "st", R "c3", R "e2", R "kwe", R "c0"]
                                                                          , .callI64 (R "e4") "tlean_k_alloc_e" [R "st", R "c3", R "e3", R "kse", R "c0"]
                                                                          ]
                                                                      ] (R "e4")
                                                                      [ .ops (stStoreSP S_ERR (R "c1") 360) ] (R "c0")
                                                                  ] (R "ct_4")
                                                              ] (R "ct_3")
                                                          ] (R "ct_2")
                                                          [ .ops (stStoreSP S_ERR (R "c1") 362) ] (R "c0")
                                                      ] (R "ct_a")
                                                  ] (R "ct_res")
                                                  [ .ops (stStoreSP S_ERR (R "c1") 370) ] (R "c0")
                                              ] (R "r_ct")
                                              -- 8 & 9. left / right
                                              [ .ops [ .ori1 (R "is_lr") (R "is_lf") (R "is_rt") ]
                                              , .ifI64 (R "r89") (R "is_lr")
                                                  [ .ifI64 (R "r_lr") (R "has_exp")
                                                      [ .ops
                                                          ([ .callI64 (R "wor") "tlean_k_whnf" [R "st", R "exp", R "f128"]
                                                           , .constI64 (R "cor") SCID_OR
                                                           , .constI64 (R "corl") SCID_OR_INL
                                                           , .constI64 (R "corr") SCID_OR_INR
                                                           ] ++
                                                           stLoadSPArr (R "ef1") OFF_E_A (R "wor") 380 ++
                                                           stLoadSPArr (R "ob") OFF_E_B (R "wor") 390 ++
                                                           stLoadSPArr (R "hd") OFF_E_A (R "ef1") 400 ++
                                                           stLoadSPArr (R "oa") OFF_E_B (R "ef1") 410 ++
                                                           stLoadSPArr (R "htg") OFF_E_TAG (R "hd") 420 ++
                                                           stLoadSPArr (R "hcid") OFF_E_A (R "hd") 430 ++
                                                           [ .cmpi64 (R "h2") .eq (R "htg") (R "c2")
                                                           , .cmpi64 (R "hor") .eq (R "hcid") (R "cor")
                                                           , .andi1 (R "or_ok") (R "h2") (R "hor")
                                                           ])
                                                      , .ifI64 (R "lr_v") (R "or_ok")
                                                          [ .ops
                                                              [ .selectI64 (R "subg") (R "is_lf") (R "oa") (R "ob")
                                                              , .selectI64 (R "ocid") (R "is_lf") (R "corl") (R "corr")
                                                              , .callI64 (R "ksub") "tlean_surf_parse_tactic" [R "st", R "subg", R "d1"]
                                                              , .callI64 (R "oc") "tlean_k_alloc_e" [R "st", R "c2", R "ocid", R "c0", R "c0"]
                                                              , .callI64 (R "o1") "tlean_k_alloc_e" [R "st", R "c3", R "oc", R "oa", R "c0"]
                                                              , .callI64 (R "o2") "tlean_k_alloc_e" [R "st", R "c3", R "o1", R "ob", R "c0"]
                                                              , .callI64 (R "o3") "tlean_k_alloc_e" [R "st", R "c3", R "o2", R "ksub", R "c0"]
                                                              ]
                                                          ] (R "o3")
                                                          [ .ops (stStoreSP S_ERR (R "c1") 440) ] (R "c0")
                                                      ] (R "lr_v")
                                                      [ .ops (stStoreSP S_ERR (R "c1") 445) ] (R "c0")
                                                  ] (R "r_lr")
                                                  -- 10. refine <e> [subtacs...]
                                                  [ .ifI64 (R "r10") (R "is_rf")
                                                      [ .ops
                                                          (stLoadSP (R "smv") S_NMVAR 450 ++
                                                           [ .callI64 (R "ke") "tlean_surf_parse_expr" [R "st", R "exp", R "d1"]
                                                           , .callI64 (R "rs") "tlean_surf_tac_refine_subs" [R "st", R "smv", R "d1"]
                                                           , .cmpi64 (R "rs_ok") .eq (R "rs") (R "c1")
                                                           ])
                                                      , .ifI64 (R "rf_v") (R "rs_ok")
                                                          [] (R "ke")
                                                          [ .ops (stStoreSP S_ERR (R "c1") 460) ] (R "c0")
                                                      ] (R "rf_v")
                                                      -- 11. trivial
                                                      [ .ifI64 (R "r11") (R "is_tr")
                                                          [ .ifI64 (R "r_tr") (R "has_exp")
                                                              [ .ops
                                                                  [ .callI64 (R "tr") "tlean_surf_tac_trivial" [R "st", R "exp"]
                                                                  , .cmpi64 (R "tr_ok") .ugt (R "tr") (R "c0")
                                                                  ]
                                                              , .ifI64 (R "tr_v") (R "tr_ok")
                                                                  [] (R "tr")
                                                                  [ .ops (stStoreSP S_ERR (R "c1") 470) ] (R "c0")
                                                              ] (R "tr_v")
                                                              [ .ops (stStoreSP S_ERR (R "c1") 475) ] (R "c0")
                                                          ] (R "r_tr")
                                                          -- 12. contradiction
                                                          [ .ifI64 (R "r12") (R "is_cn")
                                                              [ .ifI64 (R "r_cn") (R "has_exp")
                                                                  [ .ops [ .callI64 (R "cnv") "tlean_surf_tac_contradiction" [R "st", R "exp"] ] ] (R "cnv")
                                                                  [ .ops (stStoreSP S_ERR (R "c1") 480) ] (R "c0")
                                                              ] (R "r_cn")
                                                              -- 13. cases
                                                              [ .ifI64 (R "r13") (R "is_cs")
                                                                  [ .ifI64 (R "r_cs") (R "has_exp")
                                                                      [ .ops [ .callI64 (R "csv") "tlean_surf_tac_cases" [R "st", R "exp", R "d1"] ] ] (R "csv")
                                                                      [ .ops (stStoreSP S_ERR (R "c1") 485) ] (R "c0")
                                                                  ] (R "r_cs")
                                                                  -- 14 & 15. rw / simp
                                                                  [ .ops [ .ori1 (R "is_rws") (R "is_rw") (R "is_sp") ]
                                                                  , .ifI64 (R "r14") (R "is_rws")
                                                                      [ .ifI64 (R "r_rw") (R "has_exp")
                                                                          [ .ops
                                                                              [ .selectI64 (R "simp_fl") (R "is_sp") (R "c1") (R "c0")
                                                                              , .callI64 (R "rwv") "tlean_surf_tac_rw" [R "st", R "exp", R "d1", R "simp_fl"]
                                                                              ]
                                                                          ] (R "rwv")
                                                                          [ .ops (stStoreSP S_ERR (R "c1") 490) ] (R "c0")
                                                                      ] (R "r_rw")
                                                                      -- 16. ext
                                                                      [ .ifI64 (R "r16") (R "is_xt")
                                                                          [ .ifI64 (R "r_xt") (R "has_exp")
                                                                              [ .ops [ .callI64 (R "xtv") "tlean_surf_tac_ext" [R "st", R "exp", R "d1"] ] ] (R "xtv")
                                                                              [ .ops (stStoreSP S_ERR (R "c1") 495) ] (R "c0")
                                                                          ] (R "r_xt")
                                                                          [ .ifI64 (R "rext") (R "has_exp")
                                                                              [ .ops [ .callI64 (R "pe") "tlean_surf_parse_tactic_ext" [R "st", R "exp", R "d1", R "v0"] ] ] (R "pe")
                                                                              [ .ops (stStoreSP S_ERR (R "c1") 500) ] (R "c0")
                                                                          ] (R "rext")
                                                                      ] (R "r16")
                                                                  ] (R "r14")
                                                              ] (R "r13")
                                                          ] (R "r12")
                                                      ] (R "r11")
                                                  ] (R "r10")
                                              ] (R "r89")
                                          ] (R "r7")
                                      ] (R "r6")
                                  ] (R "r5")
                              ] (R "r4")
                          ] (R "r3")
                      ] (R "r2")
                  ] (R "r1")
              ] (R "rb")
          ] (R "ra")
          [ .ops (stStoreSP S_ERR (R "c1") 510) ] (R "c0")
      ]
  }

/-- `@tlean_surf_check_inst(%st, %saved_nuniv, %saved_nloc) -> i64` -/
def lowerSurfCheckInst : MLIRFunc :=
  { name := "tlean_surf_check_inst"
  , params := [(R "st", .ptr), (R "saved_nuniv", .i64), (R "saved_nloc", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "c9") 9
           , .constI64 (R "c16") 16
           , .constI64 (R "c30") 30
           , .constI64 (R "c31") 31
           , .constI64 (R "c32") 32
           , .constI64 (R "f128") 128
           , .constI64 (R "f256_ci") 256
           , .constI64 (R "c33") 33
           , .constI64 (R "c34") 34
           , .constI64 (R "c35") 35
           , .constI64 (R "c36") 36
           , .constI64 (R "c37") 37
           , .constI64 (R "c38") 38
           , .constI64 (R "c46") 46
           , .constI64 (R "c64") 64
           , .constI64 (R "c2048") S_SYM_CAP
           , .constI64 (R "any_id") 9999999
           , .constI64 (R "f32") 32
           , .callI64 (R "bm_in") "tlean_surf_bump" [R "st"]
           , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
           , .callI64 (R "k1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
           , .callI64 (R "v0") "tlean_surf_peek_val_at" [R "st", R "c0"]
           , .cmpi64 (R "is_id0") .eq (R "k0") (R "c1")
           , .cmpi64 (R "is_co_n") .eq (R "k1") (R "c37")
           , .cmpi64 (R "is_br_n") .eq (R "k1") (R "c36")
           , .cmpi64 (R "is_lp_n") .eq (R "k1") (R "c32")
           , .cmpi64 (R "is_lc_n") .eq (R "k1") (R "c30")
           , .cmpi64 (R "is_lb_n") .eq (R "k1") (R "c34")
           , .cmpi64 (R "is_ae_n") .eq (R "k1") (R "c38")
           , .ori1 (R "hn1") (R "is_co_n") (R "is_br_n")
           , .ori1 (R "hn2") (R "is_lp_n") (R "is_lc_n")
           , .ori1 (R "hn3") (R "is_lb_n") (R "is_ae_n")
           , .ori1 (R "hn12") (R "hn1") (R "hn2")
           , .ori1 (R "hn_ok") (R "hn12") (R "hn3")
           , .andi1 (R "has_nm") (R "is_id0") (R "hn_ok")
           ] ++
           stLoadSP (R "icid") S_NEXT_CID 10 ++
           [ .addi64 (R "icid1") (R "icid") (R "c1") ] ++
           stStoreSP S_NEXT_CID (R "icid1") 20)
      , .ifI64 (R "inm") (R "has_nm")
          [ .ops [ .callI64 (R "bmnm") "tlean_surf_bump" [R "st"] ] ]
          (R "v0")
          []
          (R "c0")
      , .ops
          [ .callI64 (R "kbr") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "has_br") .eq (R "kbr") (R "c36")
          ]
      , .ifI64 (R "r_br") (R "has_br")
          [ .ops [ .callI64 (R "bmbr") "tlean_surf_bump" [R "st"] ]
          , .whileI64 "iu" [R "c0", R "c1"]
              [R "uc", R "go"]
              [ .cmpi64 (R "g1") .eq (R "go") (R "c1")
              , .cmpi64 (R "ult") .ult (R "uc") (R "c64")
              , .andi1 (R "dugo") (R "g1") (R "ult")
              ]
              (R "dugo")
              [R "buc", R "bgo"]
              ([ .callI64 (R "uh2") "tlean_surf_peek_val_at" [R "st", R "c0"]
               , .callI64 (R "exu") "tlean_surf_expect" [R "st", R "c1"]
               ] ++
               stLoadSP (R "nu2") S_NUNIV 30 ++
               stLoadSP (R "nuid2") S_NEXT_UID 40 ++
               stStoreSPArr OFF_S_UNIV_HASH (R "nu2") (R "uh2") 50 ++
               stStoreSPArr OFF_S_UNIV_UID (R "nu2") (R "nuid2") 60 ++
               stStoreSPArr OFF_S_TMP_U (R "buc") (R "nuid2") 70 ++
               [ .addi64 (R "nu21") (R "nu2") (R "c1")
               , .addi64 (R "nuid21") (R "nuid2") (R "c1")
               , .addi64 (R "buc1") (R "buc") (R "c1")
               ] ++
               stStoreSP S_NUNIV (R "nu21") 80 ++
               stStoreSP S_NEXT_UID (R "nuid21") 90 ++
               [ .callI64 (R "kcm") "tlean_surf_peek_kind_at" [R "st", R "c0"]
               , .cmpi64 (R "icm") .eq (R "kcm") (R "c46")
               ] ++
               stLoadSP (R "pcur") S_POS 100 ++
               [ .addi64 (R "pcur1") (R "pcur") (R "c1")
               , .selectI64 (R "pnxt") (R "icm") (R "pcur1") (R "pcur")
               ] ++
               stStoreSP S_POS (R "pnxt") 110 ++
               [ .selectI64 (R "ngo") (R "icm") (R "c1") (R "c0") ])
              [R "buc1", R "ngo"]
          , .ops [ .callI64 (R "exrb") "tlean_surf_expect" [R "st", R "c33"] ]
          ]
          (.proj "iu" 0)
          []
          (R "c0")
      , .ops [ .cmpi64 (R "use_ex") .ugt (R "r_br") (R "c0") ]
      , .ifI64 (R "upool") (R "use_ex")
          [ .whileI64 "eup" [R "r_br", R "c0"]
              [R "i", R "p"]
              [ .cmpi64 (R "ig0") .ugt (R "i") (R "c0") ]
              (R "ig0")
              [R "bi", R "bp"]
              ([ .subi64 (R "bi1") (R "bi") (R "c1") ] ++
               stLoadSPArr (R "uidv") OFF_S_TMP_U (R "bi1") 120 ++
               [ .callI64 (R "np") "tlean_k_pool_cons" [R "st", R "uidv", R "bp"] ])
              [R "bi1", R "np"]
          ]
          (.proj "eup" 1)
          [ .whileI64 "sup" [R "saved_nuniv", R "c0"]
              [R "i", R "p"]
              [ .cmpi64 (R "ig0") .ugt (R "i") (R "c0") ]
              (R "ig0")
              [R "bi", R "bp"]
              ([ .subi64 (R "bi1") (R "bi") (R "c1") ] ++
               stLoadSPArr (R "uidv") OFF_S_UNIV_UID (R "bi1") 130 ++
               [ .callI64 (R "np") "tlean_k_pool_cons" [R "st", R "uidv", R "bp"] ])
              [R "bi1", R "np"]
          ]
          (.proj "sup" 1)
      , .ops [ .selectI64 (R "num_u") (R "use_ex") (R "r_br") (R "saved_nuniv") ]
      -- Binder loop
      , .whileStmts "ib" [R "c0", R "c1"]
          [R "nb", R "go"]
          [ .cmpi64 (R "g1") .eq (R "go") (R "c1")
          , .cmpi64 (R "nlt") .ult (R "nb") (R "c64")
          , .andi1 (R "dgo") (R "g1") (R "nlt")
          ]
          (R "dgo")
          [R "bnb", R "bgo"]
          [ .ops
              [ .callI64 (R "isb") "tlean_surf_is_binder" [R "st"]
              , .cmpi64 (R "isb1") .eq (R "isb") (R "c1")
              ]
          , .ifI64 (R "rbg") (R "isb1")
              [ .ops
                  [ .callI64 (R "opk0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                  , .callI64 (R "pk1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                  , .callI64 (R "pk2") "tlean_surf_peek_kind_at" [R "st", R "c2"]
                  , .cmpi64 (R "is_lb") .eq (R "opk0") (R "c32")
                  , .cmpi64 (R "is_bk") .eq (R "opk0") (R "c34")
                  , .selectI64 (R "bi0") (R "is_lb") (R "c1") (R "c0")
                  , .selectI64 (R "bi_g") (R "is_bk") (R "c2") (R "bi0")
                  , .cmpi64 (R "k1_id") .eq (R "pk1") (R "c1")
                  , .cmpi64 (R "k2_co") .eq (R "pk2") (R "c37")
                  , .andi1 (R "named_bk") (R "k1_id") (R "k2_co")
                  , .selectI64 (R "n_nbk") (R "named_bk") (R "c0") (R "c1")
                  , .cmpi64 (R "anon_bk0") .eq (R "n_nbk") (R "c1")
                  , .andi1 (R "is_anon_bk") (R "is_bk") (R "anon_bk0")
                  , .callI64 (R "opk") "tlean_surf_bump" [R "st"]
                  ]
              , .ifI64 (R "r_abk") (R "is_anon_bk")
                  [ .ops
                      (stLoadSP (R "mv_ab_i") S_NMVAR 135 ++
                       [ .callI64 (R "abty") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                       , .callI64 (R "ri_ab_i") "tlean_surf_resolve_insts_from" [R "st", R "mv_ab_i", R "c0"]
                       , .callI64 (R "abtyz") "tlean_surf_zonk" [R "st", R "abty", R "f256_ci"]
                       , .callI64 (R "exrbk") "tlean_surf_expect" [R "st", R "c35"]
                       ] ++
                       stStoreSPArr OFF_S_BIND_BI (R "bnb") (R "c2") 140 ++
                       [ .callI64 (R "pab") "tlean_surf_push_loc" [R "st", R "c0", R "abtyz"]
                       , .addi64 (R "bnb1") (R "bnb") (R "c1")
                       ])
                  ]
                  (R "bnb1")
                  [ .whileI64 "ibn" [R "bnb"]
                      [R "ni"]
                      [ .callI64 (R "nk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                      , .cmpi64 (R "nid") .eq (R "nk") (R "c1")
                      , .cmpi64 (R "nlt2") .ult (R "ni") (R "c64")
                      , .andi1 (R "ngo") (R "nid") (R "nlt2")
                      ]
                      (R "ngo")
                      [R "bni"]
                      ([ .callI64 (R "nv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                       , .callI64 (R "bmn") "tlean_surf_bump" [R "st"]
                       ] ++
                       stStoreSPArr OFF_S_BIND_HASH (R "bni") (R "nv") 150 ++
                       stStoreSPArr OFF_S_BIND_BI (R "bni") (R "bi_g") 160 ++
                       [ .addi64 (R "bni1") (R "bni") (R "c1") ])
                      [R "bni1"]
                  , .ops
                      [ .callI64 (R "excl") "tlean_surf_expect" [R "st", R "c37"]
                      , .callI64 (R "bty") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                      , .callI64 (R "bmc2") "tlean_surf_bump" [R "st"]
                      ]
                  , .whileI64 "ibp" [R "bnb"]
                      [R "pi"]
                      [ .cmpi64 (R "plt") .ult (R "pi") (.proj "ibn" 0) ]
                      (R "plt")
                      [R "bpi"]
                      (stLoadSPArr (R "ph") OFF_S_BIND_HASH (R "bpi") 170 ++
                       [ .subi64 (R "lsh") (R "bpi") (R "bnb")
                       , .callI64 (R "bty_l") "tlean_k_e_lift" [R "st", R "bty", R "c0", R "lsh", R "f32"]
                       , .callI64 (R "plb") "tlean_surf_push_loc" [R "st", R "ph", R "bty_l"]
                       , .addi64 (R "bpi1") (R "bpi") (R "c1")
                       ])
                      [R "bpi1"]
                  ]
                  (.proj "ibn" 0)
              ]
              (R "r_abk")
              [ .ops [ .addi64 (R "z") (R "bnb") (R "c0") ] ]
              (R "z")
          , .ops [ .selectI64 (R "ngo") (R "isb1") (R "c1") (R "c0") ]
          ]
          [R "rbg", R "ngo"]
      , .ops
          [ .addi64 (R "nbinders") (.proj "ib" 0) (R "c0")
          , .constI64 (R "c31_b") 31
          , .cmpi64 (R "nb_lt") .ult (R "nbinders") (R "c31_b")
          , .selectI64 (R "nb_cap") (R "nb_lt") (R "nbinders") (R "c31_b")
          ]
      , .whileI64 "pbi" [R "c0", R "c0"]
          [R "pi", R "mask"]
          [ .cmpi64 (R "plt") .ult (R "pi") (R "nb_cap") ]
          (R "plt")
          [R "bpi", R "bmask"]
          (stLoadSPArr (R "biv") OFF_S_BIND_BI (R "bpi") 180 ++
           [ .shli64 (R "sh") (R "bpi") (R "c1")
           , .shli64 (R "biv_s") (R "biv") (R "sh")
           , .ori64 (R "nmask") (R "bmask") (R "biv_s")
           , .addi64 (R "bpi1") (R "bpi") (R "c1")
           ])
          [R "bpi1", R "nmask"]
      , .ops
          [ .callI64 (R "ex_co") "tlean_surf_expect" [R "st", R "c37"]
          , .callI64 (R "ity") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
          , .callI64 (R "ityw") "tlean_k_whnf" [R "st", R "ity", R "f32"]
          ]
      -- Unwind ity spine: store args in WORK_B[0..ntargs-1] (reversed) then copy to WORK_A[0..ntargs-1]
      , .whileI64 "isw" [R "ityw", R "c0"]
          [R "cur", R "nt"]
          (stLoadSPArr (R "tg") OFF_E_TAG (R "cur") 190 ++
           [ .cmpi64 (R "is_ap") .eq (R "tg") (R "c3")
           , .cmpi64 (R "lt64") .ult (R "nt") (R "c64")
           , .andi1 (R "go") (R "is_ap") (R "lt64")
           ])
          (R "go")
          [R "bcur", R "bnt"]
          (stLoadSPArr (R "bfn") OFF_E_A (R "bcur") 200 ++
           stLoadSPArr (R "barg") OFF_E_B (R "bcur") 210 ++
           stStoreSPArr OFF_WORK_B (R "bnt") (R "barg") 220 ++
           [ .addi64 (R "bnt1") (R "bnt") (R "c1") ])
          [R "bfn", R "bnt1"]
      , .ops
          ([ .addi64 (R "ntargs") (.proj "isw" 1) (R "c0") ] ++
           stLoadSPArr (R "hdtg") OFF_E_TAG (.proj "isw" 0) 230 ++
           stLoadSPArr (R "hcid") OFF_E_A (.proj "isw" 0) 240)
      , .whileI64 "cpw" [R "c0"]
          [R "ci"]
          [ .cmpi64 (R "clt") .ult (R "ci") (R "ntargs") ]
          (R "clt")
          [R "bci"]
          ([ .subi64 (R "rev1") (R "ntargs") (R "bci")
           , .subi64 (R "rev") (R "rev1") (R "c1")
           ] ++
           stLoadSPArr (R "wa") OFF_WORK_B (R "rev") 250 ++
           stStoreSPArr OFF_WORK_A (R "bci") (R "wa") 260 ++
           [ .addi64 (R "bci1") (R "bci") (R "c1") ])
          [R "bci1"]
      , .ops
          [ .callI64 (R "kb") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_asg") .eq (R "kb") (R "c38")
          ]
      , .ifI64 (R "ival") (R "is_asg")
          [ .ops
              [ .callI64 (R "bm_as") "tlean_surf_bump" [R "st"]
              , .callI64 (R "iv1") "tlean_surf_parse_expr" [R "st", R "ity", R "c0"]
              ]
          ]
          (R "iv1")
          [ .ops
              ([ .callI64 (R "ex_wh") "tlean_surf_expect" [R "st", R "c16"]
               , .cmpi64 (R "hc_ok") .eq (R "hdtg") (R "c2")
               , .cmpi64 (R "hc_lt") .ult (R "hcid") (R "c2048")
               , .selectI64 (R "shcid") (R "hc_lt") (R "hcid") (R "c0")
               ] ++
               stLoadSPArr (R "mk_cid") OFF_S_CLASS_CTOR (R "shcid") 270 ++
               stLoadSPArr (R "sfp") OFF_C_SFIELDS (R "shcid") 280)
          , .whileStmts "iwf" [R "sfp", R "c0"]
              [R "fp", R "fi"]
              [ .cmpi64 (R "fp_nz") .ugt (R "fp") (R "c0")
              , .cmpi64 (R "fi_lt") .ult (R "fi") (R "c64")
              , .andi1 (R "go") (R "fp_nz") (R "fi_lt")
              ]
              (R "go")
              [R "bfp", R "bfi"]
              [ .ops
                  (stLoadSPArr (R "raw_fty") OFF_P_VAL (R "bfp") 290 ++
                   stLoadSPArr (R "nfp") OFF_P_NEXT (R "bfp") 300 ++
                   [ .addi64 (R "tot_a") (R "ntargs") (R "bfi") ])
              , .whileI64 "if_inst" [R "tot_a", R "raw_fty"]
                  [R "ii", R "fty_acc"]
                  [ .cmpi64 (R "ii_gt") .ugt (R "ii") (R "c0") ]
                  (R "ii_gt")
                  [R "bii", R "bfty"]
                  ([ .subi64 (R "bii1") (R "bii") (R "c1") ] ++
                   stLoadSPArr (R "aval") OFF_WORK_A (R "bii1") 310 ++
                   [ .callI64 (R "nfty") "tlean_k_e_inst" [R "st", R "bfty", R "aval", R "c0", R "f32"] ])
                  [R "bii1", R "nfty"]
              , .ops
                  ([ .callI64 (R "ex_fn") "tlean_surf_expect" [R "st", R "c1"]
                   , .callI64 (R "ex_fa") "tlean_surf_expect" [R "st", R "c38"]
                   , .callI64 (R "fval") "tlean_surf_parse_expr" [R "st", (.proj "if_inst" 1), R "c0"]
                   ] ++
                   stStoreSPArr OFF_WORK_A (R "tot_a") (R "fval") 320 ++
                   [ .addi64 (R "bfi1") (R "bfi") (R "c1") ])
              ]
              [R "nfp", R "bfi1"]
          , .ops
              (stLoadSPArr (R "mk_nu") OFF_C_NPARAMS (R "mk_cid") 330 ++
               [ .addi64 (R "tot_mk") (R "ntargs") (.proj "iwf" 1) ])
          , .whileI64 "mkup" [R "mk_nu", R "c0"]
              [R "ui", R "up"]
              [ .cmpi64 (R "ug0") .ugt (R "ui") (R "c0") ]
              (R "ug0")
              [R "bui", R "bup"]
              [ .subi64 (R "bui1") (R "bui") (R "c1")
              , .callI64 (R "nup") "tlean_k_pool_cons" [R "st", R "c0", R "bup"]
              ]
              [R "bui1", R "nup"]
          , .ops
              [ .callI64 (R "mk_hd") "tlean_k_alloc_e" [R "st", R "c2", R "mk_cid", (.proj "mkup" 1), R "c0"] ]
          , .whileI64 "mkap" [R "c0", R "mk_hd"]
              [R "ai", R "acc"]
              [ .cmpi64 (R "alt") .ult (R "ai") (R "tot_mk") ]
              (R "alt")
              [R "bai", R "bacc"]
              (stLoadSPArr (R "aarg") OFF_WORK_A (R "bai") 340 ++
               [ .callI64 (R "nacc") "tlean_k_alloc_e" [R "st", R "c3", R "bacc", R "aarg", R "c0"]
               , .addi64 (R "bai1") (R "bai") (R "c1")
               ])
              [R "bai1", R "nacc"]
          ]
          (.proj "mkap" 1)
      -- Resolve instances BEFORE popping locals, then zonk and check no MVars escape!
      , .ops
          [ .callI64 (R "ri") "tlean_surf_resolve_insts" [R "st"]
          , .callI64 (R "ityz") "tlean_surf_zonk" [R "st", R "ity", R "f256_ci"]
          , .callI64 (R "ivalz") "tlean_surf_zonk" [R "st", R "ival", R "f256_ci"]
          , .callI64 (R "hmt") "tlean_surf_has_mvar" [R "st", R "ityz", R "any_id", R "f128"]
          , .callI64 (R "hmv") "tlean_surf_has_mvar" [R "st", R "ivalz", R "any_id", R "f128"]
          , .callI64 (R "ppi") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
          ]
      , .whileI64 "in_w" [R "nbinders", R "ityz", R "ivalz"]
          [R "wi", R "wt", R "wv"]
          [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
          (R "wg0")
          [R "bwi", R "bwt", R "bwv"]
          ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
           , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
           ] ++
           stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 350 ++
           [ .callI64 (R "wtyz") "tlean_surf_zonk_ctx" [R "st", R "wty", R "lwidx", R "f256_ci"]
           , .callI64 (R "nwt") "tlean_k_alloc_e" [R "st", R "c5", R "wtyz", R "bwt", R "c0"]
           , .callI64 (R "nwv") "tlean_k_alloc_e" [R "st", R "c4", R "wtyz", R "bwv", R "c0"]
           ])
          [R "bwi1", R "nwt", R "nwv"]
      , .ops
          ([ .callI64 (R "dsrt") "tlean_k_infer_type" [R "st", (.proj "in_w" 1), R "f128"]
           , .callI64 (R "dsrtw") "tlean_k_whnf" [R "st", R "dsrt", R "f32"]
           ] ++
           stLoadSPArr (R "dtg") OFF_E_TAG (R "dsrtw") 360 ++
           [ .callI64 (R "dvty") "tlean_k_infer_type" [R "st", (.proj "in_w" 2), R "f128"]
           , .callI64 (R "deq") "tlean_k_is_def_eq" [R "st", R "dvty", (.proj "in_w" 1), R "f256_ci"]
           , .cmpi64 (R "ds1") .eq (R "dtg") (R "c1")
           , .cmpi64 (R "dv_nz") .ugt (R "dvty") (R "c0")
           , .cmpi64 (R "deq1") .eq (R "deq") (R "c1")
           , .cmpi64 (R "ri1") .eq (R "ri") (R "c1")
           , .cmpi64 (R "hmt0") .eq (R "hmt") (R "c0")
           , .cmpi64 (R "hmv0") .eq (R "hmv") (R "c0")
           , .cmpi64 (R "hd_ok") .eq (R "hdtg") (R "c2")
           , .andi1 (R "d1") (R "ds1") (R "dv_nz")
           , .andi1 (R "d2") (R "d1") (R "deq1")
           , .andi1 (R "d3") (R "ri1") (R "hmt0")
           , .andi1 (R "d4") (R "d3") (R "hmv0")
           , .andi1 (R "d5") (R "d2") (R "d4")
           , .andi1 (R "d6") (R "d5") (R "hd_ok")
           ] ++
           stLoadSP (R "se_in") S_ERR 370 ++
           [ .cmpi64 (R "se0") .eq (R "se_in") (R "c0")
           , .andi1 (R "dok") (R "d6") (R "se0")
           ])
      , .ifI64 (R "res") (R "dok")
          [ .ops
              (stStoreSPArr OFF_C_DEF (R "icid") (R "c2") 380 ++
               stStoreSPArr OFF_C_TY (R "icid") (.proj "in_w" 1) 390 ++
               stStoreSPArr OFF_C_VAL (R "icid") (.proj "in_w" 2) 400 ++
               stStoreSPArr OFF_C_UPARAMS (R "icid") (R "upool") 410 ++
               stStoreSPArr OFF_C_NPARAMS (R "icid") (R "num_u") 420 ++
               [ .callI64 (R "r_ap_in") "tlean_surf_reg_inst" [R "st", R "icid", R "hcid", (.proj "pbi" 1), R "nbinders", R "num_u"] ])
          , .ops [ .cmpi64 (R "reg_nm") .ugt (R "inm") (R "c0") ]
          , .ifI64 (R "r_nm") (R "reg_nm")
              [ .ops
                  ([ .callI64 (R "rs") "tlean_surf_reg_sym" [R "st", R "inm", R "icid", R "num_u"]
                   , .cmpi64 (R "ic_lt") .ult (R "icid") (R "c2048")
                   , .selectI64 (R "sic") (R "ic_lt") (R "icid") (R "c0")
                   ] ++
                   stStoreSPArr OFF_S_SYM_BINFO (R "sic") (.proj "pbi" 1) 500 ++
                   stStoreSPArr OFF_S_SYM_NARGS (R "sic") (R "nbinders") 510)
              ]
              (R "c1")
              []
              (R "c1")
          ]
          (R "r_ap_in")
          []
          (R "c0")
      , .ops (stStoreSP S_NUNIV (R "saved_nuniv") 520)
      ]
  }

/-- `@tlean_surf_check_decl(%st) -> i64` (1=ok, 0=err) -/
def lowerSurfCheckDecl : MLIRFunc :=
  { name := "tlean_surf_check_decl"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops [ .constI64 (R "c0") 0 ]
      , .whileI64 "pr" [R "c0"]
          [R "dummy"]
          [ .callI64 (R "pk_p") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .constI64 (R "c54") 54
          , .constI64 (R "c55") 55
          , .cmpi64 (R "ipr") .eq (R "pk_p") (R "c54")
          , .cmpi64 (R "ipt") .eq (R "pk_p") (R "c55")
          , .ori1 (R "go_p") (R "ipr") (R "ipt")
          ]
          (R "go_p")
          [R "bdum"]
          [ .callI64 (R "bmp") "tlean_surf_bump" [R "st"] ]
          [R "c0"]
      , .ops
          ([ .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "c9") 9
           , .constI64 (R "c10") 10
           , .constI64 (R "c11") 11
           , .constI64 (R "c12") 12
           , .constI64 (R "c13") 13
           , .constI64 (R "c14") 14
           , .constI64 (R "c15") 15
           , .constI64 (R "c16") 16
           , .constI64 (R "c25") 25
           , .constI64 (R "c30") 30
           , .constI64 (R "c31") 31
           , .constI64 (R "c32") 32
           , .constI64 (R "f128") 128
           , .constI64 (R "f256_cd") 256
           , .constI64 (R "c33") 33
           , .constI64 (R "c34") 34
           , .constI64 (R "c35") 35
           , .constI64 (R "c36") 36
           , .constI64 (R "c37") 37
           , .constI64 (R "c38") 38
           , .constI64 (R "c46") 46
           , .constI64 (R "c47") 47
           , .constI64 (R "c50") 50
           , .constI64 (R "c51") 51
           , .constI64 (R "c52") 52
           , .constI64 (R "c53") 53
           , .constI64 (R "c54_d") 54
           , .constI64 (R "c60") 60
           , .constI64 (R "c64") 64
           , .constI64 (R "c76") 76
           , .constI64 (R "c77") 77
           , .constI64 (R "c78") 78
           , .constI64 (R "c79") 79
           , .constI64 (R "c2048") S_SYM_CAP
           , .constI64 (R "nf") 9999999
           , .constI64 (R "f32") 32
           ] ++
           stStoreSP S_NMVAR (R "c0") 5 ++
           bumpZonkGen 2000 ++
           stStoreSP S_NO_IMPL (R "c0") 7 ++
           stLoadSP (R "was_oi") S_OPEN_IN_ACTIVE 1845 ++
           stLoadSP (R "sav_oi") S_OPEN_IN_SAVED 1848 ++
           stStoreSP S_OPEN_IN_ACTIVE (R "c0") 1851 ++
           [ .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
           , .callI64 (R "v0") "tlean_surf_peek_val_at" [R "st", R "c0"]
           , .constI64 (R "h_var") (surfHashBytes [118, 97, 114, 105, 97, 98, 108, 101])
           , .constI64 (R "h_attr") (surfHashBytes [97, 116, 116, 114, 105, 98, 117, 116, 101])
           , .constI64 (R "h_runcmd") (surfHashBytes [114, 117, 110, 95, 99, 109, 100])
           , .constI64 (R "h_noncomp") (surfHashBytes [110, 111, 110, 99, 111, 109, 112, 117, 116, 97, 98, 108, 101])
           , .cmpi64 (R "is_k_id") .eq (R "k0") (R "c1")
           , .cmpi64 (R "is_h_var") .eq (R "v0") (R "h_var")
           , .cmpi64 (R "is_h_attr") .eq (R "v0") (R "h_attr")
           , .cmpi64 (R "is_h_rc") .eq (R "v0") (R "h_runcmd")
           , .ori1 (R "is_h_meta") (R "is_h_attr") (R "is_h_rc")
           , .andi1 (R "is_meta") (R "is_k_id") (R "is_h_meta")
           , .andi1 (R "is_var") (R "is_k_id") (R "is_h_var")
           , .cmpi64 (R "is_imp") .eq (R "k0") (R "c60")
           , .cmpi64 (R "is_so") .eq (R "k0") (R "c77")
           , .cmpi64 (R "is_ns") .eq (R "k0") (R "c50")
           , .cmpi64 (R "is_op") .eq (R "k0") (R "c53")
           , .ori1 (R "is_nso") (R "is_ns") (R "is_op")
           , .cmpi64 (R "is_en") .eq (R "k0") (R "c51")
           , .cmpi64 (R "is_sc") .eq (R "k0") (R "c52")
           , .ori1 (R "is_esc") (R "is_en") (R "is_sc")
           , .cmpi64 (R "is_un") .eq (R "k0") (R "c10")
           , .cmpi64 (R "is_ck") .eq (R "k0") (R "c25")
           , .cmpi64 (R "is_inst") .eq (R "k0") (R "c79")
           , .cmpi64 (R "is_ax") .eq (R "k0") (R "c11")
           , .cmpi64 (R "is_df") .eq (R "k0") (R "c12")
           , .cmpi64 (R "is_th") .eq (R "k0") (R "c13")
           , .cmpi64 (R "is_in") .eq (R "k0") (R "c14")
           , .cmpi64 (R "is_st") .eq (R "k0") (R "c15")
           , .cmpi64 (R "is_cls") .eq (R "k0") (R "c78")
           , .ori1 (R "is_dt") (R "is_df") (R "is_th")
           , .ori1 (R "is_is0") (R "is_in") (R "is_st")
           , .ori1 (R "is_is") (R "is_is0") (R "is_cls")
           , .ori1 (R "is_st_cls") (R "is_st") (R "is_cls")
           ] ++
           stLoadSP (R "saved_nuniv") S_NUNIV 10 ++
           stLoadSP (R "saved_nloc") S_NLOC 20 ++
           stLoadSP (R "nsDepth") S_NS_DEPTH 5000 ++
           stLoadSP (R "nsBase") S_NS_BASE 5010 ++
           stLoadSP (R "nsOpen") S_NOPEN 5020 ++
           [ .constI64 (R "nsCap") S_NS_CAP
           , .cmpi64 (R "nsActive") .ugt (R "nsDepth") (R "nsBase")
           , .subi64 (R "nsPrev") (R "nsDepth") (R "c1")
           , .selectI64 (R "nsIndex") (R "nsActive") (R "nsPrev") (R "c0")
           , .cmpi64 (R "nsRoom") .ult (R "nsDepth") (R "nsCap")
           , .ori1 (R "nsEnter") (R "is_ns") (R "is_sc")
           ] ++
           stLoadSPArr (R "nsRaw") OFF_S_NS (R "nsIndex") 5030 ++
           [ .selectI64 (R "nsPrefix") (R "nsActive") (R "nsRaw") (R "c0")
           , .cmpi64 (R "nsNamed") .ugt (R "nsPrefix") (R "c0")
           ])
      , .ifI64 (R "scope") (R "nsEnter")
          [ .ifI64 (R "pushScope") (R "nsRoom")
              [ .ops
                  (stLoadSP (R "nsPos") S_POS 5040 ++
                   [ .callI64 (R "nsK") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                   , .cmpi64 (R "nsId") .eq (R "nsK") (R "c1")
                   , .addi64 (R "nsNext") (R "nsPos") (R "c1")
                   , .selectI64 (R "nsToken") (R "nsId") (R "nsNext") (R "nsPos")
                   , .callI64 (R "nsH") "tlean_surf_peek_val_at" [R "st", R "c1"]
                   ] ++
                   stLoadSPArr (R "nsOff") OFF_S_TOK_SOFF (R "nsToken") 5050 ++
                   stLoadSPArr (R "nsLen") OFF_S_TOK_SLEN (R "nsToken") 5060 ++
                   [ .callI64 (R "nsJoined") "tlean_surf_hash_join" [R "st", R "nsPrefix", R "nsOff", R "nsLen"]
                   , .selectI64 (R "nsFull") (R "nsNamed") (R "nsJoined") (R "nsH")
                   , .selectI64 (R "nsNew") (R "is_ns") (R "nsFull") (R "nsPrefix")
                   , .addi64 (R "nsInc") (R "nsDepth") (R "c1")
                   ] ++
                   stStoreSPArr OFF_S_NS (R "nsDepth") (R "nsNew") 5070 ++
                   stStoreSPArr OFF_S_NS_OPEN (R "nsDepth") (R "nsOpen") 5080 ++
                   stStoreSP S_NS_DEPTH (R "nsInc") 5090)
              ] (R "c1")
              [ .ops (stStoreSP S_ERR (R "c1") 5100) ] (R "c0")
          ] (R "pushScope")
          [ .ops [ .andi1 (R "nsExit") (R "is_en") (R "nsActive") ]
          , .ifI64 (R "popScope") (R "nsExit")
              [ .ops
                  (stLoadSPArr (R "oldOpen") OFF_S_NS_OPEN (R "nsPrev") 5110 ++
                   stStoreSP S_NOPEN (R "oldOpen") 5120 ++
                   stStoreSP S_NS_DEPTH (R "nsPrev") 5130)
              ] (R "c1") [] (R "c0")
          ] (R "popScope")
      -- import <ModName>
      , .ifI64 (R "res") (R "is_imp")
          [ .ops
              ([ .callI64 (R "bm_imp") "tlean_surf_bump" [R "st"] ] ++
               stLoadSP (R "tidx") S_POS 25 ++
               [ .callI64 (R "mh") "tlean_surf_peek_val_at" [R "st", R "c0"] ] ++
               stLoadSPArr (R "msoff") OFF_S_TOK_SOFF (R "tidx") 30 ++
               stLoadSPArr (R "mslen") OFF_S_TOK_SLEN (R "tidx") 40 ++
               [ .callI64 (R "ex_imp") "tlean_surf_expect" [R "st", R "c1"]
               , .cmpi64 (R "imp_id_ok") .eq (R "ex_imp") (R "c1")
               ])
          , .ifI64 (R "imp_r") (R "imp_id_ok")
              [ .ops [ .callI64 (R "imp_ok") "tlean_surf_import_mod" [R "st", R "mh", R "msoff", R "mslen"] ] ]
              (R "imp_ok")
              []
              (R "c0")
          ]
          (R "imp_r")
          -- set_option <id> <val>
          [ .ifI64 (R "r_so") (R "is_so")
              [ .ops
                  [ .callI64 (R "bm_so") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "ex_so") "tlean_surf_expect" [R "st", R "c1"]
                  , .callI64 (R "sk_v") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                  , .cmpi64 (R "so_id") .eq (R "sk_v") (R "c1")
                  , .cmpi64 (R "so_nt") .eq (R "sk_v") (R "c2")
                  , .ori1 (R "so_val") (R "so_id") (R "so_nt")
                  ]
              , .ifI64 (R "so_b") (R "so_val")
                  [ .ops [ .callI64 (R "bm_sov") "tlean_surf_bump" [R "st"] ] ]
                  (R "ex_so") [] (R "ex_so")
              ]
              (R "so_b")
          -- namespace <id> / open <id>+ [in]
          [ .ifI64 (R "r_nso") (R "is_nso")
          [ .ops
              (stLoadSP (R "old_nop") S_NOPEN 1855 ++
               [ .callI64 (R "bmn") "tlean_surf_bump" [R "st"]
               , .callI64 (R "opk_sc") "tlean_surf_peek_kind_at" [R "st", R "c0"]
               , .cmpi64 (R "is_op_sc") .eq (R "opk_sc") (R "c54_d")
               , .andi1 (R "do_sc") (R "is_op") (R "is_op_sc")
               ])
          , .ifI64 (R "r_scb") (R "do_sc")
              [ .ops [ .callI64 (R "bm_sc") "tlean_surf_bump" [R "st"] ] ]
              (R "c1") [] (R "c0")
          , .ops
              [ .callI64 (R "opk0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .callI64 (R "opv0") "tlean_surf_peek_val_at" [R "st", R "c0"]
              , .cmpi64 (R "op0_id") .eq (R "opk0") (R "c1")
              , .andi1 (R "push0") (R "is_op") (R "op0_id")
              ]
          , .ifI64 (R "r_p0") (R "push0")
              [ .ops [ .callI64 (R "po0") "tlean_surf_push_open" [R "st", R "opv0"] ] ]
              (R "c1") [] (R "c0")
          , .ops [ .callI64 (R "ex_id") "tlean_surf_expect" [R "st", R "c1"] ]
          , .whileStmts "opi" [R "c0"]
              [R "ocnt"]
              [ .callI64 (R "opk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .callI64 (R "opv") "tlean_surf_peek_val_at" [R "st", R "c0"]
              , .cmpi64 (R "op_id") .eq (R "opk") (R "c1")
              , .cmpi64 (R "is_var_op") .eq (R "opv") (R "h_var")
              , .selectI64 (R "nv_op64") (R "is_var_op") (R "c0") (R "c1")
              , .cmpi64 (R "not_var_op") .eq (R "nv_op64") (R "c1")
              , .andi1 (R "op_id2") (R "op_id") (R "not_var_op")
              , .cmpi64 (R "op_lt") .ult (R "ocnt") (R "c64")
              , .andi1 (R "op_1") (R "is_op") (R "op_id2")
              , .andi1 (R "op_go") (R "op_1") (R "op_lt")
              ]
              (R "op_go")
              [R "bocnt"]
              [ .ops
                  [ .callI64 (R "bopv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "poi") "tlean_surf_push_open" [R "st", R "bopv"]
                  , .callI64 (R "bm_oi") "tlean_surf_bump" [R "st"]
                  , .addi64 (R "bocnt1") (R "bocnt") (R "c1")
                  ]
              ]
              [R "bocnt1"]
          , .ops
              [ .callI64 (R "opk_in") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "is_opin") .eq (R "opk_in") (R "c76")
              , .andi1 (R "do_in") (R "is_op") (R "is_opin")
              ]
          , .ifI64 (R "r_opin") (R "do_in")
              [ .ops
                  ([ .callI64 (R "bm_in") "tlean_surf_bump" [R "st"]
                   , .cmpi64 (R "woi1") .eq (R "was_oi") (R "c1")
                   , .selectI64 (R "nsav_oi") (R "woi1") (R "sav_oi") (R "old_nop")
                   ] ++
                   stStoreSP S_OPEN_IN_ACTIVE (R "c1") 1860 ++
                   stStoreSP S_OPEN_IN_SAVED (R "nsav_oi") 1863)
              ]
              (R "ex_id") [] (R "ex_id")
          ]
          (R "r_opin")
          -- end [<id>] / section [<id>]
          [ .ifI64 (R "r_esc") (R "is_esc")
              [ .ops
                  [ .callI64 (R "bme") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "ke_n") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                  , .callI64 (R "ve_n") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .cmpi64 (R "ke_id") .eq (R "ke_n") (R "c1")
                  , .cmpi64 (R "is_var_e") .eq (R "ve_n") (R "h_var")
                  , .selectI64 (R "nv_e64") (R "is_var_e") (R "c0") (R "c1")
                  , .cmpi64 (R "not_var_e") .eq (R "nv_e64") (R "c1")
                  , .andi1 (R "has_eid") (R "ke_id") (R "not_var_e")
                  ]
              , .ifI64 (R "e_opt") (R "has_eid")
                  [ .ops [ .callI64 (R "bmei") "tlean_surf_bump" [R "st"] ] ]
                  (R "c1") [] (R "c1")
              ]
              (R "e_opt")
              -- universe u v ...
              [ .ifI64 (R "r_un") (R "is_un")
          [ .ops [ .callI64 (R "bm") "tlean_surf_bump" [R "st"] ]
          , .whileI64 "un" [R "c0"]
              [R "cnt"]
              [ .callI64 (R "pk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "id1") .eq (R "pk") (R "c1")
              , .cmpi64 (R "lt64") .ult (R "cnt") (R "c64")
              , .andi1 (R "go") (R "id1") (R "lt64")
              ]
              (R "go")
              [R "bcnt"]
              ([ .callI64 (R "uh") "tlean_surf_peek_val_at" [R "st", R "c0"]
               , .callI64 (R "bmu") "tlean_surf_bump" [R "st"]
               ] ++
               stLoadSP (R "nu") S_NUNIV 30 ++
               stLoadSP (R "nuid") S_NEXT_UID 40 ++
               stStoreSPArr OFF_S_UNIV_HASH (R "nu") (R "uh") 50 ++
               stStoreSPArr OFF_S_UNIV_UID (R "nu") (R "nuid") 60 ++
               [ .addi64 (R "nu1") (R "nu") (R "c1")
               , .addi64 (R "nuid1") (R "nuid") (R "c1")
               , .addi64 (R "bcnt1") (R "bcnt") (R "c1")
               ] ++
               stStoreSP S_NUNIV (R "nu1") 70 ++
               stStoreSP S_NEXT_UID (R "nuid1") 80)
              [R "bcnt1"]
          , .ops
              [ .cmpi64 (R "ok") .ugt (.proj "un" 0) (R "c0")
              , .selectI64 (R "rc") (R "ok") (R "c1") (R "c0")
              ]
          ]
          (R "rc")
          -- #check expr
          [ .ifI64 (R "r_ck") (R "is_ck")
              [ .ops
                  ([ .callI64 (R "bm2") "tlean_surf_bump" [R "st"]
                   , .callI64 (R "ce") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                   , .callI64 (R "ri_ck") "tlean_surf_resolve_insts" [R "st"]
                   , .callI64 (R "cez") "tlean_surf_zonk" [R "st", R "ce", R "f256_cd"]
                   , .callI64 (R "hm_ck") "tlean_surf_has_mvar" [R "st", R "cez", R "nf", R "f128"]
                   , .callI64 (R "cty") "tlean_k_infer_type" [R "st", R "cez", R "f128"]
                   ] ++
                   stLoadSP (R "se_ck") S_ERR 92 ++
                   [ .cmpi64 (R "ri_ck1") .eq (R "ri_ck") (R "c1")
                   , .cmpi64 (R "hm_ck0") .eq (R "hm_ck") (R "c0")
                   , .cmpi64 (R "ok2_ty") .ugt (R "cty") (R "c0")
                   , .cmpi64 (R "se_ck0") .eq (R "se_ck") (R "c0")
                   , .andi1 (R "ok2_a") (R "ri_ck1") (R "hm_ck0")
                   , .andi1 (R "ok2_b") (R "ok2_ty") (R "se_ck0")
                   , .andi1 (R "ok2") (R "ok2_a") (R "ok2_b")
                   , .selectI64 (R "rc2") (R "ok2") (R "c1") (R "c0")
                   ])
              ]
              (R "rc2")
              -- instance / variable
              [ .ifI64 (R "r_in_d") (R "is_inst")
                  [ .ops [ .callI64 (R "inst_rc") "tlean_surf_check_inst" [R "st", R "saved_nuniv", R "saved_nloc"] ] ]
                  (R "inst_rc")
                  -- variable (...) {...} [...]
                  [ .ifI64 (R "r_var_d") (R "is_var")
                      [ .ops [ .callI64 (R "bm_var") "tlean_surf_bump" [R "st"] ]
                      , .whileStmts "varg" [R "c0"]
                          [R "vg_cnt"]
                          [ .callI64 (R "vgk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                          , .cmpi64 (R "vg30") .eq (R "vgk") (R "c30")
                          , .cmpi64 (R "vg32") .eq (R "vgk") (R "c32")
                          , .cmpi64 (R "vg34") .eq (R "vgk") (R "c34")
                          , .ori1 (R "vg_o1") (R "vg30") (R "vg32")
                          , .ori1 (R "vg_op") (R "vg_o1") (R "vg34")
                          , .cmpi64 (R "vg_lt") .ult (R "vg_cnt") (R "c64")
                          , .andi1 (R "vg_go") (R "vg_op") (R "vg_lt")
                          ]
                          (R "vg_go")
                          [R "bvg_cnt"]
                          [ .ops [ .callI64 (R "bm_vg0") "tlean_surf_bump" [R "st"] ]
                          , .whileI64 "vard" [R "c1", R "c0"]
                              [R "vd", R "vcnt"]
                              [ .constI64 (R "c4096v") 4096
                              , .cmpi64 (R "vd_gt0") .ugt (R "vd") (R "c0")
                              , .cmpi64 (R "vc_lt") .ult (R "vcnt") (R "c4096v")
                              , .andi1 (R "vd_go") (R "vd_gt0") (R "vc_lt")
                              ]
                              (R "vd_go")
                              [R "bvd", R "bvcnt"]
                              ([ .callI64 (R "vdk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                               , .cmpi64 (R "vd_eof") .eq (R "vdk") (R "c0")
                               ] ++
                               stLoadSP (R "v_se") S_ERR 820 ++
                               [ .selectI64 (R "nv_se") (R "vd_eof") (R "c1") (R "v_se") ] ++
                               stStoreSP S_ERR (R "nv_se") 840 ++
                               [ .callI64 (R "bm_vd") "tlean_surf_bump" [R "st"]
                               , .cmpi64 (R "vo30") .eq (R "vdk") (R "c30")
                               , .cmpi64 (R "vo32") .eq (R "vdk") (R "c32")
                               , .cmpi64 (R "vo34") .eq (R "vdk") (R "c34")
                               , .ori1 (R "vo1") (R "vo30") (R "vo32")
                               , .ori1 (R "vo") (R "vo1") (R "vo34")
                               , .cmpi64 (R "vc31") .eq (R "vdk") (R "c31")
                               , .cmpi64 (R "vc33") .eq (R "vdk") (R "c33")
                               , .cmpi64 (R "vc35") .eq (R "vdk") (R "c35")
                               , .ori1 (R "vc1") (R "vc31") (R "vc33")
                               , .ori1 (R "vc") (R "vc1") (R "vc35")
                               , .addi64 (R "bvd_p1") (R "bvd") (R "c1")
                               , .subi64 (R "bvd_m1") (R "bvd") (R "c1")
                               , .selectI64 (R "nvd1") (R "vo") (R "bvd_p1") (R "bvd")
                               , .selectI64 (R "nvd2") (R "vc") (R "bvd_m1") (R "nvd1")
                               , .selectI64 (R "nvd") (R "vd_eof") (R "c0") (R "nvd2")
                               , .addi64 (R "bvcnt1") (R "bvcnt") (R "c1")
                               ])
                              [R "nvd", R "bvcnt1"]
                          , .ops [ .addi64 (R "bvg_cnt1") (R "bvg_cnt") (R "c1") ]
                          ]
                          [R "bvg_cnt1"]
                      , .ops
                          (stLoadSP (R "var_se") S_ERR 860 ++
                           [ .cmpi64 (R "var_se0") .eq (R "var_se") (R "c0")
                           , .selectI64 (R "var_rc") (R "var_se0") (R "c1") (R "c0")
                           ])
                      ]
                      (R "var_rc")
                      -- axiom / def / theorem / inductive / structure / class
                  [ .ops
                  [ .ori1 (R "is_anyd") (R "is_ax") (R "is_dt")
                  , .ori1 (R "is_decl") (R "is_anyd") (R "is_is")
                  ]
              , .ifI64 (R "r_dc") (R "is_decl")
                  [ .ops
                      ([ .callI64 (R "bmd") "tlean_surf_bump" [R "st"]
                       , .callI64 (R "shortName") "tlean_surf_peek_val_at" [R "st", R "c0"]
                       ] ++ stLoadSP (R "declToken") S_POS 5140 ++
                       [ .callI64 (R "exnm") "tlean_surf_expect" [R "st", R "c1"]
                       , .cmpi64 (R "gotName") .eq (R "exnm") (R "c1")
                       , .andi1 (R "qualify") (R "nsNamed") (R "gotName") ])
                  , .ifI64 (R "dnm") (R "qualify")
                      [ .ops
                          (stLoadSPArr (R "declOff") OFF_S_TOK_SOFF (R "declToken") 5150 ++
                           stLoadSPArr (R "declLen") OFF_S_TOK_SLEN (R "declToken") 5160 ++
                           [ .callI64 (R "fullName") "tlean_surf_hash_join" [R "st", R "nsPrefix", R "declOff", R "declLen"] ])
                      ] (R "fullName") [] (R "shortName")
                  , .ops
                      [ .callI64 (R "dup") "tlean_surf_lookup_sym" [R "st", R "dnm"]
                      , .cmpi64 (R "is_dup") .ult (R "dup") (R "nf")
                      ]
                  , .ifI64 (R "r_dup") (R "is_dup")
                      [ .ops (stStoreSP S_ERR (R "c1") 90) ]
                      (R "c0")
                      [ .ops
                          ([ .callI64 (R "kbr") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                           , .cmpi64 (R "has_br") .eq (R "kbr") (R "c36")
                           ] ++
                           stLoadSP (R "dcid") S_NEXT_CID 100 ++
                           [ .addi64 (R "dcid1") (R "dcid") (R "c1") ] ++
                           stStoreSP S_NEXT_CID (R "dcid1") 110)
                      -- Optional .{u, v}
                      , .ifI64 (R "r_br") (R "has_br")
                          [ .ops [ .callI64 (R "bmbr") "tlean_surf_bump" [R "st"] ]
                          , .whileI64 "du" [R "c0", R "c1"]
                              [R "uc", R "go"]
                              [ .cmpi64 (R "g1") .eq (R "go") (R "c1")
                              , .cmpi64 (R "ult") .ult (R "uc") (R "c64")
                              , .andi1 (R "dugo") (R "g1") (R "ult")
                              ]
                              (R "dugo")
                              [R "buc", R "bgo"]
                              ([ .callI64 (R "uh2") "tlean_surf_peek_val_at" [R "st", R "c0"]
                               , .callI64 (R "exu") "tlean_surf_expect" [R "st", R "c1"]
                               ] ++
                               stLoadSP (R "nu2") S_NUNIV 120 ++
                               stLoadSP (R "nuid2") S_NEXT_UID 130 ++
                               stStoreSPArr OFF_S_UNIV_HASH (R "nu2") (R "uh2") 140 ++
                               stStoreSPArr OFF_S_UNIV_UID (R "nu2") (R "nuid2") 150 ++
                               stStoreSPArr OFF_S_TMP_U (R "buc") (R "nuid2") 160 ++
                               [ .addi64 (R "nu21") (R "nu2") (R "c1")
                               , .addi64 (R "nuid21") (R "nuid2") (R "c1")
                               , .addi64 (R "buc1") (R "buc") (R "c1")
                               ] ++
                               stStoreSP S_NUNIV (R "nu21") 170 ++
                               stStoreSP S_NEXT_UID (R "nuid21") 180 ++
                               [ .callI64 (R "kcm") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                               , .cmpi64 (R "icm") .eq (R "kcm") (R "c46")
                               ] ++
                               stLoadSP (R "pcur") S_POS 185 ++
                               [ .addi64 (R "pcur1") (R "pcur") (R "c1")
                               , .selectI64 (R "pnxt") (R "icm") (R "pcur1") (R "pcur")
                               ] ++
                               stStoreSP S_POS (R "pnxt") 188 ++
                               [ .selectI64 (R "ngo") (R "icm") (R "c1") (R "c0") ])
                              [R "buc1", R "ngo"]
                          , .ops [ .callI64 (R "exrb") "tlean_surf_expect" [R "st", R "c33"] ]
                          ]
                          (.proj "du" 0)
                          []
                          (R "c0")
                      -- Record the fresh level interval consumed by declaration binders.
                      , .ops
                          (stLoadSP (R "firstStar") S_NEXT_UID 3910 ++
                           stLoadSP (R "selfIndex") S_NSYMS 3920 ++
                           [ .cmpi64 (R "use_ex") .ugt (R "r_br") (R "c0")
                           , .selectI64 (R "namedCount") (R "use_ex") (R "r_br") (R "saved_nuniv")
                           , .callI64 (R "rself") "tlean_surf_reg_sym" [R "st", R "dnm", R "dcid", R "namedCount"] ])
                      -- Parse binder prefix (x : T) / {x : T} / [x : T] / [T]
                      , .whileStmts "db" [R "c0", R "c1"]
                          [R "nb", R "go"]
                          [ .cmpi64 (R "g1") .eq (R "go") (R "c1")
                          , .cmpi64 (R "nlt") .ult (R "nb") (R "c64")
                          , .andi1 (R "dgo") (R "g1") (R "nlt")
                          ]
                          (R "dgo")
                          [R "bnb", R "bgo"]
                          [ .ops
                              (stLoadSP (R "db_prev") S_POS 1980 ++
                               [ .callI64 (R "isb") "tlean_surf_is_binder" [R "st"]
                               , .cmpi64 (R "isb1") .eq (R "isb") (R "c1")
                               ])
                          , .ifI64 (R "rbg") (R "isb1")
                              [ .ops
                                  [ .callI64 (R "opk0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                  , .callI64 (R "pk1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                                  , .callI64 (R "pk2") "tlean_surf_peek_kind_at" [R "st", R "c2"]
                                  , .cmpi64 (R "is_lb") .eq (R "opk0") (R "c32")
                                  , .cmpi64 (R "is_bk") .eq (R "opk0") (R "c34")
                                  , .selectI64 (R "bi0") (R "is_lb") (R "c1") (R "c0")
                                  , .selectI64 (R "bi_g") (R "is_bk") (R "c2") (R "bi0")
                                  , .cmpi64 (R "k1_id") .eq (R "pk1") (R "c1")
                                  , .cmpi64 (R "k2_co") .eq (R "pk2") (R "c37")
                                  , .andi1 (R "named_bk") (R "k1_id") (R "k2_co")
                                  , .selectI64 (R "n_nbk") (R "named_bk") (R "c0") (R "c1")
                                  , .cmpi64 (R "anon_bk0") .eq (R "n_nbk") (R "c1")
                                  , .andi1 (R "is_anon_bk") (R "is_bk") (R "anon_bk0")
                                  , .callI64 (R "opk") "tlean_surf_bump" [R "st"]
                                  ]
                              , .ifI64 (R "r_abk") (R "is_anon_bk")
                                  [ .ops
                                      (stLoadSP (R "mv_ab_d") S_NMVAR 200 ++
                                       [ .callI64 (R "abty") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                                       , .callI64 (R "ri_ab_d") "tlean_surf_resolve_insts_from" [R "st", R "mv_ab_d", R "c0"]
                                       , .callI64 (R "abtyz") "tlean_surf_zonk" [R "st", R "abty", R "f256_cd"]
                                       , .callI64 (R "exrbk") "tlean_surf_expect" [R "st", R "c35"]
                                       ] ++
                                       stStoreSPArr OFF_S_BIND_BI (R "bnb") (R "c2") 205 ++
                                       [ .callI64 (R "pab") "tlean_surf_push_loc" [R "st", R "c0", R "abtyz"]
                                       , .addi64 (R "bnb1") (R "bnb") (R "c1")
                                       ])
                                  ]
                                  (R "bnb1")
                                  [ .whileI64 "dbn" [R "bnb"]
                                      [R "ni"]
                                      [ .callI64 (R "nk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      , .cmpi64 (R "nid") .eq (R "nk") (R "c1")
                                      , .cmpi64 (R "nlt2") .ult (R "ni") (R "c64")
                                      , .andi1 (R "ngo") (R "nid") (R "nlt2")
                                      ]
                                      (R "ngo")
                                      [R "bni"]
                                      ([ .callI64 (R "nv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                       , .callI64 (R "bmn") "tlean_surf_bump" [R "st"]
                                       ] ++
                                       stStoreSPArr OFF_S_BIND_HASH (R "bni") (R "nv") 210 ++
                                       stStoreSPArr OFF_S_BIND_BI (R "bni") (R "bi_g") 215 ++
                                       [ .addi64 (R "bni1") (R "bni") (R "c1") ])
                                      [R "bni1"]
                                  , .ops
                                      [ .callI64 (R "excl") "tlean_surf_expect" [R "st", R "c37"]
                                      , .callI64 (R "bt0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      , .callI64 (R "bt1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                                      , .callI64 (R "bt2") "tlean_surf_peek_kind_at" [R "st", R "c2"]
                                      , .constI64 (R "typeToken") 21
                                      , .constI64 (R "starToken") 68
                                      , .addi64 (R "closeToken") (R "opk0") (R "c1")
                                      , .cmpi64 (R "btType") .eq (R "bt0") (R "typeToken")
                                      , .cmpi64 (R "btStar") .eq (R "bt1") (R "starToken")
                                      , .cmpi64 (R "btClose") .eq (R "bt2") (R "closeToken")
                                      , .andi1 (R "btPair") (R "btType") (R "btStar")
                                      , .andi1 (R "btFresh") (R "btPair") (R "btClose") ]
                                  , .ifI64 (R "bty") (R "btFresh")
                                      [ .ops [ .callI64 (R "takeType") "tlean_surf_bump" [R "st"]
                                             , .callI64 (R "takeStar") "tlean_surf_bump" [R "st"] ] ]
                                      (R "c0")
                                      [ .ops [ .callI64 (R "ordinary") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"] ] ]
                                      (R "ordinary")
                                  , .ops
                                      [ .callI64 (R "bmc2") "tlean_surf_expect" [R "st", R "closeToken"]
                                      ]
                                  , .whileStmts "dbp" [R "bnb"]
                                      [R "pi"]
                                      [ .cmpi64 (R "plt") .ult (R "pi") (.proj "dbn" 0) ]
                                      (R "plt")
                                      [R "bpi"]
                                      [ .ifI64 (R "binderType") (R "btFresh")
                                          [ .ops
                                              (stLoadSP (R "fresh") S_NEXT_UID 3930 ++
                                               [ .constI64 (R "paramTag") 4
                                               , .addi64 (R "nextFresh") (R "fresh") (R "c1")
                                               , .callI64 (R "paramLevel") "tlean_k_alloc_u" [R "st", R "paramTag", R "fresh", R "c0"]
                                               , .callI64 (R "typeLevel") "tlean_k_alloc_u" [R "st", R "c1", R "paramLevel", R "c0"]
                                               , .callI64 (R "starSort") "tlean_k_alloc_e" [R "st", R "c1", R "typeLevel", R "c0", R "c0"] ] ++
                                               stStoreSP S_NEXT_UID (R "nextFresh") 3940) ]
                                          (R "starSort")
                                          [] (R "bty")
                                      , .ops
                                          (stLoadSPArr (R "ph") OFF_S_BIND_HASH (R "bpi") 220 ++
                                       [ .constI64 (R "f32_l") 32
                                       , .subi64 (R "lsh") (R "bpi") (R "bnb")
                                       , .callI64 (R "bty_l") "tlean_k_e_lift" [R "st", R "binderType", R "c0", R "lsh", R "f32_l"]
                                       , .callI64 (R "plb") "tlean_surf_push_loc" [R "st", R "ph", R "bty_l"]
                                       , .addi64 (R "bpi1") (R "bpi") (R "c1")
                                       ])
                                      ]
                                      [R "bpi1"]
                                  ]
                                  (.proj "dbn" 0)
                              ]
                              (R "r_abk")
                              [ .ops [ .addi64 (R "z") (R "bnb") (R "c0") ] ]
                              (R "z")
                          , .ops
                              (stLoadSP (R "db_cur") S_POS 2220 ++
                               stLoadSP (R "db_se") S_ERR 2240 ++
                               [ .cmpi64 (R "db_adv") .ugt (R "db_cur") (R "db_prev")
                               , .cmpi64 (R "db_se0") .eq (R "db_se") (R "c0")
                               , .andi1 (R "db_pok") (R "db_adv") (R "db_se0")
                               , .andi1 (R "db_good") (R "isb1") (R "db_pok")
                               , .selectI64 (R "db_err_v") (R "db_pok") (R "db_se") (R "c1")
                               , .selectI64 (R "db_nse") (R "isb1") (R "db_err_v") (R "db_se")
                               ] ++
                               stStoreSP S_ERR (R "db_nse") 2260 ++
                               [ .selectI64 (R "ngo") (R "db_good") (R "c1") (R "c0") ])
                          ]
                          [R "rbg", R "ngo"]
                      , .ops
                          (stLoadSP (R "afterStar") S_NEXT_UID 3950 ++
                           [ .subi64 (R "stars") (R "afterStar") (R "firstStar")
                           , .addi64 (R "num_u") (R "namedCount") (R "stars")
                           , .cmpi64 (R "registeredSelf") .eq (R "rself") (R "c1") ])
                      , .ifI64 (R "updatedSelf") (R "registeredSelf")
                          [ .ops (stStoreSPArr OFF_S_SYM_NUNIV (R "selfIndex") (R "num_u") 3960) ]
                          (R "c1") [] (R "c0")
                      -- Prepend the named parameters to the fresh levels in source order.
                      , .whileI64 "starPool" [R "afterStar", R "c0"]
                          [R "i", R "p"]
                          [ .cmpi64 (R "more") .ugt (R "i") (R "firstStar") ]
                          (R "more") [R "cursor", R "tail"]
                          [ .subi64 (R "prev") (R "cursor") (R "c1")
                          , .callI64 (R "cell") "tlean_k_pool_cons" [R "st", R "prev", R "tail"] ]
                          [R "prev", R "cell"]
                      , .ifI64 (R "upool") (R "use_ex")
                          [ .whileI64 "eup" [R "r_br", (.proj "starPool" 1)]
                              [R "i", R "p"]
                              [ .cmpi64 (R "ig0") .ugt (R "i") (R "c0") ]
                              (R "ig0")
                              [R "bi", R "bp"]
                              ([ .subi64 (R "bi1") (R "bi") (R "c1") ] ++
                               stLoadSPArr (R "uidv") OFF_S_TMP_U (R "bi1") 190 ++
                               [ .callI64 (R "np") "tlean_k_pool_cons" [R "st", R "uidv", R "bp"] ])
                              [R "bi1", R "np"]
                          ]
                          (.proj "eup" 1)
                          [ .whileI64 "sup" [R "saved_nuniv", (.proj "starPool" 1)]
                              [R "i", R "p"]
                              [ .cmpi64 (R "ig0") .ugt (R "i") (R "c0") ]
                              (R "ig0")
                              [R "bi", R "bp"]
                              ([ .subi64 (R "bi1") (R "bi") (R "c1") ] ++
                               stLoadSPArr (R "uidv") OFF_S_UNIV_UID (R "bi1") 200 ++
                               [ .callI64 (R "np") "tlean_k_pool_cons" [R "st", R "uidv", R "bp"] ])
                              [R "bi1", R "np"]
                          ]
                          (.proj "sup" 1)
                      , .ops
                          [ .addi64 (R "nbinders") (.proj "db" 0) (R "c0")
                          , .constI64 (R "c31_d") 31
                          , .cmpi64 (R "nb_lt_d") .ult (R "nbinders") (R "c31_d")
                          , .selectI64 (R "nb_cap_d") (R "nb_lt_d") (R "nbinders") (R "c31_d")
                          ]
                      , .whileI64 "dpbi" [R "c0", R "c0"]
                          [R "pi", R "mask"]
                          [ .cmpi64 (R "plt") .ult (R "pi") (R "nb_cap_d") ]
                          (R "plt")
                          [R "bpi", R "bmask"]
                          (stLoadSPArr (R "biv") OFF_S_BIND_BI (R "bpi") 230 ++
                           [ .shli64 (R "sh") (R "bpi") (R "c1")
                           , .shli64 (R "biv_s") (R "biv") (R "sh")
                           , .ori64 (R "nmask") (R "bmask") (R "biv_s")
                           , .addi64 (R "bpi1") (R "bpi") (R "c1")
                           ])
                          [R "bpi1", R "nmask"]
                      -- Dispatch axiom vs def/theorem vs inductive/structure/class
                      , .ifI64 (R "d_ok") (R "is_ax")
                          [ .ops
                              [ .callI64 (R "excl2") "tlean_surf_expect" [R "st", R "c37"]
                              , .callI64 (R "aty") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                              , .callI64 (R "ri_ax") "tlean_surf_resolve_insts" [R "st"]
                              , .callI64 (R "atyz") "tlean_surf_zonk" [R "st", R "aty", R "f256_cd"]
                              , .callI64 (R "hm_ax") "tlean_surf_has_mvar" [R "st", R "atyz", R "nf", R "f128"]
                              , .callI64 (R "ppa") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                              ]
                          , .whileI64 "axw" [R "nbinders", R "atyz"]
                              [R "wi", R "wacc"]
                              [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                              (R "wg0")
                              [R "bwi", R "bwacc"]
                              ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                               , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                               ] ++
                               stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 240 ++
                               [ .callI64 (R "wtyz") "tlean_surf_zonk_ctx" [R "st", R "wty", R "lwidx", R "f256_cd"]
                               , .callI64 (R "nwacc") "tlean_k_alloc_e" [R "st", R "c5", R "wtyz", R "bwacc", R "c0"] ])
                              [R "bwi1", R "nwacc"]
                          , .ops
                              ([ .callI64 (R "asrt") "tlean_surf_sort_level" [R "st", (.proj "axw" 1)]
                               , .cmpi64 (R "aerr") .eq (R "asrt") (R "c0")
                               ] ++
                               stLoadSP (R "se_ax") S_ERR 250 ++
                               [ .cmpi64 (R "se_ax0") .eq (R "se_ax") (R "c0")
                               , .cmpi64 (R "ri_ax1") .eq (R "ri_ax") (R "c1")
                               , .cmpi64 (R "hm_ax0") .eq (R "hm_ax") (R "c0")
                               , .andi1 (R "ax_mv1") (R "ri_ax1") (R "hm_ax0")
                               , .andi1 (R "ax_all") (R "se_ax0") (R "ax_mv1")
                               ] ++
                               stStoreSPArr OFF_C_DEF (R "dcid") (R "c1") 260 ++
                               stStoreSPArr OFF_C_TY (R "dcid") (.proj "axw" 1) 270 ++
                               stStoreSPArr OFF_C_UPARAMS (R "dcid") (R "upool") 280 ++
                               stStoreSPArr OFF_C_NPARAMS (R "dcid") (R "num_u") 290 ++
                               [ .cmpi64 (R "ax_clt") .ult (R "dcid") (R "c2048")
                               , .selectI64 (R "ax_sc") (R "ax_clt") (R "dcid") (R "c0")
                               ] ++
                               stStoreSPArr OFF_S_SYM_BINFO (R "ax_sc") (.proj "dpbi" 1) 1400 ++
                               stStoreSPArr OFF_S_SYM_NARGS (R "ax_sc") (R "nbinders") 1410 ++
                               [ .selectI64 (R "ax_rc") (R "ax_all") (R "c1") (R "c0") ])
                          ]
                          (R "ax_rc")
                          [ .ifI64 (R "r_dt") (R "is_dt")
                              [ .ops
                                  [ .callI64 (R "kd1") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                  , .cmpi64 (R "has_dt") .eq (R "kd1") (R "c37")
                                  ]
                              , .ifI64 (R "r_dt2") (R "has_dt")
                                  [ .ops
                                      [ .callI64 (R "bmdt") "tlean_surf_bump" [R "st"]
                                      , .callI64 (R "dty") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                                      , .callI64 (R "exce") "tlean_surf_expect" [R "st", R "c38"]
                                      , .callI64 (R "dval") "tlean_surf_parse_expr" [R "st", R "dty", R "c0"]
                                      , .callI64 (R "ri_d1") "tlean_surf_resolve_insts" [R "st"]
                                      , .callI64 (R "dtyz") "tlean_surf_zonk" [R "st", R "dty", R "f256_cd"]
                                      , .callI64 (R "dvalz") "tlean_surf_zonk" [R "st", R "dval", R "f256_cd"]
                                      , .callI64 (R "hmt_d1") "tlean_surf_has_mvar" [R "st", R "dtyz", R "nf", R "f128"]
                                      , .callI64 (R "hmv_d1") "tlean_surf_has_mvar" [R "st", R "dvalz", R "nf", R "f128"]
                                      , .callI64 (R "ppd") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                                      ]
                                  , .whileI64 "dfw" [R "nbinders", R "dtyz", R "dvalz"]
                                      [R "wi", R "wt", R "wv"]
                                      [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                                      (R "wg0")
                                      [R "bwi", R "bwt", R "bwv"]
                                      ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                                       , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                                       ] ++
                                       stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 300 ++
                                       [ .callI64 (R "wtyz") "tlean_surf_zonk_ctx" [R "st", R "wty", R "lwidx", R "f256_cd"]
                                       , .callI64 (R "nwt") "tlean_k_alloc_e" [R "st", R "c5", R "wtyz", R "bwt", R "c0"]
                                       , .callI64 (R "nwv") "tlean_k_alloc_e" [R "st", R "c4", R "wtyz", R "bwv", R "c0"]
                                       ])
                                      [R "bwi1", R "nwt", R "nwv"]
                                  , .ops
                                      ([ .callI64 (R "dsrt") "tlean_k_infer_type" [R "st", (.proj "dfw" 1), R "f128"]
                                       , .callI64 (R "dsrtw") "tlean_k_whnf" [R "st", R "dsrt", R "f32"]
                                       ] ++
                                       stLoadSPArr (R "dtg") OFF_E_TAG (R "dsrtw") 310 ++
                                       [ .callI64 (R "dvty") "tlean_k_infer_type" [R "st", (.proj "dfw" 2), R "f128"]
                                       , .callI64 (R "deq") "tlean_k_is_def_eq" [R "st", R "dvty", (.proj "dfw" 1), R "f256_cd"]
                                       , .cmpi64 (R "ds1") .eq (R "dtg") (R "c1")
                                       , .cmpi64 (R "dv_nz") .ugt (R "dvty") (R "c0")
                                       , .cmpi64 (R "deq1") .eq (R "deq") (R "c1")
                                       , .cmpi64 (R "rid1_ok") .eq (R "ri_d1") (R "c1")
                                       , .cmpi64 (R "hmtd1_0") .eq (R "hmt_d1") (R "c0")
                                       , .cmpi64 (R "hmvd1_0") .eq (R "hmv_d1") (R "c0")
                                       , .andi1 (R "d1") (R "ds1") (R "dv_nz")
                                       , .andi1 (R "d2") (R "d1") (R "deq1")
                                       , .andi1 (R "dmv1") (R "rid1_ok") (R "hmtd1_0")
                                       , .andi1 (R "dmv2") (R "dmv1") (R "hmvd1_0")
                                       , .andi1 (R "d2m") (R "d2") (R "dmv2")
                                       ] ++
                                       stLoadSP (R "se_df") S_ERR 320 ++
                                       [ .cmpi64 (R "se_df0") .eq (R "se_df") (R "c0")
                                       , .andi1 (R "dok1") (R "d2m") (R "se_df0")
                                       ] ++
                                       stStoreSPArr OFF_C_DEF (R "dcid") (R "c2") 330 ++
                                       stStoreSPArr OFF_C_TY (R "dcid") (.proj "dfw" 1) 340 ++
                                       stStoreSPArr OFF_C_VAL (R "dcid") (.proj "dfw" 2) 350 ++
                                       stStoreSPArr OFF_C_UPARAMS (R "dcid") (R "upool") 360 ++
                                       stStoreSPArr OFF_C_NPARAMS (R "dcid") (R "num_u") 370 ++
                                       [ .cmpi64 (R "d1_clt") .ult (R "dcid") (R "c2048")
                                       , .selectI64 (R "d1_sc") (R "d1_clt") (R "dcid") (R "c0")
                                       ] ++
                                       stStoreSPArr OFF_S_SYM_BINFO (R "d1_sc") (.proj "dpbi" 1) 1420 ++
                                       stStoreSPArr OFF_S_SYM_NARGS (R "d1_sc") (R "nbinders") 1430 ++
                                       [ .selectI64 (R "df_rc1") (R "dok1") (R "c1") (R "c0") ])
                                  ]
                                  (R "df_rc1")
                                  [ .ops
                                      [ .callI64 (R "exce2") "tlean_surf_expect" [R "st", R "c38"]
                                      , .callI64 (R "dval2") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                                      , .callI64 (R "ri_d2") "tlean_surf_resolve_insts" [R "st"]
                                      , .callI64 (R "dval2z") "tlean_surf_zonk" [R "st", R "dval2", R "f256_cd"]
                                      , .callI64 (R "hmv_d2") "tlean_surf_has_mvar" [R "st", R "dval2z", R "nf", R "f128"]
                                      , .callI64 (R "sc_d2") "tlean_surf_sync_ctx" [R "st"]
                                      , .callI64 (R "dty2") "tlean_k_infer_type" [R "st", R "dval2z", R "f128"]
                                      , .callI64 (R "ppd2") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                                      ]
                                  , .whileI64 "dfw2" [R "nbinders", R "dty2", R "dval2z"]
                                      [R "wi", R "wt", R "wv"]
                                      [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                                      (R "wg0")
                                      [R "bwi", R "bwt", R "bwv"]
                                      ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                                       , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                                       ] ++
                                       stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 380 ++
                                       [ .callI64 (R "wtyz") "tlean_surf_zonk_ctx" [R "st", R "wty", R "lwidx", R "f256_cd"]
                                       , .callI64 (R "nwt") "tlean_k_alloc_e" [R "st", R "c5", R "wtyz", R "bwt", R "c0"]
                                       , .callI64 (R "nwv") "tlean_k_alloc_e" [R "st", R "c4", R "wtyz", R "bwv", R "c0"]
                                       ])
                                      [R "bwi1", R "nwt", R "nwv"]
                                  , .ops
                                      ([ .cmpi64 (R "d2_nz") .ugt (R "dty2") (R "c0")
                                       , .cmpi64 (R "rid2_ok") .eq (R "ri_d2") (R "c1")
                                       , .cmpi64 (R "hmvd2_0") .eq (R "hmv_d2") (R "c0")
                                       , .andi1 (R "d2_m") (R "rid2_ok") (R "hmvd2_0")
                                       , .andi1 (R "d2_am") (R "d2_nz") (R "d2_m")
                                       ] ++
                                       stLoadSP (R "se_df2") S_ERR 390 ++
                                       [ .cmpi64 (R "se_df20") .eq (R "se_df2") (R "c0")
                                       , .andi1 (R "dok2") (R "d2_am") (R "se_df20")
                                       ] ++
                                       stStoreSPArr OFF_C_DEF (R "dcid") (R "c2") 400 ++
                                       stStoreSPArr OFF_C_TY (R "dcid") (.proj "dfw2" 1) 410 ++
                                       stStoreSPArr OFF_C_VAL (R "dcid") (.proj "dfw2" 2) 420 ++
                                       stStoreSPArr OFF_C_UPARAMS (R "dcid") (R "upool") 430 ++
                                       stStoreSPArr OFF_C_NPARAMS (R "dcid") (R "num_u") 440 ++
                                       [ .cmpi64 (R "d2_clt") .ult (R "dcid") (R "c2048")
                                       , .selectI64 (R "d2_sc") (R "d2_clt") (R "dcid") (R "c0")
                                       ] ++
                                       stStoreSPArr OFF_S_SYM_BINFO (R "d2_sc") (.proj "dpbi" 1) 1440 ++
                                       stStoreSPArr OFF_S_SYM_NARGS (R "d2_sc") (R "nbinders") 1450 ++
                                       [ .selectI64 (R "df_rc2") (R "dok2") (R "c1") (R "c0") ])
                                  ]
                                  (R "df_rc2")
                              ]
                              (R "r_dt2")
                              -- inductive / structure / class
                              [ .ops
                                  [ .callI64 (R "ki") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                  , .cmpi64 (R "has_it") .eq (R "ki") (R "c37")
                                  ]
                              , .ifI64 (R "ity") (R "has_it")
                                  [ .ops
                                      [ .callI64 (R "bmit") "tlean_surf_bump" [R "st"]
                                      , .callI64 (R "ityv") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                                      ]
                                  ]
                                  (R "ityv")
                                  [ .ops
                                      [ .callI64 (R "iu1") "tlean_k_alloc_u" [R "st", R "c1", R "c0", R "c0"]
                                      , .callI64 (R "it0") "tlean_k_alloc_e" [R "st", R "c1", R "iu1", R "c0", R "c0"]
                                      ]
                                  ]
                                  (R "it0")
                              , .ops
                                  [ .callI64 (R "kw") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                  , .cmpi64 (R "has_w") .eq (R "kw") (R "c16")
                                  ]
                              , .ifI64 (R "rw") (R "has_w")
                                  [ .ops [ .callI64 (R "bmw") "tlean_surf_bump" [R "st"] ] ]
                                  (R "c0") [] (R "c0")
                              , .whileI64 "inw" [R "nbinders", R "ity"]
                                  [R "wi", R "wacc"]
                                  [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                                  (R "wg0")
                                  [R "bwi", R "bwacc"]
                                  ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                                   , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                                   ] ++
                                   stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 450 ++
                                   [ .callI64 (R "nwacc") "tlean_k_alloc_e" [R "st", R "c5", R "wty", R "bwacc", R "c0"] ])
                                  [R "bwi1", R "nwacc"]
                              , .ifI64 (R "in_rc_fin") (R "is_st_cls")
                                  -- structure / class: parse fields `fname : fty`, build C.mk, check_ind, and if class emit projections
                                  [ .whileStmts "sfp" [R "c0"]
                                      [R "nfld"]
                                      [ .callI64 (R "fk0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      , .callI64 (R "fk1") "tlean_surf_peek_kind_at" [R "st", R "c1"]
                                      , .cmpi64 (R "f_id") .eq (R "fk0") (R "c1")
                                      , .cmpi64 (R "f_co") .eq (R "fk1") (R "c37")
                                      , .cmpi64 (R "f_lt") .ult (R "nfld") (R "c64")
                                      , .andi1 (R "fgo1") (R "f_id") (R "f_co")
                                      , .andi1 (R "fgo") (R "fgo1") (R "f_lt")
                                      ]
                                      (R "fgo")
                                      [R "bnf"]
                                      [ .ops
                                          (stLoadSP (R "ftidx") S_POS 1500 ++
                                           stLoadSPArr (R "fsoff") OFF_S_TOK_SOFF (R "ftidx") 1510 ++
                                           stLoadSPArr (R "fslen") OFF_S_TOK_SLEN (R "ftidx") 1520 ++
                                           [ .callI64 (R "fh") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                           , .callI64 (R "bm_fn") "tlean_surf_bump" [R "st"]
                                           , .callI64 (R "bm_fc") "tlean_surf_bump" [R "st"]
                                           , .callI64 (R "fty") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                                           ] ++
                                           stStoreSPArr OFF_S_FIELD_HASH (R "bnf") (R "fh") 1530 ++
                                           stStoreSPArr OFF_S_FIELD_TY (R "bnf") (R "fty") 1540 ++
                                           stStoreSPArr OFF_S_FIELD_SOFF (R "bnf") (R "fsoff") 1550 ++
                                           stStoreSPArr OFF_S_FIELD_SLEN (R "bnf") (R "fslen") 1560 ++
                                           [ .callI64 (R "pfl") "tlean_surf_push_loc" [R "st", R "fh", R "fty"]
                                           , .addi64 (R "bnf1") (R "bnf") (R "c1")
                                           ])
                                      ]
                                      [R "bnf1"]
                                  , .ops
                                      [ .addi64 (R "nfields") (.proj "sfp" 0) (R "c0")
                                      , .callI64 (R "sc_hd") "tlean_k_alloc_e" [R "st", R "c2", R "dcid", R "upool", R "c0"]
                                      ]
                                  -- Build return type `C param_0 ... param_{nbinders-1}` (bvar indices nfields+nbinders-1 .. nfields)
                                  , .whileI64 "mkret" [R "c0", R "sc_hd"]
                                      [R "pi", R "acc"]
                                      [ .cmpi64 (R "plt") .ult (R "pi") (R "nbinders") ]
                                      (R "plt")
                                      [R "bpi", R "bacc"]
                                      [ .subi64 (R "p_off1") (R "nbinders") (R "bpi")
                                      , .subi64 (R "p_off") (R "p_off1") (R "c1")
                                      , .addi64 (R "bv_i") (R "nfields") (R "p_off")
                                      , .callI64 (R "ebv") "tlean_k_alloc_e" [R "st", R "c0", R "bv_i", R "c0", R "c0"]
                                      , .callI64 (R "nacc") "tlean_k_alloc_e" [R "st", R "c3", R "bacc", R "ebv", R "c0"]
                                      , .addi64 (R "bpi1") (R "bpi") (R "c1")
                                      ]
                                      [R "bpi1", R "nacc"]
                                  -- Wrap nfields field Pis, then nbinders param Pis
                                  , .whileI64 "mkfp" [R "nfields", (.proj "mkret" 1)]
                                      [R "fi", R "acc"]
                                      [ .cmpi64 (R "fg0") .ugt (R "fi") (R "c0") ]
                                      (R "fg0")
                                      [R "bfi", R "bacc"]
                                      ([ .subi64 (R "bfi1") (R "bfi") (R "c1") ] ++
                                       stLoadSPArr (R "fty_f") OFF_S_FIELD_TY (R "bfi1") 1570 ++
                                       [ .callI64 (R "nacc") "tlean_k_alloc_e" [R "st", R "c5", R "fty_f", R "bacc", R "c0"] ])
                                      [R "bfi1", R "nacc"]
                                  , .whileI64 "mkpp" [R "nbinders", (.proj "mkfp" 1)]
                                      [R "wi", R "wacc"]
                                      [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                                      (R "wg0")
                                      [R "bwi", R "bwacc"]
                                      ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                                       , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                                       ] ++
                                       stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 1580 ++
                                       [ .callI64 (R "nwacc") "tlean_k_alloc_e" [R "st", R "c5", R "wty", R "bwacc", R "c0"] ])
                                      [R "bwi1", R "nwacc"]
                                  , .ops
                                      (stLoadSP (R "mk_cid") S_NEXT_CID 1600 ++
                                       [ .addi64 (R "mk_cid1") (R "mk_cid") (R "c1") ] ++
                                       stStoreSP S_NEXT_CID (R "mk_cid1") 1610 ++
                                       [ .callI64 (R "mk_h") "tlean_surf_hash_join_mk" [R "dnm"]
                                       , .callI64 (R "rmk") "tlean_surf_reg_sym" [R "st", R "mk_h", R "mk_cid", R "num_u"]
                                       , .cmpi64 (R "dc_lt") .ult (R "dcid") (R "c2048")
                                       , .selectI64 (R "sdc") (R "dc_lt") (R "dcid") (R "c0")
                                       ] ++
                                       stStoreSPArr OFF_S_CLASS_CTOR (R "sdc") (R "mk_cid") 1620 ++
                                       stStoreSPArr OFF_S_SYM_BINFO (R "sdc") (.proj "dpbi" 1) 1920 ++
                                       stStoreSPArr OFF_S_SYM_NARGS (R "sdc") (R "nbinders") 1930 ++
                                       [ .constI64 (R "c31_m") 31
                                       , .cmpi64 (R "nb_lt_m") .ult (R "nbinders") (R "c31_m")
                                       , .selectI64 (R "nb_cap_m") (R "nb_lt_m") (R "nbinders") (R "c31_m")
                                       ])
                                  -- Pack mk binfo: 1 for params 0..nbinders-1
                                  , .whileI64 "mkbi" [R "c0", R "c0"]
                                      [R "pi", R "mask"]
                                      [ .cmpi64 (R "plt") .ult (R "pi") (R "nb_cap_m") ]
                                      (R "plt")
                                      [R "bpi", R "bmask"]
                                      [ .shli64 (R "sh") (R "bpi") (R "c1")
                                      , .shli64 (R "b1s") (R "c1") (R "sh")
                                      , .ori64 (R "nmask") (R "bmask") (R "b1s")
                                      , .addi64 (R "bpi1") (R "bpi") (R "c1")
                                      ]
                                      [R "bpi1", R "nmask"]
                                  , .ops
                                      ([ .addi64 (R "mk_nargs") (R "nbinders") (R "nfields")
                                       , .cmpi64 (R "mk_clt") .ult (R "mk_cid") (R "c2048")
                                       , .selectI64 (R "smk") (R "mk_clt") (R "mk_cid") (R "c0")
                                       ] ++
                                       stStoreSPArr OFF_S_SYM_BINFO (R "smk") (.proj "mkbi" 1) 1630 ++
                                       stStoreSPArr OFF_S_SYM_NARGS (R "smk") (R "mk_nargs") 1640 ++
                                       [ .callI64 (R "scp1") "tlean_k_pool_cons" [R "st", (.proj "mkpp" 1), R "c0"]
                                       , .callI64 (R "scp2") "tlean_k_pool_cons" [R "st", R "mk_cid", R "scp1"]
                                       , .callI64 (R "pps") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                                       , .callI64 (R "siok") "tlean_k_check_ind"
                                           [R "st", R "nbinders", R "dcid", (.proj "inw" 1), R "scp2", R "upool"]
                                       , .cmpi64 (R "siok1") .eq (R "siok") (R "c1")
                                       ] ++
                                       stLoadSP (R "se_st") S_ERR 1650 ++
                                       [ .cmpi64 (R "se_st0") .eq (R "se_st") (R "c0")
                                       , .andi1 (R "st_all") (R "siok1") (R "se_st0")
                                       , .andi1 (R "do_cls_p") (R "st_all") (R "st_all")
                                       ])
                                  -- Emit field projections C.field_i for structure/class
                                  , .ifI64 (R "cls_ok") (R "do_cls_p")
                                      [ .whileI64 "slty" [R "c0", R "sc_hd"]
                                          [R "pi", R "acc"]
                                          [ .cmpi64 (R "plt") .ult (R "pi") (R "nbinders") ]
                                          (R "plt")
                                          [R "bpi", R "bacc"]
                                          [ .subi64 (R "p_off1") (R "nbinders") (R "bpi")
                                          , .subi64 (R "p_off") (R "p_off1") (R "c1")
                                          , .callI64 (R "ebv") "tlean_k_alloc_e" [R "st", R "c0", R "p_off", R "c0", R "c0"]
                                          , .callI64 (R "nacc") "tlean_k_alloc_e" [R "st", R "c3", R "bacc", R "ebv", R "c0"]
                                          , .addi64 (R "bpi1") (R "bpi") (R "c1")
                                          ]
                                          [R "bpi1", R "nacc"]
                                      , .ops [ .callI64 (R "eb0_p") "tlean_k_alloc_e" [R "st", R "c0", R "c0", R "c0", R "c0"] ]
                                      , .whileStmts "cfp" [R "c0", R "c1"]
                                          [R "fi", R "fok"]
                                          [ .cmpi64 (R "filt") .ult (R "fi") (R "nfields")
                                          , .cmpi64 (R "fok1") .eq (R "fok") (R "c1")
                                          , .andi1 (R "cfgo") (R "filt") (R "fok1")
                                          ]
                                          (R "cfgo")
                                          [R "bfi", R "bfok"]
                                          [ .ops
                                              (stLoadSPArr (R "raw_fty") OFF_S_FIELD_TY (R "bfi") 1660 ++
                                               [ .callI64 (R "fty_l") "tlean_k_e_lift" [R "st", R "raw_fty", R "bfi", R "c1", R "f32"] ])
                                          , .whileI64 "cf_inst" [R "bfi", R "fty_l"]
                                              [R "ji", R "facc"]
                                              [ .cmpi64 (R "jg0") .ugt (R "ji") (R "c0") ]
                                              (R "jg0")
                                              [R "bji", R "bfacc"]
                                              [ .subi64 (R "bji1") (R "bji") (R "c1")
                                              , .callI64 (R "pj_j") "tlean_k_alloc_e" [R "st", R "c9", R "dcid", R "bji1", R "eb0_p"]
                                              , .callI64 (R "nfacc") "tlean_k_e_inst" [R "st", R "bfacc", R "pj_j", R "c0", R "f32"]
                                              ]
                                              [R "bji1", R "nfacc"]
                                          , .ops
                                              [ .callI64 (R "pj_self") "tlean_k_alloc_e" [R "st", R "c9", R "dcid", R "bfi", R "eb0_p"]
                                              , .callI64 (R "pi_s") "tlean_k_alloc_e" [R "st", R "c5", (.proj "slty" 1), (.proj "cf_inst" 1), R "c0"]
                                              , .callI64 (R "lm_s") "tlean_k_alloc_e" [R "st", R "c4", (.proj "slty" 1), R "pj_self", R "c0"]
                                              ]
                                          , .whileI64 "cfw" [R "nbinders", R "pi_s", R "lm_s"]
                                              [R "wi", R "wt", R "wv"]
                                              [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                                              (R "wg0")
                                              [R "bwi", R "bwt", R "bwv"]
                                              ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                                               , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                                               ] ++
                                               stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 1670 ++
                                               [ .callI64 (R "nwt") "tlean_k_alloc_e" [R "st", R "c5", R "wty", R "bwt", R "c0"]
                                               , .callI64 (R "nwv") "tlean_k_alloc_e" [R "st", R "c4", R "wty", R "bwv", R "c0"]
                                               ])
                                              [R "bwi1", R "nwt", R "nwv"]
                                          , .ops
                                              ([ .callI64 (R "fvty") "tlean_k_infer_type" [R "st", (.proj "cfw" 2), R "f128"]
                                               , .callI64 (R "fdeq") "tlean_k_is_def_eq" [R "st", R "fvty", (.proj "cfw" 1), R "f256_cd"]
                                               , .cmpi64 (R "fv_ok") .ugt (R "fvty") (R "c0")
                                               , .cmpi64 (R "fd_ok") .eq (R "fdeq") (R "c1")
                                               , .andi1 (R "f_both") (R "fv_ok") (R "fd_ok")
                                               ] ++
                                               stLoadSP (R "fcid") S_NEXT_CID 1680 ++
                                               [ .addi64 (R "fcid1") (R "fcid") (R "c1") ] ++
                                               stStoreSP S_NEXT_CID (R "fcid1") 1690)
                                          , .ifI64 (R "nfok") (R "f_both")
                                              [ .ops
                                                  (stStoreSPArr OFF_C_DEF (R "fcid") (R "c2") 1700 ++
                                                   stStoreSPArr OFF_C_TY (R "fcid") (.proj "cfw" 1) 1710 ++
                                                   stStoreSPArr OFF_C_VAL (R "fcid") (.proj "cfw" 2) 1720 ++
                                                   stStoreSPArr OFF_C_UPARAMS (R "fcid") (R "upool") 1730 ++
                                                   stStoreSPArr OFF_C_NPARAMS (R "fcid") (R "num_u") 1740 ++
                                                   stLoadSPArr (R "fso") OFF_S_FIELD_SOFF (R "bfi") 1750 ++
                                                   stLoadSPArr (R "fsl") OFF_S_FIELD_SLEN (R "bfi") 1760 ++
                                                   [ .callI64 (R "fjh") "tlean_surf_hash_join" [R "st", R "dnm", R "fso", R "fsl"]
                                                   , .callI64 (R "rfj") "tlean_surf_reg_sym" [R "st", R "fjh", R "fcid", R "num_u"]
                                                   , .shli64 (R "sh_self") (R "nbinders") (R "c1")
                                                   , .selectI64 (R "self_bi_v") (R "is_cls") (R "c2") (R "c0")
                                                   , .shli64 (R "bi_self") (R "self_bi_v") (R "sh_self")
                                                   , .ori64 (R "fbinfo") (.proj "mkbi" 1) (R "bi_self")
                                                   , .addi64 (R "fnargs") (R "nbinders") (R "c1")
                                                   , .cmpi64 (R "f_clt") .ult (R "fcid") (R "c2048")
                                                   , .selectI64 (R "sfc") (R "f_clt") (R "fcid") (R "c0")
                                                   ] ++
                                                   stStoreSPArr OFF_S_SYM_BINFO (R "sfc") (R "fbinfo") 1770 ++
                                                   stStoreSPArr OFF_S_SYM_NARGS (R "sfc") (R "fnargs") 1780)
                                              ]
                                              (R "c1")
                                              []
                                              (R "c0")
                                          , .ops [ .addi64 (R "bfi1") (R "bfi") (R "c1") ]
                                          ]
                                          [R "bfi1", R "nfok"]
                                      ]
                                      (.proj "cfp" 1)
                                      [ .ops [ .selectI64 (R "st_rc") (R "st_all") (R "c1") (R "c0") ] ]
                                      (R "st_rc")
                                  ]
                                  (R "cls_ok")
                                  -- inductive: existing | ctor : ... loop
                                  [ .whileStmts "ct" [R "c0", R "c0"]
                                      [R "nc", R "cpool"]
                                      [ .callI64 (R "kct") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      , .cmpi64 (R "is_pi") .eq (R "kct") (R "c47")
                                      , .cmpi64 (R "clt") .ult (R "nc") (R "c64")
                                      , .andi1 (R "cgo") (R "is_pi") (R "clt")
                                      ]
                                      (R "cgo")
                                      [R "bnc", R "bcp"]
                                      [ .ops
                                          [ .callI64 (R "bmct") "tlean_surf_bump" [R "st"]
                                          , .callI64 (R "cnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                          , .callI64 (R "excn") "tlean_surf_expect" [R "st", R "c1"]
                                          , .callI64 (R "excc") "tlean_surf_expect" [R "st", R "c37"]
                                          , .callI64 (R "cty") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                                          ]
                                      , .whileI64 "ctw" [R "nbinders", R "cty"]
                                          [R "wi", R "wacc"]
                                          [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                                          (R "wg0")
                                          [R "bwi", R "bwacc"]
                                          ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                                           , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                                           ] ++
                                           stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 460 ++
                                           [ .callI64 (R "nwacc") "tlean_k_alloc_e" [R "st", R "c5", R "wty", R "bwacc", R "c0"] ])
                                          [R "bwi1", R "nwacc"]
                                      , .ops
                                          (stLoadSP (R "ccid") S_NEXT_CID 470 ++
                                           [ .addi64 (R "ccid1") (R "ccid") (R "c1") ] ++
                                           stStoreSP S_NEXT_CID (R "ccid1") 480 ++
                                           [ .callI64 (R "cp1") "tlean_k_pool_cons" [R "st", (.proj "ctw" 1), R "bcp"]
                                           , .callI64 (R "cp2") "tlean_k_pool_cons" [R "st", R "ccid", R "cp1"]
                                           , .addi64 (R "bnc1") (R "bnc") (R "c1")
                                           ])
                                      ]
                                      [R "bnc1", R "cp2"]
                                  , .ops
                                      ([ .callI64 (R "ppi") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                                       , .callI64 (R "iok") "tlean_k_check_ind"
                                           [R "st", R "nbinders", R "dcid", (.proj "inw" 1), (.proj "ct" 1), R "upool"]
                                       , .cmpi64 (R "iok1") .eq (R "iok") (R "c1")
                                       ] ++
                                       stLoadSP (R "se_in") S_ERR 490 ++
                                       [ .cmpi64 (R "se_in0") .eq (R "se_in") (R "c0")
                                       , .andi1 (R "iall") (R "iok1") (R "se_in0")
                                       , .selectI64 (R "in_rc") (R "iall") (R "c1") (R "c0")
                                       ])
                                  ]
                                  (R "in_rc")
                              ]
                              (R "in_rc_fin")
                          ]
                          (R "r_dt")
                      , .ops (stStoreSP S_NUNIV (R "saved_nuniv") 500)
                      ]
                      (R "d_ok")
                  ]
                  (R "r_dup")
                  [ .ifI64 (R "r_meta") (R "is_meta")
                      [ .ops [ .callI64 (R "bm_mt") "tlean_surf_bump" [R "st"] ]
                      , .whileI64 "skmt" [R "c0"]
                          [R "mcnt"]
                          [ .callI64 (R "mtk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                          , .callI64 (R "mtv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                          , .cmpi64 (R "mt_eof") .eq (R "mtk") (R "c0")
                          , .cmpi64 (R "mt10") .eq (R "mtk") (R "c10")
                          , .cmpi64 (R "mt11") .eq (R "mtk") (R "c11")
                          , .cmpi64 (R "mt12") .eq (R "mtk") (R "c12")
                          , .cmpi64 (R "mt13") .eq (R "mtk") (R "c13")
                          , .cmpi64 (R "mt14") .eq (R "mtk") (R "c14")
                          , .cmpi64 (R "mt15") .eq (R "mtk") (R "c15")
                          , .cmpi64 (R "mt25") .eq (R "mtk") (R "c25")
                          , .cmpi64 (R "mt50") .eq (R "mtk") (R "c50")
                          , .cmpi64 (R "mt51") .eq (R "mtk") (R "c51")
                          , .cmpi64 (R "mt52") .eq (R "mtk") (R "c52")
                          , .cmpi64 (R "mt53") .eq (R "mtk") (R "c53")
                          , .cmpi64 (R "mt54") .eq (R "mtk") (R "c54_d")
                          , .constI64 (R "c55_mt") 55
                          , .cmpi64 (R "mt55") .eq (R "mtk") (R "c55_mt")
                          , .cmpi64 (R "mt60") .eq (R "mtk") (R "c60")
                          , .cmpi64 (R "mt77") .eq (R "mtk") (R "c77")
                          , .cmpi64 (R "mt78") .eq (R "mtk") (R "c78")
                          , .cmpi64 (R "mt79") .eq (R "mtk") (R "c79")
                          , .cmpi64 (R "mt_id") .eq (R "mtk") (R "c1")
                          , .cmpi64 (R "mt_nc") .eq (R "mtv") (R "h_noncomp")
                          , .cmpi64 (R "mt_vr") .eq (R "mtv") (R "h_var")
                          , .cmpi64 (R "mt_at") .eq (R "mtv") (R "h_attr")
                          , .cmpi64 (R "mt_rc") .eq (R "mtv") (R "h_runcmd")
                          , .ori1 (R "mt_i1") (R "mt_nc") (R "mt_vr")
                          , .ori1 (R "mt_i2") (R "mt_at") (R "mt_rc")
                          , .ori1 (R "mt_i3") (R "mt_i1") (R "mt_i2")
                          , .andi1 (R "mt_kw") (R "mt_id") (R "mt_i3")
                          , .ori1 (R "mt_s1") (R "mt_eof") (R "mt10")
                          , .ori1 (R "mt_s2") (R "mt11") (R "mt12")
                          , .ori1 (R "mt_s3") (R "mt13") (R "mt14")
                          , .ori1 (R "mt_s4") (R "mt15") (R "mt25")
                          , .ori1 (R "mt_s5") (R "mt50") (R "mt51")
                          , .ori1 (R "mt_s6") (R "mt52") (R "mt53")
                          , .ori1 (R "mt_s7") (R "mt54") (R "mt55")
                          , .ori1 (R "mt_s8") (R "mt60") (R "mt77")
                          , .ori1 (R "mt_s9") (R "mt78") (R "mt79")
                          , .ori1 (R "mt_a1") (R "mt_s1") (R "mt_s2")
                          , .ori1 (R "mt_a2") (R "mt_s3") (R "mt_s4")
                          , .ori1 (R "mt_a3") (R "mt_s5") (R "mt_s6")
                          , .ori1 (R "mt_a4") (R "mt_s7") (R "mt_s8")
                          , .ori1 (R "mt_b1") (R "mt_a1") (R "mt_a2")
                          , .ori1 (R "mt_b2") (R "mt_a3") (R "mt_a4")
                          , .ori1 (R "mt_b3") (R "mt_s9") (R "mt_kw")
                          , .ori1 (R "mt_c1") (R "mt_b1") (R "mt_b2")
                          , .ori1 (R "mt_stop") (R "mt_c1") (R "mt_b3")
                          , .selectI64 (R "mt_stop64") (R "mt_stop") (R "c1") (R "c0")
                          , .cmpi64 (R "mt_go0") .eq (R "mt_stop64") (R "c0")
                          , .constI64 (R "c4096_mt") 4096
                          , .cmpi64 (R "mt_lt") .ult (R "mcnt") (R "c4096_mt")
                          , .andi1 (R "mt_go") (R "mt_go0") (R "mt_lt")
                          ]
                          (R "mt_go")
                          [R "bmcnt"]
                          [ .callI64 (R "bm_skm") "tlean_surf_bump" [R "st"]
                          , .addi64 (R "bmcnt1") (R "bmcnt") (R "c1")
                          ]
                          [R "bmcnt1"]
                      ]
                      (R "c1")
                      [ .ops (stStoreSP S_ERR (R "c1") 510) ]
                      (R "c0")
                  ]
                  (R "r_meta")
              ]
              (R "r_dc")
                  ]
                  (R "r_var_d")
                  ]
                  (R "r_in_d")
          ]
          (R "r_ck")
          ]
          (R "r_un")
          ]
          (R "r_esc")
          ]
          (R "r_nso")
          ]
          (R "r_so")
      , .ops
          (stLoadSP (R "cur_oi") S_OPEN_IN_ACTIVE 1870 ++
           [ .cmpi64 (R "woi_e") .eq (R "was_oi") (R "c1")
           , .cmpi64 (R "coi_0") .eq (R "cur_oi") (R "c0")
           , .andi1 (R "do_rst_oi") (R "woi_e") (R "coi_0")
           ])
      , .ifI64 (R "r_rst_oi") (R "do_rst_oi")
          [ .ops (stStoreSP S_NOPEN (R "sav_oi") 1873) ]
          (R "c1") [] (R "c0")
      ]
  }

/-- `@tlean_surf_add_inc_dir(%st, %dir_ptr, %dir_len) -> i64` -/
def lowerSurfAddIncDir : MLIRFunc :=
  { name := "tlean_surf_add_inc_dir"
  , params := [(R "st", .ptr), (R "dir_ptr", .ptr), (R "dir_len", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "done"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "cap") S_INC_CAP
           , .constI64 (R "bcap1") (S_INC_BCAP + 1)
           ] ++
           stLoadSP (R "cnt") S_INC_CNT 10 ++
           stLoadSP (R "blen") S_INC_BLEN 20 ++
           [ .addi64 (R "nblen") (R "blen") (R "dir_len")
           , .cmpi64 (R "ok1") .ult (R "cnt") (R "cap")
           , .cmpi64 (R "ok2") .ult (R "nblen") (R "bcap1")
           , .cmpi64 (R "ok3") .ugt (R "dir_len") (R "c0")
           , .andi1 (R "ok12") (R "ok1") (R "ok2")
           , .andi1 (R "ok") (R "ok12") (R "ok3")
           ])
      , .ifI64 (R "done") (R "ok")
          [ .whileI64 "cp" [R "c0"]
              [R "i"]
              [ .cmpi64 (R "lt") .ult (R "i") (R "dir_len") ]
              (R "lt")
              [R "bi"]
              ([ .gepI8 (R "dp") (R "dir_ptr") (R "bi")
               , .loadI8Ptr (R "ch8") (R "dp")
               , .extui8to64 (R "ch") (R "ch8")
               , .addi64 (R "dst") (R "blen") (R "bi")
               ] ++
               stStoreSPArr OFF_S_INC_BUF (R "dst") (R "ch") 30 ++
               [ .addi64 (R "bi1") (R "bi") (R "c1") ])
              [R "bi1"]
          , .ops
              (stStoreSPArr OFF_S_INC_OFF (R "cnt") (R "blen") 40 ++
               stStoreSPArr OFF_S_INC_LEN (R "cnt") (R "dir_len") 50 ++
               [ .addi64 (R "cnt1") (R "cnt") (R "c1") ] ++
               stStoreSP S_INC_CNT (R "cnt1") 60 ++
               stStoreSP S_INC_BLEN (R "nblen") 70)
          ]
          (R "c1")
          []
          (R "c0")
      ]
  }

/-- `@tlean_surf_add_inc_cstr(%st, %cstr) -> i64` -/
def lowerSurfAddIncCstr : MLIRFunc :=
  { name := "tlean_surf_add_inc_cstr"
  , params := [(R "st", .ptr), (R "cstr", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "rc"
  , stmts :=
      [ .ops [ .constI64 (R "c0") 0, .constI64 (R "c1") 1, .constI64 (R "c1024") 1024 ]
      , .whileI64 "sl" [R "c0"]
          [R "i"]
          [ .gepI8 (R "p") (R "cstr") (R "i")
          , .loadI8Ptr (R "b8") (R "p")
          , .extui8to64 (R "b") (R "b8")
          , .cmpi64 (R "nz") .ugt (R "b") (R "c0")
          , .cmpi64 (R "lt") .ult (R "i") (R "c1024")
          , .andi1 (R "go") (R "nz") (R "lt")
          ]
          (R "go")
          [R "bi"]
          [ .addi64 (R "bi1") (R "bi") (R "c1") ]
          [R "bi1"]
      , .ops [ .callI64 (R "rc") "tlean_surf_add_inc_dir" [R "st", R "cstr", (.proj "sl" 0)] ]
      ]
  }

/-- `@tlean_surf_reg_parent_dir(%st, %path) -> i64` -/
def lowerSurfRegParentDir : MLIRFunc :=
  { name := "tlean_surf_reg_parent_dir"
  , params := [(R "st", .ptr), (R "path", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "rc"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c46") 46
          , .constI64 (R "c47") 47
          , .constI64 (R "c1024") 1024
          ]
      , .whileI64 "ps" [R "c0", R "c0"]
          [R "i", R "last"]
          [ .gepI8 (R "p") (R "path") (R "i")
          , .loadI8Ptr (R "b8") (R "p")
          , .extui8to64 (R "b") (R "b8")
          , .cmpi64 (R "nz") .ugt (R "b") (R "c0")
          , .cmpi64 (R "lt") .ult (R "i") (R "c1024")
          , .andi1 (R "go") (R "nz") (R "lt")
          ]
          (R "go")
          [R "bi", R "blast"]
          [ .gepI8 (R "bp") (R "path") (R "bi")
          , .loadI8Ptr (R "bb8") (R "bp")
          , .extui8to64 (R "bb") (R "bb8")
          , .cmpi64 (R "issl") .eq (R "bb") (R "c47")
          , .selectI64 (R "nlast") (R "issl") (R "bi") (R "blast")
          , .addi64 (R "bi1") (R "bi") (R "c1")
          ]
          [R "bi1", R "nlast"]
      , .ops [ .cmpi64 (R "has_sl") .ugt (.proj "ps" 1) (R "c0") ]
      , .ifI64 (R "rc") (R "has_sl")
          [ .ops [ .callI64 (R "r1") "tlean_surf_add_inc_dir" [R "st", R "path", (.proj "ps" 1)] ] ]
          (R "r1")
          [ .ops
              [ .callExtern (R "dotp") "calloc" [R "c1", R "c1"] [.i64, .i64] .ptr
              , .trunci64to8 (R "d8") (R "c46")
              , .storeI8Ptr (R "d8") (R "dotp")
              , .callI64 (R "r2") "tlean_surf_add_inc_dir" [R "st", R "dotp", R "c1"]
              , .callVoidExtern "free" [R "dotp"] [.ptr]
              ]
          ]
          (R "r2")
      ]
  }

/-- `@tlean_surf_import_mod(%st, %mh, %soff, %slen) -> i64` (1=ok, 0=err) -/
def lowerSurfImportMod : MLIRFunc :=
  { name := "tlean_surf_import_mod"
  , params := [(R "st", .ptr), (R "mh", .i64), (R "soff", .i64), (R "slen", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c32") 32
           , .constI64 (R "c46") 46
           , .constI64 (R "c47") 47
           , .constI64 (R "c97") 97
           , .constI64 (R "c101") 101
           , .constI64 (R "c108") 108
           , .constI64 (R "c110") 110
           , .constI64 (R "c1024") 1024
           , .constI64 (R "sourceLimit") (surfaceSourceBytes + 1)
           , .constI64 (R "imp_cap") S_IMP_CAP
           , .constI64 (R "imp_max_dep") S_IMP_MAX_DEPTH
           , .callI64 (R "ist_lu") "tlean_surf_imp_lookup" [R "st", R "mh"]
           ] ++
           stLoadSP (R "icnt") S_IMP_CNT 10 ++
           stLoadSP (R "dep") S_IMP_DEPTH 20)
      , .ops
          [ .cmpi64 (R "is_done") .eq (R "ist_lu") (R "c2") ]
      , .ifI64 (R "res") (R "is_done")
          []
          (R "c1")
          [ .ops
              [ .cmpi64 (R "dok") .ult (R "dep") (R "imp_max_dep")
              , .cmpi64 (R "cok") .ult (R "icnt") (R "imp_cap")
              , .cmpi64 (R "ncyc") .eq (R "ist_lu") (R "c0")
              , .andi1 (R "g1") (R "dok") (R "cok")
              , .andi1 (R "can_load") (R "g1") (R "ncyc")
              ]
          , .ifI64 (R "r_load") (R "can_load")
              [ .ops
                  (stStoreSPArr OFF_S_IMP_HASH (R "icnt") (R "mh") 50 ++
                   stStoreSPArr OFF_S_IMP_STATE (R "icnt") (R "c1") 60 ++
                   [ .callI64 (R "ins_ok") "tlean_surf_imp_insert" [R "st", R "mh", R "icnt"]
                   , .addi64 (R "icnt1") (R "icnt") (R "c1")
                   ] ++
                   stStoreSP S_IMP_CNT (R "icnt1") 70 ++
                   [ .callExtern (R "pbuf") "calloc" [R "c1024", R "c1"] [.i64, .i64] .ptr ] ++
                   stLoadSP (R "ninc") S_INC_CNT 80 ++
                   [ .nullPtr (R "np")
                   , .addrOf (R "p_rb") "str_rb"
                   ])
              , .whileStmts "si" [R "c0", R "c0"]
                  [R "ii", R "fnd"]
                  [ .cmpi64 (R "ilt") .ult (R "ii") (R "ninc")
                  , .cmpi64 (R "nf0") .eq (R "fnd") (R "c0")
                  , .andi1 (R "sgo") (R "ilt") (R "nf0")
                  ]
                  (R "sgo")
                  [R "bii", R "bfnd"]
                  [ .ops
                      (stLoadSPArr (R "ioff") OFF_S_INC_OFF (R "bii") 90 ++
                       stLoadSPArr (R "ilen") OFF_S_INC_LEN (R "bii") 100)
                  , .whileI64 "cdir" [R "c0"]
                      [R "j"]
                      [ .cmpi64 (R "jlt") .ult (R "j") (R "ilen") ]
                      (R "jlt")
                      [R "bj"]
                      ([ .addi64 (R "sidx") (R "ioff") (R "bj") ] ++
                       stLoadSPArr (R "ch") OFF_S_INC_BUF (R "sidx") 110 ++
                       [ .trunci64to8 (R "ch8") (R "ch")
                       , .gepI8 (R "wp") (R "pbuf") (R "bj")
                       , .storeI8Ptr (R "ch8") (R "wp")
                       , .addi64 (R "bj1") (R "bj") (R "c1")
                       ])
                      [R "bj1"]
                  , .ops
                      [ .trunci64to8 (R "sl8") (R "c47")
                      , .gepI8 (R "slp") (R "pbuf") (R "ilen")
                      , .storeI8Ptr (R "sl8") (R "slp")
                      , .addi64 (R "moff") (R "ilen") (R "c1")
                      ]
                  , .whileI64 "cmod" [R "c0"]
                      [R "k"]
                      [ .cmpi64 (R "klt") .ult (R "k") (R "slen") ]
                      (R "klt")
                      [R "bk"]
                      ([ .addi64 (R "midx") (R "soff") (R "bk") ] ++
                       stLoadSPArr (R "mch") OFF_S_STR_BUF (R "midx") 120 ++
                       [ .cmpi64 (R "is_dt") .eq (R "mch") (R "c46")
                       , .selectI64 (R "mch2") (R "is_dt") (R "c47") (R "mch")
                       , .trunci64to8 (R "mch8") (R "mch2")
                       , .addi64 (R "dstk") (R "moff") (R "bk")
                       , .gepI8 (R "mwp") (R "pbuf") (R "dstk")
                       , .storeI8Ptr (R "mch8") (R "mwp")
                       , .addi64 (R "bk1") (R "bk") (R "c1")
                       ])
                      [R "bk1"]
                  , .ops
                      [ .addi64 (R "eoff") (R "moff") (R "slen")
                      , .trunci64to8 (R "b46_8") (R "c46")
                      , .trunci64to8 (R "b108_8") (R "c108")
                      , .trunci64to8 (R "b101_8") (R "c101")
                      , .trunci64to8 (R "b97_8") (R "c97")
                      , .trunci64to8 (R "b110_8") (R "c110")
                      , .trunci64to8 (R "b0_8") (R "c0")
                      , .gepI8 (R "ep0") (R "pbuf") (R "eoff")
                      , .storeI8Ptr (R "b46_8") (R "ep0")
                      , .addi64 (R "eo1") (R "eoff") (R "c1")
                      , .gepI8 (R "ep1") (R "pbuf") (R "eo1")
                      , .storeI8Ptr (R "b108_8") (R "ep1")
                      , .addi64 (R "eo2") (R "eoff") (R "c2")
                      , .gepI8 (R "ep2") (R "pbuf") (R "eo2")
                      , .storeI8Ptr (R "b101_8") (R "ep2")
                      , .constI64 (R "c3") 3
                      , .constI64 (R "c4") 4
                      , .constI64 (R "c5") 5
                      , .addi64 (R "eo3") (R "eoff") (R "c3")
                      , .gepI8 (R "ep3") (R "pbuf") (R "eo3")
                      , .storeI8Ptr (R "b97_8") (R "ep3")
                      , .addi64 (R "eo4") (R "eoff") (R "c4")
                      , .gepI8 (R "ep4") (R "pbuf") (R "eo4")
                      , .storeI8Ptr (R "b110_8") (R "ep4")
                      , .addi64 (R "eo5") (R "eoff") (R "c5")
                      , .gepI8 (R "ep5") (R "pbuf") (R "eo5")
                      , .storeI8Ptr (R "b0_8") (R "ep5")
                      , .callExtern (R "nfp") "fopen" [R "pbuf", R "p_rb"] [.ptr, .ptr] .ptr
                      , .ptrEq (R "nfp_null") (R "nfp") (R "np")
                      ]
                  , .ifI64 (R "got_f") (R "nfp_null")
                      []
                      (R "c0")
                      [ .ops [ .callExtern (R "cl0") "fclose" [R "nfp"] [.ptr] .i32 ] ]
                      (R "c1")
                  , .ops [ .addi64 (R "bii1") (R "bii") (R "c1") ]
                  ]
                  [R "bii1", R "got_f"]
              , .ops
                  [ .cmpi64 (R "not_fnd") .eq (.proj "si" 1) (R "c0") ]
              , .ifI64 (R "r_fnd") (R "not_fnd")
                  [ .whileStmts "si_ol" [R "c0", R "c0"]
                      [R "oi", R "ofnd"]
                      [ .cmpi64 (R "oilt") .ult (R "oi") (R "ninc")
                      , .cmpi64 (R "onf0") .eq (R "ofnd") (R "c0")
                      , .andi1 (R "osgo") (R "oilt") (R "onf0")
                      ]
                      (R "osgo")
                      [R "boi", R "bofnd"]
                      [ .ops
                          (stLoadSPArr (R "oioff") OFF_S_INC_OFF (R "boi") 310 ++
                           stLoadSPArr (R "oilen") OFF_S_INC_LEN (R "boi") 320)
                      , .whileI64 "ocdir" [R "c0"]
                          [R "oj"]
                          [ .cmpi64 (R "ojlt") .ult (R "oj") (R "oilen") ]
                          (R "ojlt")
                          [R "boj"]
                          ([ .addi64 (R "osidx") (R "oioff") (R "boj") ] ++
                           stLoadSPArr (R "och") OFF_S_INC_BUF (R "osidx") 330 ++
                           [ .trunci64to8 (R "och8") (R "och")
                           , .gepI8 (R "owp") (R "pbuf") (R "boj")
                           , .storeI8Ptr (R "och8") (R "owp")
                           , .addi64 (R "boj1") (R "boj") (R "c1")
                           ])
                          [R "boj1"]
                      , .ops
                          [ .trunci64to8 (R "osl8") (R "c47")
                          , .gepI8 (R "oslp") (R "pbuf") (R "oilen")
                          , .storeI8Ptr (R "osl8") (R "oslp")
                          , .addi64 (R "omoff") (R "oilen") (R "c1")
                          ]
                      , .whileI64 "ocmod" [R "c0"]
                          [R "ok"]
                          [ .cmpi64 (R "oklt") .ult (R "ok") (R "slen") ]
                          (R "oklt")
                          [R "bok"]
                          ([ .addi64 (R "omidx") (R "soff") (R "bok") ] ++
                           stLoadSPArr (R "omch") OFF_S_STR_BUF (R "omidx") 340 ++
                           [ .cmpi64 (R "ois_dt") .eq (R "omch") (R "c46")
                           , .selectI64 (R "omch2") (R "ois_dt") (R "c47") (R "omch")
                           , .trunci64to8 (R "omch8") (R "omch2")
                           , .addi64 (R "odstk") (R "omoff") (R "bok")
                           , .gepI8 (R "omwp") (R "pbuf") (R "odstk")
                           , .storeI8Ptr (R "omch8") (R "omwp")
                           , .addi64 (R "bok1") (R "bok") (R "c1")
                           ])
                          [R "bok1"]
                      , .ops
                          [ .addi64 (R "oeoff") (R "omoff") (R "slen")
                          , .constI64 (R "oc3") 3
                          , .constI64 (R "oc4") 4
                          , .constI64 (R "oc5") 5
                          , .constI64 (R "oc6") 6
                          , .constI64 (R "c111") 111
                          , .trunci64to8 (R "ob46") (R "c46")
                          , .trunci64to8 (R "ob111") (R "c111")
                          , .trunci64to8 (R "ob108") (R "c108")
                          , .trunci64to8 (R "ob101") (R "c101")
                          , .trunci64to8 (R "ob97") (R "c97")
                          , .trunci64to8 (R "ob110") (R "c110")
                          , .trunci64to8 (R "ob0") (R "c0")
                          , .gepI8 (R "oep0") (R "pbuf") (R "oeoff")
                          , .storeI8Ptr (R "ob46") (R "oep0")
                          , .addi64 (R "oeo1") (R "oeoff") (R "c1")
                          , .gepI8 (R "oep1") (R "pbuf") (R "oeo1")
                          , .storeI8Ptr (R "ob111") (R "oep1")
                          , .addi64 (R "oeo2") (R "oeoff") (R "c2")
                          , .gepI8 (R "oep2") (R "pbuf") (R "oeo2")
                          , .storeI8Ptr (R "ob108") (R "oep2")
                          , .addi64 (R "oeo3") (R "oeoff") (R "oc3")
                          , .gepI8 (R "oep3") (R "pbuf") (R "oeo3")
                          , .storeI8Ptr (R "ob101") (R "oep3")
                          , .addi64 (R "oeo4") (R "oeoff") (R "oc4")
                          , .gepI8 (R "oep4") (R "pbuf") (R "oeo4")
                          , .storeI8Ptr (R "ob97") (R "oep4")
                          , .addi64 (R "oeo5") (R "oeoff") (R "oc5")
                          , .gepI8 (R "oep5") (R "pbuf") (R "oeo5")
                          , .storeI8Ptr (R "ob110") (R "oep5")
                          , .addi64 (R "oeo6") (R "oeoff") (R "oc6")
                          , .gepI8 (R "oep6") (R "pbuf") (R "oeo6")
                          , .storeI8Ptr (R "ob0") (R "oep6")
                          , .callExtern (R "ofp") "fopen" [R "pbuf", R "p_rb"] [.ptr, .ptr] .ptr
                          , .ptrEq (R "ofp_null") (R "ofp") (R "np")
                          ]
                      , .ifI64 (R "ogot") (R "ofp_null")
                          [] (R "c0") [ .ops [ .callExtern (R "ocl0") "fclose" [R "ofp"] [.ptr] .i32 ] ] (R "c1")
                      , .ops [ .addi64 (R "boi1") (R "boi") (R "c1") ]
                      ]
                      [R "boi1", R "ogot"]
                  , .ops [ .cmpi64 (R "has_ol") .eq (.proj "si_ol" 1) (R "c1") ]
                  , .ifI64 (R "r_ol") (R "has_ol")
                      [ .ops
                          [ .callI64 (R "ol_ok") "tlean_olean_load_into_surf" [R "st", R "pbuf"]
                          , .callVoidExtern "free" [R "pbuf"] [.ptr]
                          , .cmpi64 (R "ol_1") .eq (R "ol_ok") (R "c1")
                          ]
                      , .ifI64 (R "r_ol2") (R "ol_1")
                          [ .ops (stStoreSPArr OFF_S_IMP_STATE (R "icnt") (R "c2") 350) ]
                          (R "c1")
                          [ .ops (stStoreSP S_ERR (R "c1") 360) ]
                          (R "c0")
                      ]
                      (R "r_ol2")
                      [ .ops
                          ([ .callVoidExtern "free" [R "pbuf"] [.ptr] ] ++
                           stStoreSP S_ERR (R "c1") 130)
                      ]
                      (R "c0")
                  ]
                  (R "r_ol")
                  [ .ops
                      [ .callExtern (R "fp_open") "fopen" [R "pbuf", R "p_rb"] [.ptr, .ptr] .ptr
                      , .callExtern (R "fbuf") "calloc" [R "sourceLimit", R "c1"] [.i64, .i64] .ptr
                      ]
                  , .whileStmts "frd" [R "c0", R "c0"]
                      [R "flen", R "feof"]
                      [ .cmpi64 (R "fltb") .ult (R "flen") (R "sourceLimit")
                      , .cmpi64 (R "fe0") .eq (R "feof") (R "c0")
                      , .andi1 (R "fgo") (R "fltb") (R "fe0")
                      ]
                      (R "fgo")
                      [R "bflen", R "bfeof"]
                      [ .ops
                          [ .callExtern (R "gf") "fgetc" [R "fp_open"] [.ptr] .i32
                          , .extsi32to64 (R "gf64") (R "gf")
                          , .cmpi64 (R "f_eof") .slt (R "gf64") (R "c0")
                          , .trunci64to8 (R "ch8f") (R "gf64")
                          , .selectI64 (R "wfidx") (R "f_eof") (R "c0") (R "bflen")
                          , .gepI8 (R "wfp") (R "fbuf") (R "wfidx")
                          ]
                      , .ifI64 (R "wf_d") (R "f_eof")
                          [] (R "c0") [ .ops [ .storeI8Ptr (R "ch8f") (R "wfp") ] ] (R "c0")
                      , .ops
                          [ .addi64 (R "bflen1") (R "bflen") (R "c1")
                          , .selectI64 (R "nflen") (R "f_eof") (R "bflen") (R "bflen1")
                          , .selectI64 (R "nfeof") (R "f_eof") (R "c1") (R "c0")
                          ]
                      ]
                      [R "nflen", R "nfeof"]
                  , .ops
                      ([ .callExtern (R "cl") "fclose" [R "fp_open"] [.ptr] .i32 ] ++
                       stLoadSP (R "sv_base") S_TOK_BASE 140 ++
                       stLoadSP (R "sv_nt") S_NTOKS 150 ++
                       stLoadSP (R "sv_pos") S_POS 160 ++
                       stLoadSP (R "sv_str") S_STR_LEN 1880 ++
                       stLoadSP (R "sv_nop") S_NOPEN 1883 ++
                       stLoadSP (R "savedDepth") S_NS_DEPTH 4300 ++
                       stLoadSP (R "savedBase") S_NS_BASE 4310 ++
                       stStoreSP S_NS_BASE (R "savedDepth") 4320 ++
                       stLoadSP (R "sv_oia") S_OPEN_IN_ACTIVE 1886 ++
                       stLoadSP (R "sv_ois") S_OPEN_IN_SAVED 1889 ++
                       stStoreSP S_NOPEN (R "c0") 1892 ++
                       stStoreSP S_OPEN_IN_ACTIVE (R "c0") 1895 ++
                       stStoreSP S_OPEN_IN_SAVED (R "c0") 1898 ++
                       [ .addi64 (R "dep1") (R "dep") (R "c1") ] ++
                       stStoreSP S_IMP_DEPTH (R "dep1") 170 ++
                       stStoreSP S_TOK_BASE (R "sv_nt") 180 ++
                       [ .callI64 (R "lx_ok") "tlean_surf_lex" [R "st", R "fbuf", (.proj "frd" 0)]
                       , .callVoidExtern "free" [R "fbuf"] [.ptr]
                       , .cmpi64 (R "lexed") .eq (R "lx_ok") (R "c1")
                       , .cmpi64 (R "complete") .eq (.proj "frd" 1) (R "c1")
                       , .andi1 (R "lx1") (R "lexed") (R "complete")
                       ])
                  , .ifI64 (R "r_lx") (R "lx1")
                      [ .ops (stStoreSP S_POS (R "sv_nt") 190)
                      , .whileStmts "mdc" [R "c0"]
                          [R "derr"]
                          (stLoadSP (R "mpos") S_POS 200 ++
                           stLoadSP (R "mnt") S_NTOKS 210 ++
                           stLoadSP (R "mse") S_ERR 220 ++
                           [ .cmpi64 (R "mplt") .ult (R "mpos") (R "mnt")
                           , .cmpi64 (R "me0") .eq (R "mse") (R "c0")
                           , .cmpi64 (R "md0") .eq (R "derr") (R "c0")
                           , .andi1 (R "mg1") (R "mplt") (R "me0")
                           , .andi1 (R "mgo") (R "mg1") (R "md0")
                           ])
                          (R "mgo")
                          [R "bderr"]
                          [ .ops
                              [ .callI64 (R "mdok") "tlean_surf_check_decl" [R "st"]
                              , .cmpi64 (R "mdok1") .eq (R "mdok") (R "c1")
                              , .selectI64 (R "mnderr") (R "mdok1") (R "c0") (R "c1")
                              ]
                          ]
                          [R "mnderr"]
                      , .ops
                          (stLoadSP (R "mse_f") S_ERR 230 ++
                           [ .cmpi64 (R "mse0") .eq (R "mse_f") (R "c0")
                           , .cmpi64 (R "mde0") .eq ((.proj "mdc" 0)) (R "c0")
                           , .andi1 (R "mok") (R "mse0") (R "mde0")
                           , .selectI64 (R "mrc") (R "mok") (R "c1") (R "c0")
                           ])
                      ]
                      (R "mrc")
                      [ .ops (stStoreSP S_ERR (R "c1") 240) ]
                      (R "c0")
                  , .ops
                      (stStoreSP S_IMP_DEPTH (R "dep") 250 ++
                       stStoreSP S_TOK_BASE (R "sv_base") 260 ++
                       stStoreSP S_NTOKS (R "sv_nt") 270 ++
                       stStoreSP S_POS (R "sv_pos") 280 ++
                       stStoreSP S_STR_LEN (R "sv_str") 2810 ++
                       stStoreSP S_NOPEN (R "sv_nop") 2813 ++
                       stStoreSP S_NS_DEPTH (R "savedDepth") 4330 ++
                       stStoreSP S_NS_BASE (R "savedBase") 4340 ++
                       stStoreSP S_OPEN_IN_ACTIVE (R "sv_oia") 2816 ++
                       stStoreSP S_OPEN_IN_SAVED (R "sv_ois") 2819 ++
                       [ .cmpi64 (R "r_lx1") .eq (R "r_lx") (R "c1")
                       , .selectI64 (R "fstate") (R "r_lx1") (R "c2") (R "c1")
                       ] ++
                       stStoreSPArr OFF_S_IMP_STATE (R "icnt") (R "fstate") 290)
                  , .ifI64 (R "reported") (R "r_lx1")
                      [] (R "c0")
                      [ .ops [ .callExtern (R "path_rc") "puts" [R "pbuf"] [.ptr] .i32 ] ]
                      (R "c1")
                  , .ops [ .callVoidExtern "free" [R "pbuf"] [.ptr] ]
                  ]
                  (R "r_lx")
              ]
              (R "r_fnd")
              [ .ops (stStoreSP S_ERR (R "c1") 300) ]
              (R "c0")
          ]
          (R "r_load")
      ]
  }

/-- `@tlean_surf_add_lean_path(%st) -> i64` (splits `LEAN_PATH` on `:` and registers include dirs) -/
def lowerSurfAddLeanPath : MLIRFunc :=
  { name := "tlean_surf_add_lean_path"
  , params := [(R "st", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "c1"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c58") 58
          , .constI64 (R "c4096") 4096
          , .addrOf (R "p_lp") "str_lean_path"
          , .callExtern (R "lp") "getenv" [R "p_lp"] [.ptr] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "lp_null") (R "lp") (R "np")
          ]
      , .ifI64 (R "r_lp") (R "lp_null")
          [] (R "c0")
          [ .ops [ .callExtern (R "seg") "calloc" [R "c4096", R "c1"] [.i64, .i64] .ptr ]
          , .whileStmts "lpw" [R "c0", R "c0", R "c1"]
              [R "pos", R "slen", R "go_c"]
              [ .cmpi64 (R "plt") .ult (R "pos") (R "c4096")
              , .cmpi64 (R "g1") .eq (R "go_c") (R "c1")
              , .andi1 (R "go") (R "plt") (R "g1")
              ]
              (R "go")
              [R "bpos", R "bslen", R "bgo"]
              [ .ops
                  [ .gepI8 (R "cp") (R "lp") (R "bpos")
                  , .loadI8Ptr (R "ch8") (R "cp")
                  , .extui8to64 (R "ch") (R "ch8")
                  , .cmpi64 (R "is_end") .eq (R "ch") (R "c0")
                  , .cmpi64 (R "is_col") .eq (R "ch") (R "c58")
                  , .ori1 (R "is_sep") (R "is_end") (R "is_col")
                  , .cmpi64 (R "has_seg") .ugt (R "bslen") (R "c0")
                  , .andi1 (R "do_add") (R "is_sep") (R "has_seg")
                  ]
              , .ifI64 (R "nslen") (R "is_sep")
                  [ .ifI64 (R "r_ad") (R "do_add")
                      [ .ops
                          [ .trunci64to8 (R "z8") (R "c0")
                          , .gepI8 (R "zp") (R "seg") (R "bslen")
                          , .storeI8Ptr (R "z8") (R "zp")
                          , .callI64 (R "ad_rc") "tlean_surf_add_inc_cstr" [R "st", R "seg"]
                          ]
                      ] (R "c0")
                      [] (R "c0")
                  ] (R "c0")
                  [ .ops
                      [ .cmpi64 (R "fit") .ult (R "bslen") (R "c4096")
                      , .addi64 (R "bslen1") (R "bslen") (R "c1")
                      ]
                  , .ifI64 (R "w_s") (R "fit")
                      [ .ops
                          [ .gepI8 (R "wp") (R "seg") (R "bslen")
                          , .storeI8Ptr (R "ch8") (R "wp")
                          ]
                      ] (R "bslen1")
                      [] (R "bslen")
                  ] (R "w_s")
              , .ops
                  [ .addi64 (R "npos") (R "bpos") (R "c1")
                  , .selectI64 (R "ngo") (R "is_end") (R "c0") (R "c1")
                  ]
              ]
              [R "npos", R "nslen", R "ngo"]
          , .ops [ .callVoidExtern "free" [R "seg"] [.ptr] ]
          ] (R "c1")
      ]
  }

/-- `@tlean_check_lean_stream_args(%fp, %use_stdin, %path_or_null, %argc, %argv) -> i64` (0=ok, 1=kernel/parse err, 2=I/O err) -/
def lowerCheckLeanStreamArgs : MLIRFunc :=
  { name := "tlean_check_lean_stream_args"
  , params := [(R "fp", .ptr), (R "use_stdin", .i64), (R "path_or_null", .ptr), (R "argc", .i64), (R "argv", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "chk_rc"
  , stmts :=
      [ .ops
          ([ .constI64 (R "sz") K_HEAP_WORDS
           , .constI64 (R "c8") 8
           , .constI64 (R "sourceLimit") (surfaceSourceBytes + 1)
           , .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c45") 45
           , .constI64 (R "c73") 73
           , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
           , .callExtern (R "buf") "calloc" [R "sourceLimit", R "c1"] [.i64, .i64] .ptr
           , .callI64 (R "init1") "tlean_k_init" [R "st"]
           , .callI64 (R "init2") "tlean_k_init_prelude" [R "st"]
           ] ++
           stStoreSP S_TOK_BASE (R "c0") 100 ++
           stStoreSP S_STR_LEN (R "c0") 110 ++
           stStoreSP S_INC_CNT (R "c0") 120 ++
           stStoreSP S_INC_BLEN (R "c0") 130 ++
           stStoreSP S_IMP_CNT (R "c0") 140 ++
           stStoreSP S_IMP_DEPTH (R "c0") 150 ++
           stStoreSP S_NOPEN (R "c0") 2825 ++
           stStoreSP S_OPEN_IN_ACTIVE (R "c0") 2828 ++
           stStoreSP S_OPEN_IN_SAVED (R "c0") 2831 ++
           [ .nullPtr (R "np0")
           , .ptrEq (R "p_null") (R "path_or_null") (R "np0")
           ])
      , .ifI64 (R "reg_p") (R "p_null")
          []
          (R "c0")
          [ .ops [ .callI64 (R "rp1") "tlean_surf_reg_parent_dir" [R "st", R "path_or_null"] ] ]
          (R "rp1")
      , .whileStmts "incw" [R "c1"]
          [R "ai"]
          [ .addi64 (R "ai1") (R "ai") (R "c1")
          , .cmpi64 (R "has_next") .ult (R "ai1") (R "argc")
          ]
          (R "has_next")
          [R "bai"]
          [ .ops
              [ .gepPtr (R "ap") (R "argv") (R "bai")
              , .loadPtr (R "arg") (R "ap")
              , .loadI8Ptr (R "b0_8") (R "arg")
              , .extui8to64 (R "b0") (R "b0_8")
              , .gepI8 (R "ap1") (R "arg") (R "c1")
              , .loadI8Ptr (R "b1_8") (R "ap1")
              , .extui8to64 (R "b1") (R "b1_8")
              , .gepI8 (R "ap2") (R "arg") (R "c2")
              , .loadI8Ptr (R "b2_8") (R "ap2")
              , .extui8to64 (R "b2") (R "b2_8")
              , .cmpi64 (R "i0") .eq (R "b0") (R "c45")
              , .cmpi64 (R "i1") .eq (R "b1") (R "c73")
              , .cmpi64 (R "i2") .eq (R "b2") (R "c0")
              , .andi1 (R "i01") (R "i0") (R "i1")
              , .andi1 (R "is_I") (R "i01") (R "i2")
              ]
          , .ifI64 (R "add_i") (R "is_I")
              [ .ops
                  [ .addi64 (R "bai_next") (R "bai") (R "c1")
                  , .gepPtr (R "dp") (R "argv") (R "bai_next")
                  , .loadPtr (R "dirp") (R "dp")
                  , .callI64 (R "ad_rc") "tlean_surf_add_inc_cstr" [R "st", R "dirp"]
                  ]
              ]
              (R "c1")
              []
              (R "c0")
          , .ops [ .addi64 (R "nbai") (R "bai") (R "c1") ]
          ]
          [R "nbai"]
      , .ops
          [ .callI64 (R "lp_rc") "tlean_surf_add_lean_path" [R "st"]
          , .cmpi64 (R "us1") .eq (R "use_stdin") (R "c1")
          ]
      , .whileStmts "rd" [R "c0", R "c0"]
          [R "len", R "eof"]
          [ .cmpi64 (R "lt_b") .ult (R "len") (R "sourceLimit")
          , .cmpi64 (R "e0") .eq (R "eof") (R "c0")
          , .andi1 (R "go") (R "lt_b") (R "e0")
          ]
          (R "go")
          [R "blen", R "beof"]
          [ .ifI64 (R "ch64") (R "us1")
              [ .ops
                  [ .callExternI32 (R "gs") "getchar"
                  , .extsi32to64 (R "g64") (R "gs")
                  ]
              ]
              (R "g64")
              [ .ops
                  [ .callExtern (R "gf") "fgetc" [R "fp"] [.ptr] .i32
                  , .extsi32to64 (R "gf64") (R "gf")
                  ]
              ]
              (R "gf64")
          , .ops
              [ .constI64 (R "cm1") 0
              , .cmpi64 (R "is_eof") .slt (R "ch64") (R "cm1")
              , .trunci64to8 (R "ch8") (R "ch64")
              , .selectI64 (R "widx") (R "is_eof") (R "c0") (R "blen")
              , .gepI8 (R "wp") (R "buf") (R "widx")
              ]
          , .ifI64 (R "w_d") (R "is_eof")
              []
              (R "c0")
              [ .ops [ .storeI8Ptr (R "ch8") (R "wp") ] ]
              (R "c0")
          , .ops
              [ .addi64 (R "blen1") (R "blen") (R "c1")
              , .selectI64 (R "nlen") (R "is_eof") (R "blen") (R "blen1")
              , .selectI64 (R "neof") (R "is_eof") (R "c1") (R "c0")
              ]
          ]
          [R "nlen", R "neof"]
      , .ops
          [ .callI64 (R "lx_ok") "tlean_surf_lex" [R "st", R "buf", (.proj "rd" 0)]
          , .cmpi64 (R "lexed") .eq (R "lx_ok") (R "c1")
          , .cmpi64 (R "complete") .eq (.proj "rd" 1) (R "c1")
          , .andi1 (R "lx1") (R "lexed") (R "complete")
          ]
      , .ifI64 (R "chk_rc") (R "lx1")
          [ .ops (stStoreSP S_POS (R "c0") 10 ++ stStoreSP S_ERR (R "c0") 20)
          , .whileStmts "dc" [R "c0"]
              [R "derr"]
              (stLoadSP (R "pos") S_POS 30 ++
               stLoadSP (R "nt") S_NTOKS 40 ++
               stLoadSP (R "se") S_ERR 50 ++
               [ .cmpi64 (R "plt") .ult (R "pos") (R "nt")
               , .cmpi64 (R "e0") .eq (R "se") (R "c0")
               , .cmpi64 (R "d0") .eq (R "derr") (R "c0")
               , .andi1 (R "g1") (R "plt") (R "e0")
               , .andi1 (R "go") (R "g1") (R "d0")
               ])
              (R "go")
              [R "bderr"]
              [ .ops
                  [ .callI64 (R "dok") "tlean_surf_check_decl" [R "st"]
                  , .cmpi64 (R "dok1") .eq (R "dok") (R "c1")
                  , .selectI64 (R "nderr") (R "dok1") (R "c0") (R "c1")
                  ]
              ]
              [R "nderr"]
          , .ops
              (stLoadSP (R "se_f") S_ERR 60 ++
               stLoadSP (R "ke_f") K_ERR 65 ++
               [ .cmpi64 (R "se0") .eq (R "se_f") (R "c0")
               , .cmpi64 (R "de0") .eq ((.proj "dc" 0)) (R "c0")
               , .cmpi64 (R "ke0") .eq (R "ke_f") (R "c0")
               , .andi1 (R "okf0") (R "se0") (R "de0")
               , .andi1 (R "okf") (R "okf0") (R "ke0")
               , .selectI64 (R "rcf") (R "okf") (R "c0") (R "c1")
               ])
          ]
          (R "rcf")
          []
          (R "c1")
      , .ops
          [ .callVoidExtern "free" [R "buf"] [.ptr]
          , .callVoidExtern "free" [R "st"] [.ptr]
          ]
      ]
  }

/-- `@tlean_check_lean_stream(%fp, %use_stdin) -> i64` (0=ok, 1=kernel/parse err, 2=I/O err) -/
def lowerCheckLeanStream : MLIRFunc :=
  { name := "tlean_check_lean_stream"
  , params := [(R "fp", .ptr), (R "use_stdin", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "rc"
  , stmts :=
      [ .ops
          [ .nullPtr (R "np")
          , .constI64 (R "c0") 0
          , .callI64 (R "rc") "tlean_check_lean_stream_args" [R "fp", R "use_stdin", R "np", R "c0", R "np"]
          ]
      ]
  }

/-- `@tlean_check_lean_file_args(%path, %argc, %argv) -> i64` -/
def lowerCheckLeanFileArgs : MLIRFunc :=
  { name := "tlean_check_lean_file_args"
  , params := [(R "path", .ptr), (R "argc", .i64), (R "argv", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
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
              [ .callI64 (R "rc") "tlean_check_lean_stream_args" [R "fp", R "c0", R "path", R "argc", R "argv"]
              , .callExtern (R "cl") "fclose" [R "fp"] [.ptr] .i32
              ]
          ]
          (R "rc")
      ]
  }

/-- `@tlean_check_lean_file(%path) -> i64` -/
def lowerCheckLeanFile : MLIRFunc :=
  { name := "tlean_check_lean_file"
  , params := [(R "path", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "rc"
  , stmts :=
      [ .ops
          [ .nullPtr (R "np")
          , .constI64 (R "c0") 0
          , .callI64 (R "rc") "tlean_check_lean_file_args" [R "path", R "c0", R "np"]
          ]
      ]
  }

/-- `@tlean_check_lean_stdin() -> i64` -/
def lowerCheckLeanStdin : MLIRFunc :=
  { name := "tlean_check_lean_stdin"
  , params := []
  , retTy := .i64
  , ops := []
  , retVal := R "rc"
  , stmts :=
      [ .ops
          [ .nullPtr (R "np")
          , .constI64 (R "c1") 1
          , .callI64 (R "rc") "tlean_check_lean_stream" [R "np", R "c1"]
          ]
      ]
  }

def surfaceLowerFuncs : List MLIRFunc :=
  surfaceLexFuncs ++
  [ lowerSurfMVarAlloc
  , lowerSurfMVarDeref
  , lowerSurfMVarDerefCtx
  , lowerSurfELower
  , lowerSurfHasMVar
  , lowerSurfZonkCtx
  , lowerSurfZonk
  , lowerSurfInferM
  , lowerSurfSyncCtx
  , lowerSurfTryNatCast
  , lowerSurfBinderType
  , lowerSurfCarrier
  , lowerSurfTryProofIrrel
  , lowerSurfUnifyNatLit
  , lowerSurfUnifyCtx
  , lowerSurfUnify
  , lowerSurfFindUMatch
  , lowerSurfInstUpool
  , lowerSurfIsRigidHead
  , lowerSurfArg0RawCid
  , lowerSurfArg0Cid
  , lowerSurfUnifyClassHead
  , lowerSurfSynthBounded
  , lowerSurfFinalParameter
  , lowerSurfSynthInst
  , lowerSurfPointwise
  , lowerSurfResolveInstsFrom
  , lowerSurfResolveInsts
  , lowerSurfIsPiBinder
  , lowerSurfSortLevel
  , lowerSurfCanStartAtom
  , lowerSurfDotProj
  , lowerSurfResolveDotted
  , lowerSurfSynthPolyOp
  , lowerSurfSynthHPow
  , lowerSurfParseAnonBody
  , lowerSurfTupleTail
  , lowerSurfSingleBinder
  , lowerSurfTryCoeFun
  , lowerSurfEquivFunction
  , lowerSurfProjectStructure
  , lowerSurfApplyImplicitConst
  , lowerSurfApplyAtLevel
  , lowerSurfGalois
  , lowerSurfParseFloor
  , lowerSurfParseSum
  , lowerSurfParseIntegral
  , lowerSurfCollection
  , lowerSurfBracket
  , lowerSurfSortDefault
  , lowerSurfAppliedLevel
  , lowerSurfParseAtom
  , lowerSurfSkipAtom
  , lowerSurfParseApp
  , lowerSurfParsePow
  , lowerSurfParseAdd
  , lowerSurfArithmeticStep
  , lowerSurfParseProduct
  , lowerSurfMeet, lowerSurfJoin
  , lowerSurfParseEq
  , lowerSurfParseExpr
  , lowerSurfSkipTacSep
  , lowerSurfIsTacStart
  , lowerSurfEEq
  , lowerSurfReplaceExpr
  , lowerSurfFindAssumption
  , lowerSurfFindFalse
  , lowerSurfFindContra
  , lowerSurfTacTrivial
  , lowerSurfTacContradiction
  , lowerSurfTacIntroLoop
  , lowerSurfTacRefineSubs
  , lowerSurfTacExt
  , lowerSurfTacRwLoop
  , lowerSurfTacRwAtLoop
  , lowerSurfTacRw
  , lowerSurfTacCases
  , lowerSurfTacElimPair
  , lowerSurfTacObtain
  , lowerSurfTacUnfold
  , lowerSurfTacByCases
  , lowerSurfUnwrapNot
  , lowerSurfTacPushNeg
  , lowerSurfTacCongrSubst
  , lowerSurfTacNatPrime
  , lowerSurfTacCoprime
  , lowerSurfResidue
  , lowerSurfModNe
  , lowerSurfLeSucc
  , lowerSurfTacDecision
  , lowerSurfParseTacticExt
  , lowerSurfParseTactic
  , lowerSurfCheckInst
  , lowerSurfCheckDecl
  , lowerSurfAddIncDir
  , lowerSurfAddIncCstr
  , lowerSurfAddLeanPath
  , lowerSurfRegParentDir
  , lowerSurfImportMod
  , lowerCheckLeanStreamArgs
  , lowerCheckLeanStream
  , lowerCheckLeanFileArgs
  , lowerCheckLeanFile
  , lowerCheckLeanStdin
  ]

end Titanium.Codegen