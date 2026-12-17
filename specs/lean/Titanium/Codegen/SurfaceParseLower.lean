import Titanium.Codegen.SurfaceLower

namespace Titanium.Codegen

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
           , .callI64 (R "ty") "tlean_k_infer_type" [R "st", R "e", R "f32"]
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
          , .ori1 (R "o1") (R "k1") (R "k2")
          , .ori1 (R "o2") (R "k3") (R "k20")
          , .ori1 (R "o3") (R "k21") (R "k22")
          , .ori1 (R "o4") (R "k56") (R "k57")
          , .ori1 (R "o5") (R "k62") (R "k65")
          , .ori1 (R "o12") (R "o1") (R "o2")
          , .ori1 (R "o34") (R "o3") (R "k30")
          , .ori1 (R "o45") (R "o4") (R "o5")
          , .ori1 (R "o456") (R "o45") (R "k75")
          , .ori1 (R "o1234") (R "o12") (R "o34")
          , .ori1 (R "ok") (R "o1234") (R "o456")
          , .selectI64 (R "res") (R "ok") (R "c1") (R "c0")
          ]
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
          , .constI64 (R "c62") 62
          , .constI64 (R "c64") 64
          , .constI64 (R "c65") 65
          , .constI64 (R "c66") 66
          , .constI64 (R "c75") 75
          , .constI64 (R "f32") 32
          , .constI64 (R "nf") 999999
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
              ]
          , .ifI64 (R "r1") (R "is_nat")
              [ .ops
                  [ .callI64 (R "bm") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "enat") "tlean_k_alloc_e" [R "st", R "c7", R "v0", R "c0", R "c0"]
                  ]
              ]
              (R "enat")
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
                                          [ .callI64 (R "ein") "tlean_surf_parse_expr" [R "st", R "exp", R "d1"]
                                          , .callI64 (R "exrp") "tlean_surf_expect" [R "st", R "c31"]
                                          ]
                                      ]
                                      (R "ein")
                                  ]
                                  (R "rsec")
                                  [ .ifI64 (R "r7") (R "is_id")
                                      [ .ops
                                          [ .callI64 (R "bm7") "tlean_surf_bump" [R "st"]
                                          , .callI64 (R "lidx") "tlean_surf_lookup_loc" [R "st", R "v0"]
                                          , .cmpi64 (R "is_loc") .ult (R "lidx") (R "nf")
                                          ]
                                      , .ifI64 (R "rlc") (R "is_loc")
                                          [ .ops [ .callI64 (R "ebv") "tlean_k_alloc_e" [R "st", R "c0", R "lidx", R "c0", R "c0"] ] ]
                                          (R "ebv")
                                          [ .ops
                                              [ .callI64 (R "si") "tlean_surf_lookup_sym" [R "st", R "v0"]
                                              , .cmpi64 (R "s_ok") .ult (R "si") (R "nf")
                                              ]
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
                                                      [ .whileI64 "zpl" [R "nu", R "c0"]
                                                          [R "zi", R "zp"]
                                                          [ .cmpi64 (R "zg0") .ugt (R "zi") (R "c0") ]
                                                          (R "zg0")
                                                          [R "bzi", R "bzp"]
                                                          [ .subi64 (R "bzi1") (R "bzi") (R "c1")
                                                          , .callI64 (R "nzp") "tlean_k_pool_cons" [R "st", R "c0", R "bzp"]
                                                          ]
                                                          [R "bzi1", R "nzp"]
                                                      , .ops [ .callI64 (R "ec_z") "tlean_k_alloc_e" [R "st", R "c2", R "cid", (.proj "zpl" 1), R "c0"] ]
                                                      ]
                                                      (R "ec_z")
                                                  ]
                                                  (R "rbr")
                                              ]
                                              (R "rrfl")
                                              [ .ops (stStoreSP S_ERR (R "c1") 120) ]
                                              (R "c0")
                                          ]
                                          (R "rsy")
                                      ]
                                      (R "rlc")
                                      [ .ifI64 (R "rif") (R "is_if")
                                          [ .ops
                                              [ .callI64 (R "bm_if") "tlean_surf_bump" [R "st"]
                                              , .constI64 (R "cBool") SCID_BOOL
                                              , .constI64 (R "cBRec") SCID_BOOL_REC
                                              , .callI64 (R "eBool") "tlean_k_alloc_e" [R "st", R "c2", R "cBool", R "c0", R "c0"]
                                              , .callI64 (R "kc") "tlean_surf_parse_expr" [R "st", R "eBool", R "d1"]
                                              , .callI64 (R "ex_th") "tlean_surf_expect" [R "st", R "c58"]
                                              , .callI64 (R "kt") "tlean_surf_parse_expr" [R "st", R "exp", R "d1"]
                                              , .callI64 (R "ex_el") "tlean_surf_expect" [R "st", R "c59"]
                                              , .callI64 (R "ke") "tlean_surf_parse_expr" [R "st", R "exp", R "d1"]
                                              , .cmpi64 (R "has_ex") .ugt (R "exp") (R "c0")
                                              , .callI64 (R "it_tb") "tlean_k_infer_type" [R "st", R "kt", R "f32"]
                                              , .selectI64 (R "if_ty") (R "has_ex") (R "exp") (R "it_tb")
                                              , .callI64 (R "if_u") "tlean_surf_sort_level" [R "st", R "if_ty"]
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
                                                      , .callI64 (R "en_arg") "tlean_surf_parse_atom" [R "st", R "eprp_n", R "d1"]
                                                      , .constI64 (R "cNot") SCID_NOT
                                                      , .callI64 (R "ec_not") "tlean_k_alloc_e" [R "st", R "c2", R "cNot", R "c0", R "c0"]
                                                      , .callI64 (R "e_not") "tlean_k_alloc_e" [R "st", R "c3", R "ec_not", R "en_arg", R "c0"]
                                                      ]
                                                  ]
                                                  (R "e_not")
                                                  [ .ifI64 (R "rat") (R "is_at")
                                                      [ .ops
                                                          [ .callI64 (R "bm_at") "tlean_surf_bump" [R "st"]
                                                          , .callI64 (R "e_at") "tlean_surf_parse_atom" [R "st", R "exp", R "d1"]
                                                          ]
                                                      ]
                                                      (R "e_at")
                                                      [ .ifI64 (R "rla") (R "is_la")
                                                          [ .ops
                                                              [ .callI64 (R "bm_la") "tlean_surf_bump" [R "st"]
                                                              , .cmpi64 (R "has_exla") .ugt (R "exp") (R "c0")
                                                              ]
                                                          , .ifI64 (R "r_laex") (R "has_exla")
                                                              [ .ops
                                                                  ([ .callI64 (R "exw") "tlean_k_whnf" [R "st", R "exp", R "f32"] ] ++
                                                                   stLoadSPArr (R "ef1") OFF_E_A (R "exw") 200 ++
                                                                   stLoadSPArr (R "eB") OFF_E_B (R "exw") 205 ++
                                                                   stLoadSPArr (R "ef2") OFF_E_A (R "ef1") 210 ++
                                                                   stLoadSPArr (R "eA") OFF_E_B (R "ef1") 215 ++
                                                                   stLoadSPArr (R "htg") OFF_E_TAG (R "ef2") 220 ++
                                                                   stLoadSPArr (R "hcid") OFF_E_A (R "ef2") 225 ++
                                                                   stLoadSPArr (R "hlvls") OFF_E_B (R "ef2") 230 ++
                                                                   [ .cmpi64 (R "h_cst") .eq (R "htg") (R "c2")
                                                                   , .cmpi64 (R "h_and") .eq (R "hcid") (R "c16")
                                                                   , .cmpi64 (R "h_prd") .eq (R "hcid") (R "c18")
                                                                   , .cmpi64 (R "h_ex") .eq (R "hcid") (R "c34")
                                                                   , .andi1 (R "is_and") (R "h_cst") (R "h_and")
                                                                   , .andi1 (R "is_prd") (R "h_cst") (R "h_prd")
                                                                   , .andi1 (R "is_exs") (R "h_cst") (R "h_ex")
                                                                   ])
                                                              , .ifI64 (R "r_ac") (R "is_and")
                                                                  [ .ops
                                                                      [ .callI64 (R "ka_a") "tlean_surf_parse_expr" [R "st", R "eA", R "d1"]
                                                                      , .callI64 (R "ex_cma") "tlean_surf_expect" [R "st", R "c46"]
                                                                      , .callI64 (R "kb_a") "tlean_surf_parse_expr" [R "st", R "eB", R "d1"]
                                                                      , .callI64 (R "ex_raa") "tlean_surf_expect" [R "st", R "c66"]
                                                                      , .constI64 (R "cAI") SCID_AND_INTRO
                                                                      , .callI64 (R "eai0") "tlean_k_alloc_e" [R "st", R "c2", R "cAI", R "c0", R "c0"]
                                                                      , .callI64 (R "eai1") "tlean_k_alloc_e" [R "st", R "c3", R "eai0", R "eA", R "c0"]
                                                                      , .callI64 (R "eai2") "tlean_k_alloc_e" [R "st", R "c3", R "eai1", R "eB", R "c0"]
                                                                      , .callI64 (R "eai3") "tlean_k_alloc_e" [R "st", R "c3", R "eai2", R "ka_a", R "c0"]
                                                                      , .callI64 (R "eai4") "tlean_k_alloc_e" [R "st", R "c3", R "eai3", R "kb_a", R "c0"]
                                                                      ]
                                                                  ]
                                                                  (R "eai4")
                                                                  [ .ifI64 (R "r_pc") (R "is_prd")
                                                                      [ .ops
                                                                          [ .callI64 (R "ka_p") "tlean_surf_parse_expr" [R "st", R "eA", R "d1"]
                                                                          , .callI64 (R "ex_cmp") "tlean_surf_expect" [R "st", R "c46"]
                                                                          , .callI64 (R "kb_p") "tlean_surf_parse_expr" [R "st", R "eB", R "d1"]
                                                                          , .callI64 (R "ex_rap") "tlean_surf_expect" [R "st", R "c66"]
                                                                          , .constI64 (R "cPM") SCID_PROD_MK
                                                                          , .callI64 (R "epm0") "tlean_k_alloc_e" [R "st", R "c2", R "cPM", R "hlvls", R "c0"]
                                                                          , .callI64 (R "epm1") "tlean_k_alloc_e" [R "st", R "c3", R "epm0", R "eA", R "c0"]
                                                                          , .callI64 (R "epm2") "tlean_k_alloc_e" [R "st", R "c3", R "epm1", R "eB", R "c0"]
                                                                          , .callI64 (R "epm3") "tlean_k_alloc_e" [R "st", R "c3", R "epm2", R "ka_p", R "c0"]
                                                                          , .callI64 (R "epm4") "tlean_k_alloc_e" [R "st", R "c3", R "epm3", R "kb_p", R "c0"]
                                                                          ]
                                                                      ]
                                                                      (R "epm4")
                                                                      [ .ifI64 (R "r_ec") (R "is_exs")
                                                                          [ .ops
                                                                              [ .callI64 (R "ka_e") "tlean_surf_parse_expr" [R "st", R "eA", R "d1"]
                                                                              , .callI64 (R "ex_cme") "tlean_surf_expect" [R "st", R "c46"]
                                                                              , .callI64 (R "pka") "tlean_k_alloc_e" [R "st", R "c3", R "eB", R "ka_e", R "c0"]
                                                                              , .callI64 (R "kb_e") "tlean_surf_parse_expr" [R "st", R "pka", R "d1"]
                                                                              , .callI64 (R "ex_rae") "tlean_surf_expect" [R "st", R "c66"]
                                                                              , .constI64 (R "cEI") SCID_EXISTS_INTRO
                                                                              , .callI64 (R "eei0") "tlean_k_alloc_e" [R "st", R "c2", R "cEI", R "hlvls", R "c0"]
                                                                              , .callI64 (R "eei1") "tlean_k_alloc_e" [R "st", R "c3", R "eei0", R "eA", R "c0"]
                                                                              , .callI64 (R "eei2") "tlean_k_alloc_e" [R "st", R "c3", R "eei1", R "eB", R "c0"]
                                                                              , .callI64 (R "eei3") "tlean_k_alloc_e" [R "st", R "c3", R "eei2", R "ka_e", R "c0"]
                                                                              , .callI64 (R "eei4") "tlean_k_alloc_e" [R "st", R "c3", R "eei3", R "kb_e", R "c0"]
                                                                              ]
                                                                          ]
                                                                          (R "eei4")
                                                                          [ .ops (stStoreSP S_ERR (R "c1") 240) ]
                                                                          (R "c0")
                                                                      ]
                                                                      (R "r_ec")
                                                                  ]
                                                                  (R "r_pc")
                                                              ]
                                                              (R "r_ac")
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
                                                          [ .ops (stStoreSP S_ERR (R "c1") 260) ]
                                                          (R "c0")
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
              , .andi1 (R "pj_a") (R "pj_nz") (R "pj_dt")
              , .andi1 (R "pj_b") (R "pj_nat") (R "pj_ge1")
              , .andi1 (R "pj_go") (R "pj_a") (R "pj_b")
              ]
              (R "pj_go")
              [R "bcur_pj"]
              [ .ops
                  [ .callI64 (R "bm_pjd") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "pidx1") "tlean_surf_peek_val_at" [R "st", R "c0"]
                  , .callI64 (R "bm_pjn") "tlean_surf_bump" [R "st"]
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
                   stLoadSPArr (R "hdst") OFF_C_STRUCT (R "hdc") 290 ++
                   [ .cmpi64 (R "hd_c") .eq (R "hdt") (R "c2")
                   , .cmpi64 (R "hd_s") .eq (R "hdst") (R "c1")
                   , .andi1 (R "pj_ok") (R "hd_c") (R "hd_s")
                   ])
              , .ifI64 (R "np_pj") (R "pj_ok")
                  [ .ops [ .callI64 (R "e_pj") "tlean_k_alloc_e" [R "st", R "c9", R "hdc", R "pidx", R "bcur_pj"] ] ]
                  (R "e_pj")
                  [ .ops (stStoreSP S_ERR (R "c1") 295) ]
                  (R "c0")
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
          , .constI64 (R "c5") 5
          , .constI64 (R "c64") 64
          , .constI64 (R "f32") 32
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
                                  -- Normal app chain: fn arg1 arg2 ...
                                  [ .ops
                                      [ .constI64 (R "c56p") 56
                                      , .constI64 (R "c57p") 57
                                      , .constI64 (R "c62p") 62
                                      , .constI64 (R "c65p") 65
                                      , .cmpi64 (R "is_byp") .eq (R "k0") (R "c56p")
                                      , .cmpi64 (R "is_ifp") .eq (R "k0") (R "c57p")
                                      , .cmpi64 (R "is_ntp") .eq (R "k0") (R "c62p")
                                      , .cmpi64 (R "is_lap") .eq (R "k0") (R "c65p")
                                      , .ori1 (R "is_kwp1") (R "is_byp") (R "is_ifp")
                                      , .ori1 (R "is_kwp2") (R "is_ntp") (R "is_lap")
                                      , .ori1 (R "is_kwp") (R "is_kwp1") (R "is_kwp2")
                                      , .selectI64 (R "fn_exp0") (R "has_a1") (R "c0") (R "exp")
                                      , .selectI64 (R "fn_exp") (R "is_kwp") (R "exp") (R "fn_exp0")
                                      , .callI64 (R "fn0") "tlean_surf_parse_atom" [R "st", R "fn_exp", R "d1"]
                                      ]
                                  , .whileI64 "ap" [R "fn0", R "c0"]
                                      [R "cur", R "cnt"]
                                      [ .callI64 (R "pk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      , .callI64 (R "cs") "tlean_surf_can_start_atom" [R "pk"]
                                      , .cmpi64 (R "cs1") .eq (R "cs") (R "c1")
                                      , .cmpi64 (R "clt") .ult (R "cnt") (R "c64")
                                      , .andi1 (R "go") (R "cs1") (R "clt")
                                      ]
                                      (R "go")
                                      [R "bcur", R "bcnt"]
                                      ([ .callI64 (R "bfty") "tlean_k_infer_type" [R "st", R "bcur", R "f32"]
                                       , .callI64 (R "bftyw") "tlean_k_whnf" [R "st", R "bfty", R "f32"]
                                       ] ++
                                       stLoadSPArr (R "btg") OFF_E_TAG (R "bftyw") 260 ++
                                       stLoadSPArr (R "bdom") OFF_E_A (R "bftyw") 270 ++
                                       [ .cmpi64 (R "is_pi") .eq (R "btg") (R "c5")
                                       , .selectI64 (R "dom") (R "is_pi") (R "bdom") (R "c0")
                                       , .callI64 (R "barg") "tlean_surf_parse_atom" [R "st", R "dom", R "d1"]
                                       , .callI64 (R "ncur") "tlean_k_alloc_e" [R "st", R "c3", R "bcur", R "barg", R "c0"]
                                       , .addi64 (R "bcnt1") (R "bcnt") (R "c1")
                                       ])
                                      [R "ncur", R "bcnt1"]
                                  ]
                                  (.proj "ap" 0)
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

/-- `@tlean_surf_parse_add(%st, %exp, %depth) -> i64` -/
def lowerSurfParseAdd : MLIRFunc :=
  { name := "tlean_surf_parse_add"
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
          , .constI64 (R "c17") 17
          , .constI64 (R "c42") 42
          , .constI64 (R "c67") 67
          , .constI64 (R "c68") 68
          , .constI64 (R "c69") 69
          , .constI64 (R "c74") 74
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "lhs") "tlean_surf_parse_app" [R "st", R "exp", R "d1"]
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_pl") .eq (R "k0") (R "c42")
          , .cmpi64 (R "is_sb") .eq (R "k0") (R "c67")
          , .cmpi64 (R "is_ml") .eq (R "k0") (R "c68")
          , .cmpi64 (R "is_dv") .eq (R "k0") (R "c69")
          , .cmpi64 (R "is_tm") .eq (R "k0") (R "c74")
          , .ori1 (R "op_12") (R "is_sb") (R "is_ml")
          , .ori1 (R "is_natop") (R "op_12") (R "is_dv")
          ]
      , .ifI64 (R "res") (R "is_pl")
          [ .ops
              [ .callI64 (R "bm") "tlean_surf_bump" [R "st"]
              , .callI64 (R "k1") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .callI64 (R "v1") "tlean_surf_peek_val_at" [R "st", R "c0"]
              , .cmpi64 (R "is_n") .eq (R "k1") (R "c2")
              , .cmpi64 (R "sm") .ult (R "v1") (R "c17")
              , .andi1 (R "fold_s") (R "is_n") (R "sm")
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
                  [ .callI64 (R "rhs") "tlean_surf_parse_add" [R "st", R "c0", R "d1"]
                  , .constI64 (R "cadd") SCID_NAT_ADD
                  , .callI64 (R "eadd") "tlean_k_alloc_e" [R "st", R "c2", R "cadd", R "c0", R "c0"]
                  , .callI64 (R "a1") "tlean_k_alloc_e" [R "st", R "c3", R "eadd", R "lhs", R "c0"]
                  , .callI64 (R "a2") "tlean_k_alloc_e" [R "st", R "c3", R "a1", R "rhs", R "c0"]
                  ]
              ]
              (R "a2")
          ]
          (R "r2")
          [ .ifI64 (R "r_nop") (R "is_natop")
              [ .ops
                  [ .callI64 (R "bmn") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "rhsn") "tlean_surf_parse_add" [R "st", R "c0", R "d1"]
                  , .constI64 (R "csub") SCID_NAT_SUB
                  , .constI64 (R "cmul") SCID_NAT_MUL
                  , .constI64 (R "cdiv") SCID_NAT_DIV
                  , .selectI64 (R "noc1") (R "is_sb") (R "csub") (R "cmul")
                  , .selectI64 (R "noc2") (R "is_dv") (R "cdiv") (R "noc1")
                  , .callI64 (R "enop") "tlean_k_alloc_e" [R "st", R "c2", R "noc2", R "c0", R "c0"]
                  , .callI64 (R "no1") "tlean_k_alloc_e" [R "st", R "c3", R "enop", R "lhs", R "c0"]
                  , .callI64 (R "no2") "tlean_k_alloc_e" [R "st", R "c3", R "no1", R "rhsn", R "c0"]
                  ]
              ]
              (R "no2")
              [ .ifI64 (R "r_tm") (R "is_tm")
                  [ .ops
                      ([ .callI64 (R "bmt") "tlean_surf_bump" [R "st"]
                       , .callI64 (R "rhst") "tlean_surf_parse_add" [R "st", R "c0", R "d1"]
                       , .callI64 (R "sut") "tlean_surf_sort_level" [R "st", R "lhs"]
                       , .callI64 (R "svt") "tlean_surf_sort_level" [R "st", R "rhst"]
                       ] ++
                       stLoadSPArr (R "ut_in") OFF_U_A (R "sut") 10 ++
                       stLoadSPArr (R "vt_in") OFF_U_A (R "svt") 20 ++
                       [ .callI64 (R "pvt") "tlean_k_pool_cons" [R "st", R "vt_in", R "c0"]
                       , .callI64 (R "puvt") "tlean_k_pool_cons" [R "st", R "ut_in", R "pvt"]
                       , .constI64 (R "cPRt") SCID_PROD
                       , .callI64 (R "eprt") "tlean_k_alloc_e" [R "st", R "c2", R "cPRt", R "puvt", R "c0"]
                       , .callI64 (R "prt1") "tlean_k_alloc_e" [R "st", R "c3", R "eprt", R "lhs", R "c0"]
                       , .callI64 (R "prt2") "tlean_k_alloc_e" [R "st", R "c3", R "prt1", R "rhst", R "c0"]
                       ])
                  ]
                  (R "prt2")
                  []
                  (R "lhs")
              ]
              (R "r_tm")
          ]
          (R "r_nop")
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
          [ .constI64 (R "c0") 0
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
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "lhs") "tlean_surf_parse_add" [R "st", R "exp", R "d1"]
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .cmpi64 (R "is_eq") .eq (R "k0") (R "c41")
          , .cmpi64 (R "is_ne") .eq (R "k0") (R "c63")
          , .cmpi64 (R "is_lt") .eq (R "k0") (R "c70")
          , .cmpi64 (R "is_gt") .eq (R "k0") (R "c71")
          , .cmpi64 (R "is_le") .eq (R "k0") (R "c72")
          , .cmpi64 (R "is_ge") .eq (R "k0") (R "c73")
          , .ori1 (R "eq_or_ne") (R "is_eq") (R "is_ne")
          , .ori1 (R "cmp12") (R "is_lt") (R "is_gt")
          , .ori1 (R "cmp34") (R "is_le") (R "is_ge")
          , .ori1 (R "is_cmp") (R "cmp12") (R "cmp34")
          ]
      , .ifI64 (R "cmp_res") (R "eq_or_ne")
          [ .ops
              [ .callI64 (R "bm") "tlean_surf_bump" [R "st"]
              , .callI64 (R "ty") "tlean_k_infer_type" [R "st", R "lhs", R "f32"]
              , .callI64 (R "u") "tlean_surf_sort_level" [R "st", R "ty"]
              , .callI64 (R "rhs") "tlean_surf_parse_add" [R "st", R "ty", R "d1"]
              , .constI64 (R "cEq") SCID_EQ
              , .callI64 (R "up") "tlean_k_pool_cons" [R "st", R "u", R "c0"]
              , .callI64 (R "eeq") "tlean_k_alloc_e" [R "st", R "c2", R "cEq", R "up", R "c0"]
              , .callI64 (R "eq1") "tlean_k_alloc_e" [R "st", R "c3", R "eeq", R "ty", R "c0"]
              , .callI64 (R "eq2") "tlean_k_alloc_e" [R "st", R "c3", R "eq1", R "lhs", R "c0"]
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
                  [ .callI64 (R "bm_c") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "rhs_c") "tlean_surf_parse_add" [R "st", R "c0", R "d1"]
                  , .ori1 (R "is_gtge") (R "is_gt") (R "is_ge")
                  , .ori1 (R "is_lele") (R "is_le") (R "is_ge")
                  , .selectI64 (R "c_a") (R "is_gtge") (R "rhs_c") (R "lhs")
                  , .selectI64 (R "c_b") (R "is_gtge") (R "lhs") (R "rhs_c")
                  , .constI64 (R "cNLt") SCID_NAT_LT
                  , .constI64 (R "cNLe") SCID_NAT_LE
                  , .selectI64 (R "ccid") (R "is_lele") (R "cNLe") (R "cNLt")
                  , .callI64 (R "ecmp") "tlean_k_alloc_e" [R "st", R "c2", R "ccid", R "c0", R "c0"]
                  , .callI64 (R "cm1") "tlean_k_alloc_e" [R "st", R "c3", R "ecmp", R "c_a", R "c0"]
                  , .callI64 (R "cm2") "tlean_k_alloc_e" [R "st", R "c3", R "cm1", R "c_b", R "c0"]
                  ]
              ]
              (R "cm2")
              []
              (R "lhs")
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
              , .callI64 (R "rhs2") "tlean_surf_parse_eq" [R "st", R "c0", R "d1"]
              , .constI64 (R "cOr") SCID_OR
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
           , .constI64 (R "c4") 4
           , .constI64 (R "c5") 5
           , .constI64 (R "c6") 6
           , .constI64 (R "c17") 17
           , .constI64 (R "c18") 18
           , .constI64 (R "c19") 19
           , .constI64 (R "c30") 30
           , .constI64 (R "c31") 31
           , .constI64 (R "c32") 32
           , .constI64 (R "c33") 33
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
                      [ .callI64 (R "fk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                      , .callI64 (R "fv") "tlean_surf_peek_val_at" [R "st", R "c0"]
                      , .cmpi64 (R "is_fat") .eq (R "fk") (R "c40")
                      ]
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
                                   , .callI64 (R "bty") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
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
                                      , .callI64 (R "uty") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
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
                      [ .addi64 (R "bnb1") (R "bnb") (R "c1")
                      , .selectI64 (R "nnb") (R "is_fat") (R "bnb") (R "bnb1")
                      , .selectI64 (R "ngo") (R "is_fat") (R "c0") (R "c1")
                      ]
                  ]
                  [R "nnb", R "rf", R "ngo"]
              , .ops
                  [ .callI64 (R "fbody") "tlean_surf_parse_expr" [R "st", (.proj "fnb" 1), R "d1"]
                  , .callI64 (R "pp") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                  ]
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
                          , .callI64 (R "ity") "tlean_k_infer_type" [R "st", R "lval2", R "f32"]
                          ]
                      ]
                      (R "lval2")
                  , .ops
                      [ .callI64 (R "fin_lty") "tlean_k_infer_type" [R "st", R "rlty", R "f32"]
                      , .callI64 (R "exsc") "tlean_surf_expect" [R "st", R "c45"]
                      , .callI64 (R "pll") "tlean_surf_push_loc" [R "st", R "lnm", R "fin_lty"]
                      , .callI64 (R "lbody") "tlean_surf_parse_expr" [R "st", R "exp", R "d1"]
                      , .callI64 (R "ppl") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                      , .callI64 (R "elet") "tlean_k_alloc_e" [R "st", R "c6", R "fin_lty", R "rlty", R "lbody"]
                      ]
                  ]
                  (R "elet")
                  -- forall / exists / binder-pi / eq-or-arrow
                  [ .ops [ .callI64 (R "is_bd") "tlean_surf_is_binder" [R "st"] ]
                  , .ifI64 (R "r_ex") (R "is_ex")
                      [ .ops
                          [ .callI64 (R "bmex") "tlean_surf_bump" [R "st"]
                          , .callI64 (R "exk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                          , .cmpi64 (R "ex_lp") .eq (R "exk") (R "c30")
                          ]
                      , .ifI64 (R "ex_nm") (R "ex_lp")
                          [ .ops
                              [ .callI64 (R "bexlp") "tlean_surf_bump" [R "st"]
                              , .callI64 (R "enm1") "tlean_surf_peek_val_at" [R "st", R "c0"]
                              , .callI64 (R "ee1") "tlean_surf_expect" [R "st", R "c1"]
                              , .callI64 (R "ee2") "tlean_surf_expect" [R "st", R "c37"]
                              ]
                          ]
                          (R "enm1")
                          [ .ops
                              [ .callI64 (R "enm2") "tlean_surf_peek_val_at" [R "st", R "c0"]
                              , .callI64 (R "ee3") "tlean_surf_expect" [R "st", R "c1"]
                              , .callI64 (R "ee4") "tlean_surf_expect" [R "st", R "c37"]
                              ]
                          ]
                          (R "enm2")
                      , .ops [ .callI64 (R "ex_ty") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"] ]
                      , .ifI64 (R "ex_rp") (R "ex_lp")
                          [ .ops [ .callI64 (R "ee5") "tlean_surf_expect" [R "st", R "c31"] ] ]
                          (R "ee5") [] (R "c1")
                      , .ops
                          [ .callI64 (R "ee_cm") "tlean_surf_expect" [R "st", R "c46"]
                          , .callI64 (R "u_ex") "tlean_surf_sort_level" [R "st", R "ex_ty"]
                          , .callI64 (R "pexl") "tlean_surf_push_loc" [R "st", R "ex_nm", R "ex_ty"]
                           , .callI64 (R "eprp_ex") "tlean_k_alloc_e" [R "st", R "c1", R "c0", R "c0", R "c0"]
                           , .callI64 (R "ex_bd") "tlean_surf_parse_expr" [R "st", R "eprp_ex", R "d1"]
                           , .callI64 (R "ppex") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                           , .callI64 (R "ex_lam") "tlean_k_alloc_e" [R "st", R "c4", R "ex_ty", R "ex_bd", R "c0"]
                           , .callI64 (R "ex_up") "tlean_k_pool_cons" [R "st", R "u_ex", R "c0"]
                           , .constI64 (R "c2_ex") 2
                           , .constI64 (R "c3_ex") 3
                           , .constI64 (R "cExs") SCID_EXISTS
                           , .callI64 (R "ex_c") "tlean_k_alloc_e" [R "st", R "c2_ex", R "cExs", R "ex_up", R "c0"]
                           , .callI64 (R "ex_1") "tlean_k_alloc_e" [R "st", R "c3_ex", R "ex_c", R "ex_ty", R "c0"]
                           , .callI64 (R "ex_2") "tlean_k_alloc_e" [R "st", R "c3_ex", R "ex_1", R "ex_lam", R "c0"]
                           ]
                      ]
                      (R "ex_2")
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
                              [ .callI64 (R "pk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                              , .cmpi64 (R "is_cm") .eq (R "pk") (R "c46")
                              ]
                          , .ifI64 (R "rcm") (R "is_cm")
                              [ .ops [ .callI64 (R "bmc") "tlean_surf_bump" [R "st"] ] ]
                              (R "c0")
                              [ .ops
                                  [ .callI64 (R "isb") "tlean_surf_is_binder" [R "st"]
                                  , .cmpi64 (R "isb1") .eq (R "isb") (R "c1")
                                  ]
                              , .ifI64 (R "rbg") (R "isb1")
                                  [ .ops
                                      [ .callI64 (R "open_k") "tlean_surf_bump" [R "st"]
                                      , .callI64 (R "close_k") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      -- Collect ident names into OFF_S_BIND_HASH[bnb..] up to `:` (37)
                                      ]
                                  , .whileI64 "bnm" [R "bnb"]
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
                                      [ .callI64 (R "excl") "tlean_surf_expect" [R "st", R "c37"]
                                      , .callI64 (R "bty") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                      , .callI64 (R "pkc") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                      , .cmpi64 (R "ic31") .eq (R "pkc") (R "c31")
                                      , .cmpi64 (R "ic33") .eq (R "pkc") (R "c33")
                                      , .ori1 (R "icok") (R "ic31") (R "ic33")
                                      , .callI64 (R "bmc2") "tlean_surf_bump" [R "st"]
                                      ]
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
                                  [ .ops [ .addi64 (R "bnb_next") (R "bnb") (R "c0") ] ]
                                  (R "bnb_next")
                              ]
                              (R "rbg")
                          , .ops
                              [ .selectI64 (R "nnb") (R "is_cm") (R "bnb") (R "rcm")
                              , .selectI64 (R "ngo") (R "is_cm") (R "c0") (R "c1")
                              ]
                          ]
                          [R "nnb", R "ngo"]
                      , .ops
                          [ .callI64 (R "fabody") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                          , .callI64 (R "ppfa") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                          ]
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
                                  [ .callI64 (R "isb") "tlean_surf_is_binder" [R "st"]
                                  , .cmpi64 (R "isb1") .eq (R "isb") (R "c1")
                                  ]
                              , .ifI64 (R "rbg2") (R "isb1")
                                  [ .ops [ .callI64 (R "opk") "tlean_surf_bump" [R "st"] ]
                                  , .whileI64 "bnm2" [R "bnb"]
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
                                      [ .callI64 (R "excl") "tlean_surf_expect" [R "st", R "c37"]
                                      , .callI64 (R "bty") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                      , .callI64 (R "bmc2") "tlean_surf_bump" [R "st"]
                                      ]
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
                                  [ .ops [ .addi64 (R "z") (R "bnb") (R "c0") ] ]
                                  (R "z")
                              , .ops [ .selectI64 (R "ngo") (R "isb1") (R "c1") (R "c0") ]
                              ]
                              [R "rbg2", R "ngo"]
                          , .ops
                              [ .callI64 (R "exar") "tlean_surf_expect" [R "st", R "c39"]
                              , .callI64 (R "pibody") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                              , .callI64 (R "pppi") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                              ]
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
                              ]
                          , .ifI64 (R "r_ar") (R "is_ar")
                              [ .ops
                                  [ .callI64 (R "bmar") "tlean_surf_bump" [R "st"]
                                  , .callI64 (R "pla") "tlean_surf_push_loc" [R "st", R "c0", R "lhs"]
                                  , .callI64 (R "rhs") "tlean_surf_parse_expr" [R "st", R "c0", R "d1"]
                                  , .callI64 (R "ppa") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                                  , .callI64 (R "ear") "tlean_k_alloc_e" [R "st", R "c5", R "lhs", R "rhs", R "c0"]
                                  ]
                              ]
                              (R "ear")
                              []
                              (R "lhs")
                          ]
                          (R "r_ar")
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

/-- `@tlean_surf_parse_tactic(%st, %exp, %depth) -> i64` (`rfl`, `assumption`, `exact`, `intro`, `apply`) -/
def lowerSurfParseTactic : MLIRFunc :=
  let hRfl := surfHashBytes [114, 102, 108]
  let hAsm := surfHashBytes [97, 115, 115, 117, 109, 112, 116, 105, 111, 110]
  let hExact := surfHashBytes [101, 120, 97, 99, 116]
  let hIntro := surfHashBytes [105, 110, 116, 114, 111]
  let hApply := surfHashBytes [97, 112, 112, 108, 121]
  { name := "tlean_surf_parse_tactic"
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
          , .constI64 (R "c45") 45
          , .constI64 (R "c64") 64
          , .constI64 (R "f32") 32
          , .constI64 (R "h_rfl") hRfl
          , .constI64 (R "h_asm") hAsm
          , .constI64 (R "h_ex") hExact
          , .constI64 (R "h_in") hIntro
          , .constI64 (R "h_ap") hApply
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .addi64 (R "d1") (R "depth") (R "c1")
          , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
          , .callI64 (R "v0") "tlean_surf_peek_val_at" [R "st", R "c0"]
          , .cmpi64 (R "is_id") .eq (R "k0") (R "c1")
          , .andi1 (R "go_ok") (R "dok") (R "is_id")
          ]
      , .ifI64 (R "res") (R "go_ok")
          [ .ops
              [ .callI64 (R "bm0") "tlean_surf_bump" [R "st"]
              , .cmpi64 (R "is_rfl") .eq (R "v0") (R "h_rfl")
              , .cmpi64 (R "is_asm") .eq (R "v0") (R "h_asm")
              , .cmpi64 (R "is_ex") .eq (R "v0") (R "h_ex")
              , .cmpi64 (R "is_in") .eq (R "v0") (R "h_in")
              , .cmpi64 (R "is_ap") .eq (R "v0") (R "h_ap")
              , .cmpi64 (R "has_exp") .ugt (R "exp") (R "c0")
              ]
          -- 1. rfl
          , .ifI64 (R "r1") (R "is_rfl")
              [ .ifI64 (R "r_rfl") (R "has_exp")
                  [ .ops
                      ([ .callI64 (R "wexp") "tlean_k_whnf" [R "st", R "exp", R "f32"] ] ++
                       stLoadSPArr (R "ef1") OFF_E_A (R "wexp") 10 ++
                       stLoadSPArr (R "ef2") OFF_E_A (R "ef1") 20 ++
                       stLoadSPArr (R "eq_a") OFF_E_B (R "ef1") 30 ++
                       stLoadSPArr (R "eq_hd") OFF_E_A (R "ef2") 40 ++
                       stLoadSPArr (R "eq_al") OFF_E_B (R "ef2") 50 ++
                       stLoadSPArr (R "eh_tg") OFF_E_TAG (R "eq_hd") 60 ++
                       stLoadSPArr (R "eh_cid") OFF_E_A (R "eq_hd") 70 ++
                       stLoadSPArr (R "eq_lvs") OFF_E_B (R "eq_hd") 80 ++
                       [ .constI64 (R "ceq") SCID_EQ
                       , .constI64 (R "crfl") SCID_RFL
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
                      ]
                      (R "ra2")
                      [ .ops (stStoreSP S_ERR (R "c1") 90) ]
                      (R "c0")
                  ]
                  (R "rfl_v")
                  [ .ops (stStoreSP S_ERR (R "c1") 95) ]
                  (R "c0")
              ]
              (R "r_rfl")
              -- 2. assumption
              [ .ifI64 (R "r2") (R "is_asm")
                  [ .ifI64 (R "r_asm") (R "has_exp")
                      [ .ops (stLoadSP (R "nloc") S_NLOC 100)
                      , .whileStmts "as" [R "c0", R "c0", R "c1"]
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
                               stLoadSPArr (R "lty") OFF_S_LOC_TY (R "li") 110 ++
                               [ .callI64 (R "lifted") "tlean_k_e_lift" [R "st", R "lty", R "c0", R "bidx1", R "f32"]
                               , .callI64 (R "deq") "tlean_k_is_def_eq" [R "st", R "lifted", R "exp", R "f32"]
                               , .cmpi64 (R "hit") .eq (R "deq") (R "c1")
                               ])
                          , .ifI64 (R "nfnd") (R "hit")
                              [ .ops [ .callI64 (R "bv") "tlean_k_alloc_e" [R "st", R "c0", R "bidx", R "c0", R "c0"] ] ]
                              (R "bv")
                              []
                              (R "c0")
                          , .ops [ .selectI64 (R "nago") (R "hit") (R "c0") (R "c1") ]
                          ]
                          [R "bidx1", R "nfnd", R "nago"]
                      , .ops [ .cmpi64 (R "asm_ok") .ugt (.proj "as" 1) (R "c0") ]
                      , .ifI64 (R "asm_v") (R "asm_ok")
                          []
                          ((.proj "as" 1))
                          [ .ops (stStoreSP S_ERR (R "c1") 120) ]
                          (R "c0")
                      ]
                      (R "asm_v")
                      [ .ops (stStoreSP S_ERR (R "c1") 125) ]
                      (R "c0")
                  ]
                  (R "r_asm")
                  -- 3. exact <e>
                  [ .ifI64 (R "r3") (R "is_ex")
                      [ .ops [ .callI64 (R "exv") "tlean_surf_parse_expr" [R "st", R "exp", R "d1"] ] ]
                      (R "exv")
                      -- 4. intro <x> [;] <tactic>
                      [ .ifI64 (R "r4") (R "is_in")
                          [ .ifI64 (R "r_in") (R "has_exp")
                              [ .ops
                                  ([ .callI64 (R "in_nm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                                   , .callI64 (R "ex_nm") "tlean_surf_expect" [R "st", R "c1"]
                                   , .cmpi64 (R "nm_ok") .eq (R "ex_nm") (R "c1")
                                   , .callI64 (R "wexp_i") "tlean_k_whnf" [R "st", R "exp", R "f32"]
                                   ] ++
                                   stLoadSPArr (R "wtg") OFF_E_TAG (R "wexp_i") 130 ++
                                   stLoadSPArr (R "wdom") OFF_E_A (R "wexp_i") 140 ++
                                   stLoadSPArr (R "wcod") OFF_E_B (R "wexp_i") 150 ++
                                   [ .cmpi64 (R "is_pi") .eq (R "wtg") (R "c5")
                                   , .andi1 (R "in_ok") (R "nm_ok") (R "is_pi")
                                   ])
                              , .ifI64 (R "in_v") (R "in_ok")
                                  [ .ops
                                      (stLoadSP (R "snl") S_NLOC 160 ++
                                       [ .callI64 (R "pl") "tlean_surf_push_loc" [R "st", R "in_nm", R "wdom"]
                                       , .callI64 (R "ksmi") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                       , .cmpi64 (R "has_sm") .eq (R "ksmi") (R "c45")
                                       ])
                                  , .ifI64 (R "sm_d") (R "has_sm")
                                      [ .ops [ .callI64 (R "bsm") "tlean_surf_bump" [R "st"] ] ]
                                      (R "c0") [] (R "c0")
                                  , .ops
                                      [ .callI64 (R "kb") "tlean_surf_parse_tactic" [R "st", R "wcod", R "d1"]
                                      , .callI64 (R "ppl") "tlean_surf_pop_locs" [R "st", R "snl"]
                                      , .callI64 (R "lam") "tlean_k_alloc_e" [R "st", R "c4", R "wdom", R "kb", R "c0"]
                                      ]
                                  ]
                                  (R "lam")
                                  [ .ops (stStoreSP S_ERR (R "c1") 170) ]
                                  (R "c0")
                              ]
                              (R "in_v")
                              [ .ops (stStoreSP S_ERR (R "c1") 175) ]
                              (R "c0")
                          ]
                          (R "r_in")
                          -- 5. apply <f> [; <tactic>]
                          [ .ifI64 (R "r5") (R "is_ap")
                              [ .ifI64 (R "r_ap") (R "has_exp")
                                  [ .ops
                                      [ .callI64 (R "kf") "tlean_surf_parse_atom" [R "st", R "c0", R "d1"]
                                      , .callI64 (R "fty") "tlean_k_infer_type" [R "st", R "kf", R "f32"]
                                      , .callI64 (R "deq_f") "tlean_k_is_def_eq" [R "st", R "fty", R "exp", R "f32"]
                                      , .cmpi64 (R "hit_f") .eq (R "deq_f") (R "c1")
                                      ]
                                  , .ifI64 (R "ap_v") (R "hit_f")
                                      []
                                      (R "kf")
                                      [ .ops
                                          ([ .callI64 (R "wfty") "tlean_k_whnf" [R "st", R "fty", R "f32"] ] ++
                                           stLoadSPArr (R "ftg") OFF_E_TAG (R "wfty") 180 ++
                                           stLoadSPArr (R "fdom") OFF_E_A (R "wfty") 190 ++
                                           [ .cmpi64 (R "f_pi") .eq (R "ftg") (R "c5") ])
                                      , .ifI64 (R "ap_sub") (R "f_pi")
                                          [ .ops
                                              [ .callI64 (R "ksmi_a") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                                              , .cmpi64 (R "has_sma") .eq (R "ksmi_a") (R "c45")
                                              ]
                                          , .ifI64 (R "sma_d") (R "has_sma")
                                              [ .ops [ .callI64 (R "bsm_a") "tlean_surf_bump" [R "st"] ] ]
                                              (R "c0") [] (R "c0")
                                          , .ops
                                              [ .callI64 (R "ksub") "tlean_surf_parse_tactic" [R "st", R "fdom", R "d1"]
                                              , .callI64 (R "kap") "tlean_k_alloc_e" [R "st", R "c3", R "kf", R "ksub", R "c0"]
                                              ]
                                          ]
                                          (R "kap")
                                          [ .ops (stStoreSP S_ERR (R "c1") 200) ]
                                          (R "c0")
                                      ]
                                      (R "ap_sub")
                                  ]
                                  (R "ap_v")
                                  [ .ops (stStoreSP S_ERR (R "c1") 205) ]
                                  (R "c0")
                              ]
                              (R "r_ap")
                              [ .ops (stStoreSP S_ERR (R "c1") 210) ]
                              (R "c0")
                          ]
                          (R "r5")
                      ]
                      (R "r4")
                  ]
                  (R "r3")
              ]
              (R "r2")
          ]
          (R "r1")
          [ .ops (stStoreSP S_ERR (R "c1") 220) ]
          (R "c0")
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
           , .constI64 (R "c10") 10
           , .constI64 (R "c11") 11
           , .constI64 (R "c12") 12
           , .constI64 (R "c13") 13
           , .constI64 (R "c14") 14
           , .constI64 (R "c15") 15
           , .constI64 (R "c16") 16
           , .constI64 (R "c25") 25
           , .constI64 (R "c33") 33
           , .constI64 (R "c36") 36
           , .constI64 (R "c37") 37
           , .constI64 (R "c38") 38
           , .constI64 (R "c46") 46
           , .constI64 (R "c47") 47
           , .constI64 (R "c50") 50
           , .constI64 (R "c51") 51
           , .constI64 (R "c52") 52
           , .constI64 (R "c53") 53
           , .constI64 (R "c60") 60
           , .constI64 (R "c64") 64
           , .constI64 (R "c76") 76
           , .constI64 (R "c77") 77
           , .constI64 (R "nf") 999999
           , .constI64 (R "f32") 32
           , .callI64 (R "k0") "tlean_surf_peek_kind_at" [R "st", R "c0"]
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
           , .cmpi64 (R "is_ax") .eq (R "k0") (R "c11")
           , .cmpi64 (R "is_df") .eq (R "k0") (R "c12")
           , .cmpi64 (R "is_th") .eq (R "k0") (R "c13")
           , .cmpi64 (R "is_in") .eq (R "k0") (R "c14")
           , .cmpi64 (R "is_st") .eq (R "k0") (R "c15")
           , .ori1 (R "is_dt") (R "is_df") (R "is_th")
           , .ori1 (R "is_is") (R "is_in") (R "is_st")
           ] ++
           stLoadSP (R "saved_nuniv") S_NUNIV 10 ++
           stLoadSP (R "saved_nloc") S_NLOC 20)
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
              [ .callI64 (R "bmn") "tlean_surf_bump" [R "st"]
              , .callI64 (R "ex_id") "tlean_surf_expect" [R "st", R "c1"]
              ]
          , .whileI64 "opi" [R "c0"]
              [R "ocnt"]
              [ .callI64 (R "opk") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "op_id") .eq (R "opk") (R "c1")
              , .cmpi64 (R "op_lt") .ult (R "ocnt") (R "c64")
              , .andi1 (R "op_1") (R "is_op") (R "op_id")
              , .andi1 (R "op_go") (R "op_1") (R "op_lt")
              ]
              (R "op_go")
              [R "bocnt"]
              [ .callI64 (R "bm_oi") "tlean_surf_bump" [R "st"]
              , .addi64 (R "bocnt1") (R "bocnt") (R "c1")
              ]
              [R "bocnt1"]
          , .ops
              [ .callI64 (R "opk_in") "tlean_surf_peek_kind_at" [R "st", R "c0"]
              , .cmpi64 (R "is_opin") .eq (R "opk_in") (R "c76")
              , .andi1 (R "do_in") (R "is_op") (R "is_opin")
              ]
          , .ifI64 (R "r_opin") (R "do_in")
              [ .ops [ .callI64 (R "bm_in") "tlean_surf_bump" [R "st"] ] ]
              (R "ex_id") [] (R "ex_id")
          ]
          (R "r_opin")
          -- end [<id>] / section [<id>]
          [ .ifI64 (R "r_esc") (R "is_esc")
              [ .ops
                  [ .callI64 (R "bme") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "ke_n") "tlean_surf_peek_kind_at" [R "st", R "c0"]
                  , .cmpi64 (R "has_eid") .eq (R "ke_n") (R "c1")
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
                  [ .callI64 (R "bm2") "tlean_surf_bump" [R "st"]
                  , .callI64 (R "ce") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                  , .callI64 (R "cty") "tlean_k_infer_type" [R "st", R "ce", R "f32"]
                  , .cmpi64 (R "ok2") .ugt (R "cty") (R "c0")
                  , .selectI64 (R "rc2") (R "ok2") (R "c1") (R "c0")
                  ]
              ]
              (R "rc2")
              -- axiom / def / theorem / inductive / structure
              [ .ops
                  [ .ori1 (R "is_anyd") (R "is_ax") (R "is_dt")
                  , .ori1 (R "is_decl") (R "is_anyd") (R "is_is")
                  ]
              , .ifI64 (R "r_dc") (R "is_decl")
                  [ .ops
                      [ .callI64 (R "bmd") "tlean_surf_bump" [R "st"]
                      , .callI64 (R "dnm") "tlean_surf_peek_val_at" [R "st", R "c0"]
                      , .callI64 (R "exnm") "tlean_surf_expect" [R "st", R "c1"]
                      , .callI64 (R "dup") "tlean_surf_lookup_sym" [R "st", R "dnm"]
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
                      -- Build upool from explicit TMP_U or saved_nuniv
                      , .ops [ .cmpi64 (R "use_ex") .ugt (R "r_br") (R "c0") ]
                      , .ifI64 (R "upool") (R "use_ex")
                          [ .whileI64 "eup" [R "r_br", R "c0"]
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
                          [ .whileI64 "sup" [R "saved_nuniv", R "c0"]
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
                          [ .selectI64 (R "num_u") (R "use_ex") (R "r_br") (R "saved_nuniv")
                          -- For inductive, pre-register symbol for self-reference
                          , .callI64 (R "rself") "tlean_surf_reg_sym" [R "st", R "dnm", R "dcid", R "num_u"]
                          ]
                      -- Parse binder prefix (x : T) / {x : T}
                      , .whileStmts "db" [R "c0", R "c1"]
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
                              [ .ops [ .callI64 (R "opk") "tlean_surf_bump" [R "st"] ]
                              , .whileI64 "dbn" [R "bnb"]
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
                                   [ .addi64 (R "bni1") (R "bni") (R "c1") ])
                                  [R "bni1"]
                              , .ops
                                  [ .callI64 (R "excl") "tlean_surf_expect" [R "st", R "c37"]
                                  , .callI64 (R "bty") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                                  , .callI64 (R "bmc2") "tlean_surf_bump" [R "st"]
                                  ]
                              , .whileI64 "dbp" [R "bnb"]
                                  [R "pi"]
                                  [ .cmpi64 (R "plt") .ult (R "pi") (.proj "dbn" 0) ]
                                  (R "plt")
                                  [R "bpi"]
                                  (stLoadSPArr (R "ph") OFF_S_BIND_HASH (R "bpi") 220 ++
                                   [ .constI64 (R "f32_l") 32
                                   , .subi64 (R "lsh") (R "bpi") (R "bnb")
                                   , .callI64 (R "bty_l") "tlean_k_e_lift" [R "st", R "bty", R "c0", R "lsh", R "f32_l"]
                                   , .callI64 (R "plb") "tlean_surf_push_loc" [R "st", R "ph", R "bty_l"]
                                   , .addi64 (R "bpi1") (R "bpi") (R "c1")
                                   ])
                                  [R "bpi1"]
                              ]
                              (.proj "dbn" 0)
                              [ .ops [ .addi64 (R "z") (R "bnb") (R "c0") ] ]
                              (R "z")
                          , .ops [ .selectI64 (R "ngo") (R "isb1") (R "c1") (R "c0") ]
                          ]
                          [R "rbg", R "ngo"]
                      , .ops [ .addi64 (R "nbinders") (.proj "db" 0) (R "c0") ]
                      -- Dispatch axiom vs def/theorem vs inductive/structure
                      , .ifI64 (R "d_ok") (R "is_ax")
                          [ .ops
                              [ .callI64 (R "excl2") "tlean_surf_expect" [R "st", R "c37"]
                              , .callI64 (R "aty") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                              , .callI64 (R "ppa") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                              ]
                          , .whileI64 "axw" [R "nbinders", R "aty"]
                              [R "wi", R "wacc"]
                              [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                              (R "wg0")
                              [R "bwi", R "bwacc"]
                              ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                               , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                               ] ++
                               stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 240 ++
                               [ .callI64 (R "nwacc") "tlean_k_alloc_e" [R "st", R "c5", R "wty", R "bwacc", R "c0"] ])
                              [R "bwi1", R "nwacc"]
                          , .ops
                              ([ .callI64 (R "asrt") "tlean_surf_sort_level" [R "st", (.proj "axw" 1)]
                               , .cmpi64 (R "aerr") .eq (R "asrt") (R "c0")
                               ] ++
                               stLoadSP (R "se_ax") S_ERR 250 ++
                               [ .cmpi64 (R "se_ax0") .eq (R "se_ax") (R "c0") ] ++
                               stStoreSPArr OFF_C_DEF (R "dcid") (R "c1") 260 ++
                               stStoreSPArr OFF_C_TY (R "dcid") (.proj "axw" 1) 270 ++
                               stStoreSPArr OFF_C_UPARAMS (R "dcid") (R "upool") 280 ++
                               stStoreSPArr OFF_C_NPARAMS (R "dcid") (R "num_u") 290 ++
                               [ .selectI64 (R "ax_rc") (R "se_ax0") (R "c1") (R "c0") ])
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
                                      , .callI64 (R "ppd") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                                      ]
                                  , .whileI64 "dfw" [R "nbinders", R "dty", R "dval"]
                                      [R "wi", R "wt", R "wv"]
                                      [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                                      (R "wg0")
                                      [R "bwi", R "bwt", R "bwv"]
                                      ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                                       , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                                       ] ++
                                       stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 300 ++
                                       [ .callI64 (R "nwt") "tlean_k_alloc_e" [R "st", R "c5", R "wty", R "bwt", R "c0"]
                                       , .callI64 (R "nwv") "tlean_k_alloc_e" [R "st", R "c4", R "wty", R "bwv", R "c0"]
                                       ])
                                      [R "bwi1", R "nwt", R "nwv"]
                                  , .ops
                                      ([ .callI64 (R "dsrt") "tlean_k_infer_type" [R "st", (.proj "dfw" 1), R "f32"]
                                       , .callI64 (R "dsrtw") "tlean_k_whnf" [R "st", R "dsrt", R "f32"]
                                       ] ++
                                       stLoadSPArr (R "dtg") OFF_E_TAG (R "dsrtw") 310 ++
                                       [ .callI64 (R "dvty") "tlean_k_infer_type" [R "st", (.proj "dfw" 2), R "f32"]
                                       , .callI64 (R "deq") "tlean_k_is_def_eq" [R "st", R "dvty", (.proj "dfw" 1), R "f32"]
                                       , .cmpi64 (R "ds1") .eq (R "dtg") (R "c1")
                                       , .cmpi64 (R "dv_nz") .ugt (R "dvty") (R "c0")
                                       , .cmpi64 (R "deq1") .eq (R "deq") (R "c1")
                                       , .andi1 (R "d1") (R "ds1") (R "dv_nz")
                                       , .andi1 (R "d2") (R "d1") (R "deq1")
                                       ] ++
                                       stLoadSP (R "se_df") S_ERR 320 ++
                                       [ .cmpi64 (R "se_df0") .eq (R "se_df") (R "c0")
                                       , .andi1 (R "dok1") (R "d2") (R "se_df0")
                                       ] ++
                                       stStoreSPArr OFF_C_DEF (R "dcid") (R "c2") 330 ++
                                       stStoreSPArr OFF_C_TY (R "dcid") (.proj "dfw" 1) 340 ++
                                       stStoreSPArr OFF_C_VAL (R "dcid") (.proj "dfw" 2) 350 ++
                                       stStoreSPArr OFF_C_UPARAMS (R "dcid") (R "upool") 360 ++
                                       stStoreSPArr OFF_C_NPARAMS (R "dcid") (R "num_u") 370 ++
                                       [ .selectI64 (R "df_rc1") (R "dok1") (R "c1") (R "c0") ])
                                  ]
                                  (R "df_rc1")
                                  [ .ops
                                      [ .callI64 (R "exce2") "tlean_surf_expect" [R "st", R "c38"]
                                      , .callI64 (R "dval2") "tlean_surf_parse_expr" [R "st", R "c0", R "c0"]
                                      , .callI64 (R "dty2") "tlean_k_infer_type" [R "st", R "dval2", R "f32"]
                                      , .callI64 (R "ppd2") "tlean_surf_pop_locs" [R "st", R "saved_nloc"]
                                      ]
                                  , .whileI64 "dfw2" [R "nbinders", R "dty2", R "dval2"]
                                      [R "wi", R "wt", R "wv"]
                                      [ .cmpi64 (R "wg0") .ugt (R "wi") (R "c0") ]
                                      (R "wg0")
                                      [R "bwi", R "bwt", R "bwv"]
                                      ([ .subi64 (R "bwi1") (R "bwi") (R "c1")
                                       , .addi64 (R "lwidx") (R "saved_nloc") (R "bwi1")
                                       ] ++
                                       stLoadSPArr (R "wty") OFF_S_LOC_TY (R "lwidx") 380 ++
                                       [ .callI64 (R "nwt") "tlean_k_alloc_e" [R "st", R "c5", R "wty", R "bwt", R "c0"]
                                       , .callI64 (R "nwv") "tlean_k_alloc_e" [R "st", R "c4", R "wty", R "bwv", R "c0"]
                                       ])
                                      [R "bwi1", R "nwt", R "nwv"]
                                  , .ops
                                      ([ .cmpi64 (R "d2_nz") .ugt (R "dty2") (R "c0") ] ++
                                       stLoadSP (R "se_df2") S_ERR 390 ++
                                       [ .cmpi64 (R "se_df20") .eq (R "se_df2") (R "c0")
                                       , .andi1 (R "dok2") (R "d2_nz") (R "se_df20")
                                       ] ++
                                       stStoreSPArr OFF_C_DEF (R "dcid") (R "c2") 400 ++
                                       stStoreSPArr OFF_C_TY (R "dcid") (.proj "dfw2" 1) 410 ++
                                       stStoreSPArr OFF_C_VAL (R "dcid") (.proj "dfw2" 2) 420 ++
                                       stStoreSPArr OFF_C_UPARAMS (R "dcid") (R "upool") 430 ++
                                       stStoreSPArr OFF_C_NPARAMS (R "dcid") (R "num_u") 440 ++
                                       [ .selectI64 (R "df_rc2") (R "dok2") (R "c1") (R "c0") ])
                                  ]
                                  (R "df_rc2")
                              ]
                              (R "r_dt2")
                              -- inductive / structure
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
                              , .whileStmts "ct" [R "c0", R "c0"]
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
                          (R "r_dt")
                      , .ops (stStoreSP S_NUNIV (R "saved_nuniv") 500)
                      ]
                      (R "d_ok")
                  ]
                  (R "r_dup")
                  [ .ops (stStoreSP S_ERR (R "c1") 510) ]
                  (R "c0")
              ]
              (R "r_dc")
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
           , .constI64 (R "c65536") 65536
           , .constI64 (R "imp_cap") S_IMP_CAP
           ] ++
           stLoadSP (R "icnt") S_IMP_CNT 10 ++
           stLoadSP (R "dep") S_IMP_DEPTH 20)
      , .whileI64 "fi" [R "c0", R "c0"]
          [R "i", R "fst"]
          [ .cmpi64 (R "lt") .ult (R "i") (R "icnt")
          , .cmpi64 (R "st0") .eq (R "fst") (R "c0")
          , .andi1 (R "go") (R "lt") (R "st0")
          ]
          (R "go")
          [R "bi", R "bfst"]
          (stLoadSPArr (R "ih") OFF_S_IMP_HASH (R "bi") 30 ++
           stLoadSPArr (R "ist") OFF_S_IMP_STATE (R "bi") 40 ++
           [ .cmpi64 (R "eq") .eq (R "ih") (R "mh")
           , .selectI64 (R "nfst") (R "eq") (R "ist") (R "bfst")
           , .addi64 (R "bi1") (R "bi") (R "c1")
           ])
          [R "bi1", R "nfst"]
      , .ops
          [ .cmpi64 (R "is_done") .eq (.proj "fi" 1) (R "c2") ]
      , .ifI64 (R "res") (R "is_done")
          []
          (R "c1")
          [ .ops
              [ .cmpi64 (R "dok") .ult (R "dep") (R "c32")
              , .cmpi64 (R "cok") .ult (R "icnt") (R "imp_cap")
              , .cmpi64 (R "ncyc") .eq (.proj "fi" 1) (R "c0")
              , .andi1 (R "g1") (R "dok") (R "cok")
              , .andi1 (R "can_load") (R "g1") (R "ncyc")
              ]
          , .ifI64 (R "r_load") (R "can_load")
              [ .ops
                  (stStoreSPArr OFF_S_IMP_HASH (R "icnt") (R "mh") 50 ++
                   stStoreSPArr OFF_S_IMP_STATE (R "icnt") (R "c1") 60 ++
                   [ .addi64 (R "icnt1") (R "icnt") (R "c1") ] ++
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
                      , .callVoidExtern "free" [R "pbuf"] [.ptr]
                      , .callExtern (R "fbuf") "calloc" [R "c65536", R "c1"] [.i64, .i64] .ptr
                      ]
                  , .whileStmts "frd" [R "c0", R "c0"]
                      [R "flen", R "feof"]
                      [ .cmpi64 (R "fltb") .ult (R "flen") (R "c65536")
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
                       [ .addi64 (R "dep1") (R "dep") (R "c1") ] ++
                       stStoreSP S_IMP_DEPTH (R "dep1") 170 ++
                       stStoreSP S_TOK_BASE (R "sv_nt") 180 ++
                       [ .callI64 (R "lx_ok") "tlean_surf_lex" [R "st", R "fbuf", (.proj "frd" 0)]
                       , .callVoidExtern "free" [R "fbuf"] [.ptr]
                       , .cmpi64 (R "lx1") .eq (R "lx_ok") (R "c1")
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
                       [ .cmpi64 (R "r_lx1") .eq (R "r_lx") (R "c1")
                       , .selectI64 (R "fstate") (R "r_lx1") (R "c2") (R "c1")
                       ] ++
                       stStoreSPArr OFF_S_IMP_STATE (R "icnt") (R "fstate") 290)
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
           , .constI64 (R "c65536") 65536
           , .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c45") 45
           , .constI64 (R "c73") 73
           , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
           , .callExtern (R "buf") "calloc" [R "c65536", R "c1"] [.i64, .i64] .ptr
           , .callI64 (R "init1") "tlean_k_init" [R "st"]
           , .callI64 (R "init2") "tlean_k_init_prelude" [R "st"]
           ] ++
           stStoreSP S_TOK_BASE (R "c0") 100 ++
           stStoreSP S_STR_LEN (R "c0") 110 ++
           stStoreSP S_INC_CNT (R "c0") 120 ++
           stStoreSP S_INC_BLEN (R "c0") 130 ++
           stStoreSP S_IMP_CNT (R "c0") 140 ++
           stStoreSP S_IMP_DEPTH (R "c0") 150 ++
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
      , .ops [ .cmpi64 (R "us1") .eq (R "use_stdin") (R "c1") ]
      , .whileStmts "rd" [R "c0", R "c0"]
          [R "len", R "eof"]
          [ .cmpi64 (R "lt_b") .ult (R "len") (R "c65536")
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
          , .cmpi64 (R "lx1") .eq (R "lx_ok") (R "c1")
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
               [ .cmpi64 (R "se0") .eq (R "se_f") (R "c0")
               , .cmpi64 (R "de0") .eq ((.proj "dc" 0)) (R "c0")
               , .andi1 (R "okf") (R "se0") (R "de0")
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
  [ lowerSurfSortLevel
  , lowerSurfCanStartAtom
  , lowerSurfParseAtom
  , lowerSurfSkipAtom
  , lowerSurfParseApp
  , lowerSurfParseAdd
  , lowerSurfParseEq
  , lowerSurfParseExpr
  , lowerSurfParseTactic
  , lowerSurfCheckDecl
  , lowerSurfAddIncDir
  , lowerSurfAddIncCstr
  , lowerSurfRegParentDir
  , lowerSurfImportMod
  , lowerCheckLeanStreamArgs
  , lowerCheckLeanStream
  , lowerCheckLeanFileArgs
  , lowerCheckLeanFile
  , lowerCheckLeanStdin
  ]

end Titanium.Codegen