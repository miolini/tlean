import Titanium.Codegen.SurfaceLower

namespace Titanium.Codegen

private def R (s : String) : Reg := Reg.named s

private def stLoadOL (dst : Reg) (off : Nat) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) off
  , .gepI64 (Reg.tmp (tid + 1)) (R "st") (Reg.tmp tid)
  , .loadI64Ptr dst (Reg.tmp (tid + 1))
  ]

private def stStoreOL (off : Nat) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) off
  , .gepI64 (Reg.tmp (tid + 1)) (R "st") (Reg.tmp tid)
  , .storeI64Ptr val (Reg.tmp (tid + 1))
  ]

private def stLoadOLArr (dst : Reg) (baseOff : Nat) (idx : Reg) (tid : Nat) : List MLIROp :=
  let m := 5000000 + tid * 16
  if baseOff == OFF_E_TAG then
    [ .constI64 (.tmp m) OFF_E_AOS
    , .constI64 (.tmp (m + 1)) 2
    , .shli64 (.tmp (m + 2)) idx (.tmp (m + 1))
    , .addi64 (.tmp (m + 3)) (.tmp m) (.tmp (m + 2))
    , .gepI64 (.tmp (m + 4)) (R "st") (.tmp (m + 3))
    , .loadI64Ptr (.tmp (m + 5)) (.tmp (m + 4))
    , .constI64 (.tmp (m + 6)) E_TAG_MASK
    , .andi64 dst (.tmp (m + 5)) (.tmp (m + 6))
    ]
  else if baseOff == OFF_E_A || baseOff == OFF_E_B || baseOff == OFF_E_C then
    let w := if baseOff == OFF_E_A then 1 else if baseOff == OFF_E_B then 2 else 3
    [ .constI64 (.tmp m) (OFF_E_AOS + w)
    , .constI64 (.tmp (m + 1)) 2
    , .shli64 (.tmp (m + 2)) idx (.tmp (m + 1))
    , .addi64 (.tmp (m + 3)) (.tmp m) (.tmp (m + 2))
    , .gepI64 (.tmp (m + 4)) (R "st") (.tmp (m + 3))
    , .loadI64Ptr dst (.tmp (m + 4))
    ]
  else if baseOff == OFF_E_DEF then
    [ .constI64 (.tmp m) OFF_E_AOS
    , .constI64 (.tmp (m + 1)) 2
    , .shli64 (.tmp (m + 2)) idx (.tmp (m + 1))
    , .addi64 (.tmp (m + 3)) (.tmp m) (.tmp (m + 2))
    , .gepI64 (.tmp (m + 4)) (R "st") (.tmp (m + 3))
    , .loadI64Ptr (.tmp (m + 5)) (.tmp (m + 4))
    , .constI64 (.tmp (m + 6)) E_DEF_SHIFT
    , .shrui64 dst (.tmp (m + 5)) (.tmp (m + 6))
    ]
  else
    [ .constI64 (Reg.tmp tid) baseOff
    , .addi64 (Reg.tmp (tid + 1)) (Reg.tmp tid) idx
    , .gepI64 (Reg.tmp (tid + 2)) (R "st") (Reg.tmp (tid + 1))
    , .loadI64Ptr dst (Reg.tmp (tid + 2))
    ]

private def stStoreOLArr (baseOff : Nat) (idx : Reg) (val : Reg) (tid : Nat) : List MLIROp :=
  let m := 5000000 + tid * 16
  if baseOff == OFF_E_A || baseOff == OFF_E_B || baseOff == OFF_E_C then
    let w := if baseOff == OFF_E_A then 1 else if baseOff == OFF_E_B then 2 else 3
    [ .constI64 (.tmp m) (OFF_E_AOS + w)
    , .constI64 (.tmp (m + 1)) 2
    , .shli64 (.tmp (m + 2)) idx (.tmp (m + 1))
    , .addi64 (.tmp (m + 3)) (.tmp m) (.tmp (m + 2))
    , .gepI64 (.tmp (m + 4)) (R "st") (.tmp (m + 3))
    , .storeI64Ptr val (.tmp (m + 4))
    ]
  else
    [ .constI64 (Reg.tmp tid) baseOff
    , .addi64 (Reg.tmp (tid + 1)) (Reg.tmp tid) idx
    , .gepI64 (Reg.tmp (tid + 2)) (R "st") (Reg.tmp (tid + 1))
    , .storeI64Ptr val (Reg.tmp (tid + 2))
    ]

private def emitAsciiStep (buf : Reg) (pos : Reg) (idx : Nat) (b : Nat) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) idx
  , .addi64 (Reg.tmp (tid + 1)) pos (Reg.tmp tid)
  , .gepI8 (Reg.tmp (tid + 2)) buf (Reg.tmp (tid + 1))
  , .constI64 (Reg.tmp (tid + 3)) b
  , .trunci64to8 (Reg.tmp (tid + 4)) (Reg.tmp (tid + 3))
  , .storeI8Ptr (Reg.tmp (tid + 4)) (Reg.tmp (tid + 2))
  ]

private def emitAsciiAt (buf : Reg) (pos : Reg) (bs : List Nat) (tid : Nat) : List MLIROp :=
  let n := bs.length
  let (_, ops) := bs.foldl
    (fun (p : Nat × List MLIROp) b =>
      let (idx, acc) := p
      (idx + 1, acc ++ emitAsciiStep buf pos idx b (tid + idx * 6)))
    (0, [])
  ops ++
  [ .constI64 (Reg.tmp (tid + n * 6)) n ]

/-- `@tlean_olean_u64(%buf, %off) -> i64` (little-endian 8-byte read) -/
def lowerOleanU64 : MLIRFunc :=
  { name := "tlean_olean_u64"
  , params := [(R "buf", .ptr), (R "off", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "u64w" 1
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c8") 8
          , .constI64 (R "c256") 256
          ]
      , .whileI64 "u64w" [R "c0", R "c0", R "c1"]
          [R "i", R "acc", R "mul"]
          [ .cmpi64 (R "lt") .ult (R "i") (R "c8") ]
          (R "lt")
          [R "bi", R "bacc", R "bmul"]
          [ .addi64 (R "boff") (R "off") (R "bi")
          , .gepI8 (R "bp") (R "buf") (R "boff")
          , .loadI8Ptr (R "b8") (R "bp")
          , .extui8to64 (R "b64") (R "b8")
          , .mulI64 (R "term") (R "b64") (R "bmul")
          , .addi64 (R "nacc") (R "bacc") (R "term")
          , .mulI64 (R "nmul") (R "bmul") (R "c256")
          , .addi64 (R "bi1") (R "bi") (R "c1")
          ]
          [R "bi1", R "nacc", R "nmul"]
      ]
  }

/-- `@tlean_olean_u32(%buf, %off) -> i64` (little-endian 4-byte read) -/
def lowerOleanU32 : MLIRFunc :=
  { name := "tlean_olean_u32"
  , params := [(R "buf", .ptr), (R "off", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "u32w" 1
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c4") 4
          , .constI64 (R "c256") 256
          ]
      , .whileI64 "u32w" [R "c0", R "c0", R "c1"]
          [R "i", R "acc", R "mul"]
          [ .cmpi64 (R "lt") .ult (R "i") (R "c4") ]
          (R "lt")
          [R "bi", R "bacc", R "bmul"]
          [ .addi64 (R "boff") (R "off") (R "bi")
          , .gepI8 (R "bp") (R "buf") (R "boff")
          , .loadI8Ptr (R "b8") (R "bp")
          , .extui8to64 (R "b64") (R "b8")
          , .mulI64 (R "term") (R "b64") (R "bmul")
          , .addi64 (R "nacc") (R "bacc") (R "term")
          , .mulI64 (R "nmul") (R "bmul") (R "c256")
          , .addi64 (R "bi1") (R "bi") (R "c1")
          ]
          [R "bi1", R "nacc", R "nmul"]
      ]
  }

/-- `@tlean_olean_deref(%base, %hdr_sz, %flen, %raw) -> i64` (`0` if scalar or out-of-bounds) -/
def lowerOleanDeref : MLIRFunc :=
  { name := "tlean_olean_deref"
  , params := [(R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "raw", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .andi64 (R "is_sc") (R "raw") (R "c1")
          , .cmpi64 (R "is_ptr") .eq (R "is_sc") (R "c0")
          , .cmpi64 (R "lt_base") .ult (R "raw") (R "base")
          , .selectI64 (R "ge_base64") (R "lt_base") (R "c0") (R "c1")
          , .cmpi64 (R "ge_base") .eq (R "ge_base64") (R "c1")
          , .andi1 (R "p1") (R "is_ptr") (R "ge_base")
          , .subi64 (R "off") (R "raw") (R "base")
          , .cmpi64 (R "lt_hdr") .ult (R "off") (R "hdr_sz")
          , .selectI64 (R "ge_hdr64") (R "lt_hdr") (R "c0") (R "c1")
          , .cmpi64 (R "ge_hdr") .eq (R "ge_hdr64") (R "c1")
          , .addi64 (R "off8") (R "off") (R "c8")
          , .cmpi64 (R "lt_fl") .ult (R "off8") (R "flen")
          , .cmpi64 (R "eq_fl") .eq (R "off8") (R "flen")
          , .ori1 (R "le_fl") (R "lt_fl") (R "eq_fl")
          , .andi64 (R "al7") (R "off") (R "c7")
          , .cmpi64 (R "al_ok") .eq (R "al7") (R "c0")
          , .andi1 (R "p2") (R "ge_hdr") (R "le_fl")
          , .andi1 (R "p3") (R "p1") (R "p2")
          , .andi1 (R "ok") (R "p3") (R "al_ok")
          , .selectI64 (R "res") (R "ok") (R "off") (R "c0")
          ]
      ]
  }

/-- `@tlean_olean_hash_name(%buf, %base, %hdr_sz, %flen, %raw, %depth) -> i64` (`0` if invalid) -/
def lowerOleanHashName : MLIRFunc :=
  { name := "tlean_olean_hash_name"
  , params := [(R "buf", .ptr), (R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "raw", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c9") 9
          , .constI64 (R "c10") 10
          , .constI64 (R "c16") 16
          , .constI64 (R "c32") 32
          , .constI64 (R "c46") 46
          , .constI64 (R "c48") 48
          , .constI64 (R "c64") 64
          , .constI64 (R "c131") 131
          , .constI64 (R "c249") 249
          , .constI64 (R "c5381") 5381
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .cmpi64 (R "is_anon") .eq (R "raw") (R "c1")
          , .addi64 (R "d1") (R "depth") (R "c1")
          ]
      , .ifI64 (R "res") (R "dok")
          [ .ifI64 (R "r_an") (R "is_anon")
              []
              (R "c5381")
              [ .ops
                  [ .callI64 (R "off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "raw"]
                  , .cmpi64 (R "nz") .ugt (R "off") (R "c0")
                  ]
              , .ifI64 (R "r_nz") (R "nz")
                  [ .ops
                      [ .addi64 (R "t_off") (R "off") (R "c7")
                      , .gepI8 (R "tp") (R "buf") (R "t_off")
                      , .loadI8Ptr (R "t8") (R "tp")
                      , .extui8to64 (R "tag") (R "t8")
                      , .cmpi64 (R "is_str") .eq (R "tag") (R "c1")
                      , .cmpi64 (R "is_num") .eq (R "tag") (R "c2")
                      ]
                  , .ifI64 (R "r_str") (R "is_str")
                      [ .ops
                          [ .addi64 (R "p_off") (R "off") (R "c8")
                          , .addi64 (R "s_off") (R "off") (R "c16")
                          , .callI64 (R "pre_raw") "tlean_olean_u64" [R "buf", R "p_off"]
                          , .callI64 (R "str_raw") "tlean_olean_u64" [R "buf", R "s_off"]
                          , .cmpi64 (R "pre_anon") .eq (R "pre_raw") (R "c1")
                          , .callI64 (R "ph") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "pre_raw", R "d1"]
                          , .callI64 (R "soff") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "str_raw"]
                          , .cmpi64 (R "ph_ok") .ugt (R "ph") (R "c0")
                          , .cmpi64 (R "so_ok") .ugt (R "soff") (R "c0")
                          , .andi1 (R "ok1") (R "ph_ok") (R "so_ok")
                          ]
                      , .ifI64 (R "r_h") (R "ok1")
                          [ .ops
                              [ .addi64 (R "st_off") (R "soff") (R "c7")
                              , .gepI8 (R "stp") (R "buf") (R "st_off")
                              , .loadI8Ptr (R "st8") (R "stp")
                              , .extui8to64 (R "stag") (R "st8")
                              , .cmpi64 (R "is_249") .eq (R "stag") (R "c249")
                              , .addi64 (R "sz_off") (R "soff") (R "c8")
                              , .callI64 (R "sz") "tlean_olean_u64" [R "buf", R "sz_off"]
                              , .cmpi64 (R "sz_pos") .ugt (R "sz") (R "c0")
                              , .andi1 (R "s_ok") (R "is_249") (R "sz_pos")
                              ]
                          , .ifI64 (R "r_s") (R "s_ok")
                              [ .ops
                                  [ .subi64 (R "blen") (R "sz") (R "c1")
                                  , .addi64 (R "data_off") (R "soff") (R "c32")
                                  , .addi64 (R "end_off") (R "data_off") (R "blen")
                                  , .cmpi64 (R "lt_f") .ult (R "end_off") (R "flen")
                                  , .cmpi64 (R "eq_f") .eq (R "end_off") (R "flen")
                                  , .ori1 (R "in_b") (R "lt_f") (R "eq_f")
                                  , .mulI64 (R "ph131") (R "ph") (R "c131")
                                  , .addi64 (R "ph_dot") (R "ph131") (R "c46")
                                  , .selectI64 (R "h_init") (R "pre_anon") (R "c5381") (R "ph_dot")
                                  ]
                              , .ifI64 (R "r_ib") (R "in_b")
                                  [ .whileI64 "hs" [R "c0", R "h_init"]
                                      [R "i", R "h"]
                                      [ .cmpi64 (R "lt") .ult (R "i") (R "blen") ]
                                      (R "lt")
                                      [R "bi", R "bh"]
                                      [ .addi64 (R "co") (R "data_off") (R "bi")
                                      , .gepI8 (R "cp") (R "buf") (R "co")
                                      , .loadI8Ptr (R "c8b") (R "cp")
                                      , .extui8to64 (R "cb") (R "c8b")
                                      , .mulI64 (R "bh131") (R "bh") (R "c131")
                                      , .addi64 (R "nh") (R "bh131") (R "cb")
                                      , .addi64 (R "bi1") (R "bi") (R "c1")
                                      ]
                                      [R "bi1", R "nh"]
                                  ]
                                  (.proj "hs" 1)
                                  []
                                  (R "c0")
                              ]
                              (R "r_ib")
                              []
                              (R "c0")
                          ]
                          (R "r_s")
                          []
                          (R "c0")
                      ]
                      (R "r_h")
                      [ .ifI64 (R "r_num") (R "is_num")
                          [ .ops
                              [ .addi64 (R "np_off") (R "off") (R "c8")
                              , .addi64 (R "nv_off") (R "off") (R "c16")
                              , .callI64 (R "npre_raw") "tlean_olean_u64" [R "buf", R "np_off"]
                              , .callI64 (R "nval_raw") "tlean_olean_u64" [R "buf", R "nv_off"]
                              , .andi64 (R "n_sc") (R "nval_raw") (R "c1")
                              , .cmpi64 (R "n_is_sc") .eq (R "n_sc") (R "c1")
                              , .shrui64 (R "nval") (R "nval_raw") (R "c1")
                              , .cmpi64 (R "npre_anon") .eq (R "npre_raw") (R "c1")
                              , .callI64 (R "nph") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "npre_raw", R "d1"]
                              , .cmpi64 (R "nph_ok") .ugt (R "nph") (R "c0")
                              , .andi1 (R "nok") (R "n_is_sc") (R "nph_ok")
                              ]
                          , .ifI64 (R "r_nok") (R "nok")
                              [ .ops
                                  [ .mulI64 (R "nph131") (R "nph") (R "c131")
                                  , .addi64 (R "nph_dot") (R "nph131") (R "c46")
                                  , .selectI64 (R "nh_init") (R "npre_anon") (R "c5381") (R "nph_dot")
                                  ]
                              , .whileI64 "pw" [R "c1", R "c1"]
                                  [R "p", R "go"]
                                  [ .cmpi64 (R "g1") .eq (R "go") (R "c1") ]
                                  (R "g1")
                                  [R "bp", R "bgo"]
                                  [ .divui64 (R "q") (R "nval") (R "bp")
                                  , .cmpi64 (R "q_ge10") .ugt (R "q") (R "c9")
                                  , .mulI64 (R "bp10") (R "bp") (R "c10")
                                  , .selectI64 (R "np") (R "q_ge10") (R "bp10") (R "bp")
                                  , .selectI64 (R "ngo") (R "q_ge10") (R "c1") (R "c0")
                                  ]
                                  [R "np", R "ngo"]
                              , .whileI64 "dw" [(.proj "pw" 0), R "nval", R "nh_init"]
                                  [R "dp", R "drem", R "dh"]
                                  [ .cmpi64 (R "dp_gt0") .ugt (R "dp") (R "c0") ]
                                  (R "dp_gt0")
                                  [R "bdp", R "bdrem", R "bdh"]
                                  [ .divui64 (R "dig") (R "bdrem") (R "bdp")
                                  , .remui64 (R "ndrem") (R "bdrem") (R "bdp")
                                  , .addi64 (R "ch") (R "dig") (R "c48")
                                  , .mulI64 (R "bdh131") (R "bdh") (R "c131")
                                  , .addi64 (R "ndh") (R "bdh131") (R "ch")
                                  , .divui64 (R "ndp") (R "bdp") (R "c10")
                                  ]
                                  [R "ndp", R "ndrem", R "ndh"]
                              ]
                              (.proj "dw" 2)
                              []
                              (R "c0")
                          ]
                          (R "r_nok")
                          []
                          (R "c5381")
                      ]
                      (R "r_num")
                  ]
                  (R "r_str")
                  []
                  (R "c0")
              ]
              (R "r_nz")
          ]
          (R "r_an")
          []
          (R "c0")
      ]
  }

/-- `@tlean_olean_intern_cid(%st, %nm_h) -> i64` (`0` if symbol table full) -/
def lowerOleanInternCid : MLIRFunc :=
  { name := "tlean_olean_intern_cid"
  , params := [(R "st", .ptr), (R "nm_h", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "nf") 9999999
          , .constI64 (R "ccap") C_CAP
          , .callI64 (R "si") "tlean_surf_lookup_sym" [R "st", R "nm_h"]
          , .cmpi64 (R "found") .ult (R "si") (R "nf")
          ]
      , .ifI64 (R "res") (R "found")
          [ .ops (stLoadOLArr (R "ecid") OFF_S_SYM_CID (R "si") 10) ]
          (R "ecid")
          [ .ops
              (stLoadOL (R "ncid") S_NEXT_CID 20 ++
               [ .cmpi64 (R "cok") .ult (R "ncid") (R "ccap") ])
          , .ifI64 (R "r_ok") (R "cok")
              [ .ops
                  ([ .addi64 (R "ncid1") (R "ncid") (R "c1") ] ++
                   stStoreOL S_NEXT_CID (R "ncid1") 30 ++
                   [ .callI64 (R "rs") "tlean_surf_reg_sym" [R "st", R "nm_h", R "ncid", R "c0"] ])
              ]
              (R "ncid")
              []
              (R "c0")
          ]
          (R "r_ok")
      ]
  }

/-- `@tlean_olean_decode_level(%st, %buf, %base, %hdr_sz, %flen, %raw, %depth) -> i64` (`0` = zero or fallback) -/
def lowerOleanDecodeLevel : MLIRFunc :=
  { name := "tlean_olean_decode_level"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "raw", .i64), (R "depth", .i64)]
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
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c64") 64
          , .constI64 (R "mmask") S_OL_MEMO_MASK
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .cmpi64 (R "is_z") .eq (R "raw") (R "c1")
          , .addi64 (R "d1") (R "depth") (R "c1")
          ]
      , .ifI64 (R "res") (R "dok")
          [ .ifI64 (R "r_z") (R "is_z")
              [] (R "c0")
              [ .ops
                  [ .callI64 (R "off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "raw"]
                  , .cmpi64 (R "nz") .ugt (R "off") (R "c0")
                  ]
              , .ifI64 (R "r_nz") (R "nz")
                  [ .ops
                      ([ .shrui64 (R "w_off") (R "off") (R "c3")
                       , .andi64 (R "slot") (R "w_off") (R "mmask")
                       ] ++
                       stLoadOL (R "cur_gen") S_OL_GEN 10 ++
                       stLoadOLArr (R "m_gen") OFF_S_OL_MEMO_GEN (R "slot") 20 ++
                       stLoadOLArr (R "m_k") OFF_S_OL_MEMO_K (R "slot") 30 ++
                       stLoadOLArr (R "m_v") OFF_S_OL_MEMO_V (R "slot") 40 ++
                       [ .cmpi64 (R "g_eq") .eq (R "m_gen") (R "cur_gen")
                       , .cmpi64 (R "k_eq") .eq (R "m_k") (R "off")
                       , .cmpi64 (R "v_nz") .ugt (R "m_v") (R "c0")
                       , .andi1 (R "gk") (R "g_eq") (R "k_eq")
                       , .andi1 (R "memo_hit") (R "gk") (R "v_nz")
                       ])
                  , .ifI64 (R "r_mh") (R "memo_hit")
                      [] (R "m_v")
                      [ .ops
                          [ .addi64 (R "t_off") (R "off") (R "c7")
                          , .gepI8 (R "tp") (R "buf") (R "t_off")
                          , .loadI8Ptr (R "t8") (R "tp")
                          , .extui8to64 (R "tag") (R "t8")
                          , .addi64 (R "f0_o") (R "off") (R "c8")
                          , .addi64 (R "f1_o") (R "off") (R "c16")
                          , .callI64 (R "f0") "tlean_olean_u64" [R "buf", R "f0_o"]
                          , .cmpi64 (R "is_s") .eq (R "tag") (R "c1")
                          , .cmpi64 (R "is_m") .eq (R "tag") (R "c2")
                          , .cmpi64 (R "is_im") .eq (R "tag") (R "c3")
                          , .cmpi64 (R "is_pm") .eq (R "tag") (R "c4")
                          ]
                      , .ifI64 (R "r_s") (R "is_s")
                          [ .ops
                              [ .callI64 (R "u0") "tlean_olean_decode_level" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f0", R "d1"]
                              , .callI64 (R "us") "tlean_k_alloc_u" [R "st", R "c1", R "u0", R "c0"]
                              ]
                          ]
                          (R "us")
                          [ .ops [ .ori1 (R "is_bin") (R "is_m") (R "is_im") ]
                          , .ifI64 (R "r_b") (R "is_bin")
                              [ .ops
                                  [ .callI64 (R "f1") "tlean_olean_u64" [R "buf", R "f1_o"]
                                  , .callI64 (R "ua") "tlean_olean_decode_level" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f0", R "d1"]
                                  , .callI64 (R "ub") "tlean_olean_decode_level" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f1", R "d1"]
                                  , .selectI64 (R "utg") (R "is_m") (R "c2") (R "c3")
                                  , .callI64 (R "ubin") "tlean_k_alloc_u" [R "st", R "utg", R "ua", R "ub"]
                                  ]
                              ]
                              (R "ubin")
                              [ .ifI64 (R "r_pm") (R "is_pm")
                                  [ .ops
                                      [ .callI64 (R "nh") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "f0", R "c0"]
                                      , .callI64 (R "upm") "tlean_k_alloc_u" [R "st", R "c4", R "nh", R "c0"]
                                      ]
                                  ]
                                  (R "upm")
                                  []
                                  (R "c0")
                              ]
                              (R "r_pm")
                          ]
                          (R "r_b")
                      , .ops
                          (stStoreOLArr OFF_S_OL_MEMO_GEN (R "slot") (R "cur_gen") 50 ++
                           stStoreOLArr OFF_S_OL_MEMO_K (R "slot") (R "off") 60 ++
                           stStoreOLArr OFF_S_OL_MEMO_V (R "slot") (R "r_s") 70)
                      ]
                      (R "r_s")
                  ]
                  (R "r_mh")
                  []
                  (R "c0")
              ]
              (R "r_nz")
          ]
          (R "r_z")
          []
          (R "c0")
      ]
  }

/-- `@tlean_olean_decode_level_list(%st, %buf, %base, %hdr_sz, %flen, %raw, %depth) -> i64` -/
def lowerOleanDecodeLevelList : MLIRFunc :=
  { name := "tlean_olean_decode_level_list"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "raw", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c3") 3
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c64") 64
          , .constI64 (R "mmask") S_OL_MEMO_MASK
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .cmpi64 (R "is_nil") .eq (R "raw") (R "c1")
          , .addi64 (R "d1") (R "depth") (R "c1")
          ]
      , .ifI64 (R "res") (R "dok")
          [ .ifI64 (R "r_nil") (R "is_nil")
              [] (R "c0")
              [ .ops
                  [ .callI64 (R "off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "raw"]
                  , .cmpi64 (R "nz") .ugt (R "off") (R "c0")
                  ]
              , .ifI64 (R "r_nz") (R "nz")
                  [ .ops
                      ([ .shrui64 (R "w_off") (R "off") (R "c3")
                       , .andi64 (R "slot") (R "w_off") (R "mmask")
                       ] ++
                       stLoadOL (R "cur_gen") S_OL_GEN 10 ++
                       stLoadOLArr (R "m_gen") OFF_S_OL_MEMO_GEN (R "slot") 20 ++
                       stLoadOLArr (R "m_k") OFF_S_OL_MEMO_K (R "slot") 30 ++
                       stLoadOLArr (R "m_v") OFF_S_OL_MEMO_V (R "slot") 40 ++
                       [ .cmpi64 (R "g_eq") .eq (R "m_gen") (R "cur_gen")
                       , .cmpi64 (R "k_eq") .eq (R "m_k") (R "off")
                       , .cmpi64 (R "v_nz") .ugt (R "m_v") (R "c0")
                       , .andi1 (R "gk") (R "g_eq") (R "k_eq")
                       , .andi1 (R "memo_hit") (R "gk") (R "v_nz")
                       ])
                  , .ifI64 (R "r_mh") (R "memo_hit")
                      [] (R "m_v")
                      [ .ops
                          [ .addi64 (R "t_off") (R "off") (R "c7")
                          , .gepI8 (R "tp") (R "buf") (R "t_off")
                          , .loadI8Ptr (R "t8") (R "tp")
                          , .extui8to64 (R "tag") (R "t8")
                          , .cmpi64 (R "is_cons") .eq (R "tag") (R "c1")
                          ]
                      , .ifI64 (R "r_c") (R "is_cons")
                          [ .ops
                              [ .addi64 (R "hd_o") (R "off") (R "c8")
                              , .addi64 (R "tl_o") (R "off") (R "c16")
                              , .callI64 (R "hd_raw") "tlean_olean_u64" [R "buf", R "hd_o"]
                              , .callI64 (R "tl_raw") "tlean_olean_u64" [R "buf", R "tl_o"]
                              , .callI64 (R "u") "tlean_olean_decode_level" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "hd_raw", R "c0"]
                              , .callI64 (R "tl") "tlean_olean_decode_level_list" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "tl_raw", R "d1"]
                              , .callI64 (R "pl") "tlean_k_pool_cons" [R "st", R "u", R "tl"]
                              ]
                          ]
                          (R "pl")
                          []
                          (R "c0")
                      , .ops
                          (stStoreOLArr OFF_S_OL_MEMO_GEN (R "slot") (R "cur_gen") 50 ++
                           stStoreOLArr OFF_S_OL_MEMO_K (R "slot") (R "off") 60 ++
                           stStoreOLArr OFF_S_OL_MEMO_V (R "slot") (R "r_c") 70)
                      ]
                      (R "r_c")
                  ]
                  (R "r_mh")
                  []
                  (R "c0")
              ]
              (R "r_nz")
          ]
          (R "r_nil")
          []
          (R "c0")
      ]
  }

/-- `@tlean_olean_decode_name_list(%st, %buf, %base, %hdr_sz, %flen, %raw, %depth) -> i64` -/
def lowerOleanDecodeNameList : MLIRFunc :=
  { name := "tlean_olean_decode_name_list"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "raw", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c64") 64
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .cmpi64 (R "is_nil") .eq (R "raw") (R "c1")
          , .addi64 (R "d1") (R "depth") (R "c1")
          ]
      , .ifI64 (R "res") (R "dok")
          [ .ifI64 (R "r_nil") (R "is_nil")
              [] (R "c0")
              [ .ops
                  [ .callI64 (R "off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "raw"]
                  , .cmpi64 (R "nz") .ugt (R "off") (R "c0")
                  ]
              , .ifI64 (R "r_nz") (R "nz")
                  [ .ops
                      [ .addi64 (R "t_off") (R "off") (R "c7")
                      , .gepI8 (R "tp") (R "buf") (R "t_off")
                      , .loadI8Ptr (R "t8") (R "tp")
                      , .extui8to64 (R "tag") (R "t8")
                      , .cmpi64 (R "is_cons") .eq (R "tag") (R "c1")
                      ]
                  , .ifI64 (R "r_c") (R "is_cons")
                      [ .ops
                          [ .addi64 (R "hd_o") (R "off") (R "c8")
                          , .addi64 (R "tl_o") (R "off") (R "c16")
                          , .callI64 (R "hd_raw") "tlean_olean_u64" [R "buf", R "hd_o"]
                          , .callI64 (R "tl_raw") "tlean_olean_u64" [R "buf", R "tl_o"]
                          , .callI64 (R "nh") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "hd_raw", R "c0"]
                          , .callI64 (R "tl") "tlean_olean_decode_name_list" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "tl_raw", R "d1"]
                          , .callI64 (R "pl") "tlean_k_pool_cons" [R "st", R "nh", R "tl"]
                          ]
                      ]
                      (R "pl")
                      []
                      (R "c0")
                  ]
                  (R "r_c")
                  []
                  (R "c0")
              ]
              (R "r_nz")
          ]
          (R "r_nil")
          []
          (R "c0")
      ]
  }

/-- `@tlean_olean_list_len(%st, %pool) -> i64` -/
def lowerOleanListLen : MLIRFunc :=
  { name := "tlean_olean_list_len"
  , params := [(R "st", .ptr), (R "pool", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "lw" 1
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c64") 64
          , .constI64 (R "pcap") P_CAP
          ]
      , .whileI64 "lw" [R "pool", R "c0"]
          [R "cur", R "cnt"]
          [ .cmpi64 (R "nz") .ugt (R "cur") (R "c0")
          , .cmpi64 (R "plt") .ult (R "cur") (R "pcap")
          , .cmpi64 (R "clt") .ult (R "cnt") (R "c64")
          , .andi1 (R "g1") (R "nz") (R "plt")
          , .andi1 (R "go") (R "g1") (R "clt")
          ]
          (R "go")
          [R "bcur", R "bcnt"]
          (stLoadOLArr (R "nxt") OFF_P_NEXT (R "bcur") 10 ++
           [ .addi64 (R "bcnt1") (R "bcnt") (R "c1") ])
          [R "nxt", R "bcnt1"]
      ]
  }

/-- Read a tagged, NUL-terminated Lean String using its byte size, including embedded zeros. -/
def lowerOleanStringLiteral : MLIRFunc :=
  { name := "tlean_olean_string_literal"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "base", .i64), (R "hdr", .i64), (R "len", .i64), (R "raw", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "out"
  , stmts :=
      [ .ops
          [ .constI64 (R "z") 0, .constI64 (R "one") 1
          , .constI64 (R "seven") 7, .constI64 (R "eight") 8
          , .constI64 (R "header") 32, .constI64 (R "str") 249
          , .callI64 (R "off") "tlean_olean_deref" [R "base", R "hdr", R "len", R "raw"]
          , .cmpi64 (R "live") .ugt (R "off") (R "z")
          , .cmpi64 (R "inside") .ult (R "off") (R "len")
          , .subi64 (R "room") (R "len") (R "off")
          , .cmpi64 (R "space") .ugt (R "room") (R "header")
          , .andi1 (R "ptr") (R "live") (R "inside")
          , .andi1 (R "valid") (R "ptr") (R "space") ]
      , .ifI64 (R "out") (R "valid")
          [ .ops
              [ .addi64 (R "tagAt") (R "off") (R "seven")
              , .gepI8 (R "tp") (R "buf") (R "tagAt")
              , .loadI8Ptr (R "tb") (R "tp"), .extui8to64 (R "tag") (R "tb")
              , .cmpi64 (R "string") .eq (R "tag") (R "str")
              , .addi64 (R "szAt") (R "off") (R "eight")
              , .callI64 (R "size") "tlean_olean_u64" [R "buf", R "szAt"]
              , .subi64 (R "n") (R "size") (R "one")
              , .subi64 (R "available") (R "room") (R "header")
              , .cmpi64 (R "fits") .ult (R "n") (R "available")
              , .andi1 (R "ok") (R "string") (R "fits")
              , .addi64 (R "data") (R "off") (R "header") ]
          , .ifI64 (R "expr") (R "ok")
              [ .whileStmts "scan" [R "z", R "z"]
                  [R "i", R "id"]
                  [ .cmpi64 (R "more") .ult (R "i") (R "n") ] (R "more")
                  [R "j", R "prior"]
                  [ .ops
                      [ .addi64 (R "at") (R "data") (R "j")
                      , .gepI8 (R "p") (R "buf") (R "at")
                      , .loadI8Ptr (R "b") (R "p"), .extui8to64 (R "byte") (R "b")
                      , .callI64 (R "node") "tlean_surf_string_step" [R "st", R "prior", R "byte"]
                      , .addi64 (R "next") (R "j") (R "one") ] ]
                  [R "next", R "node"]
              , .ops [ .addi64 (R "last") (R "data") (R "n")
                     , .gepI8 (R "lp") (R "buf") (R "last")
                     , .loadI8Ptr (R "lb") (R "lp"), .extui8to64 (R "endByte") (R "lb")
                     , .cmpi64 (R "terminated") .eq (R "endByte") (R "z") ]
              , .ifI64 (R "result") (R "terminated")
                  [ .ops [ .callI64 (R "lit") "tlean_k_alloc_e" [R "st", R "eight", .proj "scan" 1, R "z", R "z"] ] ]
                  (R "lit") [] (R "z") ]
              (R "result") [] (R "z") ]
          (R "expr") [] (R "z") ]
  }

/-- `@tlean_olean_decode_expr(%st, %buf, %base, %hdr_sz, %flen, %raw, %depth) -> i64` (`0` if invalid) -/
def lowerOleanDecodeExpr : MLIRFunc :=
  { name := "tlean_olean_decode_expr"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "raw", .i64), (R "depth", .i64)]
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
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c9") 9
          , .constI64 (R "c10") 10
          , .constI64 (R "c11") 11
          , .constI64 (R "c16") 16
          , .constI64 (R "c24") 24
          , .constI64 (R "c32") 32
          , .constI64 (R "c256") 256
          , .constI64 (R "mmask") S_OL_MEMO_MASK
          , .cmpi64 (R "dok") .ult (R "depth") (R "c256")
          , .callI64 (R "off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "raw"]
          , .cmpi64 (R "nz") .ugt (R "off") (R "c0")
          , .andi1 (R "ok0") (R "dok") (R "nz")
          , .addi64 (R "d1") (R "depth") (R "c1")
          ]
      , .ifI64 (R "res") (R "ok0")
          [ .ops
              ([ .shrui64 (R "w_off") (R "off") (R "c3")
               , .andi64 (R "slot") (R "w_off") (R "mmask")
               ] ++
               stLoadOL (R "cur_gen") S_OL_GEN 10 ++
               stLoadOLArr (R "m_gen") OFF_S_OL_MEMO_GEN (R "slot") 20 ++
               stLoadOLArr (R "m_k") OFF_S_OL_MEMO_K (R "slot") 30 ++
               stLoadOLArr (R "m_v") OFF_S_OL_MEMO_V (R "slot") 40 ++
               [ .cmpi64 (R "g_eq") .eq (R "m_gen") (R "cur_gen")
               , .cmpi64 (R "k_eq") .eq (R "m_k") (R "off")
               , .cmpi64 (R "v_nz") .ugt (R "m_v") (R "c0")
               , .andi1 (R "gk") (R "g_eq") (R "k_eq")
               , .andi1 (R "memo_hit") (R "gk") (R "v_nz")
               ])
          , .ifI64 (R "r_mh") (R "memo_hit")
              [] (R "m_v")
              [ .ops
                  [ .addi64 (R "t_off") (R "off") (R "c7")
                  , .gepI8 (R "tp") (R "buf") (R "t_off")
                  , .loadI8Ptr (R "t8") (R "tp")
                  , .extui8to64 (R "tag") (R "t8")
                  , .addi64 (R "f0_o") (R "off") (R "c8")
                  , .addi64 (R "f1_o") (R "off") (R "c16")
                  , .addi64 (R "f2_o") (R "off") (R "c24")
                  , .addi64 (R "f3_o") (R "off") (R "c32")
                  , .callI64 (R "f0") "tlean_olean_u64" [R "buf", R "f0_o"]
                  , .cmpi64 (R "t0") .eq (R "tag") (R "c0")
                  , .cmpi64 (R "t3") .eq (R "tag") (R "c3")
                  , .cmpi64 (R "t4") .eq (R "tag") (R "c4")
                  , .cmpi64 (R "t5") .eq (R "tag") (R "c5")
                  , .cmpi64 (R "t6") .eq (R "tag") (R "c6")
                  , .cmpi64 (R "t7") .eq (R "tag") (R "c7")
                  , .cmpi64 (R "t8_e") .eq (R "tag") (R "c8")
                  , .cmpi64 (R "t9") .eq (R "tag") (R "c9")
                  , .cmpi64 (R "t10") .eq (R "tag") (R "c10")
                  , .cmpi64 (R "t11") .eq (R "tag") (R "c11")
                  ]
              -- 0: bvar
              , .ifI64 (R "dec_e") (R "t0")
                  [ .ops
                      [ .shrui64 (R "bv_i") (R "f0") (R "c1")
                      , .callI64 (R "e_bv") "tlean_k_alloc_e" [R "st", R "c0", R "bv_i", R "c0", R "c0"]
                      ]
                  ]
                  (R "e_bv")
                  -- 3: sort
                  [ .ifI64 (R "r_3") (R "t3")
                      [ .ops
                          [ .callI64 (R "su") "tlean_olean_decode_level" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f0", R "c0"]
                          , .callI64 (R "e_sr") "tlean_k_alloc_e" [R "st", R "c1", R "su", R "c0", R "c0"]
                          ]
                      ]
                      (R "e_sr")
                      -- 4: const
                      [ .ifI64 (R "r_4") (R "t4")
                          [ .ops
                              [ .callI64 (R "f1") "tlean_olean_u64" [R "buf", R "f1_o"]
                              , .callI64 (R "nh") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "f0", R "c0"]
                              , .callI64 (R "cid") "tlean_olean_intern_cid" [R "st", R "nh"]
                              , .callI64 (R "us") "tlean_olean_decode_level_list" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f1", R "c0"]
                              , .callI64 (R "e_cs") "tlean_k_alloc_e" [R "st", R "c2", R "cid", R "us", R "c0"]
                              ]
                          ]
                          (R "e_cs")
                          -- 5: app
                          [ .ifI64 (R "r_5") (R "t5")
                              [ .ops
                                  [ .callI64 (R "f1") "tlean_olean_u64" [R "buf", R "f1_o"]
                                  , .callI64 (R "efn") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f0", R "d1"]
                                  , .callI64 (R "earg") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f1", R "d1"]
                                  , .callI64 (R "e_ap") "tlean_k_alloc_e" [R "st", R "c3", R "efn", R "earg", R "c0"]
                                  ]
                              ]
                              (R "e_ap")
                              -- 6: lam / 7: forallE
                              [ .ops [ .ori1 (R "is_bd") (R "t6") (R "t7") ]
                              , .ifI64 (R "r_bd") (R "is_bd")
                                  [ .ops
                                      [ .callI64 (R "f1") "tlean_olean_u64" [R "buf", R "f1_o"]
                                      , .callI64 (R "f2") "tlean_olean_u64" [R "buf", R "f2_o"]
                                      , .callI64 (R "ety") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f1", R "d1"]
                                      , .callI64 (R "ebd") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f2", R "d1"]
                                      , .selectI64 (R "btg") (R "t6") (R "c4") (R "c5")
                                      , .callI64 (R "bn_raw") "tlean_olean_u64" [R "buf", R "f0_o"]
                                      , .callI64 (R "bn_hash") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "bn_raw", R "c0"]
                                      , .selectI64 (R "pi_name") (R "t7") (R "bn_hash") (R "c0")
                                      , .callI64 (R "e_bd") "tlean_k_alloc_e" [R "st", R "btg", R "ety", R "ebd", R "pi_name"]
                                      ]
                                  ]
                                  (R "e_bd")
                                  -- 8: letE
                                  [ .ifI64 (R "r_8") (R "t8_e")
                                      [ .ops
                                          [ .callI64 (R "f1") "tlean_olean_u64" [R "buf", R "f1_o"]
                                          , .callI64 (R "f2") "tlean_olean_u64" [R "buf", R "f2_o"]
                                          , .callI64 (R "f3") "tlean_olean_u64" [R "buf", R "f3_o"]
                                          , .callI64 (R "lty") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f1", R "d1"]
                                          , .callI64 (R "lval") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f2", R "d1"]
                                          , .callI64 (R "lbd") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f3", R "d1"]
                                          , .callI64 (R "e_lt") "tlean_k_alloc_e" [R "st", R "c6", R "lty", R "lval", R "lbd"]
                                          ]
                                      ]
                                      (R "e_lt")
                                      -- 9: lit
                                      [ .ifI64 (R "r_9") (R "t9")
                                          [ .ops
                                              [ .callI64 (R "loff") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "f0"]
                                              , .cmpi64 (R "lnz") .ugt (R "loff") (R "c0")
                                              ]
                                          , .ifI64 (R "r_lnz") (R "lnz")
                                              [ .ops
                                                  [ .addi64 (R "lt_o") (R "loff") (R "c7")
                                                  , .gepI8 (R "ltp") (R "buf") (R "lt_o")
                                                  , .loadI8Ptr (R "lt8") (R "ltp")
                                                  , .extui8to64 (R "ltag") (R "lt8")
                                                  , .addi64 (R "lv_o") (R "loff") (R "c8")
                                                  , .callI64 (R "lval_r") "tlean_olean_u64" [R "buf", R "lv_o"]
                                                  , .cmpi64 (R "is_natl") .eq (R "ltag") (R "c0")
                                                  , .shrui64 (R "nval_l") (R "lval_r") (R "c1")
                                                  , .cmpi64 (R "stringLit") .eq (R "ltag") (R "c1") ]
                                              , .ifI64 (R "e_lit") (R "is_natl")
                                                  [ .ops [ .callI64 (R "numberLit") "tlean_k_alloc_e" [R "st", R "c7", R "nval_l", R "c0", R "c0"] ] ]
                                                  (R "numberLit")
                                                  [ .ifI64 (R "textLit") (R "stringLit")
                                                      [ .ops [ .callI64 (R "textExpr") "tlean_olean_string_literal" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "lval_r"] ] ]
                                                      (R "textExpr") [] (R "c0") ] (R "textLit")
                                              ]
                                              (R "e_lit")
                                              []
                                              (R "c0")
                                          ]
                                          (R "r_lnz")
                                          -- 10: mdata
                                          [ .ifI64 (R "r_10") (R "t10")
                                              [ .ops
                                                  [ .callI64 (R "f1") "tlean_olean_u64" [R "buf", R "f1_o"]
                                                  , .callI64 (R "e_md") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f1", R "d1"]
                                                  ]
                                              ]
                                              (R "e_md")
                                              -- 11: proj
                                              [ .ifI64 (R "r_11") (R "t11")
                                                  [ .ops
                                                      [ .callI64 (R "f1") "tlean_olean_u64" [R "buf", R "f1_o"]
                                                      , .callI64 (R "f2") "tlean_olean_u64" [R "buf", R "f2_o"]
                                                      , .callI64 (R "snh") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "f0", R "c0"]
                                                      , .callI64 (R "scid") "tlean_olean_intern_cid" [R "st", R "snh"]
                                                      , .shrui64 (R "pidx") (R "f1") (R "c1")
                                                      , .callI64 (R "pst") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "f2", R "d1"]
                                                      , .callI64 (R "e_pj") "tlean_k_alloc_e" [R "st", R "c9", R "scid", R "pidx", R "pst"]
                                                      ]
                                                  ]
                                                  (R "e_pj")
                                                  []
                                                  (R "c0")
                                              ]
                                              (R "r_11")
                                          ]
                                          (R "r_10")
                                      ]
                                      (R "r_9")
                                  ]
                                  (R "r_8")
                              ]
                              (R "r_bd")
                          ]
                          (R "r_5")
                      ]
                      (R "r_4")
                  ]
                  (R "r_3")
              , .ops
                  (stStoreOLArr OFF_S_OL_MEMO_GEN (R "slot") (R "cur_gen") 50 ++
                   stStoreOLArr OFF_S_OL_MEMO_K (R "slot") (R "off") 60 ++
                   stStoreOLArr OFF_S_OL_MEMO_V (R "slot") (R "dec_e") 70)
              ]
              (R "dec_e")
          ]
          (R "r_mh")
          []
          (R "c0")
      ]
  }

/-- `@tlean_olean_extract_binfo(%st, %buf, %base, %hdr_sz, %flen, %ty_raw, %cid) -> i64` -/
def lowerOleanExtractBinfo : MLIRFunc :=
  { name := "tlean_olean_extract_binfo"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "ty_raw", .i64), (R "cid", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "c1"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c7") 7
          , .constI64 (R "c24") 24
          , .constI64 (R "c31") 31
          , .constI64 (R "c40") 40
          , .constI64 (R "scap") S_SYM_CAP
          , .cmpi64 (R "c_ok") .ult (R "cid") (R "scap")
          ]
      , .ifI64 (R "r_c") (R "c_ok")
          [ .whileI64 "biw" [R "ty_raw", R "c0", R "c0", R "c1"]
              [R "cur", R "cnt", R "mask", R "go"]
              [ .cmpi64 (R "clt") .ult (R "cnt") (R "c31")
              , .cmpi64 (R "g1") .eq (R "go") (R "c1")
              , .andi1 (R "wgo") (R "clt") (R "g1")
              ]
              (R "wgo")
              [R "bcur", R "bcnt", R "bmask", R "bgo"]
              [ .callI64 (R "off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "bcur"]
              , .cmpi64 (R "nz") .ugt (R "off") (R "c0")
              , .addi64 (R "t_o") (R "off") (R "c7")
              , .selectI64 (R "st_o") (R "nz") (R "t_o") (R "c0")
              , .gepI8 (R "tp") (R "buf") (R "st_o")
              , .loadI8Ptr (R "t8") (R "tp")
              , .extui8to64 (R "tag") (R "t8")
              , .cmpi64 (R "is_fa") .eq (R "tag") (R "c7")
              , .andi1 (R "fa_ok") (R "nz") (R "is_fa")
              , .addi64 (R "bi_o") (R "off") (R "c40")
              , .addi64 (R "bi_end") (R "bi_o") (R "c1")
              , .cmpi64 (R "bi_in") .ult (R "bi_end") (R "flen")
              , .andi1 (R "step_ok") (R "fa_ok") (R "bi_in")
              , .selectI64 (R "sbi_o") (R "step_ok") (R "bi_o") (R "c0")
              , .gepI8 (R "bip") (R "buf") (R "sbi_o")
              , .loadI8Ptr (R "bi8") (R "bip")
              , .extui8to64 (R "bi_raw") (R "bi8")
              , .cmpi64 (R "is_b1") .eq (R "bi_raw") (R "c1")
              , .cmpi64 (R "is_b2") .eq (R "bi_raw") (R "c2")
              , .cmpi64 (R "is_b3") .eq (R "bi_raw") (R "c3")
              , .ori1 (R "is_im") (R "is_b1") (R "is_b2")
              , .selectI64 (R "biv0") (R "is_im") (R "c1") (R "c0")
              , .selectI64 (R "biv") (R "is_b3") (R "c2") (R "biv0")
              , .shli64 (R "sh") (R "bcnt") (R "c1")
              , .shli64 (R "biv_s") (R "biv") (R "sh")
              , .ori64 (R "nmask0") (R "bmask") (R "biv_s")
              , .selectI64 (R "nmask") (R "step_ok") (R "nmask0") (R "bmask")
              , .addi64 (R "bd_o") (R "off") (R "c24")
              , .selectI64 (R "sbd_o") (R "step_ok") (R "bd_o") (R "c0")
              , .callI64 (R "nxt") "tlean_olean_u64" [R "buf", R "sbd_o"]
              , .addi64 (R "bcnt1") (R "bcnt") (R "c1")
              , .selectI64 (R "ncnt") (R "step_ok") (R "bcnt1") (R "bcnt")
              , .selectI64 (R "ngo") (R "step_ok") (R "c1") (R "c0")
              ]
              [R "nxt", R "ncnt", R "nmask", R "ngo"]
          , .ops
              (stStoreOLArr OFF_S_SYM_BINFO (R "cid") (.proj "biw" 2) 10 ++
               stStoreOLArr OFF_S_SYM_NARGS (R "cid") (.proj "biw" 1) 20)
          ]
          (R "c1")
          []
          (R "c1")
      ]
  }

/-- `@tlean_olean_load_const(%st, %buf, %base, %hdr_sz, %flen, %nm_raw, %ci_raw, %decode_thm) -> i64` (`1` ok, `0` err) -/
def lowerOleanLoadConst : MLIRFunc :=
  { name := "tlean_olean_load_const"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "nm_raw", .i64), (R "ci_raw", .i64), (R "decode_thm", .i64)]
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
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c24") 24
          , .constI64 (R "c32") 32
          , .constI64 (R "c40") 40
          , .constI64 (R "c48") 48
          , .constI64 (R "c56") 56
          , .constI64 (R "c82") 82
          , .constI64 (R "nf") 9999999
          , .callI64 (R "ci_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "ci_raw"]
          , .cmpi64 (R "ok_ci") .ugt (R "ci_off") (R "c0")
          ]
      , .ifI64 (R "res") (R "ok_ci")
          [ .ops
              [ .addi64 (R "t_o") (R "ci_off") (R "c7")
              , .gepI8 (R "tp") (R "buf") (R "t_o")
              , .loadI8Ptr (R "t8") (R "tp")
              , .extui8to64 (R "ctag") (R "t8")
              , .addi64 (R "in_ro") (R "ci_off") (R "c8")
              , .callI64 (R "in_raw") "tlean_olean_u64" [R "buf", R "in_ro"]
              , .callI64 (R "in_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "in_raw"]
              , .cmpi64 (R "ok_in") .ugt (R "in_off") (R "c0")
              ]
          , .ifI64 (R "r_in") (R "ok_in")
              [ .ops
                  [ .addi64 (R "cv_ro") (R "in_off") (R "c8")
                  , .callI64 (R "cv_raw") "tlean_olean_u64" [R "buf", R "cv_ro"]
                  , .callI64 (R "cv_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "cv_raw"]
                  , .cmpi64 (R "ok_cv") .ugt (R "cv_off") (R "c0")
                  ]
              , .ifI64 (R "r_cv") (R "ok_cv")
                  [ .ops
                      [ .addi64 (R "lp_o") (R "cv_off") (R "c16")
                      , .addi64 (R "ty_o") (R "cv_off") (R "c24")
                      , .callI64 (R "lps_raw") "tlean_olean_u64" [R "buf", R "lp_o"]
                      , .callI64 (R "ty_raw") "tlean_olean_u64" [R "buf", R "ty_o"]
                      , .callI64 (R "nm_h") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "nm_raw", R "c0"]
                      , .callI64 (R "cid") "tlean_olean_intern_cid" [R "st", R "nm_h"]
                      , .callI64 (R "upool") "tlean_olean_decode_name_list" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "lps_raw", R "c0"]
                      , .callI64 (R "nu") "tlean_olean_list_len" [R "st", R "upool"]
                      , .callI64 (R "si") "tlean_surf_lookup_sym" [R "st", R "nm_h"]
                      , .cmpi64 (R "cid_nz") .ugt (R "cid") (R "c0")
                      , .cmpi64 (R "si_ok") .ult (R "si") (R "nf")
                      , .andi1 (R "sym_ok") (R "cid_nz") (R "si_ok")
                      ]
                  , .ifI64 (R "r_sy") (R "sym_ok")
                      [ .ops
                          (stLoadOLArr (R "cur_def") OFF_C_DEF (R "cid") 10 ++
                           [ .cmpi64 (R "is_pre") .ult (R "cid") (R "c82")
                           , .cmpi64 (R "is_eq82") .eq (R "cid") (R "c82")
                           , .ori1 (R "is_pre_le") (R "is_pre") (R "is_eq82")
                           , .cmpi64 (R "has_def") .ugt (R "cur_def") (R "c0")
                           , .andi1 (R "keep_pre") (R "is_pre_le") (R "has_def")
                           ])
                      , .ifI64 (R "r_kp") (R "keep_pre")
                          [] (R "c1")
                          [ .ops
                              (stStoreOLArr OFF_S_SYM_NUNIV (R "si") (R "nu") 20 ++
                               [ .callI64 (R "ty") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "ty_raw", R "c0"]
                               , .callI64 (R "bi_rc") "tlean_olean_extract_binfo" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "ty_raw", R "cid"]
                               ] ++
                               stStoreOLArr OFF_C_TY (R "cid") (R "ty") 30 ++
                               stStoreOLArr OFF_C_UPARAMS (R "cid") (R "upool") 40 ++
                               stStoreOLArr OFF_C_NPARAMS (R "cid") (R "nu") 50 ++
                               stStoreOLArr OFF_S_C_NAME_HASH (R "cid") (R "nm_h") 55 ++
                               stLoadOL (R "cur_npow") K_NAT_POW_CID 610 ++
                               stLoadOL (R "cur_nbeq") K_NAT_BEQ_CID 620 ++
                               stLoadOL (R "cur_nble") K_NAT_BLE_CID 630 ++
                               [ .constI64 (R "h_ol_npow") (surfHashBytes [78, 97, 116, 46, 112, 111, 119])
                               , .constI64 (R "h_ol_nbeq") (surfHashBytes [78, 97, 116, 46, 98, 101, 113])
                               , .constI64 (R "h_ol_nble") (surfHashBytes [78, 97, 116, 46, 98, 108, 101])
                               , .cmpi64 (R "is_ol_npow") .eq (R "nm_h") (R "h_ol_npow")
                               , .cmpi64 (R "is_ol_nbeq") .eq (R "nm_h") (R "h_ol_nbeq")
                               , .cmpi64 (R "is_ol_nble") .eq (R "nm_h") (R "h_ol_nble")
                               , .selectI64 (R "nxt_npow") (R "is_ol_npow") (R "cid") (R "cur_npow")
                               , .selectI64 (R "nxt_nbeq") (R "is_ol_nbeq") (R "cid") (R "cur_nbeq")
                               , .selectI64 (R "nxt_nble") (R "is_ol_nble") (R "cid") (R "cur_nble")
                               , .ori1 (R "is_ol_nb0") (R "is_ol_npow") (R "is_ol_nbeq")
                               , .ori1 (R "is_ol_nb") (R "is_ol_nb0") (R "is_ol_nble")
                               ] ++
                               stStoreOL K_NAT_POW_CID (R "nxt_npow") 640 ++
                               stStoreOL K_NAT_BEQ_CID (R "nxt_nbeq") 650 ++
                               stStoreOL K_NAT_BLE_CID (R "nxt_nble") 660 ++
                               stLoadOLArr (R "cur_ol_nb") OFF_C_NAT_BUILTIN (R "cid") 670 ++
                               [ .selectI64 (R "nxt_ol_nb") (R "is_ol_nb") (R "c2") (R "cur_ol_nb") ] ++
                               stStoreOLArr OFF_C_NAT_BUILTIN (R "cid") (R "nxt_ol_nb") 680 ++
                               [ .cmpi64 (R "is_d1") .eq (R "ctag") (R "c1")
                               , .cmpi64 (R "is_d2") .eq (R "ctag") (R "c2")
                               , .ori1 (R "is_df") (R "is_d1") (R "is_d2")
                               , .cmpi64 (R "is_ind") .eq (R "ctag") (R "c5")
                               , .cmpi64 (R "is_ctor") .eq (R "ctag") (R "c6")
                               , .cmpi64 (R "is_rec") .eq (R "ctag") (R "c7")
                               ])
                          , .ifI64 (R "r_df") (R "is_df")
                              [ .ops
                                  [ .cmpi64 (R "dth1") .eq (R "decode_thm") (R "c1")
                                  , .ori1 (R "want_val") (R "is_d1") (R "dth1")
                                  ]
                              , .ifI64 (R "r_wv") (R "want_val")
                                  [ .ops
                                      ([ .addi64 (R "vo") (R "in_off") (R "c16")
                                       , .callI64 (R "vraw") "tlean_olean_u64" [R "buf", R "vo"]
                                       , .callI64 (R "val") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "vraw", R "c0"]
                                       ] ++
                                       stStoreOLArr OFF_C_VAL (R "cid") (R "val") 60 ++
                                       stStoreOLArr OFF_C_DEF (R "cid") (R "c2") 70)
                                  ]
                                  (R "c1")
                                  [ .ops
                                      (stStoreOLArr OFF_C_VAL (R "cid") (R "c0") 65 ++
                                       stStoreOLArr OFF_C_DEF (R "cid") (R "c1") 75)
                                  ]
                                  (R "c1")
                              ]
                              (R "r_wv")
                              [ .ifI64 (R "r_ind") (R "is_ind")
                                  [ .ops
                                      ([ .addi64 (R "npo") (R "in_off") (R "c16")
                                       , .addi64 (R "cto") (R "in_off") (R "c40")
                                       , .callI64 (R "np_r") "tlean_olean_u64" [R "buf", R "npo"]
                                       , .callI64 (R "cts_r") "tlean_olean_u64" [R "buf", R "cto"]
                                       , .shrui64 (R "np_v") (R "np_r") (R "c1")
                                       , .callI64 (R "cts_p") "tlean_olean_decode_name_list" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "cts_r", R "c0"]
                                       , .callI64 (R "ncts") "tlean_olean_list_len" [R "st", R "cts_p"]
                                       , .cmpi64 (R "is_st1") .eq (R "ncts") (R "c1")
                                       , .selectI64 (R "st_flag") (R "is_st1") (R "c1") (R "c0")
                                       , .constI64 (R "c64_oi") 64
                                       ] ++
                                       stStoreOLArr OFF_C_IND_NP (R "cid") (R "np_v") 80 ++
                                       stStoreOLArr OFF_C_CTORS (R "cid") (R "cts_p") 90 ++
                                       stStoreOLArr OFF_C_NUMCTORS (R "cid") (R "ncts") 100 ++
                                       stStoreOLArr OFF_C_STRUCT (R "cid") (R "st_flag") 105 ++
                                       stStoreOLArr OFF_C_DEF (R "cid") (R "c3") 110)
                                  , .whileI64 "oip" [R "ty", R "c0"]
                                      [R "oipe", R "oipi"]
                                      (stLoadOLArr (R "oip_tg") OFF_E_TAG (R "oipe") 200 ++
                                       [ .cmpi64 (R "oip_pi") .eq (R "oip_tg") (R "c5")
                                       , .cmpi64 (R "oip_lt") .ult (R "oipi") (R "c64_oi")
                                       , .andi1 (R "oip_go") (R "oip_pi") (R "oip_lt")
                                       ])
                                      (R "oip_go")
                                      [R "boipe", R "boipi"]
                                      (stLoadOLArr (R "oip_cod") OFF_E_B (R "boipe") 210 ++
                                       [ .addi64 (R "boipi1") (R "boipi") (R "c1") ])
                                      [R "oip_cod", R "boipi1"]
                                  , .ops
                                      (stLoadOLArr (R "oip_rtg") OFF_E_TAG (.proj "oip" 0) 220 ++
                                       stLoadOLArr (R "oip_ru") OFF_E_A (.proj "oip" 0) 230 ++
                                       [ .cmpi64 (R "oip_srt") .eq (R "oip_rtg") (R "c1")
                                       , .callI64 (R "oip_uz") "tlean_k_u_is_zero" [R "st", R "oip_ru", R "c32"]
                                       , .cmpi64 (R "oip_uz1") .eq (R "oip_uz") (R "c1")
                                       , .andi1 (R "oip_prp") (R "oip_srt") (R "oip_uz1")
                                       , .selectI64 (R "oip_isp") (R "oip_prp") (R "c1") (R "c0")
                                       ] ++
                                       stStoreOLArr OFF_C_ISPROP (R "cid") (R "oip_isp") 240)
                                  ]
                                  (R "c1")
                                  [ .ifI64 (R "r_ct") (R "is_ctor")
                                      [ .ops
                                          (stStoreOLArr OFF_C_DEF (R "cid") (R "c4") 120 ++
                                           [ .addi64 (R "ind_o") (R "in_off") (R "c16")
                                           , .addi64 (R "cidx_o") (R "in_off") (R "c24")
                                           , .addi64 (R "cnp_o") (R "in_off") (R "c32")
                                           , .callI64 (R "ind_raw") "tlean_olean_u64" [R "buf", R "ind_o"]
                                           , .callI64 (R "cidx_r") "tlean_olean_u64" [R "buf", R "cidx_o"]
                                           , .callI64 (R "cnp_r") "tlean_olean_u64" [R "buf", R "cnp_o"]
                                           , .shrui64 (R "cidx_v") (R "cidx_r") (R "c1")
                                           , .shrui64 (R "cnp_v") (R "cnp_r") (R "c1")
                                           , .callI64 (R "ind_h") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "ind_raw", R "c0"]
                                           , .callI64 (R "ind_cid") "tlean_olean_intern_cid" [R "st", R "ind_h"]
                                           , .constI64 (R "ccap_oc") C_CAP
                                           , .constI64 (R "c64_oc") 64
                                           , .cmpi64 (R "oc_c0") .eq (R "cidx_v") (R "c0")
                                           , .cmpi64 (R "oc_gt0") .ugt (R "ind_cid") (R "c0")
                                           , .cmpi64 (R "oc_ltc") .ult (R "ind_cid") (R "ccap_oc")
                                           , .andi1 (R "oc_ok1") (R "oc_c0") (R "oc_gt0")
                                           , .andi1 (R "oc_ok") (R "oc_ok1") (R "oc_ltc")
                                           ])
                                      , .ifI64 (R "r_oc") (R "oc_ok")
                                          [ .whileI64 "ocsf" [R "ty", R "c0"]
                                              [R "ocfe", R "ocfi"]
                                              (stLoadOLArr (R "ocf_tg") OFF_E_TAG (R "ocfe") 250 ++
                                               [ .cmpi64 (R "ocf_pi") .eq (R "ocf_tg") (R "c5")
                                               , .cmpi64 (R "ocf_lt") .ult (R "ocfi") (R "c64_oc")
                                               , .andi1 (R "ocf_go") (R "ocf_pi") (R "ocf_lt")
                                               ])
                                              (R "ocf_go")
                                              [R "bocfe", R "bocfi"]
                                              (stLoadOLArr (R "ocf_dom") OFF_E_A (R "bocfe") 260 ++
                                               stLoadOLArr (R "ocf_cod") OFF_E_B (R "bocfe") 270 ++
                                               stStoreOLArr OFF_WORK_C (R "bocfi") (R "ocf_dom") 280 ++
                                               [ .addi64 (R "bocfi1") (R "bocfi") (R "c1") ])
                                              [R "ocf_cod", R "bocfi1"]
                                          , .whileI64 "ocsb" [(.proj "ocsf" 1), R "c0"]
                                              [R "ocsi", R "ocsp"]
                                              [ .cmpi64 (R "ocs_gt") .ugt (R "ocsi") (R "cnp_v") ]
                                              (R "ocs_gt")
                                              [R "bocsi", R "bocsp"]
                                              ([ .subi64 (R "bocsi1") (R "bocsi") (R "c1") ] ++
                                               stLoadOLArr (R "oc_fdom") OFF_WORK_C (R "bocsi1") 290 ++
                                               [ .callI64 (R "nocsp") "tlean_k_pool_cons" [R "st", R "oc_fdom", R "bocsp"] ])
                                              [R "bocsi1", R "nocsp"]
                                          , .ops (stStoreOLArr OFF_C_SFIELDS (R "ind_cid") (.proj "ocsb" 1) 300)
                                          ]
                                          (R "c1")
                                          []
                                          (R "c1")
                                      ]
                                      (R "r_oc")
                                      [ .ifI64 (R "r_rc") (R "is_rec")
                                          [ .ops
                                              ([ .addi64 (R "rnp_o") (R "in_off") (R "c24")
                                               , .addi64 (R "rni_o") (R "in_off") (R "c32")
                                               , .addi64 (R "rnm_o") (R "in_off") (R "c40")
                                               , .addi64 (R "rnmn_o") (R "in_off") (R "c48")
                                               , .addi64 (R "rrl_o") (R "in_off") (R "c56")
                                               , .callI64 (R "rnp_r") "tlean_olean_u64" [R "buf", R "rnp_o"]
                                               , .callI64 (R "rni_r") "tlean_olean_u64" [R "buf", R "rni_o"]
                                               , .callI64 (R "rnm_r") "tlean_olean_u64" [R "buf", R "rnm_o"]
                                               , .callI64 (R "rnmn_r") "tlean_olean_u64" [R "buf", R "rnmn_o"]
                                               , .callI64 (R "rrl_r") "tlean_olean_u64" [R "buf", R "rrl_o"]
                                               , .shrui64 (R "rnp") (R "rnp_r") (R "c1")
                                               , .shrui64 (R "rni") (R "rni_r") (R "c1")
                                               , .shrui64 (R "rnm") (R "rnm_r") (R "c1")
                                               , .shrui64 (R "rnmn") (R "rnmn_r") (R "c1")
                                               ] ++
                                               stStoreOLArr OFF_C_REC_NP (R "cid") (R "rnp") 130 ++
                                               stStoreOLArr OFF_C_REC_NIDX (R "cid") (R "rni") 140 ++
                                               stStoreOLArr OFF_C_REC_NMOT (R "cid") (R "rnm") 150 ++
                                               stStoreOLArr OFF_C_REC_NMIN (R "cid") (R "rnmn") 160 ++
                                               stStoreOLArr OFF_C_DEF (R "cid") (R "c5") 170)
                                          , .whileI64 "rrw" [R "rrl_r", R "c0", R "c0"]
                                              [R "rcur", R "rpool", R "rcnt"]
                                              [ .cmpi64 (R "r_is_nil") .eq (R "rcur") (R "c1")
                                              , .selectI64 (R "r_nnil64") (R "r_is_nil") (R "c0") (R "c1")
                                              , .cmpi64 (R "r_nnil") .eq (R "r_nnil64") (R "c1")
                                              , .cmpi64 (R "r_lt") .ult (R "rcnt") (R "c48")
                                              , .andi1 (R "r_go") (R "r_nnil") (R "r_lt")
                                              ]
                                              (R "r_go")
                                              [R "brcur", R "brpool", R "brcnt"]
                                              [ .callI64 (R "roff") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "brcur"]
                                              , .cmpi64 (R "rnz") .ugt (R "roff") (R "c0")
                                              , .addi64 (R "rh_o") (R "roff") (R "c8")
                                              , .addi64 (R "rt_o") (R "roff") (R "c16")
                                              , .selectI64 (R "srh_o") (R "rnz") (R "rh_o") (R "c0")
                                              , .selectI64 (R "srt_o") (R "rnz") (R "rt_o") (R "c0")
                                              , .callI64 (R "hd_r") "tlean_olean_u64" [R "buf", R "srh_o"]
                                              , .callI64 (R "tl_r") "tlean_olean_u64" [R "buf", R "srt_o"]
                                              , .callI64 (R "r_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "hd_r"]
                                              , .cmpi64 (R "rr_nz") .ugt (R "r_off") (R "c0")
                                              , .andi1 (R "rok") (R "rnz") (R "rr_nz")
                                              , .addi64 (R "rc_o") (R "r_off") (R "c8")
                                              , .addi64 (R "rnf_o") (R "r_off") (R "c16")
                                              , .addi64 (R "rrhs_o") (R "r_off") (R "c24")
                                              , .selectI64 (R "src_o") (R "rok") (R "rc_o") (R "c0")
                                              , .selectI64 (R "srnf_o") (R "rok") (R "rnf_o") (R "c0")
                                              , .selectI64 (R "srrhs_o") (R "rok") (R "rrhs_o") (R "c0")
                                              , .callI64 (R "rc_raw") "tlean_olean_u64" [R "buf", R "src_o"]
                                              , .callI64 (R "rnf_raw") "tlean_olean_u64" [R "buf", R "srnf_o"]
                                              , .callI64 (R "rrhs_raw") "tlean_olean_u64" [R "buf", R "srrhs_o"]
                                              , .callI64 (R "rc_h") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "rc_raw", R "c0"]
                                              , .callI64 (R "rc_cid") "tlean_olean_intern_cid" [R "st", R "rc_h"]
                                              , .shrui64 (R "rnf_v") (R "rnf_raw") (R "c1")
                                              , .callI64 (R "rrhs_e") "tlean_olean_decode_expr" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "rrhs_raw", R "c0"]
                                              , .callI64 (R "rp1") "tlean_k_pool_cons" [R "st", R "rrhs_e", R "brpool"]
                                              , .callI64 (R "rp2") "tlean_k_pool_cons" [R "st", R "rnf_v", R "rp1"]
                                              , .callI64 (R "rp3") "tlean_k_pool_cons" [R "st", R "rc_cid", R "rp2"]
                                              , .selectI64 (R "nrpool") (R "rok") (R "rp3") (R "brpool")
                                              , .selectI64 (R "nrcur") (R "rok") (R "tl_r") (R "c1")
                                              , .addi64 (R "brcnt1") (R "brcnt") (R "c1")
                                              ]
                                              [R "nrcur", R "nrpool", R "brcnt1"]
                                          , .ops (stStoreOLArr OFF_C_REC_RULES (R "cid") (.proj "rrw" 1) 180)
                                          ]
                                          (R "c1")
                                          [ .ops (stStoreOLArr OFF_C_DEF (R "cid") (R "c1") 190) ]
                                          (R "c1")
                                      ]
                                      (R "r_rc")
                                  ]
                                  (R "r_ct")
                              ]
                              (R "r_ind")
                          ]
                          (R "r_df")
                      ]
                      (R "r_kp")
                      []
                      (R "c0")
                  ]
                  (R "r_sy")
                  []
                  (R "c0")
              ]
              (R "r_cv")
              []
              (R "c0")
          ]
          (R "r_in")
          []
          (R "c0")
      ]
  }

/-- `@tlean_olean_name_to_path(%buf, %base, %hdr_sz, %flen, %raw, %out_buf, %out_cap, %depth) -> i64` (`len` or `0`) -/
def lowerOleanNameToPath : MLIRFunc :=
  { name := "tlean_olean_name_to_path"
  , params := [(R "buf", .ptr), (R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "raw", .i64), (R "out_buf", .ptr), (R "out_cap", .i64), (R "depth", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c32") 32
          , .constI64 (R "c47") 47
          , .constI64 (R "c64") 64
          , .constI64 (R "c249") 249
          , .cmpi64 (R "dok") .ult (R "depth") (R "c64")
          , .callI64 (R "off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "raw"]
          , .cmpi64 (R "nz") .ugt (R "off") (R "c0")
          , .andi1 (R "ok0") (R "dok") (R "nz")
          , .addi64 (R "d1") (R "depth") (R "c1")
          ]
      , .ifI64 (R "res") (R "ok0")
          [ .ops
              [ .addi64 (R "t_o") (R "off") (R "c7")
              , .gepI8 (R "tp") (R "buf") (R "t_o")
              , .loadI8Ptr (R "t8") (R "tp")
              , .extui8to64 (R "tag") (R "t8")
              , .cmpi64 (R "is_str") .eq (R "tag") (R "c1")
              ]
          , .ifI64 (R "r_s") (R "is_str")
              [ .ops
                  [ .addi64 (R "p_o") (R "off") (R "c8")
                  , .addi64 (R "s_o") (R "off") (R "c16")
                  , .callI64 (R "pre_raw") "tlean_olean_u64" [R "buf", R "p_o"]
                  , .callI64 (R "str_raw") "tlean_olean_u64" [R "buf", R "s_o"]
                  , .cmpi64 (R "pre_an") .eq (R "pre_raw") (R "c1")
                  ]
              , .ifI64 (R "pos0") (R "pre_an")
                  [] (R "c0")
                  [ .ops
                      [ .callI64 (R "plen") "tlean_olean_name_to_path" [R "buf", R "base", R "hdr_sz", R "flen", R "pre_raw", R "out_buf", R "out_cap", R "d1"]
                      , .cmpi64 (R "pok") .ugt (R "plen") (R "c0")
                      , .cmpi64 (R "plt") .ult (R "plen") (R "out_cap")
                      , .andi1 (R "p_ok") (R "pok") (R "plt")
                      ]
                  , .ifI64 (R "r_p") (R "p_ok")
                      [ .ops
                          [ .trunci64to8 (R "sl8") (R "c47")
                          , .gepI8 (R "slp") (R "out_buf") (R "plen")
                          , .storeI8Ptr (R "sl8") (R "slp")
                          , .addi64 (R "plen1") (R "plen") (R "c1")
                          ]
                      ]
                      (R "plen1")
                      []
                      (R "c0")
                  ]
                  (R "r_p")
              , .ops
                  [ .callI64 (R "soff") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "str_raw"]
                  , .cmpi64 (R "so_ok") .ugt (R "soff") (R "c0")
                  , .cmpi64 (R "p0_ok") .ugt (R "pos0") (R "c0")
                  , .ori1 (R "p_ready") (R "pre_an") (R "p0_ok")
                  , .andi1 (R "ok1") (R "so_ok") (R "p_ready")
                  ]
              , .ifI64 (R "r_ok1") (R "ok1")
                  [ .ops
                      [ .addi64 (R "st_o") (R "soff") (R "c7")
                      , .gepI8 (R "stp") (R "buf") (R "st_o")
                      , .loadI8Ptr (R "st8") (R "stp")
                      , .extui8to64 (R "stag") (R "st8")
                      , .cmpi64 (R "is_249") .eq (R "stag") (R "c249")
                      , .addi64 (R "sz_o") (R "soff") (R "c8")
                      , .callI64 (R "sz") "tlean_olean_u64" [R "buf", R "sz_o"]
                      , .subi64 (R "blen") (R "sz") (R "c1")
                      , .addi64 (R "doff") (R "soff") (R "c32")
                      , .addi64 (R "dend") (R "doff") (R "blen")
                      , .addi64 (R "oend") (R "pos0") (R "blen")
                      , .cmpi64 (R "sz_p") .ugt (R "sz") (R "c0")
                      , .cmpi64 (R "d_in") .ult (R "dend") (R "flen")
                      , .cmpi64 (R "d_eq") .eq (R "dend") (R "flen")
                      , .ori1 (R "dok_b") (R "d_in") (R "d_eq")
                      , .cmpi64 (R "o_ok") .ult (R "oend") (R "out_cap")
                      , .andi1 (R "a1") (R "is_249") (R "sz_p")
                      , .andi1 (R "a2") (R "dok_b") (R "o_ok")
                      , .andi1 (R "ok2") (R "a1") (R "a2")
                      ]
                  , .ifI64 (R "r_ok2") (R "ok2")
                      [ .whileI64 "cpw" [R "c0"]
                          [R "i"]
                          [ .cmpi64 (R "ilt") .ult (R "i") (R "blen") ]
                          (R "ilt")
                          [R "bi"]
                          [ .addi64 (R "si") (R "doff") (R "bi")
                          , .gepI8 (R "sp") (R "buf") (R "si")
                          , .loadI8Ptr (R "c8b") (R "sp")
                          , .addi64 (R "di") (R "pos0") (R "bi")
                          , .gepI8 (R "dp") (R "out_buf") (R "di")
                          , .storeI8Ptr (R "c8b") (R "dp")
                          , .addi64 (R "bi1") (R "bi") (R "c1")
                          ]
                          [R "bi1"]
                      ]
                      (R "oend")
                      []
                      (R "c0")
                  ]
                  (R "r_ok2")
                  []
                  (R "c0")
              ]
              (R "r_ok1")
              []
              (R "c0")
          ]
          (R "r_s")
          []
          (R "c0")
      ]
  }

/-- `@tlean_olean_try_load_import(%st, %buf, %base, %hdr_sz, %flen, %mod_raw) -> i64` -/
def lowerOleanTryLoadImport : MLIRFunc :=
  { name := "tlean_olean_try_load_import"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "mod_raw", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "c1"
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
           , .constI64 (R "c111") 111
           , .constI64 (R "c512") 512
           , .constI64 (R "c1024") 1024
           , .constI64 (R "imp_cap") S_IMP_CAP
           , .constI64 (R "imp_max_dep") S_IMP_MAX_DEPTH
           , .callI64 (R "mh") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "mod_raw", R "c0"]
           , .cmpi64 (R "mh_nz") .ugt (R "mh") (R "c0")
           , .callI64 (R "ist_lu") "tlean_surf_imp_lookup" [R "st", R "mh"]
           ] ++
           stLoadOL (R "icnt") S_IMP_CNT 10 ++
           stLoadOL (R "dep") S_IMP_DEPTH 20)
      , .ops
          [ .cmpi64 (R "dok") .ult (R "dep") (R "imp_max_dep")
          , .cmpi64 (R "cok") .ult (R "icnt") (R "imp_cap")
          , .cmpi64 (R "ncyc") .eq (R "ist_lu") (R "c0")
          , .andi1 (R "g1") (R "mh_nz") (R "dok")
          , .andi1 (R "g2") (R "cok") (R "ncyc")
          , .andi1 (R "can_try") (R "g1") (R "g2")
          ]
      , .ifI64 (R "r_try") (R "can_try")
          [ .ops
              (stStoreOLArr OFF_S_IMP_HASH (R "icnt") (R "mh") 50 ++
               stStoreOLArr OFF_S_IMP_STATE (R "icnt") (R "c1") 60 ++
               [ .callI64 (R "ins_ok") "tlean_surf_imp_insert" [R "st", R "mh", R "icnt"]
               , .addi64 (R "icnt1") (R "icnt") (R "c1")
               ] ++
               stStoreOL S_IMP_CNT (R "icnt1") 70 ++
               [ .callExtern (R "mbuf") "calloc" [R "c512", R "c1"] [.i64, .i64] .ptr
               , .callExtern (R "pbuf") "calloc" [R "c1024", R "c1"] [.i64, .i64] .ptr
               , .callI64 (R "mlen") "tlean_olean_name_to_path" [R "buf", R "base", R "hdr_sz", R "flen", R "mod_raw", R "mbuf", R "c512", R "c0"]
               , .cmpi64 (R "ml_ok") .ugt (R "mlen") (R "c0")
               ] ++
               stLoadOL (R "ninc") S_INC_CNT 80 ++
               [ .nullPtr (R "np")
               , .addrOf (R "p_rb") "str_rb"
               ])
          , .whileStmts "osi" [R "c0", R "c0"]
              [R "ii", R "fnd"]
              [ .cmpi64 (R "ilt") .ult (R "ii") (R "ninc")
              , .cmpi64 (R "nf0") .eq (R "fnd") (R "c0")
              , .andi1 (R "s1") (R "ml_ok") (R "ilt")
              , .andi1 (R "sgo") (R "s1") (R "nf0")
              ]
              (R "sgo")
              [R "bii", R "bfnd"]
              [ .ops
                  (stLoadOLArr (R "ioff") OFF_S_INC_OFF (R "bii") 90 ++
                   stLoadOLArr (R "ilen") OFF_S_INC_LEN (R "bii") 100)
              , .whileI64 "ocdir" [R "c0"]
                  [R "j"]
                  [ .cmpi64 (R "jlt") .ult (R "j") (R "ilen") ]
                  (R "jlt")
                  [R "bj"]
                  ([ .addi64 (R "sidx") (R "ioff") (R "bj") ] ++
                   stLoadOLArr (R "ch") OFF_S_INC_BUF (R "sidx") 110 ++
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
              , .whileI64 "ocmod" [R "c0"]
                  [R "k"]
                  [ .cmpi64 (R "klt") .ult (R "k") (R "mlen") ]
                  (R "klt")
                  [R "bk"]
                  [ .gepI8 (R "mrp") (R "mbuf") (R "bk")
                  , .loadI8Ptr (R "m8") (R "mrp")
                  , .addi64 (R "dstk") (R "moff") (R "bk")
                  , .gepI8 (R "mwp") (R "pbuf") (R "dstk")
                  , .storeI8Ptr (R "m8") (R "mwp")
                  , .addi64 (R "bk1") (R "bk") (R "c1")
                  ]
                  [R "bk1"]
              , .ops
                  [ .addi64 (R "eoff") (R "moff") (R "mlen")
                  , .trunci64to8 (R "b46_8") (R "c46")
                  , .trunci64to8 (R "b111_8") (R "c111")
                  , .trunci64to8 (R "b108_8") (R "c108")
                  , .trunci64to8 (R "b101_8") (R "c101")
                  , .trunci64to8 (R "b97_8") (R "c97")
                  , .trunci64to8 (R "b110_8") (R "c110")
                  , .trunci64to8 (R "b0_8") (R "c0")
                  , .constI64 (R "c3") 3
                  , .constI64 (R "c4") 4
                  , .constI64 (R "c5") 5
                  , .constI64 (R "c6") 6
                  , .gepI8 (R "ep0") (R "pbuf") (R "eoff")
                  , .storeI8Ptr (R "b46_8") (R "ep0")
                  , .addi64 (R "eo1") (R "eoff") (R "c1")
                  , .gepI8 (R "ep1") (R "pbuf") (R "eo1")
                  , .storeI8Ptr (R "b111_8") (R "ep1")
                  , .addi64 (R "eo2") (R "eoff") (R "c2")
                  , .gepI8 (R "ep2") (R "pbuf") (R "eo2")
                  , .storeI8Ptr (R "b108_8") (R "ep2")
                  , .addi64 (R "eo3") (R "eoff") (R "c3")
                  , .gepI8 (R "ep3") (R "pbuf") (R "eo3")
                  , .storeI8Ptr (R "b101_8") (R "ep3")
                  , .addi64 (R "eo4") (R "eoff") (R "c4")
                  , .gepI8 (R "ep4") (R "pbuf") (R "eo4")
                  , .storeI8Ptr (R "b97_8") (R "ep4")
                  , .addi64 (R "eo5") (R "eoff") (R "c5")
                  , .gepI8 (R "ep5") (R "pbuf") (R "eo5")
                  , .storeI8Ptr (R "b110_8") (R "ep5")
                  , .addi64 (R "eo6") (R "eoff") (R "c6")
                  , .gepI8 (R "ep6") (R "pbuf") (R "eo6")
                  , .storeI8Ptr (R "b0_8") (R "ep6")
                  , .callExtern (R "ofp") "fopen" [R "pbuf", R "p_rb"] [.ptr, .ptr] .ptr
                  , .ptrEq (R "ofp_null") (R "ofp") (R "np")
                  ]
              , .ifI64 (R "ogot") (R "ofp_null")
                  [] (R "c0")
                  [ .ops [ .callExtern (R "ocl0") "fclose" [R "ofp"] [.ptr] .i32 ] ]
                  (R "c1")
              , .ops [ .addi64 (R "bii1") (R "bii") (R "c1") ]
              ]
              [R "bii1", R "ogot"]
          , .ops [ .cmpi64 (R "has_ol") .eq (.proj "osi" 1) (R "c1") ]
          , .ifI64 (R "r_ol") (R "has_ol")
              [ .ops
                  ([ .addi64 (R "dep1") (R "dep") (R "c1") ] ++
                   stStoreOL S_IMP_DEPTH (R "dep1") 120 ++
                   [ .callI64 (R "ol_ok") "tlean_olean_load_into_surf" [R "st", R "pbuf"] ] ++
                   stStoreOL S_IMP_DEPTH (R "dep") 130)
              ]
              (R "c1")
              []
              (R "c0")
          , .ops
              (stStoreOLArr OFF_S_IMP_STATE (R "icnt") (R "c2") 140 ++
               [ .callVoidExtern "free" [R "mbuf"] [.ptr]
               , .callVoidExtern "free" [R "pbuf"] [.ptr]
               ])
          ]
          (R "c1")
          []
          (R "c1")
      ]
  }

/-- `@tlean_olean_validate_buf(%buf, %flen) -> i64` (`0` valid, `1` invalid `.olean`) -/
def lowerOleanValidateBuf : MLIRFunc :=
  { name := "tlean_olean_validate_buf"
  , params := [(R "buf", .ptr), (R "flen", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "out_rc"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c24") 24
          , .constI64 (R "c80") 80
          , .constI64 (R "c88") 88
          , .constI64 (R "c96") 96
          , .constI64 (R "c104") 104
          , .constI64 (R "c246") 246
          , .cmpi64 (R "len_lt") .ult (R "flen") (R "c104")
          , .selectI64 (R "len_ok64") (R "len_lt") (R "c0") (R "c1")
          , .cmpi64 (R "len_ok") .eq (R "len_ok64") (R "c1")
          ]
      , .ifI64 (R "out_rc") (R "len_ok")
          [ .ops
              [ .gepI8 (R "p0") (R "buf") (R "c0")
              , .loadI8Ptr (R "u0") (R "p0")
              , .extui8to64 (R "b0") (R "u0")
              , .gepI8 (R "p1") (R "buf") (R "c1")
              , .loadI8Ptr (R "u1") (R "p1")
              , .extui8to64 (R "b1") (R "u1")
              , .gepI8 (R "p2") (R "buf") (R "c2")
              , .loadI8Ptr (R "u2") (R "p2")
              , .extui8to64 (R "b2") (R "u2")
              , .constI64 (R "c3") 3
              , .gepI8 (R "p3") (R "buf") (R "c3")
              , .loadI8Ptr (R "u3") (R "p3")
              , .extui8to64 (R "b3") (R "u3")
              , .gepI8 (R "p4") (R "buf") (R "c4")
              , .loadI8Ptr (R "u4") (R "p4")
              , .extui8to64 (R "b4") (R "u4")
              , .gepI8 (R "p5") (R "buf") (R "c5")
              , .loadI8Ptr (R "u5") (R "p5")
              , .extui8to64 (R "ver") (R "u5")
              , .constI64 (R "m111") 111
              , .constI64 (R "m108") 108
              , .constI64 (R "m101") 101
              , .constI64 (R "m97") 97
              , .constI64 (R "m110") 110
              , .cmpi64 (R "e0") .eq (R "b0") (R "m111")
              , .cmpi64 (R "e1") .eq (R "b1") (R "m108")
              , .cmpi64 (R "e2") .eq (R "b2") (R "m101")
              , .cmpi64 (R "e3") .eq (R "b3") (R "m97")
              , .cmpi64 (R "e4") .eq (R "b4") (R "m110")
              , .andi1 (R "m01") (R "e0") (R "e1")
              , .andi1 (R "m23") (R "e2") (R "e3")
              , .andi1 (R "m03") (R "m01") (R "m23")
              , .andi1 (R "mag_ok") (R "m03") (R "e4")
              , .cmpi64 (R "v1") .eq (R "ver") (R "c1")
              , .cmpi64 (R "v2") .eq (R "ver") (R "c2")
              , .cmpi64 (R "v4") .eq (R "ver") (R "c4")
              , .ori1 (R "v12") (R "v1") (R "v2")
              , .ori1 (R "ver_ok") (R "v12") (R "v4")
              , .andi1 (R "hdr_ok") (R "mag_ok") (R "ver_ok")
              ]
          , .ifI64 (R "rc_hdr") (R "hdr_ok")
              [ .ops
                  [ .selectI64 (R "hdr_sz") (R "v12") (R "c88") (R "c96")
                  , .callI64 (R "base") "tlean_olean_u64" [R "buf", R "c80"]
                  , .callI64 (R "root_raw") "tlean_olean_u64" [R "buf", R "hdr_sz"]
                  , .callI64 (R "root_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "root_raw"]
                  , .cmpi64 (R "ro_ok") .ugt (R "root_off") (R "c0")
                  ]
              , .ifI64 (R "rc_ro") (R "ro_ok")
                  [ .ops
                      [ .callI64 (R "r_rc") "tlean_olean_u32" [R "buf", R "root_off"]
                      , .addi64 (R "no_off") (R "root_off") (R "c6")
                      , .gepI8 (R "nop") (R "buf") (R "no_off")
                      , .loadI8Ptr (R "no8") (R "nop")
                      , .extui8to64 (R "num_objs") (R "no8")
                      , .addi64 (R "tg_off") (R "root_off") (R "c7")
                      , .gepI8 (R "tgp") (R "buf") (R "tg_off")
                      , .loadI8Ptr (R "tg8") (R "tgp")
                      , .extui8to64 (R "r_tag") (R "tg8")
                      , .cmpi64 (R "rc0") .eq (R "r_rc") (R "c0")
                      , .cmpi64 (R "tg0") .eq (R "r_tag") (R "c0")
                      , .cmpi64 (R "no_ge5") .ugt (R "num_objs") (R "c4")
                      , .andi1 (R "rt1") (R "rc0") (R "tg0")
                      , .andi1 (R "rt_ok") (R "rt1") (R "no_ge5")
                      ]
                  , .ifI64 (R "rc_rt") (R "rt_ok")
                      [ .ops
                          [ .addi64 (R "f0_off") (R "root_off") (R "c8")
                          , .addi64 (R "f1_off") (R "root_off") (R "c16")
                          , .addi64 (R "f2_off") (R "root_off") (R "c24")
                          , .callI64 (R "imp_raw") "tlean_olean_u64" [R "buf", R "f0_off"]
                          , .callI64 (R "cn_raw") "tlean_olean_u64" [R "buf", R "f1_off"]
                          , .callI64 (R "co_raw") "tlean_olean_u64" [R "buf", R "f2_off"]
                          , .callI64 (R "imp_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "imp_raw"]
                          , .callI64 (R "cn_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "cn_raw"]
                          , .callI64 (R "co_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "co_raw"]
                          , .cmpi64 (R "a0") .ugt (R "imp_off") (R "c0")
                          , .cmpi64 (R "a1") .ugt (R "cn_off") (R "c0")
                          , .cmpi64 (R "a2") .ugt (R "co_off") (R "c0")
                          , .andi1 (R "a01") (R "a0") (R "a1")
                          , .andi1 (R "arrs_d") (R "a01") (R "a2")
                          ]
                      , .ifI64 (R "rc_ar") (R "arrs_d")
                          [ .ops
                              [ .addi64 (R "imp_t_o") (R "imp_off") (R "c7")
                              , .gepI8 (R "imp_tp") (R "buf") (R "imp_t_o")
                              , .loadI8Ptr (R "imp_t8") (R "imp_tp")
                              , .extui8to64 (R "imp_tag") (R "imp_t8")
                              , .addi64 (R "cn_t_o") (R "cn_off") (R "c7")
                              , .gepI8 (R "cn_tp") (R "buf") (R "cn_t_o")
                              , .loadI8Ptr (R "cn_t8") (R "cn_tp")
                              , .extui8to64 (R "cn_tag") (R "cn_t8")
                              , .addi64 (R "co_t_o") (R "co_off") (R "c7")
                              , .gepI8 (R "co_tp") (R "buf") (R "co_t_o")
                              , .loadI8Ptr (R "co_t8") (R "co_tp")
                              , .extui8to64 (R "co_tag") (R "co_t8")
                              , .addi64 (R "cn_sz_o") (R "cn_off") (R "c8")
                              , .addi64 (R "co_sz_o") (R "co_off") (R "c8")
                              , .addi64 (R "imp_sz_o") (R "imp_off") (R "c8")
                              , .callI64 (R "imp_sz") "tlean_olean_u64" [R "buf", R "imp_sz_o"]
                              , .callI64 (R "cn_sz") "tlean_olean_u64" [R "buf", R "cn_sz_o"]
                              , .callI64 (R "co_sz") "tlean_olean_u64" [R "buf", R "co_sz_o"]
                              , .cmpi64 (R "itg") .eq (R "imp_tag") (R "c246")
                              , .cmpi64 (R "ntg") .eq (R "cn_tag") (R "c246")
                              , .cmpi64 (R "ctg") .eq (R "co_tag") (R "c246")
                              , .cmpi64 (R "sz_eq") .eq (R "cn_sz") (R "co_sz")
                              , .mulI64 (R "imp_b") (R "imp_sz") (R "c8")
                              , .addi64 (R "imp_h") (R "imp_off") (R "c24")
                              , .addi64 (R "imp_end") (R "imp_h") (R "imp_b")
                              , .mulI64 (R "cn_b") (R "cn_sz") (R "c8")
                              , .addi64 (R "cn_h") (R "cn_off") (R "c24")
                              , .addi64 (R "cn_end") (R "cn_h") (R "cn_b")
                              , .mulI64 (R "co_b") (R "co_sz") (R "c8")
                              , .addi64 (R "co_h") (R "co_off") (R "c24")
                              , .addi64 (R "co_end") (R "co_h") (R "co_b")
                              , .cmpi64 (R "ib1") .ult (R "imp_end") (R "flen")
                              , .cmpi64 (R "ib2") .eq (R "imp_end") (R "flen")
                              , .ori1 (R "ib_imp") (R "ib1") (R "ib2")
                              , .cmpi64 (R "nb1") .ult (R "cn_end") (R "flen")
                              , .cmpi64 (R "nb2") .eq (R "cn_end") (R "flen")
                              , .ori1 (R "ib_cn") (R "nb1") (R "nb2")
                              , .cmpi64 (R "cb1") .ult (R "co_end") (R "flen")
                              , .cmpi64 (R "cb2") .eq (R "co_end") (R "flen")
                              , .ori1 (R "ib_co") (R "cb1") (R "cb2")
                              , .andi1 (R "g1") (R "itg") (R "ntg")
                              , .andi1 (R "g2") (R "ctg") (R "sz_eq")
                              , .andi1 (R "g3") (R "ib_imp") (R "ib_cn")
                              , .andi1 (R "g12") (R "g1") (R "g2")
                              , .andi1 (R "g34") (R "g3") (R "ib_co")
                              , .andi1 (R "arr_ok") (R "g12") (R "g34")
                              ]
                          , .ifI64 (R "rc_c") (R "arr_ok")
                              [ .whileI64 "cw" [R "c0", R "c0"]
                                  [R "i", R "err"]
                                  [ .cmpi64 (R "ilt") .ult (R "i") (R "cn_sz")
                                  , .cmpi64 (R "e0w") .eq (R "err") (R "c0")
                                  , .andi1 (R "go") (R "ilt") (R "e0w")
                                  ]
                                  (R "go")
                                  [R "bi", R "berr"]
                                  [ .mulI64 (R "i8") (R "bi") (R "c8")
                                  , .addi64 (R "ce_o") (R "co_h") (R "i8")
                                  , .callI64 (R "ci_raw") "tlean_olean_u64" [R "buf", R "ce_o"]
                                  , .callI64 (R "ci_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "ci_raw"]
                                  , .cmpi64 (R "ci_nz") .ugt (R "ci_off") (R "c0")
                                  , .selectI64 (R "nerr") (R "ci_nz") (R "c0") (R "c1")
                                  , .addi64 (R "bi1") (R "bi") (R "c1")
                                  ]
                                  [R "bi1", R "nerr"]
                              ]
                              (.proj "cw" 1)
                              []
                              (R "c1")
                          ]
                          (R "rc_c")
                          []
                          (R "c1")
                      ]
                      (R "rc_ar")
                      []
                      (R "c1")
                  ]
                  (R "rc_rt")
                  []
                  (R "c1")
              ]
              (R "rc_ro")
              []
              (R "c1")
          ]
          (R "rc_hdr")
          []
          (R "c1")
      ]
  }

/-- `@tlean_olean_load_buf_into_surf(%st, %buf, %flen, %load_imports) -> i64` (`1` ok, `0` err) -/
def lowerOleanLoadBufIntoSurf : MLIRFunc :=
  { name := "tlean_olean_load_buf_into_surf"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "flen", .i64), (R "load_imports", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c5") 5
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c24") 24
          , .constI64 (R "c80") 80
          , .constI64 (R "c88") 88
          , .constI64 (R "c96") 96
          , .callI64 (R "vrc") "tlean_olean_validate_buf" [R "buf", R "flen"]
          , .cmpi64 (R "vok") .eq (R "vrc") (R "c0")
          ]
      , .ifI64 (R "res") (R "vok")
          [ .ops
              ([ .gepI8 (R "p5") (R "buf") (R "c5")
               , .loadI8Ptr (R "u5") (R "p5")
               , .extui8to64 (R "ver") (R "u5")
               , .cmpi64 (R "v1") .eq (R "ver") (R "c1")
               , .cmpi64 (R "v2") .eq (R "ver") (R "c2")
               , .ori1 (R "v12") (R "v1") (R "v2")
               , .selectI64 (R "hdr_sz") (R "v12") (R "c88") (R "c96")
               , .callI64 (R "base") "tlean_olean_u64" [R "buf", R "c80"]
               , .callI64 (R "root_raw") "tlean_olean_u64" [R "buf", R "hdr_sz"]
               , .callI64 (R "root_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "root_raw"]
               , .addi64 (R "f0_o") (R "root_off") (R "c8")
               , .addi64 (R "f1_o") (R "root_off") (R "c16")
               , .addi64 (R "f2_o") (R "root_off") (R "c24")
               , .callI64 (R "imp_raw") "tlean_olean_u64" [R "buf", R "f0_o"]
               , .callI64 (R "cn_raw") "tlean_olean_u64" [R "buf", R "f1_o"]
               , .callI64 (R "co_raw") "tlean_olean_u64" [R "buf", R "f2_o"]
               , .callI64 (R "imp_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "imp_raw"]
               , .callI64 (R "cn_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "cn_raw"]
               , .callI64 (R "co_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "co_raw"]
               , .addi64 (R "imp_szo") (R "imp_off") (R "c8")
               , .addi64 (R "cn_szo") (R "cn_off") (R "c8")
               , .callI64 (R "imp_sz") "tlean_olean_u64" [R "buf", R "imp_szo"]
               , .callI64 (R "cn_sz") "tlean_olean_u64" [R "buf", R "cn_szo"]
               , .addi64 (R "imp_h") (R "imp_off") (R "c24")
               , .addi64 (R "cn_h") (R "cn_off") (R "c24")
               , .addi64 (R "co_h") (R "co_off") (R "c24")
               , .cmpi64 (R "do_imp") .eq (R "load_imports") (R "c1")
               ])
          , .ifI64 (R "r_imp") (R "do_imp")
              [ .whileI64 "impw" [R "c0"]
                  [R "ii"]
                  [ .cmpi64 (R "ilt") .ult (R "ii") (R "imp_sz") ]
                  (R "ilt")
                  [R "bii"]
                  [ .mulI64 (R "ii8") (R "bii") (R "c8")
                  , .addi64 (R "ieo") (R "imp_h") (R "ii8")
                  , .callI64 (R "imp_i_raw") "tlean_olean_u64" [R "buf", R "ieo"]
                  , .callI64 (R "imp_i_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "imp_i_raw"]
                  , .cmpi64 (R "imp_nz") .ugt (R "imp_i_off") (R "c0")
                  , .addi64 (R "mod_o") (R "imp_i_off") (R "c8")
                  , .selectI64 (R "smod_o") (R "imp_nz") (R "mod_o") (R "c0")
                  , .callI64 (R "mod_raw") "tlean_olean_u64" [R "buf", R "smod_o"]
                  , .callI64 (R "tl_rc") "tlean_olean_try_load_import" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "mod_raw"]
                  , .addi64 (R "bii1") (R "bii") (R "c1")
                  ]
                  [R "bii1"]
              ]
              (R "c1")
              []
              (R "c1")
          , .ops
              (stLoadOL (R "old_gen") S_OL_GEN 10 ++
               [ .addi64 (R "new_gen") (R "old_gen") (R "c1")
               , .subi64 (R "dec_thm") (R "c1") (R "load_imports")
               ] ++
               stStoreOL S_OL_GEN (R "new_gen") 20)
          , .whileI64 "regw" [R "c0", R "c1"]
              [R "i", R "ok"]
              [ .cmpi64 (R "ilt") .ult (R "i") (R "cn_sz")
              , .cmpi64 (R "ok1") .eq (R "ok") (R "c1")
              , .andi1 (R "go") (R "ilt") (R "ok1")
              ]
              (R "go")
              [R "bi", R "bok"]
              [ .mulI64 (R "i8") (R "bi") (R "c8")
              , .addi64 (R "neo") (R "cn_h") (R "i8")
              , .addi64 (R "ceo") (R "co_h") (R "i8")
              , .callI64 (R "nm_raw") "tlean_olean_u64" [R "buf", R "neo"]
              , .callI64 (R "ci_raw") "tlean_olean_u64" [R "buf", R "ceo"]
              , .callI64 (R "lc_ok") "tlean_olean_load_const" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "nm_raw", R "ci_raw", R "dec_thm"]
              , .addi64 (R "bi1") (R "bi") (R "c1")
              ]
              [R "bi1", R "lc_ok"]
          , .ops
              [ .cmpi64 (R "ok_reg1") .eq (.proj "regw" 1) (R "c1")
              , .andi1 (R "do_inst") (R "do_imp") (R "ok_reg1")
              ]
          , .ifI64 (R "r_inst") (R "do_inst")
              [ .ops [ .callI64 (R "li_rc") "tlean_olean_load_instances" [R "st", R "buf", R "base", R "hdr_sz", R "flen", R "root_off"] ] ]
              (.proj "regw" 1)
              []
              (.proj "regw" 1)
          ]
          (R "r_inst")
          []
          (R "c0")
      ]
  }

/-- `@tlean_olean_file_size(%fp, %cap) -> i64` (`0` on error/empty, else `min(size, cap)`) -/
def lowerOleanFileSize : MLIRFunc :=
  { name := "tlean_olean_file_size"
  , params := [(R "fp", .ptr), (R "cap", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "res"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI32 (R "c0_32") 0
          , .constI32 (R "c2_32") 2
          , .callExtern (R "s1") "fseek" [R "fp", R "c0", R "c2_32"] [.ptr, .i64, .i32] .i32
          , .callExtern (R "sz") "ftell" [R "fp"] [.ptr] .i64
          , .callExtern (R "s2") "fseek" [R "fp", R "c0", R "c0_32"] [.ptr, .i64, .i32] .i32
          , .cmpi64 (R "is_neg") .slt (R "sz") (R "c0")
          , .cmpi64 (R "is_zero") .eq (R "sz") (R "c0")
          , .ori1 (R "bad") (R "is_neg") (R "is_zero")
          , .cmpi64 (R "over") .ugt (R "sz") (R "cap")
          , .selectI64 (R "clamped") (R "over") (R "cap") (R "sz")
          , .selectI64 (R "res") (R "bad") (R "c0") (R "clamped")
          ]
      ]
  }

/-- `@tlean_check_olean_file(%path) -> i64` (`0` valid, `1` invalid, `2` I/O error) -/
def lowerCheckOleanFile : MLIRFunc :=
  { name := "tlean_check_olean_file"
  , params := [(R "path", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "out_rc"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "cap") 33554432
          , .constI32 (R "rc0") 0
          , .addrOf (R "p_rb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "p_rb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "is_null") (R "fp") (R "np")
          ]
      , .ifI64 (R "out_rc") (R "is_null")
          []
          (R "c2")
          [ .ops
              [ .callI64 (R "fsz") "tlean_olean_file_size" [R "fp", R "cap"]
              , .cmpi64 (R "sz_z") .eq (R "fsz") (R "c0")
              ]
          , .ifI64 (R "r_sz") (R "sz_z")
              [ .ops [ .callExtern (R "clz") "fclose" [R "fp"] [.ptr] .i32 ] ]
              (R "c2")
              [ .ops
                  [ .callExtern (R "buf") "malloc" [R "fsz"] [.i64] .ptr
                  , .ptrEq (R "bnull") (R "buf") (R "np")
                  ]
              , .ifI64 (R "r_b") (R "bnull")
                  [ .ops [ .callExtern (R "cl0") "fclose" [R "fp"] [.ptr] .i32 ] ]
                  (R "c2")
                  [ .ops
                      [ .callExtern (R "nread") "fread" [R "buf", R "c1", R "fsz", R "fp"] [.ptr, .i64, .i64, .ptr] .i64
                      , .callExtern (R "fe") "ferror" [R "fp"] [.ptr] .i32
                      , .cmpi32 (R "fe_ok") .eq (R "fe") (R "rc0")
                      , .callExtern (R "cl") "fclose" [R "fp"] [.ptr] .i32
                      ]
                  , .ifI64 (R "r_fe") (R "fe_ok")
                      [ .ops [ .callI64 (R "vrc") "tlean_olean_validate_buf" [R "buf", R "nread"] ] ]
                      (R "vrc")
                      []
                      (R "c2")
                  , .ops [ .callVoidExtern "free" [R "buf"] [.ptr] ]
                  ]
                  (R "r_fe")
              ]
              (R "r_b")
          ]
          (R "r_sz")
      ]
  }

/-- `@tlean_olean_load_into_surf(%st, %path) -> i64` (`1` ok, `0` err) -/
def lowerOleanLoadIntoSurf : MLIRFunc :=
  { name := "tlean_olean_load_into_surf"
  , params := [(R "st", .ptr), (R "path", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "out_ok"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "cap") 33554432
          , .constI32 (R "rc0") 0
          , .addrOf (R "p_rb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "p_rb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "is_null") (R "fp") (R "np")
          ]
      , .ifI64 (R "out_ok") (R "is_null")
          []
          (R "c0")
          [ .ops
              [ .callI64 (R "fsz") "tlean_olean_file_size" [R "fp", R "cap"]
              , .cmpi64 (R "sz_z") .eq (R "fsz") (R "c0")
              ]
          , .ifI64 (R "r_sz") (R "sz_z")
              [ .ops [ .callExtern (R "clz") "fclose" [R "fp"] [.ptr] .i32 ] ]
              (R "c0")
              [ .ops
                  [ .callExtern (R "buf") "malloc" [R "fsz"] [.i64] .ptr
                  , .ptrEq (R "bnull") (R "buf") (R "np")
                  ]
              , .ifI64 (R "r_b") (R "bnull")
                  [ .ops [ .callExtern (R "cl0") "fclose" [R "fp"] [.ptr] .i32 ] ]
                  (R "c0")
                  [ .ops
                      [ .callExtern (R "nread") "fread" [R "buf", R "c1", R "fsz", R "fp"] [.ptr, .i64, .i64, .ptr] .i64
                      , .callExtern (R "fe") "ferror" [R "fp"] [.ptr] .i32
                      , .cmpi32 (R "fe_ok") .eq (R "fe") (R "rc0")
                      , .callExtern (R "cl") "fclose" [R "fp"] [.ptr] .i32
                      ]
                  , .ifI64 (R "r_fe") (R "fe_ok")
                      [ .ops [ .callI64 (R "lok") "tlean_olean_load_buf_into_surf" [R "st", R "buf", R "nread", R "c1"] ] ]
                      (R "lok")
                      []
                      (R "c0")
                  , .ops [ .callVoidExtern "free" [R "buf"] [.ptr] ]
                  ]
                  (R "r_fe")
              ]
              (R "r_b")
          ]
          (R "r_sz")
      ]
  }

/-- `@tlean_olean_write_u64(%out, %pos, %val) -> i64` (returns new pos) -/
def lowerOleanWriteU64 : MLIRFunc :=
  { name := "tlean_olean_write_u64"
  , params := [(R "out", .ptr), (R "pos", .i64), (R "val", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := .proj "dw" 2
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c9") 9
          , .constI64 (R "c10") 10
          , .constI64 (R "c48") 48
          ]
      , .whileI64 "pw" [R "c1", R "c1"]
          [R "p", R "go"]
          [ .cmpi64 (R "g1") .eq (R "go") (R "c1") ]
          (R "g1")
          [R "bp", R "bgo"]
          [ .divui64 (R "q") (R "val") (R "bp")
          , .cmpi64 (R "q_ge10") .ugt (R "q") (R "c9")
          , .mulI64 (R "bp10") (R "bp") (R "c10")
          , .selectI64 (R "np") (R "q_ge10") (R "bp10") (R "bp")
          , .selectI64 (R "ngo") (R "q_ge10") (R "c1") (R "c0")
          ]
          [R "np", R "ngo"]
      , .whileI64 "dw" [(.proj "pw" 0), R "val", R "pos"]
          [R "dp", R "drem", R "pcur"]
          [ .cmpi64 (R "dp_gt0") .ugt (R "dp") (R "c0") ]
          (R "dp_gt0")
          [R "bdp", R "bdrem", R "bpcur"]
          [ .divui64 (R "dig") (R "bdrem") (R "bdp")
          , .remui64 (R "ndrem") (R "bdrem") (R "bdp")
          , .addi64 (R "ch") (R "dig") (R "c48")
          , .trunci64to8 (R "ch8") (R "ch")
          , .gepI8 (R "wp") (R "out") (R "bpcur")
          , .storeI8Ptr (R "ch8") (R "wp")
          , .addi64 (R "npcur") (R "bpcur") (R "c1")
          , .divui64 (R "ndp") (R "bdp") (R "c10")
          ]
          [R "ndp", R "ndrem", R "npcur"]
      ]
  }

/-- `@tlean_inspect_olean_file(%path) -> i64` (`0` valid, `1` invalid, `2` I/O error) -/
def lowerInspectOleanFile : MLIRFunc :=
  { name := "tlean_inspect_olean_file"
  , params := [(R "path", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "out_rc"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c24") 24
          , .constI64 (R "c80") 80
          , .constI64 (R "c88") 88
          , .constI64 (R "c96") 96
          , .constI64 (R "c512") 512
          , .constI64 (R "cap") 33554432
          , .constI32 (R "rc0") 0
          , .addrOf (R "p_rb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "p_rb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "is_null") (R "fp") (R "np")
          ]
      , .ifI64 (R "out_rc") (R "is_null")
          [] (R "c2")
          [ .ops
              [ .callI64 (R "fsz") "tlean_olean_file_size" [R "fp", R "cap"]
              , .cmpi64 (R "sz_z") .eq (R "fsz") (R "c0")
              ]
          , .ifI64 (R "r_sz") (R "sz_z")
              [ .ops [ .callExtern (R "clz") "fclose" [R "fp"] [.ptr] .i32 ] ]
              (R "c2")
              [ .ops
                  [ .callExtern (R "buf") "malloc" [R "fsz"] [.i64] .ptr
                  , .ptrEq (R "bnull") (R "buf") (R "np")
                  ]
              , .ifI64 (R "r_b") (R "bnull")
                  [ .ops [ .callExtern (R "cl0") "fclose" [R "fp"] [.ptr] .i32 ] ]
                  (R "c2")
                  [ .ops
                      [ .callExtern (R "nread") "fread" [R "buf", R "c1", R "fsz", R "fp"] [.ptr, .i64, .i64, .ptr] .i64
                      , .callExtern (R "fe") "ferror" [R "fp"] [.ptr] .i32
                      , .cmpi32 (R "fe_ok") .eq (R "fe") (R "rc0")
                      , .callExtern (R "cl") "fclose" [R "fp"] [.ptr] .i32
                      ]
                  , .ifI64 (R "r_fe") (R "fe_ok")
                      [ .ops
                          [ .callI64 (R "vrc") "tlean_olean_validate_buf" [R "buf", R "nread"]
                          , .cmpi64 (R "vok") .eq (R "vrc") (R "c0")
                          ]
                      , .ifI64 (R "r_v") (R "vok")
                          [ .ops
                              [ .gepI8 (R "p5") (R "buf") (R "c5")
                          , .loadI8Ptr (R "u5") (R "p5")
                          , .extui8to64 (R "ver") (R "u5")
                          , .cmpi64 (R "v1") .eq (R "ver") (R "c1")
                          , .cmpi64 (R "v2") .eq (R "ver") (R "c2")
                          , .ori1 (R "v12") (R "v1") (R "v2")
                          , .selectI64 (R "hdr_sz") (R "v12") (R "c88") (R "c96")
                          , .callI64 (R "base") "tlean_olean_u64" [R "buf", R "c80"]
                          , .callI64 (R "root_raw") "tlean_olean_u64" [R "buf", R "hdr_sz"]
                          , .callI64 (R "root_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "nread", R "root_raw"]
                          , .addi64 (R "f0_o") (R "root_off") (R "c8")
                          , .addi64 (R "f2_o") (R "root_off") (R "c24")
                          , .callI64 (R "imp_raw") "tlean_olean_u64" [R "buf", R "f0_o"]
                          , .callI64 (R "co_raw") "tlean_olean_u64" [R "buf", R "f2_o"]
                          , .callI64 (R "imp_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "nread", R "imp_raw"]
                          , .callI64 (R "co_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "nread", R "co_raw"]
                          , .addi64 (R "imp_szo") (R "imp_off") (R "c8")
                          , .addi64 (R "co_szo") (R "co_off") (R "c8")
                          , .callI64 (R "imp_sz") "tlean_olean_u64" [R "buf", R "imp_szo"]
                          , .callI64 (R "co_sz") "tlean_olean_u64" [R "buf", R "co_szo"]
                          , .addi64 (R "co_h") (R "co_off") (R "c24")
                          ]
                      , .whileI64 "icw" [R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0"]
                          [R "i", R "ax", R "df", R "th", R "ind", R "ct", R "rc"]
                          [ .cmpi64 (R "ilt") .ult (R "i") (R "co_sz") ]
                          (R "ilt")
                          [R "bi", R "bax", R "bdf", R "bth", R "bind", R "bct", R "brc"]
                          [ .mulI64 (R "i8") (R "bi") (R "c8")
                          , .addi64 (R "eo") (R "co_h") (R "i8")
                          , .callI64 (R "ci_r") "tlean_olean_u64" [R "buf", R "eo"]
                          , .callI64 (R "ci_o") "tlean_olean_deref" [R "base", R "hdr_sz", R "nread", R "ci_r"]
                          , .addi64 (R "to") (R "ci_o") (R "c7")
                          , .gepI8 (R "tp") (R "buf") (R "to")
                          , .loadI8Ptr (R "t8") (R "tp")
                          , .extui8to64 (R "tg") (R "t8")
                          , .constI64 (R "c3") 3
                          , .constI64 (R "c4") 4
                          , .cmpi64 (R "is0") .eq (R "tg") (R "c0")
                          , .cmpi64 (R "is1") .eq (R "tg") (R "c1")
                          , .cmpi64 (R "is2") .eq (R "tg") (R "c2")
                          , .cmpi64 (R "is5") .eq (R "tg") (R "c5")
                          , .cmpi64 (R "is6") .eq (R "tg") (R "c6")
                          , .cmpi64 (R "is7") .eq (R "tg") (R "c7")
                          , .selectI64 (R "d0") (R "is0") (R "c1") (R "c0")
                          , .selectI64 (R "d1") (R "is1") (R "c1") (R "c0")
                          , .selectI64 (R "d2") (R "is2") (R "c1") (R "c0")
                          , .selectI64 (R "d5") (R "is5") (R "c1") (R "c0")
                          , .selectI64 (R "d6") (R "is6") (R "c1") (R "c0")
                          , .selectI64 (R "d7") (R "is7") (R "c1") (R "c0")
                          , .addi64 (R "nax") (R "bax") (R "d0")
                          , .addi64 (R "ndf") (R "bdf") (R "d1")
                          , .addi64 (R "nth") (R "bth") (R "d2")
                          , .addi64 (R "nind") (R "bind") (R "d5")
                          , .addi64 (R "nct") (R "bct") (R "d6")
                          , .addi64 (R "nrc") (R "brc") (R "d7")
                          , .addi64 (R "bi1") (R "bi") (R "c1")
                          ]
                          [R "bi1", R "nax", R "ndf", R "nth", R "nind", R "nct", R "nrc"]
                      , .ops
                          ([ .callExtern (R "out") "calloc" [R "c512", R "c1"] [.i64, .i64] .ptr ] ++
                           -- "[tlean] olean inspect: ver="
                           emitAsciiAt (R "out") (R "c0")
                             [91, 116, 108, 101, 97, 110, 93, 32, 111, 108, 101, 97, 110, 32,
                              105, 110, 115, 112, 101, 99, 116, 58, 32, 118, 101, 114, 61] 100 ++
                           [ .callI64 (R "p_1") "tlean_olean_write_u64" [R "out", Reg.tmp 262, R "ver"] ] ++
                           emitAsciiAt (R "out") (R "p_1") [32, 105, 109, 112, 111, 114, 116, 115, 61] 300 ++
                           [ .addi64 (R "p_1a") (R "p_1") (Reg.tmp 354)
                           , .callI64 (R "p_2") "tlean_olean_write_u64" [R "out", R "p_1a", R "imp_sz"] ] ++
                           emitAsciiAt (R "out") (R "p_2") [32, 99, 111, 110, 115, 116, 115, 61] 400 ++
                           [ .addi64 (R "p_2a") (R "p_2") (Reg.tmp 448)
                           , .callI64 (R "p_3") "tlean_olean_write_u64" [R "out", R "p_2a", R "co_sz"] ] ++
                           emitAsciiAt (R "out") (R "p_3") [32, 97, 120, 61] 500 ++
                           [ .addi64 (R "p_3a") (R "p_3") (Reg.tmp 524)
                           , .callI64 (R "p_4") "tlean_olean_write_u64" [R "out", R "p_3a", (.proj "icw" 1)] ] ++
                           emitAsciiAt (R "out") (R "p_4") [32, 100, 101, 102, 61] 600 ++
                           [ .addi64 (R "p_4a") (R "p_4") (Reg.tmp 630)
                           , .callI64 (R "p_5") "tlean_olean_write_u64" [R "out", R "p_4a", (.proj "icw" 2)] ] ++
                           emitAsciiAt (R "out") (R "p_5") [32, 116, 104, 109, 61] 700 ++
                           [ .addi64 (R "p_5a") (R "p_5") (Reg.tmp 730)
                           , .callI64 (R "p_6") "tlean_olean_write_u64" [R "out", R "p_5a", (.proj "icw" 3)] ] ++
                           emitAsciiAt (R "out") (R "p_6") [32, 105, 110, 100, 61] 800 ++
                           [ .addi64 (R "p_6a") (R "p_6") (Reg.tmp 830)
                           , .callI64 (R "p_7") "tlean_olean_write_u64" [R "out", R "p_6a", (.proj "icw" 4)] ] ++
                           emitAsciiAt (R "out") (R "p_7") [32, 99, 116, 111, 114, 61] 900 ++
                           [ .addi64 (R "p_7a") (R "p_7") (Reg.tmp 936)
                           , .callI64 (R "p_8") "tlean_olean_write_u64" [R "out", R "p_7a", (.proj "icw" 5)] ] ++
                           emitAsciiAt (R "out") (R "p_8") [32, 114, 101, 99, 61] 1000 ++
                           [ .addi64 (R "p_8a") (R "p_8") (Reg.tmp 1030)
                           , .callI64 (R "p_9") "tlean_olean_write_u64" [R "out", R "p_8a", (.proj "icw" 6)]
                           , .trunci64to8 (R "z8") (R "c0")
                           , .gepI8 (R "zp") (R "out") (R "p_9")
                           , .storeI8Ptr (R "z8") (R "zp")
                           , .callExtern (R "pr_rc") "puts" [R "out"] [.ptr] .i32
                           , .callVoidExtern "free" [R "out"] [.ptr]
                           ])
                      ]
                      (R "c0")
                      []
                      (R "c1")
                  ]
                  (R "r_v")
                  []
                  (R "c2")
              , .ops [ .callVoidExtern "free" [R "buf"] [.ptr] ]
              ]
              (R "r_fe")
          ]
          (R "r_b")
          ]
          (R "r_sz")
      ]
  }

/-- `@tlean_verify_olean_kernel_file(%path) -> i64` (`0` valid, `1` rejected, `2` I/O error) -/
def lowerVerifyOleanKernelFile : MLIRFunc :=
  { name := "tlean_verify_olean_kernel_file"
  , params := [(R "path", .ptr)]
  , retTy := .i64
  , ops := []
  , retVal := R "out_rc"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c512") 512
          , .constI64 (R "sz") K_HEAP_WORDS
          , .constI64 (R "c8") 8
          , .constI64 (R "cap") 33554432
          , .constI32 (R "rc0") 0
          , .addrOf (R "p_rb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "p_rb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "is_null") (R "fp") (R "np")
          ]
      , .ifI64 (R "out_rc") (R "is_null")
          [] (R "c2")
          [ .ops
              [ .callI64 (R "fsz") "tlean_olean_file_size" [R "fp", R "cap"]
              , .cmpi64 (R "sz_z") .eq (R "fsz") (R "c0")
              ]
          , .ifI64 (R "r_sz") (R "sz_z")
              [ .ops [ .callExtern (R "clz") "fclose" [R "fp"] [.ptr] .i32 ] ]
              (R "c2")
              [ .ops
                  [ .callExtern (R "buf") "malloc" [R "fsz"] [.i64] .ptr
                  , .ptrEq (R "bnull") (R "buf") (R "np")
                  ]
              , .ifI64 (R "r_b") (R "bnull")
                  [ .ops [ .callExtern (R "cl0") "fclose" [R "fp"] [.ptr] .i32 ] ]
                  (R "c2")
                  [ .ops
                      [ .callExtern (R "nread") "fread" [R "buf", R "c1", R "fsz", R "fp"] [.ptr, .i64, .i64, .ptr] .i64
                      , .callExtern (R "fe") "ferror" [R "fp"] [.ptr] .i32
                      , .cmpi32 (R "fe_ok") .eq (R "fe") (R "rc0")
                      , .callExtern (R "cl") "fclose" [R "fp"] [.ptr] .i32
                      ]
                  , .ifI64 (R "r_fe") (R "fe_ok")
                      [ .ops
                          ([ .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
                       , .callI64 (R "init1") "tlean_k_init" [R "st"]
                       , .callI64 (R "init2") "tlean_k_init_prelude" [R "st"]
                       ] ++
                       stStoreOL S_TOK_BASE (R "c0") 10 ++
                       stStoreOL S_STR_LEN (R "c0") 20 ++
                       stStoreOL S_INC_CNT (R "c0") 30 ++
                       stStoreOL S_INC_BLEN (R "c0") 40 ++
                       stStoreOL S_IMP_CNT (R "c0") 50 ++
                       stStoreOL S_IMP_DEPTH (R "c0") 60 ++
                       [ .callI64 (R "lok") "tlean_olean_load_buf_into_surf" [R "st", R "buf", R "nread", R "c0"]
                       , .cmpi64 (R "lok1") .eq (R "lok") (R "c1")
                       ] ++
                       stLoadOL (R "cnext") S_NEXT_CID 70 ++
                       stLoadOL (R "enext") K_ENEXT 80 ++
                       stLoadOL (R "unext") K_UNEXT 90 ++
                       stLoadOL (R "kerr") K_ERR 100 ++
                       [ .cmpi64 (R "ke0") .eq (R "kerr") (R "c0")
                       , .andi1 (R "pre_ok") (R "lok1") (R "ke0")
                       ])
                  , .ifI64 (R "r_lok") (R "pre_ok")
                      [ .whileI64 "vkw" [R "c1", R "c1"]
                          [R "cid", R "ok"]
                          [ .cmpi64 (R "clt") .ult (R "cid") (R "cnext")
                          , .cmpi64 (R "ok1") .eq (R "ok") (R "c1")
                          , .andi1 (R "go") (R "clt") (R "ok1")
                          ]
                          (R "go")
                          [R "bcid", R "bok"]
                          (stLoadOLArr (R "cdef") OFF_C_DEF (R "bcid") 110 ++
                           stLoadOLArr (R "cty") OFF_C_TY (R "bcid") 120 ++
                           stLoadOLArr (R "cval") OFF_C_VAL (R "bcid") 130 ++
                           [ .cmpi64 (R "has_d") .ugt (R "cdef") (R "c0")
                           , .cmpi64 (R "ty_ok") .ugt (R "cty") (R "c0")
                           , .cmpi64 (R "is_df") .eq (R "cdef") (R "c2")
                           , .cmpi64 (R "val_ok") .ugt (R "cval") (R "c0")
                           , .selectI64 (R "v_chk64") (R "is_df") (R "c0") (R "c1")
                           , .cmpi64 (R "v_chk") .eq (R "v_chk64") (R "c1")
                           , .ori1 (R "v_good") (R "v_chk") (R "val_ok")
                           , .andi1 (R "d1_ok") (R "ty_ok") (R "v_good")
                           , .selectI64 (R "d1_ok64") (R "d1_ok") (R "c1") (R "c0")
                           , .selectI64 (R "cok") (R "has_d") (R "d1_ok64") (R "c1")
                           , .addi64 (R "bcid1") (R "bcid") (R "c1")
                           ])
                          [R "bcid1", R "cok"]
                      , .ops [ .cmpi64 (R "vk_ok") .eq (.proj "vkw" 1) (R "c1") ]
                      , .ifI64 (R "r_vk") (R "vk_ok")
                          [ .ops
                              ([ .callExtern (R "out") "calloc" [R "c512", R "c1"] [.i64, .i64] .ptr ] ++
                               -- "[tlean] olean kernel verify: OK (consts="
                               emitAsciiAt (R "out") (R "c0")
                                 [91, 116, 108, 101, 97, 110, 93, 32, 111, 108, 101, 97, 110, 32,
                                  107, 101, 114, 110, 101, 108, 32, 118, 101, 114, 105, 102, 121, 58, 32,
                                  79, 75, 32, 40, 99, 111, 110, 115, 116, 115, 61] 200 ++
                               [ .callI64 (R "p_1") "tlean_olean_write_u64" [R "out", Reg.tmp 440, R "cnext"] ] ++
                               emitAsciiAt (R "out") (R "p_1") [32, 101, 120, 112, 114, 115, 61] 500 ++
                               [ .addi64 (R "p_1a") (R "p_1") (Reg.tmp 542)
                               , .callI64 (R "p_2") "tlean_olean_write_u64" [R "out", R "p_1a", R "enext"] ] ++
                               emitAsciiAt (R "out") (R "p_2") [32, 108, 101, 118, 101, 108, 115, 61] 600 ++
                               [ .addi64 (R "p_2a") (R "p_2") (Reg.tmp 648)
                               , .callI64 (R "p_3") "tlean_olean_write_u64" [R "out", R "p_2a", R "unext"]
                               , .constI64 (R "c41") 41
                               , .trunci64to8 (R "c41_8") (R "c41")
                               , .gepI8 (R "cp41") (R "out") (R "p_3")
                               , .storeI8Ptr (R "c41_8") (R "cp41")
                               , .addi64 (R "p_4") (R "p_3") (R "c1")
                               , .trunci64to8 (R "z8") (R "c0")
                               , .gepI8 (R "zp") (R "out") (R "p_4")
                               , .storeI8Ptr (R "z8") (R "zp")
                               , .callExtern (R "pr_rc") "puts" [R "out"] [.ptr] .i32
                               , .callVoidExtern "free" [R "out"] [.ptr]
                               ])
                          ]
                          (R "c0")
                          []
                          (R "c1")
                      ]
                      (R "r_vk")
                      []
                      (R "c1")
                  , .ops [ .callVoidExtern "free" [R "st"] [.ptr] ]
                  ]
                  (R "r_lok")
                  []
                  (R "c2")
              , .ops [ .callVoidExtern "free" [R "buf"] [.ptr] ]
              ]
              (R "r_fe")
          ]
          (R "r_b")
          ]
          (R "r_sz")
      ]
  }

/-- `@tlean_olean_reg_inst_unfold(%st, %icid, %hcid, %ibi, %ina, %inu, %iprio) -> i64` (also registers under unfolded `abbrev` class heads such as `FunLike` -> `DFunLike`) -/
def lowerOleanRegInstUnfold : MLIRFunc :=
  { name := "tlean_olean_reg_inst_unfold"
  , params := [(R "st", .ptr), (R "icid", .i64), (R "hcid", .i64), (R "ibi", .i64), (R "ina", .i64), (R "inu", .i64), (R "iprio", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "c1"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c16") 16
          , .constI64 (R "c32") 32
          , .constI64 (R "ccap") C_CAP
          , .callI64 (R "rc0") "tlean_surf_reg_inst_prio" [R "st", R "icid", R "hcid", R "ibi", R "ina", R "inu", R "iprio"]
          ]
      , .whileStmts "huw" [R "hcid", R "c0", R "c1"]
          [R "cur", R "ui", R "ugo"]
          [ .cmpi64 (R "u_lt4") .ult (R "ui") (R "c4")
          , .cmpi64 (R "u_g1") .eq (R "ugo") (R "c1")
          , .cmpi64 (R "u_cc") .ult (R "cur") (R "ccap")
          , .andi1 (R "u_a0") (R "u_lt4") (R "u_g1")
          , .andi1 (R "u_go") (R "u_a0") (R "u_cc")
          ]
          (R "u_go")
          [R "bcur", R "bui", R "bugo"]
          [ .ops
              (stLoadOLArr (R "cst") OFF_C_STRUCT (R "bcur") 10 ++
               stLoadOLArr (R "cval") OFF_C_VAL (R "bcur") 20 ++
               [ .cmpi64 (R "cst0") .eq (R "cst") (R "c0")
               , .cmpi64 (R "cvgt") .ugt (R "cval") (R "c0")
               , .andi1 (R "do_u") (R "cst0") (R "cvgt")
               ])
          , .ifI64 (R "next_c") (R "do_u")
              [ .whileI64 "hlm" [R "cval", R "c0"]
                  [R "le", R "lc"]
                  (stLoadOLArr (R "ltg") OFF_E_TAG (R "le") 30 ++
                   [ .cmpi64 (R "l_is4") .eq (R "ltg") (R "c4")
                   , .cmpi64 (R "l_lt") .ult (R "lc") (R "c16")
                   , .andi1 (R "l_go") (R "l_is4") (R "l_lt")
                   ])
                  (R "l_go")
                  [R "ble", R "blc"]
                  (stLoadOLArr (R "lbd") OFF_E_B (R "ble") 40 ++
                   [ .addi64 (R "blc1") (R "blc") (R "c1") ])
                  [R "lbd", R "blc1"]
              , .whileI64 "hap" [(.proj "hlm" 0), R "c0"]
                  [R "he", R "hc"]
                  (stLoadOLArr (R "htg") OFF_E_TAG (R "he") 50 ++
                   [ .cmpi64 (R "h_is3") .eq (R "htg") (R "c3")
                   , .cmpi64 (R "h_lt") .ult (R "hc") (R "c32")
                   , .andi1 (R "h_go") (R "h_is3") (R "h_lt")
                   ])
                  (R "h_go")
                  [R "bhe", R "bhc"]
                  (stLoadOLArr (R "hfn") OFF_E_A (R "bhe") 60 ++
                   [ .addi64 (R "bhc1") (R "bhc") (R "c1") ])
                  [R "hfn", R "bhc1"]
              , .ops
                  (stLoadOLArr (R "ntg") OFF_E_TAG (.proj "hap" 0) 70 ++
                   stLoadOLArr (R "ncid") OFF_E_A (.proj "hap" 0) 80 ++
                   [ .cmpi64 (R "n_tg2") .eq (R "ntg") (R "c2")
                   , .cmpi64 (R "n_ltc") .ult (R "ncid") (R "ccap")
                   , .cmpi64 (R "n_eq") .eq (R "ncid") (R "bcur")
                   , .selectI64 (R "n_nei") (R "n_eq") (R "c0") (R "c1")
                   , .cmpi64 (R "n_ne") .eq (R "n_nei") (R "c1")
                   , .andi1 (R "n_a0") (R "n_tg2") (R "n_ltc")
                   , .andi1 (R "n_ok") (R "n_a0") (R "n_ne")
                   ])
              , .ifI64 (R "r_nu") (R "n_ok")
                  [ .ops [ .callI64 (R "rc1") "tlean_surf_reg_inst_prio" [R "st", R "icid", R "ncid", R "ibi", R "ina", R "inu", R "iprio"] ] ]
                  (R "ncid")
                  []
                  (R "ccap")
              ]
              (R "r_nu")
              []
              (R "ccap")
          , .ops
              [ .addi64 (R "bui1") (R "bui") (R "c1")
              , .cmpi64 (R "n_ok2") .ult (R "next_c") (R "ccap")
              , .selectI64 (R "n_go") (R "n_ok2") (R "c1") (R "c0")
              ]
          ]
          [R "next_c", R "bui1", R "n_go"]
      ]
  }

/-- `@tlean_olean_load_instances(%st, %buf, %base, %hdr_sz, %flen, %root_off) -> i64` (`1` ok) -/
def lowerOleanLoadInstances : MLIRFunc :=
  { name := "tlean_olean_load_instances"
  , params := [(R "st", .ptr), (R "buf", .ptr), (R "base", .i64), (R "hdr_sz", .i64), (R "flen", .i64), (R "root_off", .i64)]
  , retTy := .i64
  , ops := []
  , retVal := R "c1"
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c5") 5
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c24") 24
          , .constI64 (R "c32") 32
          , .constI64 (R "c40") 40
          , .constI64 (R "c64") 64
          , .constI64 (R "nf") 9999999
          , .constI64 (R "ccap") C_CAP
          , .constI64 (R "h_inst_ext") (surfHashBytes [76, 101, 97, 110, 46, 77, 101, 116, 97, 46, 105, 110, 115, 116, 97, 110, 99, 101, 69, 120, 116, 101, 110, 115, 105, 111, 110])
          , .constI64 (R "h_alias_ext") (surfHashBytes [76, 101, 97, 110, 46, 97, 108, 105, 97, 115, 69, 120, 116, 101, 110, 115, 105, 111, 110])
          , .addi64 (R "ent_ro") (R "root_off") (R "c40")
          , .callI64 (R "ent_raw") "tlean_olean_u64" [R "buf", R "ent_ro"]
          , .callI64 (R "ent_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "ent_raw"]
          , .cmpi64 (R "ent_ok") .ugt (R "ent_off") (R "c0")
          ]
      , .ifI64 (R "r_ent") (R "ent_ok")
          [ .ops
              [ .addi64 (R "esz_o") (R "ent_off") (R "c8")
              , .callI64 (R "ent_sz") "tlean_olean_u64" [R "buf", R "esz_o"]
              , .addi64 (R "ent_h") (R "ent_off") (R "c24")
              ]
          , .whileStmts "ew" [R "c0"]
              [R "ei"]
              [ .cmpi64 (R "elt") .ult (R "ei") (R "ent_sz") ]
              (R "elt")
              [R "bei"]
              [ .ops
                  [ .mulI64 (R "ei8") (R "bei") (R "c8")
                  , .addi64 (R "eo") (R "ent_h") (R "ei8")
                  , .callI64 (R "pair_raw") "tlean_olean_u64" [R "buf", R "eo"]
                  , .callI64 (R "pair_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "pair_raw"]
                  , .cmpi64 (R "pok") .ugt (R "pair_off") (R "c0")
                  ]
              , .ifI64 (R "r_pair") (R "pok")
                  [ .ops
                      [ .addi64 (R "nm_o") (R "pair_off") (R "c8")
                      , .callI64 (R "enm_raw") "tlean_olean_u64" [R "buf", R "nm_o"]
                      , .callI64 (R "enm_h") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "enm_raw", R "c0"]
                      , .cmpi64 (R "is_ie") .eq (R "enm_h") (R "h_inst_ext")
                      ]
                  , .ifI64 (R "r_ie") (R "is_ie")
                      [ .ops
                          [ .addi64 (R "arr_o") (R "pair_off") (R "c16")
                          , .callI64 (R "arr_raw") "tlean_olean_u64" [R "buf", R "arr_o"]
                          , .callI64 (R "arr_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "arr_raw"]
                          , .cmpi64 (R "aok") .ugt (R "arr_off") (R "c0")
                          ]
                      , .ifI64 (R "r_arr") (R "aok")
                          [ .ops
                              [ .addi64 (R "asz_o") (R "arr_off") (R "c8")
                              , .callI64 (R "arr_sz") "tlean_olean_u64" [R "buf", R "asz_o"]
                              , .addi64 (R "arr_h") (R "arr_off") (R "c24")
                              ]
                          , .whileStmts "jw" [R "c0"]
                              [R "ej"]
                              [ .cmpi64 (R "jlt") .ult (R "ej") (R "arr_sz") ]
                              (R "jlt")
                              [R "bej"]
                              [ .ops
                                  [ .mulI64 (R "ej8") (R "bej") (R "c8")
                                  , .addi64 (R "jo") (R "arr_h") (R "ej8")
                                  , .callI64 (R "e_raw") "tlean_olean_u64" [R "buf", R "jo"]
                                  , .callI64 (R "e_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "e_raw"]
                                  , .cmpi64 (R "eok") .ugt (R "e_off") (R "c0")
                                  ]
                              , .ifI64 (R "r_e") (R "eok")
                                  [ .ops
                                      [ .addi64 (R "et_o") (R "e_off") (R "c7")
                                      , .gepI8 (R "etp") (R "buf") (R "et_o")
                                      , .loadI8Ptr (R "et8") (R "etp")
                                      , .extui8to64 (R "etag") (R "et8")
                                      , .cmpi64 (R "is_glob") .eq (R "etag") (R "c0")
                                      ]
                                  , .ifI64 (R "r_gl") (R "is_glob")
                                      [ .ops
                                          [ .addi64 (R "in_o") (R "e_off") (R "c8")
                                          , .callI64 (R "in_raw") "tlean_olean_u64" [R "buf", R "in_o"]
                                          , .callI64 (R "in_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "in_raw"]
                                          , .cmpi64 (R "in_ok") .ugt (R "in_off") (R "c0")
                                          ]
                                      , .ifI64 (R "r_in") (R "in_ok")
                                          [ .ops
                                              [ .addi64 (R "pr_o") (R "in_off") (R "c24")
                                              , .callI64 (R "pr_raw") "tlean_olean_u64" [R "buf", R "pr_o"]
                                              , .andi64 (R "pr_tag") (R "pr_raw") (R "c1")
                                              , .cmpi64 (R "pr_is_sm") .eq (R "pr_tag") (R "c1")
                                              , .shrui64 (R "pr_sh") (R "pr_raw") (R "c1")
                                              , .constI64 (R "c1000_pr") 1000
                                              , .selectI64 (R "iprio") (R "pr_is_sm") (R "pr_sh") (R "c1000_pr")
                                              , .addi64 (R "opt_o") (R "in_off") (R "c32")
                                              , .callI64 (R "opt_raw") "tlean_olean_u64" [R "buf", R "opt_o"]
                                              , .callI64 (R "opt_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "opt_raw"]
                                              , .cmpi64 (R "opt_ok") .ugt (R "opt_off") (R "c0")
                                              ]
                                          , .ifI64 (R "r_opt") (R "opt_ok")
                                              [ .ops
                                                  [ .addi64 (R "ot_o") (R "opt_off") (R "c7")
                                                  , .gepI8 (R "otp") (R "buf") (R "ot_o")
                                                  , .loadI8Ptr (R "ot8") (R "otp")
                                                  , .extui8to64 (R "otag") (R "ot8")
                                                  , .cmpi64 (R "is_some") .eq (R "otag") (R "c1")
                                                  ]
                                              , .ifI64 (R "r_sm") (R "is_some")
                                                  [ .ops
                                                      [ .addi64 (R "inm_o") (R "opt_off") (R "c8")
                                                      , .callI64 (R "inm_raw") "tlean_olean_u64" [R "buf", R "inm_o"]
                                                      , .callI64 (R "ih") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "inm_raw", R "c0"]
                                                      , .callI64 (R "isi") "tlean_surf_lookup_sym" [R "st", R "ih"]
                                                      , .cmpi64 (R "isi_ok") .ult (R "isi") (R "nf")
                                                      ]
                                                  , .ifI64 (R "r_isi") (R "isi_ok")
                                                      [ .ops
                                                          (stLoadOLArr (R "icid") OFF_S_SYM_CID (R "isi") 10 ++
                                                           stLoadOLArr (R "inu") OFF_S_SYM_NUNIV (R "isi") 20 ++
                                                           [ .cmpi64 (R "ic_ok") .ult (R "icid") (R "ccap") ])
                                                      , .ifI64 (R "r_ic") (R "ic_ok")
                                                          [ .ops
                                                              (stLoadOLArr (R "ibi") OFF_S_SYM_BINFO (R "icid") 30 ++
                                                               stLoadOLArr (R "ina") OFF_S_SYM_NARGS (R "icid") 40 ++
                                                               stLoadOLArr (R "ity") OFF_C_TY (R "icid") 50)
                                                          , .whileI64 "sfa" [R "ity", R "c0"]
                                                              [R "fe", R "fc"]
                                                              (stLoadOLArr (R "ftg") OFF_E_TAG (R "fe") 60 ++
                                                               [ .cmpi64 (R "f_pi") .eq (R "ftg") (R "c5")
                                                               , .cmpi64 (R "f_lt") .ult (R "fc") (R "c64")
                                                               , .andi1 (R "f_go") (R "f_pi") (R "f_lt")
                                                               ])
                                                              (R "f_go")
                                                              [R "bfe", R "bfc"]
                                                              (stLoadOLArr (R "fbod") OFF_E_B (R "bfe") 70 ++
                                                               [ .addi64 (R "bfc1") (R "bfc") (R "c1") ])
                                                              [R "fbod", R "bfc1"]
                                                          , .whileI64 "sha" [(.proj "sfa" 0), R "c0"]
                                                              [R "ae", R "ac"]
                                                              (stLoadOLArr (R "atg") OFF_E_TAG (R "ae") 80 ++
                                                               [ .cmpi64 (R "a_ap") .eq (R "atg") (R "c3")
                                                               , .cmpi64 (R "a_lt") .ult (R "ac") (R "c64")
                                                               , .andi1 (R "a_go") (R "a_ap") (R "a_lt")
                                                               ])
                                                              (R "a_go")
                                                              [R "bae", R "bac"]
                                                              (stLoadOLArr (R "bfn") OFF_E_A (R "bae") 90 ++
                                                               [ .addi64 (R "bac1") (R "bac") (R "c1") ])
                                                              [R "bfn", R "bac1"]
                                                          , .ops
                                                              (stLoadOLArr (R "htg") OFF_E_TAG (.proj "sha" 0) 100 ++
                                                               stLoadOLArr (R "hcid") OFF_E_A (.proj "sha" 0) 110 ++
                                                               [ .cmpi64 (R "hc_tg") .eq (R "htg") (R "c2")
                                                               , .cmpi64 (R "hc_lt") .ult (R "hcid") (R "ccap")
                                                               , .andi1 (R "reg_ok") (R "hc_tg") (R "hc_lt")
                                                               ])
                                                          , .ifI64 (R "r_rg") (R "reg_ok")
                                                              [ .ops [ .callI64 (R "rg_rc") "tlean_olean_reg_inst_unfold" [R "st", R "icid", R "hcid", R "ibi", R "ina", R "inu", R "iprio"] ] ]
                                                              (R "c1") [] (R "c1")
                                                          ]
                                                          (R "c1") [] (R "c1")
                                                      ]
                                                      (R "c1") [] (R "c1")
                                                  ]
                                                  (R "c1") [] (R "c1")
                                              ]
                                              (R "c1") [] (R "c1")
                                          ]
                                          (R "c1") [] (R "c1")
                                      ]
                                      (R "c1") [] (R "c1")
                                  ]
                                  (R "c1") [] (R "c1")
                              , .ops [ .addi64 (R "bej1") (R "bej") (R "c1") ]
                              ]
                              [R "bej1"]
                          ]
                          (R "c1") [] (R "c1")
                      ]
                      (R "c1")
                      [ .ops [ .cmpi64 (R "is_ae") .eq (R "enm_h") (R "h_alias_ext") ]
                      , .ifI64 (R "r_ae") (R "is_ae")
                          [ .ops
                              [ .addi64 (R "aarr_o") (R "pair_off") (R "c16")
                              , .callI64 (R "aarr_raw") "tlean_olean_u64" [R "buf", R "aarr_o"]
                              , .callI64 (R "aarr_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "aarr_raw"]
                              , .cmpi64 (R "aaok") .ugt (R "aarr_off") (R "c0")
                              ]
                          , .ifI64 (R "r_aarr") (R "aaok")
                              [ .ops
                                  [ .addi64 (R "aasz_o") (R "aarr_off") (R "c8")
                                  , .callI64 (R "aarr_sz") "tlean_olean_u64" [R "buf", R "aasz_o"]
                                  , .addi64 (R "aarr_h") (R "aarr_off") (R "c24")
                                  ]
                              , .whileStmts "ajw" [R "c0"]
                                  [R "aj"]
                                  [ .cmpi64 (R "ajlt") .ult (R "aj") (R "aarr_sz") ]
                                  (R "ajlt")
                                  [R "baj"]
                                  [ .ops
                                      [ .mulI64 (R "baj8") (R "baj") (R "c8")
                                      , .addi64 (R "ajo") (R "aarr_h") (R "baj8")
                                      , .callI64 (R "ae_raw") "tlean_olean_u64" [R "buf", R "ajo"]
                                      , .callI64 (R "ae_off") "tlean_olean_deref" [R "base", R "hdr_sz", R "flen", R "ae_raw"]
                                      , .cmpi64 (R "aeok") .ugt (R "ae_off") (R "c0")
                                      ]
                                  , .ifI64 (R "r_ae_e") (R "aeok")
                                      [ .ops
                                          [ .addi64 (R "aet_o") (R "ae_off") (R "c7")
                                          , .gepI8 (R "aetp") (R "buf") (R "aet_o")
                                          , .loadI8Ptr (R "aet8") (R "aetp")
                                          , .extui8to64 (R "aetag") (R "aet8")
                                          , .cmpi64 (R "is_apair") .eq (R "aetag") (R "c0")
                                          ]
                                      , .ifI64 (R "r_apair") (R "is_apair")
                                          [ .ops
                                              [ .addi64 (R "al_o") (R "ae_off") (R "c8")
                                              , .callI64 (R "al_raw") "tlean_olean_u64" [R "buf", R "al_o"]
                                              , .addi64 (R "tg_o") (R "ae_off") (R "c16")
                                              , .callI64 (R "tg_raw") "tlean_olean_u64" [R "buf", R "tg_o"]
                                              , .callI64 (R "al_h") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "al_raw", R "c0"]
                                              , .callI64 (R "tg_h") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", R "flen", R "tg_raw", R "c0"]
                                              , .callI64 (R "tgsi") "tlean_surf_lookup_sym" [R "st", R "tg_h"]
                                              , .callI64 (R "alsi") "tlean_surf_lookup_sym" [R "st", R "al_h"]
                                              , .cmpi64 (R "tg_ok") .ult (R "tgsi") (R "nf")
                                              , .cmpi64 (R "al_new") .eq (R "alsi") (R "nf")
                                              , .andi1 (R "do_al") (R "tg_ok") (R "al_new")
                                              ]
                                          , .ifI64 (R "r_doal") (R "do_al")
                                              [ .ops
                                                  (stLoadOLArr (R "tgcid") OFF_S_SYM_CID (R "tgsi") 120 ++
                                                   stLoadOLArr (R "tgnu") OFF_S_SYM_NUNIV (R "tgsi") 130 ++
                                                   [ .callI64 (R "al_reg") "tlean_surf_reg_sym" [R "st", R "al_h", R "tgcid", R "tgnu"] ])
                                              ]
                                              (R "c1") [] (R "c1")
                                          ]
                                          (R "c1") [] (R "c1")
                                      ]
                                      (R "c1") [] (R "c1")
                                  , .ops [ .addi64 (R "baj1") (R "baj") (R "c1") ]
                                  ]
                                  [R "baj1"]
                              ]
                              (R "c1") [] (R "c1")
                          ]
                          (R "c1") [] (R "c1")
                      ]
                      (R "r_ae")
                  ]
                  (R "c1") [] (R "c1")
              , .ops [ .addi64 (R "bei1") (R "bei") (R "c1") ]
              ]
              [R "bei1"]
          ]
          (R "c1") [] (R "c1")
      ]
  }

def oleanLowerFuncs : List MLIRFunc :=
  [ lowerOleanU64
  , lowerOleanU32
  , lowerOleanDeref
  , lowerOleanHashName
  , lowerOleanInternCid
  , lowerOleanDecodeLevel
  , lowerOleanDecodeLevelList
  , lowerOleanDecodeNameList
  , lowerOleanListLen
  , lowerOleanStringLiteral, lowerOleanDecodeExpr
  , lowerOleanExtractBinfo
  , lowerOleanLoadConst
  , lowerOleanNameToPath
  , lowerOleanTryLoadImport
  , lowerOleanValidateBuf
  , lowerOleanRegInstUnfold
  , lowerOleanLoadInstances
  , lowerOleanLoadBufIntoSurf
  , lowerOleanFileSize
  , lowerCheckOleanFile
  , lowerOleanLoadIntoSurf
  , lowerOleanWriteU64
  , lowerInspectOleanFile
  , lowerVerifyOleanKernelFile
  ]

end Titanium.Codegen
