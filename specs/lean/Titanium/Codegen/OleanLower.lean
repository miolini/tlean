import Titanium.Codegen.SurfaceLower

namespace Titanium.Codegen

private def R (s : String) : Reg := Reg.named s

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
          , .constI64 (R "c7") 7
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
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c32") 32
          , .constI64 (R "c46") 46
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
                      []
                      (R "c5381")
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
          , .constI64 (R "cap") 8388608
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
              [ .callExtern (R "buf") "calloc" [R "cap", R "c1"] [.i64, .i64] .ptr
              , .ptrEq (R "bnull") (R "buf") (R "np")
              ]
          , .ifI64 (R "r_b") (R "bnull")
              [ .ops [ .callExtern (R "cl0") "fclose" [R "fp"] [.ptr] .i32 ] ]
              (R "c2")
              [ .whileStmts "ord" [R "c0", R "c0"]
                  [R "len", R "eof"]
                  [ .cmpi64 (R "lt_b") .ult (R "len") (R "cap")
                  , .cmpi64 (R "e0") .eq (R "eof") (R "c0")
                  , .andi1 (R "go") (R "lt_b") (R "e0")
                  ]
                  (R "go")
                  [R "blen", R "beof"]
                  [ .ops
                      [ .callExtern (R "gf") "fgetc" [R "fp"] [.ptr] .i32
                      , .extsi32to64 (R "gf64") (R "gf")
                      , .cmpi64 (R "is_eof") .slt (R "gf64") (R "c0")
                      , .trunci64to8 (R "ch8") (R "gf64")
                      , .selectI64 (R "widx") (R "is_eof") (R "c0") (R "blen")
                      , .gepI8 (R "wp") (R "buf") (R "widx")
                      ]
                  , .ifI64 (R "wd") (R "is_eof")
                      [] (R "c0") [ .ops [ .storeI8Ptr (R "ch8") (R "wp") ] ] (R "c0")
                  , .ops
                      [ .addi64 (R "blen1") (R "blen") (R "c1")
                      , .selectI64 (R "nlen") (R "is_eof") (R "blen") (R "blen1")
                      , .selectI64 (R "neof") (R "is_eof") (R "c1") (R "c0")
                      ]
                  ]
                  [R "nlen", R "neof"]
              , .ops
                  [ .callExtern (R "fe") "ferror" [R "fp"] [.ptr] .i32
                  , .cmpi32 (R "fe_ok") .eq (R "fe") (R "rc0")
                  , .callExtern (R "cl") "fclose" [R "fp"] [.ptr] .i32
                  ]
              , .ifI64 (R "r_fe") (R "fe_ok")
                  [ .ops [ .callI64 (R "vrc") "tlean_olean_validate_buf" [R "buf", (.proj "ord" 0)] ] ]
                  (R "vrc")
                  []
                  (R "c2")
              , .ops [ .callVoidExtern "free" [R "buf"] [.ptr] ]
              ]
              (R "r_fe")
          ]
          (R "r_b")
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
          , .constI64 (R "c2") 2
          , .constI64 (R "c8") 8
          , .constI64 (R "c16") 16
          , .constI64 (R "c24") 24
          , .constI64 (R "c80") 80
          , .constI64 (R "c88") 88
          , .constI64 (R "c96") 96
          , .constI64 (R "cap") 8388608
          , .addrOf (R "p_rb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "p_rb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "is_null") (R "fp") (R "np")
          ]
      , .ifI64 (R "out_ok") (R "is_null")
          []
          (R "c0")
          [ .ops
              [ .callExtern (R "buf") "calloc" [R "cap", R "c1"] [.i64, .i64] .ptr
              , .ptrEq (R "bnull") (R "buf") (R "np")
              ]
          , .ifI64 (R "r_b") (R "bnull")
              [ .ops [ .callExtern (R "cl0") "fclose" [R "fp"] [.ptr] .i32 ] ]
              (R "c0")
              [ .whileStmts "lrd" [R "c0", R "c0"]
                  [R "len", R "eof"]
                  [ .cmpi64 (R "lt_b") .ult (R "len") (R "cap")
                  , .cmpi64 (R "e0") .eq (R "eof") (R "c0")
                  , .andi1 (R "go") (R "lt_b") (R "e0")
                  ]
                  (R "go")
                  [R "blen", R "beof"]
                  [ .ops
                      [ .callExtern (R "gf") "fgetc" [R "fp"] [.ptr] .i32
                      , .extsi32to64 (R "gf64") (R "gf")
                      , .cmpi64 (R "is_eof") .slt (R "gf64") (R "c0")
                      , .trunci64to8 (R "ch8") (R "gf64")
                      , .selectI64 (R "widx") (R "is_eof") (R "c0") (R "blen")
                      , .gepI8 (R "wp") (R "buf") (R "widx")
                      ]
                  , .ifI64 (R "wd") (R "is_eof")
                      [] (R "c0") [ .ops [ .storeI8Ptr (R "ch8") (R "wp") ] ] (R "c0")
                  , .ops
                      [ .addi64 (R "blen1") (R "blen") (R "c1")
                      , .selectI64 (R "nlen") (R "is_eof") (R "blen") (R "blen1")
                      , .selectI64 (R "neof") (R "is_eof") (R "c1") (R "c0")
                      ]
                  ]
                  [R "nlen", R "neof"]
              , .ops
                  [ .callExtern (R "cl") "fclose" [R "fp"] [.ptr] .i32
                  , .callI64 (R "vrc") "tlean_olean_validate_buf" [R "buf", (.proj "lrd" 0)]
                  , .cmpi64 (R "vok") .eq (R "vrc") (R "c0")
                  ]
              , .ifI64 (R "r_v") (R "vok")
                  [ .ops
                      [ .constI64 (R "c5") 5
                      , .gepI8 (R "p5") (R "buf") (R "c5")
                      , .loadI8Ptr (R "u5") (R "p5")
                      , .extui8to64 (R "ver") (R "u5")
                      , .cmpi64 (R "v1") .eq (R "ver") (R "c1")
                      , .cmpi64 (R "v2") .eq (R "ver") (R "c2")
                      , .ori1 (R "v12") (R "v1") (R "v2")
                      , .selectI64 (R "hdr_sz") (R "v12") (R "c88") (R "c96")
                      , .callI64 (R "base") "tlean_olean_u64" [R "buf", R "c80"]
                      , .callI64 (R "root_raw") "tlean_olean_u64" [R "buf", R "hdr_sz"]
                      , .callI64 (R "root_off") "tlean_olean_deref" [R "base", R "hdr_sz", (.proj "lrd" 0), R "root_raw"]
                      , .addi64 (R "f1_o") (R "root_off") (R "c16")
                      , .callI64 (R "cn_raw") "tlean_olean_u64" [R "buf", R "f1_o"]
                      , .callI64 (R "cn_off") "tlean_olean_deref" [R "base", R "hdr_sz", (.proj "lrd" 0), R "cn_raw"]
                      , .addi64 (R "cn_szo") (R "cn_off") (R "c8")
                      , .callI64 (R "cn_sz") "tlean_olean_u64" [R "buf", R "cn_szo"]
                      , .addi64 (R "cn_h") (R "cn_off") (R "c24")
                      , .constI64 (R "cnext_off") S_NEXT_CID
                      , .gepI64 (R "cnp") (R "st") (R "cnext_off")
                      , .loadI64Ptr (R "cid0") (R "cnp")
                      , .constI64 (R "ccap") C_CAP
                      ]
                  , .whileI64 "regw" [R "c0", R "cid0"]
                      [R "i", R "cid"]
                      [ .cmpi64 (R "ilt") .ult (R "i") (R "cn_sz")
                      , .cmpi64 (R "clt") .ult (R "cid") (R "ccap")
                      , .andi1 (R "go") (R "ilt") (R "clt")
                      ]
                      (R "go")
                      [R "bi", R "bcid"]
                      [ .mulI64 (R "i8") (R "bi") (R "c8")
                      , .addi64 (R "eo") (R "cn_h") (R "i8")
                      , .callI64 (R "nm_raw") "tlean_olean_u64" [R "buf", R "eo"]
                      , .callI64 (R "nm_h") "tlean_olean_hash_name" [R "buf", R "base", R "hdr_sz", (.proj "lrd" 0), R "nm_raw", R "c0"]
                      , .callI64 (R "rs") "tlean_surf_reg_sym" [R "st", R "nm_h", R "bcid", R "c0"]
                      , .addi64 (R "bcid1") (R "bcid") (R "c1")
                      , .addi64 (R "bi1") (R "bi") (R "c1")
                      ]
                      [R "bi1", R "bcid1"]
                  , .ops [ .storeI64Ptr (.proj "regw" 1) (R "cnp") ]
                  ]
                  (R "c1")
                  []
                  (R "c0")
              , .ops [ .callVoidExtern "free" [R "buf"] [.ptr] ]
              ]
              (R "r_v")
          ]
          (R "r_b")
      ]
  }

def oleanLowerFuncs : List MLIRFunc :=
  [ lowerOleanU64
  , lowerOleanU32
  , lowerOleanDeref
  , lowerOleanHashName
  , lowerOleanValidateBuf
  , lowerCheckOleanFile
  , lowerOleanLoadIntoSurf
  ]

end Titanium.Codegen
