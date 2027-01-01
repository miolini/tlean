import Titanium.Codegen.SelfHostParseLower

namespace Titanium.Codegen

private abbrev R := Reg.named

-- The evaluator reserves 3072 MiB of i64 slots via calloc.
def EBUF_WORDS : Nat := 402653184

-- Eval header slots in ebuf[0..15]
def EH_AST_CNT : Nat := 0
def EH_VAL_CNT : Nat := 1
def EH_ENV_CNT : Nat := 2
def EH_ERR : Nat := 3
def EH_POS : Nat := 4
def EH_TEND : Nat := 5
def EH_RES_VAL : Nat := 6
def EH_SSTR_DP : Nat := 7
def EH_MIN_COL : Nat := 8

-- Sub-arenas in ebuf
def E_AST_OFF : Nat := 100
def E_AST_CAP : Nat := 6000000
def E_VAL_OFF : Nat := 24200000
def E_VAL_CAP : Nat := 70000000
def E_ENV_OFF : Nat := E_VAL_OFF + E_VAL_CAP * 3 + 200000
def E_ENV_CAP : Nat := 55000000

-- AST node kinds
def EA_NAT : Nat := 1
def EA_BOOL : Nat := 2
def EA_STR : Nat := 3
def EA_SSTR : Nat := 4
def EA_VAR : Nat := 5
def EA_LIST : Nat := 7
def EA_PAIR : Nat := 8
def EA_REC : Nat := 9
def EA_PROJ : Nat := 10
def EA_BIN : Nat := 11
def EA_IF : Nat := 12
def EA_LET : Nat := 13
def EA_FUN : Nat := 14
def EA_APP : Nat := 15
def EA_MATCH : Nat := 16
def EA_UNIT : Nat := 17
def EA_UNOT : Nat := 18
def EA_LCONS : Nat := 19
def EA_ARM : Nat := 20
def EA_PAT_VAR : Nat := 21
def EA_PAT_WILD : Nat := 22
def EA_PAT_CTOR : Nat := 23
def EA_PAT_PAIR : Nat := 24
def EA_PAT_NIL : Nat := 25
def EA_PAT_CONS : Nat := 26
def EA_PAT_NAT : Nat := 27
def EA_PAT_BOOL : Nat := 28
def EA_DOT_CALL : Nat := 29

-- Value kinds
def EV_NAT : Nat := 1
def EV_BOOL : Nat := 2
def EV_STR : Nat := 3
def EV_PAIR : Nat := 4
def EV_NIL : Nat := 5
def EV_CONS : Nat := 6
def EV_CTOR : Nat := 7
def EV_REC : Nat := 8
def EV_CLOSURE : Nat := 9
def EV_BUILTIN : Nat := 10
def EV_UNIT : Nat := 11
def EV_CTOR_FN : Nat := 12

-- Builtin IDs
def EB_LIST_RANGE : Nat := 1
def EB_LIST_REPLICATE : Nat := 2
def EB_LIST_ZIP : Nat := 3
def EB_LIST_MAP : Nat := 4
def EB_LIST_FOLDL : Nat := 5
def EB_LIST_LENGTH : Nat := 6
def EB_LIST_ISEMPTY : Nat := 7
def EB_STR_INTERCALATE : Nat := 8
def EB_SHA256_HEX : Nat := 9
def EB_PROD_FST : Nat := 10
def EB_PROD_SND : Nat := 11
def EB_NAT_SUCC : Nat := 12
def EB_TO_STRING : Nat := 13
def EB_SOME : Nat := 14

private def eLoadH (dst : Reg) (off tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) off
  , .gepI64 (Reg.tmp (tid + 1)) (R "ebuf") (Reg.tmp tid)
  , .loadI64Ptr dst (Reg.tmp (tid + 1))
  ]

private def eStoreH (off : Nat) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) off
  , .gepI64 (Reg.tmp (tid + 1)) (R "ebuf") (Reg.tmp tid)
  , .storeI64Ptr val (Reg.tmp (tid + 1))
  ]

private def eLoadField (dst : Reg) (baseOff stride : Nat) (idx : Reg) (fieldOff tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) stride
  , .mulI64 (Reg.tmp (tid + 1)) idx (Reg.tmp tid)
  , .constI64 (Reg.tmp (tid + 2)) (baseOff + fieldOff)
  , .addi64 (Reg.tmp (tid + 3)) (Reg.tmp (tid + 1)) (Reg.tmp (tid + 2))
  , .gepI64 (Reg.tmp (tid + 4)) (R "ebuf") (Reg.tmp (tid + 3))
  , .loadI64Ptr dst (Reg.tmp (tid + 4))
  ]

private def eStoreField (baseOff stride : Nat) (idx : Reg) (fieldOff _val : Nat) (vReg : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) stride
  , .mulI64 (Reg.tmp (tid + 1)) idx (Reg.tmp tid)
  , .constI64 (Reg.tmp (tid + 2)) (baseOff + fieldOff)
  , .addi64 (Reg.tmp (tid + 3)) (Reg.tmp (tid + 1)) (Reg.tmp (tid + 2))
  , .gepI64 (Reg.tmp (tid + 4)) (R "ebuf") (Reg.tmp (tid + 3))
  , .storeI64Ptr vReg (Reg.tmp (tid + 4))
  ]

private def shLoadHA (dst : Reg) (off tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) off
  , .gepI64 (Reg.tmp (tid + 1)) (R "heap") (Reg.tmp tid)
  , .loadI64Ptr dst (Reg.tmp (tid + 1))
  ]

private def shStoreHA (off : Nat) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) off
  , .gepI64 (Reg.tmp (tid + 1)) (R "heap") (Reg.tmp tid)
  , .storeI64Ptr val (Reg.tmp (tid + 1))
  ]

private def shLoadArrE (dst : Reg) (baseOff : Nat) (idx : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) baseOff
  , .addi64 (Reg.tmp (tid + 1)) (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 2)) (R "heap") (Reg.tmp (tid + 1))
  , .loadI64Ptr dst (Reg.tmp (tid + 2))
  ]

private def shStoreArrE (baseOff : Nat) (idx val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) baseOff
  , .addi64 (Reg.tmp (tid + 1)) (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 2)) (R "heap") (Reg.tmp (tid + 1))
  , .storeI64Ptr val (Reg.tmp (tid + 2))
  ]

private def shLoadByteE (dst buf idx : Reg) (tid : Nat) : List MLIROp :=
  [ .gepI8 (Reg.tmp tid) buf idx
  , .loadI8Ptr (Reg.tmp (tid + 1)) (Reg.tmp tid)
  , .extui8to64 dst (Reg.tmp (tid + 1))
  ]

private def shStoreByteE (val buf idx : Reg) (tid : Nat) : List MLIROp :=
  [ .trunci64to8 (Reg.tmp tid) val
  , .gepI8 (Reg.tmp (tid + 1)) buf idx
  , .storeI8Ptr (Reg.tmp tid) (Reg.tmp (tid + 1))
  ]

/-- `@tlean_sh_mk_ast(%ebuf, %kind, %a, %b, %c) -> i64` -/
def lowerShMkAst : MLIRFunc :=
  { name := "tlean_sh_mk_ast"
    params := [(R "ebuf", .ptr), (R "kind", .i64), (R "a", .i64), (R "b", .i64), (R "c", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_id"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "cap") E_AST_CAP
           ] ++
           eLoadH (R "cnt") EH_AST_CNT 10 ++
           [ .cmpi64 (R "ok") .ult (R "cnt") (R "cap") ])
      , .ifI64 (R "out_id") (R "ok")
          [ .ops
              (eStoreField E_AST_OFF 4 (R "cnt") 0 0 (R "kind") 20 ++
               eStoreField E_AST_OFF 4 (R "cnt") 1 0 (R "a") 30 ++
               eStoreField E_AST_OFF 4 (R "cnt") 2 0 (R "b") 40 ++
               eStoreField E_AST_OFF 4 (R "cnt") 3 0 (R "c") 50 ++
               [ .addi64 (R "cnt1") (R "cnt") (R "c1") ] ++
               eStoreH EH_AST_CNT (R "cnt1") 60)
          ]
          (R "cnt")
          [ .ops (eStoreH EH_ERR (R "c1") 70) ]
          (R "c0")
      ]
  }

/-- `@tlean_sh_mk_val(%ebuf, %kind, %a, %b) -> i64` -/
def lowerShMkVal : MLIRFunc :=
  { name := "tlean_sh_mk_val"
    params := [(R "ebuf", .ptr), (R "kind", .i64), (R "a", .i64), (R "b", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_id"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "cap") E_VAL_CAP
           ] ++
           eLoadH (R "cnt") EH_VAL_CNT 10 ++
           [ .cmpi64 (R "ok") .ult (R "cnt") (R "cap") ])
      , .ifI64 (R "out_id") (R "ok")
          [ .ops
              (eStoreField E_VAL_OFF 3 (R "cnt") 0 0 (R "kind") 20 ++
               eStoreField E_VAL_OFF 3 (R "cnt") 1 0 (R "a") 30 ++
               eStoreField E_VAL_OFF 3 (R "cnt") 2 0 (R "b") 40 ++
               [ .addi64 (R "cnt1") (R "cnt") (R "c1") ] ++
               eStoreH EH_VAL_CNT (R "cnt1") 50)
          ]
          (R "cnt")
          [ .ops (eStoreH EH_ERR (R "c1") 60) ]
          (R "c0")
      ]
  }

/-- `@tlean_sh_env_bind(%ebuf, %env, %hash, %val) -> i64` -/
def lowerShEnvBind : MLIRFunc :=
  { name := "tlean_sh_env_bind"
    params := [(R "ebuf", .ptr), (R "env", .i64), (R "hash", .i64), (R "val", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_id"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "cap") E_ENV_CAP
           ] ++
           eLoadH (R "cnt") EH_ENV_CNT 10 ++
           [ .cmpi64 (R "ok") .ult (R "cnt") (R "cap") ])
      , .ifI64 (R "out_id") (R "ok")
          [ .ops
              (eStoreField E_ENV_OFF 3 (R "cnt") 0 0 (R "hash") 20 ++
               eStoreField E_ENV_OFF 3 (R "cnt") 1 0 (R "val") 30 ++
               eStoreField E_ENV_OFF 3 (R "cnt") 2 0 (R "env") 40 ++
               [ .addi64 (R "cnt1") (R "cnt") (R "c1") ] ++
               eStoreH EH_ENV_CNT (R "cnt1") 50)
          ]
          (R "cnt")
          [ .ops (eStoreH EH_ERR (R "c1") 60) ]
          (R "env")
      ]
  }

/-- `@tlean_sh_env_lookup(%ebuf, %env, %hash) -> i64` (`0` if missing) -/
def lowerShEnvLookup : MLIRFunc :=
  { name := "tlean_sh_env_lookup"
    params := [(R "ebuf", .ptr), (R "env", .i64), (R "hash", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops [ .constI64 (R "c0") 0 ]
      , .whileStmts "el" [R "env", R "c0"]
          [R "cur", R "found"]
          [ .cmpi64 (R "nz") .ugt (R "cur") (R "c0")
          , .cmpi64 (R "f0") .eq (R "found") (R "c0")
          , .andi1 (R "go") (R "nz") (R "f0")
          ]
          (R "go")
          [R "bcur", R "bfound"]
          [ .ops
              (eLoadField (R "eh") E_ENV_OFF 3 (R "bcur") 0 10 ++
               eLoadField (R "ev") E_ENV_OFF 3 (R "bcur") 1 20 ++
               eLoadField (R "enxt") E_ENV_OFF 3 (R "bcur") 2 30 ++
               [ .cmpi64 (R "hit") .eq (R "eh") (R "hash")
               , .selectI64 (R "nfound") (R "hit") (R "ev") (R "c0")
               , .selectI64 (R "ncur") (R "hit") (R "c0") (R "enxt")
               ])
          ]
          [R "ncur", R "nfound"]
      , .ops [ .addi64 (R "res") (.proj "el" 1) (R "c0") ]
      ]
  }

/-- `@tlean_sh_bind_pat(%ebuf, %pat, %val, %env) -> i64` -/
def lowerShBindPat : MLIRFunc :=
  { name := "tlean_sh_bind_pat"
    params := [(R "ebuf", .ptr), (R "pat", .i64), (R "val", .i64), (R "env", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_env"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "k_pvar") EA_PAT_VAR
           , .constI64 (R "k_var") EA_VAR
           , .constI64 (R "k_ppair") EA_PAT_PAIR
           , .constI64 (R "k_vp") EV_PAIR
           , .cmpi64 (R "p_nz") .ugt (R "pat") (R "c0")
           ])
      , .ifI64 (R "out_env") (R "p_nz")
          [ .ops
              (eLoadField (R "pk") E_AST_OFF 4 (R "pat") 0 10 ++
               eLoadField (R "pa") E_AST_OFF 4 (R "pat") 1 20 ++
               eLoadField (R "pb") E_AST_OFF 4 (R "pat") 2 30 ++
               [ .cmpi64 (R "is_pv") .eq (R "pk") (R "k_pvar")
               , .cmpi64 (R "is_v") .eq (R "pk") (R "k_var")
               , .ori1 (R "is_var") (R "is_pv") (R "is_v")
               , .cmpi64 (R "is_pp") .eq (R "pk") (R "k_ppair")
               ])
          , .ifI64 (R "res_e") (R "is_var")
              [ .ops [ .callI64 (R "be") "tlean_sh_env_bind" [R "ebuf", R "env", R "pa", R "val"] ] ]
              (R "be")
              [ .ifI64 (R "pp_e") (R "is_pp")
                  [ .ops
                      (eLoadField (R "vk") E_VAL_OFF 3 (R "val") 0 40 ++
                       eLoadField (R "va") E_VAL_OFF 3 (R "val") 1 50 ++
                       eLoadField (R "vb") E_VAL_OFF 3 (R "val") 2 60 ++
                       [ .cmpi64 (R "is_vp") .eq (R "vk") (R "k_vp") ])
                  , .ifI64 (R "pp_ok") (R "is_vp")
                      [ .ops
                          [ .callI64 (R "e1") "tlean_sh_bind_pat" [R "ebuf", R "pa", R "va", R "env"]
                          , .callI64 (R "e2") "tlean_sh_bind_pat" [R "ebuf", R "pb", R "vb", R "e1"]
                          ]
                      ]
                      (R "e2")
                      []
                      (R "env")
                  ]
                  (R "pp_ok")
                  []
                  (R "env")
              ]
              (R "pp_e")
          ]
          (R "res_e")
          []
          (R "env")
      ]
  }

/-- `@tlean_sh_str_concat(%heap, %sbuf, %ebuf, %v1, %v2) -> i64` -/
def lowerShStrConcat : MLIRFunc :=
  { name := "tlean_sh_str_concat"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr), (R "v1", .i64), (R "v2", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_v"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "k_str") EV_STR
           ] ++
           eLoadField (R "o1") E_VAL_OFF 3 (R "v1") 1 10 ++
           eLoadField (R "l1") E_VAL_OFF 3 (R "v1") 2 20 ++
           eLoadField (R "o2") E_VAL_OFF 3 (R "v2") 1 30 ++
           eLoadField (R "l2") E_VAL_OFF 3 (R "v2") 2 40 ++
           shLoadHA (R "dst0") SH_H_SBUF_LEN 50 ++
           [ .addi64 (R "tlen") (R "l1") (R "l2") ])
      , .whileStmts "cp1" [R "c0", R "dst0"]
          [R "i1", R "d1"]
          [ .cmpi64 (R "g1") .ult (R "i1") (R "l1") ]
          (R "g1")
          [R "bi1", R "bd1"]
          [ .ops
              ([ .addi64 (R "sp1") (R "o1") (R "bi1") ] ++
               shLoadByteE (R "b1") (R "sbuf") (R "sp1") 60 ++
               shStoreByteE (R "b1") (R "sbuf") (R "bd1") 64 ++
               [ .addi64 (R "ni1") (R "bi1") (R "c1")
               , .addi64 (R "nd1") (R "bd1") (R "c1")
               ])
          ]
          [R "ni1", R "nd1"]
      , .whileStmts "cp2" [R "c0", (.proj "cp1" 1)]
          [R "i2", R "d2"]
          [ .cmpi64 (R "g2") .ult (R "i2") (R "l2") ]
          (R "g2")
          [R "bi2", R "bd2"]
          [ .ops
              ([ .addi64 (R "sp2") (R "o2") (R "bi2") ] ++
               shLoadByteE (R "b2") (R "sbuf") (R "sp2") 70 ++
               shStoreByteE (R "b2") (R "sbuf") (R "bd2") 74 ++
               [ .addi64 (R "ni2") (R "bi2") (R "c1")
               , .addi64 (R "nd2") (R "bd2") (R "c1")
               ])
          ]
          [R "ni2", R "nd2"]
      , .ops
          (shStoreByteE (R "c0") (R "sbuf") (.proj "cp2" 1) 80 ++
           [ .addi64 (R "dst_fin") (.proj "cp2" 1) (R "c1") ] ++
           shStoreHA SH_H_SBUF_LEN (R "dst_fin") 90 ++
           [ .callI64 (R "out_v") "tlean_sh_mk_val" [R "ebuf", R "k_str", R "dst0", R "tlen"] ])
      ]
  }

/-- `@tlean_sh_nat_to_str(%heap, %sbuf, %ebuf, %n) -> i64` -/
def lowerShNatToStr : MLIRFunc :=
  { name := "tlean_sh_nat_to_str"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr), (R "n", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_v"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c10") 10
           , .constI64 (R "c48") 48
           , .constI64 (R "k_str") EV_STR
           ] ++
           shLoadHA (R "dst0") SH_H_SBUF_LEN 10 ++
           [ .cmpi64 (R "is_z") .eq (R "n") (R "c0") ])
      , .ifI64 (R "out_v") (R "is_z")
          [ .ops
              (shStoreByteE (R "c48") (R "sbuf") (R "dst0") 20 ++
               [ .addi64 (R "p1") (R "dst0") (R "c1")
               , .addi64 (R "p2") (R "dst0") (R "c1")
               ] ++
               shStoreByteE (R "c0") (R "sbuf") (R "p1") 24 ++
               [ .addi64 (R "p3") (R "p1") (R "c1") ] ++
               shStoreHA SH_H_SBUF_LEN (R "p3") 30 ++
               [ .callI64 (R "zv") "tlean_sh_mk_val" [R "ebuf", R "k_str", R "dst0", R "c1"] ])
          ]
          (R "zv")
          [ .whileStmts "dg" [R "n", R "dst0"]
              [R "vn", R "dp"]
              [ .cmpi64 (R "gz") .ugt (R "vn") (R "c0") ]
              (R "gz")
              [R "bvn", R "bdp"]
              [ .ops
                  ([ .remui64 (R "rem") (R "bvn") (R "c10")
                   , .divui64 (R "q") (R "bvn") (R "c10")
                   , .addi64 (R "ch") (R "rem") (R "c48")
                   ] ++
                   shStoreByteE (R "ch") (R "sbuf") (R "bdp") 40 ++
                   [ .addi64 (R "ndp") (R "bdp") (R "c1") ])
              ]
              [R "q", R "ndp"]
          , .ops
              [ .subi64 (R "dlen") (.proj "dg" 1) (R "dst0")
              , .subi64 (R "last") (.proj "dg" 1) (R "c1")
              ]
          -- Reverse digits in place [dst0 .. last]
          , .whileStmts "rv" [R "dst0", R "last"]
              [R "lo", R "hi"]
              [ .cmpi64 (R "rgo") .ult (R "lo") (R "hi") ]
              (R "rgo")
              [R "blo", R "bhi"]
              [ .ops
                  (shLoadByteE (R "bl") (R "sbuf") (R "blo") 50 ++
                   shLoadByteE (R "bh") (R "sbuf") (R "bhi") 54 ++
                   shStoreByteE (R "bh") (R "sbuf") (R "blo") 58 ++
                   shStoreByteE (R "bl") (R "sbuf") (R "bhi") 62 ++
                   [ .addi64 (R "nlo") (R "blo") (R "c1")
                   , .subi64 (R "nhi") (R "bhi") (R "c1")
                   ])
              ]
              [R "nlo", R "nhi"]
          , .ops
              (shStoreByteE (R "c0") (R "sbuf") (.proj "dg" 1) 70 ++
               [ .addi64 (R "dst_fin") (.proj "dg" 1) (R "c1") ] ++
               shStoreHA SH_H_SBUF_LEN (R "dst_fin") 80 ++
               [ .callI64 (R "nv") "tlean_sh_mk_val" [R "ebuf", R "k_str", R "dst0", R "dlen"] ])
          ]
          (R "nv")
      ]
  }

/-- `@tlean_sh_list_reverse(%ebuf, %xs) -> i64` -/
def lowerShListReverse : MLIRFunc :=
  { name := "tlean_sh_list_reverse"
    params := [(R "ebuf", .ptr), (R "xs", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "k_nil") EV_NIL
          , .constI64 (R "k_cons") EV_CONS
          , .callI64 (R "acc0") "tlean_sh_mk_val" [R "ebuf", R "k_nil", R "c0", R "c0"]
          ]
      , .whileStmts "lr" [R "xs", R "acc0"]
          [R "cur", R "acc"]
          [ .cmpi64 (R "nz") .ugt (R "cur") (R "c0") ]
          (R "nz")
          [R "bcur", R "bacc"]
          [ .ops
              (eLoadField (R "ck") E_VAL_OFF 3 (R "bcur") 0 10 ++
               eLoadField (R "hd") E_VAL_OFF 3 (R "bcur") 1 20 ++
               eLoadField (R "tl") E_VAL_OFF 3 (R "bcur") 2 30 ++
               [ .cmpi64 (R "is_c") .eq (R "ck") (R "k_cons") ])
          , .ifI64 (R "nacc") (R "is_c")
              [ .ops [ .callI64 (R "c1v") "tlean_sh_mk_val" [R "ebuf", R "k_cons", R "hd", R "bacc"] ] ]
              (R "c1v")
              []
              (R "bacc")
          , .ops [ .selectI64 (R "ncur") (R "is_c") (R "tl") (R "c0") ]
          ]
          [R "ncur", R "nacc"]
      , .ops [ .addi64 (R "res") (.proj "lr" 1) (R "c0") ]
      ]
  }

/-- `@tlean_sh_list_append(%ebuf, %xs, %ys) -> i64` -/
def lowerShListAppend : MLIRFunc :=
  { name := "tlean_sh_list_append"
    params := [(R "ebuf", .ptr), (R "xs", .i64), (R "ys", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "k_cons") EV_CONS
          , .callI64 (R "rxs") "tlean_sh_list_reverse" [R "ebuf", R "xs"]
          ]
      , .whileStmts "la" [R "rxs", R "ys"]
          [R "cur", R "acc"]
          [ .cmpi64 (R "nz") .ugt (R "cur") (R "c0") ]
          (R "nz")
          [R "bcur", R "bacc"]
          [ .ops
              (eLoadField (R "ck") E_VAL_OFF 3 (R "bcur") 0 10 ++
               eLoadField (R "hd") E_VAL_OFF 3 (R "bcur") 1 20 ++
               eLoadField (R "tl") E_VAL_OFF 3 (R "bcur") 2 30 ++
               [ .cmpi64 (R "is_c") .eq (R "ck") (R "k_cons") ])
          , .ifI64 (R "nacc") (R "is_c")
              [ .ops [ .callI64 (R "nv") "tlean_sh_mk_val" [R "ebuf", R "k_cons", R "hd", R "bacc"] ] ]
              (R "nv")
              []
              (R "bacc")
          , .ops [ .selectI64 (R "ncur") (R "is_c") (R "tl") (R "c0") ]
          ]
          [R "ncur", R "nacc"]
      , .ops [ .addi64 (R "res") (.proj "la" 1) (R "c0") ]
      ]
  }

/-- `@tlean_sh_val_eq(%sbuf, %ebuf, %v1, %v2) -> i64` (`1` equal, `0` not equal) -/
def lowerShValEq : MLIRFunc :=
  { name := "tlean_sh_val_eq"
    params := [(R "sbuf", .ptr), (R "ebuf", .ptr), (R "v1", .i64), (R "v2", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_eq"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "k_nat") EV_NAT
           , .constI64 (R "k_bool") EV_BOOL
           , .constI64 (R "k_str") EV_STR
           , .constI64 (R "k_pair") EV_PAIR
           , .constI64 (R "k_nil") EV_NIL
           , .constI64 (R "k_cons") EV_CONS
           , .constI64 (R "k_ctor") EV_CTOR
           , .constI64 (R "k_unit") EV_UNIT
           , .cmpi64 (R "same_id") .eq (R "v1") (R "v2")
           ])
      , .ifI64 (R "out_eq") (R "same_id")
          []
          (R "c1")
          [ .ops
              (eLoadField (R "k1") E_VAL_OFF 3 (R "v1") 0 10 ++
               eLoadField (R "a1") E_VAL_OFF 3 (R "v1") 1 20 ++
               eLoadField (R "b1") E_VAL_OFF 3 (R "v1") 2 30 ++
               eLoadField (R "k2") E_VAL_OFF 3 (R "v2") 0 40 ++
               eLoadField (R "a2") E_VAL_OFF 3 (R "v2") 1 50 ++
               eLoadField (R "b2") E_VAL_OFF 3 (R "v2") 2 60 ++
               [ .cmpi64 (R "same_k") .eq (R "k1") (R "k2") ])
          , .ifI64 (R "eq_res") (R "same_k")
              [ .ops
                  [ .cmpi64 (R "is_n") .eq (R "k1") (R "k_nat")
                  , .cmpi64 (R "is_b") .eq (R "k1") (R "k_bool")
                  , .ori1 (R "is_nb") (R "is_n") (R "is_b")
                  , .cmpi64 (R "is_s") .eq (R "k1") (R "k_str")
                  , .cmpi64 (R "is_nil") .eq (R "k1") (R "k_nil")
                  , .cmpi64 (R "is_u") .eq (R "k1") (R "k_unit")
                  , .ori1 (R "is_nu") (R "is_nil") (R "is_u")
                  , .cmpi64 (R "is_p") .eq (R "k1") (R "k_pair")
                  , .cmpi64 (R "is_c") .eq (R "k1") (R "k_cons")
                  , .cmpi64 (R "is_ct") .eq (R "k1") (R "k_ctor")
                  , .ori1 (R "is_pc") (R "is_p") (R "is_c")
                  , .ori1 (R "is_rec2") (R "is_pc") (R "is_ct")
                  ]
              , .ifI64 (R "r_nb") (R "is_nb")
                  [ .ops
                      [ .cmpi64 (R "ae") .eq (R "a1") (R "a2")
                      , .selectI64 (R "nbv") (R "ae") (R "c1") (R "c0")
                      ]
                  ]
                  (R "nbv")
                  [ .ifI64 (R "r_nu") (R "is_nu")
                      []
                      (R "c1")
                      [ .ifI64 (R "r_s") (R "is_s")
                          [ .ops [ .cmpi64 (R "sl_eq") .eq (R "b1") (R "b2") ]
                          , .ifI64 (R "s_res") (R "sl_eq")
                              [ .whileStmts "sc" [R "c0", R "c1"]
                                  [R "si", R "sok"]
                                  [ .cmpi64 (R "slt") .ult (R "si") (R "b1")
                                  , .cmpi64 (R "so1") .eq (R "sok") (R "c1")
                                  , .andi1 (R "sgo") (R "slt") (R "so1")
                                  ]
                                  (R "sgo")
                                  [R "bsi", R "bsok"]
                                  [ .ops
                                      ([ .addi64 (R "p1") (R "a1") (R "bsi")
                                       , .addi64 (R "p2") (R "a2") (R "bsi")
                                       ] ++
                                       shLoadByteE (R "c1b") (R "sbuf") (R "p1") 70 ++
                                       shLoadByteE (R "c2b") (R "sbuf") (R "p2") 74 ++
                                       [ .cmpi64 (R "cb_eq") .eq (R "c1b") (R "c2b")
                                       , .selectI64 (R "nsok") (R "cb_eq") (R "c1") (R "c0")
                                       , .addi64 (R "nsi") (R "bsi") (R "c1")
                                       ])
                                  ]
                                  [R "nsi", R "nsok"]
                              ]
                              (.proj "sc" 1)
                              []
                              (R "c0")
                          ]
                          (R "s_res")
                          [ .ifI64 (R "r_rec2") (R "is_rec2")
                              [ .ops
                                  [ .callI64 (R "eq_a") "tlean_sh_val_eq" [R "sbuf", R "ebuf", R "a1", R "a2"]
                                  , .callI64 (R "eq_b") "tlean_sh_val_eq" [R "sbuf", R "ebuf", R "b1", R "b2"]
                                  , .cmpi64 (R "ea1") .eq (R "eq_a") (R "c1")
                                  , .cmpi64 (R "eb1") .eq (R "eq_b") (R "c1")
                                  , .andi1 (R "ab_eq") (R "ea1") (R "eb1")
                                  , .selectI64 (R "rec2v") (R "ab_eq") (R "c1") (R "c0")
                                  ]
                              ]
                              (R "rec2v")
                              []
                              (R "c0")
                          ]
                          (R "r_rec2")
                      ]
                      (R "r_s")
                  ]
                  (R "r_nu")
              ]
              (R "r_nb")
              []
              (R "c0")
          ]
          (R "eq_res")
      ]
  }

/-- `@tlean_sh_lookup_ctor(%heap, %hash, %use_qhash) -> i64` (`-1` if not found) -/
def lowerShLookupCtor : MLIRFunc :=
  { name := "tlean_sh_lookup_ctor"
    params := [(R "heap", .ptr), (R "hash", .i64), (R "use_qhash", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "neg1") 18446744073709551615
           , .cmpi64 (R "uq") .ugt (R "use_qhash") (R "c0")
           ] ++
           shLoadHA (R "cnt") SH_H_CTOR_CNT 10)
      , .whileStmts "lc" [R "c0", R "neg1"]
          [R "i", R "hit"]
          [ .cmpi64 (R "lt") .ult (R "i") (R "cnt")
          , .cmpi64 (R "nf") .eq (R "hit") (R "neg1")
          , .andi1 (R "go") (R "lt") (R "nf")
          ]
          (R "go")
          [R "bi", R "bhit"]
          [ .ifI64 (R "ch") (R "uq")
              [ .ops (shLoadArrE (R "chq") SH_CTOR_QHASH (R "bi") 20) ]
              (R "chq")
              [ .ops (shLoadArrE (R "chu") SH_CTOR_HASH (R "bi") 30) ]
              (R "chu")
          , .ops
              [ .cmpi64 (R "eq") .eq (R "ch") (R "hash")
              , .selectI64 (R "nhit") (R "eq") (R "bi") (R "neg1")
              , .addi64 (R "ni") (R "bi") (R "c1")
              ]
          ]
          [R "ni", R "nhit"]
      , .ops [ .addi64 (R "res") (.proj "lc" 1) (R "c0") ]
      ]
  }

/-- `@tlean_sh_lookup_def(%heap, %hash) -> i64` (`-1` if not found) -/
def lowerShLookupDef : MLIRFunc :=
  { name := "tlean_sh_lookup_def"
    params := [(R "heap", .ptr), (R "hash", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "neg1") 18446744073709551615
           ] ++
           shLoadHA (R "cnt") SH_H_DEF_CNT 10)
      , .whileStmts "ld" [R "c0", R "neg1"]
          [R "i", R "hit"]
          [ .cmpi64 (R "lt") .ult (R "i") (R "cnt")
          , .cmpi64 (R "nf") .eq (R "hit") (R "neg1")
          , .andi1 (R "go") (R "lt") (R "nf")
          ]
          (R "go")
          [R "bi", R "bhit"]
          [ .ops
              (shLoadArrE (R "dh") SH_DEF_HASH (R "bi") 20 ++
               shLoadArrE (R "dqh") SH_DEF_QHASH (R "bi") 25 ++
               [ .cmpi64 (R "eq1") .eq (R "dh") (R "hash")
               , .cmpi64 (R "eq2") .eq (R "dqh") (R "hash")
               , .ori1 (R "eq") (R "eq1") (R "eq2")
               , .selectI64 (R "nhit") (R "eq") (R "bi") (R "neg1")
               , .addi64 (R "ni") (R "bi") (R "c1")
               ])
          ]
          [R "ni", R "nhit"]
      , .ops [ .addi64 (R "res") (.proj "ld" 1) (R "c0") ]
      ]
  }

/-- `@tlean_sh_skip_ty_until(%heap, %ebuf, %stop_k1, %stop_k2, %stop_k3) -> i64` -/
def lowerShSkipTyUntil : MLIRFunc :=
  { name := "tlean_sh_skip_ty_until"
    params := [(R "heap", .ptr), (R "ebuf", .ptr), (R "sk1", .i64), (R "sk2", .i64), (R "sk3", .i64)]
    retTy := .i64
    ops := []
    retVal := R "c0"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "tk_lp") SH_TK_LPAREN
           , .constI64 (R "tk_rp") SH_TK_RPAREN
           , .constI64 (R "tk_lb") SH_TK_LBRACK
           , .constI64 (R "tk_rb") SH_TK_RBRACK
           , .constI64 (R "tk_lc") SH_TK_LBRACE
           , .constI64 (R "tk_rc") SH_TK_RBRACE
           ] ++
           eLoadH (R "pos0") EH_POS 10 ++
           eLoadH (R "tend") EH_TEND 20)
      , .whileStmts "st" [R "pos0", R "c0", R "c1"]
          [R "pi", R "pd", R "sgo"]
          [ .cmpi64 (R "lt") .ult (R "pi") (R "tend")
          , .cmpi64 (R "g1") .eq (R "sgo") (R "c1")
          , .andi1 (R "go") (R "lt") (R "g1")
          ]
          (R "go")
          [R "bpi", R "bpd", R "bsgo"]
          [ .ops
              (shLoadArrE (R "tk") SH_TOK_KIND (R "bpi") 30 ++
               [ .cmpi64 (R "pd0") .eq (R "bpd") (R "c0")
               , .cmpi64 (R "m1") .eq (R "tk") (R "sk1")
               , .cmpi64 (R "m2") .eq (R "tk") (R "sk2")
               , .cmpi64 (R "m3") .eq (R "tk") (R "sk3")
               , .ori1 (R "m12") (R "m1") (R "m2")
               , .ori1 (R "m123") (R "m12") (R "m3")
               , .andi1 (R "hit") (R "pd0") (R "m123")
               , .cmpi64 (R "is_o1") .eq (R "tk") (R "tk_lp")
               , .cmpi64 (R "is_o2") .eq (R "tk") (R "tk_lb")
               , .cmpi64 (R "is_o3") .eq (R "tk") (R "tk_lc")
               , .ori1 (R "is_o12") (R "is_o1") (R "is_o2")
               , .ori1 (R "is_op") (R "is_o12") (R "is_o3")
               , .cmpi64 (R "is_c1") .eq (R "tk") (R "tk_rp")
               , .cmpi64 (R "is_c2") .eq (R "tk") (R "tk_rb")
               , .cmpi64 (R "is_c3") .eq (R "tk") (R "tk_rc")
               , .ori1 (R "is_c12") (R "is_c1") (R "is_c2")
               , .ori1 (R "is_cl") (R "is_c12") (R "is_c3")
               , .cmpi64 (R "pd_gt0") .ugt (R "bpd") (R "c0")
               , .andi1 (R "do_dec") (R "is_cl") (R "pd_gt0")
               , .addi64 (R "pd_inc") (R "bpd") (R "c1")
               , .subi64 (R "pd_dec") (R "bpd") (R "c1")
               , .selectI64 (R "npd0") (R "do_dec") (R "pd_dec") (R "bpd")
               , .selectI64 (R "npd") (R "is_op") (R "pd_inc") (R "npd0")
               , .addi64 (R "bpi1") (R "bpi") (R "c1")
               , .selectI64 (R "npi") (R "hit") (R "bpi") (R "bpi1")
               , .selectI64 (R "ngo") (R "hit") (R "c0") (R "c1")
               ])
          ]
          [R "npi", R "npd", R "ngo"]
      , .ops (eStoreH EH_POS (.proj "st" 0) 40)
      ]
  }

/-- `@tlean_sh_is_kw_stop(%heap, %sbuf, %ti) -> i64` (`1` if token at `ti` is a keyword that cannot start an app arg) -/
def lowerShIsKwStop : MLIRFunc :=
  let hLet := shHashBytes [108, 101, 116]
  let hIf := shHashBytes [105, 102]
  let hThen := shHashBytes [116, 104, 101, 110]
  let hElse := shHashBytes [101, 108, 115, 101]
  let hMatch := shHashBytes [109, 97, 116, 99, 104]
  let hWith := shHashBytes [119, 105, 116, 104]
  let hFun := shHashBytes [102, 117, 110]
  let hWhere := shHashBytes [119, 104, 101, 114, 101]
  let hEnd := shHashBytes [101, 110, 100]
  let hDef := shHashBytes [100, 101, 102]
  let hPriv := shHashBytes [112, 114, 105, 118, 97, 116, 101]
  let hProt := shHashBytes [112, 114, 111, 116, 101, 99, 116, 101, 100]
  let hAbbr := shHashBytes [97, 98, 98, 114, 101, 118]
  let hDer := shHashBytes [100, 101, 114, 105, 118, 105, 110, 103]
  { name := "tlean_sh_is_kw_stop"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ti", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "tk_id") SH_TK_IDENT
           , .constI64 (R "h_let") hLet
           , .constI64 (R "h_if") hIf
           , .constI64 (R "h_then") hThen
           , .constI64 (R "h_else") hElse
           , .constI64 (R "h_match") hMatch
           , .constI64 (R "h_with") hWith
           , .constI64 (R "h_fun") hFun
           , .constI64 (R "h_where") hWhere
           , .constI64 (R "h_end") hEnd
           , .constI64 (R "h_def") hDef
           , .constI64 (R "h_priv") hPriv
           , .constI64 (R "h_prot") hProt
           , .constI64 (R "h_abbr") hAbbr
           , .constI64 (R "h_der") hDer
           ] ++
           shLoadArrE (R "tk") SH_TOK_KIND (R "ti") 10 ++
           [ .cmpi64 (R "is_id") .eq (R "tk") (R "tk_id") ])
      , .ifI64 (R "out") (R "is_id")
          [ .ops
              [ .callI64 (R "h") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "ti"]
              , .cmpi64 (R "k0") .eq (R "h") (R "h_let")
              , .cmpi64 (R "k1") .eq (R "h") (R "h_if")
              , .cmpi64 (R "k2") .eq (R "h") (R "h_then")
              , .cmpi64 (R "k3") .eq (R "h") (R "h_else")
              , .cmpi64 (R "k4") .eq (R "h") (R "h_match")
              , .cmpi64 (R "k5") .eq (R "h") (R "h_with")
              , .cmpi64 (R "k6") .eq (R "c0") (R "c1")
              , .cmpi64 (R "k7") .eq (R "h") (R "h_where")
              , .cmpi64 (R "k8") .eq (R "h") (R "h_end")
              , .cmpi64 (R "k9") .eq (R "h") (R "h_def")
              , .cmpi64 (R "k10") .eq (R "h") (R "h_priv")
              , .cmpi64 (R "k11") .eq (R "h") (R "h_prot")
              , .cmpi64 (R "k12") .eq (R "h") (R "h_abbr")
              , .cmpi64 (R "k13") .eq (R "h") (R "h_der")
              , .ori1 (R "o0") (R "k0") (R "k1")
              , .ori1 (R "o1") (R "k2") (R "k3")
              , .ori1 (R "o2") (R "k4") (R "k5")
              , .ori1 (R "o3") (R "k6") (R "k7")
              , .ori1 (R "o4") (R "k8") (R "k9")
              , .ori1 (R "o5") (R "k10") (R "k11")
              , .ori1 (R "o6") (R "k12") (R "k13")
              , .ori1 (R "a0") (R "o0") (R "o1")
              , .ori1 (R "a1") (R "o2") (R "o3")
              , .ori1 (R "a2") (R "o4") (R "o5")
              , .ori1 (R "b0") (R "a0") (R "a1")
              , .ori1 (R "b1") (R "a2") (R "o6")
              , .ori1 (R "hit") (R "b0") (R "b1")
              , .selectI64 (R "res") (R "hit") (R "c1") (R "c0")
              ]
          ]
          (R "res")
          []
          (R "c0")
      ]
  }

/-- `@tlean_sh_parse_pat_atom(%heap, %sbuf, %ebuf) -> i64` -/
def lowerShParsePatAtom : MLIRFunc :=
  let hUnder := shHashBytes [95]
  let hTrue := shHashBytes [116, 114, 117, 101]
  let hFalse := shHashBytes [102, 97, 108, 115, 101]
  let hSome := shHashBytes [115, 111, 109, 101]
  let hNone := shHashBytes [110, 111, 110, 101]
  { name := "tlean_sh_parse_pat_atom"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "out_ast"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "tk_id") SH_TK_IDENT
           , .constI64 (R "tk_nat") SH_TK_NAT
           , .constI64 (R "tk_lp") SH_TK_LPAREN
           , .constI64 (R "tk_rp") SH_TK_RPAREN
           , .constI64 (R "tk_lb") SH_TK_LBRACK
           , .constI64 (R "tk_rb") SH_TK_RBRACK
           , .constI64 (R "tk_col") SH_TK_COLON
           , .constI64 (R "tk_com") SH_TK_COMMA
           , .constI64 (R "tk_dot") SH_TK_DOT
           , .constI64 (R "k_wild") EA_PAT_WILD
           , .constI64 (R "k_var") EA_PAT_VAR
           , .constI64 (R "k_nat") EA_PAT_NAT
           , .constI64 (R "k_bool") EA_PAT_BOOL
           , .constI64 (R "k_nil") EA_PAT_NIL
           , .constI64 (R "k_pair") EA_PAT_PAIR
           , .constI64 (R "k_ctor") EA_PAT_CTOR
           , .constI64 (R "k_lcons") EA_LCONS
           , .constI64 (R "h_under") hUnder
           , .constI64 (R "h_true") hTrue
           , .constI64 (R "h_false") hFalse
           , .constI64 (R "h_some") hSome
           , .constI64 (R "h_none") hNone
           ] ++
           eLoadH (R "pos") EH_POS 10 ++
           eLoadH (R "tend") EH_TEND 20 ++
           [ .cmpi64 (R "has") .ult (R "pos") (R "tend") ])
      , .ifI64 (R "out_ast") (R "has")
          [ .ops
              (shLoadArrE (R "tk") SH_TOK_KIND (R "pos") 30 ++
               shLoadArrE (R "toff") SH_TOK_OFF (R "pos") 40 ++
               [ .cmpi64 (R "is_nat") .eq (R "tk") (R "tk_nat")
               , .cmpi64 (R "is_lb") .eq (R "tk") (R "tk_lb")
               , .cmpi64 (R "is_lp") .eq (R "tk") (R "tk_lp")
               , .cmpi64 (R "is_dot") .eq (R "tk") (R "tk_dot")
               , .cmpi64 (R "is_id") .eq (R "tk") (R "tk_id")
               , .addi64 (R "pos1") (R "pos") (R "c1")
               ])
          , .ifI64 (R "pa") (R "is_nat")
              [ .ops
                  (eStoreH EH_POS (R "pos1") 50 ++
                   [ .callI64 (R "va") "tlean_sh_mk_ast" [R "ebuf", R "k_nat", R "toff", R "c0", R "c0"] ])
              ]
              (R "va")
              [ .ifI64 (R "pb") (R "is_lb")
                  [ .ops
                      (eStoreH EH_POS (R "pos1") 60 ++
                       [ .callI64 (R "sk_rb") "tlean_sh_skip_ty_until" [R "heap", R "ebuf", R "tk_rb", R "tk_rb", R "tk_rb"] ] ++
                       eLoadH (R "p_rb") EH_POS 65 ++
                       [ .addi64 (R "p_rb1") (R "p_rb") (R "c1") ] ++
                       eStoreH EH_POS (R "p_rb1") 70 ++
                       [ .callI64 (R "vnil") "tlean_sh_mk_ast" [R "ebuf", R "k_nil", R "c0", R "c0", R "c0"] ])
                  ]
                  (R "vnil")
                  [ .ifI64 (R "pc") (R "is_lp")
                      [ .ops
                          (eStoreH EH_POS (R "pos1") 80 ++
                           [ .callI64 (R "p1") "tlean_sh_parse_pat" [R "heap", R "sbuf", R "ebuf"] ] ++
                           eLoadH (R "pa1") EH_POS 85 ++
                           [ .cmpi64 (R "has_a1") .ult (R "pa1") (R "tend") ])
                      , .ifI64 (R "p_lp_res") (R "has_a1")
                          [ .ops
                              (shLoadArrE (R "tk1") SH_TOK_KIND (R "pa1") 90 ++
                               [ .cmpi64 (R "is_col1") .eq (R "tk1") (R "tk_col") ])
                          , .ifI64 (R "after_col") (R "is_col1")
                              [ .ops [ .callI64 (R "sk_c") "tlean_sh_skip_ty_until" [R "heap", R "ebuf", R "tk_rp", R "tk_com", R "tk_rp"] ] ]
                              (R "c0")
                              []
                              (R "c0")
                          , .ops
                              (eLoadH (R "pa2") EH_POS 95 ++
                               [ .cmpi64 (R "has_a2") .ult (R "pa2") (R "tend") ])
                          , .ifI64 (R "is_com2") (R "has_a2")
                              [ .ops
                                  (shLoadArrE (R "tk2") SH_TOK_KIND (R "pa2") 100 ++
                                   [ .cmpi64 (R "cm2") .eq (R "tk2") (R "tk_com")
                                   , .selectI64 (R "cmv") (R "cm2") (R "c1") (R "c0")
                                   ])
                              ]
                              (R "cmv")
                              []
                              (R "c0")
                          , .ops [ .cmpi64 (R "do_pair") .eq (R "is_com2") (R "c1") ]
                          , .ifI64 (R "pr_res") (R "do_pair")
                              [ .ops [ .callI64 (R "p1_lc") "tlean_sh_mk_ast" [R "ebuf", R "k_lcons", R "p1", R "c0", R "c0"] ]
                              , .whileStmts "ptp" [R "p1_lc", R "c1"]
                                  [R "prev", R "ptgo"]
                                  [ .cmpi64 (R "ptg1") .eq (R "ptgo") (R "c1") ]
                                  (R "ptg1")
                                  [R "bprev", R "bptgo"]
                                  [ .ops
                                      (eLoadH (R "pa_c") EH_POS 500 ++
                                       [ .addi64 (R "pa_c1") (R "pa_c") (R "c1") ] ++
                                       eStoreH EH_POS (R "pa_c1") 510 ++
                                       [ .callI64 (R "p_nxt") "tlean_sh_parse_pat" [R "heap", R "sbuf", R "ebuf"]
                                       , .callI64 (R "p_nd") "tlean_sh_mk_ast" [R "ebuf", R "k_lcons", R "p_nxt", R "bprev", R "c0"]
                                       ] ++
                                       eLoadH (R "pa_n") EH_POS 520 ++
                                       [ .cmpi64 (R "has_pan") .ult (R "pa_n") (R "tend") ])
                                  , .ifI64 (R "pt_more") (R "has_pan")
                                      [ .ops
                                          (shLoadArrE (R "tk_pan") SH_TOK_KIND (R "pa_n") 530 ++
                                           [ .cmpi64 (R "is_cmpn") .eq (R "tk_pan") (R "tk_com")
                                           , .selectI64 (R "pmv") (R "is_cmpn") (R "c1") (R "c0")
                                           ])
                                      ]
                                      (R "pmv")
                                      []
                                      (R "c0")
                                  ]
                                  [R "p_nd", R "pt_more"]
                              , .ops
                                  ([ .callI64 (R "sk_rp") "tlean_sh_skip_ty_until" [R "heap", R "ebuf", R "tk_rp", R "tk_rp", R "tk_rp"] ] ++
                                   eLoadH (R "prp") EH_POS 550 ++
                                   [ .addi64 (R "prp1") (R "prp") (R "c1") ] ++
                                   eStoreH EH_POS (R "prp1") 560)
                              , .whileStmts "ptf" [(.proj "ptp" 0), R "c0"]
                                  [R "pfc", R "pfa"]
                                  [ .cmpi64 (R "pfnz") .ugt (R "pfc") (R "c0") ]
                                  (R "pfnz")
                                  [R "bpfc", R "bpfa"]
                                  [ .ops
                                      (eLoadField (R "pfv") E_AST_OFF 4 (R "bpfc") 1 570 ++
                                       eLoadField (R "pfn") E_AST_OFF 4 (R "bpfc") 2 580 ++
                                       [ .cmpi64 (R "a_z") .eq (R "bpfa") (R "c0") ])
                                  , .ifI64 (R "npfa") (R "a_z")
                                      []
                                      (R "pfv")
                                      [ .ops [ .callI64 (R "ppr") "tlean_sh_mk_ast" [R "ebuf", R "k_pair", R "pfv", R "bpfa", R "c0"] ] ]
                                      (R "ppr")
                                  ]
                                  [R "pfn", R "npfa"]
                              ]
                              (.proj "ptf" 1)
                              [ .ops
                                  ([ .addi64 (R "pa2n_1") (R "pa2") (R "c1") ] ++
                                   eStoreH EH_POS (R "pa2n_1") 120)
                              ]
                              (R "p1")
                          ]
                          (R "pr_res")
                          []
                          (R "p1")
                      ]
                      (R "p_lp_res")
                      [ .ifI64 (R "pd") (R "is_dot")
                          [ .ops
                              (eStoreH EH_POS (R "pos1") 130 ++
                               [ .cmpi64 (R "has1") .ult (R "pos1") (R "tend") ])
                          , .ifI64 (R "dc_ast") (R "has1")
                              [ .ops
                                  ([ .callI64 (R "dh") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "pos1"]
                                   , .addi64 (R "pos2") (R "pos") (R "c2")
                                   ] ++
                                   eStoreH EH_POS (R "pos2") 135 ++
                                   [ .callI64 (R "dca") "tlean_sh_mk_ast" [R "ebuf", R "k_ctor", R "dh", R "c0", R "c0"] ])
                              ]
                              (R "dca")
                              []
                              (R "c0")
                          ]
                          (R "dc_ast")
                          [ .ifI64 (R "pe") (R "is_id")
                              [ .ops
                                  ([ .callI64 (R "ih") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "pos"] ] ++
                                   eStoreH EH_POS (R "pos1") 140 ++
                                   [ .cmpi64 (R "is_u") .eq (R "ih") (R "h_under")
                                   , .cmpi64 (R "is_t") .eq (R "ih") (R "h_true")
                                   , .cmpi64 (R "is_f") .eq (R "ih") (R "h_false")
                                   , .cmpi64 (R "is_sm") .eq (R "ih") (R "h_some")
                                   , .cmpi64 (R "is_nn") .eq (R "ih") (R "h_none")
                                   , .ori1 (R "is_sn") (R "is_sm") (R "is_nn")
                                   ])
                              , .ifI64 (R "id_ast") (R "is_u")
                                  [ .ops [ .callI64 (R "wa") "tlean_sh_mk_ast" [R "ebuf", R "k_wild", R "c0", R "c0", R "c0"] ] ]
                                  (R "wa")
                                  [ .ifI64 (R "tf_ast") (R "is_t")
                                      [ .ops [ .callI64 (R "ta") "tlean_sh_mk_ast" [R "ebuf", R "k_bool", R "c1", R "c0", R "c0"] ] ]
                                      (R "ta")
                                      [ .ifI64 (R "f_ast") (R "is_f")
                                          [ .ops [ .callI64 (R "fa") "tlean_sh_mk_ast" [R "ebuf", R "k_bool", R "c0", R "c0", R "c0"] ] ]
                                          (R "fa")
                                          [ .ifI64 (R "sn_ast") (R "is_sn")
                                              [ .ops [ .callI64 (R "sna") "tlean_sh_mk_ast" [R "ebuf", R "k_ctor", R "ih", R "c0", R "c0"] ] ]
                                              (R "sna")
                                              [ .ops [ .callI64 (R "va_id") "tlean_sh_mk_ast" [R "ebuf", R "k_var", R "ih", R "c0", R "c0"] ] ]
                                              (R "va_id")
                                          ]
                                          (R "sn_ast")
                                      ]
                                      (R "f_ast")
                                  ]
                                  (R "tf_ast")
                              ]
                              (R "id_ast")
                              []
                              (R "c0")
                          ]
                          (R "pe")
                      ]
                      (R "pd")
                  ]
                  (R "pc")
              ]
              (R "pb")
          ]
          (R "pa")
          []
          (R "c0")
      ]
  }

/-- `@tlean_sh_parse_pat(%heap, %sbuf, %ebuf) -> i64` -/
def lowerShParsePat : MLIRFunc :=
  { name := "tlean_sh_parse_pat"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "out_ast"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "tk_cns") SH_TK_CONS
          , .constI64 (R "tk_fat") SH_TK_FATARROW
          , .constI64 (R "tk_com") SH_TK_COMMA
          , .constI64 (R "tk_rp") SH_TK_RPAREN
          , .constI64 (R "tk_asg") SH_TK_ASSIGN
          , .constI64 (R "k_ctor") EA_PAT_CTOR
          , .constI64 (R "k_lcons") EA_LCONS
          , .constI64 (R "k_pcons") EA_PAT_CONS
          , .callI64 (R "hd") "tlean_sh_parse_pat_atom" [R "heap", R "sbuf", R "ebuf"]
          ]
      , .ops
          (eLoadH (R "p0") EH_POS 10 ++
           eLoadH (R "tend") EH_TEND 20 ++
           [ .cmpi64 (R "has0") .ult (R "p0") (R "tend")
           , .cmpi64 (R "hd_nz") .ugt (R "hd") (R "c0")
           , .andi1 (R "chk") (R "has0") (R "hd_nz")
           ])
      , .ifI64 (R "out_ast") (R "chk")
          [ .ops
              (shLoadArrE (R "tk0") SH_TOK_KIND (R "p0") 30 ++
               eLoadField (R "hdk") E_AST_OFF 4 (R "hd") 0 40 ++
               eLoadField (R "hda") E_AST_OFF 4 (R "hd") 1 50 ++
               [ .cmpi64 (R "is_cns") .eq (R "tk0") (R "tk_cns")
               , .cmpi64 (R "is_ct") .eq (R "hdk") (R "k_ctor")
               ])
          , .ifI64 (R "res") (R "is_cns")
              [ .ops
                  ([ .addi64 (R "p0n") (R "p0") (R "c1") ] ++
                   eStoreH EH_POS (R "p0n") 60 ++
                   [ .callI64 (R "tl") "tlean_sh_parse_pat" [R "heap", R "sbuf", R "ebuf"]
                   , .callI64 (R "ca") "tlean_sh_mk_ast" [R "ebuf", R "k_pcons", R "hd", R "tl", R "c0"]
                   ])
              ]
              (R "ca")
              [ .ifI64 (R "ct_res") (R "is_ct")
                  -- Collect sub-pattern arguments until =>, ,, ), :=
                  [ .whileStmts "pa" [R "c0", R "c0", R "c1"]
                      [R "ahead", R "atail", R "ago"]
                      [ .cmpi64 (R "ag1") .eq (R "ago") (R "c1") ]
                      (R "ag1")
                      [R "bahead", R "batail", R "bago"]
                      [ .ops
                          (eLoadH (R "cp") EH_POS 70 ++
                           [ .cmpi64 (R "clt") .ult (R "cp") (R "tend") ])
                      , .ifI64 (R "stop_c") (R "clt")
                          [ .ops
                              (shLoadArrE (R "ctk") SH_TOK_KIND (R "cp") 80 ++
                               [ .cmpi64 (R "s1") .eq (R "ctk") (R "tk_fat")
                               , .cmpi64 (R "s2") .eq (R "ctk") (R "tk_com")
                               , .cmpi64 (R "s3") .eq (R "ctk") (R "tk_rp")
                               , .cmpi64 (R "s4") .eq (R "ctk") (R "tk_asg")
                               , .ori1 (R "s12") (R "s1") (R "s2")
                               , .ori1 (R "s34") (R "s3") (R "s4")
                               , .ori1 (R "st") (R "s12") (R "s34")
                               , .selectI64 (R "stv") (R "st") (R "c1") (R "c0")
                               ])
                          ]
                          (R "stv")
                          []
                          (R "c1")
                      , .ops [ .cmpi64 (R "cont") .eq (R "stop_c") (R "c0") ]
                      , .ifI64 (R "nahead") (R "cont")
                          [ .ops
                              [ .callI64 (R "subp") "tlean_sh_parse_pat_atom" [R "heap", R "sbuf", R "ebuf"]
                              , .callI64 (R "nd") "tlean_sh_mk_ast" [R "ebuf", R "k_lcons", R "subp", R "c0", R "c0"]
                              , .cmpi64 (R "empty") .eq (R "bahead") (R "c0")
                              ]
                          , .ifI64 (R "nh_set") (R "empty")
                              []
                              (R "nd")
                              [ .ops (eStoreField E_AST_OFF 4 (R "batail") 2 0 (R "nd") 90) ]
                              (R "bahead")
                          ]
                          (R "nh_set")
                          []
                          (R "bahead")
                      , .ops
                          [ .cmpi64 (R "ta_z") .eq (R "batail") (R "c0")
                          , .andi1 (R "set_first") (R "cont") (R "ta_z")
                          ]
                      , .ifI64 (R "natail") (R "set_first")
                          []
                          (R "nahead")
                          [ .ifI64 (R "nt_else") (R "cont")
                              [ .ops
                                  (eLoadField (R "nxt_t") E_AST_OFF 4 (R "batail") 2 94 ++
                                   [ .cmpi64 (R "has_nxt") .ugt (R "nxt_t") (R "c0")
                                   , .selectI64 (R "nt_v") (R "has_nxt") (R "nxt_t") (R "batail")
                                   ])
                              ]
                              (R "nt_v")
                              []
                              (R "batail")
                          ]
                          (R "nt_else")
                      , .ops [ .selectI64 (R "nago") (R "cont") (R "c1") (R "c0") ]
                      ]
                      [R "nahead", R "natail", R "nago"]
                  , .ops
                      (eStoreField E_AST_OFF 4 (R "hd") 2 0 (.proj "pa" 0) 100)
                  ]
                  (R "hd")
                  []
                  (R "hd")
              ]
              (R "ct_res")
          ]
          (R "res")
          []
          (R "hd")
      ]
  }

/-- `@tlean_sh_parse_atom(%heap, %sbuf, %ebuf) -> i64` -/
def lowerShParseAtom : MLIRFunc :=
  let hTrue := shHashBytes [116, 114, 117, 101]
  let hFalse := shHashBytes [102, 97, 108, 115, 101]
  let hIf := shHashBytes [105, 102]
  let hThen := shHashBytes [116, 104, 101, 110]
  let hElse := shHashBytes [101, 108, 115, 101]
  let hLet := shHashBytes [108, 101, 116]
  let hFun := shHashBytes [102, 117, 110]
  let hMatch := shHashBytes [109, 97, 116, 99, 104]
  let hWith := shHashBytes [119, 105, 116, 104]
  { name := "tlean_sh_parse_atom"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "out_ast"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c131") 131
           , .constI64 (R "c46") 46
           , .constI64 (R "tk_id") SH_TK_IDENT
           , .constI64 (R "tk_nat") SH_TK_NAT
           , .constI64 (R "tk_str") SH_TK_STR
           , .constI64 (R "tk_sstr") SH_TK_SSTR
           , .constI64 (R "tk_char") SH_TK_CHAR
           , .constI64 (R "tk_lp") SH_TK_LPAREN
           , .constI64 (R "tk_rp") SH_TK_RPAREN
           , .constI64 (R "tk_lb") SH_TK_LBRACK
           , .constI64 (R "tk_rb") SH_TK_RBRACK
           , .constI64 (R "tk_lc") SH_TK_LBRACE
           , .constI64 (R "tk_rc") SH_TK_RBRACE
           , .constI64 (R "tk_com") SH_TK_COMMA
           , .constI64 (R "tk_col") SH_TK_COLON
           , .constI64 (R "tk_asg") SH_TK_ASSIGN
           , .constI64 (R "tk_fat") SH_TK_FATARROW
           , .constI64 (R "tk_pipe") SH_TK_PIPE
           , .constI64 (R "tk_dot") SH_TK_DOT
           , .constI64 (R "tk_bang") SH_TK_BANG
           , .constI64 (R "ea_nat") EA_NAT
           , .constI64 (R "ea_bool") EA_BOOL
           , .constI64 (R "ea_str") EA_STR
           , .constI64 (R "ea_sstr") EA_SSTR
           , .constI64 (R "ea_var") EA_VAR
           , .constI64 (R "ea_list") EA_LIST
           , .constI64 (R "ea_pair") EA_PAIR
           , .constI64 (R "ea_rec") EA_REC
           , .constI64 (R "ea_proj") EA_PROJ
           , .constI64 (R "ea_if") EA_IF
           , .constI64 (R "ea_let") EA_LET
           , .constI64 (R "ea_fun") EA_FUN
           , .constI64 (R "ea_match") EA_MATCH
           , .constI64 (R "ea_unit") EA_UNIT
           , .constI64 (R "ea_unot") EA_UNOT
           , .constI64 (R "ea_lcons") EA_LCONS
           , .constI64 (R "ea_arm") EA_ARM
           , .constI64 (R "ea_pvar") EA_PAT_VAR
           , .constI64 (R "h_true") hTrue
           , .constI64 (R "h_false") hFalse
           , .constI64 (R "h_if") hIf
           , .constI64 (R "h_then") hThen
           , .constI64 (R "h_else") hElse
           , .constI64 (R "h_let") hLet
           , .constI64 (R "h_fun") hFun
           , .constI64 (R "h_match") hMatch
           , .constI64 (R "h_with") hWith
           ] ++
           eLoadH (R "pos") EH_POS 10 ++
           eLoadH (R "tend") EH_TEND 20 ++
           [ .cmpi64 (R "has") .ult (R "pos") (R "tend") ])
      , .ifI64 (R "base_ast") (R "has")
          [ .ops
              (shLoadArrE (R "tk") SH_TOK_KIND (R "pos") 30 ++
               shLoadArrE (R "toff") SH_TOK_OFF (R "pos") 40 ++
               shLoadArrE (R "tlen") SH_TOK_LEN (R "pos") 50 ++
               [ .addi64 (R "pos1") (R "pos") (R "c1")
               , .cmpi64 (R "is_nat") .eq (R "tk") (R "tk_nat")
               , .cmpi64 (R "is_ch") .eq (R "tk") (R "tk_char")
               , .ori1 (R "is_nc") (R "is_nat") (R "is_ch")
               , .cmpi64 (R "is_str") .eq (R "tk") (R "tk_str")
               , .cmpi64 (R "is_sstr") .eq (R "tk") (R "tk_sstr")
               , .cmpi64 (R "is_bang") .eq (R "tk") (R "tk_bang")
               , .cmpi64 (R "is_dot") .eq (R "tk") (R "tk_dot")
               , .cmpi64 (R "is_lp") .eq (R "tk") (R "tk_lp")
               , .cmpi64 (R "is_lb") .eq (R "tk") (R "tk_lb")
               , .cmpi64 (R "is_lc") .eq (R "tk") (R "tk_lc")
               , .cmpi64 (R "is_id") .eq (R "tk") (R "tk_id")
               ])
          -- 1. Nat / Char
          , .ifI64 (R "a1") (R "is_nc")
              [ .ops
                  (eStoreH EH_POS (R "pos1") 60 ++
                   [ .callI64 (R "an") "tlean_sh_mk_ast" [R "ebuf", R "ea_nat", R "toff", R "c0", R "c0"] ])
              ]
              (R "an")
              -- 2. String
              [ .ifI64 (R "a2") (R "is_str")
                  [ .ops
                      (eStoreH EH_POS (R "pos1") 70 ++
                       [ .callI64 (R "as") "tlean_sh_mk_ast" [R "ebuf", R "ea_str", R "toff", R "tlen", R "c0"] ])
                  ]
                  (R "as")
                  -- 3. Interpolated string s!"..."
                  [ .ifI64 (R "a3") (R "is_sstr")
                      [ .ops
                          (eStoreH EH_POS (R "pos1") 80 ++
                           [ .callI64 (R "ass") "tlean_sh_mk_ast" [R "ebuf", R "ea_sstr", R "toff", R "tlen", R "c0"] ])
                      ]
                      (R "ass")
                      -- 4. Unary !
                      [ .ifI64 (R "a4") (R "is_bang")
                          [ .ops
                              (eStoreH EH_POS (R "pos1") 90 ++
                               [ .callI64 (R "ax") "tlean_sh_parse_atom" [R "heap", R "sbuf", R "ebuf"]
                               , .callI64 (R "au") "tlean_sh_mk_ast" [R "ebuf", R "ea_unot", R "ax", R "c0", R "c0"]
                               ])
                          ]
                          (R "au")
                          -- 5. Leading dot .ctor
                          [ .ifI64 (R "a5") (R "is_dot")
                              [ .ops
                                  (eStoreH EH_POS (R "pos1") 100 ++
                                   [ .cmpi64 (R "has1") .ult (R "pos1") (R "tend") ])
                              , .ifI64 (R "ad") (R "has1")
                                  [ .ops
                                      ([ .callI64 (R "dh") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "pos1"]
                                       , .addi64 (R "pos2") (R "pos") (R "c2")
                                       ] ++
                                       eStoreH EH_POS (R "pos2") 105 ++
                                       [ .callI64 (R "adv") "tlean_sh_mk_ast" [R "ebuf", R "ea_var", R "dh", R "c0", R "c0"] ])
                                  ]
                                  (R "adv")
                                  []
                                  (R "c0")
                              ]
                              (R "ad")
                              -- 6. Parenthesized () / (e) / (e1, e2, ...) / (e : T)
                              [ .ifI64 (R "a6") (R "is_lp")
                                  [ .ops
                                      (eStoreH EH_POS (R "pos1") 110 ++
                                       [ .cmpi64 (R "has1p") .ult (R "pos1") (R "tend") ])
                                  , .ifI64 (R "is_empty_p") (R "has1p")
                                      [ .ops
                                          (shLoadArrE (R "tk1p") SH_TOK_KIND (R "pos1") 114 ++
                                           [ .cmpi64 (R "erp") .eq (R "tk1p") (R "tk_rp")
                                           , .selectI64 (R "erpv") (R "erp") (R "c1") (R "c0")
                                           ])
                                      ]
                                      (R "erpv")
                                      []
                                      (R "c0")
                                  , .ops [ .cmpi64 (R "do_unit") .eq (R "is_empty_p") (R "c1") ]
                                  , .ifI64 (R "lp_res") (R "do_unit")
                                      [ .ops
                                          ([ .addi64 (R "pos2p") (R "pos") (R "c2") ] ++
                                           eStoreH EH_POS (R "pos2p") 118 ++
                                           [ .callI64 (R "au_u") "tlean_sh_mk_ast" [R "ebuf", R "ea_unit", R "c0", R "c0", R "c0"] ])
                                      ]
                                      (R "au_u")
                                      -- Collect comma-separated elements inside (...)
                                      [ .ops
                                          (eLoadH (R "old_mc_lp") EH_MIN_COL 680 ++
                                           eStoreH EH_MIN_COL (R "c0") 684)
                                      , .whileStmts "tp" [R "c0", R "c0", R "c1"]
                                          [R "th", R "tt", R "tgo"]
                                          [ .cmpi64 (R "tg1") .eq (R "tgo") (R "c1") ]
                                          (R "tg1")
                                          [R "bth", R "btt", R "btgo"]
                                          [ .ops [ .callI64 (R "te") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"] ]
                                          -- Skip optional : Type up to , or )
                                          , .ops
                                              (eLoadH (R "pe") EH_POS 120 ++
                                               [ .cmpi64 (R "has_pe") .ult (R "pe") (R "tend") ])
                                          , .ifI64 (R "is_col_pe") (R "has_pe")
                                              [ .ops
                                                  (shLoadArrE (R "tk_pe") SH_TOK_KIND (R "pe") 124 ++
                                                   [ .cmpi64 (R "cp_c") .eq (R "tk_pe") (R "tk_col")
                                                   , .selectI64 (R "cpv") (R "cp_c") (R "c1") (R "c0")
                                                   ])
                                              ]
                                              (R "cpv")
                                              []
                                              (R "c0")
                                          , .ops [ .cmpi64 (R "do_sk_c") .eq (R "is_col_pe") (R "c1") ]
                                          , .ifI64 (R "sk_d") (R "do_sk_c")
                                              [ .ops [ .callI64 (R "sk_c_r") "tlean_sh_skip_ty_until" [R "heap", R "ebuf", R "tk_rp", R "tk_com", R "tk_rp"] ] ]
                                              (R "c0")
                                              []
                                              (R "c0")
                                          , .ops
                                              [ .callI64 (R "nd_tp") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "te", R "c0", R "c0"]
                                              , .cmpi64 (R "tp_e") .eq (R "bth") (R "c0")
                                              ]
                                          , .ifI64 (R "nth") (R "tp_e")
                                              []
                                              (R "nd_tp")
                                              [ .ops (eStoreField E_AST_OFF 4 (R "btt") 2 0 (R "nd_tp") 128) ]
                                              (R "bth")
                                          , .ops
                                              (eLoadH (R "pe2") EH_POS 132 ++
                                               [ .cmpi64 (R "has_pe2") .ult (R "pe2") (R "tend") ])
                                          , .ifI64 (R "more_tp") (R "has_pe2")
                                              [ .ops
                                                  (shLoadArrE (R "tk_pe2") SH_TOK_KIND (R "pe2") 136 ++
                                                   [ .cmpi64 (R "is_cm2") .eq (R "tk_pe2") (R "tk_com")
                                                   , .addi64 (R "pe2n") (R "pe2") (R "c1")
                                                   , .selectI64 (R "n_pe") (R "is_cm2") (R "pe2n") (R "pe2n")
                                                   ] ++
                                                   eStoreH EH_POS (R "n_pe") 140 ++
                                                   [ .selectI64 (R "mv") (R "is_cm2") (R "c1") (R "c0") ])
                                              ]
                                              (R "mv")
                                              []
                                              (R "c0")
                                          ]
                                          [R "nth", R "nd_tp", R "more_tp"]
                                      -- Convert lcons list (proj "tp" 0) into single expr or right-nested EA_PAIR
                                      , .ops
                                          ([ .constI64 (R "tp_acc0") 0 ] ++
                                           eLoadField (R "tp_hd") E_AST_OFF 4 (.proj "tp" 0) 1 600 ++
                                           eLoadField (R "tp_nxt") E_AST_OFF 4 (.proj "tp" 0) 2 610 ++
                                           [ .cmpi64 (R "is_single") .eq (R "tp_nxt") (R "c0") ])
                                      , .ifI64 (R "tp_fin") (R "is_single")
                                          []
                                          (R "tp_hd")
                                          -- Reverse lcons list then fold right into EA_PAIR
                                          [ .whileStmts "tpr" [(.proj "tp" 0), R "c0"]
                                              [R "rcur", R "racc"]
                                              [ .cmpi64 (R "rnz") .ugt (R "rcur") (R "c0") ]
                                              (R "rnz")
                                              [R "brc", R "bra"]
                                              [ .ops
                                                  (eLoadField (R "rv") E_AST_OFF 4 (R "brc") 1 620 ++
                                                   eLoadField (R "rn") E_AST_OFF 4 (R "brc") 2 630 ++
                                                   [ .callI64 (R "rnd") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "rv", R "bra", R "c0"] ])
                                              ]
                                              [R "rn", R "rnd"]
                                          , .ops
                                              (eLoadField (R "first_v") E_AST_OFF 4 (.proj "tpr" 1) 1 640 ++
                                               eLoadField (R "rest_l") E_AST_OFF 4 (.proj "tpr" 1) 2 650)
                                          , .whileStmts "tpf" [R "rest_l", R "first_v"]
                                              [R "fcur", R "facc"]
                                              [ .cmpi64 (R "fnz") .ugt (R "fcur") (R "c0") ]
                                              (R "fnz")
                                              [R "bfc", R "bfa"]
                                              [ .ops
                                                  (eLoadField (R "fv") E_AST_OFF 4 (R "bfc") 1 660 ++
                                                   eLoadField (R "fn") E_AST_OFF 4 (R "bfc") 2 670 ++
                                                   [ .callI64 (R "fpair") "tlean_sh_mk_ast" [R "ebuf", R "ea_pair", R "fv", R "bfa", R "c0"] ])
                                              ]
                                              [R "fn", R "fpair"]
                                          ]
                                          (.proj "tpf" 1)
                                      , .ops (eStoreH EH_MIN_COL (R "old_mc_lp") 688)
                                      ]
                                      (R "tp_fin")
                                  ]
                                  (R "lp_res")
                                  -- 7. List literal [...]
                                  [ .ifI64 (R "a7") (R "is_lb")
                                      [ .ops
                                          (eStoreH EH_POS (R "pos1") 180 ++
                                           [ .cmpi64 (R "has1b") .ult (R "pos1") (R "tend") ])
                                      , .ifI64 (R "is_empty_b") (R "has1b")
                                          [ .ops
                                              (shLoadArrE (R "tk1b") SH_TOK_KIND (R "pos1") 184 ++
                                               [ .cmpi64 (R "erb") .eq (R "tk1b") (R "tk_rb")
                                               , .selectI64 (R "erbv") (R "erb") (R "c1") (R "c0")
                                               ])
                                          ]
                                          (R "erbv")
                                          []
                                          (R "c0")
                                      , .ops [ .cmpi64 (R "do_enil") .eq (R "is_empty_b") (R "c1") ]
                                      , .ifI64 (R "lb_res") (R "do_enil")
                                          [ .ops
                                              ([ .addi64 (R "pos2b") (R "pos") (R "c2") ] ++
                                               eStoreH EH_POS (R "pos2b") 188 ++
                                               [ .callI64 (R "al_nil") "tlean_sh_mk_ast" [R "ebuf", R "ea_list", R "c0", R "c0", R "c0"] ])
                                          ]
                                          (R "al_nil")
                                          [ .ops
                                              (eLoadH (R "old_mc_lb") EH_MIN_COL 690 ++
                                               eStoreH EH_MIN_COL (R "c0") 694)
                                          , .whileStmts "ls" [R "c0", R "c0", R "c1"]
                                              [R "lh", R "lt", R "lgo"]
                                              [ .cmpi64 (R "lg1") .eq (R "lgo") (R "c1") ]
                                              (R "lg1")
                                              [R "blh", R "blt", R "blgo"]
                                              [ .ops
                                                  [ .callI64 (R "le") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"]
                                                  , .callI64 (R "lnd") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "le", R "c0", R "c0"]
                                                  , .cmpi64 (R "l_emp") .eq (R "blh") (R "c0")
                                                  ]
                                              , .ifI64 (R "nlh") (R "l_emp")
                                                  []
                                                  (R "lnd")
                                                  [ .ops (eStoreField E_AST_OFF 4 (R "blt") 2 0 (R "lnd") 192) ]
                                                  (R "blh")
                                              , .ops
                                                  (eLoadH (R "lpe") EH_POS 196 ++
                                                   [ .cmpi64 (R "has_lpe") .ult (R "lpe") (R "tend") ])
                                              , .ifI64 (R "more_ls") (R "has_lpe")
                                                  [ .ops
                                                      (shLoadArrE (R "tk_lpe") SH_TOK_KIND (R "lpe") 200 ++
                                                       [ .cmpi64 (R "is_lcm") .eq (R "tk_lpe") (R "tk_com")
                                                       , .addi64 (R "lpe1") (R "lpe") (R "c1")
                                                       ] ++
                                                       eStoreH EH_POS (R "lpe1") 204 ++
                                                       [ .selectI64 (R "lmv") (R "is_lcm") (R "c1") (R "c0") ])
                                                  ]
                                                  (R "lmv")
                                                  []
                                                  (R "c0")
                                              ]
                                              [R "nlh", R "lnd", R "more_ls"]
                                          , .ops
                                              ([ .callI64 (R "al_full") "tlean_sh_mk_ast" [R "ebuf", R "ea_list", (.proj "ls" 0), R "c0", R "c0"] ] ++
                                               eStoreH EH_MIN_COL (R "old_mc_lb") 698)
                                          ]
                                          (R "al_full")
                                      ]
                                      (R "lb_res")
                                      -- 8. Record literal { f := v, ... }
                                      [ .ifI64 (R "a8") (R "is_lc")
                                          [ .ops
                                              (eStoreH EH_POS (R "pos1") 210 ++
                                               eLoadH (R "old_mc_lc") EH_MIN_COL 700 ++
                                               eStoreH EH_MIN_COL (R "c0") 704)
                                          , .whileStmts "rc" [R "c0", R "c0", R "c1"]
                                              [R "rh", R "rt", R "rgo"]
                                              [ .cmpi64 (R "rg1") .eq (R "rgo") (R "c1") ]
                                              (R "rg1")
                                              [R "brh", R "brt", R "brgo"]
                                              [ .ops
                                                  (eLoadH (R "rp") EH_POS 214 ++
                                                   [ .cmpi64 (R "has_rp") .ult (R "rp") (R "tend") ])
                                              , .ifI64 (R "done_rc") (R "has_rp")
                                                  [ .ops
                                                      (shLoadArrE (R "rtk") SH_TOK_KIND (R "rp") 218 ++
                                                       [ .cmpi64 (R "is_rc") .eq (R "rtk") (R "tk_rc")
                                                       , .cmpi64 (R "is_rcm") .eq (R "rtk") (R "tk_com")
                                                       , .selectI64 (R "dv") (R "is_rc") (R "c1") (R "c0")
                                                       ])
                                                  ]
                                                  (R "dv")
                                                  []
                                                  (R "c1")
                                              , .ops [ .cmpi64 (R "cont_rc") .eq (R "done_rc") (R "c0") ]
                                              , .ifI64 (R "nrh") (R "cont_rc")
                                                  [ .ops
                                                      (shLoadArrE (R "ftk") SH_TOK_KIND (R "rp") 222 ++
                                                       [ .cmpi64 (R "is_fcm") .eq (R "ftk") (R "tk_com")
                                                       , .selectI64 (R "fpos") (R "is_fcm") (R "rp") (R "rp")
                                                       , .addi64 (R "rp1") (R "rp") (R "c1")
                                                       , .selectI64 (R "fld_ti") (R "is_fcm") (R "rp1") (R "rp")
                                                       , .callI64 (R "fh") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "fld_ti"]
                                                       -- Advance past field :=
                                                       , .constI64 (R "c2r") 2
                                                       , .addi64 (R "val_ti") (R "fld_ti") (R "c2r")
                                                       ] ++
                                                       eStoreH EH_POS (R "val_ti") 226 ++
                                                       [ .callI64 (R "fv") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"]
                                                       , .callI64 (R "rnd") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "fv", R "c0", R "fh"]
                                                       , .cmpi64 (R "r_emp") .eq (R "brh") (R "c0")
                                                       ])
                                                  , .ifI64 (R "rh_s") (R "r_emp")
                                                      []
                                                      (R "rnd")
                                                      [ .ops (eStoreField E_AST_OFF 4 (R "brt") 2 0 (R "rnd") 230) ]
                                                      (R "brh")
                                                  ]
                                                  (R "rh_s")
                                                  [ .ops
                                                      ([ .addi64 (R "rp_end") (R "rp") (R "c1") ] ++
                                                       eStoreH EH_POS (R "rp_end") 234)
                                                  ]
                                                  (R "brh")
                                              , .ops
                                                  [ .cmpi64 (R "rt_z") .eq (R "brt") (R "c0")
                                                  , .andi1 (R "r_sf") (R "cont_rc") (R "rt_z")
                                                  ]
                                              , .ifI64 (R "nrt") (R "r_sf")
                                                  []
                                                  (R "nrh")
                                                  [ .ifI64 (R "nrt_e") (R "cont_rc")
                                                      [ .ops
                                                          (eLoadField (R "rnx") E_AST_OFF 4 (R "brt") 2 238 ++
                                                           [ .cmpi64 (R "hrnx") .ugt (R "rnx") (R "c0")
                                                           , .selectI64 (R "nrtv") (R "hrnx") (R "rnx") (R "brt")
                                                           ])
                                                      ]
                                                      (R "nrtv")
                                                      []
                                                      (R "brt")
                                                  ]
                                                  (R "nrt_e")
                                              , .ops [ .selectI64 (R "nrgo") (R "cont_rc") (R "c1") (R "c0") ]
                                              ]
                                              [R "nrh", R "nrt", R "nrgo"]
                                          , .ops
                                              ([ .callI64 (R "arec") "tlean_sh_mk_ast" [R "ebuf", R "ea_rec", (.proj "rc" 0), R "c0", R "c0"] ] ++
                                               eStoreH EH_MIN_COL (R "old_mc_lc") 708)
                                          ]
                                          (R "arec")
                                          -- 9. Identifier / if / let / fun / match / true / false
                                          [ .ifI64 (R "a9") (R "is_id")
                                              [ .ops
                                                  ([ .callI64 (R "ih") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "pos"] ] ++
                                                   eStoreH EH_POS (R "pos1") 240 ++
                                                   [ .cmpi64 (R "is_t") .eq (R "ih") (R "h_true")
                                                   , .cmpi64 (R "is_f") .eq (R "ih") (R "h_false")
                                                   , .cmpi64 (R "is_if") .eq (R "ih") (R "h_if")
                                                   , .cmpi64 (R "is_let") .eq (R "ih") (R "h_let")
                                                   , .cmpi64 (R "is_fun") .eq (R "ih") (R "h_fun")
                                                   , .cmpi64 (R "is_mat") .eq (R "ih") (R "h_match")
                                                   ])
                                              , .ifI64 (R "id_r") (R "is_t")
                                                  [ .ops [ .callI64 (R "at") "tlean_sh_mk_ast" [R "ebuf", R "ea_bool", R "c1", R "c0", R "c0"] ] ]
                                                  (R "at")
                                                  [ .ifI64 (R "id_r2") (R "is_f")
                                                      [ .ops [ .callI64 (R "af") "tlean_sh_mk_ast" [R "ebuf", R "ea_bool", R "c0", R "c0", R "c0"] ] ]
                                                      (R "af")
                                                      -- if c then t else e
                                                      [ .ifI64 (R "id_r3") (R "is_if")
                                                          [ .ops
                                                              ([ .callI64 (R "ic") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"] ] ++
                                                               eLoadH (R "pt1") EH_POS 244 ++
                                                               [ .addi64 (R "pt1n") (R "pt1") (R "c1") ] ++
                                                               eStoreH EH_POS (R "pt1n") 248 ++
                                                               [ .callI64 (R "it") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"] ] ++
                                                               eLoadH (R "pe1") EH_POS 252 ++
                                                               [ .addi64 (R "pe1n") (R "pe1") (R "c1") ] ++
                                                               eStoreH EH_POS (R "pe1n") 256 ++
                                                               [ .callI64 (R "ie") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"]
                                                               , .callI64 (R "aif") "tlean_sh_mk_ast" [R "ebuf", R "ea_if", R "ic", R "it", R "ie"]
                                                               ])
                                                          ]
                                                          (R "aif")
                                                          -- let pat [: T] := v ; body
                                                          [ .ifI64 (R "id_r4") (R "is_let")
                                                              [ .ops [ .callI64 (R "lpat") "tlean_sh_parse_pat_atom" [R "heap", R "sbuf", R "ebuf"] ]
                                                              -- Collect optional local fn params before `:` or `:=`
                                                              , .whileStmts "lfp" [R "c0", R "c0", R "c1"]
                                                                  [R "lfh", R "lft", R "lfgo"]
                                                                  [ .cmpi64 (R "lfg1") .eq (R "lfgo") (R "c1") ]
                                                                  (R "lfg1")
                                                                  [R "blfh", R "blft", R "blfgo"]
                                                                  [ .ops
                                                                      (eLoadH (R "lp0") EH_POS 260 ++
                                                                       [ .cmpi64 (R "has_lp0") .ult (R "lp0") (R "tend") ])
                                                                  , .ifI64 (R "stop_lf") (R "has_lp0")
                                                                      [ .ops
                                                                          (shLoadArrE (R "ltk") SH_TOK_KIND (R "lp0") 264 ++
                                                                           [ .cmpi64 (R "s_col") .eq (R "ltk") (R "tk_col")
                                                                           , .cmpi64 (R "s_asg") .eq (R "ltk") (R "tk_asg")
                                                                           , .ori1 (R "s_ca") (R "s_col") (R "s_asg")
                                                                           , .selectI64 (R "slv") (R "s_ca") (R "c1") (R "c0")
                                                                           ])
                                                                      ]
                                                                      (R "slv")
                                                                      []
                                                                      (R "c1")
                                                                  , .ops [ .cmpi64 (R "go_lf") .eq (R "stop_lf") (R "c0") ]
                                                                  , .ifI64 (R "nlfh") (R "go_lf")
                                                                      [ .ops
                                                                          (shLoadArrE (R "lptk") SH_TOK_KIND (R "lp0") 740 ++
                                                                           [ .cmpi64 (R "lis_lp") .eq (R "lptk") (R "tk_lp") ])
                                                                      , .ifI64 (R "lp_lf") (R "lis_lp")
                                                                          [ .ops
                                                                              ([ .addi64 (R "lp0_1") (R "lp0") (R "c1") ] ++
                                                                               eStoreH EH_POS (R "lp0_1") 744)
                                                                          , .whileStmts "lgb" [R "blfh", R "c1"]
                                                                              [R "lgh", R "lggo"]
                                                                              [ .cmpi64 (R "lgg1") .eq (R "lggo") (R "c1") ]
                                                                              (R "lgg1")
                                                                              [R "blgh", R "blggo"]
                                                                              [ .ops
                                                                                  (eLoadH (R "lgp") EH_POS 748 ++
                                                                                   [ .cmpi64 (R "has_lgp") .ult (R "lgp") (R "tend") ])
                                                                              , .ifI64 (R "stop_lgb") (R "has_lgp")
                                                                                  [ .ops
                                                                                      (shLoadArrE (R "lgtk") SH_TOK_KIND (R "lgp") 752 ++
                                                                                       [ .cmpi64 (R "gs1") .eq (R "lgtk") (R "tk_col")
                                                                                       , .cmpi64 (R "gs2") .eq (R "lgtk") (R "tk_rp")
                                                                                       , .ori1 (R "gst") (R "gs1") (R "gs2")
                                                                                       , .selectI64 (R "gsv") (R "gst") (R "c1") (R "c0")
                                                                                       ])
                                                                                  ]
                                                                                  (R "gsv")
                                                                                  []
                                                                                  (R "c1")
                                                                              , .ops [ .cmpi64 (R "cont_lgb") .eq (R "stop_lgb") (R "c0") ]
                                                                              , .ifI64 (R "nlgh") (R "cont_lgb")
                                                                                  [ .ops
                                                                                      [ .callI64 (R "lgpat") "tlean_sh_parse_pat_atom" [R "heap", R "sbuf", R "ebuf"]
                                                                                      , .callI64 (R "lgnd") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "lgpat", R "blgh", R "c0"]
                                                                                      ]
                                                                                  ]
                                                                                  (R "lgnd")
                                                                                  [ .ops
                                                                                      ([ .callI64 (R "sk_lgrp") "tlean_sh_skip_ty_until" [R "heap", R "ebuf", R "tk_rp", R "tk_rp", R "tk_rp"] ] ++
                                                                                       eLoadH (R "lgrp") EH_POS 756 ++
                                                                                       [ .addi64 (R "lgrp1") (R "lgrp") (R "c1") ] ++
                                                                                       eStoreH EH_POS (R "lgrp1") 760)
                                                                                  ]
                                                                                  (R "blgh")
                                                                              , .ops [ .selectI64 (R "nlggo") (R "cont_lgb") (R "c1") (R "c0") ]
                                                                              ]
                                                                              [R "nlgh", R "nlggo"]
                                                                          ]
                                                                          (.proj "lgb" 0)
                                                                          [ .ops
                                                                              [ .callI64 (R "lfp_p") "tlean_sh_parse_pat_atom" [R "heap", R "sbuf", R "ebuf"]
                                                                              , .callI64 (R "lfp_n") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "lfp_p", R "blfh", R "c0"]
                                                                              ]
                                                                          ]
                                                                          (R "lfp_n")
                                                                      ]
                                                                      (R "lp_lf")
                                                                      []
                                                                      (R "blfh")
                                                                  , .ops [ .selectI64 (R "nlfgo") (R "go_lf") (R "c1") (R "c0") ]
                                                                  ]
                                                                  [R "nlfh", R "nlfh", R "nlfgo"]
                                                              , .ops
                                                                  (shLoadArrE (R "let_col") SH_TOK_COL (R "pos") 340 ++
                                                                   eLoadH (R "old_mc_let") EH_MIN_COL 344 ++
                                                                   [ .addi64 (R "let_mc") (R "let_col") (R "c1")
                                                                   , .callI64 (R "sk_lasg") "tlean_sh_skip_ty_until" [R "heap", R "ebuf", R "tk_asg", R "tk_asg", R "tk_asg"]
                                                                   ])
                                                              , .ops
                                                                  (eLoadH (R "plasg") EH_POS 268 ++
                                                                   [ .addi64 (R "plasg1") (R "plasg") (R "c1") ] ++
                                                                   eStoreH EH_POS (R "plasg1") 272 ++
                                                                   eStoreH EH_MIN_COL (R "let_mc") 348 ++
                                                                   [ .callI64 (R "lval0") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"] ] ++
                                                                   eStoreH EH_MIN_COL (R "old_mc_let") 352)
                                                              -- Wrap lval0 in local fn params (already reversed in lfp)
                                                              , .whileStmts "lw" [(.proj "lfp" 0), R "lval0"]
                                                                  [R "wc", R "wv"]
                                                                  [ .cmpi64 (R "wnz") .ugt (R "wc") (R "c0") ]
                                                                  (R "wnz")
                                                                  [R "bwc", R "bwv"]
                                                                  [ .ops
                                                                      (eLoadField (R "wp") E_AST_OFF 4 (R "bwc") 1 275 ++
                                                                       eLoadField (R "wn") E_AST_OFF 4 (R "bwc") 2 282 ++
                                                                       [ .callI64 (R "nwv") "tlean_sh_mk_ast" [R "ebuf", R "ea_fun", R "wp", R "bwv", R "c0"] ])
                                                                  ]
                                                                  [R "wn", R "nwv"]
                                                              , .ops
                                                                  [ .callI64 (R "lbody") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"]
                                                                  , .callI64 (R "alet") "tlean_sh_mk_ast" [R "ebuf", R "ea_let", R "lpat", (.proj "lw" 1), R "lbody"]
                                                                  ]
                                                              ]
                                                              (R "alet")
                                                              -- fun p1 p2 ... => body
                                                              [ .ifI64 (R "id_r5") (R "is_fun")
                                                                  [ .whileStmts "fp" [R "c0", R "c1"]
                                                                      [R "fph", R "fpgo"]
                                                                      [ .cmpi64 (R "fpg1") .eq (R "fpgo") (R "c1") ]
                                                                      (R "fpg1")
                                                                      [R "bfph", R "bfpgo"]
                                                                      [ .ops
                                                                          (eLoadH (R "fp0") EH_POS 284 ++
                                                                           [ .cmpi64 (R "has_fp0") .ult (R "fp0") (R "tend") ])
                                                                      , .ifI64 (R "stop_fp") (R "has_fp0")
                                                                          [ .ops
                                                                              (shLoadArrE (R "ftk") SH_TOK_KIND (R "fp0") 288 ++
                                                                               [ .cmpi64 (R "is_fat") .eq (R "ftk") (R "tk_fat")
                                                                               , .selectI64 (R "sfpv") (R "is_fat") (R "c1") (R "c0")
                                                                               ])
                                                                          ]
                                                                          (R "sfpv")
                                                                          []
                                                                          (R "c1")
                                                                      , .ops [ .cmpi64 (R "go_fp") .eq (R "stop_fp") (R "c0") ]
                                                                      , .ifI64 (R "nfph") (R "go_fp")
                                                                          [ .ops
                                                                              [ .callI64 (R "fpp") "tlean_sh_parse_pat_atom" [R "heap", R "sbuf", R "ebuf"]
                                                                              , .callI64 (R "fpn") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "fpp", R "bfph", R "c0"]
                                                                              ]
                                                                          ]
                                                                          (R "fpn")
                                                                          [ .ops
                                                                              ([ .addi64 (R "fp0n") (R "fp0") (R "c1") ] ++
                                                                               eStoreH EH_POS (R "fp0n") 292)
                                                                          ]
                                                                          (R "bfph")
                                                                      , .ops [ .selectI64 (R "nfpgo") (R "go_fp") (R "c1") (R "c0") ]
                                                                      ]
                                                                      [R "nfph", R "nfpgo"]
                                                                  , .ops [ .callI64 (R "fbody") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"] ]
                                                                  , .whileStmts "fw" [(.proj "fp" 0), R "fbody"]
                                                                      [R "fwc", R "fwv"]
                                                                      [ .cmpi64 (R "fwnz") .ugt (R "fwc") (R "c0") ]
                                                                      (R "fwnz")
                                                                      [R "bfwc", R "bfwv"]
                                                                      [ .ops
                                                                          (eLoadField (R "fwp") E_AST_OFF 4 (R "bfwc") 1 295 ++
                                                                           eLoadField (R "fwn") E_AST_OFF 4 (R "bfwc") 2 302 ++
                                                                           [ .callI64 (R "nfwv") "tlean_sh_mk_ast" [R "ebuf", R "ea_fun", R "fwp", R "bfwv", R "c0"] ])
                                                                      ]
                                                                      [R "fwn", R "nfwv"]
                                                                  ]
                                                                  (.proj "fw" 1)
                                                                  -- match scrut with | pat => rhs ...
                                                                  [ .ifI64 (R "id_r6") (R "is_mat")
                                                                      [ .ops
                                                                          (eLoadH (R "mat_mc") EH_MIN_COL 710 ++
                                                                           [ .callI64 (R "mscr") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"] ] ++
                                                                           eLoadH (R "pw0") EH_POS 304 ++
                                                                           [ .addi64 (R "pw0n") (R "pw0") (R "c1") ] ++
                                                                           eStoreH EH_POS (R "pw0n") 308)
                                                                      , .whileStmts "ma" [R "c0", R "c0", R "c1"]
                                                                          [R "mh", R "mt", R "mgo"]
                                                                          [ .cmpi64 (R "mg1") .eq (R "mgo") (R "c1") ]
                                                                          (R "mg1")
                                                                          [R "bmh", R "bmt", R "bmgo"]
                                                                          [ .ops
                                                                              (eLoadH (R "mp0") EH_POS 312 ++
                                                                               [ .cmpi64 (R "has_mp0") .ult (R "mp0") (R "tend") ])
                                                                          , .ifI64 (R "do_arm") (R "has_mp0")
                                                                              [ .ops
                                                                                  (shLoadArrE (R "mtk") SH_TOK_KIND (R "mp0") 316 ++
                                                                                   shLoadArrE (R "mcol") SH_TOK_COL (R "mp0") 714 ++
                                                                                   [ .cmpi64 (R "is_mp") .eq (R "mtk") (R "tk_pipe")
                                                                                   , .cmpi64 (R "mc_bad") .ult (R "mcol") (R "mat_mc")
                                                                                   , .selectI64 (R "mc_ok64") (R "mc_bad") (R "c0") (R "c1")
                                                                                   , .cmpi64 (R "mc_ok") .eq (R "mc_ok64") (R "c1")
                                                                                   , .andi1 (R "is_mpc") (R "is_mp") (R "mc_ok")
                                                                                   , .selectI64 (R "dav") (R "is_mpc") (R "c1") (R "c0")
                                                                                   ])
                                                                              ]
                                                                              (R "dav")
                                                                              []
                                                                              (R "c0")
                                                                          , .ops [ .cmpi64 (R "cont_ma") .eq (R "do_arm") (R "c1") ]
                                                                          , .ifI64 (R "nmh") (R "cont_ma")
                                                                              [ .ops
                                                                                  (shLoadArrE (R "mcol_arm") SH_TOK_COL (R "mp0") 718 ++
                                                                                   [ .addi64 (R "mcol_rhs") (R "mcol_arm") (R "c1")
                                                                                   , .addi64 (R "mp1") (R "mp0") (R "c1")
                                                                                   ] ++
                                                                                   eStoreH EH_POS (R "mp1") 320 ++
                                                                                   [ .callI64 (R "mpat") "tlean_sh_parse_pat" [R "heap", R "sbuf", R "ebuf"] ] ++
                                                                                   eLoadH (R "pfat") EH_POS 324 ++
                                                                                   [ .addi64 (R "pfat1") (R "pfat") (R "c1") ] ++
                                                                                   eStoreH EH_POS (R "pfat1") 328 ++
                                                                                   eStoreH EH_MIN_COL (R "mcol_rhs") 722 ++
                                                                                   [ .callI64 (R "mrhs") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"] ] ++
                                                                                   eStoreH EH_MIN_COL (R "mat_mc") 726 ++
                                                                                   [ .callI64 (R "marm") "tlean_sh_mk_ast" [R "ebuf", R "ea_arm", R "mpat", R "mrhs", R "c0"]
                                                                                   , .callI64 (R "mnd") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "marm", R "c0", R "c0"]
                                                                                   , .cmpi64 (R "m_emp") .eq (R "bmh") (R "c0")
                                                                                   ])
                                                                              , .ifI64 (R "mh_s") (R "m_emp")
                                                                                  []
                                                                                  (R "mnd")
                                                                                  [ .ops (eStoreField E_AST_OFF 4 (R "bmt") 2 0 (R "mnd") 332) ]
                                                                                  (R "bmh")
                                                                              ]
                                                                              (R "mh_s")
                                                                              []
                                                                              (R "bmh")
                                                                          , .ops
                                                                              [ .cmpi64 (R "mt_z") .eq (R "bmt") (R "c0")
                                                                              , .andi1 (R "m_sf") (R "cont_ma") (R "mt_z")
                                                                              ]
                                                                          , .ifI64 (R "nmt") (R "m_sf")
                                                                              []
                                                                              (R "nmh")
                                                                              [ .ifI64 (R "nmt_e") (R "cont_ma")
                                                                                  [ .ops
                                                                                      (eLoadField (R "mnx") E_AST_OFF 4 (R "bmt") 2 336 ++
                                                                                       [ .cmpi64 (R "hmnx") .ugt (R "mnx") (R "c0")
                                                                                       , .selectI64 (R "nmtv") (R "hmnx") (R "mnx") (R "bmt")
                                                                                       ])
                                                                                  ]
                                                                                  (R "nmtv")
                                                                                  []
                                                                                  (R "bmt")
                                                                              ]
                                                                              (R "nmt_e")
                                                                          , .ops [ .selectI64 (R "nmgo") (R "cont_ma") (R "c1") (R "c0") ]
                                                                          ]
                                                                          [R "nmh", R "nmt", R "nmgo"]
                                                                      , .ops [ .callI64 (R "amat") "tlean_sh_mk_ast" [R "ebuf", R "ea_match", R "mscr", (.proj "ma" 0), R "c0"] ]
                                                                      ]
                                                                      (R "amat")
                                                                      -- Regular variable ident
                                                                      [ .ops [ .callI64 (R "avar") "tlean_sh_mk_ast" [R "ebuf", R "ea_var", R "ih", R "c0", R "c0"] ] ]
                                                                      (R "avar")
                                                                  ]
                                                                  (R "id_r6")
                                                              ]
                                                              (R "id_r5")
                                                          ]
                                                          (R "id_r4")
                                                      ]
                                                      (R "id_r3")
                                                  ]
                                                  (R "id_r2")
                                              ]
                                              (R "id_r")
                                              []
                                              (R "c0")
                                          ]
                                          (R "a9")
                                      ]
                                      (R "a8")
                                  ]
                                  (R "a7")
                              ]
                              (R "a6")
                          ]
                          (R "a5")
                      ]
                      (R "a4")
                  ]
                  (R "a3")
              ]
              (R "a2")
          ]
          (R "a1")
          []
          (R "c0")
      -- Loop over trailing `.field` or `.1`/`.2` projections
      , .whileStmts "pr" [R "base_ast", R "c1"]
          [R "past", R "pgo"]
          [ .cmpi64 (R "pg1") .eq (R "pgo") (R "c1") ]
          (R "pg1")
          [R "bpast", R "bpgo"]
          [ .ops
              (eLoadH (R "pp") EH_POS 350 ++
               [ .addi64 (R "pp1") (R "pp") (R "c1")
               , .addi64 (R "pp2") (R "pp") (R "c2")
               , .cmpi64 (R "has_p1") .ult (R "pp1") (R "tend")
               ])
          , .ifI64 (R "is_pd") (R "has_p1")
              [ .ops
                  (shLoadArrE (R "ptk0") SH_TOK_KIND (R "pp") 354 ++
                   shLoadArrE (R "ptk1") SH_TOK_KIND (R "pp1") 358 ++
                   shLoadArrE (R "doff") SH_TOK_OFF (R "pp") 730 ++
                   [ .cmpi64 (R "k0d") .eq (R "ptk0") (R "tk_dot")
                   , .cmpi64 (R "k1i") .eq (R "ptk1") (R "tk_id")
                   , .cmpi64 (R "k1n") .eq (R "ptk1") (R "tk_nat")
                   , .ori1 (R "k1in") (R "k1i") (R "k1n")
                   , .cmpi64 (R "doff_nz") .ugt (R "doff") (R "c0")
                   , .andi1 (R "chk_ws") (R "k0d") (R "doff_nz")
                   ])
              , .ifI64 (R "no_ws") (R "chk_ws")
                  [ .ops
                      ([ .subi64 (R "doff_m1") (R "doff") (R "c1") ] ++
                       shLoadByteE (R "pb_ws") (R "sbuf") (R "doff_m1") 734 ++
                       [ .constI64 (R "c32w") 32
                       , .constI64 (R "c9w") 9
                       , .constI64 (R "c10w") 10
                       , .constI64 (R "c13w") 13
                       , .cmpi64 (R "w0") .eq (R "pb_ws") (R "c32w")
                       , .cmpi64 (R "w1") .eq (R "pb_ws") (R "c9w")
                       , .cmpi64 (R "w2") .eq (R "pb_ws") (R "c10w")
                       , .cmpi64 (R "w3") .eq (R "pb_ws") (R "c13w")
                       , .ori1 (R "w01") (R "w0") (R "w1")
                       , .ori1 (R "w23") (R "w2") (R "w3")
                       , .ori1 (R "is_ws") (R "w01") (R "w23")
                       , .selectI64 (R "nwv") (R "is_ws") (R "c0") (R "c1")
                       ])
                  ]
                  (R "nwv")
                  []
                  (R "c0")
              , .ops
                  [ .cmpi64 (R "no_ws1") .eq (R "no_ws") (R "c1")
                  , .andi1 (R "pdok0") (R "k0d") (R "k1in")
                  , .andi1 (R "pdok") (R "pdok0") (R "no_ws1")
                  , .selectI64 (R "pdv") (R "pdok") (R "c1") (R "c0")
                  ]
              ]
              (R "pdv")
              []
              (R "c0")
          , .ops [ .cmpi64 (R "do_pd") .eq (R "is_pd") (R "c1") ]
          , .ifI64 (R "npast") (R "do_pd")
              [ .ops
                  (shLoadArrE (R "ptk1b") SH_TOK_KIND (R "pp1") 362 ++
                   shLoadArrE (R "poff1") SH_TOK_OFF (R "pp1") 366 ++
                   shLoadArrE (R "plen1") SH_TOK_LEN (R "pp1") 370 ++
                   eStoreH EH_POS (R "pp2") 374 ++
                   [ .cmpi64 (R "is_pnat") .eq (R "ptk1b") (R "tk_nat") ])
              , .ifI64 (R "npv") (R "is_pnat")
                  [ .ops [ .callI64 (R "pnat_a") "tlean_sh_mk_ast" [R "ebuf", R "ea_proj", R "bpast", R "poff1", R "c0"] ] ]
                  (R "pnat_a")
                  [ .ops
                      ([ .callI64 (R "fh_p") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "pp1"] ] ++
                       eLoadField (R "bk") E_AST_OFF 4 (R "bpast") 0 378 ++
                       eLoadField (R "ba") E_AST_OFF 4 (R "bpast") 1 385 ++
                       eLoadField (R "bb") E_AST_OFF 4 (R "bpast") 2 392 ++
                       [ .cmpi64 (R "b_is_v") .eq (R "bk") (R "ea_var") ])
                  , .ifI64 (R "pid_a") (R "b_is_v")
                      [ .ops
                          [ .cmpi64 (R "has_qh") .ugt (R "bb") (R "c0")
                          , .selectI64 (R "base_h") (R "has_qh") (R "bb") (R "ba")
                          , .mulI64 (R "qh0") (R "base_h") (R "c131")
                          , .addi64 (R "qh1") (R "qh0") (R "c46")
                          , .callI64 (R "nqh") "tlean_sh_hash_slice_from" [R "sbuf", R "poff1", R "plen1", R "qh1"]
                          , .callI64 (R "cq_idx") "tlean_sh_lookup_ctor" [R "heap", R "nqh", R "c1"]
                          , .callI64 (R "df_idx") "tlean_sh_lookup_def" [R "heap", R "nqh"]
                          , .constI64 (R "neg1p") 18446744073709551615
                          , .cmpi64 (R "cq_n1") .eq (R "cq_idx") (R "neg1p")
                          , .cmpi64 (R "df_n1") .eq (R "df_idx") (R "neg1p")
                          , .constI64 (R "hb_lr") (shHashBytes [76, 105, 115, 116, 46, 114, 97, 110, 103, 101])
                          , .constI64 (R "hb_lrep") (shHashBytes [76, 105, 115, 116, 46, 114, 101, 112, 108, 105, 99, 97, 116, 101])
                          , .constI64 (R "hb_lz") (shHashBytes [76, 105, 115, 116, 46, 122, 105, 112])
                          , .constI64 (R "hb_lm") (shHashBytes [76, 105, 115, 116, 46, 109, 97, 112])
                          , .constI64 (R "hb_lf") (shHashBytes [76, 105, 115, 116, 46, 102, 111, 108, 100, 108])
                          , .constI64 (R "hb_ll") (shHashBytes [76, 105, 115, 116, 46, 108, 101, 110, 103, 116, 104])
                          , .constI64 (R "hb_le") (shHashBytes [76, 105, 115, 116, 46, 105, 115, 69, 109, 112, 116, 121])
                          , .constI64 (R "hb_si") (shHashBytes [83, 116, 114, 105, 110, 103, 46, 105, 110, 116, 101, 114, 99, 97, 108, 97, 116, 101])
                          , .constI64 (R "hb_pf") (shHashBytes [80, 114, 111, 100, 46, 102, 115, 116])
                          , .constI64 (R "hb_ps") (shHashBytes [80, 114, 111, 100, 46, 115, 110, 100])
                          , .constI64 (R "hb_ns") (shHashBytes [78, 97, 116, 46, 115, 117, 99, 99])
                          , .cmpi64 (R "qb0") .eq (R "nqh") (R "hb_lr")
                          , .cmpi64 (R "qb1") .eq (R "nqh") (R "hb_lrep")
                          , .cmpi64 (R "qb2") .eq (R "nqh") (R "hb_lz")
                          , .cmpi64 (R "qb3") .eq (R "nqh") (R "hb_lm")
                          , .cmpi64 (R "qb4") .eq (R "nqh") (R "hb_lf")
                          , .cmpi64 (R "qb5") .eq (R "nqh") (R "hb_ll")
                          , .cmpi64 (R "qb6") .eq (R "nqh") (R "hb_le")
                          , .cmpi64 (R "qb7") .eq (R "nqh") (R "hb_si")
                          , .cmpi64 (R "qb8") .eq (R "nqh") (R "hb_pf")
                          , .cmpi64 (R "qb9") .eq (R "nqh") (R "hb_ps")
                          , .cmpi64 (R "qb10") .eq (R "nqh") (R "hb_ns")
                          , .ori1 (R "q01") (R "qb0") (R "qb1")
                          , .ori1 (R "q23") (R "qb2") (R "qb3")
                          , .ori1 (R "q45") (R "qb4") (R "qb5")
                          , .ori1 (R "q67") (R "qb6") (R "qb7")
                          , .ori1 (R "q89") (R "qb8") (R "qb9")
                          , .ori1 (R "q03") (R "q01") (R "q23")
                          , .ori1 (R "q47") (R "q45") (R "q67")
                          , .ori1 (R "q80") (R "q89") (R "qb10")
                          , .ori1 (R "q07") (R "q03") (R "q47")
                          , .ori1 (R "is_qb") (R "q07") (R "q80")
                          , .selectI64 (R "cq_ok64") (R "cq_n1") (R "c0") (R "c1")
                          , .cmpi64 (R "cq_ok") .eq (R "cq_ok64") (R "c1")
                          , .selectI64 (R "df_ok64") (R "df_n1") (R "c0") (R "c1")
                          , .cmpi64 (R "df_ok") .eq (R "df_ok64") (R "c1")
                          , .ori1 (R "df_or_qb") (R "df_ok") (R "is_qb")
                          ]
                      , .ifI64 (R "qres") (R "cq_ok")
                          [ .ops [ .callI64 (R "qca") "tlean_sh_mk_ast" [R "ebuf", R "ea_var", R "fh_p", R "nqh", R "c0"] ] ]
                          (R "qca")
                          [ .ifI64 (R "dres") (R "df_or_qb")
                              [ .ops [ .callI64 (R "qda") "tlean_sh_mk_ast" [R "ebuf", R "ea_var", R "nqh", R "nqh", R "c0"] ] ]
                              (R "qda")
                              [ .ops [ .callI64 (R "qpa") "tlean_sh_mk_ast" [R "ebuf", R "ea_proj", R "bpast", R "fh_p", R "c0"] ] ]
                              (R "qpa")
                          ]
                          (R "dres")
                      ]
                      (R "qres")
                      [ .ops [ .callI64 (R "p_fld") "tlean_sh_mk_ast" [R "ebuf", R "ea_proj", R "bpast", R "fh_p", R "c0"] ] ]
                      (R "p_fld")
                  ]
                  (R "pid_a")
              ]
              (R "npv")
              []
              (R "bpast")
          , .ops [ .selectI64 (R "npgo") (R "do_pd") (R "c1") (R "c0") ]
          ]
          [R "npast", R "npgo"]
      , .ops [ .addi64 (R "out_ast") (.proj "pr" 0) (R "c0") ]
      ]
  }

/-- `@tlean_sh_parse_app(%heap, %sbuf, %ebuf) -> i64` -/
def lowerShParseApp : MLIRFunc :=
  { name := "tlean_sh_parse_app"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "tk_id") SH_TK_IDENT
           , .constI64 (R "tk_nat") SH_TK_NAT
           , .constI64 (R "tk_str") SH_TK_STR
           , .constI64 (R "tk_sstr") SH_TK_SSTR
           , .constI64 (R "tk_char") SH_TK_CHAR
           , .constI64 (R "tk_lp") SH_TK_LPAREN
           , .constI64 (R "tk_lb") SH_TK_LBRACK
           , .constI64 (R "tk_lc") SH_TK_LBRACE
           , .constI64 (R "tk_dot") SH_TK_DOT
           , .constI64 (R "tk_bang") SH_TK_BANG
           , .constI64 (R "ea_app") EA_APP
           ] ++
           eLoadH (R "tend") EH_TEND 10 ++
           [ .callI64 (R "fn0") "tlean_sh_parse_atom" [R "heap", R "sbuf", R "ebuf"] ])
      , .whileStmts "ap" [R "fn0", R "c1"]
          [R "fn", R "ago"]
          [ .cmpi64 (R "ag1") .eq (R "ago") (R "c1") ]
          (R "ag1")
          [R "bfn", R "bago"]
          [ .ops
              (eLoadH (R "pos") EH_POS 20 ++
               [ .cmpi64 (R "has") .ult (R "pos") (R "tend") ])
          , .ifI64 (R "can_arg") (R "has")
              [ .ops
                  (shLoadArrE (R "tk") SH_TOK_KIND (R "pos") 30 ++
                   eLoadH (R "min_col") EH_MIN_COL 34 ++
                   shLoadArrE (R "tcol") SH_TOK_COL (R "pos") 38 ++
                   [ .constI64 (R "tk_asg") SH_TK_ASSIGN
                   , .addi64 (R "pos1") (R "pos") (R "c1")
                   , .cmpi64 (R "has_p1") .ult (R "pos1") (R "tend")
                   , .cmpi64 (R "col_bad") .ult (R "tcol") (R "min_col")
                   , .selectI64 (R "col_ok64") (R "col_bad") (R "c0") (R "c1")
                   , .cmpi64 (R "col_ok") .eq (R "col_ok64") (R "c1")
                   , .cmpi64 (R "k0") .eq (R "tk") (R "tk_nat")
                   , .cmpi64 (R "k1") .eq (R "tk") (R "tk_str")
                   , .cmpi64 (R "k2") .eq (R "tk") (R "tk_sstr")
                   , .cmpi64 (R "k3") .eq (R "tk") (R "tk_char")
                   , .cmpi64 (R "k4") .eq (R "tk") (R "tk_lp")
                   , .cmpi64 (R "k5") .eq (R "tk") (R "tk_lb")
                   , .cmpi64 (R "k6") .eq (R "tk") (R "tk_lc")
                   , .cmpi64 (R "k7") .eq (R "tk") (R "tk_dot")
                   , .cmpi64 (R "k8") .eq (R "tk") (R "tk_bang")
                   , .cmpi64 (R "is_id") .eq (R "tk") (R "tk_id")
                   , .ori1 (R "o0") (R "k0") (R "k1")
                   , .ori1 (R "o1") (R "k2") (R "k3")
                   , .ori1 (R "o2") (R "k4") (R "k5")
                   , .ori1 (R "o3") (R "k6") (R "k7")
                   , .ori1 (R "a0") (R "o0") (R "o1")
                   , .ori1 (R "a1") (R "o2") (R "o3")
                   , .ori1 (R "b0") (R "a0") (R "a1")
                   , .ori1 (R "b1") (R "b0") (R "k8")
                   , .callI64 (R "kw_s") "tlean_sh_is_kw_stop" [R "heap", R "sbuf", R "pos"]
                   , .cmpi64 (R "not_kw") .eq (R "kw_s") (R "c0")
                   ])
              , .ifI64 (R "not_asg") (R "has_p1")
                  [ .ops
                      (shLoadArrE (R "tk_p1") SH_TOK_KIND (R "pos1") 42 ++
                       [ .cmpi64 (R "is_asg1") .eq (R "tk_p1") (R "tk_asg")
                       , .selectI64 (R "nasg_v") (R "is_asg1") (R "c0") (R "c1")
                       ])
                  ]
                  (R "nasg_v")
                  []
                  (R "c1")
              , .ops
                  [ .cmpi64 (R "not_asg1") .eq (R "not_asg") (R "c1")
                  , .andi1 (R "id_ok0") (R "is_id") (R "not_kw")
                  , .andi1 (R "id_ok") (R "id_ok0") (R "not_asg1")
                  , .ori1 (R "ok0") (R "b1") (R "id_ok")
                  , .andi1 (R "ok") (R "ok0") (R "col_ok")
                  , .selectI64 (R "cv") (R "ok") (R "c1") (R "c0")
                  ]
              ]
              (R "cv")
              []
              (R "c0")
          , .ops [ .cmpi64 (R "do_ap") .eq (R "can_arg") (R "c1") ]
          , .ifI64 (R "nfn") (R "do_ap")
              [ .ops
                  [ .callI64 (R "arg") "tlean_sh_parse_atom" [R "heap", R "sbuf", R "ebuf"]
                  , .callI64 (R "apv") "tlean_sh_mk_ast" [R "ebuf", R "ea_app", R "bfn", R "arg", R "c0"]
                  ]
              ]
              (R "apv")
              []
              (R "bfn")
          , .ops [ .selectI64 (R "nago") (R "do_ap") (R "c1") (R "c0") ]
          ]
          [R "nfn", R "nago"]
      , .ops [ .addi64 (R "res") (.proj "ap" 0) (R "c0") ]
      ]
  }

/-- `@tlean_sh_bin_prec(%tk) -> i64` (`0` if not binary op) -/
def lowerShBinPrec : MLIRFunc :=
  { name := "tlean_sh_bin_prec"
    params := [(R "tk", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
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
          , .constI64 (R "tk_or") SH_TK_OR
          , .constI64 (R "tk_and") SH_TK_AND
          , .constI64 (R "tk_eqeq") SH_TK_EQEQ
          , .constI64 (R "tk_ne") SH_TK_NE
          , .constI64 (R "tk_lt") SH_TK_LT
          , .constI64 (R "tk_le") SH_TK_LE
          , .constI64 (R "tk_gt") SH_TK_GT
          , .constI64 (R "tk_ge") SH_TK_GE
          , .constI64 (R "tk_cns") SH_TK_CONS
          , .constI64 (R "tk_app") SH_TK_APPEND
          , .constI64 (R "tk_pl") SH_TK_PLUS
          , .constI64 (R "tk_mn") SH_TK_MINUS
          , .constI64 (R "tk_st") SH_TK_STAR
          , .constI64 (R "tk_sl") SH_TK_SLASH
          , .constI64 (R "tk_md") SH_TK_MOD
          , .cmpi64 (R "p1") .eq (R "tk") (R "tk_or")
          , .cmpi64 (R "p2") .eq (R "tk") (R "tk_and")
          , .cmpi64 (R "c_ee") .eq (R "tk") (R "tk_eqeq")
          , .cmpi64 (R "c_ne") .eq (R "tk") (R "tk_ne")
          , .cmpi64 (R "c_lt") .eq (R "tk") (R "tk_lt")
          , .cmpi64 (R "c_le") .eq (R "tk") (R "tk_le")
          , .cmpi64 (R "c_gt") .eq (R "tk") (R "tk_gt")
          , .cmpi64 (R "c_ge") .eq (R "tk") (R "tk_ge")
          , .ori1 (R "c3a") (R "c_ee") (R "c_ne")
          , .ori1 (R "c3b") (R "c_lt") (R "c_le")
          , .ori1 (R "c3c") (R "c_gt") (R "c_ge")
          , .ori1 (R "c3ab") (R "c3a") (R "c3b")
          , .ori1 (R "p3") (R "c3ab") (R "c3c")
          , .cmpi64 (R "p4") .eq (R "tk") (R "tk_cns")
          , .cmpi64 (R "p5") .eq (R "tk") (R "tk_app")
          , .cmpi64 (R "c_pl") .eq (R "tk") (R "tk_pl")
          , .cmpi64 (R "c_mn") .eq (R "tk") (R "tk_mn")
          , .ori1 (R "p6") (R "c_pl") (R "c_mn")
          , .cmpi64 (R "c_st") .eq (R "tk") (R "tk_st")
          , .cmpi64 (R "c_sl") .eq (R "tk") (R "tk_sl")
          , .cmpi64 (R "c_md") .eq (R "tk") (R "tk_md")
          , .ori1 (R "c7a") (R "c_st") (R "c_sl")
          , .ori1 (R "p7") (R "c7a") (R "c_md")
          , .selectI64 (R "r7") (R "p7") (R "c7") (R "c0")
          , .selectI64 (R "r6") (R "p6") (R "c6") (R "r7")
          , .selectI64 (R "r5") (R "p5") (R "c5") (R "r6")
          , .selectI64 (R "r4") (R "p4") (R "c4") (R "r5")
          , .selectI64 (R "r3") (R "p3") (R "c3") (R "r4")
          , .selectI64 (R "r2") (R "p2") (R "c2") (R "r3")
          , .selectI64 (R "res") (R "p1") (R "c1") (R "r2")
          ]
      ]
  }

/-- `@tlean_sh_parse_bin(%heap, %sbuf, %ebuf, %min_p) -> i64` -/
def lowerShParseBin : MLIRFunc :=
  { name := "tlean_sh_parse_bin"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr), (R "min_p", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "tk_cns") SH_TK_CONS
           , .constI64 (R "ea_bin") EA_BIN
           ] ++
           eLoadH (R "tend") EH_TEND 10 ++
           [ .callI64 (R "lhs0") "tlean_sh_parse_app" [R "heap", R "sbuf", R "ebuf"] ])
      , .whileStmts "bn" [R "lhs0", R "c1"]
          [R "lhs", R "bgo"]
          [ .cmpi64 (R "bg1") .eq (R "bgo") (R "c1") ]
          (R "bg1")
          [R "blhs", R "bbgo"]
          [ .ops
              (eLoadH (R "pos") EH_POS 20 ++
               [ .cmpi64 (R "has") .ult (R "pos") (R "tend") ])
          , .ifI64 (R "do_op") (R "has")
              [ .ops
                  (shLoadArrE (R "tk") SH_TOK_KIND (R "pos") 30 ++
                   eLoadH (R "min_col") EH_MIN_COL 34 ++
                   shLoadArrE (R "tcol") SH_TOK_COL (R "pos") 38 ++
                   [ .cmpi64 (R "col_bad") .ult (R "tcol") (R "min_col")
                   , .selectI64 (R "col_ok64") (R "col_bad") (R "c0") (R "c1")
                   , .cmpi64 (R "col_ok") .eq (R "col_ok64") (R "c1")
                   , .callI64 (R "pr") "tlean_sh_bin_prec" [R "tk"]
                   , .cmpi64 (R "p_nz") .ugt (R "pr") (R "c0")
                   , .cmpi64 (R "p_ge") .ult (R "pr") (R "min_p")
                   , .selectI64 (R "ge64") (R "p_ge") (R "c0") (R "c1")
                   , .cmpi64 (R "ge1") .eq (R "ge64") (R "c1")
                   , .andi1 (R "ok0") (R "p_nz") (R "ge1")
                   , .andi1 (R "ok") (R "ok0") (R "col_ok")
                   , .selectI64 (R "ov") (R "ok") (R "c1") (R "c0")
                   ])
              ]
              (R "ov")
              []
              (R "c0")
          , .ops [ .cmpi64 (R "cont") .eq (R "do_op") (R "c1") ]
          , .ifI64 (R "nlhs") (R "cont")
              [ .ops
                  (shLoadArrE (R "otk") SH_TOK_KIND (R "pos") 40 ++
                   [ .callI64 (R "opr") "tlean_sh_bin_prec" [R "otk"]
                   , .cmpi64 (R "is_rassoc") .eq (R "otk") (R "tk_cns")
                   , .addi64 (R "opr1") (R "opr") (R "c1")
                   , .selectI64 (R "nxt_p") (R "is_rassoc") (R "opr") (R "opr1")
                   , .addi64 (R "pos1") (R "pos") (R "c1")
                   ] ++
                   eStoreH EH_POS (R "pos1") 50 ++
                   [ .callI64 (R "rhs") "tlean_sh_parse_bin" [R "heap", R "sbuf", R "ebuf", R "nxt_p"]
                   , .callI64 (R "bnode") "tlean_sh_mk_ast" [R "ebuf", R "ea_bin", R "otk", R "blhs", R "rhs"]
                   ])
              ]
              (R "bnode")
              []
              (R "blhs")
          , .ops [ .selectI64 (R "nbgo") (R "cont") (R "c1") (R "c0") ]
          ]
          [R "nlhs", R "nbgo"]
      , .ops [ .addi64 (R "res") (.proj "bn" 0) (R "c0") ]
      ]
  }

/-- `@tlean_sh_parse_expr(%heap, %sbuf, %ebuf) -> i64` -/
def lowerShParseExpr : MLIRFunc :=
  { name := "tlean_sh_parse_expr"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c1") 1
          , .callI64 (R "res") "tlean_sh_parse_bin" [R "heap", R "sbuf", R "ebuf", R "c1"]
          ]
      ]
  }

/-- `@tlean_sh_parse_def(%heap, %sbuf, %ebuf, %def_idx) -> i64` -/
def lowerShParseDef : MLIRFunc :=
  let hArg0 := shHashBytes [95, 95, 109, 48]
  { name := "tlean_sh_parse_def"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr), (R "def_idx", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_ast"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "tk_id") SH_TK_IDENT
           , .constI64 (R "tk_lp") SH_TK_LPAREN
           , .constI64 (R "tk_rp") SH_TK_RPAREN
           , .constI64 (R "tk_col") SH_TK_COLON
           , .constI64 (R "tk_asg") SH_TK_ASSIGN
           , .constI64 (R "tk_pipe") SH_TK_PIPE
           , .constI64 (R "tk_fat") SH_TK_FATARROW
           , .constI64 (R "tk_com") SH_TK_COMMA
           , .constI64 (R "ea_fun") EA_FUN
           , .constI64 (R "ea_var") EA_VAR
           , .constI64 (R "ea_pvar") EA_PAT_VAR
           , .constI64 (R "ea_ppair") EA_PAT_PAIR
           , .constI64 (R "ea_pair") EA_PAIR
           , .constI64 (R "ea_match") EA_MATCH
           , .constI64 (R "ea_arm") EA_ARM
           , .constI64 (R "ea_lcons") EA_LCONS
           , .constI64 (R "h_arg0") hArg0
           ] ++
           shLoadArrE (R "cached") SH_DEF_AST (R "def_idx") 10 ++
           [ .cmpi64 (R "has_c") .ugt (R "cached") (R "c0") ])
      , .ifI64 (R "out_ast") (R "has_c")
          []
          (R "cached")
          [ .ops
              (eLoadH (R "save_pos") EH_POS 20 ++
               eLoadH (R "save_tend") EH_TEND 30 ++
               shLoadArrE (R "ts") SH_DEF_TSTART (R "def_idx") 40 ++
               shLoadArrE (R "te") SH_DEF_TEND (R "def_idx") 50 ++
               [ .addi64 (R "p0") (R "ts") (R "c1") ] ++
               eStoreH EH_POS (R "p0") 60 ++
               eStoreH EH_TEND (R "te") 70 ++
               eStoreH EH_MIN_COL (R "c0") 75)
          -- Collect named parameters until `:`, `:=`, or `|`
          , .whileStmts "dp" [R "c0", R "c1"]
              [R "ph", R "pgo"]
              [ .cmpi64 (R "pg1") .eq (R "pgo") (R "c1") ]
              (R "pg1")
              [R "bph", R "bpgo"]
              [ .ops
                  (eLoadH (R "cp") EH_POS 80 ++
                   [ .cmpi64 (R "clt") .ult (R "cp") (R "te") ])
              , .ifI64 (R "stop_dp") (R "clt")
                  [ .ops
                      (shLoadArrE (R "ctk") SH_TOK_KIND (R "cp") 90 ++
                       [ .cmpi64 (R "s1") .eq (R "ctk") (R "tk_col")
                       , .cmpi64 (R "s2") .eq (R "ctk") (R "tk_asg")
                       , .cmpi64 (R "s3") .eq (R "ctk") (R "tk_pipe")
                       , .ori1 (R "s12") (R "s1") (R "s2")
                       , .ori1 (R "st") (R "s12") (R "s3")
                       , .selectI64 (R "sv") (R "st") (R "c1") (R "c0")
                       ])
                  ]
                  (R "sv")
                  []
                  (R "c1")
              , .ops [ .cmpi64 (R "cont_dp") .eq (R "stop_dp") (R "c0") ]
              , .ifI64 (R "nph") (R "cont_dp")
                  [ .ops
                      (shLoadArrE (R "ptk") SH_TOK_KIND (R "cp") 100 ++
                       [ .cmpi64 (R "is_lp") .eq (R "ptk") (R "tk_lp") ])
                  , .ifI64 (R "lp_ph") (R "is_lp")
                      [ .ops
                          ([ .addi64 (R "cp1") (R "cp") (R "c1") ] ++
                           eStoreH EH_POS (R "cp1") 105)
                      -- Collect idents inside `(a b : T)` or `(p : Reg × MLIRType)`
                      , .whileStmts "gb" [R "bph", R "c1"]
                          [R "gh", R "ggo"]
                          [ .cmpi64 (R "gg1") .eq (R "ggo") (R "c1") ]
                          (R "gg1")
                          [R "bgh", R "bggo"]
                          [ .ops
                              (eLoadH (R "gp") EH_POS 110 ++
                               [ .cmpi64 (R "glt") .ult (R "gp") (R "te") ])
                          , .ifI64 (R "stop_gb") (R "glt")
                              [ .ops
                                  (shLoadArrE (R "gtk") SH_TOK_KIND (R "gp") 115 ++
                                   [ .cmpi64 (R "gs1") .eq (R "gtk") (R "tk_col")
                                   , .cmpi64 (R "gs2") .eq (R "gtk") (R "tk_rp")
                                   , .ori1 (R "gst") (R "gs1") (R "gs2")
                                   , .selectI64 (R "gsv") (R "gst") (R "c1") (R "c0")
                                   ])
                              ]
                              (R "gsv")
                              []
                              (R "c1")
                          , .ops [ .cmpi64 (R "cont_gb") .eq (R "stop_gb") (R "c0") ]
                          , .ifI64 (R "ngh") (R "cont_gb")
                              [ .ops
                                  [ .callI64 (R "gpat") "tlean_sh_parse_pat_atom" [R "heap", R "sbuf", R "ebuf"]
                                  , .callI64 (R "gnd") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "gpat", R "bgh", R "c0"]
                                  ]
                              ]
                              (R "gnd")
                              [ .ops
                                  ([ .callI64 (R "sk_grp") "tlean_sh_skip_ty_until" [R "heap", R "ebuf", R "tk_rp", R "tk_rp", R "tk_rp"] ] ++
                                   eLoadH (R "grp") EH_POS 120 ++
                                   [ .addi64 (R "grp1") (R "grp") (R "c1") ] ++
                                   eStoreH EH_POS (R "grp1") 125)
                              ]
                              (R "bgh")
                          , .ops [ .selectI64 (R "nggo") (R "cont_gb") (R "c1") (R "c0") ]
                          ]
                          [R "ngh", R "nggo"]
                      ]
                      (.proj "gb" 0)
                      [ .ops
                          [ .callI64 (R "sp_pat") "tlean_sh_parse_pat_atom" [R "heap", R "sbuf", R "ebuf"]
                          , .callI64 (R "sp_nd") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "sp_pat", R "bph", R "c0"]
                          ]
                      ]
                      (R "sp_nd")
                  ]
                  (R "lp_ph")
                  []
                  (R "bph")
              , .ops [ .selectI64 (R "npgo") (R "cont_dp") (R "c1") (R "c0") ]
              ]
              [R "nph", R "npgo"]
          -- Skip `: Type` up to `:=` or `|`
          , .ops [ .callI64 (R "sk_d") "tlean_sh_skip_ty_until" [R "heap", R "ebuf", R "tk_asg", R "tk_pipe", R "tk_asg"] ]
          , .ops
              (eLoadH (R "bp") EH_POS 130 ++
               [ .cmpi64 (R "has_bp") .ult (R "bp") (R "te") ])
          , .ifI64 (R "is_eq_arm") (R "has_bp")
              [ .ops
                  (shLoadArrE (R "btk") SH_TOK_KIND (R "bp") 135 ++
                   [ .cmpi64 (R "ip") .eq (R "btk") (R "tk_pipe")
                   , .selectI64 (R "ipv") (R "ip") (R "c1") (R "c0")
                   ])
              ]
              (R "ipv")
              []
              (R "c0")
          , .ops [ .cmpi64 (R "do_arms") .eq (R "is_eq_arm") (R "c1") ]
          , .ifI64 (R "body_ast") (R "do_arms")
              -- Equational pattern match `| pat1 [, pat2] => rhs ...`
              [ .ops (eStoreH EH_RES_VAL (R "c0") 138)
              , .whileStmts "ea" [R "c0", R "c0", R "c1"]
                  [R "ah", R "at", R "ago"]
                  [ .cmpi64 (R "ag1") .eq (R "ago") (R "c1") ]
                  (R "ag1")
                  [R "bah", R "bat", R "bago"]
                  [ .ops
                      (eLoadH (R "ap0") EH_POS 140 ++
                       [ .cmpi64 (R "has_ap0") .ult (R "ap0") (R "te") ])
                  , .ifI64 (R "do_arm") (R "has_ap0")
                      [ .ops
                          (shLoadArrE (R "atk") SH_TOK_KIND (R "ap0") 145 ++
                           [ .cmpi64 (R "isp") .eq (R "atk") (R "tk_pipe")
                           , .selectI64 (R "apv") (R "isp") (R "c1") (R "c0")
                           ])
                      ]
                      (R "apv")
                      []
                      (R "c0")
                  , .ops [ .cmpi64 (R "cont_ea") .eq (R "do_arm") (R "c1") ]
                  , .ifI64 (R "nah") (R "cont_ea")
                      [ .ops
                          ([ .addi64 (R "ap1") (R "ap0") (R "c1") ] ++
                           eStoreH EH_POS (R "ap1") 150 ++
                           [ .callI64 (R "pat1") "tlean_sh_parse_pat" [R "heap", R "sbuf", R "ebuf"] ] ++
                           eLoadH (R "afp") EH_POS 155 ++
                           [ .cmpi64 (R "has_afp") .ult (R "afp") (R "te") ])
                      , .ifI64 (R "has_com") (R "has_afp")
                          [ .ops
                              (shLoadArrE (R "ctk_a") SH_TOK_KIND (R "afp") 160 ++
                               [ .cmpi64 (R "icm") .eq (R "ctk_a") (R "tk_com")
                               , .selectI64 (R "icmv") (R "icm") (R "c1") (R "c0")
                               ])
                          ]
                          (R "icmv")
                          []
                          (R "c0")
                      , .ops [ .cmpi64 (R "do_p2") .eq (R "has_com") (R "c1") ]
                      , .ifI64 (R "fpat") (R "do_p2")
                          [ .ops
                              ([ .addi64 (R "afp1") (R "afp") (R "c1") ] ++
                               eStoreH EH_POS (R "afp1") 165 ++
                               eStoreH EH_RES_VAL (R "c1") 168 ++
                               [ .callI64 (R "pat2") "tlean_sh_parse_pat" [R "heap", R "sbuf", R "ebuf"]
                               , .callI64 (R "pp12") "tlean_sh_mk_ast" [R "ebuf", R "ea_ppair", R "pat1", R "pat2", R "c0"]
                               ])
                          ]
                          (R "pp12")
                          []
                          (R "pat1")
                      , .ops
                          (eLoadH (R "fat_p") EH_POS 171 ++
                           shLoadArrE (R "ap_col") SH_TOK_COL (R "ap0") 195 ++
                           [ .addi64 (R "ap_col1") (R "ap_col") (R "c1")
                           , .addi64 (R "fat_p1") (R "fat_p") (R "c1")
                           ] ++
                           eStoreH EH_POS (R "fat_p1") 175 ++
                           eStoreH EH_MIN_COL (R "ap_col1") 199 ++
                           [ .callI64 (R "arhs") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"] ] ++
                           eStoreH EH_MIN_COL (R "c0") 203 ++
                           [ .callI64 (R "arm") "tlean_sh_mk_ast" [R "ebuf", R "ea_arm", R "fpat", R "arhs", R "c0"]
                           , .callI64 (R "and_n") "tlean_sh_mk_ast" [R "ebuf", R "ea_lcons", R "arm", R "c0", R "c0"]
                           , .cmpi64 (R "ea_emp") .eq (R "bah") (R "c0")
                           ])
                      , .ifI64 (R "ah_s") (R "ea_emp")
                          []
                          (R "and_n")
                          [ .ops (eStoreField E_AST_OFF 4 (R "bat") 2 0 (R "and_n") 180) ]
                          (R "bah")
                      ]
                      (R "ah_s")
                      []
                      (R "bah")
                  , .ops
                      [ .cmpi64 (R "at_z") .eq (R "bat") (R "c0")
                      , .andi1 (R "ea_sf") (R "cont_ea") (R "at_z")
                      ]
                  , .ifI64 (R "nat") (R "ea_sf")
                      []
                      (R "nah")
                      [ .ifI64 (R "nat_e") (R "cont_ea")
                          [ .ops
                              (eLoadField (R "anx") E_AST_OFF 4 (R "bat") 2 185 ++
                               [ .cmpi64 (R "hanx") .ugt (R "anx") (R "c0")
                               , .selectI64 (R "natv") (R "hanx") (R "anx") (R "bat")
                               ])
                          ]
                          (R "natv")
                          []
                          (R "bat")
                      ]
                      (R "nat_e")
                  , .ops
                      [ .selectI64 (R "neago") (R "cont_ea") (R "c1") (R "c0")
                      ]
                  ]
                  [R "nah", R "nat", R "neago"]
              , .ops
                  (eLoadH (R "nargs_v") EH_RES_VAL 190 ++
                   [ .constI64 (R "h_arg1") (shHashBytes [95, 95, 109, 49])
                   , .callI64 (R "v0") "tlean_sh_mk_ast" [R "ebuf", R "ea_var", R "h_arg0", R "c0", R "c0"]
                   , .callI64 (R "pv0") "tlean_sh_mk_ast" [R "ebuf", R "ea_pvar", R "h_arg0", R "c0", R "c0"]
                   , .cmpi64 (R "is_2a") .eq (R "nargs_v") (R "c1")
                   ])
              , .ifI64 (R "fn_v") (R "is_2a")
                  [ .ops
                      [ .callI64 (R "v1") "tlean_sh_mk_ast" [R "ebuf", R "ea_var", R "h_arg1", R "c0", R "c0"]
                      , .callI64 (R "pv1") "tlean_sh_mk_ast" [R "ebuf", R "ea_pvar", R "h_arg1", R "c0", R "c0"]
                      , .callI64 (R "pr01") "tlean_sh_mk_ast" [R "ebuf", R "ea_pair", R "v0", R "v1", R "c0"]
                      , .callI64 (R "ma2") "tlean_sh_mk_ast" [R "ebuf", R "ea_match", R "pr01", (.proj "ea" 0), R "c0"]
                      , .callI64 (R "fn2") "tlean_sh_mk_ast" [R "ebuf", R "ea_fun", R "pv1", R "ma2", R "c0"]
                      , .callI64 (R "fn20") "tlean_sh_mk_ast" [R "ebuf", R "ea_fun", R "pv0", R "fn2", R "c0"]
                      ]
                  ]
                  (R "fn20")
                  [ .ops
                      [ .callI64 (R "ma_v") "tlean_sh_mk_ast" [R "ebuf", R "ea_match", R "v0", (.proj "ea" 0), R "c0"]
                      , .callI64 (R "fn1v") "tlean_sh_mk_ast" [R "ebuf", R "ea_fun", R "pv0", R "ma_v", R "c0"]
                      ]
                  ]
                  (R "fn1v")
              ]
              (R "fn_v")
              [ .ops
                  ([ .addi64 (R "bp1") (R "bp") (R "c1") ] ++
                   eStoreH EH_POS (R "bp1") 190 ++
                   [ .callI64 (R "b_ex") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"] ])
              ]
              (R "b_ex")
          -- Wrap body_ast in collected parameters `(.proj "dp" 0)`
          , .whileStmts "dw" [(.proj "dp" 0), R "body_ast"]
              [R "wc", R "wv"]
              [ .cmpi64 (R "wnz") .ugt (R "wc") (R "c0") ]
              (R "wnz")
              [R "bwc", R "bwv"]
              [ .ops
                  (eLoadField (R "wp") E_AST_OFF 4 (R "bwc") 1 200 ++
                   eLoadField (R "wn") E_AST_OFF 4 (R "bwc") 2 205 ++
                   [ .callI64 (R "nwv") "tlean_sh_mk_ast" [R "ebuf", R "ea_fun", R "wp", R "bwv", R "c0"] ])
              ]
              [R "wn", R "nwv"]
          , .ops
              (shStoreArrE SH_DEF_AST (R "def_idx") (.proj "dw" 1) 210 ++
               eStoreH EH_POS (R "save_pos") 215 ++
               eStoreH EH_TEND (R "save_tend") 220)
          ]
          (.proj "dw" 1)
      ]
  }

/-- `@tlean_sh_call_builtin(%heap, %sbuf, %ebuf, %bid, %arg_list) -> i64` (`arg_list` is `EV_CONS` in forward order) -/
def lowerShCallBuiltin : MLIRFunc :=
  { name := "tlean_sh_call_builtin"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr), (R "bid", .i64), (R "args", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_v"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c64") 64
           , .constI64 (R "ev_nat") EV_NAT
           , .constI64 (R "ev_bool") EV_BOOL
           , .constI64 (R "ev_str") EV_STR
           , .constI64 (R "ev_pair") EV_PAIR
           , .constI64 (R "ev_nil") EV_NIL
           , .constI64 (R "ev_cons") EV_CONS
           , .constI64 (R "ev_ctor") EV_CTOR
           , .constI64 (R "b_rng") EB_LIST_RANGE
           , .constI64 (R "b_rep") EB_LIST_REPLICATE
           , .constI64 (R "b_zip") EB_LIST_ZIP
           , .constI64 (R "b_map") EB_LIST_MAP
           , .constI64 (R "b_fld") EB_LIST_FOLDL
           , .constI64 (R "b_len") EB_LIST_LENGTH
           , .constI64 (R "b_emp") EB_LIST_ISEMPTY
           , .constI64 (R "b_int") EB_STR_INTERCALATE
           , .constI64 (R "b_sha") EB_SHA256_HEX
           , .constI64 (R "b_fst") EB_PROD_FST
           , .constI64 (R "b_snd") EB_PROD_SND
           , .constI64 (R "b_suc") EB_NAT_SUCC
           , .constI64 (R "b_str") EB_TO_STRING
           , .constI64 (R "b_some") EB_SOME
           ] ++
           eLoadField (R "a0") E_VAL_OFF 3 (R "args") 1 10 ++
           eLoadField (R "t0") E_VAL_OFF 3 (R "args") 2 20 ++
           eLoadField (R "a1") E_VAL_OFF 3 (R "t0") 1 30 ++
           eLoadField (R "t1") E_VAL_OFF 3 (R "t0") 2 40 ++
           eLoadField (R "a2") E_VAL_OFF 3 (R "t1") 1 50 ++
           [ .cmpi64 (R "is_rng") .eq (R "bid") (R "b_rng")
           , .cmpi64 (R "is_rep") .eq (R "bid") (R "b_rep")
           , .cmpi64 (R "is_zip") .eq (R "bid") (R "b_zip")
           , .cmpi64 (R "is_map") .eq (R "bid") (R "b_map")
           , .cmpi64 (R "is_fld") .eq (R "bid") (R "b_fld")
           , .cmpi64 (R "is_len") .eq (R "bid") (R "b_len")
           , .cmpi64 (R "is_emp") .eq (R "bid") (R "b_emp")
           , .cmpi64 (R "is_int") .eq (R "bid") (R "b_int")
           , .cmpi64 (R "is_sha") .eq (R "bid") (R "b_sha")
           , .cmpi64 (R "is_fst") .eq (R "bid") (R "b_fst")
           , .cmpi64 (R "is_snd") .eq (R "bid") (R "b_snd")
           , .cmpi64 (R "is_suc") .eq (R "bid") (R "b_suc")
           , .cmpi64 (R "is_str") .eq (R "bid") (R "b_str")
           , .cmpi64 (R "is_some") .eq (R "bid") (R "b_some")
           ])
      -- 1. List.range n
      , .ifI64 (R "out_v") (R "is_rng")
          [ .ops
              (eLoadField (R "rn") E_VAL_OFF 3 (R "a0") 1 60 ++
               [ .callI64 (R "nil_r") "tlean_sh_mk_val" [R "ebuf", R "ev_nil", R "c0", R "c0"] ])
          , .whileStmts "rg" [R "rn", R "nil_r"]
              [R "ri", R "racc"]
              [ .cmpi64 (R "rgo") .ugt (R "ri") (R "c0") ]
              (R "rgo")
              [R "bri", R "bracc"]
              [ .ops
                  [ .subi64 (R "nri") (R "bri") (R "c1")
                  , .callI64 (R "nv") "tlean_sh_mk_val" [R "ebuf", R "ev_nat", R "nri", R "c0"]
                  , .callI64 (R "nc") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "nv", R "bracc"]
                  ]
              ]
              [R "nri", R "nc"]
          ]
          (.proj "rg" 1)
          -- 2. List.replicate n x
          [ .ifI64 (R "r2") (R "is_rep")
              [ .ops
                  (eLoadField (R "repn") E_VAL_OFF 3 (R "a0") 1 70 ++
                   [ .callI64 (R "nil_rp") "tlean_sh_mk_val" [R "ebuf", R "ev_nil", R "c0", R "c0"] ])
              , .whileStmts "rp" [R "repn", R "nil_rp"]
                  [R "rpi", R "rpacc"]
                  [ .cmpi64 (R "rpgo") .ugt (R "rpi") (R "c0") ]
                  (R "rpgo")
                  [R "brpi", R "brpacc"]
                  [ .ops
                      [ .subi64 (R "nrpi") (R "brpi") (R "c1")
                      , .callI64 (R "npc") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "a1", R "brpacc"]
                      ]
                  ]
                  [R "nrpi", R "npc"]
              ]
              (.proj "rp" 1)
              -- 3. List.zip xs ys
              [ .ifI64 (R "r3") (R "is_zip")
                  [ .ops [ .callI64 (R "nil_zp") "tlean_sh_mk_val" [R "ebuf", R "ev_nil", R "c0", R "c0"] ]
                  , .whileStmts "zp" [R "a0", R "a1", R "nil_zp"]
                      [R "zx", R "zy", R "zacc"]
                      [ .cmpi64 (R "zxn") .ugt (R "zx") (R "c0")
                      , .cmpi64 (R "zyn") .ugt (R "zy") (R "c0")
                      , .andi1 (R "zgo") (R "zxn") (R "zyn")
                      ]
                      (R "zgo")
                      [R "bzx", R "bzy", R "bzacc"]
                      [ .ops
                          (eLoadField (R "zk1") E_VAL_OFF 3 (R "bzx") 0 80 ++
                           eLoadField (R "zh1") E_VAL_OFF 3 (R "bzx") 1 85 ++
                           eLoadField (R "zt1") E_VAL_OFF 3 (R "bzx") 2 90 ++
                           eLoadField (R "zk2") E_VAL_OFF 3 (R "bzy") 0 95 ++
                           eLoadField (R "zh2") E_VAL_OFF 3 (R "bzy") 1 100 ++
                           eLoadField (R "zt2") E_VAL_OFF 3 (R "bzy") 2 105 ++
                           [ .cmpi64 (R "zc1") .eq (R "zk1") (R "ev_cons")
                           , .cmpi64 (R "zc2") .eq (R "zk2") (R "ev_cons")
                           , .andi1 (R "zc") (R "zc1") (R "zc2")
                           ])
                      , .ifI64 (R "nzacc") (R "zc")
                          [ .ops
                              [ .callI64 (R "zpr") "tlean_sh_mk_val" [R "ebuf", R "ev_pair", R "zh1", R "zh2"]
                              , .callI64 (R "zcns") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "zpr", R "bzacc"]
                              ]
                          ]
                          (R "zcns")
                          []
                          (R "bzacc")
                      , .ops
                          [ .selectI64 (R "nzx") (R "zc") (R "zt1") (R "c0")
                          , .selectI64 (R "nzy") (R "zc") (R "zt2") (R "c0")
                          ]
                      ]
                      [R "nzx", R "nzy", R "nzacc"]
                  , .ops [ .callI64 (R "zrev") "tlean_sh_list_reverse" [R "ebuf", (.proj "zp" 2)] ]
                  ]
                  (R "zrev")
                  -- 4. List.map f xs
                  [ .ifI64 (R "r4") (R "is_map")
                      [ .ops [ .callI64 (R "nil_mp") "tlean_sh_mk_val" [R "ebuf", R "ev_nil", R "c0", R "c0"] ]
                      , .whileStmts "mp" [R "a1", R "nil_mp"]
                          [R "mx", R "macc"]
                          [ .cmpi64 (R "mxn") .ugt (R "mx") (R "c0") ]
                          (R "mxn")
                          [R "bmx", R "bmacc"]
                          [ .ops
                              (eLoadField (R "mk") E_VAL_OFF 3 (R "bmx") 0 110 ++
                               eLoadField (R "mh") E_VAL_OFF 3 (R "bmx") 1 115 ++
                               eLoadField (R "mt") E_VAL_OFF 3 (R "bmx") 2 120 ++
                               [ .cmpi64 (R "mc") .eq (R "mk") (R "ev_cons") ])
                          , .ifI64 (R "nmacc") (R "mc")
                              [ .ops
                                  [ .callI64 (R "mapp") "tlean_sh_apply" [R "heap", R "sbuf", R "ebuf", R "a0", R "mh"]
                                  , .callI64 (R "mcns") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "mapp", R "bmacc"]
                                  ]
                              ]
                              (R "mcns")
                              []
                              (R "bmacc")
                          , .ops [ .selectI64 (R "nmx") (R "mc") (R "mt") (R "c0") ]
                          ]
                          [R "nmx", R "nmacc"]
                      , .ops [ .callI64 (R "mrev") "tlean_sh_list_reverse" [R "ebuf", (.proj "mp" 1)] ]
                      ]
                      (R "mrev")
                      -- 5. List.foldl f init xs
                      [ .ifI64 (R "r5") (R "is_fld")
                          [ .whileStmts "fl" [R "a2", R "a1"]
                              [R "fx", R "facc"]
                              [ .cmpi64 (R "fxn") .ugt (R "fx") (R "c0") ]
                              (R "fxn")
                              [R "bfx", R "bfacc"]
                              [ .ops
                                  (eLoadField (R "fk") E_VAL_OFF 3 (R "bfx") 0 130 ++
                                   eLoadField (R "fh") E_VAL_OFF 3 (R "bfx") 1 135 ++
                                   eLoadField (R "ft") E_VAL_OFF 3 (R "bfx") 2 140 ++
                                   [ .cmpi64 (R "fc") .eq (R "fk") (R "ev_cons") ])
                              , .ifI64 (R "nfacc") (R "fc")
                                  [ .ops
                                      [ .callI64 (R "f1") "tlean_sh_apply" [R "heap", R "sbuf", R "ebuf", R "a0", R "bfacc"]
                                      , .callI64 (R "f2") "tlean_sh_apply" [R "heap", R "sbuf", R "ebuf", R "f1", R "fh"]
                                      ]
                                  ]
                                  (R "f2")
                                  []
                                  (R "bfacc")
                              , .ops [ .selectI64 (R "nfx") (R "fc") (R "ft") (R "c0") ]
                              ]
                              [R "nfx", R "nfacc"]
                          ]
                          (.proj "fl" 1)
                          -- 6. List.length xs
                          [ .ifI64 (R "r6") (R "is_len")
                              [ .whileStmts "ln" [R "a0", R "c0"]
                                  [R "lx", R "lcnt"]
                                  [ .cmpi64 (R "lxn") .ugt (R "lx") (R "c0") ]
                                  (R "lxn")
                                  [R "blx", R "blcnt"]
                                  [ .ops
                                      (eLoadField (R "lk") E_VAL_OFF 3 (R "blx") 0 150 ++
                                       eLoadField (R "lt") E_VAL_OFF 3 (R "blx") 2 155 ++
                                       [ .cmpi64 (R "lc") .eq (R "lk") (R "ev_cons")
                                       , .addi64 (R "blcnt1") (R "blcnt") (R "c1")
                                       , .selectI64 (R "nlcnt") (R "lc") (R "blcnt1") (R "blcnt")
                                       , .selectI64 (R "nlx") (R "lc") (R "lt") (R "c0")
                                       ])
                                  ]
                                  [R "nlx", R "nlcnt"]
                              , .ops [ .callI64 (R "lv") "tlean_sh_mk_val" [R "ebuf", R "ev_nat", (.proj "ln" 1), R "c0"] ]
                              ]
                              (R "lv")
                              -- 7. List.isEmpty xs
                              [ .ifI64 (R "r7") (R "is_emp")
                                  [ .ops
                                      (eLoadField (R "ek") E_VAL_OFF 3 (R "a0") 0 160 ++
                                       [ .cmpi64 (R "ie") .eq (R "ek") (R "ev_nil")
                                       , .selectI64 (R "iev") (R "ie") (R "c1") (R "c0")
                                       , .callI64 (R "ev") "tlean_sh_mk_val" [R "ebuf", R "ev_bool", R "iev", R "c0"]
                                       ])
                                  ]
                                  (R "ev")
                                  -- 8. String.intercalate sep xs
                                  [ .ifI64 (R "r8") (R "is_int")
                                      [ .ops
                                          (eLoadField (R "sepo") E_VAL_OFF 3 (R "a0") 1 170 ++
                                           eLoadField (R "sepl") E_VAL_OFF 3 (R "a0") 2 175 ++
                                           shLoadHA (R "dst0") SH_H_SBUF_LEN 180)
                                      , .whileStmts "ic" [R "a1", R "dst0", R "c1"]
                                          [R "ix", R "idp", R "first"]
                                          [ .cmpi64 (R "ixn") .ugt (R "ix") (R "c0") ]
                                          (R "ixn")
                                          [R "bix", R "bidp", R "bfirst"]
                                          [ .ops
                                              (eLoadField (R "ik") E_VAL_OFF 3 (R "bix") 0 185 ++
                                               eLoadField (R "ih") E_VAL_OFF 3 (R "bix") 1 190 ++
                                               eLoadField (R "it") E_VAL_OFF 3 (R "bix") 2 195 ++
                                               [ .cmpi64 (R "ic_c") .eq (R "ik") (R "ev_cons")
                                               , .cmpi64 (R "not_f") .eq (R "bfirst") (R "c0")
                                               , .andi1 (R "do_sep") (R "ic_c") (R "not_f")
                                               ])
                                          , .ifI64 (R "idp_s") (R "do_sep")
                                              [ .whileStmts "ics" [R "c0", R "bidp"]
                                                  [R "si", R "sdp"]
                                                  [ .cmpi64 (R "slt") .ult (R "si") (R "sepl") ]
                                                  (R "slt")
                                                  [R "bsi", R "bsdp"]
                                                  [ .ops
                                                      ([ .addi64 (R "sp") (R "sepo") (R "bsi") ] ++
                                                       shLoadByteE (R "sb") (R "sbuf") (R "sp") 200 ++
                                                       shStoreByteE (R "sb") (R "sbuf") (R "bsdp") 204 ++
                                                       [ .addi64 (R "nsi") (R "bsi") (R "c1")
                                                       , .addi64 (R "nsdp") (R "bsdp") (R "c1")
                                                       ])
                                                  ]
                                                  [R "nsi", R "nsdp"]
                                              ]
                                              (.proj "ics" 1)
                                              []
                                              (R "bidp")
                                          , .ifI64 (R "nidp") (R "ic_c")
                                              [ .ops
                                                  (eLoadField (R "eo") E_VAL_OFF 3 (R "ih") 1 210 ++
                                                   eLoadField (R "el") E_VAL_OFF 3 (R "ih") 2 215)
                                              , .whileStmts "ice" [R "c0", R "idp_s"]
                                                  [R "ei", R "edp"]
                                                  [ .cmpi64 (R "elt") .ult (R "ei") (R "el") ]
                                                  (R "elt")
                                                  [R "bei", R "bedp"]
                                                  [ .ops
                                                      ([ .addi64 (R "ep") (R "eo") (R "bei") ] ++
                                                       shLoadByteE (R "eb") (R "sbuf") (R "ep") 220 ++
                                                       shStoreByteE (R "eb") (R "sbuf") (R "bedp") 224 ++
                                                       [ .addi64 (R "nei") (R "bei") (R "c1")
                                                       , .addi64 (R "nedp") (R "bedp") (R "c1")
                                                       ])
                                                  ]
                                                  [R "nei", R "nedp"]
                                              ]
                                              (.proj "ice" 1)
                                              []
                                              (R "idp_s")
                                          , .ops
                                              [ .selectI64 (R "nix") (R "ic_c") (R "it") (R "c0")
                                              , .selectI64 (R "nfirst") (R "ic_c") (R "c0") (R "bfirst")
                                              ]
                                          ]
                                          [R "nix", R "nidp", R "nfirst"]
                                      , .ops
                                          ([ .subi64 (R "fin_l") (.proj "ic" 1) (R "dst0")
                                           , .addi64 (R "fin_n") (.proj "ic" 1) (R "c1")
                                           ] ++
                                           shStoreByteE (R "c0") (R "sbuf") (.proj "ic" 1) 230 ++
                                           shStoreHA SH_H_SBUF_LEN (R "fin_n") 235 ++
                                           [ .callI64 (R "iv") "tlean_sh_mk_val" [R "ebuf", R "ev_str", R "dst0", R "fin_l"] ])
                                      ]
                                      (R "iv")
                                      -- 9. sha256Hex s
                                      [ .ifI64 (R "r9") (R "is_sha")
                                          [ .ops
                                              (eLoadField (R "so") E_VAL_OFF 3 (R "a0") 1 240 ++
                                               eLoadField (R "sl") E_VAL_OFF 3 (R "a0") 2 245 ++
                                               shLoadHA (R "hdst") SH_H_SBUF_LEN 250 ++
                                               [ .constI64 (R "c65") 65
                                               , .addi64 (R "hdst_n") (R "hdst") (R "c65")
                                               ] ++
                                               shStoreHA SH_H_SBUF_LEN (R "hdst_n") 255 ++
                                               [ .gepI8 (R "pin") (R "sbuf") (R "so")
                                               , .gepI8 (R "pout") (R "sbuf") (R "hdst")
                                               , .callI64 (R "sh_rc") "tlean_sha256_buf" [R "pin", R "sl", R "pout"]
                                               , .callI64 (R "shv") "tlean_sh_mk_val" [R "ebuf", R "ev_str", R "hdst", R "c64"]
                                               ])
                                          ]
                                          (R "shv")
                                          -- 10-14: fst, snd, succ, toString, some
                                          [ .ifI64 (R "r10") (R "is_fst")
                                              [ .ops (eLoadField (R "pfv") E_VAL_OFF 3 (R "a0") 1 260) ]
                                              (R "pfv")
                                              [ .ifI64 (R "r11") (R "is_snd")
                                                  [ .ops (eLoadField (R "psv") E_VAL_OFF 3 (R "a0") 2 265) ]
                                                  (R "psv")
                                                  [ .ifI64 (R "r12") (R "is_suc")
                                                      [ .ops
                                                          (eLoadField (R "sn") E_VAL_OFF 3 (R "a0") 1 270 ++
                                                           [ .addi64 (R "sn1") (R "sn") (R "c1")
                                                           , .callI64 (R "nsv") "tlean_sh_mk_val" [R "ebuf", R "ev_nat", R "sn1", R "c0"]
                                                           ])
                                                      ]
                                                      (R "nsv")
                                                      [ .ifI64 (R "r13") (R "is_str")
                                                          [ .ops
                                                              (eLoadField (R "tk") E_VAL_OFF 3 (R "a0") 0 275 ++
                                                               eLoadField (R "ta") E_VAL_OFF 3 (R "a0") 1 280 ++
                                                               [ .cmpi64 (R "t_is_n") .eq (R "tk") (R "ev_nat") ])
                                                          , .ifI64 (R "tsv") (R "t_is_n")
                                                              [ .ops [ .callI64 (R "nts") "tlean_sh_nat_to_str" [R "heap", R "sbuf", R "ebuf", R "ta"] ] ]
                                                              (R "nts")
                                                              []
                                                              (R "a0")
                                                          ]
                                                          (R "tsv")
                                                          [ .ops
                                                              [ .constI64 (R "hsome") (shHashBytes [115, 111, 109, 101])
                                                              , .callI64 (R "nil_s") "tlean_sh_mk_val" [R "ebuf", R "ev_nil", R "c0", R "c0"]
                                                              , .callI64 (R "cns_s") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "a0", R "nil_s"]
                                                              , .callI64 (R "smv") "tlean_sh_mk_val" [R "ebuf", R "ev_ctor", R "hsome", R "cns_s"]
                                                              ]
                                                          ]
                                                          (R "smv")
                                                      ]
                                                      (R "r13")
                                                  ]
                                                  (R "r12")
                                              ]
                                              (R "r11")
                                          ]
                                          (R "r10")
                                      ]
                                      (R "r9")
                                  ]
                                  (R "r8")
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
      ]
  }

/-- `@tlean_sh_match_pat(%ebuf, %pat, %val, %env) -> i64` (`-1` if mismatch, else updated `env`) -/
def lowerShMatchPat : MLIRFunc :=
  { name := "tlean_sh_match_pat"
    params := [(R "ebuf", .ptr), (R "pat", .i64), (R "val", .i64), (R "env", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_env"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "neg1") 18446744073709551615
           , .constI64 (R "k_wild") EA_PAT_WILD
           , .constI64 (R "k_pvar") EA_PAT_VAR
           , .constI64 (R "k_var") EA_VAR
           , .constI64 (R "k_nat") EA_PAT_NAT
           , .constI64 (R "k_bool") EA_PAT_BOOL
           , .constI64 (R "k_nil") EA_PAT_NIL
           , .constI64 (R "k_cons") EA_PAT_CONS
           , .constI64 (R "k_pair") EA_PAT_PAIR
           , .constI64 (R "k_ctor") EA_PAT_CTOR
           , .constI64 (R "k_lcons") EA_LCONS
           , .constI64 (R "ev_nat") EV_NAT
           , .constI64 (R "ev_bool") EV_BOOL
           , .constI64 (R "ev_nil") EV_NIL
           , .constI64 (R "ev_cons") EV_CONS
           , .constI64 (R "ev_pair") EV_PAIR
           , .constI64 (R "ev_ctor") EV_CTOR
           ] ++
           eLoadField (R "pk") E_AST_OFF 4 (R "pat") 0 10 ++
           eLoadField (R "pa") E_AST_OFF 4 (R "pat") 1 20 ++
           eLoadField (R "pb") E_AST_OFF 4 (R "pat") 2 30 ++
           eLoadField (R "vk") E_VAL_OFF 3 (R "val") 0 40 ++
           eLoadField (R "va") E_VAL_OFF 3 (R "val") 1 50 ++
           eLoadField (R "vb") E_VAL_OFF 3 (R "val") 2 60 ++
           [ .cmpi64 (R "is_w") .eq (R "pk") (R "k_wild")
           , .cmpi64 (R "is_pv") .eq (R "pk") (R "k_pvar")
           , .cmpi64 (R "is_v") .eq (R "pk") (R "k_var")
           , .ori1 (R "is_var") (R "is_pv") (R "is_v")
           , .cmpi64 (R "is_n") .eq (R "pk") (R "k_nat")
           , .cmpi64 (R "is_b") .eq (R "pk") (R "k_bool")
           , .cmpi64 (R "is_nl") .eq (R "pk") (R "k_nil")
           , .cmpi64 (R "is_cn") .eq (R "pk") (R "k_cons")
           , .cmpi64 (R "is_pr") .eq (R "pk") (R "k_pair")
           , .cmpi64 (R "is_ct") .eq (R "pk") (R "k_ctor")
           ])
      , .ifI64 (R "out_env") (R "is_w")
          []
          (R "env")
          [ .ifI64 (R "e1") (R "is_var")
              [ .ops [ .callI64 (R "bv") "tlean_sh_env_bind" [R "ebuf", R "env", R "pa", R "val"] ] ]
              (R "bv")
              [ .ifI64 (R "e2") (R "is_n")
                  [ .ops
                      [ .cmpi64 (R "vn") .eq (R "vk") (R "ev_nat")
                      , .cmpi64 (R "ve") .eq (R "va") (R "pa")
                      , .andi1 (R "okn") (R "vn") (R "ve")
                      , .selectI64 (R "nv") (R "okn") (R "env") (R "neg1")
                      ]
                  ]
                  (R "nv")
                  [ .ifI64 (R "e3") (R "is_b")
                      [ .ops
                          [ .cmpi64 (R "vbk") .eq (R "vk") (R "ev_bool")
                          , .cmpi64 (R "vbe") .eq (R "va") (R "pa")
                          , .andi1 (R "okb") (R "vbk") (R "vbe")
                          , .selectI64 (R "bv_r") (R "okb") (R "env") (R "neg1")
                          ]
                      ]
                      (R "bv_r")
                      [ .ifI64 (R "e4") (R "is_nl")
                          [ .ops
                              [ .cmpi64 (R "vnl") .eq (R "vk") (R "ev_nil")
                              , .selectI64 (R "nlv") (R "vnl") (R "env") (R "neg1")
                              ]
                          ]
                          (R "nlv")
                          [ .ifI64 (R "e5") (R "is_cn")
                              [ .ops [ .cmpi64 (R "vcn") .eq (R "vk") (R "ev_cons") ]
                              , .ifI64 (R "cnv") (R "vcn")
                                  [ .ops [ .callI64 (R "ce1") "tlean_sh_match_pat" [R "ebuf", R "pa", R "va", R "env"] ]
                                  , .ops [ .cmpi64 (R "ce1_ok") .eq (R "ce1") (R "neg1") ]
                                  , .ifI64 (R "ce2") (R "ce1_ok")
                                      []
                                      (R "neg1")
                                      [ .ops [ .callI64 (R "ce2r") "tlean_sh_match_pat" [R "ebuf", R "pb", R "vb", R "ce1"] ] ]
                                      (R "ce2r")
                                  ]
                                  (R "ce2")
                                  []
                                  (R "neg1")
                              ]
                              (R "cnv")
                              [ .ifI64 (R "e6") (R "is_pr")
                                  [ .ops [ .cmpi64 (R "vpr") .eq (R "vk") (R "ev_pair") ]
                                  , .ifI64 (R "prv") (R "vpr")
                                      [ .ops [ .callI64 (R "pe1") "tlean_sh_match_pat" [R "ebuf", R "pa", R "va", R "env"] ]
                                      , .ops [ .cmpi64 (R "pe1_ok") .eq (R "pe1") (R "neg1") ]
                                      , .ifI64 (R "pe2") (R "pe1_ok")
                                          []
                                          (R "neg1")
                                          [ .ops [ .callI64 (R "pe2r") "tlean_sh_match_pat" [R "ebuf", R "pb", R "vb", R "pe1"] ] ]
                                          (R "pe2r")
                                      ]
                                      (R "pe2")
                                      []
                                      (R "neg1")
                                  ]
                                  (R "prv")
                                  [ .ifI64 (R "e7") (R "is_ct")
                                      [ .ops
                                          [ .cmpi64 (R "vct") .eq (R "vk") (R "ev_ctor")
                                          , .cmpi64 (R "tag_eq") .eq (R "va") (R "pa")
                                          , .andi1 (R "ct_ok") (R "vct") (R "tag_eq")
                                          ]
                                      , .ifI64 (R "ctv") (R "ct_ok")
                                          [ .whileStmts "cm" [R "pb", R "vb", R "env", R "c1"]
                                              [R "mp", R "mv", R "me", R "mgo"]
                                              [ .cmpi64 (R "pnz") .ugt (R "mp") (R "c0")
                                              , .cmpi64 (R "mg1") .eq (R "mgo") (R "c1")
                                              , .andi1 (R "go") (R "pnz") (R "mg1")
                                              ]
                                              (R "go")
                                              [R "bmp", R "bmv", R "bme", R "bmgo"]
                                              [ .ops
                                                  (eLoadField (R "mk") E_VAL_OFF 3 (R "bmv") 0 70 ++
                                                   [ .cmpi64 (R "is_c") .eq (R "mk") (R "ev_cons") ])
                                              , .ifI64 (R "nme") (R "is_c")
                                                  [ .ops
                                                      (eLoadField (R "subp") E_AST_OFF 4 (R "bmp") 1 80 ++
                                                       eLoadField (R "subv") E_VAL_OFF 3 (R "bmv") 1 90 ++
                                                       [ .callI64 (R "sme") "tlean_sh_match_pat" [R "ebuf", R "subp", R "subv", R "bme"] ])
                                                  ]
                                                  (R "sme")
                                                  []
                                                  (R "neg1")
                                              , .ops
                                                  (eLoadField (R "nxp") E_AST_OFF 4 (R "bmp") 2 100 ++
                                                   eLoadField (R "nxv") E_VAL_OFF 3 (R "bmv") 2 110 ++
                                                   [ .cmpi64 (R "bad_me") .eq (R "nme") (R "neg1")
                                                   , .selectI64 (R "nmgo") (R "bad_me") (R "c0") (R "c1")
                                                   ])
                                              ]
                                              [R "nxp", R "nxv", R "nme", R "nmgo"]
                                          ]
                                          (.proj "cm" 2)
                                          []
                                          (R "neg1")
                                      ]
                                      (R "ctv")
                                      []
                                      (R "neg1")
                                  ]
                                  (R "e7")
                              ]
                              (R "e6")
                          ]
                          (R "e5")
                      ]
                      (R "e4")
                  ]
                  (R "e3")
              ]
              (R "e2")
          ]
          (R "e1")
      ]
  }

/-- `@tlean_sh_apply(%heap, %sbuf, %ebuf, %fn, %arg) -> i64` -/
def lowerShApply : MLIRFunc :=
  { name := "tlean_sh_apply"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr), (R "fn", .i64), (R "arg", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_v"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "ev_clos") EV_CLOSURE
           , .constI64 (R "ev_blt") EV_BUILTIN
           , .constI64 (R "ev_cfn") EV_CTOR_FN
           , .constI64 (R "ev_cons") EV_CONS
           , .constI64 (R "ev_ctor") EV_CTOR
           , .constI64 (R "b_rng") EB_LIST_RANGE
           , .constI64 (R "b_rep") EB_LIST_REPLICATE
           , .constI64 (R "b_zip") EB_LIST_ZIP
           , .constI64 (R "b_map") EB_LIST_MAP
           , .constI64 (R "b_fld") EB_LIST_FOLDL
           , .constI64 (R "b_len") EB_LIST_LENGTH
           , .constI64 (R "b_emp") EB_LIST_ISEMPTY
           , .constI64 (R "b_int") EB_STR_INTERCALATE
           , .constI64 (R "b_sha") EB_SHA256_HEX
           , .constI64 (R "b_fst") EB_PROD_FST
           , .constI64 (R "b_snd") EB_PROD_SND
           , .constI64 (R "b_suc") EB_NAT_SUCC
           , .constI64 (R "b_str") EB_TO_STRING
           , .constI64 (R "b_some") EB_SOME
           ] ++
           eLoadField (R "fk") E_VAL_OFF 3 (R "fn") 0 10 ++
           eLoadField (R "fa") E_VAL_OFF 3 (R "fn") 1 20 ++
           eLoadField (R "fb") E_VAL_OFF 3 (R "fn") 2 30 ++
           [ .cmpi64 (R "is_cl") .eq (R "fk") (R "ev_clos")
           , .cmpi64 (R "is_bl") .eq (R "fk") (R "ev_blt")
           , .cmpi64 (R "is_cf") .eq (R "fk") (R "ev_cfn")
           ])
      -- 1. Closure
      , .ifI64 (R "out_v") (R "is_cl")
          [ .ops
              (eLoadField (R "pat") E_AST_OFF 4 (R "fa") 1 40 ++
               eLoadField (R "body") E_AST_OFF 4 (R "fa") 2 50 ++
               [ .callI64 (R "nenv") "tlean_sh_bind_pat" [R "ebuf", R "pat", R "arg", R "fb"]
               , .callI64 (R "res_cl") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "body", R "nenv"]
               ])
          ]
          (R "res_cl")
          -- 2. Builtin
          [ .ifI64 (R "r_bl") (R "is_bl")
              [ .ops
                  ([ .callI64 (R "nargs") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "arg", R "fb"]
                   , .cmpi64 (R "a1_0") .eq (R "fa") (R "b_rng")
                   , .cmpi64 (R "a1_1") .eq (R "fa") (R "b_len")
                   , .cmpi64 (R "a1_2") .eq (R "fa") (R "b_emp")
                   , .cmpi64 (R "a1_3") .eq (R "fa") (R "b_sha")
                   , .cmpi64 (R "a1_4") .eq (R "fa") (R "b_fst")
                   , .cmpi64 (R "a1_5") .eq (R "fa") (R "b_snd")
                   , .cmpi64 (R "a1_6") .eq (R "fa") (R "b_suc")
                   , .cmpi64 (R "a1_7") .eq (R "fa") (R "b_str")
                   , .cmpi64 (R "a1_8") .eq (R "fa") (R "b_some")
                   , .ori1 (R "o1a") (R "a1_0") (R "a1_1")
                   , .ori1 (R "o1b") (R "a1_2") (R "a1_3")
                   , .ori1 (R "o1c") (R "a1_4") (R "a1_5")
                   , .ori1 (R "o1d") (R "a1_6") (R "a1_7")
                   , .ori1 (R "o1ab") (R "o1a") (R "o1b")
                   , .ori1 (R "o1cd") (R "o1c") (R "o1d")
                   , .ori1 (R "o1abcd") (R "o1ab") (R "o1cd")
                   , .ori1 (R "is_ar1") (R "o1abcd") (R "a1_8")
                   , .cmpi64 (R "is_ar3") .eq (R "fa") (R "b_fld")
                   , .selectI64 (R "ar") (R "is_ar3") (R "c3") (R "c2")
                   , .selectI64 (R "req_ar") (R "is_ar1") (R "c1") (R "ar")
                   ] ++
                   -- Count nargs
                   [ .constI64 (R "nil_z") 0 ])
              , .whileStmts "ac" [R "nargs", R "c0"]
                  [R "cur", R "cnt"]
                  [ .cmpi64 (R "cnz") .ugt (R "cur") (R "c0") ]
                  (R "cnz")
                  [R "bcur", R "bcnt"]
                  [ .ops
                      (eLoadField (R "ck") E_VAL_OFF 3 (R "bcur") 0 60 ++
                       eLoadField (R "ct") E_VAL_OFF 3 (R "bcur") 2 70 ++
                       [ .cmpi64 (R "isc") .eq (R "ck") (R "ev_cons")
                       , .addi64 (R "bcnt1") (R "bcnt") (R "c1")
                       , .selectI64 (R "ncnt") (R "isc") (R "bcnt1") (R "bcnt")
                       , .selectI64 (R "ncur") (R "isc") (R "ct") (R "c0")
                       ])
                  ]
                  [R "ncur", R "ncnt"]
              , .ops [ .cmpi64 (R "sat") .eq (.proj "ac" 1) (R "req_ar") ]
              , .ifI64 (R "bl_res") (R "sat")
                  [ .ops
                      [ .callI64 (R "fargs") "tlean_sh_list_reverse" [R "ebuf", R "nargs"]
                      , .callI64 (R "bv") "tlean_sh_call_builtin" [R "heap", R "sbuf", R "ebuf", R "fa", R "fargs"]
                      ]
                  ]
                  (R "bv")
                  [ .ops [ .callI64 (R "pb") "tlean_sh_mk_val" [R "ebuf", R "ev_blt", R "fa", R "nargs"] ] ]
                  (R "pb")
              ]
              (R "bl_res")
              -- 3. Ctor partial application (`fa` = ctor_hash, `fb` = EV_PAIR(arity_left, rev_args))
              [ .ifI64 (R "r_cf") (R "is_cf")
                  [ .ops
                      (eLoadField (R "ar_left") E_VAL_OFF 3 (R "fb") 1 80 ++
                       eLoadField (R "rev_a") E_VAL_OFF 3 (R "fb") 2 90 ++
                       [ .callI64 (R "nrev") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "arg", R "rev_a"]
                       , .subi64 (R "ar_rem") (R "ar_left") (R "c1")
                       , .cmpi64 (R "done_cf") .eq (R "ar_rem") (R "c0")
                       ])
                  , .ifI64 (R "cf_res") (R "done_cf")
                      [ .ops
                          [ .callI64 (R "f_a") "tlean_sh_list_reverse" [R "ebuf", R "nrev"]
                          , .callI64 (R "ct_v") "tlean_sh_mk_val" [R "ebuf", R "ev_ctor", R "fa", R "f_a"]
                          ]
                      ]
                      (R "ct_v")
                      [ .ops
                          [ .constI64 (R "ev_pr") EV_PAIR
                          , .callI64 (R "npr") "tlean_sh_mk_val" [R "ebuf", R "ev_pr", R "ar_rem", R "nrev"]
                          , .callI64 (R "pcf") "tlean_sh_mk_val" [R "ebuf", R "ev_cfn", R "fa", R "npr"]
                          ]
                      ]
                      (R "pcf")
                  ]
                  (R "cf_res")
                  []
                  (R "c0")
              ]
              (R "r_cf")
          ]
          (R "r_bl")
      ]
  }

/-- `@tlean_sh_eval_sstr(%heap, %sbuf, %ebuf, %off, %len, %env) -> i64` -/
def lowerShEvalSStr : MLIRFunc :=
  { name := "tlean_sh_eval_sstr"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr), (R "off", .i64), (R "len", .i64), (R "env", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_v"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c10") 10
          , .constI64 (R "c9") 9
          , .constI64 (R "c13") 13
          , .constI64 (R "c34") 34
          , .constI64 (R "c92") 92
          , .constI64 (R "c110") 110
          , .constI64 (R "c114") 114
          , .constI64 (R "c116") 116
          , .constI64 (R "c123") 123
          , .constI64 (R "c125") 125
          , .constI64 (R "ev_str") EV_STR
          , .constI64 (R "ev_nat") EV_NAT
          , .addi64 (R "end") (R "off") (R "len")
          , .callI64 (R "acc0") "tlean_sh_mk_val" [R "ebuf", R "ev_str", R "c0", R "c0"]
          ]
      , .whileStmts "ss" [R "off", R "acc0"]
          [R "si", R "acc"]
          [ .cmpi64 (R "lt") .ult (R "si") (R "end") ]
          (R "lt")
          [R "bsi", R "bacc"]
          [ .ops
              (shLoadByteE (R "b") (R "sbuf") (R "bsi") 20 ++
               [ .addi64 (R "bsi1") (R "bsi") (R "c1")
               , .addi64 (R "bsi2") (R "bsi") (R "c2")
               , .cmpi64 (R "has1") .ult (R "bsi1") (R "end")
               , .cmpi64 (R "is_bs") .eq (R "b") (R "c92")
               , .andi1 (R "do_esc") (R "is_bs") (R "has1")
               , .cmpi64 (R "is_lb") .eq (R "b") (R "c123")
               ])
          -- Case 1: escape sequence `\x`
          , .ifI64 (R "nsi") (R "do_esc")
              [ .ops
                  (shLoadByteE (R "eb") (R "sbuf") (R "bsi1") 30 ++
                   [ .cmpi64 (R "en") .eq (R "eb") (R "c110")
                   , .cmpi64 (R "et") .eq (R "eb") (R "c116")
                   , .cmpi64 (R "er") .eq (R "eb") (R "c114")
                   , .selectI64 (R "v1") (R "er") (R "c13") (R "eb")
                   , .selectI64 (R "v2") (R "et") (R "c9") (R "v1")
                   , .selectI64 (R "v3") (R "en") (R "c10") (R "v2")
                   ] ++
                   shLoadHA (R "dst_e") SH_H_SBUF_LEN 36 ++
                   shStoreByteE (R "v3") (R "sbuf") (R "dst_e") 40 ++
                   [ .addi64 (R "dst_e1") (R "dst_e") (R "c1")
                   , .addi64 (R "dst_e2") (R "dst_e") (R "c2")
                   ] ++
                   shStoreByteE (R "c0") (R "sbuf") (R "dst_e1") 44 ++
                   shStoreHA SH_H_SBUF_LEN (R "dst_e2") 48 ++
                   [ .callI64 (R "ev_e") "tlean_sh_mk_val" [R "ebuf", R "ev_str", R "dst_e", R "c1"]
                   , .callI64 (R "nacc_e") "tlean_sh_str_concat" [R "heap", R "sbuf", R "ebuf", R "bacc", R "ev_e"]
                   ] ++
                   eStoreH EH_SSTR_DP (R "nacc_e") 52)
              ]
              (R "bsi2")
              -- Case 2: interpolation `{expr}`
              [ .ifI64 (R "ins_i") (R "is_lb")
                  -- Find matching `}` tracking brace depth and nested `"..."`
                  [ .whileStmts "fb" [R "bsi1", R "c1", R "c0"]
                      [R "fi", R "fbd", R "fdone"]
                      [ .cmpi64 (R "flt") .ult (R "fi") (R "end")
                      , .cmpi64 (R "fd0") .eq (R "fdone") (R "c0")
                      , .andi1 (R "fgo") (R "flt") (R "fd0")
                      ]
                      (R "fgo")
                      [R "bfi", R "bfbd", R "bfdone"]
                      [ .ops
                          (shLoadByteE (R "fb_b") (R "sbuf") (R "bfi") 56 ++
                           [ .cmpi64 (R "fb_q") .eq (R "fb_b") (R "c34")
                           , .cmpi64 (R "fb_lb") .eq (R "fb_b") (R "c123")
                           , .cmpi64 (R "fb_rb") .eq (R "fb_b") (R "c125")
                           , .addi64 (R "bfi1") (R "bfi") (R "c1")
                           ])
                      , .ifI64 (R "nbfi") (R "fb_q")
                          [ .ops [ .callI64 (R "sqn") "tlean_sh_skip_string" [R "sbuf", R "bfi", R "end"] ] ]
                          (R "sqn")
                          []
                          (R "bfi1")
                      , .ops
                          [ .addi64 (R "bd_inc") (R "bfbd") (R "c1")
                          , .subi64 (R "bd_dec") (R "bfbd") (R "c1")
                          , .selectI64 (R "nbd0") (R "fb_rb") (R "bd_dec") (R "bfbd")
                          , .selectI64 (R "nbd1") (R "fb_lb") (R "bd_inc") (R "nbd0")
                          , .selectI64 (R "nbd") (R "fb_q") (R "bfbd") (R "nbd1")
                          , .cmpi64 (R "bd_z") .eq (R "nbd") (R "c0")
                          , .andi1 (R "hit_end") (R "fb_rb") (R "bd_z")
                          , .selectI64 (R "nfd") (R "hit_end") (R "c1") (R "c0")
                          ]
                      ]
                      [R "nbfi", R "nbd", R "nfd"]
                  -- Temporarily lex, parse, and eval `sbuf[bsi1 .. end_hole)`
                  , .ops
                      ([ .subi64 (R "e_hole") (.proj "fb" 0) (R "c1")
                       , .subi64 (R "hlen") (R "e_hole") (R "bsi1")
                       ] ++
                       shLoadHA (R "save_tc") SH_H_TOK_CNT 60 ++
                       eLoadH (R "save_pos") EH_POS 64 ++
                       eLoadH (R "save_tend") EH_TEND 68 ++
                       eLoadH (R "save_mc") EH_MIN_COL 72 ++
                       [ .callI64 (R "lx_rc") "tlean_sh_lex_buf" [R "heap", R "sbuf", R "bsi1", R "hlen"] ] ++
                       shLoadHA (R "new_tc") SH_H_TOK_CNT 76 ++
                       eStoreH EH_POS (R "save_tc") 80 ++
                       eStoreH EH_TEND (R "new_tc") 84 ++
                       eStoreH EH_MIN_COL (R "c0") 88 ++
                       [ .callI64 (R "hast") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"] ] ++
                       shStoreHA SH_H_TOK_CNT (R "save_tc") 92 ++
                       eStoreH EH_POS (R "save_pos") 96 ++
                       eStoreH EH_TEND (R "save_tend") 100 ++
                       eStoreH EH_MIN_COL (R "save_mc") 104 ++
                       [ .callI64 (R "hv0") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "hast", R "env"] ] ++
                       eLoadField (R "hvk") E_VAL_OFF 3 (R "hv0") 0 108 ++
                       eLoadField (R "hva") E_VAL_OFF 3 (R "hv0") 1 114 ++
                       [ .cmpi64 (R "hv_n") .eq (R "hvk") (R "ev_nat") ])
                  , .ifI64 (R "hvs") (R "hv_n")
                      [ .ops [ .callI64 (R "nts") "tlean_sh_nat_to_str" [R "heap", R "sbuf", R "ebuf", R "hva"] ] ]
                      (R "nts")
                      []
                      (R "hv0")
                  , .ops
                      (eLoadField (R "hvs_k") E_VAL_OFF 3 (R "hvs") 0 119 ++
                       [ .cmpi64 (R "hvs_ok") .eq (R "hvs_k") (R "ev_str") ])
                  , .ifI64 (R "nacc_h") (R "hvs_ok")
                      [ .ops [ .callI64 (R "nc_h") "tlean_sh_str_concat" [R "heap", R "sbuf", R "ebuf", R "bacc", R "hvs"] ] ]
                      (R "nc_h")
                      [ .ops (eStoreH EH_ERR (R "c1") 125) ]
                      (R "bacc")
                  , .ops (eStoreH EH_SSTR_DP (R "nacc_h") 125)
                  ]
                  (.proj "fb" 0)
                  -- Case 3: contiguous literal byte run
                  [ .ops (shLoadHA (R "dst_l") SH_H_SBUF_LEN 128)
                  , .whileStmts "lit" [R "bsi", R "dst_l"]
                      [R "li", R "ldp"]
                      [ .cmpi64 (R "l_lt") .ult (R "li") (R "end") ]
                      (R "l_lt")
                      [R "bli", R "bldp"]
                      [ .ops
                          (shLoadByteE (R "lb") (R "sbuf") (R "bli") 132 ++
                           [ .cmpi64 (R "l_bs") .eq (R "lb") (R "c92")
                           , .cmpi64 (R "l_lb") .eq (R "lb") (R "c123")
                           , .ori1 (R "l_stop") (R "l_bs") (R "l_lb")
                           , .addi64 (R "bli1") (R "bli") (R "c1")
                           , .addi64 (R "bldp1") (R "bldp") (R "c1")
                           ])
                      , .ifI64 (R "nli") (R "l_stop")
                          []
                          (R "end")
                          [ .ops (shStoreByteE (R "lb") (R "sbuf") (R "bldp") 136) ]
                          (R "bli1")
                      , .ops [ .selectI64 (R "nldp") (R "l_stop") (R "bldp") (R "bldp1") ]
                      ]
                      [R "nli", R "nldp"]
                  , .ops
                      ([ .subi64 (R "lit_len") (.proj "lit" 1) (R "dst_l")
                       , .addi64 (R "lit_end") (R "bsi") (R "lit_len")
                       , .addi64 (R "dst_ln") (.proj "lit" 1) (R "c1")
                       ] ++
                       shStoreByteE (R "c0") (R "sbuf") (.proj "lit" 1) 140 ++
                       shStoreHA SH_H_SBUF_LEN (R "dst_ln") 144 ++
                       [ .callI64 (R "ev_lit") "tlean_sh_mk_val" [R "ebuf", R "ev_str", R "dst_l", R "lit_len"]
                       , .callI64 (R "nacc_l") "tlean_sh_str_concat" [R "heap", R "sbuf", R "ebuf", R "bacc", R "ev_lit"]
                       ] ++
                       eStoreH EH_SSTR_DP (R "nacc_l") 147)
                  ]
                  (R "lit_end")
              ]
              (R "ins_i")
          , .ops (eLoadH (R "nacc") EH_SSTR_DP 148)
          ]
          [R "nsi", R "nacc"]
      , .ops [ .addi64 (R "out_v") (.proj "ss" 1) (R "c0") ]
      ]
  }

/-- `@tlean_sh_eval(%heap, %sbuf, %ebuf, %ast, %env) -> i64` -/
def lowerShEval : MLIRFunc :=
  let hLRng := shHashBytes [76, 105, 115, 116, 46, 114, 97, 110, 103, 101]
  let hLRep := shHashBytes [76, 105, 115, 116, 46, 114, 101, 112, 108, 105, 99, 97, 116, 101]
  let hLZip := shHashBytes [76, 105, 115, 116, 46, 122, 105, 112]
  let hLMap := shHashBytes [76, 105, 115, 116, 46, 109, 97, 112]
  let hLFld := shHashBytes [76, 105, 115, 116, 46, 102, 111, 108, 100, 108]
  let hLLen := shHashBytes [76, 105, 115, 116, 46, 108, 101, 110, 103, 116, 104]
  let hLEmp := shHashBytes [76, 105, 115, 116, 46, 105, 115, 69, 109, 112, 116, 121]
  let hSInt := shHashBytes [83, 116, 114, 105, 110, 103, 46, 105, 110, 116, 101, 114, 99, 97, 108, 97, 116, 101]
  let hSha := shHashBytes [115, 104, 97, 50, 53, 54, 72, 101, 120]
  let hFst := shHashBytes [80, 114, 111, 100, 46, 102, 115, 116]
  let hSnd := shHashBytes [80, 114, 111, 100, 46, 115, 110, 100]
  let hSuc := shHashBytes [78, 97, 116, 46, 115, 117, 99, 99]
  let hToS := shHashBytes [116, 111, 83, 116, 114, 105, 110, 103]
  let hSome := shHashBytes [115, 111, 109, 101]
  let hNone := shHashBytes [110, 111, 110, 101]
  let hMap := shHashBytes [109, 97, 112]
  let hFoldl := shHashBytes [102, 111, 108, 100, 108]
  let hZip := shHashBytes [122, 105, 112]
  let hLen := shHashBytes [108, 101, 110, 103, 116, 104]
  let hIsEmpty := shHashBytes [105, 115, 69, 109, 112, 116, 121]
  { name := "tlean_sh_eval"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr), (R "ast", .i64), (R "env", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_v"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "neg1") 18446744073709551615
           , .constI64 (R "ea_nat") EA_NAT
           , .constI64 (R "ea_bool") EA_BOOL
           , .constI64 (R "ea_str") EA_STR
           , .constI64 (R "ea_sstr") EA_SSTR
           , .constI64 (R "ea_var") EA_VAR
           , .constI64 (R "ea_list") EA_LIST
           , .constI64 (R "ea_pair") EA_PAIR
           , .constI64 (R "ea_rec") EA_REC
           , .constI64 (R "ea_proj") EA_PROJ
           , .constI64 (R "ea_bin") EA_BIN
           , .constI64 (R "ea_if") EA_IF
           , .constI64 (R "ea_let") EA_LET
           , .constI64 (R "ea_fun") EA_FUN
           , .constI64 (R "ea_app") EA_APP
           , .constI64 (R "ea_mat") EA_MATCH
           , .constI64 (R "ea_unit") EA_UNIT
           , .constI64 (R "ea_unot") EA_UNOT
           , .constI64 (R "ev_nat") EV_NAT
           , .constI64 (R "ev_bool") EV_BOOL
           , .constI64 (R "ev_str") EV_STR
           , .constI64 (R "ev_pair") EV_PAIR
           , .constI64 (R "ev_nil") EV_NIL
           , .constI64 (R "ev_cons") EV_CONS
           , .constI64 (R "ev_ctor") EV_CTOR
           , .constI64 (R "ev_rec") EV_REC
           , .constI64 (R "ev_clos") EV_CLOSURE
           , .constI64 (R "ev_blt") EV_BUILTIN
           , .constI64 (R "ev_unit") EV_UNIT
           , .constI64 (R "ev_cfn") EV_CTOR_FN
           ] ++
           eLoadField (R "k") E_AST_OFF 4 (R "ast") 0 10 ++
           eLoadField (R "a") E_AST_OFF 4 (R "ast") 1 20 ++
           eLoadField (R "b") E_AST_OFF 4 (R "ast") 2 30 ++
           eLoadField (R "c") E_AST_OFF 4 (R "ast") 3 40 ++
           [ .cmpi64 (R "is_nat") .eq (R "k") (R "ea_nat")
           , .cmpi64 (R "is_bool") .eq (R "k") (R "ea_bool")
           , .cmpi64 (R "is_str") .eq (R "k") (R "ea_str")
           , .cmpi64 (R "is_sstr") .eq (R "k") (R "ea_sstr")
           , .cmpi64 (R "is_unit") .eq (R "k") (R "ea_unit")
           , .cmpi64 (R "is_unot") .eq (R "k") (R "ea_unot")
           , .cmpi64 (R "is_var") .eq (R "k") (R "ea_var")
           , .cmpi64 (R "is_pair") .eq (R "k") (R "ea_pair")
           , .cmpi64 (R "is_list") .eq (R "k") (R "ea_list")
           , .cmpi64 (R "is_rec") .eq (R "k") (R "ea_rec")
           , .cmpi64 (R "is_proj") .eq (R "k") (R "ea_proj")
           , .cmpi64 (R "is_bin") .eq (R "k") (R "ea_bin")
           , .cmpi64 (R "is_if") .eq (R "k") (R "ea_if")
           , .cmpi64 (R "is_let") .eq (R "k") (R "ea_let")
           , .cmpi64 (R "is_fun") .eq (R "k") (R "ea_fun")
           , .cmpi64 (R "is_app") .eq (R "k") (R "ea_app")
           , .cmpi64 (R "is_mat") .eq (R "k") (R "ea_mat")
           ])
      -- 1. Nat / Bool / Str / SStr / Unit / Not
      , .ifI64 (R "out_v") (R "is_nat")
          [ .ops [ .callI64 (R "vn") "tlean_sh_mk_val" [R "ebuf", R "ev_nat", R "a", R "c0"] ] ]
          (R "vn")
          [ .ifI64 (R "r2") (R "is_bool")
              [ .ops [ .callI64 (R "vb") "tlean_sh_mk_val" [R "ebuf", R "ev_bool", R "a", R "c0"] ] ]
              (R "vb")
              [ .ifI64 (R "r3") (R "is_str")
                  [ .ops [ .callI64 (R "vs") "tlean_sh_mk_val" [R "ebuf", R "ev_str", R "a", R "b"] ] ]
                  (R "vs")
                  [ .ifI64 (R "r4") (R "is_sstr")
                      [ .ops [ .callI64 (R "vss") "tlean_sh_eval_sstr" [R "heap", R "sbuf", R "ebuf", R "a", R "b", R "env"] ] ]
                      (R "vss")
                      [ .ifI64 (R "r5") (R "is_unit")
                          [ .ops [ .callI64 (R "vu") "tlean_sh_mk_val" [R "ebuf", R "ev_unit", R "c0", R "c0"] ] ]
                          (R "vu")
                          [ .ifI64 (R "r6") (R "is_unot")
                              [ .ops
                                  ([ .callI64 (R "uv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "a", R "env"] ] ++
                                   eLoadField (R "uva") E_VAL_OFF 3 (R "uv") 1 50 ++
                                   [ .cmpi64 (R "uz") .eq (R "uva") (R "c0")
                                   , .selectI64 (R "unv") (R "uz") (R "c1") (R "c0")
                                   , .callI64 (R "vun") "tlean_sh_mk_val" [R "ebuf", R "ev_bool", R "unv", R "c0"]
                                   ])
                              ]
                              (R "vun")
                              -- 2. Variable / Builtin / Def / Constructor
                              [ .ifI64 (R "r7") (R "is_var")
                                  [ .ops
                                      [ .callI64 (R "ev_hit") "tlean_sh_env_lookup" [R "ebuf", R "env", R "a"]
                                      , .cmpi64 (R "has_ev") .ugt (R "ev_hit") (R "c0")
                                      ]
                                  , .ifI64 (R "var_res") (R "has_ev")
                                      []
                                      (R "ev_hit")
                                      [ .ops
                                          [ .callI64 (R "nil_v") "tlean_sh_mk_val" [R "ebuf", R "ev_nil", R "c0", R "c0"]
                                          , .constI64 (R "hb_lr") hLRng
                                          , .constI64 (R "hb_lrep") hLRep
                                          , .constI64 (R "hb_lz") hLZip
                                          , .constI64 (R "hb_lm") hLMap
                                          , .constI64 (R "hb_lf") hLFld
                                          , .constI64 (R "hb_ll") hLLen
                                          , .constI64 (R "hb_le") hLEmp
                                          , .constI64 (R "hb_si") hSInt
                                          , .constI64 (R "hb_sha") hSha
                                          , .constI64 (R "hb_pf") hFst
                                          , .constI64 (R "hb_ps") hSnd
                                          , .constI64 (R "hb_ns") hSuc
                                          , .constI64 (R "hb_tos") hToS
                                          , .constI64 (R "hb_some") hSome
                                          , .constI64 (R "hb_none") hNone
                                          , .cmpi64 (R "i_0") .eq (R "a") (R "hb_lr")
                                          , .cmpi64 (R "i_1") .eq (R "a") (R "hb_lrep")
                                          , .cmpi64 (R "i_2") .eq (R "a") (R "hb_lz")
                                          , .cmpi64 (R "i_3") .eq (R "a") (R "hb_lm")
                                          , .cmpi64 (R "i_4") .eq (R "a") (R "hb_lf")
                                          , .cmpi64 (R "i_5") .eq (R "a") (R "hb_ll")
                                          , .cmpi64 (R "i_6") .eq (R "a") (R "hb_le")
                                          , .cmpi64 (R "i_7") .eq (R "a") (R "hb_si")
                                          , .cmpi64 (R "i_8") .eq (R "a") (R "hb_sha")
                                          , .cmpi64 (R "i_9") .eq (R "a") (R "hb_pf")
                                          , .cmpi64 (R "i_10") .eq (R "a") (R "hb_ps")
                                          , .cmpi64 (R "i_11") .eq (R "a") (R "hb_ns")
                                          , .cmpi64 (R "i_12") .eq (R "a") (R "hb_tos")
                                          , .cmpi64 (R "i_13") .eq (R "a") (R "hb_some")
                                          , .cmpi64 (R "i_14") .eq (R "a") (R "hb_none")
                                          , .constI64 (R "bid_0") EB_LIST_RANGE
                                          , .constI64 (R "bid_1") EB_LIST_REPLICATE
                                          , .constI64 (R "bid_2") EB_LIST_ZIP
                                          , .constI64 (R "bid_3") EB_LIST_MAP
                                          , .constI64 (R "bid_4") EB_LIST_FOLDL
                                          , .constI64 (R "bid_5") EB_LIST_LENGTH
                                          , .constI64 (R "bid_6") EB_LIST_ISEMPTY
                                          , .constI64 (R "bid_7") EB_STR_INTERCALATE
                                          , .constI64 (R "bid_8") EB_SHA256_HEX
                                          , .constI64 (R "bid_9") EB_PROD_FST
                                          , .constI64 (R "bid_10") EB_PROD_SND
                                          , .constI64 (R "bid_11") EB_NAT_SUCC
                                          , .constI64 (R "bid_12") EB_TO_STRING
                                          , .constI64 (R "bid_13") EB_SOME
                                          , .selectI64 (R "b_13") (R "i_13") (R "bid_13") (R "c0")
                                          , .selectI64 (R "b_12") (R "i_12") (R "bid_12") (R "b_13")
                                          , .selectI64 (R "b_11") (R "i_11") (R "bid_11") (R "b_12")
                                          , .selectI64 (R "b_10") (R "i_10") (R "bid_10") (R "b_11")
                                          , .selectI64 (R "b_9") (R "i_9") (R "bid_9") (R "b_10")
                                          , .selectI64 (R "b_8") (R "i_8") (R "bid_8") (R "b_9")
                                          , .selectI64 (R "b_7") (R "i_7") (R "bid_7") (R "b_8")
                                          , .selectI64 (R "b_6") (R "i_6") (R "bid_6") (R "b_7")
                                          , .selectI64 (R "b_5") (R "i_5") (R "bid_5") (R "b_6")
                                          , .selectI64 (R "b_4") (R "i_4") (R "bid_4") (R "b_5")
                                          , .selectI64 (R "b_3") (R "i_3") (R "bid_3") (R "b_4")
                                          , .selectI64 (R "b_2") (R "i_2") (R "bid_2") (R "b_3")
                                          , .selectI64 (R "b_1") (R "i_1") (R "bid_1") (R "b_2")
                                          , .selectI64 (R "b_fin") (R "i_0") (R "bid_0") (R "b_1")
                                          , .cmpi64 (R "is_blt") .ugt (R "b_fin") (R "c0")
                                          ]
                                      , .ifI64 (R "v_blt") (R "is_blt")
                                          [ .ops [ .callI64 (R "blv") "tlean_sh_mk_val" [R "ebuf", R "ev_blt", R "b_fin", R "nil_v"] ] ]
                                          (R "blv")
                                          [ .ifI64 (R "v_non") (R "i_14")
                                              [ .ops [ .callI64 (R "nv") "tlean_sh_mk_val" [R "ebuf", R "ev_ctor", R "hb_none", R "nil_v"] ] ]
                                              (R "nv")
                                              -- Check def table then ctor table
                                              [ .ops
                                                  [ .callI64 (R "didx") "tlean_sh_lookup_def" [R "heap", R "a"]
                                                  , .cmpi64 (R "dn1") .eq (R "didx") (R "neg1")
                                                  , .selectI64 (R "has_d64") (R "dn1") (R "c0") (R "c1")
                                                  , .cmpi64 (R "has_d") .eq (R "has_d64") (R "c1")
                                                  ]
                                              , .ifI64 (R "v_def") (R "has_d")
                                                  [ .ops
                                                      (shLoadArrE (R "dcache") SH_DEF_CACHE (R "didx") 60 ++
                                                       [ .cmpi64 (R "has_dc") .ugt (R "dcache") (R "c0") ])
                                                  , .ifI64 (R "dcv") (R "has_dc")
                                                      []
                                                      (R "dcache")
                                                      [ .ops
                                                          ([ .callI64 (R "dast") "tlean_sh_parse_def" [R "heap", R "sbuf", R "ebuf", R "didx"]
                                                           , .callI64 (R "dv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "dast", R "c0"]
                                                           ] ++
                                                           shStoreArrE SH_DEF_CACHE (R "didx") (R "dv") 70)
                                                      ]
                                                      (R "dv")
                                                  ]
                                                  (R "dcv")
                                                  [ .ops
                                                      [ .cmpi64 (R "uq") .ugt (R "b") (R "c0")
                                                      , .selectI64 (R "lk_h") (R "uq") (R "b") (R "a")
                                                      , .selectI64 (R "lk_f") (R "uq") (R "c1") (R "c0")
                                                      , .callI64 (R "cidx") "tlean_sh_lookup_ctor" [R "heap", R "lk_h", R "lk_f"]
                                                      , .cmpi64 (R "cn1") .eq (R "cidx") (R "neg1")
                                                      , .selectI64 (R "has_c64") (R "cn1") (R "c0") (R "c1")
                                                      , .cmpi64 (R "has_c") .eq (R "has_c64") (R "c1")
                                                      ]
                                                  , .ifI64 (R "v_ct") (R "has_c")
                                                      [ .ops
                                                          (shLoadArrE (R "car") SH_CTOR_ARITY (R "cidx") 80 ++
                                                           [ .cmpi64 (R "car0") .eq (R "car") (R "c0") ])
                                                      , .ifI64 (R "ct_v") (R "car0")
                                                          [ .ops [ .callI64 (R "ct0") "tlean_sh_mk_val" [R "ebuf", R "ev_ctor", R "a", R "nil_v"] ] ]
                                                          (R "ct0")
                                                          [ .ops
                                                              [ .callI64 (R "pr_c") "tlean_sh_mk_val" [R "ebuf", R "ev_pair", R "car", R "nil_v"]
                                                              , .callI64 (R "ctf") "tlean_sh_mk_val" [R "ebuf", R "ev_cfn", R "a", R "pr_c"]
                                                              ]
                                                          ]
                                                          (R "ctf")
                                                      ]
                                                      (R "ct_v")
                                                      []
                                                      (R "c0")
                                                  ]
                                                  (R "v_ct")
                                              ]
                                              (R "v_def")
                                          ]
                                          (R "v_non")
                                      ]
                                      (R "v_blt")
                                  ]
                                  (R "var_res")
                                  -- 3. Pair
                                  [ .ifI64 (R "r8") (R "is_pair")
                                      [ .ops
                                          [ .callI64 (R "va") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "a", R "env"]
                                          , .callI64 (R "vb") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "b", R "env"]
                                          , .callI64 (R "vp") "tlean_sh_mk_val" [R "ebuf", R "ev_pair", R "va", R "vb"]
                                          ]
                                      ]
                                      (R "vp")
                                      -- 4. List literal
                                      [ .ifI64 (R "r9") (R "is_list")
                                          [ .ops [ .callI64 (R "l0") "tlean_sh_mk_val" [R "ebuf", R "ev_nil", R "c0", R "c0"] ]
                                          , .whileStmts "evl" [R "a", R "l0"]
                                              [R "lc", R "lacc"]
                                              [ .cmpi64 (R "lnz") .ugt (R "lc") (R "c0") ]
                                              (R "lnz")
                                              [R "blc", R "blacc"]
                                              [ .ops
                                                  (eLoadField (R "ehd") E_AST_OFF 4 (R "blc") 1 90 ++
                                                   eLoadField (R "etl") E_AST_OFF 4 (R "blc") 2 95 ++
                                                   [ .callI64 (R "vh") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "ehd", R "env"]
                                                   , .callI64 (R "nlacc") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "vh", R "blacc"]
                                                   ])
                                              ]
                                              [R "etl", R "nlacc"]
                                          , .ops [ .callI64 (R "vls") "tlean_sh_list_reverse" [R "ebuf", (.proj "evl" 1)] ]
                                          ]
                                          (R "vls")
                                          -- 5. Record literal (with automatic default `[]` for `stmts`/`externs`/`globals` if omitted)
                                          [ .ifI64 (R "r10") (R "is_rec")
                                              [ .ops [ .callI64 (R "r0") "tlean_sh_mk_val" [R "ebuf", R "ev_nil", R "c0", R "c0"] ]
                                              , .whileStmts "evr" [R "a", R "r0"]
                                                  [R "rc", R "racc"]
                                                  [ .cmpi64 (R "rnz") .ugt (R "rc") (R "c0") ]
                                                  (R "rnz")
                                                  [R "brc", R "bracc"]
                                                  [ .ops
                                                      (eLoadField (R "rfa") E_AST_OFF 4 (R "brc") 1 100 ++
                                                       eLoadField (R "rnt") E_AST_OFF 4 (R "brc") 2 105 ++
                                                       eLoadField (R "rfh") E_AST_OFF 4 (R "brc") 3 110 ++
                                                       [ .callI64 (R "rfv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "rfa", R "env"]
                                                       , .callI64 (R "fnh") "tlean_sh_mk_val" [R "ebuf", R "ev_nat", R "rfh", R "c0"]
                                                       , .callI64 (R "fpr") "tlean_sh_mk_val" [R "ebuf", R "ev_pair", R "fnh", R "rfv"]
                                                       , .callI64 (R "nracc") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "fpr", R "bracc"]
                                                       ])
                                                  ]
                                                  [R "rnt", R "nracc"]
                                              , .ops [ .callI64 (R "vrec") "tlean_sh_mk_val" [R "ebuf", R "ev_rec", (.proj "evr" 1), R "c0"] ]
                                              ]
                                              (R "vrec")
                                              -- 6. Projection (`x.1`, `x.2`, `x.field`, `xs.map`, `xs.foldl`, `xs.zip`, `xs.length`, `xs.isEmpty`)
                                              [ .ifI64 (R "r11") (R "is_proj")
                                                  [ .ops
                                                      ([ .callI64 (R "pv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "a", R "env"] ] ++
                                                       eLoadField (R "pvk") E_VAL_OFF 3 (R "pv") 0 120 ++
                                                       eLoadField (R "pva") E_VAL_OFF 3 (R "pv") 1 125 ++
                                                       eLoadField (R "pvb") E_VAL_OFF 3 (R "pv") 2 130 ++
                                                       [ .cmpi64 (R "p_1") .eq (R "b") (R "c1")
                                                       , .cmpi64 (R "p_2") .eq (R "b") (R "c2")
                                                       , .cmpi64 (R "is_pr") .eq (R "pvk") (R "ev_pair")
                                                       , .andi1 (R "pr1") (R "is_pr") (R "p_1")
                                                       , .andi1 (R "pr2") (R "is_pr") (R "p_2")
                                                       , .cmpi64 (R "is_rc") .eq (R "pvk") (R "ev_rec")
                                                       ])
                                                  , .ifI64 (R "prj_r") (R "pr1")
                                                      []
                                                      (R "pva")
                                                      [ .ifI64 (R "prj_r2") (R "pr2")
                                                          []
                                                          (R "pvb")
                                                          [ .ifI64 (R "prj_r3") (R "is_rc")
                                                              [ .whileStmts "flk" [R "pva", R "c0"]
                                                                  [R "fc", R "ff"]
                                                                  [ .cmpi64 (R "fnz") .ugt (R "fc") (R "c0")
                                                                  , .cmpi64 (R "ff0") .eq (R "ff") (R "c0")
                                                                  , .andi1 (R "fgo") (R "fnz") (R "ff0")
                                                                  ]
                                                                  (R "fgo")
                                                                  [R "bfc", R "bff"]
                                                                  [ .ops
                                                                      (eLoadField (R "f_hd") E_VAL_OFF 3 (R "bfc") 1 135 ++
                                                                       eLoadField (R "f_tl") E_VAL_OFF 3 (R "bfc") 2 140 ++
                                                                       eLoadField (R "f_k") E_VAL_OFF 3 (R "f_hd") 1 145 ++
                                                                       eLoadField (R "f_v") E_VAL_OFF 3 (R "f_hd") 2 150 ++
                                                                       eLoadField (R "f_kh") E_VAL_OFF 3 (R "f_k") 1 155 ++
                                                                       [ .cmpi64 (R "fhit") .eq (R "f_kh") (R "b")
                                                                       , .selectI64 (R "nff") (R "fhit") (R "f_v") (R "c0")
                                                                       ])
                                                                  ]
                                                                  [R "f_tl", R "nff"]
                                                              -- Default `[]` if field missing (`stmts`, `externs`, `globals`, `ops`)
                                                              , .ops [ .cmpi64 (R "miss_f") .eq (.proj "flk" 1) (R "c0") ]
                                                              , .ifI64 (R "rec_fv") (R "miss_f")
                                                                  [ .ops [ .callI64 (R "nil_df") "tlean_sh_mk_val" [R "ebuf", R "ev_nil", R "c0", R "c0"] ] ]
                                                                  (R "nil_df")
                                                                  []
                                                                  (.proj "flk" 1)
                                                              ]
                                                              (R "rec_fv")
                                                              -- List/String method dispatch (`.map`, `.foldl`, `.zip`, `.length`, `.isEmpty`)
                                                              [ .ops
                                                                  [ .constI64 (R "hm_map") hMap
                                                                  , .constI64 (R "hm_fld") hFoldl
                                                                  , .constI64 (R "hm_zip") hZip
                                                                  , .constI64 (R "hm_len") hLen
                                                                  , .constI64 (R "hm_emp") hIsEmpty
                                                                  , .cmpi64 (R "im_map") .eq (R "b") (R "hm_map")
                                                                  , .cmpi64 (R "im_fld") .eq (R "b") (R "hm_fld")
                                                                  , .cmpi64 (R "im_zip") .eq (R "b") (R "hm_zip")
                                                                  , .cmpi64 (R "im_len") .eq (R "b") (R "hm_len")
                                                                  , .cmpi64 (R "im_emp") .eq (R "b") (R "hm_emp")
                                                                  , .callI64 (R "nil_m") "tlean_sh_mk_val" [R "ebuf", R "ev_nil", R "c0", R "c0"]
                                                                  , .callI64 (R "arg1_m") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "pv", R "nil_m"]
                                                                  ]
                                                              , .ifI64 (R "m_r1") (R "im_len")
                                                                  [ .ops
                                                                      [ .constI64 (R "bl_l") EB_LIST_LENGTH
                                                                      , .callI64 (R "mlv") "tlean_sh_call_builtin" [R "heap", R "sbuf", R "ebuf", R "bl_l", R "arg1_m"]
                                                                      ]
                                                                  ]
                                                                  (R "mlv")
                                                                  [ .ifI64 (R "m_r2") (R "im_emp")
                                                                      [ .ops
                                                                          [ .constI64 (R "bl_e") EB_LIST_ISEMPTY
                                                                          , .callI64 (R "mev") "tlean_sh_call_builtin" [R "heap", R "sbuf", R "ebuf", R "bl_e", R "arg1_m"]
                                                                          ]
                                                                      ]
                                                                      (R "mev")
                                                                      [ .ifI64 (R "m_r3") (R "im_map")
                                                                          -- `xs.map` = `fun f => List.map f xs`
                                                                          [ .ops
                                                                              [ .constI64 (R "p_x") (shHashBytes [95, 95, 102])
                                                                              , .constI64 (R "ea_pv") EA_PAT_VAR
                                                                              , .constI64 (R "ea_vr") EA_VAR
                                                                              , .constI64 (R "ea_ap") EA_APP
                                                                              , .constI64 (R "ea_fn") EA_FUN
                                                                              , .constI64 (R "p_xs") (shHashBytes [95, 95, 120, 115])
                                                                              , .constI64 (R "h_lm") hLMap
                                                                              , .callI64 (R "ef") "tlean_sh_mk_ast" [R "ebuf", R "ea_vr", R "p_x", R "c0", R "c0"]
                                                                              , .callI64 (R "exs") "tlean_sh_mk_ast" [R "ebuf", R "ea_vr", R "p_xs", R "c0", R "c0"]
                                                                              , .callI64 (R "elm") "tlean_sh_mk_ast" [R "ebuf", R "ea_vr", R "h_lm", R "h_lm", R "c0"]
                                                                              , .callI64 (R "ea1") "tlean_sh_mk_ast" [R "ebuf", R "ea_ap", R "elm", R "ef", R "c0"]
                                                                              , .callI64 (R "ea2") "tlean_sh_mk_ast" [R "ebuf", R "ea_ap", R "ea1", R "exs", R "c0"]
                                                                              , .callI64 (R "epf") "tlean_sh_mk_ast" [R "ebuf", R "ea_pv", R "p_x", R "c0", R "c0"]
                                                                              , .callI64 (R "efn") "tlean_sh_mk_ast" [R "ebuf", R "ea_fn", R "epf", R "ea2", R "c0"]
                                                                              , .callI64 (R "me_xs") "tlean_sh_env_bind" [R "ebuf", R "c0", R "p_xs", R "pv"]
                                                                              , .callI64 (R "cl_m") "tlean_sh_mk_val" [R "ebuf", R "ev_clos", R "efn", R "me_xs"]
                                                                              ]
                                                                          ]
                                                                          (R "cl_m")
                                                                          [ .ifI64 (R "m_r4") (R "im_fld")
                                                                              -- `xs.foldl` = `fun f init => List.foldl f init xs`
                                                                              [ .ops
                                                                                  [ .constI64 (R "p_f") (shHashBytes [95, 95, 102])
                                                                                  , .constI64 (R "p_in") (shHashBytes [95, 95, 105])
                                                                                  , .constI64 (R "p_xsf") (shHashBytes [95, 95, 120, 115])
                                                                                  , .constI64 (R "ea_pvf") EA_PAT_VAR
                                                                                  , .constI64 (R "ea_vrf") EA_VAR
                                                                                  , .constI64 (R "ea_apf") EA_APP
                                                                                  , .constI64 (R "ea_fnf") EA_FUN
                                                                                  , .constI64 (R "h_lf") hLFld
                                                                                  , .callI64 (R "eff") "tlean_sh_mk_ast" [R "ebuf", R "ea_vrf", R "p_f", R "c0", R "c0"]
                                                                                  , .callI64 (R "ein") "tlean_sh_mk_ast" [R "ebuf", R "ea_vrf", R "p_in", R "c0", R "c0"]
                                                                                  , .callI64 (R "exsf") "tlean_sh_mk_ast" [R "ebuf", R "ea_vrf", R "p_xsf", R "c0", R "c0"]
                                                                                  , .callI64 (R "elf") "tlean_sh_mk_ast" [R "ebuf", R "ea_vrf", R "h_lf", R "h_lf", R "c0"]
                                                                                  , .callI64 (R "eaf1") "tlean_sh_mk_ast" [R "ebuf", R "ea_apf", R "elf", R "eff", R "c0"]
                                                                                  , .callI64 (R "eaf2") "tlean_sh_mk_ast" [R "ebuf", R "ea_apf", R "eaf1", R "ein", R "c0"]
                                                                                  , .callI64 (R "eaf3") "tlean_sh_mk_ast" [R "ebuf", R "ea_apf", R "eaf2", R "exsf", R "c0"]
                                                                                  , .callI64 (R "epi") "tlean_sh_mk_ast" [R "ebuf", R "ea_pvf", R "p_in", R "c0", R "c0"]
                                                                                  , .callI64 (R "efni") "tlean_sh_mk_ast" [R "ebuf", R "ea_fnf", R "epi", R "eaf3", R "c0"]
                                                                                  , .callI64 (R "epff") "tlean_sh_mk_ast" [R "ebuf", R "ea_pvf", R "p_f", R "c0", R "c0"]
                                                                                  , .callI64 (R "efnf") "tlean_sh_mk_ast" [R "ebuf", R "ea_fnf", R "epff", R "efni", R "c0"]
                                                                                  , .callI64 (R "fe_xs") "tlean_sh_env_bind" [R "ebuf", R "c0", R "p_xsf", R "pv"]
                                                                                  , .callI64 (R "cl_f") "tlean_sh_mk_val" [R "ebuf", R "ev_clos", R "efnf", R "fe_xs"]
                                                                                  ]
                                                                              ]
                                                                              (R "cl_f")
                                                                              -- `xs.zip` = `List.zip xs`
                                                                              [ .ifI64 (R "m_r5") (R "im_zip")
                                                                                  [ .ops
                                                                                      [ .constI64 (R "bl_z") EB_LIST_ZIP
                                                                                      , .callI64 (R "cl_z") "tlean_sh_mk_val" [R "ebuf", R "ev_blt", R "bl_z", R "arg1_m"]
                                                                                      ]
                                                                                  ]
                                                                                  (R "cl_z")
                                                                                  []
                                                                                  (R "c0")
                                                                              ]
                                                                              (R "m_r5")
                                                                          ]
                                                                          (R "m_r4")
                                                                      ]
                                                                      (R "m_r3")
                                                                  ]
                                                                  (R "m_r2")
                                                              ]
                                                              (R "m_r1")
                                                          ]
                                                          (R "prj_r3")
                                                      ]
                                                      (R "prj_r2")
                                                  ]
                                                  (R "prj_r")
                                              -- 7. Binary ops
                                              [ .ifI64 (R "r12") (R "is_bin")
                                                  [ .ops
                                                      ([ .callI64 (R "lv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "b", R "env"]
                                                       , .callI64 (R "rv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "c", R "env"]
                                                       ] ++
                                                       eLoadField (R "lk") E_VAL_OFF 3 (R "lv") 0 160 ++
                                                       eLoadField (R "la") E_VAL_OFF 3 (R "lv") 1 165 ++
                                                       eLoadField (R "ra") E_VAL_OFF 3 (R "rv") 1 170 ++
                                                       [ .constI64 (R "tk_pl") SH_TK_PLUS
                                                       , .constI64 (R "tk_mn") SH_TK_MINUS
                                                       , .constI64 (R "tk_st") SH_TK_STAR
                                                       , .constI64 (R "tk_sl") SH_TK_SLASH
                                                       , .constI64 (R "tk_md") SH_TK_MOD
                                                       , .constI64 (R "tk_ap") SH_TK_APPEND
                                                       , .constI64 (R "tk_cn") SH_TK_CONS
                                                       , .constI64 (R "tk_ee") SH_TK_EQEQ
                                                       , .constI64 (R "tk_ne") SH_TK_NE
                                                       , .constI64 (R "tk_lt") SH_TK_LT
                                                       , .constI64 (R "tk_le") SH_TK_LE
                                                       , .constI64 (R "tk_gt") SH_TK_GT
                                                       , .constI64 (R "tk_ge") SH_TK_GE
                                                       , .constI64 (R "tk_an") SH_TK_AND
                                                       , .constI64 (R "tk_or") SH_TK_OR
                                                       , .cmpi64 (R "b_ap") .eq (R "a") (R "tk_ap")
                                                       , .cmpi64 (R "b_cn") .eq (R "a") (R "tk_cn")
                                                       , .cmpi64 (R "b_ee") .eq (R "a") (R "tk_ee")
                                                       , .cmpi64 (R "b_ne") .eq (R "a") (R "tk_ne")
                                                       , .cmpi64 (R "b_an") .eq (R "a") (R "tk_an")
                                                       , .cmpi64 (R "b_or") .eq (R "a") (R "tk_or")
                                                       ])
                                                  , .ifI64 (R "bn_r") (R "b_ap")
                                                      [ .ops [ .cmpi64 (R "s_ap") .eq (R "lk") (R "ev_str") ]
                                                      , .ifI64 (R "ap_v") (R "s_ap")
                                                          [ .ops [ .callI64 (R "sc") "tlean_sh_str_concat" [R "heap", R "sbuf", R "ebuf", R "lv", R "rv"] ] ]
                                                          (R "sc")
                                                          [ .ops [ .callI64 (R "la_v") "tlean_sh_list_append" [R "ebuf", R "lv", R "rv"] ] ]
                                                          (R "la_v")
                                                      ]
                                                      (R "ap_v")
                                                      [ .ifI64 (R "bn_r2") (R "b_cn")
                                                          [ .ops [ .callI64 (R "cnv") "tlean_sh_mk_val" [R "ebuf", R "ev_cons", R "lv", R "rv"] ] ]
                                                          (R "cnv")
                                                          [ .ifI64 (R "bn_r3") (R "b_ee")
                                                              [ .ops
                                                                  [ .callI64 (R "eqv") "tlean_sh_val_eq" [R "sbuf", R "ebuf", R "lv", R "rv"]
                                                                  , .callI64 (R "eqbv") "tlean_sh_mk_val" [R "ebuf", R "ev_bool", R "eqv", R "c0"]
                                                                  ]
                                                              ]
                                                              (R "eqbv")
                                                              [ .ifI64 (R "bn_r4") (R "b_ne")
                                                                  [ .ops
                                                                      [ .callI64 (R "nev0") "tlean_sh_val_eq" [R "sbuf", R "ebuf", R "lv", R "rv"]
                                                                      , .cmpi64 (R "nez") .eq (R "nev0") (R "c0")
                                                                      , .selectI64 (R "nev") (R "nez") (R "c1") (R "c0")
                                                                      , .callI64 (R "nebv") "tlean_sh_mk_val" [R "ebuf", R "ev_bool", R "nev", R "c0"]
                                                                      ]
                                                                  ]
                                                                  (R "nebv")
                                                                  [ .ifI64 (R "bn_r5") (R "b_an")
                                                                      [ .ops
                                                                          [ .cmpi64 (R "la_t") .ugt (R "la") (R "c0")
                                                                          , .cmpi64 (R "ra_t") .ugt (R "ra") (R "c0")
                                                                          , .andi1 (R "ba_t") (R "la_t") (R "ra_t")
                                                                          , .selectI64 (R "bav") (R "ba_t") (R "c1") (R "c0")
                                                                          , .callI64 (R "babv") "tlean_sh_mk_val" [R "ebuf", R "ev_bool", R "bav", R "c0"]
                                                                          ]
                                                                      ]
                                                                      (R "babv")
                                                                      [ .ifI64 (R "bn_r6") (R "b_or")
                                                                          [ .ops
                                                                              [ .cmpi64 (R "la_o") .ugt (R "la") (R "c0")
                                                                              , .cmpi64 (R "ra_o") .ugt (R "ra") (R "c0")
                                                                              , .ori1 (R "bo_t") (R "la_o") (R "ra_o")
                                                                              , .selectI64 (R "bov") (R "bo_t") (R "c1") (R "c0")
                                                                              , .callI64 (R "bobv") "tlean_sh_mk_val" [R "ebuf", R "ev_bool", R "bov", R "c0"]
                                                                              ]
                                                                          ]
                                                                          (R "bobv")
                                                                          -- Numeric arithmetic & comparisons (`+`, `-`, `*`, `/`, `%`, `<`, `<=`, `>`, `>=`)
                                                                          [ .ops
                                                                              [ .cmpi64 (R "n_pl") .eq (R "a") (R "tk_pl")
                                                                              , .cmpi64 (R "n_mn") .eq (R "a") (R "tk_mn")
                                                                              , .cmpi64 (R "n_st") .eq (R "a") (R "tk_st")
                                                                              , .cmpi64 (R "n_sl") .eq (R "a") (R "tk_sl")
                                                                              , .cmpi64 (R "n_md") .eq (R "a") (R "tk_md")
                                                                              , .cmpi64 (R "n_lt") .eq (R "a") (R "tk_lt")
                                                                              , .cmpi64 (R "n_le") .eq (R "a") (R "tk_le")
                                                                              , .cmpi64 (R "n_gt") .eq (R "a") (R "tk_gt")
                                                                              , .cmpi64 (R "n_ge") .eq (R "a") (R "tk_ge")
                                                                              , .addi64 (R "v_pl") (R "la") (R "ra")
                                                                              , .cmpi64 (R "sub_lt") .ult (R "la") (R "ra")
                                                                              , .subi64 (R "v_mn0") (R "la") (R "ra")
                                                                              , .selectI64 (R "v_mn") (R "sub_lt") (R "c0") (R "v_mn0")
                                                                              , .mulI64 (R "v_st") (R "la") (R "ra")
                                                                              , .cmpi64 (R "ra0") .eq (R "ra") (R "c0")
                                                                              , .selectI64 (R "ra_safe") (R "ra0") (R "c1") (R "ra")
                                                                              , .divui64 (R "v_sl0") (R "la") (R "ra_safe")
                                                                              , .selectI64 (R "v_sl") (R "ra0") (R "c0") (R "v_sl0")
                                                                              , .remui64 (R "v_md0") (R "la") (R "ra_safe")
                                                                              , .selectI64 (R "v_md") (R "ra0") (R "la") (R "v_md0")
                                                                              , .cmpi64 (R "clt") .ult (R "la") (R "ra")
                                                                              , .cmpi64 (R "cgt") .ugt (R "la") (R "ra")
                                                                              , .cmpi64 (R "ceq") .eq (R "la") (R "ra")
                                                                              , .ori1 (R "cle") (R "clt") (R "ceq")
                                                                              , .ori1 (R "cge") (R "cgt") (R "ceq")
                                                                              , .selectI64 (R "v_lt") (R "clt") (R "c1") (R "c0")
                                                                              , .selectI64 (R "v_le") (R "cle") (R "c1") (R "c0")
                                                                              , .selectI64 (R "v_gt") (R "cgt") (R "c1") (R "c0")
                                                                              , .selectI64 (R "v_ge") (R "cge") (R "c1") (R "c0")
                                                                              , .ori1 (R "c01") (R "n_lt") (R "n_le")
                                                                              , .ori1 (R "c23") (R "n_gt") (R "n_ge")
                                                                              , .ori1 (R "is_cmp") (R "c01") (R "c23")
                                                                              , .selectI64 (R "nv1") (R "n_ge") (R "v_ge") (R "v_lt")
                                                                              , .selectI64 (R "nv2") (R "n_gt") (R "v_gt") (R "nv1")
                                                                              , .selectI64 (R "nv3") (R "n_le") (R "v_le") (R "nv2")
                                                                              , .selectI64 (R "nv4") (R "n_md") (R "v_md") (R "nv3")
                                                                              , .selectI64 (R "nv5") (R "n_sl") (R "v_sl") (R "nv4")
                                                                              , .selectI64 (R "nv6") (R "n_st") (R "v_st") (R "nv5")
                                                                              , .selectI64 (R "nv7") (R "n_mn") (R "v_mn") (R "nv6")
                                                                              , .selectI64 (R "nv8") (R "n_pl") (R "v_pl") (R "nv7")
                                                                              , .selectI64 (R "vk_fin") (R "is_cmp") (R "ev_bool") (R "ev_nat")
                                                                              , .callI64 (R "nres") "tlean_sh_mk_val" [R "ebuf", R "vk_fin", R "nv8", R "c0"]
                                                                              ]
                                                                          ]
                                                                          (R "nres")
                                                                      ]
                                                                      (R "bn_r6")
                                                                  ]
                                                                  (R "bn_r5")
                                                              ]
                                                              (R "bn_r4")
                                                          ]
                                                          (R "bn_r3")
                                                      ]
                                                      (R "bn_r2")
                                                  ]
                                                  (R "bn_r")
                                              -- 8. If / Let / Fun / App / Match
                                              [ .ifI64 (R "r13") (R "is_if")
                                                  [ .ops
                                                      ([ .callI64 (R "cv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "a", R "env"] ] ++
                                                       eLoadField (R "cva") E_VAL_OFF 3 (R "cv") 1 180 ++
                                                       [ .cmpi64 (R "ct") .ugt (R "cva") (R "c0") ])
                                                  , .ifI64 (R "ifv") (R "ct")
                                                      [ .ops [ .callI64 (R "tv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "b", R "env"] ] ]
                                                      (R "tv")
                                                      [ .ops [ .callI64 (R "ev_e") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "c", R "env"] ] ]
                                                      (R "ev_e")
                                                  ]
                                                  (R "ifv")
                                                  [ .ifI64 (R "r14") (R "is_let")
                                                      [ .ops
                                                          [ .callI64 (R "lv_l") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "b", R "env"]
                                                          , .callI64 (R "lenv") "tlean_sh_bind_pat" [R "ebuf", R "a", R "lv_l", R "env"]
                                                          , .callI64 (R "lbv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "c", R "lenv"]
                                                          ]
                                                      ]
                                                      (R "lbv")
                                                      [ .ifI64 (R "r15") (R "is_fun")
                                                          [ .ops [ .callI64 (R "fcl") "tlean_sh_mk_val" [R "ebuf", R "ev_clos", R "ast", R "env"] ] ]
                                                          (R "fcl")
                                                          [ .ifI64 (R "r16") (R "is_app")
                                                              [ .ops
                                                                  [ .callI64 (R "fnv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "a", R "env"]
                                                                  , .callI64 (R "argv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "b", R "env"]
                                                                  , .callI64 (R "apv") "tlean_sh_apply" [R "heap", R "sbuf", R "ebuf", R "fnv", R "argv"]
                                                                  ]
                                                              ]
                                                              (R "apv")
                                                              -- Match
                                                              [ .ifI64 (R "r17") (R "is_mat")
                                                                  [ .ops [ .callI64 (R "scv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "a", R "env"] ]
                                                                  , .whileStmts "mt" [R "b", R "c0"]
                                                                      [R "mc", R "mv"]
                                                                      [ .cmpi64 (R "mnz") .ugt (R "mc") (R "c0")
                                                                      , .cmpi64 (R "mv0") .eq (R "mv") (R "c0")
                                                                      , .andi1 (R "mgo") (R "mnz") (R "mv0")
                                                                      ]
                                                                      (R "mgo")
                                                                      [R "bmc", R "bmv"]
                                                                      [ .ops
                                                                          (eLoadField (R "arm") E_AST_OFF 4 (R "bmc") 1 190 ++
                                                                           eLoadField (R "anxt") E_AST_OFF 4 (R "bmc") 2 195 ++
                                                                           eLoadField (R "apat") E_AST_OFF 4 (R "arm") 1 200 ++
                                                                           eLoadField (R "arhs") E_AST_OFF 4 (R "arm") 2 205 ++
                                                                           [ .callI64 (R "menv") "tlean_sh_match_pat" [R "ebuf", R "apat", R "scv", R "env"]
                                                                           , .cmpi64 (R "mhit_n1") .eq (R "menv") (R "neg1")
                                                                           , .selectI64 (R "mh64") (R "mhit_n1") (R "c0") (R "c1")
                                                                           , .cmpi64 (R "mhit") .eq (R "mh64") (R "c1")
                                                                           ])
                                                                      , .ifI64 (R "nmv") (R "mhit")
                                                                          [ .ops [ .callI64 (R "mrv") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "arhs", R "menv"] ] ]
                                                                          (R "mrv")
                                                                          []
                                                                          (R "c0")
                                                                      ]
                                                                      [R "anxt", R "nmv"]
                                                                  ]
                                                                  (.proj "mt" 1)
                                                                  []
                                                                  (R "c0")
                                                              ]
                                                              (R "r17")
                                                          ]
                                                          (R "r16")
                                                      ]
                                                      (R "r15")
                                                  ]
                                                  (R "r14")
                                              ]
                                              (R "r13")
                                          ]
                                          (R "r12")
                                          ]
                                          (R "r11")
                                      ]
                                      (R "r10")
                                  ]
                                  (R "r9")
                              ]
                              (R "r8")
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
      ]
  }

private def emitCopyBytesToSbuf (bs : List Nat) (offReg : Reg) (tid : Nat) : List MLIROp :=
  let (_, ops) := bs.foldl (fun (acc : Nat × List MLIROp) b =>
    let (idx, curOps) := acc
    let step :=
      [ .constI64 (Reg.tmp (tid + idx * 5)) b
      , .constI64 (Reg.tmp (tid + idx * 5 + 1)) idx
      , .addi64 (Reg.tmp (tid + idx * 5 + 2)) offReg (Reg.tmp (tid + idx * 5 + 1))
      , .trunci64to8 (Reg.tmp (tid + idx * 5 + 3)) (Reg.tmp (tid + idx * 5))
      , .gepI8 (Reg.tmp (tid + idx * 5 + 4)) (R "sbuf") (Reg.tmp (tid + idx * 5 + 2))
      , .storeI8Ptr (Reg.tmp (tid + idx * 5 + 3)) (Reg.tmp (tid + idx * 5 + 4))
      ]
    (idx + 1, curOps ++ step)) (0, [])
  ops

/-- `@tlean_sh_read_spec_val(%heap, %sbuf, %ebuf, %root_dir, %rel_off, %rel_len) -> i64` (`0` on error, else `EV_STR`) -/
def lowerShReadSpecVal : MLIRFunc :=
  { name := "tlean_sh_read_spec_val"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ebuf", .ptr), (R "root_dir", .ptr), (R "rel_off", .i64), (R "rel_len", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_v"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c47") 47
           , .constI64 (R "ev_str") EV_STR
           ] ++
           shLoadHA (R "p0") SH_H_SBUF_LEN 10)
      , .whileStmts "cr" [R "c0", R "p0", R "c0"]
          [R "i", R "dp", R "done"]
          [ .cmpi64 (R "d0") .eq (R "done") (R "c0") ]
          (R "d0")
          [R "bi", R "bdp", R "bdone"]
          [ .ops
              (shLoadByteE (R "ch") (R "root_dir") (R "bi") 20 ++
               [ .cmpi64 (R "ch0") .eq (R "ch") (R "c0")
               , .addi64 (R "bi1") (R "bi") (R "c1")
               , .addi64 (R "bdp1") (R "bdp") (R "c1")
               ])
          , .ifI64 (R "ndp") (R "ch0")
              []
              (R "bdp")
              [ .ops (shStoreByteE (R "ch") (R "sbuf") (R "bdp") 30) ]
              (R "bdp1")
          , .ops [ .selectI64 (R "ndone") (R "ch0") (R "c1") (R "c0") ]
          ]
          [R "bi1", R "ndp", R "ndone"]
      , .ops
          (shStoreByteE (R "c47") (R "sbuf") (.proj "cr" 1) 40 ++
           [ .addi64 (R "dp_s") (.proj "cr" 1) (R "c1") ])
      , .whileStmts "cs" [R "c0", R "dp_s"]
          [R "si", R "sdp"]
          [ .cmpi64 (R "slt") .ult (R "si") (R "rel_len") ]
          (R "slt")
          [R "bsi", R "bsdp"]
          [ .ops
              ([ .addi64 (R "sp") (R "rel_off") (R "bsi") ] ++
               shLoadByteE (R "sb") (R "sbuf") (R "sp") 50 ++
               shStoreByteE (R "sb") (R "sbuf") (R "bsdp") 54 ++
               [ .addi64 (R "nbi") (R "bsi") (R "c1")
               , .addi64 (R "nbdp") (R "bsdp") (R "c1")
               ])
          ]
          [R "nbi", R "nbdp"]
      , .ops
          (shStoreByteE (R "c0") (R "sbuf") (.proj "cs" 1) 60 ++
           [ .addi64 (R "dp_fin") (.proj "cs" 1) (R "c1") ] ++
           shStoreHA SH_H_SBUF_LEN (R "dp_fin") 65 ++
           [ .gepI8 (R "pptr") (R "sbuf") (R "p0")
           , .callI64 (R "rrc") "tlean_sh_read_file" [R "heap", R "sbuf", R "pptr"]
           , .cmpi64 (R "rok") .eq (R "rrc") (R "c0")
           ])
      , .ifI64 (R "out_v") (R "rok")
          [ .ops
              (shLoadHA (R "ro") SH_H_READ_OFF 70 ++
               shLoadHA (R "rl") SH_H_READ_LEN 75 ++
               [ .callI64 (R "sv") "tlean_sh_mk_val" [R "ebuf", R "ev_str", R "ro", R "rl"] ])
          ]
          (R "sv")
          []
          (R "c0")
      ]
  }

/-- The self-host uses one 64-byte buffer slot per provenance input. -/
def selfHostSpecPaths : List (List Nat) :=
    [ [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,75,101,114,110,101,108,47,76,101,118,101,108,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,75,101,114,110,101,108,47,69,120,112,114,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,75,101,114,110,101,108,47,69,110,118,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,75,101,114,110,101,108,47,82,101,100,117,99,101,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,75,101,114,110,101,108,47,84,121,112,101,67,104,101,99,107,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,75,101,114,110,101,108,47,73,110,100,117,99,116,105,118,101,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,75,101,114,110,101,108,47,66,121,116,101,99,111,100,101,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,75,101,114,110,101,108,47,69,120,112,114,65,114,101,110,97,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,70,114,111,110,116,101,110,100,47,83,117,114,102,97,99,101,46,108,101,97,110]
    , [115,112,101,99,115,47,116,108,97,47,75,101,114,110,101,108,69,110,118,76,105,102,101,99,121,99,108,101,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,80,97,114,97,108,108,101,108,84,121,112,101,67,104,101,99,107,101,114,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,73,110,100,117,99,116,105,118,101,75,101,114,110,101,108,83,97,102,101,116,121,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,69,120,112,114,65,114,101,110,97,83,97,102,101,116,121,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,68,101,99,108,82,101,116,101,110,116,105,111,110,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,83,116,114,105,110,103,80,111,111,108,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,69,120,116,101,110,115,105,111,110,82,101,103,105,115,116,114,121,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,72,111,108,101,67,111,110,116,101,120,116,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,69,120,112,111,114,116,67,104,101,99,107,101,114,83,97,102,101,116,121,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,78,97,116,105,118,101,75,101,114,110,101,108,83,97,102,101,116,121,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,83,101,108,102,72,111,115,116,83,97,102,101,116,121,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,79,108,101,97,110,76,111,97,100,101,114,83,97,102,101,116,121,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,69,108,97,98,111,114,97,116,111,114,83,97,102,101,116,121,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,73,110,115,116,97,110,99,101,72,101,97,100,83,97,102,101,116,121,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,82,101,119,114,105,116,101,73,115,111,108,97,116,105,111,110,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,66,105,110,100,105,110,103,65,108,105,97,115,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,76,101,118,101,108,76,105,115,116,82,101,117,115,101,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,84,121,112,101,77,101,109,111,76,105,102,101,116,105,109,101,46,116,108,97]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,70,114,111,110,116,101,110,100,47,78,68,74,115,111,110,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,67,111,100,101,103,101,110,47,78,68,74,115,111,110,76,111,119,101,114,46,108,101,97,110]
    , [115,112,101,99,115,47,116,108,97,47,78,68,74,115,111,110,83,116,114,101,97,109,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,67,111,110,118,101,114,115,105,111,110,67,111,110,116,101,120,116,46,116,108,97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 72, 101, 97, 100, 66, 117, 100, 103, 101, 116, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 83, 116, 114, 101, 97, 109, 82, 101, 108, 101, 97, 115, 101, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 77, 97, 103, 110, 105, 116, 117, 100, 101, 82, 117, 110, 115, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 76, 105, 109, 98, 83, 99, 114, 97, 116, 99, 104, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 66, 105, 116, 119, 105, 115, 101, 71, 97, 116, 101, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 80, 97, 99, 107, 101, 100, 77, 97, 103, 110, 105, 116, 117, 100, 101, 115, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 83, 112, 105, 110, 101, 82, 101, 112, 108, 97, 121, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 77, 101, 109, 111, 82, 111, 119, 115, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 82, 101, 98, 117, 105, 108, 100, 80, 114, 111, 98, 101, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 76, 105, 116, 101, 114, 97, 108, 83, 117, 102, 102, 105, 120, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 80, 114, 111, 111, 102, 84, 114, 105, 97, 108, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 66, 114, 97, 110, 99, 104, 84, 114, 105, 97, 108, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 76, 105, 116, 101, 114, 97, 108, 90, 101, 114, 111, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 76, 101, 116, 84, 114, 105, 97, 108, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 78, 101, 115, 116, 101, 100, 80, 114, 111, 100, 117, 99, 116, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 82, 101, 108, 97, 116, 105, 111, 110, 66, 108, 111, 99, 107, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 83, 121, 109, 98, 111, 108, 83, 108, 111, 116, 115, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 68, 101, 99, 108, 97, 114, 97, 116, 105, 111, 110, 67, 111, 112, 121, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 66, 111, 111, 108, 67, 108, 97, 105, 109, 46, 116, 108, 97]
    , [115,112,101,99,115,47,116,108,97,47,78,68,74,115,111,110,66,117,102,102,101,114,46,116,108,97]
    , [115,112,101,99,115,47,116,108,97,47,69,120,112,111,114,116,72,101,97,112,46,116,108,97]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,67,111,100,101,103,101,110,47,69,120,112,111,114,116,76,111,119,101,114,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,67,111,100,101,103,101,110,47,75,101,114,110,101,108,76,111,119,101,114,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,67,111,100,101,103,101,110,47,77,76,73,82,46,108,101,97,110]
    , [115,112,101,99,115,47,108,101,97,110,47,84,105,116,97,110,105,117,109,47,67,111,100,101,103,101,110,47,83,101,108,102,72,111,115,116,69,118,97,108,76,111,119,101,114,46,108,101,97,110]
    , [115, 112, 101, 99, 115, 47, 108, 101, 97, 110, 47, 84, 105, 116, 97, 110, 105, 117, 109, 47, 75, 101, 114, 110, 101, 108, 47, 70, 108, 97, 116, 78, 98, 69, 46, 108, 101, 97, 110]
    , [115, 112, 101, 99, 115, 47, 108, 101, 97, 110, 47, 84, 105, 116, 97, 110, 105, 117, 109, 47, 75, 101, 114, 110, 101, 108, 47, 76, 97, 122, 121, 67, 108, 111, 115, 117, 114, 101, 46, 108, 101, 97, 110]
    , [115, 112, 101, 99, 115, 47, 108, 101, 97, 110, 47, 84, 105, 116, 97, 110, 105, 117, 109, 47, 75, 101, 114, 110, 101, 108, 47, 78, 98, 69, 46, 108, 101, 97, 110]
    , [115, 112, 101, 99, 115, 47, 108, 101, 97, 110, 47, 84, 105, 116, 97, 110, 105, 117, 109, 47, 75, 101, 114, 110, 101, 108, 47, 87, 104, 110, 102, 84, 104, 117, 110, 107, 46, 108, 101, 97, 110]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 67, 108, 111, 115, 117, 114, 101, 67, 104, 101, 99, 107, 101, 114, 83, 97, 102, 101, 116, 121, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 70, 108, 97, 116, 78, 98, 69, 83, 97, 102, 101, 116, 121, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 76, 97, 122, 121, 67, 108, 111, 115, 117, 114, 101, 83, 97, 102, 101, 116, 121, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 78, 98, 69, 65, 99, 99, 101, 112, 116, 79, 110, 108, 121, 83, 97, 102, 101, 116, 121, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 83, 101, 103, 109, 101, 110, 116, 101, 100, 65, 114, 101, 110, 97, 86, 50, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 87, 104, 110, 102, 84, 104, 117, 110, 107, 83, 97, 102, 101, 116, 121, 46, 116, 108, 97]
    , [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 80, 97, 114, 97, 108, 108, 101, 108, 67, 104, 101, 99, 107, 86, 50, 46, 116, 108, 97]
    ]

/-- Scratch below this offset holds the root, module name and specification paths. -/
def selfHostPathEnd : Nat := 8192

/-- One result followed by three control values and five temporaries per byte. -/
def shPathResult (idx : Nat) : Nat := 299 + idx * 324

def shPathBase (idx : Nat) : Nat := shPathResult idx + 1

/-- A returned string may be incomplete after an evaluator failure.
    Test the sticky error flag before opening the destination. -/
def selfHostEmissionAllowed (resultTag errorFlag : Nat) : Bool :=
  resultTag == EV_STR && errorFlag == 0

/-- `@tlean_self_host(%root_dir, %out_mlir) -> i64` (`0` ok, `1` eval/audit error, `2` I/O error) -/
def lowerSelfHost : MLIRFunc :=
  let emitHash := shHashBytes [101, 109, 105, 116, 75, 101, 114, 110, 101, 108, 77, 76, 73, 82]
  let bSpecsLean : List Nat := [47, 115, 112, 101, 99, 115, 47, 108, 101, 97, 110]
  let bModEmitter : List Nat :=
    [ 84, 105, 116, 97, 110, 105, 117, 109, 46, 67, 111, 100, 101, 103, 101, 110
    , 46, 77, 76, 73, 82, 69, 109, 105, 116, 116, 101, 114
    ]
  let specPaths := selfHostSpecPaths
  { name := "tlean_self_host"
    params := [(R "root_dir", .ptr), (R "out_mlir", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c8") 8
          , .constI64 (R "neg1") 18446744073709551615
          , .constI64 (R "hwords") SH_HEAP_WORDS
          , .constI64 (R "sbytes") SH_SBUF_BYTES
          , .constI64 (R "ewords") EBUF_WORDS
          , .callExtern (R "heap") "calloc" [R "hwords", R "c8"] [.i64, .i64] .ptr
          , .callExtern (R "sbuf") "calloc" [R "sbytes", R "c1"] [.i64, .i64] .ptr
          , .callExtern (R "ebuf") "calloc" [R "ewords", R "c8"] [.i64, .i64] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "hn") (R "heap") (R "np")
          , .ptrEq (R "sn") (R "sbuf") (R "np")
          , .ptrEq (R "en") (R "ebuf") (R "np")
          , .ori1 (R "hsn") (R "hn") (R "sn")
          , .ori1 (R "any_n") (R "hsn") (R "en")
          ]
      , .ifI64 (R "out_rc") (R "any_n")
          []
          (R "c2")
          -- Initialize AST/VAL/ENV counters to 1 (`0` = null)
          [ .ops
              (eStoreH EH_AST_CNT (R "c1") 10 ++
               eStoreH EH_VAL_CNT (R "c1") 15 ++
               eStoreH EH_ENV_CNT (R "c1") 20 ++
               eStoreH EH_MIN_COL (R "c0") 22 ++
               -- Build base_dir = "<root_dir>/specs/lean" at sbuf[0..] and mod_name = "Titanium.Codegen.MLIREmitter" at sbuf[1024..]
               shLoadHA (R "bd_off") SH_H_SBUF_LEN 25)
          , .whileStmts "cbd" [R "c0", R "c0", R "c0"]
              [R "bi", R "dp", R "done"]
              [ .cmpi64 (R "d0") .eq (R "done") (R "c0") ]
              (R "d0")
              [R "bbi", R "bdp", R "bbdone"]
              [ .ops
                  (shLoadByteE (R "ch") (R "root_dir") (R "bbi") 30 ++
                   [ .cmpi64 (R "ch0") .eq (R "ch") (R "c0")
                   , .addi64 (R "bbi1") (R "bbi") (R "c1")
                   , .addi64 (R "bdp1") (R "bdp") (R "c1")
                   ])
              , .ifI64 (R "ndp") (R "ch0")
                  []
                  (R "bdp")
                  [ .ops (shStoreByteE (R "ch") (R "sbuf") (R "bdp") 34) ]
                  (R "bdp1")
              , .ops [ .selectI64 (R "ndone") (R "ch0") (R "c1") (R "c0") ]
              ]
              [R "bbi1", R "ndp", R "ndone"]
          , .ops
              ([ .constI64 (R "c1024") 1024
               , .constI64 (R "path_end") selfHostPathEnd
               , .constI64 (R "c11") 11
               , .constI64 (R "m_len") 28
               , .addi64 (R "bd_nul") (.proj "cbd" 1) (R "c11")
               ] ++
               emitCopyBytesToSbuf bSpecsLean (.proj "cbd" 1) 40 ++
               shStoreByteE (R "c0") (R "sbuf") (R "bd_nul") 98 ++
               emitCopyBytesToSbuf bModEmitter (R "c1024") 100 ++
               shStoreHA SH_H_SBUF_LEN (R "path_end") 240 ++
               [ .callI64 (R "lrc") "tlean_sh_load_module" [R "heap", R "sbuf", R "sbuf", R "c1024", R "m_len", R "c1"]
               , .cmpi64 (R "lok") .eq (R "lrc") (R "c0")
               ])
          , .ifI64 (R "sh_rc") (R "lok")
              -- Read all spec files and apply `emitKernelMLIR`
              [ .ops
                  ([ .constI64 (R "h_emit") emitHash
                   , .callI64 (R "edef") "tlean_sh_lookup_def" [R "heap", R "h_emit"]
                   , .cmpi64 (R "ed_n1") .eq (R "edef") (R "neg1")
                   ])
              , .ifI64 (R "em_rc") (R "ed_n1")
                  []
                  (R "c1")
                  ([ .ops
                       [ .callI64 (R "east") "tlean_sh_parse_def" [R "heap", R "sbuf", R "ebuf", R "edef"]
                       , .callI64 (Reg.tmp (shPathResult 0)) "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "east", R "c0"]
                       ]
                   ] ++
                   (specPaths.zip (List.range specPaths.length)).map (fun (sp, idx) =>
                     .ops
                       ([ .constI64 (Reg.tmp (shPathBase idx)) (2048 + idx * 64)
                        , .constI64 (Reg.tmp (shPathBase idx + 1)) sp.length
                        ] ++
                        emitCopyBytesToSbuf sp (Reg.tmp (shPathBase idx)) (shPathBase idx + 3) ++
                        [ .callI64 (Reg.tmp (shPathBase idx + 2)) "tlean_sh_read_spec_val" [R "heap", R "sbuf", R "ebuf", R "root_dir", Reg.tmp (shPathBase idx), Reg.tmp (shPathBase idx + 1)]
                        , .callI64 (Reg.tmp (shPathResult (idx + 1))) "tlean_sh_apply" [R "heap", R "sbuf", R "ebuf", Reg.tmp (shPathResult idx), Reg.tmp (shPathBase idx + 2)]
                        ])) ++
                   [ .ops
                       (eLoadField (R "res_o") E_VAL_OFF 3 (Reg.tmp (shPathResult specPaths.length)) 1 250 ++
                        eLoadField (R "res_l") E_VAL_OFF 3 (Reg.tmp (shPathResult specPaths.length)) 2 255 ++
                        [ .constI64 (R "ev_str") EV_STR
                        ] ++
                        eLoadField (R "res_k") E_VAL_OFF 3 (Reg.tmp (shPathResult specPaths.length)) 0 260 ++
                        eLoadH (R "evalError") EH_ERR 266 ++
                        [ .cmpi64 (R "is_string") .eq (R "res_k") (R "ev_str")
                        , .cmpi64 (R "is_clean") .eq (R "evalError") (R "c0")
                        , .andi1 (R "res_ok") (R "is_string") (R "is_clean") ])
                   , .ifI64 (R "wr_rc") (R "res_ok")
                       [ .ops
                           [ .addrOf (R "p_wb") "str_wb"
                           , .callExtern (R "fp") "fopen" [R "out_mlir", R "p_wb"] [.ptr, .ptr] .ptr
                           , .ptrEq (R "fp_null") (R "fp") (R "np")
                           ]
                       , .ifI64 (R "w_done") (R "fp_null")
                           []
                           (R "c2")
                           [ .whileStmts "wr" [R "c0"]
                               [R "wi"]
                               [ .cmpi64 (R "wlt") .ult (R "wi") (R "res_l") ]
                               (R "wlt")
                               [R "bwi"]
                               [ .ops
                                   ([ .addi64 (R "wp") (R "res_o") (R "bwi") ] ++
                                    shLoadByteE (R "wb") (R "sbuf") (R "wp") 270 ++
                                    [ .trunci64to32 (R "wb32") (R "wb")
                                    , .callExtern (R "fpr") "fputc" [R "wb32", R "fp"] [.i32, .ptr] .i32
                                    , .addi64 (R "nwi") (R "bwi") (R "c1")
                                    ])
                               ]
                               [R "nwi"]
                           , .ops [ .callExtern (R "fcl") "fclose" [R "fp"] [.ptr] .i32 ]
                           ]
                           (R "c0")
                       ]
                       (R "w_done")
                       []
                       (R "c1")
                   ])
                  (R "wr_rc")
              ]
              (R "em_rc")
              []
              (R "lrc")
          , .ops
              [ .callVoidExtern "free" [R "ebuf"] [.ptr]
              , .callVoidExtern "free" [R "sbuf"] [.ptr]
              , .callVoidExtern "free" [R "heap"] [.ptr]
              ]
          ]
          (R "sh_rc")
      ]
  }

/-- `@tlean_run_lean_file(%file_path) -> i64` (evaluates `#eval <expr>` or `main`, prints to stdout) -/
def lowerRunLeanFile : MLIRFunc :=
  let hEval := shHashBytes [101, 118, 97, 108]
  let hMain := shHashBytes [109, 97, 105, 110]
  { name := "tlean_run_lean_file"
    params := [(R "file_path", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c8") 8
          , .constI64 (R "neg1") 18446744073709551615
          , .constI64 (R "tk_hash") SH_TK_HASH
          , .constI64 (R "tk_id") SH_TK_IDENT
          , .constI64 (R "ev_nat") EV_NAT
          , .constI64 (R "ev_bool") EV_BOOL
          , .constI64 (R "ev_str") EV_STR
          , .constI64 (R "h_eval") hEval
          , .constI64 (R "h_main") hMain
          , .constI64 (R "hwords") SH_HEAP_WORDS
          , .constI64 (R "sbytes") SH_SBUF_BYTES
          , .constI64 (R "ewords") EBUF_WORDS
          , .callExtern (R "heap") "calloc" [R "hwords", R "c8"] [.i64, .i64] .ptr
          , .callExtern (R "sbuf") "calloc" [R "sbytes", R "c1"] [.i64, .i64] .ptr
          , .callExtern (R "ebuf") "calloc" [R "ewords", R "c8"] [.i64, .i64] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "hn") (R "heap") (R "np")
          , .ptrEq (R "sn") (R "sbuf") (R "np")
          , .ptrEq (R "en") (R "ebuf") (R "np")
          , .ori1 (R "hsn") (R "hn") (R "sn")
          , .ori1 (R "any_n") (R "hsn") (R "en")
          ]
      , .ifI64 (R "out_rc") (R "any_n")
          []
          (R "c2")
          [ .ops
              (eStoreH EH_AST_CNT (R "c1") 10 ++
               eStoreH EH_VAL_CNT (R "c1") 15 ++
               eStoreH EH_ENV_CNT (R "c1") 20 ++
               eStoreH EH_MIN_COL (R "c0") 22 ++
               [ .callI64 (R "rrc") "tlean_sh_read_file" [R "heap", R "sbuf", R "file_path"]
               , .cmpi64 (R "rok") .eq (R "rrc") (R "c0")
               ])
          , .ifI64 (R "run_rc") (R "rok")
              [ .ops
                  (shLoadHA (R "ro") SH_H_READ_OFF 25 ++
                   shLoadHA (R "rl") SH_H_READ_LEN 30 ++
                   [ .callI64 (R "lx_rc") "tlean_sh_lex_buf" [R "heap", R "sbuf", R "ro", R "rl"]
                   , .cmpi64 (R "lx_ok") .eq (R "lx_rc") (R "c0")
                   ])
              , .ifI64 (R "post_lx") (R "lx_ok")
                  [ .ops
                      (shLoadHA (R "tc") SH_H_TOK_CNT 35 ++
                       [ .callI64 (R "ix_rc") "tlean_sh_index_module" [R "heap", R "sbuf", R "c0", R "c0", R "tc"] ])
                  , .whileStmts "ev" [R "c0", R "c0"]
                      [R "ti", R "did_eval"]
                      [ .cmpi64 (R "lt") .ult (R "ti") (R "tc") ]
                      (R "lt")
                      [R "bti", R "bdid"]
                      [ .ops
                          (shLoadArrE (R "tk0") SH_TOK_KIND (R "bti") 40 ++
                           [ .addi64 (R "bti1") (R "bti") (R "c1")
                           , .addi64 (R "bti2") (R "bti") (R "c2")
                           , .cmpi64 (R "h2") .ult (R "bti2") (R "tc")
                           , .cmpi64 (R "is_h") .eq (R "tk0") (R "tk_hash")
                           , .andi1 (R "chk") (R "is_h") (R "h2")
                           ])
                      , .ifI64 (R "ndid") (R "chk")
                          [ .ops
                              (shLoadArrE (R "tk1") SH_TOK_KIND (R "bti1") 45 ++
                               [ .cmpi64 (R "k1i") .eq (R "tk1") (R "tk_id") ])
                          , .ifI64 (R "is_ev") (R "k1i")
                              [ .ops
                                  [ .callI64 (R "eh") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "bti1"]
                                  , .cmpi64 (R "ie") .eq (R "eh") (R "h_eval")
                                  , .selectI64 (R "iev") (R "ie") (R "c1") (R "c0")
                                  ]
                              ]
                              (R "iev")
                              []
                              (R "c0")
                          , .ops [ .cmpi64 (R "do_ev") .eq (R "is_ev") (R "c1") ]
                          , .ifI64 (R "ev_d") (R "do_ev")
                              [ .ops
                                  (eStoreH EH_POS (R "bti2") 50 ++
                                   eStoreH EH_TEND (R "tc") 55 ++
                                   [ .callI64 (R "east") "tlean_sh_parse_expr" [R "heap", R "sbuf", R "ebuf"]
                                   , .callI64 (R "ev_v") "tlean_sh_eval" [R "heap", R "sbuf", R "ebuf", R "east", R "c0"]
                                   ] ++
                                   eLoadField (R "vk") E_VAL_OFF 3 (R "ev_v") 0 60 ++
                                   eLoadField (R "va") E_VAL_OFF 3 (R "ev_v") 1 65 ++
                                   [ .cmpi64 (R "vn") .eq (R "vk") (R "ev_nat") ])
                              , .ifI64 (R "ps_v") (R "vn")
                                  [ .ops [ .callI64 (R "nts") "tlean_sh_nat_to_str" [R "heap", R "sbuf", R "ebuf", R "va"] ] ]
                                  (R "nts")
                                  []
                                  (R "ev_v")
                              , .ops
                                  (eLoadField (R "pso") E_VAL_OFF 3 (R "ps_v") 1 70 ++
                                   [ .gepI8 (R "pout") (R "sbuf") (R "pso")
                                   , .callExtern (R "prc") "puts" [R "pout"] [.ptr] .i32
                                   ])
                              ]
                              (R "c1")
                              []
                              (R "bdid")
                          ]
                          (R "ev_d")
                          []
                          (R "bdid")
                      ]
                      [R "bti1", R "ndid"]
                  ]
                  (R "c0")
                  []
                  (R "c1")
              ]
              (R "post_lx")
              []
              (R "c2")
          , .ops
              [ .callVoidExtern "free" [R "ebuf"] [.ptr]
              , .callVoidExtern "free" [R "sbuf"] [.ptr]
              , .callVoidExtern "free" [R "heap"] [.ptr]
              ]
          ]
          (R "run_rc")
      ]
  }

def selfHostEvalLowerFuncs : List MLIRFunc :=
  [ lowerShMkAst
  , lowerShMkVal
  , lowerShEnvBind
  , lowerShEnvLookup
  , lowerShBindPat
  , lowerShStrConcat
  , lowerShNatToStr
  , lowerShListReverse
  , lowerShListAppend
  , lowerShValEq
  , lowerShLookupCtor
  , lowerShLookupDef
  , lowerShSkipTyUntil
  , lowerShIsKwStop
  , lowerShParsePatAtom
  , lowerShParsePat
  , lowerShParseAtom
  , lowerShParseApp
  , lowerShBinPrec
  , lowerShParseBin
  , lowerShParseExpr
  , lowerShParseDef
  , lowerShCallBuiltin
  , lowerShMatchPat
  , lowerShApply
  , lowerShEvalSStr
  , lowerShEval
  , lowerShReadSpecVal
  , lowerSelfHost
  , lowerRunLeanFile
  ]

end Titanium.Codegen
