import Titanium.Codegen.MLIR

namespace Titanium.Codegen

private abbrev R := Reg.named

-- Shared self-hosting arena dimensions (80 MiB heap and 256 MiB string buffer)
def SH_HEAP_WORDS : Nat := 10485760
def SH_SBUF_BYTES : Nat := 268435456

-- Header slots in heap[0..15]
def SH_H_SBUF_LEN : Nat := 0
def SH_H_TOK_CNT : Nat := 1
def SH_H_MOD_CNT : Nat := 2
def SH_H_DEF_CNT : Nat := 3
def SH_H_CTOR_CNT : Nat := 4
def SH_H_STRUCT_CNT : Nat := 5
def SH_H_SFIELD_CNT : Nat := 6
def SH_H_ERR : Nat := 7
def SH_H_VAL_CNT : Nat := 8
def SH_H_AST_CNT : Nat := 9
def SH_H_ENV_CNT : Nat := 10
def SH_H_CUR_MOD : Nat := 11
def SH_H_READ_OFF : Nat := 12
def SH_H_READ_LEN : Nat := 13

-- Token columns follow the original module and declaration tables.
def SH_TOK_CAP : Nat := 1572864
def SH_TOK_KIND : Nat := 4194304
def SH_TOK_OFF : Nat := SH_TOK_KIND + SH_TOK_CAP
def SH_TOK_LEN : Nat := SH_TOK_OFF + SH_TOK_CAP
def SH_TOK_COL : Nat := SH_TOK_LEN + SH_TOK_CAP

-- Token kind tags
def SH_TK_EOF : Nat := 0
def SH_TK_IDENT : Nat := 1
def SH_TK_NAT : Nat := 2
def SH_TK_STR : Nat := 3
def SH_TK_SSTR : Nat := 4
def SH_TK_CHAR : Nat := 5
def SH_TK_LPAREN : Nat := 10
def SH_TK_RPAREN : Nat := 11
def SH_TK_LBRACK : Nat := 12
def SH_TK_RBRACK : Nat := 13
def SH_TK_LBRACE : Nat := 14
def SH_TK_RBRACE : Nat := 15
def SH_TK_COMMA : Nat := 16
def SH_TK_COLON : Nat := 17
def SH_TK_ASSIGN : Nat := 18
def SH_TK_ARROW : Nat := 19
def SH_TK_FATARROW : Nat := 20
def SH_TK_PIPE : Nat := 21
def SH_TK_DOT : Nat := 22
def SH_TK_PLUS : Nat := 23
def SH_TK_MINUS : Nat := 24
def SH_TK_STAR : Nat := 25
def SH_TK_SLASH : Nat := 26
def SH_TK_MOD : Nat := 27
def SH_TK_APPEND : Nat := 28
def SH_TK_CONS : Nat := 29
def SH_TK_EQEQ : Nat := 30
def SH_TK_NE : Nat := 31
def SH_TK_LT : Nat := 32
def SH_TK_LE : Nat := 33
def SH_TK_GT : Nat := 34
def SH_TK_GE : Nat := 35
def SH_TK_AND : Nat := 36
def SH_TK_OR : Nat := 37
def SH_TK_BANG : Nat := 38
def SH_TK_TIMES : Nat := 39
def SH_TK_AT : Nat := 40
def SH_TK_HASH : Nat := 41
def SH_TK_OTHER : Nat := 99

-- Module table (cap 256)
def SH_MOD_CAP : Nat := 256
def SH_MOD_NAME_OFF : Nat := 2120000
def SH_MOD_NAME_LEN : Nat := 2120300
def SH_MOD_NAME_HASH : Nat := 2120600
def SH_MOD_STATE : Nat := 2120900
def SH_MOD_SRC_OFF : Nat := 2121200
def SH_MOD_SRC_LEN : Nat := 2121500
def SH_MOD_TOK_START : Nat := 2121800
def SH_MOD_TOK_END : Nat := 2122100
def SH_MOD_STRICT : Nat := 2122400

-- Top-level def table (cap 8192)
def SH_DEF_CAP : Nat := 8192
def SH_DEF_HASH : Nat := 2125000
def SH_DEF_QHASH : Nat := 2134000
def SH_DEF_MOD : Nat := 2143000
def SH_DEF_PRIV : Nat := 2152000
def SH_DEF_TSTART : Nat := 2161000
def SH_DEF_TEND : Nat := 2170000
def SH_DEF_CACHE : Nat := 2179000
def SH_DEF_AST : Nat := 2188000

-- Inductive constructor table (cap 2048)
def SH_CTOR_CAP : Nat := 2048
def SH_CTOR_HASH : Nat := 2200000
def SH_CTOR_QHASH : Nat := 2203000
def SH_CTOR_ARITY : Nat := 2206000
def SH_CTOR_TAG : Nat := 2209000

-- Structure table (cap 512) & fields (cap 4096)
def SH_STRUCT_CAP : Nat := 512
def SH_STRUCT_HASH : Nat := 2212000
def SH_STRUCT_FSTART : Nat := 2213000
def SH_STRUCT_FCOUNT : Nat := 2214000

def SH_SFIELD_CAP : Nat := 4096
def SH_SFIELD_HASH : Nat := 2215000
def SH_SFIELD_DEF_TS : Nat := 2220000
def SH_SFIELD_DEF_TE : Nat := 2225000

/-- Constructive 64-bit polynomial hash matching runtime `mulI64 131 + b` (0 axioms). -/
def shHashBytes (bs : List Nat) : Nat :=
  bs.foldl (fun h b => (h * 131 + b) % 18446744073709551616) 5381

private def shLoadH (dst : Reg) (off tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) off
  , .gepI64 (Reg.tmp (tid + 1)) (R "heap") (Reg.tmp tid)
  , .loadI64Ptr dst (Reg.tmp (tid + 1))
  ]

private def shStoreH (off : Nat) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) off
  , .gepI64 (Reg.tmp (tid + 1)) (R "heap") (Reg.tmp tid)
  , .storeI64Ptr val (Reg.tmp (tid + 1))
  ]

private def shLoadArr (dst : Reg) (baseOff : Nat) (idx : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) baseOff
  , .addi64 (Reg.tmp (tid + 1)) (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 2)) (R "heap") (Reg.tmp (tid + 1))
  , .loadI64Ptr dst (Reg.tmp (tid + 2))
  ]

private def shStoreArr (baseOff : Nat) (idx val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) baseOff
  , .addi64 (Reg.tmp (tid + 1)) (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 2)) (R "heap") (Reg.tmp (tid + 1))
  , .storeI64Ptr val (Reg.tmp (tid + 2))
  ]

private def shLoadByte (dst buf idx : Reg) (tid : Nat) : List MLIROp :=
  [ .gepI8 (Reg.tmp tid) buf idx
  , .loadI8Ptr (Reg.tmp (tid + 1)) (Reg.tmp tid)
  , .extui8to64 dst (Reg.tmp (tid + 1))
  ]

private def shStoreByte (val buf idx : Reg) (tid : Nat) : List MLIROp :=
  [ .trunci64to8 (Reg.tmp tid) val
  , .gepI8 (Reg.tmp (tid + 1)) buf idx
  , .storeI8Ptr (Reg.tmp tid) (Reg.tmp (tid + 1))
  ]

private def shIsUpper (dst byteReg : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) 64
  , .constI64 (Reg.tmp (tid + 1)) 91
  , .cmpi64 (Reg.tmp (tid + 2)) .ugt byteReg (Reg.tmp tid)
  , .cmpi64 (Reg.tmp (tid + 3)) .ult byteReg (Reg.tmp (tid + 1))
  , .andi1 dst (Reg.tmp (tid + 2)) (Reg.tmp (tid + 3))
  ]

private def shIsLower (dst byteReg : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) 96
  , .constI64 (Reg.tmp (tid + 1)) 123
  , .cmpi64 (Reg.tmp (tid + 2)) .ugt byteReg (Reg.tmp tid)
  , .cmpi64 (Reg.tmp (tid + 3)) .ult byteReg (Reg.tmp (tid + 1))
  , .andi1 dst (Reg.tmp (tid + 2)) (Reg.tmp (tid + 3))
  ]

private def shIsDigit (dst byteReg : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) 47
  , .constI64 (Reg.tmp (tid + 1)) 58
  , .cmpi64 (Reg.tmp (tid + 2)) .ugt byteReg (Reg.tmp tid)
  , .cmpi64 (Reg.tmp (tid + 3)) .ult byteReg (Reg.tmp (tid + 1))
  , .andi1 dst (Reg.tmp (tid + 2)) (Reg.tmp (tid + 3))
  ]

private def shIsAlphaUnder (dst byteReg : Reg) (tid : Nat) : List MLIROp :=
  shIsUpper (Reg.tmp tid) byteReg (tid + 10) ++
  shIsLower (Reg.tmp (tid + 1)) byteReg (tid + 20) ++
  [ .constI64 (Reg.tmp (tid + 2)) 95
  , .cmpi64 (Reg.tmp (tid + 3)) .eq byteReg (Reg.tmp (tid + 2))
  , .ori1 (Reg.tmp (tid + 4)) (Reg.tmp tid) (Reg.tmp (tid + 1))
  , .ori1 dst (Reg.tmp (tid + 4)) (Reg.tmp (tid + 3))
  ]

private def shIsIdentCont (dst byteReg : Reg) (tid : Nat) : List MLIROp :=
  shIsAlphaUnder (Reg.tmp tid) byteReg (tid + 10) ++
  shIsDigit (Reg.tmp (tid + 1)) byteReg (tid + 40) ++
  [ .constI64 (Reg.tmp (tid + 2)) 39
  , .cmpi64 (Reg.tmp (tid + 3)) .eq byteReg (Reg.tmp (tid + 2))
  , .ori1 (Reg.tmp (tid + 4)) (Reg.tmp tid) (Reg.tmp (tid + 1))
  , .ori1 dst (Reg.tmp (tid + 4)) (Reg.tmp (tid + 3))
  ]

private def shIsWs (dst byteReg : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) 32
  , .constI64 (Reg.tmp (tid + 1)) 10
  , .constI64 (Reg.tmp (tid + 2)) 13
  , .constI64 (Reg.tmp (tid + 3)) 9
  , .cmpi64 (Reg.tmp (tid + 4)) .eq byteReg (Reg.tmp tid)
  , .cmpi64 (Reg.tmp (tid + 5)) .eq byteReg (Reg.tmp (tid + 1))
  , .cmpi64 (Reg.tmp (tid + 6)) .eq byteReg (Reg.tmp (tid + 2))
  , .cmpi64 (Reg.tmp (tid + 7)) .eq byteReg (Reg.tmp (tid + 3))
  , .ori1 (Reg.tmp (tid + 8)) (Reg.tmp (tid + 4)) (Reg.tmp (tid + 5))
  , .ori1 (Reg.tmp (tid + 9)) (Reg.tmp (tid + 6)) (Reg.tmp (tid + 7))
  , .ori1 dst (Reg.tmp (tid + 8)) (Reg.tmp (tid + 9))
  ]

/-- `@tlean_sh_hash_slice_from(%sbuf, %off, %len, %h0) -> i64` -/
def lowerShHashSliceFrom : MLIRFunc :=
  { name := "tlean_sh_hash_slice_from"
    params := [(R "sbuf", .ptr), (R "off", .i64), (R "len", .i64), (R "h0", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c131") 131
          ]
      , .whileStmts "hl" [R "c0", R "h0"]
          [R "i", R "h"]
          [ .cmpi64 (R "go") .ult (R "i") (R "len") ]
          (R "go")
          [R "bi", R "bh"]
          [ .ops
              ([ .addi64 (R "pos") (R "off") (R "bi") ] ++
               shLoadByte (R "b") (R "sbuf") (R "pos") 10 ++
               [ .mulI64 (R "hm") (R "bh") (R "c131")
               , .addi64 (R "nh") (R "hm") (R "b")
               , .addi64 (R "ni") (R "bi") (R "c1")
               ])
          ]
          [R "ni", R "nh"]
      , .ops [ .addi64 (R "res") (.proj "hl" 1) (R "c0") ]
      ]
  }

/-- `@tlean_sh_hash_slice(%sbuf, %off, %len) -> i64` -/
def lowerShHashSlice : MLIRFunc :=
  { name := "tlean_sh_hash_slice"
    params := [(R "sbuf", .ptr), (R "off", .i64), (R "len", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "h0") 5381
          , .callI64 (R "res") "tlean_sh_hash_slice_from" [R "sbuf", R "off", R "len", R "h0"]
          ]
      ]
  }

/-- `@tlean_sh_hash_tok(%heap, %sbuf, %ti) -> i64` -/
def lowerShHashTok : MLIRFunc :=
  { name := "tlean_sh_hash_tok"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "ti", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          (shLoadArr (R "off") SH_TOK_OFF (R "ti") 10 ++
           shLoadArr (R "len") SH_TOK_LEN (R "ti") 20 ++
           [ .callI64 (R "res") "tlean_sh_hash_slice" [R "sbuf", R "off", R "len"] ])
      ]
  }

/-- `@tlean_sh_append_tok(%heap, %kind, %off, %len, %col) -> i64` (`0` ok, `1` overflow) -/
def lowerShAppendTok : MLIRFunc :=
  { name := "tlean_sh_append_tok"
    params := [(R "heap", .ptr), (R "kind", .i64), (R "off", .i64), (R "len", .i64), (R "col", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "cap") SH_TOK_CAP
           ] ++
           shLoadH (R "cnt") SH_H_TOK_CNT 10 ++
           [ .cmpi64 (R "ok") .ult (R "cnt") (R "cap") ])
      , .ifI64 (R "out_rc") (R "ok")
          [ .ops
              (shStoreArr SH_TOK_KIND (R "cnt") (R "kind") 20 ++
               shStoreArr SH_TOK_OFF (R "cnt") (R "off") 30 ++
               shStoreArr SH_TOK_LEN (R "cnt") (R "len") 40 ++
               shStoreArr SH_TOK_COL (R "cnt") (R "col") 50 ++
               [ .addi64 (R "cnt1") (R "cnt") (R "c1") ] ++
               shStoreH SH_H_TOK_CNT (R "cnt1") 60)
          ]
          (R "c0")
          []
          (R "c1")
      ]
  }

/-- `@tlean_sh_skip_string(%sbuf, %pos, %end) -> i64` -/
def lowerShSkipString : MLIRFunc :=
  { name := "tlean_sh_skip_string"
    params := [(R "sbuf", .ptr), (R "pos", .i64), (R "end", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c34") 34
          , .constI64 (R "c92") 92
          , .addi64 (R "p0") (R "pos") (R "c1")
          , .addi64 (R "bad_ret") (R "end") (R "c1")
          ]
      , .whileStmts "ss" [R "p0", R "c0", R "c0"]
          [R "si", R "esc", R "done"]
          [ .cmpi64 (R "lt_e") .ult (R "si") (R "end")
          , .cmpi64 (R "d0") .eq (R "done") (R "c0")
          , .andi1 (R "go") (R "lt_e") (R "d0")
          ]
          (R "go")
          [R "bsi", R "besc", R "bdone"]
          [ .ops
              (shLoadByte (R "sb") (R "sbuf") (R "bsi") 10 ++
               [ .cmpi64 (R "is_esc") .eq (R "besc") (R "c1")
               , .cmpi64 (R "is_bs") .eq (R "sb") (R "c92")
               , .cmpi64 (R "is_q") .eq (R "sb") (R "c34")
               , .selectI64 (R "nesc0") (R "is_bs") (R "c1") (R "c0")
               , .selectI64 (R "nesc") (R "is_esc") (R "c0") (R "nesc0")
               , .selectI64 (R "ndone0") (R "is_q") (R "c1") (R "c0")
               , .selectI64 (R "ndone") (R "is_esc") (R "c0") (R "ndone0")
               , .addi64 (R "nsi") (R "bsi") (R "c1")
               ])
          ]
          [R "nsi", R "nesc", R "ndone"]
      , .ops
          [ .cmpi64 (R "ok") .eq (.proj "ss" 2) (R "c1")
          , .selectI64 (R "res") (R "ok") (.proj "ss" 0) (R "bad_ret")
          ]
      ]
  }

/-- `@tlean_sh_skip_sstring(%sbuf, %pos, %end) -> i64` (`pos` points at `s` of `s!"..."`) -/
def lowerShSkipSString : MLIRFunc :=
  { name := "tlean_sh_skip_sstring"
    params := [(R "sbuf", .ptr), (R "pos", .i64), (R "end", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c3") 3
          , .constI64 (R "c34") 34
          , .constI64 (R "c92") 92
          , .constI64 (R "c123") 123
          , .constI64 (R "c125") 125
          , .addi64 (R "p0") (R "pos") (R "c3")
          , .addi64 (R "bad_ret") (R "end") (R "c1")
          ]
      , .whileStmts "sss" [R "p0", R "c0", R "c0", R "c0"]
          [R "si", R "bd", R "esc", R "done"]
          [ .cmpi64 (R "lt_e") .ult (R "si") (R "end")
          , .cmpi64 (R "d0") .eq (R "done") (R "c0")
          , .andi1 (R "go") (R "lt_e") (R "d0")
          ]
          (R "go")
          [R "bsi", R "bbd", R "besc", R "bdone"]
          [ .ops
              (shLoadByte (R "sb") (R "sbuf") (R "bsi") 10 ++
               [ .cmpi64 (R "is_esc") .eq (R "besc") (R "c1")
               , .cmpi64 (R "is_bs") .eq (R "sb") (R "c92")
               , .cmpi64 (R "is_q") .eq (R "sb") (R "c34")
               , .cmpi64 (R "is_lb") .eq (R "sb") (R "c123")
               , .cmpi64 (R "is_rb") .eq (R "sb") (R "c125")
               , .cmpi64 (R "bd0") .eq (R "bbd") (R "c0")
               , .cmpi64 (R "bd_gt0") .ugt (R "bbd") (R "c0")
               , .andi1 (R "q_outer") (R "is_q") (R "bd0")
               , .andi1 (R "q_inner") (R "is_q") (R "bd_gt0")
               , .addi64 (R "bsi1") (R "bsi") (R "c1")
               ])
          , .ifI64 (R "step_res") (R "is_esc")
              []
              (R "bsi1")
              [ .ifI64 (R "q_step") (R "q_inner")
                  [ .ops [ .callI64 (R "sq_nxt") "tlean_sh_skip_string" [R "sbuf", R "bsi", R "end"] ] ]
                  (R "sq_nxt")
                  []
                  (R "bsi1")
              ]
              (R "q_step")
          , .ops
              [ .selectI64 (R "nesc0") (R "is_bs") (R "c1") (R "c0")
              , .selectI64 (R "nesc") (R "is_esc") (R "c0") (R "nesc0")
              , .addi64 (R "bd_inc") (R "bbd") (R "c1")
              , .subi64 (R "bd_dec") (R "bbd") (R "c1")
              , .selectI64 (R "bd_r") (R "bd_gt0") (R "bd_dec") (R "bbd")
              , .selectI64 (R "bd_1") (R "is_rb") (R "bd_r") (R "bbd")
              , .selectI64 (R "bd_2") (R "is_lb") (R "bd_inc") (R "bd_1")
              , .selectI64 (R "nbd") (R "is_esc") (R "bbd") (R "bd_2")
              , .selectI64 (R "ndone0") (R "q_outer") (R "c1") (R "c0")
              , .selectI64 (R "ndone") (R "is_esc") (R "c0") (R "ndone0")
              ]
          ]
          [R "step_res", R "nbd", R "nesc", R "ndone"]
      , .ops
          [ .cmpi64 (R "ok") .eq (.proj "sss" 3) (R "c1")
          , .selectI64 (R "res") (R "ok") (.proj "sss" 0) (R "bad_ret")
          ]
      ]
  }

/-- `@tlean_sh_skip_block_comment(%sbuf, %pos, %end) -> i64` (`pos` at block comment start) -/
def lowerShSkipBlockComment : MLIRFunc :=
  { name := "tlean_sh_skip_block_comment"
    params := [(R "sbuf", .ptr), (R "pos", .i64), (R "end", .i64)]
    retTy := .i64
    ops := []
    retVal := R "res"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c45") 45
          , .constI64 (R "c47") 47
          , .addi64 (R "p0") (R "pos") (R "c2")
          , .addi64 (R "bad_ret") (R "end") (R "c1")
          ]
      , .whileStmts "bc" [R "p0", R "c1"]
          [R "bi", R "dep"]
          [ .cmpi64 (R "lt_e") .ult (R "bi") (R "end")
          , .cmpi64 (R "d_gt0") .ugt (R "dep") (R "c0")
          , .andi1 (R "go") (R "lt_e") (R "d_gt0")
          ]
          (R "go")
          [R "bbi", R "bdep"]
          [ .ops
              (shLoadByte (R "b0") (R "sbuf") (R "bbi") 10 ++
               [ .addi64 (R "bbi1") (R "bbi") (R "c1")
               , .addi64 (R "bbi2") (R "bbi") (R "c2")
               , .cmpi64 (R "has1") .ult (R "bbi1") (R "end")
               ])
          , .ifI64 (R "step_i") (R "has1")
              [ .ops
                  (shLoadByte (R "b1") (R "sbuf") (R "bbi1") 20 ++
                   [ .cmpi64 (R "is_sl") .eq (R "b0") (R "c47")
                   , .cmpi64 (R "is_da") .eq (R "b1") (R "c45")
                   , .andi1 (R "open_c") (R "is_sl") (R "is_da")
                   , .cmpi64 (R "is_da0") .eq (R "b0") (R "c45")
                   , .cmpi64 (R "is_sl1") .eq (R "b1") (R "c47")
                   , .andi1 (R "close_c") (R "is_da0") (R "is_sl1")
                   , .ori1 (R "pair") (R "open_c") (R "close_c")
                   , .selectI64 (R "si_v") (R "pair") (R "bbi2") (R "bbi1")
                   ])
              ]
              (R "si_v")
              []
              (R "bbi1")
          , .ifI64 (R "step_d") (R "has1")
              [ .ops
                  (shLoadByte (R "b1d") (R "sbuf") (R "bbi1") 30 ++
                   [ .cmpi64 (R "is_sl_d") .eq (R "b0") (R "c47")
                   , .cmpi64 (R "is_da_d") .eq (R "b1d") (R "c45")
                   , .andi1 (R "open_cd") (R "is_sl_d") (R "is_da_d")
                   , .cmpi64 (R "is_da0_d") .eq (R "b0") (R "c45")
                   , .cmpi64 (R "is_sl1_d") .eq (R "b1d") (R "c47")
                   , .andi1 (R "close_cd") (R "is_da0_d") (R "is_sl1_d")
                   , .addi64 (R "d_inc") (R "bdep") (R "c1")
                   , .subi64 (R "d_dec") (R "bdep") (R "c1")
                   , .selectI64 (R "d1") (R "close_cd") (R "d_dec") (R "bdep")
                   , .selectI64 (R "sd_v") (R "open_cd") (R "d_inc") (R "d1")
                   ])
              ]
              (R "sd_v")
              []
              (R "bdep")
          ]
          [R "step_i", R "step_d"]
      , .ops
          [ .cmpi64 (R "ok") .eq (.proj "bc" 1) (R "c0")
          , .selectI64 (R "res") (R "ok") (.proj "bc" 0) (R "bad_ret")
          ]
      ]
  }

/-- `@tlean_sh_read_file(%heap, %sbuf, %path) -> i64` (`0` ok, `2` I/O or capacity error) -/
def lowerShReadFile : MLIRFunc :=
  { name := "tlean_sh_read_file"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "path", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "max_sbuf") (SH_SBUF_BYTES - 16)
          , .constI32 (R "rc0") 0
          , .addrOf (R "p_rb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "p_rb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "is_null") (R "fp") (R "np")
          ]
      , .ifI64 (R "out_rc") (R "is_null")
          []
          (R "c2")
          [ .ops (shLoadH (R "start_off") SH_H_SBUF_LEN 10)
          , .whileStmts "rf" [R "start_off", R "c0", R "c0"]
              [R "p", R "eof", R "ovf"]
              [ .cmpi64 (R "e0") .eq (R "eof") (R "c0")
              , .cmpi64 (R "o0") .eq (R "ovf") (R "c0")
              , .andi1 (R "go") (R "e0") (R "o0")
              ]
              (R "go")
              [R "bp", R "beof", R "bovf"]
              [ .ops
                  [ .callExtern (R "ch32") "fgetc" [R "fp"] [.ptr] .i32
                  , .extsi32to64 (R "ch64") (R "ch32")
                  , .cmpi64 (R "is_eof") .slt (R "ch64") (R "c0")
                  , .cmpi64 (R "has_room") .ult (R "bp") (R "max_sbuf")
                  , .selectI64 (R "do_write64") (R "is_eof") (R "c0") (R "c1")
                  , .cmpi64 (R "dw") .eq (R "do_write64") (R "c1")
                  , .andi1 (R "can_write") (R "dw") (R "has_room")
                  ]
              , .ifI64 (R "np_w") (R "can_write")
                  [ .ops
                      (shStoreByte (R "ch64") (R "sbuf") (R "bp") 20 ++
                       [ .addi64 (R "bp1") (R "bp") (R "c1") ])
                  ]
                  (R "bp1")
                  []
                  (R "bp")
              , .ops
                  [ .selectI64 (R "neof") (R "is_eof") (R "c1") (R "c0")
                  , .selectI64 (R "room_ovf") (R "has_room") (R "c0") (R "c1")
                  , .selectI64 (R "novf") (R "is_eof") (R "c0") (R "room_ovf")
                  ]
              ]
              [R "np_w", R "neof", R "novf"]
          , .ops
              [ .callExtern (R "fe") "ferror" [R "fp"] [.ptr] .i32
              , .cmpi32 (R "fe_bad") .eq (R "fe") (R "rc0")
              , .callExtern (R "fcl") "fclose" [R "fp"] [.ptr] .i32
              , .addi64 (R "end_off") (.proj "rf" 0) (R "c0")
              , .addi64 (R "ovf_res") (.proj "rf" 2) (R "c0")
              , .cmpi64 (R "ovf0") .eq (R "ovf_res") (R "c0")
              , .andi1 (R "ok") (R "fe_bad") (R "ovf0")
              ]
          , .ifI64 (R "fin_rc") (R "ok")
              [ .ops
                  (shStoreByte (R "c0") (R "sbuf") (R "end_off") 30 ++
                   [ .subi64 (R "rlen") (R "end_off") (R "start_off")
                   , .addi64 (R "new_sbuf_len") (R "end_off") (R "c1")
                   ] ++
                   shStoreH SH_H_READ_OFF (R "start_off") 40 ++
                   shStoreH SH_H_READ_LEN (R "rlen") 50 ++
                   shStoreH SH_H_SBUF_LEN (R "new_sbuf_len") 60)
              ]
              (R "c0")
              []
              (R "c2")
          ]
          (R "fin_rc")
      ]
  }

/-- `@tlean_sh_audit_buf(%sbuf, %off, %len, %strict) -> i64` (`0` clean, `1` violation) -/
def lowerShAuditBuf : MLIRFunc :=
  let hSorry := shHashBytes [115, 111, 114, 114, 121]
  let hAdmit := shHashBytes [97, 100, 109, 105, 116]
  let hSorryAx := shHashBytes [115, 111, 114, 114, 121, 65, 120]
  let hNativeDec := shHashBytes [110, 97, 116, 105, 118, 101, 95, 100, 101, 99, 105, 100, 101]
  let hRedBool := shHashBytes [76, 101, 97, 110, 46, 111, 102, 82, 101, 100, 117, 99, 101, 66, 111, 111, 108]
  let hTrustComp := shHashBytes [76, 101, 97, 110, 46, 116, 114, 117, 115, 116, 67, 111, 109, 112, 105, 108, 101, 114]
  let hUnsafe := shHashBytes [117, 110, 115, 97, 102, 101]
  let hDbgTrace := shHashBytes [100, 98, 103, 95, 116, 114, 97, 99, 101]
  let hNoncomp := shHashBytes [110, 111, 110, 99, 111, 109, 112, 117, 116, 97, 98, 108, 101]
  let hPartial := shHashBytes [112, 97, 114, 116, 105, 97, 108]
  let hImplBy := shHashBytes [105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 95, 98, 121]
  let hExtern := shHashBytes [101, 120, 116, 101, 114, 110]
  let hUsers := shHashBytes [47, 85, 115, 101, 114, 115, 47]
  let hHome := shHashBytes [47, 104, 111, 109, 101, 47]
  { name := "tlean_sh_audit_buf"
    params := [(R "sbuf", .ptr), (R "off", .i64), (R "len", .i64), (R "strict", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c6") 6
          , .constI64 (R "c7") 7
          , .constI64 (R "c10") 10
          , .constI64 (R "c33") 33
          , .constI64 (R "c34") 34
          , .constI64 (R "c39") 39
          , .constI64 (R "c45") 45
          , .constI64 (R "c46") 46
          , .constI64 (R "c47") 47
          , .constI64 (R "c64") 64
          , .constI64 (R "c91") 91
          , .constI64 (R "c92") 92
          , .constI64 (R "c115") 115
          , .constI64 (R "ce2") 0xE2
          , .constI64 (R "c80") 0x80
          , .constI64 (R "c94") 0x94
          , .constI64 (R "c93") 0x93
          , .constI64 (R "hs_sorry") hSorry
          , .constI64 (R "hs_admit") hAdmit
          , .constI64 (R "hs_sorryax") hSorryAx
          , .constI64 (R "hs_natdec") hNativeDec
          , .constI64 (R "hs_redbool") hRedBool
          , .constI64 (R "hs_trust") hTrustComp
          , .constI64 (R "hs_unsafe") hUnsafe
          , .constI64 (R "hs_dbg") hDbgTrace
          , .constI64 (R "hs_noncomp") hNoncomp
          , .constI64 (R "hs_partial") hPartial
          , .constI64 (R "hs_implby") hImplBy
          , .constI64 (R "hs_extern") hExtern
          , .constI64 (R "hs_users") hUsers
          , .constI64 (R "hs_home") hHome
          , .cmpi64 (R "strict0") .eq (R "strict") (R "c0")
          , .selectI64 (R "strict64") (R "strict0") (R "c0") (R "c1")
          , .cmpi64 (R "is_strict") .eq (R "strict64") (R "c1")
          , .addi64 (R "end") (R "off") (R "len")
          , .addi64 (R "end1") (R "end") (R "c1")
          ]
      -- Pass 1: raw byte check (em/en dash and absolute user-home paths)
      , .whileStmts "raw" [R "off", R "c0"]
          [R "ri", R "rbad"]
          [ .cmpi64 (R "r_lt") .ult (R "ri") (R "end")
          , .cmpi64 (R "r_ok") .eq (R "rbad") (R "c0")
          , .andi1 (R "r_go") (R "r_lt") (R "r_ok")
          ]
          (R "r_go")
          [R "bri", R "brbad"]
          [ .ops
              (shLoadByte (R "rb0") (R "sbuf") (R "bri") 10 ++
               [ .addi64 (R "ri3") (R "bri") (R "c3")
               , .cmpi64 (R "has3") .ult (R "ri3") (R "end1")
               ])
          , .ifI64 (R "dash_bad") (R "has3")
              [ .ops
                  ([ .addi64 (R "p1") (R "bri") (R "c1")
                   , .addi64 (R "p2") (R "bri") (R "c2")
                   ] ++
                   shLoadByte (R "rb1") (R "sbuf") (R "p1") 20 ++
                   shLoadByte (R "rb2") (R "sbuf") (R "p2") 30 ++
                   [ .cmpi64 (R "e0") .eq (R "rb0") (R "ce2")
                   , .cmpi64 (R "e1") .eq (R "rb1") (R "c80")
                   , .cmpi64 (R "e2a") .eq (R "rb2") (R "c94")
                   , .cmpi64 (R "e2b") .eq (R "rb2") (R "c93")
                   , .ori1 (R "e2") (R "e2a") (R "e2b")
                   , .andi1 (R "e01") (R "e0") (R "e1")
                   , .andi1 (R "is_dash") (R "e01") (R "e2")
                   , .selectI64 (R "dbv") (R "is_dash") (R "c1") (R "c0")
                   ])
              ]
              (R "dbv")
              []
              (R "c0")
          , .ops
              [ .cmpi64 (R "is_sl") .eq (R "rb0") (R "c47")
              , .addi64 (R "ri7") (R "bri") (R "c7")
              , .cmpi64 (R "has7") .ult (R "ri7") (R "end1")
              , .andi1 (R "chk7") (R "is_sl") (R "has7")
              ]
          , .ifI64 (R "u_bad") (R "chk7")
              [ .ops
                  [ .callI64 (R "h7") "tlean_sh_hash_slice" [R "sbuf", R "bri", R "c7"]
                  , .cmpi64 (R "isu") .eq (R "h7") (R "hs_users")
                  , .selectI64 (R "ubv") (R "isu") (R "c1") (R "c0")
                  ]
              ]
              (R "ubv")
              []
              (R "c0")
          , .ops
              [ .addi64 (R "ri6") (R "bri") (R "c6")
              , .cmpi64 (R "has6") .ult (R "ri6") (R "end1")
              , .andi1 (R "chk6") (R "is_sl") (R "has6")
              ]
          , .ifI64 (R "hm_bad") (R "chk6")
              [ .ops
                  [ .callI64 (R "h6") "tlean_sh_hash_slice" [R "sbuf", R "bri", R "c6"]
                  , .cmpi64 (R "ish") .eq (R "h6") (R "hs_home")
                  , .selectI64 (R "hbv") (R "ish") (R "c1") (R "c0")
                  ]
              ]
              (R "hbv")
              []
              (R "c0")
          , .ops
              [ .addi64 (R "rb12") (R "dash_bad") (R "u_bad")
              , .addi64 (R "n_rbad") (R "rb12") (R "hm_bad")
              , .addi64 (R "n_ri") (R "bri") (R "c1")
              ]
          ]
          [R "n_ri", R "n_rbad"]
      , .ops [ .cmpi64 (R "raw_bad") .ugt (.proj "raw" 1) (R "c0") ]
      , .ifI64 (R "out_rc") (R "raw_bad")
          []
          (R "c1")
          -- Pass 2: token-aware scan skipping comments, strings, char literals
          [ .whileStmts "aud" [R "off", R "c0", R "c0"]
              [R "ai", R "prev_id", R "abad"]
              [ .cmpi64 (R "a_lt") .ult (R "ai") (R "end")
              , .cmpi64 (R "a_ok") .eq (R "abad") (R "c0")
              , .andi1 (R "a_go") (R "a_lt") (R "a_ok")
              ]
              (R "a_go")
              [R "bai", R "bprev_id", R "babad"]
              [ .ops
                  (shLoadByte (R "ab") (R "sbuf") (R "bai") 100 ++
                   [ .addi64 (R "bai1") (R "bai") (R "c1")
                   , .addi64 (R "bai2") (R "bai") (R "c2")
                   , .addi64 (R "bai3") (R "bai") (R "c3")
                   , .addi64 (R "bai4") (R "bai") (R "c4")
                   , .cmpi64 (R "has_1") .ult (R "bai1") (R "end")
                   , .cmpi64 (R "has_2") .ult (R "bai2") (R "end")
                   , .cmpi64 (R "has_3") .ult (R "bai3") (R "end")
                   , .cmpi64 (R "is_da") .eq (R "ab") (R "c45")
                   , .cmpi64 (R "is_sl_a") .eq (R "ab") (R "c47")
                   , .cmpi64 (R "is_q_a") .eq (R "ab") (R "c34")
                   , .cmpi64 (R "is_s_a") .eq (R "ab") (R "c115")
                   , .cmpi64 (R "is_sq_a") .eq (R "ab") (R "c39")
                   , .cmpi64 (R "is_at_a") .eq (R "ab") (R "c64")
                   , .cmpi64 (R "prev0") .eq (R "bprev_id") (R "c0")
                   ])
              , .ifI64 (R "ab1") (R "has_1")
                  [ .ops (shLoadByte (R "ab1v") (R "sbuf") (R "bai1") 110) ]
                  (R "ab1v")
                  []
                  (R "c0")
              , .ifI64 (R "ab2") (R "has_2")
                  [ .ops (shLoadByte (R "ab2v") (R "sbuf") (R "bai2") 120) ]
                  (R "ab2v")
                  []
                  (R "c0")
              , .ifI64 (R "ab3") (R "has_3")
                  [ .ops (shLoadByte (R "ab3v") (R "sbuf") (R "bai3") 125) ]
                  (R "ab3v")
                  []
                  (R "c0")
              , .ops
                  [ .cmpi64 (R "ab1_da") .eq (R "ab1") (R "c45")
                  , .cmpi64 (R "ab1_lb") .eq (R "ab1") (R "c91")
                  , .cmpi64 (R "ab1_ex") .eq (R "ab1") (R "c33")
                  , .cmpi64 (R "ab1_bs") .eq (R "ab1") (R "c92")
                  , .cmpi64 (R "ab2_q") .eq (R "ab2") (R "c34")
                  , .cmpi64 (R "ab2_sq") .eq (R "ab2") (R "c39")
                  , .cmpi64 (R "ab3_sq") .eq (R "ab3") (R "c39")
                  , .andi1 (R "is_lc") (R "is_da") (R "ab1_da")
                  , .andi1 (R "is_bc") (R "is_sl_a") (R "ab1_da")
                  , .andi1 (R "s_ex") (R "is_s_a") (R "ab1_ex")
                  , .andi1 (R "s_ex_q") (R "s_ex") (R "ab2_q")
                  , .andi1 (R "is_sstr") (R "s_ex_q") (R "prev0")
                  , .andi1 (R "is_attr") (R "is_at_a") (R "ab1_lb")
                  , .andi1 (R "c_esc") (R "ab1_bs") (R "ab3_sq")
                  , .ori1 (R "c_any") (R "c_esc") (R "ab2_sq")
                  , .andi1 (R "c_sq") (R "is_sq_a") (R "prev0")
                  , .andi1 (R "is_char0") (R "c_sq") (R "c_any")
                  ]
              -- Skip line comment, block comment, s!"...", "...", or 'c'
              , .ifI64 (R "skip_next") (R "is_lc")
                  [ .whileStmts "slc" [R "bai2", R "c0"]
                      [R "li", R "ldone"]
                      [ .cmpi64 (R "l_lt") .ult (R "li") (R "end")
                      , .cmpi64 (R "l_d0") .eq (R "ldone") (R "c0")
                      , .andi1 (R "l_go") (R "l_lt") (R "l_d0")
                      ]
                      (R "l_go")
                      [R "bli", R "bldone"]
                      [ .ops
                          (shLoadByte (R "lb") (R "sbuf") (R "bli") 130 ++
                           [ .cmpi64 (R "l_nl") .eq (R "lb") (R "c10")
                           , .selectI64 (R "n_ld") (R "l_nl") (R "c1") (R "c0")
                           , .addi64 (R "n_li") (R "bli") (R "c1")
                           ])
                      ]
                      [R "n_li", R "n_ld"]
                  ]
                  (.proj "slc" 0)
                  [ .ifI64 (R "bc_next") (R "is_bc")
                      [ .ops [ .callI64 (R "bc_n") "tlean_sh_skip_block_comment" [R "sbuf", R "bai", R "end"] ] ]
                      (R "bc_n")
                      [ .ifI64 (R "ss_next") (R "is_sstr")
                          [ .ops [ .callI64 (R "ss_n") "tlean_sh_skip_sstring" [R "sbuf", R "bai", R "end"] ] ]
                          (R "ss_n")
                          [ .ifI64 (R "st_next") (R "is_q_a")
                              [ .ops [ .callI64 (R "st_n") "tlean_sh_skip_string" [R "sbuf", R "bai", R "end"] ] ]
                              (R "st_n")
                              [ .ifI64 (R "ch_next") (R "is_char0")
                                  [ .ops [ .selectI64 (R "ch_n") (R "ab1_bs") (R "bai4") (R "bai3") ] ]
                                  (R "ch_n")
                                  []
                                  (R "bai")
                              ]
                              (R "ch_next")
                          ]
                          (R "st_next")
                      ]
                      (R "ss_next")
                  ]
                  (R "bc_next")
              , .ops
                  [ .ori1 (R "s1") (R "is_lc") (R "is_bc")
                  , .ori1 (R "s2") (R "is_sstr") (R "is_q_a")
                  , .ori1 (R "s12") (R "s1") (R "s2")
                  , .ori1 (R "did_skip") (R "s12") (R "is_char0")
                  , .selectI64 (R "not_skip64") (R "did_skip") (R "c0") (R "c1")
                  , .cmpi64 (R "not_skip") .eq (R "not_skip64") (R "c1")
                  , .andi1 (R "chk_attr") (R "not_skip") (R "is_attr")
                  ]
              -- Check @[implemented_by or @[extern
              , .ifI64 (R "attr_bad") (R "chk_attr")
                  [ .ops [ .addi64 (R "at0") (R "bai") (R "c2") ]
                  , .whileStmts "at" [R "at0", R "c1"]
                      [R "ati", R "atgo"]
                      [ .cmpi64 (R "at_lt") .ult (R "ati") (R "end")
                      , .cmpi64 (R "at_g1") .eq (R "atgo") (R "c1")
                      , .andi1 (R "at_go") (R "at_lt") (R "at_g1")
                      ]
                      (R "at_go")
                      [R "bati", R "batgo"]
                      [ .ops
                          (shLoadByte (R "atb") (R "sbuf") (R "bati") 140 ++
                           shIsIdentCont (R "at_ic") (R "atb") 150 ++
                           [ .addi64 (R "bati1") (R "bati") (R "c1")
                           , .selectI64 (R "nati") (R "at_ic") (R "bati1") (R "bati")
                           , .selectI64 (R "natgo") (R "at_ic") (R "c1") (R "c0")
                           ])
                      ]
                      [R "nati", R "natgo"]
                  , .ops
                      [ .subi64 (R "at_len") (.proj "at" 0) (R "at0")
                      , .callI64 (R "at_h") "tlean_sh_hash_slice" [R "sbuf", R "at0", R "at_len"]
                      , .cmpi64 (R "is_ib") .eq (R "at_h") (R "hs_implby")
                      , .cmpi64 (R "is_ex") .eq (R "at_h") (R "hs_extern")
                      , .ori1 (R "ab_hit") (R "is_ib") (R "is_ex")
                      , .selectI64 (R "abv") (R "ab_hit") (R "c1") (R "c0")
                      ]
                  ]
                  (R "abv")
                  []
                  (R "c0")
              -- Check identifier token when !did_skip && !prev_id && isAlphaUnder(ab)
              , .ops
                  (shIsAlphaUnder (R "is_au") (R "ab") 200 ++
                   [ .andi1 (R "id0") (R "not_skip") (R "prev0")
                   , .andi1 (R "chk_kw") (R "id0") (R "is_au")
                   ])
              , .ifI64 (R "kw_end") (R "chk_kw")
                  [ .whileStmts "kw" [R "bai", R "c1"]
                      [R "ki", R "kgo"]
                      [ .cmpi64 (R "k_lt") .ult (R "ki") (R "end")
                      , .cmpi64 (R "k_g1") .eq (R "kgo") (R "c1")
                      , .andi1 (R "k_ok_go") (R "k_lt") (R "k_g1")
                      ]
                      (R "k_ok_go")
                      [R "bki", R "bkgo"]
                      [ .ops
                          (shLoadByte (R "kb") (R "sbuf") (R "bki") 240 ++
                           shIsIdentCont (R "k_ic") (R "kb") 250 ++
                           [ .cmpi64 (R "k_dot") .eq (R "kb") (R "c46")
                           , .ori1 (R "k_ok") (R "k_ic") (R "k_dot")
                           , .addi64 (R "bki1") (R "bki") (R "c1")
                           , .selectI64 (R "nki") (R "k_ok") (R "bki1") (R "bki")
                           , .selectI64 (R "nkgo") (R "k_ok") (R "c1") (R "c0")
                           ])
                      ]
                      [R "nki", R "nkgo"]
                  ]
                  (.proj "kw" 0)
                  []
                  (R "bai")
              , .ifI64 (R "kw_bad") (R "chk_kw")
                  [ .ops
                      [ .subi64 (R "kw_len") (R "kw_end") (R "bai")
                      , .callI64 (R "kw_h") "tlean_sh_hash_slice" [R "sbuf", R "bai", R "kw_len"]
                      , .cmpi64 (R "k0") .eq (R "kw_h") (R "hs_sorry")
                      , .cmpi64 (R "k1") .eq (R "kw_h") (R "hs_admit")
                      , .cmpi64 (R "k2") .eq (R "kw_h") (R "hs_sorryax")
                      , .cmpi64 (R "k3") .eq (R "kw_h") (R "hs_natdec")
                      , .cmpi64 (R "k4") .eq (R "kw_h") (R "hs_redbool")
                      , .cmpi64 (R "k5") .eq (R "kw_h") (R "hs_trust")
                      , .cmpi64 (R "k6") .eq (R "kw_h") (R "hs_unsafe")
                      , .cmpi64 (R "k7") .eq (R "kw_h") (R "hs_dbg")
                      , .cmpi64 (R "k8") .eq (R "kw_h") (R "hs_noncomp")
                      , .cmpi64 (R "k9") .eq (R "kw_h") (R "hs_partial")
                      , .ori1 (R "ko01") (R "k0") (R "k1")
                      , .ori1 (R "ko23") (R "k2") (R "k3")
                      , .ori1 (R "ko45") (R "k4") (R "k5")
                      , .ori1 (R "ko67") (R "k6") (R "k7")
                      , .ori1 (R "ko03") (R "ko01") (R "ko23")
                      , .ori1 (R "ko47") (R "ko45") (R "ko67")
                      , .ori1 (R "kb_common") (R "ko03") (R "ko47")
                      , .ori1 (R "ko89") (R "k8") (R "k9")
                      , .andi1 (R "kb_strict") (R "is_strict") (R "ko89")
                      , .ori1 (R "kb_all") (R "kb_common") (R "kb_strict")
                      , .selectI64 (R "kb_v") (R "kb_all") (R "c1") (R "c0")
                      ]
                  ]
                  (R "kb_v")
                  []
                  (R "c0")
              -- Compute next state (ai, prev_id, abad)
              , .ops
                  (shIsIdentCont (R "ab_ic") (R "ab") 400 ++
                   [ .cmpi64 (R "ab_dot") .eq (R "ab") (R "c46")
                   , .ori1 (R "ab_id_dot") (R "ab_ic") (R "ab_dot")
                   , .selectI64 (R "nprev_step") (R "ab_id_dot") (R "c1") (R "c0")
                   , .selectI64 (R "ai_a") (R "chk_kw") (R "kw_end") (R "bai1")
                   , .selectI64 (R "n_ai") (R "did_skip") (R "skip_next") (R "ai_a")
                   , .selectI64 (R "prev_a") (R "chk_kw") (R "c0") (R "nprev_step")
                   , .selectI64 (R "n_prev") (R "did_skip") (R "c0") (R "prev_a")
                   , .addi64 (R "n_abad") (R "attr_bad") (R "kw_bad")
                   ])
              ]
              [R "n_ai", R "n_prev", R "n_abad"]
          , .ops
              [ .cmpi64 (R "aud_bad") .ugt (.proj "aud" 2) (R "c0")
              , .selectI64 (R "aud_rc") (R "aud_bad") (R "c1") (R "c0")
              ]
          ]
          (R "aud_rc")
      ]
  }

/-- `@tlean_sh_lex_buf(%heap, %sbuf, %off, %len) -> i64` (`0` ok, `1` lex/capacity error) -/
def lowerShLexBuf : MLIRFunc :=
  { name := "tlean_sh_lex_buf"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "off", .i64), (R "len", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c9") 9
           , .constI64 (R "c10") 10
           , .constI64 (R "c13") 13
           , .constI64 (R "c16") 16
           , .constI64 (R "c32") 32
           , .constI64 (R "c33") 33
           , .constI64 (R "c34") 34
           , .constI64 (R "c35") 35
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
           , .constI64 (R "c58") 58
           , .constI64 (R "c60") 60
           , .constI64 (R "c61") 61
           , .constI64 (R "c62") 62
           , .constI64 (R "c64") 64
           , .constI64 (R "c65") 65
           , .constI64 (R "c70") 70
           , .constI64 (R "c71") 71
           , .constI64 (R "c88") 88
           , .constI64 (R "c91") 91
           , .constI64 (R "c92") 92
           , .constI64 (R "c93") 93
           , .constI64 (R "c96") 96
           , .constI64 (R "c97") 97
           , .constI64 (R "c102") 102
           , .constI64 (R "c103") 103
           , .constI64 (R "c110") 110
           , .constI64 (R "c114") 114
           , .constI64 (R "c115") 115
           , .constI64 (R "c116") 116
           , .constI64 (R "c120") 120
           , .constI64 (R "c123") 123
           , .constI64 (R "c124") 124
           , .constI64 (R "c125") 125
           , .constI64 (R "ce2") 0xE2
           , .constI64 (R "c86") 0x86
           , .constI64 (R "c92u") 0x92
           , .constI64 (R "cc3") 0xC3
           , .constI64 (R "c97u") 0x97
           , .constI64 (R "tk_id") SH_TK_IDENT
           , .constI64 (R "tk_nat") SH_TK_NAT
           , .constI64 (R "tk_str") SH_TK_STR
           , .constI64 (R "tk_sstr") SH_TK_SSTR
           , .constI64 (R "tk_char") SH_TK_CHAR
           , .constI64 (R "tk_other") SH_TK_OTHER
           , .addi64 (R "end") (R "off") (R "len")
           ] ++ shStoreH SH_H_ERR (R "c0") 5)
      , .whileStmts "lx" [R "off", R "c0", R "c0"]
          [R "li", R "col", R "err"]
          ( [ .cmpi64 (R "lt_e") .ult (R "li") (R "end")
            , .cmpi64 (R "e0") .eq (R "err") (R "c0")
            , .andi1 (R "go0") (R "lt_e") (R "e0")
            ] ++ shLoadH (R "herr") SH_H_ERR 7 ++
            [ .cmpi64 (R "he0") .eq (R "herr") (R "c0")
            , .andi1 (R "go") (R "go0") (R "he0")
            ] )
          (R "go")
          [R "bli", R "bcol", R "berr"]
          [ .ops
              (shLoadByte (R "b") (R "sbuf") (R "bli") 10 ++
               [ .addi64 (R "bli1") (R "bli") (R "c1")
               , .addi64 (R "bli2") (R "bli") (R "c2")
               , .addi64 (R "bli3") (R "bli") (R "c3")
               , .addi64 (R "bli4") (R "bli") (R "c4")
               , .cmpi64 (R "has1") .ult (R "bli1") (R "end")
               , .cmpi64 (R "has2") .ult (R "bli2") (R "end")
               , .cmpi64 (R "has3") .ult (R "bli3") (R "end")
               ])
          , .ifI64 (R "b1") (R "has1")
              [ .ops (shLoadByte (R "b1v") (R "sbuf") (R "bli1") 20) ]
              (R "b1v")
              []
              (R "c0")
          , .ifI64 (R "b2") (R "has2")
              [ .ops (shLoadByte (R "b2v") (R "sbuf") (R "bli2") 30) ]
              (R "b2v")
              []
              (R "c0")
          , .ifI64 (R "b3") (R "has3")
              [ .ops (shLoadByte (R "b3v") (R "sbuf") (R "bli3") 35) ]
              (R "b3v")
              []
              (R "c0")
          , .ops
              (shIsWs (R "is_ws") (R "b") 40 ++
               [ .cmpi64 (R "is_nl") .eq (R "b") (R "c10")
               , .cmpi64 (R "is_da") .eq (R "b") (R "c45")
               , .cmpi64 (R "is_sl") .eq (R "b") (R "c47")
               , .cmpi64 (R "b1_da") .eq (R "b1") (R "c45")
               , .andi1 (R "is_lc") (R "is_da") (R "b1_da")
               , .andi1 (R "is_bc") (R "is_sl") (R "b1_da")
               , .ori1 (R "is_cm") (R "is_lc") (R "is_bc")
               , .ori1 (R "is_skip") (R "is_ws") (R "is_cm")
               ])
          , .ifI64 (R "skip_next_i") (R "is_ws")
              []
              (R "bli1")
              [ .ifI64 (R "lc_ni") (R "is_lc")
                  [ .whileStmts "lxlc" [R "bli2", R "c0"]
                      [R "ci", R "cd"]
                      [ .cmpi64 (R "clt") .ult (R "ci") (R "end")
                      , .cmpi64 (R "cd0") .eq (R "cd") (R "c0")
                      , .andi1 (R "cgo") (R "clt") (R "cd0")
                      ]
                      (R "cgo")
                      [R "bci", R "bcd"]
                      [ .ops
                          (shLoadByte (R "cb") (R "sbuf") (R "bci") 60 ++
                           [ .cmpi64 (R "cnl") .eq (R "cb") (R "c10")
                           , .selectI64 (R "ncd") (R "cnl") (R "c1") (R "c0")
                           , .addi64 (R "nci") (R "bci") (R "c1")
                           ])
                      ]
                      [R "nci", R "ncd"]
                  ]
                  (.proj "lxlc" 0)
                  [ .ifI64 (R "bc_ni") (R "is_bc")
                      [ .ops [ .callI64 (R "bcn") "tlean_sh_skip_block_comment" [R "sbuf", R "bli", R "end"] ] ]
                      (R "bcn")
                      []
                      (R "bli1")
                  ]
                  (R "bc_ni")
              ]
              (R "lc_ni")
          , .ops
              [ .selectI64 (R "skip_col_w") (R "is_nl") (R "c0") (R "bcol")
              , .addi64 (R "skip_col_w1") (R "skip_col_w") (R "c1")
              , .selectI64 (R "skip_col_fin") (R "is_nl") (R "c0") (R "skip_col_w1")
              , .selectI64 (R "skip_col") (R "is_lc") (R "c0") (R "skip_col_fin")
              , .cmpi64 (R "skip_err_cmp") .ugt (R "skip_next_i") (R "end")
              , .andi1 (R "bc_bad") (R "is_bc") (R "skip_err_cmp")
              , .selectI64 (R "skip_err") (R "bc_bad") (R "c1") (R "c0")
              ]
          -- Non-skip token branch
          , .ifI64 (R "tok_next_i") (R "is_skip")
              []
              (R "skip_next_i")
              [ .ops
                  (shIsDigit (R "is_dig") (R "b") 80 ++
                   shIsAlphaUnder (R "is_au") (R "b") 90 ++
                   [ .cmpi64 (R "is_s") .eq (R "b") (R "c115")
                   , .cmpi64 (R "b1_ex") .eq (R "b1") (R "c33")
                   , .cmpi64 (R "b2_q") .eq (R "b2") (R "c34")
                   , .andi1 (R "s1") (R "is_s") (R "b1_ex")
                   , .andi1 (R "is_sstr") (R "s1") (R "b2_q")
                   , .cmpi64 (R "is_q") .eq (R "b") (R "c34")
                   , .cmpi64 (R "is_sq") .eq (R "b") (R "c39")
                   , .cmpi64 (R "b1_bs") .eq (R "b1") (R "c92")
                   , .cmpi64 (R "b2_sq") .eq (R "b2") (R "c39")
                   , .cmpi64 (R "b3_sq") .eq (R "b3") (R "c39")
                   , .andi1 (R "ch_esc") (R "b1_bs") (R "b3_sq")
                   , .ori1 (R "ch_ok") (R "ch_esc") (R "b2_sq")
                   , .andi1 (R "is_char") (R "is_sq") (R "ch_ok")
                   ])
              -- 1. s!"..."
              , .ifI64 (R "res_sstr") (R "is_sstr")
                  [ .ops
                      [ .callI64 (R "ssn") "tlean_sh_skip_sstring" [R "sbuf", R "bli", R "end"]
                      , .cmpi64 (R "ss_bad") .ugt (R "ssn") (R "end")
                      ]
                  , .ifI64 (R "ss_rc") (R "ss_bad")
                      [ .ops (shStoreH SH_H_ERR (R "c1") 122) ]
                      (R "c1")
                      [ .ops
                          [ .subi64 (R "ss_len") (R "ssn") (R "bli4")
                          , .callI64 (R "ss_ap") "tlean_sh_append_tok" [R "heap", R "tk_sstr", R "bli3", R "ss_len", R "bcol"]
                          , .cmpi64 (R "ss_ap_bad") .ugt (R "ss_ap") (R "c0")
                          ]
                      , .ifI64 (R "ss_ap_er") (R "ss_ap_bad")
                          [ .ops (shStoreH SH_H_ERR (R "c1") 124) ]
                          (R "c1")
                          []
                          (R "c0")
                      ]
                      (R "ss_ap_er")
                  ]
                  (R "ssn")
                  -- 2. "..." (decode escapes into SBUF)
                  [ .ifI64 (R "res_str") (R "is_q")
                      [ .ops (shLoadH (R "dst0") SH_H_SBUF_LEN 130)
                      , .whileStmts "dstr" [R "bli1", R "dst0", R "c0"]
                          [R "di", R "ddst", R "ddone"]
                          [ .cmpi64 (R "dlt") .ult (R "di") (R "end")
                          , .cmpi64 (R "dd0") .eq (R "ddone") (R "c0")
                          , .andi1 (R "dgo") (R "dlt") (R "dd0")
                          ]
                          (R "dgo")
                          [R "bdi", R "bddst", R "bddone"]
                          [ .ops
                              (shLoadByte (R "db") (R "sbuf") (R "bdi") 140 ++
                               [ .cmpi64 (R "d_q") .eq (R "db") (R "c34")
                               , .cmpi64 (R "d_bs") .eq (R "db") (R "c92")
                               , .addi64 (R "bdi1") (R "bdi") (R "c1")
                               , .addi64 (R "bdi2") (R "bdi") (R "c2")
                               , .cmpi64 (R "d_has1") .ult (R "bdi1") (R "end")
                               , .andi1 (R "do_esc") (R "d_bs") (R "d_has1")
                               ])
                          , .ifI64 (R "d_ch") (R "do_esc")
                              [ .ops
                                  (shLoadByte (R "eb") (R "sbuf") (R "bdi1") 150 ++
                                   [ .cmpi64 (R "e_n") .eq (R "eb") (R "c110")
                                   , .cmpi64 (R "e_t") .eq (R "eb") (R "c116")
                                   , .cmpi64 (R "e_r") .eq (R "eb") (R "c114")
                                   , .cmpi64 (R "e_0") .eq (R "eb") (R "c48")
                                   , .selectI64 (R "ev1") (R "e_0") (R "c0") (R "eb")
                                   , .selectI64 (R "ev2") (R "e_r") (R "c13") (R "ev1")
                                   , .selectI64 (R "ev3") (R "e_t") (R "c9") (R "ev2")
                                   , .selectI64 (R "ev4") (R "e_n") (R "c10") (R "ev3")
                                   ])
                              ]
                              (R "ev4")
                              []
                              (R "db")
                          , .ifI64 (R "nddst") (R "d_q")
                              []
                              (R "bddst")
                              [ .ops
                                  (shStoreByte (R "d_ch") (R "sbuf") (R "bddst") 160 ++
                                   [ .addi64 (R "bddst1") (R "bddst") (R "c1") ])
                              ]
                              (R "bddst1")
                          , .ops
                              [ .selectI64 (R "nddone") (R "d_q") (R "c1") (R "c0")
                              , .selectI64 (R "ndi_e") (R "do_esc") (R "bdi2") (R "bdi1")
                              ]
                          ]
                          [R "ndi_e", R "nddst", R "nddone"]
                      , .ops
                          [ .cmpi64 (R "ds_ok") .eq (.proj "dstr" 2) (R "c1")
                          , .subi64 (R "d_slen") (.proj "dstr" 1) (R "dst0")
                          , .addi64 (R "dst_nul") (.proj "dstr" 1) (R "c1")
                          ]
                      , .ifI64 (R "ds_rc") (R "ds_ok")
                          [ .ops
                              (shStoreByte (R "c0") (R "sbuf") (.proj "dstr" 1) 170 ++
                               shStoreH SH_H_SBUF_LEN (R "dst_nul") 180 ++
                               [ .callI64 (R "ds_ap") "tlean_sh_append_tok" [R "heap", R "tk_str", R "dst0", R "d_slen", R "bcol"]
                               , .cmpi64 (R "ds_ap_bad") .ugt (R "ds_ap") (R "c0")
                               ])
                          , .ifI64 (R "ds_ap_er") (R "ds_ap_bad")
                              [ .ops (shStoreH SH_H_ERR (R "c1") 184) ]
                              (R "c1")
                              []
                              (R "c0")
                          ]
                          (R "ds_ap_er")
                          [ .ops (shStoreH SH_H_ERR (R "c1") 186) ]
                          (R "c1")
                      ]
                      (.proj "dstr" 0)
                      -- 3. 'c' char literal
                      [ .ifI64 (R "res_ch") (R "is_char")
                          [ .ops
                              [ .cmpi64 (R "ch_n") .eq (R "b2") (R "c110")
                              , .cmpi64 (R "ch_t") .eq (R "b2") (R "c116")
                              , .cmpi64 (R "ch_r") .eq (R "b2") (R "c114")
                              , .selectI64 (R "cev1") (R "ch_r") (R "c13") (R "b2")
                              , .selectI64 (R "cev2") (R "ch_t") (R "c9") (R "cev1")
                              , .selectI64 (R "cev3") (R "ch_n") (R "c10") (R "cev2")
                              , .selectI64 (R "ch_val") (R "b1_bs") (R "cev3") (R "b1")
                              , .selectI64 (R "ch_nxt") (R "b1_bs") (R "bli4") (R "bli3")
                              , .callI64 (R "ch_ap") "tlean_sh_append_tok" [R "heap", R "tk_char", R "ch_val", R "c1", R "bcol"]
                              ]
                          ]
                          (R "ch_nxt")
                          -- 4. Nat literal (hex 0x or decimal)
                          [ .ifI64 (R "res_nat") (R "is_dig")
                              [ .ops
                                  [ .cmpi64 (R "is_0") .eq (R "b") (R "c48")
                                  , .cmpi64 (R "is_x") .eq (R "b1") (R "c120")
                                  , .cmpi64 (R "is_X") .eq (R "b1") (R "c88")
                                  , .ori1 (R "is_xX") (R "is_x") (R "is_X")
                                  , .andi1 (R "is_hex") (R "is_0") (R "is_xX")
                                  , .selectI64 (R "n0") (R "is_hex") (R "bli2") (R "bli")
                                  ]
                              , .whileStmts "nat" [R "n0", R "c0", R "c1"]
                                  [R "ni", R "nv", R "ngo"]
                                  [ .cmpi64 (R "nlt") .ult (R "ni") (R "end")
                                  , .cmpi64 (R "ng1") .eq (R "ngo") (R "c1")
                                  , .andi1 (R "ndgo") (R "nlt") (R "ng1")
                                  ]
                                  (R "ndgo")
                                  [R "bni", R "bnv", R "bngo"]
                                  [ .ops
                                      (shLoadByte (R "nb") (R "sbuf") (R "bni") 190 ++
                                       shIsDigit (R "nd_dec") (R "nb") 200 ++
                                       [ .cmpi64 (R "hl_lo") .ugt (R "nb") (R "c96")
                                       , .cmpi64 (R "hl_hi") .ult (R "nb") (R "c103")
                                       , .andi1 (R "is_ha") (R "hl_lo") (R "hl_hi")
                                       , .cmpi64 (R "hu_lo") .ugt (R "nb") (R "c64")
                                       , .cmpi64 (R "hu_hi") .ult (R "nb") (R "c71")
                                       , .andi1 (R "is_hA") (R "hu_lo") (R "hu_hi")
                                       , .ori1 (R "is_halpha") (R "is_ha") (R "is_hA")
                                       , .ori1 (R "is_hdig") (R "nd_dec") (R "is_halpha")
                                       , .andi1 (R "n_ok_h") (R "is_hex") (R "is_hdig")
                                       , .ori1 (R "n_ok") (R "nd_dec") (R "n_ok_h")
                                       , .subi64 (R "d_dec") (R "nb") (R "c48")
                                       , .subi64 (R "d_ha0") (R "nb") (R "c97")
                                       , .addi64 (R "d_ha") (R "d_ha0") (R "c10")
                                       , .subi64 (R "d_hA0") (R "nb") (R "c65")
                                       , .addi64 (R "d_hA") (R "d_hA0") (R "c10")
                                       , .selectI64 (R "dv1") (R "is_ha") (R "d_ha") (R "d_dec")
                                       , .selectI64 (R "dv") (R "is_hA") (R "d_hA") (R "dv1")
                                       , .selectI64 (R "base") (R "is_hex") (R "c16") (R "c10")
                                       , .mulI64 (R "nv0") (R "bnv") (R "base")
                                       , .addi64 (R "nv1") (R "nv0") (R "dv")
                                       , .addi64 (R "bni1") (R "bni") (R "c1")
                                       , .selectI64 (R "nni") (R "n_ok") (R "bni1") (R "bni")
                                       , .selectI64 (R "nnv") (R "n_ok") (R "nv1") (R "bnv")
                                       , .selectI64 (R "nngo") (R "n_ok") (R "c1") (R "c0")
                                       ])
                                  ]
                                  [R "nni", R "nnv", R "nngo"]
                              , .ops
                                  [ .subi64 (R "nlen") (.proj "nat" 0) (R "bli")
                                  , .callI64 (R "nat_ap") "tlean_sh_append_tok" [R "heap", R "tk_nat", (.proj "nat" 1), R "nlen", R "bcol"]
                                  ]
                              ]
                              (.proj "nat" 0)
                              -- 5. Identifier
                              [ .ifI64 (R "res_id") (R "is_au")
                                  [ .whileStmts "id" [R "bli1", R "c1"]
                                      [R "ii", R "igo"]
                                      [ .cmpi64 (R "ilt") .ult (R "ii") (R "end")
                                      , .cmpi64 (R "ig1") .eq (R "igo") (R "c1")
                                      , .andi1 (R "idgo") (R "ilt") (R "ig1")
                                      ]
                                      (R "idgo")
                                      [R "bii", R "bigo"]
                                      [ .ops
                                          (shLoadByte (R "ib") (R "sbuf") (R "bii") 220 ++
                                           shIsIdentCont (R "i_ic") (R "ib") 230 ++
                                           [ .addi64 (R "bii1") (R "bii") (R "c1")
                                           , .selectI64 (R "nii") (R "i_ic") (R "bii1") (R "bii")
                                           , .selectI64 (R "nigo") (R "i_ic") (R "c1") (R "c0")
                                           ])
                                      ]
                                      [R "nii", R "nigo"]
                                  , .ops
                                      [ .subi64 (R "id_len") (.proj "id" 0) (R "bli")
                                      , .callI64 (R "id_ap") "tlean_sh_append_tok" [R "heap", R "tk_id", R "bli", R "id_len", R "bcol"]
                                      ]
                                  ]
                                  (.proj "id" 0)
                                  -- 6 & 7 & 8. Unicode arrows/times, 2-char ops, 1-char ops
                                  [ .ops
                                      [ .cmpi64 (R "u_e2") .eq (R "b") (R "ce2")
                                      , .cmpi64 (R "u_86") .eq (R "b1") (R "c86")
                                      , .cmpi64 (R "u_92") .eq (R "b2") (R "c92u")
                                      , .andi1 (R "u_ar0") (R "u_e2") (R "u_86")
                                      , .andi1 (R "is_uarrow") (R "u_ar0") (R "u_92")
                                      , .cmpi64 (R "u_c3") .eq (R "b") (R "cc3")
                                      , .cmpi64 (R "u_97") .eq (R "b1") (R "c97u")
                                      , .andi1 (R "is_utimes") (R "u_c3") (R "u_97")
                                      -- 2-char ops
                                      , .cmpi64 (R "is_col") .eq (R "b") (R "c58")
                                      , .cmpi64 (R "is_eq") .eq (R "b") (R "c61")
                                      , .cmpi64 (R "is_pl") .eq (R "b") (R "c43")
                                      , .cmpi64 (R "is_lt") .eq (R "b") (R "c60")
                                      , .cmpi64 (R "is_gt") .eq (R "b") (R "c62")
                                      , .cmpi64 (R "is_ex") .eq (R "b") (R "c33")
                                      , .cmpi64 (R "is_an") .eq (R "b") (R "c38")
                                      , .cmpi64 (R "is_pi") .eq (R "b") (R "c124")
                                      , .cmpi64 (R "b1_eq") .eq (R "b1") (R "c61")
                                      , .cmpi64 (R "b1_gt") .eq (R "b1") (R "c62")
                                      , .cmpi64 (R "b1_col") .eq (R "b1") (R "c58")
                                      , .cmpi64 (R "b1_pl") .eq (R "b1") (R "c43")
                                      , .cmpi64 (R "b1_an") .eq (R "b1") (R "c38")
                                      , .cmpi64 (R "b1_pi") .eq (R "b1") (R "c124")
                                      , .andi1 (R "op_asg") (R "is_col") (R "b1_eq")
                                      , .andi1 (R "op_cns") (R "is_col") (R "b1_col")
                                      , .andi1 (R "op_arr") (R "is_da") (R "b1_gt")
                                      , .andi1 (R "op_far") (R "is_eq") (R "b1_gt")
                                      , .andi1 (R "op_eqeq") (R "is_eq") (R "b1_eq")
                                      , .andi1 (R "op_app") (R "is_pl") (R "b1_pl")
                                      , .andi1 (R "op_ne") (R "is_ex") (R "b1_eq")
                                      , .andi1 (R "op_le") (R "is_lt") (R "b1_eq")
                                      , .andi1 (R "op_ge") (R "is_gt") (R "b1_eq")
                                      , .andi1 (R "op_and") (R "is_an") (R "b1_an")
                                      , .andi1 (R "op_or") (R "is_pi") (R "b1_pi")
                                      , .ori1 (R "t2a") (R "op_asg") (R "op_cns")
                                      , .ori1 (R "t2b") (R "op_arr") (R "op_far")
                                      , .ori1 (R "t2c") (R "op_eqeq") (R "op_app")
                                      , .ori1 (R "t2d") (R "op_ne") (R "op_le")
                                      , .ori1 (R "t2e") (R "op_ge") (R "op_and")
                                      , .ori1 (R "t2f") (R "op_or") (R "is_utimes")
                                      , .ori1 (R "t2ab") (R "t2a") (R "t2b")
                                      , .ori1 (R "t2cd") (R "t2c") (R "t2d")
                                      , .ori1 (R "t2ef") (R "t2e") (R "t2f")
                                      , .ori1 (R "t2abcd") (R "t2ab") (R "t2cd")
                                      , .ori1 (R "is_2b") (R "t2abcd") (R "t2ef")
                                      -- Select 1-char token kind
                                      , .constI64 (R "c40k") SH_TK_LPAREN
                                      , .constI64 (R "c41k") SH_TK_RPAREN
                                      , .constI64 (R "c91k") SH_TK_LBRACK
                                      , .constI64 (R "c93k") SH_TK_RBRACK
                                      , .constI64 (R "c123k") SH_TK_LBRACE
                                      , .constI64 (R "c125k") SH_TK_RBRACE
                                      , .constI64 (R "c44k") SH_TK_COMMA
                                      , .constI64 (R "c58k") SH_TK_COLON
                                      , .constI64 (R "c124k") SH_TK_PIPE
                                      , .constI64 (R "c46k") SH_TK_DOT
                                      , .constI64 (R "c43k") SH_TK_PLUS
                                      , .constI64 (R "c45k") SH_TK_MINUS
                                      , .constI64 (R "c42k") SH_TK_STAR
                                      , .constI64 (R "c47k") SH_TK_SLASH
                                      , .constI64 (R "c37k") SH_TK_MOD
                                      , .constI64 (R "c60k") SH_TK_LT
                                      , .constI64 (R "c62k") SH_TK_GT
                                      , .constI64 (R "c33k") SH_TK_BANG
                                      , .constI64 (R "c64k") SH_TK_AT
                                      , .constI64 (R "c35k") SH_TK_HASH
                                      , .cmpi64 (R "is_40") .eq (R "b") (R "c40")
                                      , .cmpi64 (R "is_41") .eq (R "b") (R "c41")
                                      , .cmpi64 (R "is_91") .eq (R "b") (R "c91")
                                      , .cmpi64 (R "is_93") .eq (R "b") (R "c93")
                                      , .cmpi64 (R "is_123") .eq (R "b") (R "c123")
                                      , .cmpi64 (R "is_125") .eq (R "b") (R "c125")
                                      , .cmpi64 (R "is_44") .eq (R "b") (R "c44")
                                      , .cmpi64 (R "is_42") .eq (R "b") (R "c42")
                                      , .cmpi64 (R "is_37") .eq (R "b") (R "c37")
                                      , .cmpi64 (R "is_46") .eq (R "b") (R "c46")
                                      , .cmpi64 (R "is_35") .eq (R "b") (R "c35")
                                      , .selectI64 (R "k1_1") (R "is_35") (R "c35k") (R "tk_other")
                                      , .cmpi64 (R "is_at_chk") .eq (R "b") (R "c64")
                                      , .selectI64 (R "k1_2b") (R "is_at_chk") (R "c64k") (R "k1_1")
                                      , .selectI64 (R "k1_3") (R "is_ex") (R "c33k") (R "k1_2b")
                                      , .selectI64 (R "k1_4") (R "is_gt") (R "c62k") (R "k1_3")
                                      , .selectI64 (R "k1_5") (R "is_lt") (R "c60k") (R "k1_4")
                                      , .selectI64 (R "k1_6") (R "is_37") (R "c37k") (R "k1_5")
                                      , .selectI64 (R "k1_7") (R "is_sl") (R "c47k") (R "k1_6")
                                      , .selectI64 (R "k1_8") (R "is_42") (R "c42k") (R "k1_7")
                                      , .selectI64 (R "k1_9") (R "is_da") (R "c45k") (R "k1_8")
                                      , .selectI64 (R "k1_10") (R "is_pl") (R "c43k") (R "k1_9")
                                      , .selectI64 (R "k1_11") (R "is_46") (R "c46k") (R "k1_10")
                                      , .selectI64 (R "k1_12") (R "is_pi") (R "c124k") (R "k1_11")
                                      , .selectI64 (R "k1_13") (R "is_col") (R "c58k") (R "k1_12")
                                      , .selectI64 (R "k1_14") (R "is_44") (R "c44k") (R "k1_13")
                                      , .selectI64 (R "k1_15") (R "is_125") (R "c125k") (R "k1_14")
                                      , .selectI64 (R "k1_16") (R "is_123") (R "c123k") (R "k1_15")
                                      , .selectI64 (R "k1_17") (R "is_93") (R "c93k") (R "k1_16")
                                      , .selectI64 (R "k1_18") (R "is_91") (R "c91k") (R "k1_17")
                                      , .selectI64 (R "k1_19") (R "is_41") (R "c41k") (R "k1_18")
                                      , .selectI64 (R "k1_fin") (R "is_40") (R "c40k") (R "k1_19")
                                      -- 2-char token kinds
                                      , .constI64 (R "tk_asg") SH_TK_ASSIGN
                                      , .constI64 (R "tk_cns") SH_TK_CONS
                                      , .constI64 (R "tk_arr") SH_TK_ARROW
                                      , .constI64 (R "tk_far") SH_TK_FATARROW
                                      , .constI64 (R "tk_eqeq") SH_TK_EQEQ
                                      , .constI64 (R "tk_app") SH_TK_APPEND
                                      , .constI64 (R "tk_ne") SH_TK_NE
                                      , .constI64 (R "tk_le") SH_TK_LE
                                      , .constI64 (R "tk_ge") SH_TK_GE
                                      , .constI64 (R "tk_and") SH_TK_AND
                                      , .constI64 (R "tk_or") SH_TK_OR
                                      , .constI64 (R "tk_tms") SH_TK_TIMES
                                      , .selectI64 (R "k2_1") (R "is_utimes") (R "tk_tms") (R "k1_fin")
                                      , .selectI64 (R "k2_2") (R "op_or") (R "tk_or") (R "k2_1")
                                      , .selectI64 (R "k2_3") (R "op_and") (R "tk_and") (R "k2_2")
                                      , .selectI64 (R "k2_4") (R "op_ge") (R "tk_ge") (R "k2_3")
                                      , .selectI64 (R "k2_5") (R "op_le") (R "tk_le") (R "k2_4")
                                      , .selectI64 (R "k2_6") (R "op_ne") (R "tk_ne") (R "k2_5")
                                      , .selectI64 (R "k2_7") (R "op_app") (R "tk_app") (R "k2_6")
                                      , .selectI64 (R "k2_8") (R "op_eqeq") (R "tk_eqeq") (R "k2_7")
                                      , .selectI64 (R "k2_9") (R "op_far") (R "tk_far") (R "k2_8")
                                      , .selectI64 (R "k2_10") (R "op_arr") (R "tk_arr") (R "k2_9")
                                      , .selectI64 (R "k2_11") (R "op_cns") (R "tk_cns") (R "k2_10")
                                      , .selectI64 (R "k2_12") (R "op_asg") (R "tk_asg") (R "k2_11")
                                      , .selectI64 (R "k_op") (R "is_uarrow") (R "tk_arr") (R "k2_12")
                                      , .selectI64 (R "op_len") (R "is_2b") (R "c2") (R "c1")
                                      , .selectI64 (R "op_len_u") (R "is_uarrow") (R "c3") (R "op_len")
                                      , .addi64 (R "op_nxt") (R "bli") (R "op_len_u")
                                      , .callI64 (R "op_ap") "tlean_sh_append_tok" [R "heap", R "k_op", R "bli", R "op_len_u", R "bcol"]
                                      ]
                                  ]
                                  (R "op_nxt")
                              ]
                              (R "res_id")
                          ]
                          (R "res_nat")
                      ]
                      (R "res_ch")
                  ]
                  (R "res_str")
              ]
              (R "res_sstr")
          , .ops
              [ .subi64 (R "t_adv") (R "tok_next_i") (R "bli")
              , .addi64 (R "t_col") (R "bcol") (R "t_adv")
              , .selectI64 (R "n_col") (R "is_skip") (R "skip_col") (R "t_col")
              , .selectI64 (R "n_err") (R "is_skip") (R "skip_err") (R "c0")
              ]
          ]
          [R "tok_next_i", R "n_col", R "n_err"]
      , .ops
          ([ .cmpi64 (R "lx_bad0") .ugt (.proj "lx" 2) (R "c0") ] ++
           shLoadH (R "herr_fin") SH_H_ERR 260 ++
           [ .cmpi64 (R "lx_bad1") .ugt (R "herr_fin") (R "c0")
           , .ori1 (R "lx_bad") (R "lx_bad0") (R "lx_bad1")
           , .selectI64 (R "out_rc") (R "lx_bad") (R "c1") (R "c0")
           ])
      ]
  }

/-- `@tlean_sh_index_module(%heap, %sbuf, %mod_idx, %tstart, %tend) -> i64` -/
def lowerShIndexModule : MLIRFunc :=
  let hDef := shHashBytes [100, 101, 102]
  let hPriv := shHashBytes [112, 114, 105, 118, 97, 116, 101]
  let hProt := shHashBytes [112, 114, 111, 116, 101, 99, 116, 101, 100]
  let hAbbr := shHashBytes [97, 98, 98, 114, 101, 118]
  let hInd := shHashBytes [105, 110, 100, 117, 99, 116, 105, 118, 101]
  let hStr := shHashBytes [115, 116, 114, 117, 99, 116, 117, 114, 101]
  let hDer := shHashBytes [100, 101, 114, 105, 118, 105, 110, 103]
  let hWhere := shHashBytes [119, 104, 101, 114, 101]
  let hNs := shHashBytes [110, 97, 109, 101, 115, 112, 97, 99, 101]
  let hEnd := shHashBytes [101, 110, 100]
  { name := "tlean_sh_index_module"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "mod_idx", .i64), (R "tstart", .i64), (R "tend", .i64)]
    retTy := .i64
    ops := []
    retVal := R "c0"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "neg1") 18446744073709551615
          , .constI64 (R "tk_id") SH_TK_IDENT
          , .constI64 (R "tk_dot") SH_TK_DOT
          , .constI64 (R "tk_pipe") SH_TK_PIPE
          , .constI64 (R "tk_col") SH_TK_COLON
          , .constI64 (R "tk_asg") SH_TK_ASSIGN
          , .constI64 (R "def_cap") SH_DEF_CAP
          , .constI64 (R "ctor_cap") SH_CTOR_CAP
          , .constI64 (R "struct_cap") SH_STRUCT_CAP
          , .constI64 (R "sf_cap") SH_SFIELD_CAP
          , .constI64 (R "h_def") hDef
          , .constI64 (R "h_priv") hPriv
          , .constI64 (R "h_prot") hProt
          , .constI64 (R "h_abbr") hAbbr
          , .constI64 (R "h_ind") hInd
          , .constI64 (R "h_str") hStr
          , .constI64 (R "h_der") hDer
          , .constI64 (R "h_where") hWhere
          , .constI64 (R "h_ns") hNs
          , .constI64 (R "h_end") hEnd
          ]
      -- Loop over tokens: (ti, cur_def, cur_ind_hash, cur_struct_idx, cur_ns_hash)
      , .whileStmts "ix" [R "tstart", R "neg1", R "c0", R "neg1", R "c0"]
          [R "ti", R "cdef", R "cind", R "cstr", R "cns"]
          [ .cmpi64 (R "go") .ult (R "ti") (R "tend") ]
          (R "go")
          [R "bti", R "bcdef", R "bcind", R "bcstr", R "bcns"]
          [ .ops
              (shLoadArr (R "tk") SH_TOK_KIND (R "bti") 10 ++
               shLoadArr (R "tcol") SH_TOK_COL (R "bti") 20 ++
               [ .cmpi64 (R "is_id") .eq (R "tk") (R "tk_id")
               , .cmpi64 (R "col0") .eq (R "tcol") (R "c0")
               , .andi1 (R "col0_id") (R "is_id") (R "col0")
               , .addi64 (R "bti1") (R "bti") (R "c1")
               , .addi64 (R "bti2") (R "bti") (R "c2")
               , .cmpi64 (R "has1") .ult (R "bti1") (R "tend")
               ])
          , .ifI64 (R "th") (R "is_id")
              [ .ops [ .callI64 (R "thv") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "bti"] ] ]
              (R "thv")
              []
              (R "c0")
          -- Close open cur_def on col==0 identifier
          , .ops
              [ .cmpi64 (R "has_cdef") .eq (R "bcdef") (R "neg1")
              , .selectI64 (R "hc64") (R "has_cdef") (R "c0") (R "c1")
              , .cmpi64 (R "hc") .eq (R "hc64") (R "c1")
              , .andi1 (R "close_def") (R "col0_id") (R "hc")
              ]
          , .ifI64 (R "ncdef_0") (R "close_def")
              [ .ops (shStoreArr SH_DEF_TEND (R "bcdef") (R "bti") 30) ]
              (R "neg1")
              []
              (R "bcdef")
          -- Check if col0_id closes ind/struct mode
          , .ops
              [ .cmpi64 (R "is_def") .eq (R "th") (R "h_def")
              , .cmpi64 (R "is_priv") .eq (R "th") (R "h_priv")
              , .cmpi64 (R "is_prot") .eq (R "th") (R "h_prot")
              , .cmpi64 (R "is_abbr") .eq (R "th") (R "h_abbr")
              , .cmpi64 (R "is_ind") .eq (R "th") (R "h_ind")
              , .cmpi64 (R "is_str") .eq (R "th") (R "h_str")
              , .ori1 (R "is_pp") (R "is_priv") (R "is_prot")
              , .ori1 (R "is_da") (R "is_def") (R "is_abbr")
              ]
          -- Peek next token if col0_id && is_pp
          , .ifI64 (R "nt_id_hash") (R "has1")
              [ .ops
                  (shLoadArr (R "ntk") SH_TOK_KIND (R "bti1") 40 ++
                   [ .cmpi64 (R "nt_is_id") .eq (R "ntk") (R "tk_id") ])
              , .ifI64 (R "nth") (R "nt_is_id")
                  [ .ops [ .callI64 (R "nthv") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "bti1"] ] ]
                  (R "nthv")
                  []
                  (R "c0")
              ]
              (R "nth")
              []
              (R "c0")
          , .ops
              [ .cmpi64 (R "nt_def") .eq (R "nt_id_hash") (R "h_def")
              , .cmpi64 (R "nt_abbr") .eq (R "nt_id_hash") (R "h_abbr")
              , .cmpi64 (R "nt_ind") .eq (R "nt_id_hash") (R "h_ind")
              , .cmpi64 (R "nt_str") .eq (R "nt_id_hash") (R "h_str")
              , .ori1 (R "nt_da") (R "nt_def") (R "nt_abbr")
              , .andi1 (R "pp_da") (R "is_pp") (R "nt_da")
              , .andi1 (R "pp_ind") (R "is_pp") (R "nt_ind")
              , .andi1 (R "pp_str") (R "is_pp") (R "nt_str")
              , .ori1 (R "raw_da") (R "is_da") (R "pp_da")
              , .ori1 (R "raw_ind") (R "is_ind") (R "pp_ind")
              , .ori1 (R "raw_str") (R "is_str") (R "pp_str")
              , .andi1 (R "start_def") (R "col0_id") (R "raw_da")
              , .andi1 (R "start_ind") (R "col0_id") (R "raw_ind")
              , .andi1 (R "start_str") (R "col0_id") (R "raw_str")
              , .selectI64 (R "name_ti") (R "is_pp") (R "bti2") (R "bti1")
              , .cmpi64 (R "has_name") .ult (R "name_ti") (R "tend")
              ]
          -- Register def
          , .ops [ .andi1 (R "reg_def") (R "start_def") (R "has_name") ]
          , .ifI64 (R "ncdef") (R "reg_def")
              [ .ops
                  ([ .callI64 (R "dh") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "name_ti"] ] ++
                   shLoadH (R "dcnt") SH_H_DEF_CNT 50 ++
                   [ .cmpi64 (R "dok") .ult (R "dcnt") (R "def_cap")
                   , .selectI64 (R "priv64") (R "is_priv") (R "c1") (R "c0")
                   ])
              , .ifI64 (R "new_cdef") (R "dok")
                  [ .ops
                      ([ .cmpi64 (R "has_cns") .ugt (R "bcns") (R "c0")
                       , .constI64 (R "c131d") 131
                       , .constI64 (R "c46d") 46
                       , .mulI64 (R "dqh0") (R "bcns") (R "c131d")
                       , .addi64 (R "dqh1") (R "dqh0") (R "c46d")
                       ] ++
                       shLoadArr (R "doff") SH_TOK_OFF (R "name_ti") 54 ++
                       shLoadArr (R "dlen") SH_TOK_LEN (R "name_ti") 57 ++
                       [ .callI64 (R "dqh_ns") "tlean_sh_hash_slice_from" [R "sbuf", R "doff", R "dlen", R "dqh1"]
                       , .selectI64 (R "dqh") (R "has_cns") (R "dqh_ns") (R "dh")
                       ] ++
                       shStoreArr SH_DEF_HASH (R "dcnt") (R "dh") 60 ++
                       shStoreArr SH_DEF_QHASH (R "dcnt") (R "dqh") 70 ++
                       shStoreArr SH_DEF_MOD (R "dcnt") (R "mod_idx") 80 ++
                       shStoreArr SH_DEF_PRIV (R "dcnt") (R "priv64") 90 ++
                       shStoreArr SH_DEF_TSTART (R "dcnt") (R "name_ti") 100 ++
                       shStoreArr SH_DEF_TEND (R "dcnt") (R "tend") 110 ++
                       shStoreArr SH_DEF_CACHE (R "dcnt") (R "c0") 120 ++
                       shStoreArr SH_DEF_AST (R "dcnt") (R "c0") 130 ++
                       [ .addi64 (R "dcnt1") (R "dcnt") (R "c1") ] ++
                       shStoreH SH_H_DEF_CNT (R "dcnt1") 140)
                  ]
                  (R "dcnt")
                  []
                  (R "neg1")
              ]
              (R "new_cdef")
              []
              (R "ncdef_0")
          -- Register inductive start
          , .ops
              [ .andi1 (R "reg_ind") (R "start_ind") (R "has_name")
              , .selectI64 (R "ind_rst") (R "col0_id") (R "c0") (R "bcind")
              ]
          , .ifI64 (R "ncind") (R "reg_ind")
              [ .ops [ .callI64 (R "ih") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "name_ti"] ] ]
              (R "ih")
              []
              (R "ind_rst")
          -- Register constructor arm (`| <CtorName>`) while ncind != 0
          , .ops
              [ .cmpi64 (R "in_ind") .ugt (R "ncind") (R "c0")
              , .cmpi64 (R "is_pipe") .eq (R "tk") (R "tk_pipe")
              , .andi1 (R "p_cand0") (R "in_ind") (R "is_pipe")
              , .andi1 (R "p_cand") (R "p_cand0") (R "has1")
              ]
          , .ifI64 (R "ctor_rc") (R "p_cand")
              [ .ops
                  (shLoadArr (R "ck") SH_TOK_KIND (R "bti1") 150 ++
                   [ .cmpi64 (R "ck_id") .eq (R "ck") (R "tk_id") ])
              , .ifI64 (R "ct_done") (R "ck_id")
                  [ .ops
                      ([ .callI64 (R "ch") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "bti1"] ] ++
                       shLoadH (R "ctcnt") SH_H_CTOR_CNT 160 ++
                       [ .cmpi64 (R "ct_ok") .ult (R "ctcnt") (R "ctor_cap") ])
                  , .ifI64 (R "ct_ap") (R "ct_ok")
                      [ .whileStmts "ca" [R "bti2", R "c0", R "c0", R "c0", R "c1"]
                          [R "cai", R "ca_ar", R "ca_pd", R "ca_ib", R "ca_go"]
                          [ .cmpi64 (R "ca_lt") .ult (R "cai") (R "tend")
                          , .cmpi64 (R "ca_g1") .eq (R "ca_go") (R "c1")
                          , .andi1 (R "ca_run") (R "ca_lt") (R "ca_g1")
                          ]
                          (R "ca_run")
                          [R "bcai", R "bca_ar", R "bca_pd", R "bca_ib", R "bcago"]
                          [ .ops
                              (shLoadArr (R "cak") SH_TOK_KIND (R "bcai") 1610 ++
                               shLoadArr (R "cacol") SH_TOK_COL (R "bcai") 1620 ++
                               [ .constI64 (R "tk_lp") SH_TK_LPAREN
                               , .constI64 (R "tk_rp") SH_TK_RPAREN
                               , .constI64 (R "tk_ar") SH_TK_ARROW
                               , .cmpi64 (R "ca_col0") .eq (R "cacol") (R "c0")
                               , .cmpi64 (R "ca_pipe") .eq (R "cak") (R "tk_pipe")
                               , .cmpi64 (R "ca_le_col") .ult (R "cacol") (R "tcol")
                               , .cmpi64 (R "ca_eq_col") .eq (R "cacol") (R "tcol")
                               , .ori1 (R "ca_leq_col") (R "ca_le_col") (R "ca_eq_col")
                               , .andi1 (R "ca_stop_p") (R "ca_pipe") (R "ca_leq_col")
                               , .ori1 (R "ca_stop") (R "ca_col0") (R "ca_stop_p")
                               , .cmpi64 (R "ca_lp") .eq (R "cak") (R "tk_lp")
                               , .cmpi64 (R "ca_rp") .eq (R "cak") (R "tk_rp")
                               , .cmpi64 (R "ca_col") .eq (R "cak") (R "tk_col")
                               , .cmpi64 (R "ca_id") .eq (R "cak") (R "tk_id")
                               , .cmpi64 (R "ca_arw") .eq (R "cak") (R "tk_ar")
                               , .cmpi64 (R "pd0") .eq (R "bca_pd") (R "c0")
                               , .cmpi64 (R "pd1") .eq (R "bca_pd") (R "c1")
                               , .cmpi64 (R "ib1") .eq (R "bca_ib") (R "c1")
                               , .andi1 (R "open_b") (R "ca_lp") (R "pd0")
                               , .andi1 (R "close_b") (R "ca_rp") (R "pd1")
                               , .andi1 (R "col_b") (R "ca_col") (R "pd1")
                               , .andi1 (R "id_pd1") (R "ca_id") (R "pd1")
                               , .andi1 (R "inc_id") (R "id_pd1") (R "ib1")
                               , .andi1 (R "inc_arw") (R "ca_arw") (R "pd0")
                               , .ori1 (R "inc_ar") (R "inc_id") (R "inc_arw")
                               , .addi64 (R "ar1") (R "bca_ar") (R "c1")
                               , .selectI64 (R "nar_a") (R "inc_ar") (R "ar1") (R "bca_ar")
                               , .selectI64 (R "nar") (R "ca_stop") (R "bca_ar") (R "nar_a")
                               , .addi64 (R "pd_inc") (R "bca_pd") (R "c1")
                               , .subi64 (R "pd_dec") (R "bca_pd") (R "c1")
                               , .cmpi64 (R "pd_gt0") .ugt (R "bca_pd") (R "c0")
                               , .andi1 (R "do_dec") (R "ca_rp") (R "pd_gt0")
                               , .selectI64 (R "npd0") (R "do_dec") (R "pd_dec") (R "bca_pd")
                               , .selectI64 (R "npd") (R "ca_lp") (R "pd_inc") (R "npd0")
                               , .selectI64 (R "nib0") (R "close_b") (R "c0") (R "bca_ib")
                               , .selectI64 (R "nib1") (R "col_b") (R "c0") (R "nib0")
                               , .selectI64 (R "nib") (R "open_b") (R "c1") (R "nib1")
                               , .addi64 (R "ncai") (R "bcai") (R "c1")
                               , .selectI64 (R "ngo") (R "ca_stop") (R "c0") (R "c1")
                               ])
                          ]
                          [R "ncai", R "nar", R "npd", R "nib", R "ngo"]
                      , .ops
                          ([ .addi64 (R "tag") (R "ctcnt") (R "c1")
                           , .constI64 (R "c131q") 131
                           , .constI64 (R "c46q") 46
                           , .mulI64 (R "qh0") (R "ncind") (R "c131q")
                           , .addi64 (R "qh1") (R "qh0") (R "c46q")
                           ] ++
                           shLoadArr (R "coff") SH_TOK_OFF (R "bti1") 1630 ++
                           shLoadArr (R "clen") SH_TOK_LEN (R "bti1") 1640 ++
                           [ .callI64 (R "cqh") "tlean_sh_hash_slice_from" [R "sbuf", R "coff", R "clen", R "qh1"] ] ++
                           shStoreArr SH_CTOR_HASH (R "ctcnt") (R "ch") 170 ++
                           shStoreArr SH_CTOR_QHASH (R "ctcnt") (R "cqh") 180 ++
                           shStoreArr SH_CTOR_ARITY (R "ctcnt") (.proj "ca" 1) 190 ++
                           shStoreArr SH_CTOR_TAG (R "ctcnt") (R "tag") 200 ++
                           shStoreH SH_H_CTOR_CNT (R "tag") 210)
                      ]
                      (R "c0")
                      []
                      (R "c0")
                  ]
                  (R "ct_ap")
                  []
                  (R "c0")
              ]
              (R "ct_done")
              []
              (R "c0")
          -- Register structure start (`structure <Name> where`)
          , .ops
              [ .andi1 (R "reg_str") (R "start_str") (R "has_name")
              , .selectI64 (R "str_rst") (R "col0_id") (R "neg1") (R "bcstr")
              ]
          , .ifI64 (R "ncstr") (R "reg_str")
              [ .ops
                  ([ .callI64 (R "sh") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "name_ti"] ] ++
                   shLoadH (R "scnt") SH_H_STRUCT_CNT 220 ++
                   shLoadH (R "sfcnt") SH_H_SFIELD_CNT 225 ++
                   [ .cmpi64 (R "sok") .ult (R "scnt") (R "struct_cap") ])
              , .ifI64 (R "new_cstr") (R "sok")
                  [ .ops
                      (shStoreArr SH_STRUCT_HASH (R "scnt") (R "sh") 230 ++
                       shStoreArr SH_STRUCT_FSTART (R "scnt") (R "sfcnt") 235 ++
                       shStoreArr SH_STRUCT_FCOUNT (R "scnt") (R "c0") 240 ++
                       [ .addi64 (R "scnt1") (R "scnt") (R "c1") ] ++
                       shStoreH SH_H_STRUCT_CNT (R "scnt1") 245)
                  ]
                  (R "scnt")
                  []
                  (R "neg1")
              ]
              (R "new_cstr")
              []
              (R "str_rst")
          -- Register structure field (`col == 2`, IDENT followed by COLON) while ncstr != -1
          , .ops
              [ .cmpi64 (R "no_str") .eq (R "ncstr") (R "neg1")
              , .selectI64 (R "in_str64") (R "no_str") (R "c0") (R "c1")
              , .cmpi64 (R "in_str") .eq (R "in_str64") (R "c1")
              , .cmpi64 (R "col2") .eq (R "tcol") (R "c2")
              , .andi1 (R "f_c0") (R "in_str") (R "is_id")
              , .andi1 (R "f_c1") (R "f_c0") (R "col2")
              , .andi1 (R "f_cand") (R "f_c1") (R "has1")
              ]
          , .ifI64 (R "sf_rc") (R "f_cand")
              [ .ops
                  (shLoadArr (R "fk1") SH_TOK_KIND (R "bti1") 250 ++
                   [ .cmpi64 (R "fk_col") .eq (R "fk1") (R "tk_col") ])
              , .ifI64 (R "sf_done") (R "fk_col")
                  [ .ops
                      ([ .callI64 (R "fh") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "bti"] ] ++
                       shLoadH (R "sfcnt2") SH_H_SFIELD_CNT 260 ++
                       [ .cmpi64 (R "sfok") .ult (R "sfcnt2") (R "sf_cap") ])
                  , .ifI64 (R "sf_ap") (R "sfok")
                      -- Scan forward until next col <= 2 token (or tend) to find optional `:= <default>`
                      [ .whileStmts "df" [R "bti2", R "c0", R "c0", R "c1"]
                          [R "di", R "dts", R "dte", R "dgo"]
                          [ .cmpi64 (R "dlt") .ult (R "di") (R "tend")
                          , .cmpi64 (R "dg1") .eq (R "dgo") (R "c1")
                          , .andi1 (R "dfgo") (R "dlt") (R "dg1")
                          ]
                          (R "dfgo")
                          [R "bdi", R "bdts", R "bdte", R "bdgo"]
                          [ .ops
                              (shLoadArr (R "dk") SH_TOK_KIND (R "bdi") 270 ++
                               shLoadArr (R "dcol") SH_TOK_COL (R "bdi") 275 ++
                               [ .constI64 (R "c3d") 3
                               , .cmpi64 (R "end_fld") .ult (R "dcol") (R "c3d")
                               , .cmpi64 (R "is_asg") .eq (R "dk") (R "tk_asg")
                               , .cmpi64 (R "no_dts") .eq (R "bdts") (R "c0")
                               , .andi1 (R "set_dts") (R "is_asg") (R "no_dts")
                               , .addi64 (R "bdi1") (R "bdi") (R "c1")
                               , .selectI64 (R "ndts") (R "set_dts") (R "bdi1") (R "bdts")
                               , .selectI64 (R "ndte") (R "end_fld") (R "bdi") (R "bdte")
                               , .selectI64 (R "ndgo") (R "end_fld") (R "c0") (R "c1")
                               ])
                          ]
                          [R "bdi1", R "ndts", R "ndte", R "ndgo"]
                      , .ops
                          ([ .addi64 (R "fin_dte") (.proj "df" 2) (R "c0")
                           , .cmpi64 (R "has_dts") .ugt (.proj "df" 1) (R "c0")
                           , .cmpi64 (R "dte0") .eq (R "fin_dte") (R "c0")
                           , .andi1 (R "fix_dte") (R "has_dts") (R "dte0")
                           , .selectI64 (R "dte_ok") (R "fix_dte") (R "tend") (R "fin_dte")
                           ] ++
                           shStoreArr SH_SFIELD_HASH (R "sfcnt2") (R "fh") 280 ++
                           shStoreArr SH_SFIELD_DEF_TS (R "sfcnt2") (.proj "df" 1) 285 ++
                           shStoreArr SH_SFIELD_DEF_TE (R "sfcnt2") (R "dte_ok") 290 ++
                           [ .addi64 (R "sfcnt3") (R "sfcnt2") (R "c1") ] ++
                           shStoreH SH_H_SFIELD_CNT (R "sfcnt3") 295 ++
                           shLoadArr (R "cur_fc") SH_STRUCT_FCOUNT (R "ncstr") 300 ++
                           [ .addi64 (R "cur_fc1") (R "cur_fc") (R "c1") ] ++
                           shStoreArr SH_STRUCT_FCOUNT (R "ncstr") (R "cur_fc1") 305)
                      ]
                      (R "c0")
                      []
                      (R "c0")
                  ]
                  (R "sf_ap")
                  []
                  (R "c0")
              ]
              (R "sf_done")
              []
              (R "c0")
          -- Update cur_ns_hash (`namespace <Name>` -> hash(Name), `end` -> 0)
          , .ops
              [ .cmpi64 (R "is_ns") .eq (R "th") (R "h_ns")
              , .cmpi64 (R "is_end") .eq (R "th") (R "h_end")
              , .andi1 (R "col0_ns") (R "col0_id") (R "is_ns")
              , .andi1 (R "set_ns") (R "col0_ns") (R "has1")
              , .andi1 (R "col0_end") (R "col0_id") (R "is_end")
              , .selectI64 (R "ns_rst") (R "col0_end") (R "c0") (R "bcns")
              ]
          , .ifI64 (R "ncns") (R "set_ns")
              [ .ops [ .callI64 (R "ns_h") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "bti1"] ] ]
              (R "ns_h")
              []
              (R "ns_rst")
          -- Advance
          , .ops [ .addi64 (R "nti") (R "bti") (R "c1") ]
          ]
          [R "nti", R "ncdef", R "ncind", R "ncstr", R "ncns"]
      ]
  }

/-- `@tlean_sh_load_module(%heap, %sbuf, %base_dir, %mod_off, %mod_len, %audit_mode) -> i64` (`0` ok, `1` audit/cycle/lex error, `2` I/O error) -/
def lowerShLoadModule : MLIRFunc :=
  let hImport := shHashBytes [105, 109, 112, 111, 114, 116]
  { name := "tlean_sh_load_module"
    params := [(R "heap", .ptr), (R "sbuf", .ptr), (R "base_dir", .ptr), (R "mod_off", .i64), (R "mod_len", .i64), (R "audit_mode", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c5") 5
          , .constI64 (R "c8") 8
          , .constI64 (R "c9") 9
          , .constI64 (R "c10") 10
          , .constI64 (R "c46") 46
          , .constI64 (R "c47") 47
          , .constI64 (R "c97") 97
          , .constI64 (R "c101") 101
          , .constI64 (R "c108") 108
          , .constI64 (R "c110") 110
          , .constI64 (R "c67") 67  -- C
          , .constI64 (R "c70") 70  -- F
          , .constI64 (R "c75") 75  -- K
          , .constI64 (R "tk_id") SH_TK_IDENT
          , .constI64 (R "tk_dot") SH_TK_DOT
          , .constI64 (R "h_import") hImport
          , .constI64 (R "mod_cap") SH_MOD_CAP
          , .constI64 (R "neg1") 18446744073709551615
          , .callI64 (R "mhash") "tlean_sh_hash_slice" [R "sbuf", R "mod_off", R "mod_len"]
          ]
      , .ops (shLoadH (R "mcnt") SH_H_MOD_CNT 10)
      -- Search existing modules for cycle (state=1) or already loaded (state=2)
      , .whileStmts "fnd" [R "c0", R "neg1", R "c0"]
          [R "fi", R "fidx", R "fstate"]
          [ .cmpi64 (R "flt") .ult (R "fi") (R "mcnt")
          , .cmpi64 (R "fnone") .eq (R "fidx") (R "neg1")
          , .andi1 (R "fgo") (R "flt") (R "fnone")
          ]
          (R "fgo")
          [R "bfi", R "bfidx", R "bfstate"]
          [ .ops
              (shLoadArr (R "mh") SH_MOD_NAME_HASH (R "bfi") 20 ++
               shLoadArr (R "ms") SH_MOD_STATE (R "bfi") 30 ++
               [ .cmpi64 (R "hit") .eq (R "mh") (R "mhash")
               , .selectI64 (R "nfidx") (R "hit") (R "bfi") (R "neg1")
               , .selectI64 (R "nfst") (R "hit") (R "ms") (R "c0")
               , .addi64 (R "nfi") (R "bfi") (R "c1")
               ])
          ]
          [R "nfi", R "nfidx", R "nfst"]
      , .ops
          [ .cmpi64 (R "is_vis") .eq (.proj "fnd" 2) (R "c1")
          , .cmpi64 (R "is_done") .eq (.proj "fnd" 2) (R "c2")
          ]
      , .ifI64 (R "out_rc") (R "is_vis")
          []
          (R "c1")
          [ .ifI64 (R "done_rc") (R "is_done")
              []
              (R "c0")
              -- New module: check capacity
              [ .ops [ .cmpi64 (R "m_full") .ult (R "mcnt") (R "mod_cap") ]
              , .ifI64 (R "new_rc") (R "m_full")
                  [ .ops
                      ([ .addi64 (R "mcnt1") (R "mcnt") (R "c1") ] ++
                       shStoreH SH_H_MOD_CNT (R "mcnt1") 40 ++
                       shStoreArr SH_MOD_NAME_OFF (R "mcnt") (R "mod_off") 50 ++
                       shStoreArr SH_MOD_NAME_LEN (R "mcnt") (R "mod_len") 60 ++
                       shStoreArr SH_MOD_NAME_HASH (R "mcnt") (R "mhash") 70 ++
                       shStoreArr SH_MOD_STATE (R "mcnt") (R "c1") 80 ++
                       shLoadH (R "path_off") SH_H_SBUF_LEN 90)
                  -- Copy base_dir into sbuf
                  , .whileStmts "cbd" [R "c0", R "path_off", R "c0"]
                      [R "bi", R "dp", R "bdone"]
                      [ .cmpi64 (R "bd0") .eq (R "bdone") (R "c0") ]
                      (R "bd0")
                      [R "bbi", R "bdp", R "bbdone"]
                      [ .ops
                          (shLoadByte (R "ch") (R "base_dir") (R "bbi") 100 ++
                           [ .cmpi64 (R "ch0") .eq (R "ch") (R "c0")
                           , .addi64 (R "bbi1") (R "bbi") (R "c1")
                           , .addi64 (R "bdp1") (R "bdp") (R "c1")
                           ])
                      , .ifI64 (R "ndp") (R "ch0")
                          []
                          (R "bdp")
                          [ .ops (shStoreByte (R "ch") (R "sbuf") (R "bdp") 110) ]
                          (R "bdp1")
                      , .ops [ .selectI64 (R "nbdone") (R "ch0") (R "c1") (R "c0") ]
                      ]
                      [R "bbi1", R "ndp", R "nbdone"]
                  -- Ensure '/' separator
                  , .ops
                      [ .addi64 (R "p_end0") (.proj "cbd" 1) (R "c0")
                      , .cmpi64 (R "has_bd") .ugt (R "p_end0") (R "path_off")
                      ]
                  , .ifI64 (R "p_after_sl") (R "has_bd")
                      [ .ops
                          ([ .subi64 (R "prev_p") (R "p_end0") (R "c1") ] ++
                           shLoadByte (R "last_b") (R "sbuf") (R "prev_p") 120 ++
                           [ .cmpi64 (R "has_sl") .eq (R "last_b") (R "c47") ])
                      , .ifI64 (R "pas") (R "has_sl")
                          []
                          (R "p_end0")
                          [ .ops
                              (shStoreByte (R "c47") (R "sbuf") (R "p_end0") 130 ++
                               [ .addi64 (R "p_end1") (R "p_end0") (R "c1") ])
                          ]
                          (R "p_end1")
                      ]
                      (R "pas")
                      []
                      (R "p_end0")
                  -- Copy mod_name replacing '.' (46) with '/' (47)
                  , .whileStmts "cmn" [R "c0", R "p_after_sl"]
                      [R "mi", R "mp"]
                      [ .cmpi64 (R "mlt") .ult (R "mi") (R "mod_len") ]
                      (R "mlt")
                      [R "bmi", R "bmp"]
                      [ .ops
                          ([ .addi64 (R "spos") (R "mod_off") (R "bmi") ] ++
                           shLoadByte (R "mb") (R "sbuf") (R "spos") 140 ++
                           [ .cmpi64 (R "is_dt") .eq (R "mb") (R "c46")
                           , .selectI64 (R "out_mb") (R "is_dt") (R "c47") (R "mb")
                           ] ++
                           shStoreByte (R "out_mb") (R "sbuf") (R "bmp") 150 ++
                           [ .addi64 (R "nbmi") (R "bmi") (R "c1")
                           , .addi64 (R "nbmp") (R "bmp") (R "c1")
                           ])
                      ]
                      [R "nbmi", R "nbmp"]
                  -- Append ".lean\0"
                  , .ops
                      ([ .addi64 (R "e0") (.proj "cmn" 1) (R "c0")
                       , .addi64 (R "e1") (R "e0") (R "c1")
                       , .addi64 (R "e2") (R "e0") (R "c2")
                       , .constI64 (R "c3p") 3
                       , .constI64 (R "c4p") 4
                       , .addi64 (R "e3") (R "e0") (R "c3p")
                       , .addi64 (R "e4") (R "e0") (R "c4p")
                       , .addi64 (R "e5") (R "e0") (R "c5")
                       , .addi64 (R "e6") (R "e5") (R "c1")
                       ] ++
                       shStoreByte (R "c46") (R "sbuf") (R "e0") 160 ++
                       shStoreByte (R "c108") (R "sbuf") (R "e1") 164 ++
                       shStoreByte (R "c101") (R "sbuf") (R "e2") 168 ++
                       shStoreByte (R "c97") (R "sbuf") (R "e3") 172 ++
                       shStoreByte (R "c110") (R "sbuf") (R "e4") 176 ++
                       shStoreByte (R "c0") (R "sbuf") (R "e5") 180 ++
                       shStoreH SH_H_SBUF_LEN (R "e6") 184 ++
                       [ .gepI8 (R "path_ptr") (R "sbuf") (R "path_off")
                       , .callI64 (R "rd_rc") "tlean_sh_read_file" [R "heap", R "sbuf", R "path_ptr"]
                       , .cmpi64 (R "rd_ok") .eq (R "rd_rc") (R "c0")
                       ])
                  , .ifI64 (R "load_rc") (R "rd_ok")
                      [ .ops
                          (shLoadH (R "src_off") SH_H_READ_OFF 190 ++
                           shLoadH (R "src_len") SH_H_READ_LEN 200 ++
                           shStoreArr SH_MOD_SRC_OFF (R "mcnt") (R "src_off") 210 ++
                           shStoreArr SH_MOD_SRC_LEN (R "mcnt") (R "src_len") 220 ++
                           -- strict = 1 if mod_name starts with "Titanium.Kernel.", "Titanium.Frontend.", or "Titanium.Codegen."
                           [ .cmpi64 (R "has_ns") .ugt (R "mod_len") (R "c9") ])
                      , .ifI64 (R "is_strict") (R "has_ns")
                          [ .ops
                              ([ .addi64 (R "p9") (R "mod_off") (R "c9") ] ++
                               shLoadByte (R "c9b") (R "sbuf") (R "p9") 230 ++
                               [ .cmpi64 (R "s_K") .eq (R "c9b") (R "c75")
                               , .cmpi64 (R "s_F") .eq (R "c9b") (R "c70")
                               , .cmpi64 (R "s_C") .eq (R "c9b") (R "c67")
                               , .ori1 (R "s_KF") (R "s_K") (R "s_F")
                               , .ori1 (R "s_KFC") (R "s_KF") (R "s_C")
                               , .selectI64 (R "sv") (R "s_KFC") (R "c1") (R "c0")
                               ])
                          ]
                          (R "sv")
                          []
                          (R "c0")
                      , .ops
                          (shStoreArr SH_MOD_STRICT (R "mcnt") (R "is_strict") 240 ++
                           [ .cmpi64 (R "do_aud") .ugt (R "audit_mode") (R "c0") ])
                      , .ifI64 (R "aud_rc") (R "do_aud")
                          [ .ops [ .callI64 (R "av") "tlean_sh_audit_buf" [R "sbuf", R "src_off", R "src_len", R "is_strict"] ] ]
                          (R "av")
                          []
                          (R "c0")
                      , .ops [ .cmpi64 (R "aud_ok") .eq (R "aud_rc") (R "c0") ]
                      , .ifI64 (R "post_aud_rc") (R "aud_ok")
                          [ .ops
                              (shLoadH (R "tstart") SH_H_TOK_CNT 250 ++
                               [ .callI64 (R "lx_rc") "tlean_sh_lex_buf" [R "heap", R "sbuf", R "src_off", R "src_len"]
                               , .cmpi64 (R "lx_ok") .eq (R "lx_rc") (R "c0")
                               ])
                          , .ifI64 (R "post_lx_rc") (R "lx_ok")
                              [ .ops
                                  (shLoadH (R "tend") SH_H_TOK_CNT 260 ++
                                   shStoreArr SH_MOD_TOK_START (R "mcnt") (R "tstart") 270 ++
                                   shStoreArr SH_MOD_TOK_END (R "mcnt") (R "tend") 280)
                              -- Walk import statements and recursively load `Titanium.*` dependencies
                              , .whileStmts "imp" [R "tstart", R "c0"]
                                  [R "ti", R "ierr"]
                                  [ .cmpi64 (R "ilt") .ult (R "ti") (R "tend")
                                  , .cmpi64 (R "ie0") .eq (R "ierr") (R "c0")
                                  , .andi1 (R "igo") (R "ilt") (R "ie0")
                                  ]
                                  (R "igo")
                                  [R "bti", R "bierr"]
                                  [ .ops
                                      (shLoadArr (R "itk") SH_TOK_KIND (R "bti") 290 ++
                                       shLoadArr (R "icol") SH_TOK_COL (R "bti") 300 ++
                                       [ .cmpi64 (R "is_id") .eq (R "itk") (R "tk_id")
                                       , .cmpi64 (R "is_col0") .eq (R "icol") (R "c0")
                                       , .andi1 (R "cid") (R "is_id") (R "is_col0")
                                       , .addi64 (R "bti1") (R "bti") (R "c1")
                                       , .cmpi64 (R "ihas1") .ult (R "bti1") (R "tend")
                                       , .andi1 (R "cid1") (R "cid") (R "ihas1")
                                       ])
                                  , .ifI64 (R "ith") (R "cid1")
                                      [ .ops [ .callI64 (R "ithv") "tlean_sh_hash_tok" [R "heap", R "sbuf", R "bti"] ] ]
                                      (R "ithv")
                                      []
                                      (R "c0")
                                  , .ops [ .cmpi64 (R "is_imp") .eq (R "ith") (R "h_import") ]
                                  , .ifI64 (R "imp_step_err") (R "is_imp")
                                      [ .ops
                                          (shLoadH (R "imp_off") SH_H_SBUF_LEN 310 ++
                                           shLoadArr (R "fk") SH_TOK_KIND (R "bti1") 320 ++
                                           [ .cmpi64 (R "fk_id") .eq (R "fk") (R "tk_id") ])
                                      , .ifI64 (R "imp_res") (R "fk_id")
                                          [ .ops
                                              (shLoadArr (R "f_off") SH_TOK_OFF (R "bti1") 330 ++
                                               shLoadArr (R "f_len") SH_TOK_LEN (R "bti1") 340)
                                          -- Copy first segment into sbuf[imp_off..]
                                          , .whileStmts "seg0" [R "c0", R "imp_off"]
                                              [R "si", R "dp"]
                                              [ .cmpi64 (R "slt") .ult (R "si") (R "f_len") ]
                                              (R "slt")
                                              [R "bsi", R "bdp"]
                                              [ .ops
                                                  ([ .addi64 (R "sp") (R "f_off") (R "bsi") ] ++
                                                   shLoadByte (R "sb") (R "sbuf") (R "sp") 350 ++
                                                   shStoreByte (R "sb") (R "sbuf") (R "bdp") 354 ++
                                                   [ .addi64 (R "nsi") (R "bsi") (R "c1")
                                                   , .addi64 (R "ndp") (R "bdp") (R "c1")
                                                   ])
                                              ]
                                              [R "nsi", R "ndp"]
                                          -- Append (. IDENT)* segments
                                          , .whileStmts "dots" [R "bti1", (.proj "seg0" 1), R "c1"]
                                              [R "di", R "ddp", R "dgo"]
                                              [ .cmpi64 (R "dg1") .eq (R "dgo") (R "c1") ]
                                              (R "dg1")
                                              [R "bdi", R "bddp", R "bdgo"]
                                              [ .ops
                                                  [ .addi64 (R "di1") (R "bdi") (R "c1")
                                                  , .addi64 (R "di2") (R "bdi") (R "c2")
                                                  , .cmpi64 (R "has_dot2") .ult (R "di2") (R "tend")
                                                  ]
                                              , .ifI64 (R "is_dot_seg") (R "has_dot2")
                                                  [ .ops
                                                      (shLoadArr (R "dk1") SH_TOK_KIND (R "di1") 360 ++
                                                       shLoadArr (R "dk2") SH_TOK_KIND (R "di2") 370 ++
                                                       [ .cmpi64 (R "k1_d") .eq (R "dk1") (R "tk_dot")
                                                       , .cmpi64 (R "k2_i") .eq (R "dk2") (R "tk_id")
                                                       , .andi1 (R "ds_ok2") (R "k1_d") (R "k2_i")
                                                       , .selectI64 (R "dsv") (R "ds_ok2") (R "c1") (R "c0")
                                                       ])
                                                  ]
                                                  (R "dsv")
                                                  []
                                                  (R "c0")
                                              , .ops [ .cmpi64 (R "do_seg") .eq (R "is_dot_seg") (R "c1") ]
                                              , .ifI64 (R "nddp") (R "do_seg")
                                                  [ .ops
                                                      (shStoreByte (R "c46") (R "sbuf") (R "bddp") 380 ++
                                                       [ .addi64 (R "dp_after_dot") (R "bddp") (R "c1") ] ++
                                                       shLoadArr (R "s_off") SH_TOK_OFF (R "di2") 390 ++
                                                       shLoadArr (R "s_len") SH_TOK_LEN (R "di2") 400)
                                                  , .whileStmts "cpseg" [R "c0", R "dp_after_dot"]
                                                      [R "ci", R "cdp"]
                                                      [ .cmpi64 (R "clt") .ult (R "ci") (R "s_len") ]
                                                      (R "clt")
                                                      [R "bci", R "bcdp"]
                                                      [ .ops
                                                          ([ .addi64 (R "csp") (R "s_off") (R "bci") ] ++
                                                           shLoadByte (R "csb") (R "sbuf") (R "csp") 410 ++
                                                           shStoreByte (R "csb") (R "sbuf") (R "bcdp") 414 ++
                                                           [ .addi64 (R "nbci") (R "bci") (R "c1")
                                                           , .addi64 (R "nbcdp") (R "bcdp") (R "c1")
                                                           ])
                                                      ]
                                                      [R "nbci", R "nbcdp"]
                                                  ]
                                                  (.proj "cpseg" 1)
                                                  []
                                                  (R "bddp")
                                              , .ops
                                                  [ .selectI64 (R "ndi") (R "do_seg") (R "di2") (R "bdi")
                                                  , .selectI64 (R "ndgo") (R "do_seg") (R "c1") (R "c0")
                                                  ]
                                              ]
                                              [R "ndi", R "nddp", R "ndgo"]
                                          , .ops
                                              (shStoreH SH_H_SBUF_LEN (.proj "dots" 1) 420 ++
                                               [ .subi64 (R "imp_len") (.proj "dots" 1) (R "imp_off")
                                               -- Check if imp_name starts with "Titanium." (84, 105, 116, 97, 110, 105, 117, 109, 46)
                                               , .cmpi64 (R "has_t") .ugt (R "imp_len") (R "c8")
                                               ])
                                          , .ifI64 (R "is_tit") (R "has_t")
                                              [ .ops
                                                  ([ .constI64 (R "c84") 84
                                                   , .constI64 (R "c105") 105
                                                   , .constI64 (R "c116") 116
                                                   , .constI64 (R "c97p") 97
                                                   , .constI64 (R "c117") 117
                                                   , .constI64 (R "c109") 109
                                                   , .addi64 (R "p1") (R "imp_off") (R "c1")
                                                   , .addi64 (R "p2") (R "imp_off") (R "c2")
                                                   , .constI64 (R "c3o") 3
                                                   , .constI64 (R "c4o") 4
                                                   , .constI64 (R "c6o") 6
                                                   , .constI64 (R "c7o") 7
                                                   , .addi64 (R "p3") (R "imp_off") (R "c3o")
                                                   , .addi64 (R "p4") (R "imp_off") (R "c4o")
                                                   , .addi64 (R "p5") (R "imp_off") (R "c5")
                                                   , .addi64 (R "p6") (R "imp_off") (R "c6o")
                                                   , .addi64 (R "p7") (R "imp_off") (R "c7o")
                                                   , .addi64 (R "p8") (R "imp_off") (R "c8")
                                                   ] ++
                                                   shLoadByte (R "tb0") (R "sbuf") (R "imp_off") 430 ++
                                                   shLoadByte (R "tb1") (R "sbuf") (R "p1") 434 ++
                                                   shLoadByte (R "tb8") (R "sbuf") (R "p8") 438 ++
                                                   [ .cmpi64 (R "t0") .eq (R "tb0") (R "c84")
                                                   , .cmpi64 (R "t1") .eq (R "tb1") (R "c105")
                                                   , .cmpi64 (R "t8") .eq (R "tb8") (R "c46")
                                                   , .andi1 (R "t01") (R "t0") (R "t1")
                                                   , .andi1 (R "t018") (R "t01") (R "t8")
                                                   , .selectI64 (R "tv") (R "t018") (R "c1") (R "c0")
                                                   ])
                                              ]
                                              (R "tv")
                                              []
                                              (R "c0")
                                          , .ops [ .cmpi64 (R "do_load_imp") .eq (R "is_tit") (R "c1") ]
                                          , .ifI64 (R "rec_rc") (R "do_load_imp")
                                              [ .ops [ .callI64 (R "rrc") "tlean_sh_load_module" [R "heap", R "sbuf", R "base_dir", R "imp_off", R "imp_len", R "audit_mode"] ] ]
                                              (R "rrc")
                                              []
                                              (R "c0")
                                          ]
                                          (R "rec_rc")
                                          []
                                          (R "c0")
                                      ]
                                      (R "imp_res")
                                      []
                                      (R "c0")
                                  , .ops [ .addi64 (R "nbti") (R "bti") (R "c1") ]
                                  ]
                                  [R "nbti", R "imp_step_err"]
                              , .ops [ .cmpi64 (R "imp_ok") .eq (.proj "imp" 1) (R "c0") ]
                              , .ifI64 (R "post_imp_rc") (R "imp_ok")
                                  [ .ops
                                      ([ .callI64 (R "ix_rc") "tlean_sh_index_module" [R "heap", R "sbuf", R "mcnt", R "tstart", R "tend"] ] ++
                                       shStoreArr SH_MOD_STATE (R "mcnt") (R "c2") 450)
                                  ]
                                  (R "c0")
                                  []
                                  (.proj "imp" 1)
                              ]
                              (R "post_imp_rc")
                              []
                              (R "c1")
                          ]
                          (R "post_lx_rc")
                          []
                          (R "c1")
                      ]
                      (R "post_aud_rc")
                      []
                      (R "rd_rc")
                  ]
                  (R "load_rc")
                  []
                  (R "c2")
              ]
              (R "new_rc")
          ]
          (R "done_rc")
      ]
  }

/-- `@tlean_audit_project(%specs_dir) -> i64` (`0` clean, `1` audit/cycle/lex error, `2` I/O error) -/
def lowerAuditProject : MLIRFunc :=
  { name := "tlean_audit_project"
    params := [(R "specs_dir", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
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
          , .constI64 (R "c16") 16
          , .constI64 (R "hwords") SH_HEAP_WORDS
          , .constI64 (R "sbytes") SH_SBUF_BYTES
          , .callExtern (R "heap") "calloc" [R "hwords", R "c8"] [.i64, .i64] .ptr
          , .callExtern (R "sbuf") "calloc" [R "sbytes", R "c1"] [.i64, .i64] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "h_null") (R "heap") (R "np")
          , .ptrEq (R "s_null") (R "sbuf") (R "np")
          , .ori1 (R "any_null") (R "h_null") (R "s_null")
          ]
      , .ifI64 (R "out_rc") (R "any_null")
          []
          (R "c2")
          [ .ops
              ([ .constI64 (R "b84") 84
               , .constI64 (R "b105") 105
               , .constI64 (R "b116") 116
               , .constI64 (R "b97") 97
               , .constI64 (R "b110") 110
               , .constI64 (R "b117") 117
               , .constI64 (R "b109") 109
               ] ++
               shStoreByte (R "b84") (R "sbuf") (R "c0") 10 ++
               shStoreByte (R "b105") (R "sbuf") (R "c1") 14 ++
               shStoreByte (R "b116") (R "sbuf") (R "c2") 18 ++
               shStoreByte (R "b97") (R "sbuf") (R "c3") 22 ++
               shStoreByte (R "b110") (R "sbuf") (R "c4") 26 ++
               shStoreByte (R "b105") (R "sbuf") (R "c5") 30 ++
               shStoreByte (R "b117") (R "sbuf") (R "c6") 34 ++
               shStoreByte (R "b109") (R "sbuf") (R "c7") 38 ++
               shStoreH SH_H_SBUF_LEN (R "c16") 42 ++
               [ .callI64 (R "rc0") "tlean_sh_load_module" [R "heap", R "sbuf", R "specs_dir", R "c0", R "c8", R "c1"]
               , .cmpi64 (R "is_io") .eq (R "rc0") (R "c2")
               ])
          , .ifI64 (R "rc_fin") (R "is_io")
              [ .ops
                  [ .constI64 (R "c1024") 1024
                  , .constI64 (R "c46") 46
                  , .constI64 (R "c97") 97
                  , .constI64 (R "c101") 101
                  , .constI64 (R "c108") 108
                  , .constI64 (R "c110") 110
                  ]
              , .whileI64 "slenw" [R "c0"]
                  [R "si"]
                  [ .gepI8 (R "sp") (R "specs_dir") (R "si")
                  , .loadI8Ptr (R "sb8") (R "sp")
                  , .extui8to64 (R "sb") (R "sb8")
                  , .cmpi64 (R "snz") .ugt (R "sb") (R "c0")
                  , .cmpi64 (R "slt") .ult (R "si") (R "c1024")
                  , .andi1 (R "sgo") (R "snz") (R "slt")
                  ]
                  (R "sgo")
                  [R "bsi"]
                  [ .addi64 (R "bsi1") (R "bsi") (R "c1") ]
                  [R "bsi1"]
              , .ops [ .cmpi64 (R "ge5") .ugt (.proj "slenw" 0) (R "c4") ]
              , .ifI64 (R "is_lean_f") (R "ge5")
                  [ .ops
                      [ .subi64 (R "off5") (.proj "slenw" 0) (R "c5")
                      , .subi64 (R "off4") (.proj "slenw" 0) (R "c4")
                      , .subi64 (R "off3") (.proj "slenw" 0) (R "c3")
                      , .subi64 (R "off2") (.proj "slenw" 0) (R "c2")
                      , .subi64 (R "off1") (.proj "slenw" 0) (R "c1")
                      , .gepI8 (R "p5") (R "specs_dir") (R "off5")
                      , .loadI8Ptr (R "u5") (R "p5")
                      , .extui8to64 (R "v5") (R "u5")
                      , .gepI8 (R "p4") (R "specs_dir") (R "off4")
                      , .loadI8Ptr (R "u4") (R "p4")
                      , .extui8to64 (R "v4") (R "u4")
                      , .gepI8 (R "p3") (R "specs_dir") (R "off3")
                      , .loadI8Ptr (R "u3") (R "p3")
                      , .extui8to64 (R "v3") (R "u3")
                      , .gepI8 (R "p2") (R "specs_dir") (R "off2")
                      , .loadI8Ptr (R "u2") (R "p2")
                      , .extui8to64 (R "v2") (R "u2")
                      , .gepI8 (R "p1") (R "specs_dir") (R "off1")
                      , .loadI8Ptr (R "u1") (R "p1")
                      , .extui8to64 (R "v1") (R "u1")
                      , .cmpi64 (R "e5") .eq (R "v5") (R "c46")
                      , .cmpi64 (R "e4") .eq (R "v4") (R "c108")
                      , .cmpi64 (R "e3") .eq (R "v3") (R "c101")
                      , .cmpi64 (R "e2") .eq (R "v2") (R "c97")
                      , .cmpi64 (R "e1") .eq (R "v1") (R "c110")
                      , .andi1 (R "e54") (R "e5") (R "e4")
                      , .andi1 (R "e32") (R "e3") (R "e2")
                      , .andi1 (R "e52") (R "e54") (R "e32")
                      , .andi1 (R "e_all") (R "e52") (R "e1")
                      , .selectI64 (R "lf") (R "e_all") (R "c1") (R "c0")
                      ]
                  ]
                  (R "lf")
                  []
                  (R "c0")
              , .ops [ .cmpi64 (R "chk_single") .eq (R "is_lean_f") (R "c1") ]
              , .ifI64 (R "rc_alt") (R "chk_single")
                  [ .ops
                      [ .callI64 (R "rd_ok") "tlean_sh_read_file" [R "heap", R "sbuf", R "specs_dir"]
                      , .cmpi64 (R "rd_1") .eq (R "rd_ok") (R "c0")
                      ]
                  , .ifI64 (R "rc_s") (R "rd_1")
                      [ .ops
                          (shLoadH (R "roff") SH_H_READ_OFF 46 ++
                           shLoadH (R "rlen") SH_H_READ_LEN 50 ++
                           [ .callI64 (R "aok") "tlean_sh_audit_buf" [R "sbuf", R "roff", R "rlen", R "c0"]
                           , .cmpi64 (R "aok1") .eq (R "aok") (R "c0")
                           , .selectI64 (R "arc") (R "aok1") (R "c0") (R "c1")
                           ])
                      ]
                      (R "arc")
                      []
                      (R "c2")
                  ]
                  (R "rc_s")
                  [ .ops
                      ([ .constI64 (R "b77") 77
                       , .constI64 (R "b97b") 97
                       , .constI64 (R "b105b") 105
                       , .constI64 (R "b110b") 110
                       ] ++
                       shStoreByte (R "b77") (R "sbuf") (R "c0") 54 ++
                       shStoreByte (R "b97b") (R "sbuf") (R "c1") 58 ++
                       shStoreByte (R "b105b") (R "sbuf") (R "c2") 62 ++
                       shStoreByte (R "b110b") (R "sbuf") (R "c3") 66 ++
                       [ .callI64 (R "rc_m") "tlean_sh_load_module" [R "heap", R "sbuf", R "specs_dir", R "c0", R "c4", R "c1"] ])
                  ]
                  (R "rc_m")
              ]
              (R "rc_alt")
              []
              (R "rc0")
          , .ops
              [ .callVoidExtern "free" [R "sbuf"] [.ptr]
              , .callVoidExtern "free" [R "heap"] [.ptr]
              ]
          ]
          (R "rc_fin")
      ]
  }

def selfHostParseLowerFuncs : List MLIRFunc :=
  [ lowerShHashSliceFrom
  , lowerShHashSlice
  , lowerShHashTok
  , lowerShAppendTok
  , lowerShSkipString
  , lowerShSkipSString
  , lowerShSkipBlockComment
  , lowerShReadFile
  , lowerShAuditBuf
  , lowerShLexBuf
  , lowerShIndexModule
  , lowerShLoadModule
  , lowerAuditProject
  ]

end Titanium.Codegen
