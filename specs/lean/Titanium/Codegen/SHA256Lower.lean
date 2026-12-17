import Titanium.Codegen.MLIR

namespace Titanium.Codegen

private abbrev R := Reg.named

private def SHA_M32 : Nat := 4294967295
private def SHA_STREAM_CAP : Nat := 262144

private def kConsts : List Nat :=
  [ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5
  , 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174
  , 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da
  , 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967
  , 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85
  , 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070
  , 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3
  , 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
  ]

private def hInitConsts : List Nat :=
  [ 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a
  , 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]

private def emitStoreWsConsts (baseOff idx : Nat) : List Nat → Nat → List MLIROp
  | [], _ => []
  | v :: vs, tid =>
    [ .constI64 (Reg.tmp tid) (baseOff + idx)
    , .gepI64 (Reg.tmp (tid + 1)) (R "ws") (Reg.tmp tid)
    , .constI64 (Reg.tmp (tid + 2)) v
    , .storeI64Ptr (Reg.tmp (tid + 2)) (Reg.tmp (tid + 1))
    ] ++ emitStoreWsConsts baseOff (idx + 1) vs (tid + 3)

private def wsLoad (dst : Reg) (idx : Reg) (tid : Nat) : List MLIROp :=
  [ .gepI64 (Reg.tmp tid) (R "ws") idx
  , .loadI64Ptr dst (Reg.tmp tid)
  ]

private def wsLoadConst (dst : Reg) (idx : Nat) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 1)) (R "ws") (Reg.tmp tid)
  , .loadI64Ptr dst (Reg.tmp (tid + 1))
  ]

private def wsStoreConst (idx : Nat) (val : Reg) (tid : Nat) : List MLIROp :=
  [ .constI64 (Reg.tmp tid) idx
  , .gepI64 (Reg.tmp (tid + 1)) (R "ws") (Reg.tmp tid)
  , .storeI64Ptr val (Reg.tmp (tid + 1))
  ]

private def loadByte64 (dst buf idx : Reg) (tid : Nat) : List MLIROp :=
  [ .gepI8 (Reg.tmp tid) buf idx
  , .loadI8Ptr (Reg.tmp (tid + 1)) (Reg.tmp tid)
  , .extui8to64 dst (Reg.tmp (tid + 1))
  ]

private def storeByte64 (val buf idx : Reg) (tid : Nat) : List MLIROp :=
  [ .trunci64to8 (Reg.tmp tid) val
  , .gepI8 (Reg.tmp (tid + 1)) buf idx
  , .storeI8Ptr (Reg.tmp tid) (Reg.tmp (tid + 1))
  ]

/-- Lower 32-bit right rotation `((x >>> n) ||| (x <<< (32 - n))) &&& 0xffffffff`. -/
def lowerSha256Rotr32 : MLIRFunc :=
  { name := "tlean_sha256_rotr32"
    params := [(R "x", .i64), (R "n", .i64)]
    retTy := .i64
    ops :=
      [ .constI64 (R "c32") 32
      , .constI64 (R "m32") SHA_M32
      , .andi64 (R "xm") (R "x") (R "m32")
      , .shrui64 (R "r1") (R "xm") (R "n")
      , .subi64 (R "s") (R "c32") (R "n")
      , .shli64 (R "l1") (R "xm") (R "s")
      , .ori64 (R "orv") (R "r1") (R "l1")
      , .andi64 (R "res") (R "orv") (R "m32")
      ]
    retVal := R "res"
  }

/-- Compute FIPS 180-4 SHA-256 of `%buf[0..%len-1]` and write 64 lowercase hex bytes + NUL to `%out_hex`. -/
def lowerSha256Buf : MLIRFunc :=
  { name := "tlean_sha256_buf"
    params := [(R "buf", .ptr), (R "len", .i64), (R "out_hex", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "c0"
    stmts :=
      [ .ops
          ([ .constI64 (R "c0") 0
           , .constI64 (R "c1") 1
           , .constI64 (R "c2") 2
           , .constI64 (R "c3") 3
           , .constI64 (R "c4") 4
           , .constI64 (R "c6") 6
           , .constI64 (R "c7") 7
           , .constI64 (R "c8") 8
           , .constI64 (R "c10") 10
           , .constI64 (R "c11") 11
           , .constI64 (R "c13") 13
           , .constI64 (R "c15") 15
           , .constI64 (R "c16") 16
           , .constI64 (R "c17") 17
           , .constI64 (R "c18") 18
           , .constI64 (R "c19") 19
           , .constI64 (R "c22") 22
           , .constI64 (R "c24") 24
           , .constI64 (R "c25") 25
           , .constI64 (R "c48") 48
           , .constI64 (R "c56") 56
           , .constI64 (R "c64") 64
           , .constI64 (R "c87") 87
           , .constI64 (R "c120") 120
           , .constI64 (R "c128") 128
           , .constI64 (R "c160") 160
           , .constI64 (R "c255") 255
           , .constI64 (R "m32") SHA_M32
           , .addi64 (R "lp1") (R "len") (R "c1")
           , .remui64 (R "rem") (R "lp1") (R "c64")
           , .cmpi64 (R "gt56") .ugt (R "rem") (R "c56")
           , .subi64 (R "z1") (R "c56") (R "rem")
           , .subi64 (R "z2") (R "c120") (R "rem")
           , .selectI64 (R "zeros") (R "gt56") (R "z2") (R "z1")
           , .addi64 (R "pz") (R "lp1") (R "zeros")
           , .addi64 (R "padLen") (R "pz") (R "c8")
           , .divui64 (R "nblks") (R "padLen") (R "c64")
           , .callExtern (R "ws") "calloc" [R "c160", R "c8"] [.i64, .i64] .ptr
           , .callExtern (R "pad") "calloc" [R "padLen", R "c1"] [.i64, .i64] .ptr
           ] ++
           emitStoreWsConsts 0 0 kConsts 100 ++
           emitStoreWsConsts 128 0 hInitConsts 500)
      -- Copy input bytes into pad
      , .whileI64 "cp" [R "c0"]
          [R "i"]
          [ .cmpi64 (R "ilt") .ult (R "i") (R "len") ]
          (R "ilt")
          [R "bi"]
          (loadByte64 (R "ch") (R "buf") (R "bi") 600 ++
           storeByte64 (R "ch") (R "pad") (R "bi") 610 ++
           [ .addi64 (R "bi1") (R "bi") (R "c1") ])
          [R "bi1"]
      -- Write 0x80 and big-endian 64-bit bitLen
      , .ops
          (storeByte64 (R "c128") (R "pad") (R "len") 620 ++
           [ .mulI64 (R "bitLen") (R "len") (R "c8")
           , .subi64 (R "lenOff") (R "padLen") (R "c8")
           ])
      , .whileI64 "wl" [R "c0"]
          [R "i"]
          [ .cmpi64 (R "ilt") .ult (R "i") (R "c8") ]
          (R "ilt")
          [R "bi"]
          ([ .subi64 (R "rk") (R "c7") (R "bi")
           , .mulI64 (R "sh") (R "rk") (R "c8")
           , .shrui64 (R "wsh") (R "bitLen") (R "sh")
           , .andi64 (R "wb") (R "wsh") (R "c255")
           , .addi64 (R "dstOff") (R "lenOff") (R "bi")
           ] ++
           storeByte64 (R "wb") (R "pad") (R "dstOff") 630 ++
           [ .addi64 (R "bi1") (R "bi") (R "c1") ])
          [R "bi1"]
      -- Process each 64-byte block
      , .whileStmts "blk" [R "c0"]
          [R "b"]
          [ .cmpi64 (R "blt") .ult (R "b") (R "nblks") ]
          (R "blt")
          [R "bblk"]
          [ .ops [ .mulI64 (R "blkOff") (R "bblk") (R "c64") ]
          -- Load W[0..15]
          , .whileI64 "wld" [R "c0"]
              [R "i"]
              [ .cmpi64 (R "ilt") .ult (R "i") (R "c16") ]
              (R "ilt")
              [R "bi"]
              ([ .mulI64 (R "i4") (R "bi") (R "c4")
               , .addi64 (R "o0") (R "blkOff") (R "i4")
               , .addi64 (R "o1") (R "o0") (R "c1")
               , .addi64 (R "o2") (R "o0") (R "c2")
               , .addi64 (R "o3") (R "o0") (R "c3")
               ] ++
               loadByte64 (R "b0") (R "pad") (R "o0") 640 ++
               loadByte64 (R "b1") (R "pad") (R "o1") 650 ++
               loadByte64 (R "b2") (R "pad") (R "o2") 660 ++
               loadByte64 (R "b3") (R "pad") (R "o3") 670 ++
               [ .shli64 (R "s0") (R "b0") (R "c24")
               , .shli64 (R "s1") (R "b1") (R "c16")
               , .shli64 (R "s2") (R "b2") (R "c8")
               , .ori64 (R "t01") (R "s0") (R "s1")
               , .ori64 (R "t23") (R "s2") (R "b3")
               , .ori64 (R "wval") (R "t01") (R "t23")
               , .addi64 (R "wi_off") (R "c64") (R "bi")
               , .gepI64 (R "wp") (R "ws") (R "wi_off")
               , .storeI64Ptr (R "wval") (R "wp")
               , .addi64 (R "bi1") (R "bi") (R "c1")
               ])
              [R "bi1"]
          -- Expand W[16..63]
          , .whileI64 "wex" [R "c16"]
              [R "i"]
              [ .cmpi64 (R "ilt") .ult (R "i") (R "c64") ]
              (R "ilt")
              [R "bi"]
              ([ .addi64 (R "wi_off") (R "c64") (R "bi")
               , .subi64 (R "i15") (R "wi_off") (R "c15")
               , .subi64 (R "i2") (R "wi_off") (R "c2")
               , .subi64 (R "i16") (R "wi_off") (R "c16")
               , .subi64 (R "i7") (R "wi_off") (R "c7")
               ] ++
               wsLoad (R "w15") (R "i15") 680 ++
               wsLoad (R "w2") (R "i2") 690 ++
               wsLoad (R "w16") (R "i16") 700 ++
               wsLoad (R "w7") (R "i7") 710 ++
               [ .callI64 (R "r15a") "tlean_sha256_rotr32" [R "w15", R "c7"]
               , .callI64 (R "r15b") "tlean_sha256_rotr32" [R "w15", R "c18"]
               , .shrui64 (R "r15c") (R "w15") (R "c3")
               , .xori64 (R "s0a") (R "r15a") (R "r15b")
               , .xori64 (R "s0") (R "s0a") (R "r15c")
               , .callI64 (R "r2a") "tlean_sha256_rotr32" [R "w2", R "c17"]
               , .callI64 (R "r2b") "tlean_sha256_rotr32" [R "w2", R "c19"]
               , .shrui64 (R "r2c") (R "w2") (R "c10")
               , .xori64 (R "s1a") (R "r2a") (R "r2b")
               , .xori64 (R "s1") (R "s1a") (R "r2c")
               , .addi64 (R "sm1") (R "w16") (R "s0")
               , .addi64 (R "sm2") (R "sm1") (R "w7")
               , .addi64 (R "sm3") (R "sm2") (R "s1")
               , .andi64 (R "nw") (R "sm3") (R "m32")
               , .gepI64 (R "wp") (R "ws") (R "wi_off")
               , .storeI64Ptr (R "nw") (R "wp")
               , .addi64 (R "bi1") (R "bi") (R "c1")
               ])
              [R "bi1"]
          -- Load H[0..7]
          , .ops
              (wsLoadConst (R "ha") 128 720 ++
               wsLoadConst (R "hb") 129 730 ++
               wsLoadConst (R "hc") 130 740 ++
               wsLoadConst (R "hd") 131 750 ++
               wsLoadConst (R "he") 132 760 ++
               wsLoadConst (R "hf") 133 770 ++
               wsLoadConst (R "hg") 134 780 ++
               wsLoadConst (R "hh0") 135 790)
          -- 64 compression rounds
          , .whileI64 "rnd" [R "c0", R "ha", R "hb", R "hc", R "hd", R "he", R "hf", R "hg", R "hh0"]
              [R "i", R "a", R "b", R "c", R "d", R "e", R "f", R "g", R "hh"]
              [ .cmpi64 (R "ilt") .ult (R "i") (R "c64") ]
              (R "ilt")
              [R "bi", R "ba", R "bb", R "bc", R "bd", R "be", R "bf", R "bg", R "bhh"]
              ([ .callI64 (R "re1") "tlean_sha256_rotr32" [R "be", R "c6"]
               , .callI64 (R "re2") "tlean_sha256_rotr32" [R "be", R "c11"]
               , .callI64 (R "re3") "tlean_sha256_rotr32" [R "be", R "c25"]
               , .xori64 (R "s1a") (R "re1") (R "re2")
               , .xori64 (R "s1") (R "s1a") (R "re3")
               , .andi64 (R "ef") (R "be") (R "bf")
               , .xori64 (R "ne") (R "be") (R "m32")
               , .andi64 (R "neg") (R "ne") (R "bg")
               , .xori64 (R "ch") (R "ef") (R "neg")
               , .addi64 (R "widx") (R "c64") (R "bi")
               ] ++
               wsLoad (R "ki") (R "bi") 800 ++
               wsLoad (R "wi") (R "widx") 810 ++
               [ .addi64 (R "t1a") (R "bhh") (R "s1")
               , .addi64 (R "t1b") (R "t1a") (R "ch")
               , .addi64 (R "t1c") (R "t1b") (R "ki")
               , .addi64 (R "t1d") (R "t1c") (R "wi")
               , .andi64 (R "temp1") (R "t1d") (R "m32")
               , .callI64 (R "ra1") "tlean_sha256_rotr32" [R "ba", R "c2"]
               , .callI64 (R "ra2") "tlean_sha256_rotr32" [R "ba", R "c13"]
               , .callI64 (R "ra3") "tlean_sha256_rotr32" [R "ba", R "c22"]
               , .xori64 (R "s0a") (R "ra1") (R "ra2")
               , .xori64 (R "s0") (R "s0a") (R "ra3")
               , .andi64 (R "ab") (R "ba") (R "bb")
               , .andi64 (R "ac") (R "ba") (R "bc")
               , .andi64 (R "bc2") (R "bb") (R "bc")
               , .xori64 (R "m1") (R "ab") (R "ac")
               , .xori64 (R "maj") (R "m1") (R "bc2")
               , .addi64 (R "t2a") (R "s0") (R "maj")
               , .andi64 (R "temp2") (R "t2a") (R "m32")
               , .addi64 (R "na0") (R "temp1") (R "temp2")
               , .andi64 (R "na") (R "na0") (R "m32")
               , .addi64 (R "nd0") (R "bd") (R "temp1")
               , .andi64 (R "nd") (R "nd0") (R "m32")
               , .addi64 (R "bi1") (R "bi") (R "c1")
               ])
              [R "bi1", R "na", R "ba", R "bb", R "bc", R "nd", R "be", R "bf", R "bg"]
          -- Update H[0..7]
          , .ops
              ([ .addi64 (R "nh0") (R "ha") (.proj "rnd" 1)
               , .andi64 (R "uh0") (R "nh0") (R "m32")
               , .addi64 (R "nh1") (R "hb") (.proj "rnd" 2)
               , .andi64 (R "uh1") (R "nh1") (R "m32")
               , .addi64 (R "nh2") (R "hc") (.proj "rnd" 3)
               , .andi64 (R "uh2") (R "nh2") (R "m32")
               , .addi64 (R "nh3") (R "hd") (.proj "rnd" 4)
               , .andi64 (R "uh3") (R "nh3") (R "m32")
               , .addi64 (R "nh4") (R "he") (.proj "rnd" 5)
               , .andi64 (R "uh4") (R "nh4") (R "m32")
               , .addi64 (R "nh5") (R "hf") (.proj "rnd" 6)
               , .andi64 (R "uh5") (R "nh5") (R "m32")
               , .addi64 (R "nh6") (R "hg") (.proj "rnd" 7)
               , .andi64 (R "uh6") (R "nh6") (R "m32")
               , .addi64 (R "nh7") (R "hh0") (.proj "rnd" 8)
               , .andi64 (R "uh7") (R "nh7") (R "m32")
               ] ++
               wsStoreConst 128 (R "uh0") 820 ++
               wsStoreConst 129 (R "uh1") 830 ++
               wsStoreConst 130 (R "uh2") 840 ++
               wsStoreConst 131 (R "uh3") 850 ++
               wsStoreConst 132 (R "uh4") 860 ++
               wsStoreConst 133 (R "uh5") 870 ++
               wsStoreConst 134 (R "uh6") 880 ++
               wsStoreConst 135 (R "uh7") 890 ++
               [ .addi64 (R "bblk1") (R "bblk") (R "c1") ])
          ]
          [R "bblk1"]
      -- Format 64 hex chars + NUL
      , .whileStmts "fmt" [R "c0"]
          [R "j"]
          [ .cmpi64 (R "jlt") .ult (R "j") (R "c8") ]
          (R "jlt")
          [R "bj"]
          [ .ops
              ([ .addi64 (R "hidx") (R "c128") (R "bj")
               , .mulI64 (R "j8") (R "bj") (R "c8")
               ] ++
               wsLoad (R "hj") (R "hidx") 900)
          , .whileI64 "nib" [R "c0"]
              [R "k"]
              [ .cmpi64 (R "klt") .ult (R "k") (R "c8") ]
              (R "klt")
              [R "bk"]
              ([ .subi64 (R "rk") (R "c7") (R "bk")
               , .mulI64 (R "sh") (R "rk") (R "c4")
               , .shrui64 (R "hsh") (R "hj") (R "sh")
               , .andi64 (R "nibv") (R "hsh") (R "c15")
               , .cmpi64 (R "lt10") .ult (R "nibv") (R "c10")
               , .addi64 (R "ch1") (R "c48") (R "nibv")
               , .addi64 (R "ch2") (R "c87") (R "nibv")
               , .selectI64 (R "hch") (R "lt10") (R "ch1") (R "ch2")
               , .addi64 (R "hoff") (R "j8") (R "bk")
               ] ++
               storeByte64 (R "hch") (R "out_hex") (R "hoff") 910 ++
               [ .addi64 (R "bk1") (R "bk") (R "c1") ])
              [R "bk1"]
          , .ops [ .addi64 (R "bj1") (R "bj") (R "c1") ]
          ]
          [R "bj1"]
      , .ops
          (storeByte64 (R "c0") (R "out_hex") (R "c64") 920 ++
           [ .callVoidExtern "free" [R "pad"] [.ptr]
           , .callVoidExtern "free" [R "ws"] [.ptr]
           ])
      ]
  }

/-- Read stream (`use_stdin=1` -> `getchar`, else `fgetc(fp)`), print 64-char SHA-256 hex, return `0` (or `2` on I/O error). -/
def lowerSha256Stream : MLIRFunc :=
  { name := "tlean_sha256_stream"
    params := [(R "fp", .ptr), (R "use_stdin", .i64)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c65") 65
          , .constI64 (R "cap") SHA_STREAM_CAP
          , .constI32 (R "rc0") 0
          , .callExtern (R "buf") "calloc" [R "cap", R "c1"] [.i64, .i64] .ptr
          , .callExtern (R "hex") "calloc" [R "c65", R "c1"] [.i64, .i64] .ptr
          , .cmpi64 (R "us1") .eq (R "use_stdin") (R "c1")
          ]
      , .whileStmts "rd" [R "c0", R "c0"]
          [R "len", R "eof"]
          [ .cmpi64 (R "lt_c") .ult (R "len") (R "cap")
          , .cmpi64 (R "e0") .eq (R "eof") (R "c0")
          , .andi1 (R "go") (R "lt_c") (R "e0")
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
              [ .cmpi64 (R "is_eof") .slt (R "ch64") (R "c0")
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
      , .ifI64 (R "io_ok") (R "us1")
          []
          (R "c1")
          [ .ops
              [ .callExtern (R "fe") "ferror" [R "fp"] [.ptr] .i32
              , .cmpi32 (R "fe0") .eq (R "fe") (R "rc0")
              , .selectI64 (R "fok") (R "fe0") (R "c1") (R "c0")
              ]
          ]
          (R "fok")
      , .ops [ .cmpi64 (R "is_ok") .eq (R "io_ok") (R "c1") ]
      , .ifI64 (R "out_rc") (R "is_ok")
          [ .ops
              [ .callI64 (R "sh_rc") "tlean_sha256_buf" [R "buf", (.proj "rd" 0), R "hex"]
              , .callExtern (R "prc") "puts" [R "hex"] [.ptr] .i32
              ]
          ]
          (R "c0")
          []
          (R "c2")
      , .ops
          [ .callVoidExtern "free" [R "hex"] [.ptr]
          , .callVoidExtern "free" [R "buf"] [.ptr]
          ]
      ]
  }

/-- Open `%path` (`"rb"`), compute & print its SHA-256 hex, return `0` (or `2` on I/O error). -/
def lowerSha256File : MLIRFunc :=
  { name := "tlean_sha256_file"
    params := [(R "path", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c2") 2
          , .addrOf (R "p_rb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "p_rb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "np")
          , .ptrEq (R "is_null") (R "fp") (R "np")
          ]
      , .ifI64 (R "out_rc") (R "is_null")
          []
          (R "c2")
          [ .ops
              [ .callI64 (R "src") "tlean_sha256_stream" [R "fp", R "c0"]
              , .callExtern (R "crc") "fclose" [R "fp"] [.ptr] .i32
              ]
          ]
          (R "src")
      ]
  }

def sha256LowerFuncs : List MLIRFunc :=
  [lowerSha256Rotr32, lowerSha256Buf, lowerSha256Stream, lowerSha256File]

end Titanium.Codegen
