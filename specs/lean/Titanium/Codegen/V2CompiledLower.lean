import Titanium.Codegen.MLIR

/-!
# TitaniumLEAN v2 Compiled Lowering (`0.2.0`, 0 axioms, 0 unsafe)

Emits native MLIR functions for the v2 segmented-arena layout and `--self-check`
verification using the typed `MLIR` AST (zero raw text templates).
Definitional equality with `Titanium.Compiler.LowerMLIR` (`lowerSSAFunc` and
`lowerLinearToMLIR`) is machine-proved by `rfl` in
`Titanium.Metatheory.FrontendV2Soundness` (`lowerV2PackHeader_eq_compiler`,
`lowerV2LinearCheck_eq_compiler`) so `MLIREmitter.lean` remains Stage-2
self-hostable without parsing indexed GADTs.
-/

namespace Titanium.Codegen

/-- 32-bit segmented 2 MiB chunk index: `chunkOf(id) = id >>> 17`. -/
def lowerV2ChunkOf : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_v2_chunk_of"
  , params := [(R "id", .i64)]
  , retTy := .i64
  , ops :=
      [ .constI64 (R "shift") 17
      , .shrui64 (R "chunk") (R "id") (R "shift")
      ]
  , retVal := R "chunk"
  }

/-- Slot offset inside a 2 MiB chunk (`131072` nodes): `slotOf(id) = id &&& 131071`. -/
def lowerV2SlotOf : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_v2_slot_of"
  , params := [(R "id", .i64)]
  , retTy := .i64
  , ops :=
      [ .constI64 (R "mask") 131071
      , .andi64 (R "slot") (R "id") (R "mask")
      ]
  , retVal := R "slot"
  }

/-- Exact MLIR lowering of `v2PackHeaderSSA` (`tag + aux * 256`), proved
    definitionally equal to `Titanium.Compiler.lowerSSAFunc v2PackHeaderSSA`. -/
def lowerV2PackHeader : MLIRFunc :=
  { name := "tlean_v2_pack_header"
  , params := [(Reg.param 1, .i64), (Reg.param 0, .i64)]
  , retTy := .i64
  , ops :=
      [ .constI64 (Reg.tmp 0) 256
      , .mulI64 (Reg.tmp 1) (Reg.param 0) (Reg.tmp 0)
      , .addi64 (Reg.tmp 2) (Reg.param 1) (Reg.tmp 1)
      ]
  , retVal := Reg.tmp 2
  }

/-- Exact MLIR lowering of `v2LinearCheckProg` (disjoint owned-buffer in-place
    write/read roundtrip returning `42 + 99 = 141`), proved definitionally
    equal to `Titanium.Compiler.lowerLinearToMLIR v2LinearCheckProg`. -/
def lowerV2LinearCheck : MLIRFunc :=
  { name := "tlean_v2_linear_check"
  , params := [(Reg.param 0, .ptr)]
  , retTy := .i64
  , ops :=
      [ .constI64 (Reg.tmp 0) 0
      , .constI64 (Reg.tmp 1) 1
      , .constI64 (Reg.tmp 2) 42
      , .constI64 (Reg.tmp 3) 0
      , .addi64 (Reg.tmp 4) (Reg.tmp 3) (Reg.tmp 1)
      , .gepI64 (Reg.tmp 5) (Reg.param 0) (Reg.tmp 4)
      , .storeI64Ptr (Reg.tmp 2) (Reg.tmp 5)
      , .constI64 (Reg.tmp 6) 99
      , .constI64 (Reg.tmp 7) 4
      , .addi64 (Reg.tmp 8) (Reg.tmp 7) (Reg.tmp 1)
      , .gepI64 (Reg.tmp 9) (Reg.param 0) (Reg.tmp 8)
      , .storeI64Ptr (Reg.tmp 6) (Reg.tmp 9)
      , .constI64 (Reg.tmp 10) 0
      , .addi64 (Reg.tmp 11) (Reg.tmp 10) (Reg.tmp 1)
      , .gepI64 (Reg.tmp 12) (Reg.param 0) (Reg.tmp 11)
      , .loadI64Ptr (Reg.tmp 13) (Reg.tmp 12)
      , .constI64 (Reg.tmp 14) 4
      , .addi64 (Reg.tmp 15) (Reg.tmp 14) (Reg.tmp 1)
      , .gepI64 (Reg.tmp 16) (Reg.param 0) (Reg.tmp 15)
      , .loadI64Ptr (Reg.tmp 17) (Reg.tmp 16)
      , .addi64 (Reg.tmp 18) (Reg.tmp 13) (Reg.tmp 17)
      ]
  , retVal := Reg.tmp 18
  }

/-- Native `--self-check` verifier invoking the compiled v2 chunk, slot, header
    packing, and LinearIR arena functions. Returns `0` on pass, `1` on failure. -/
def lowerV2SelfCheckVerify : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_v2_self_check_verify"
  , params := []
  , retTy := .i64
  , ops := []
  , stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "sample_id") 262149
          , .constI64 (R "exp_chunk") 2
          , .constI64 (R "exp_slot") 5
          , .constI64 (R "tag5") 5
          , .constI64 (R "aux3") 3
          , .constI64 (R "exp_hdr") 773
          , .constI64 (R "exp_lin") 141
          , .constI64 (R "c8") 8
          , .callI64 (R "got_chunk") "tlean_v2_chunk_of" [R "sample_id"]
          , .cmpi64 (R "ok_chunk") .eq (R "got_chunk") (R "exp_chunk")
          , .callI64 (R "got_slot") "tlean_v2_slot_of" [R "sample_id"]
          , .cmpi64 (R "ok_slot") .eq (R "got_slot") (R "exp_slot")
          , .andi1 (R "ok_cs") (R "ok_chunk") (R "ok_slot")
          , .callI64 (R "got_hdr") "tlean_v2_pack_header" [R "tag5", R "aux3"]
          , .cmpi64 (R "ok_hdr") .eq (R "got_hdr") (R "exp_hdr")
          , .andi1 (R "ok_csh") (R "ok_cs") (R "ok_hdr")
          , .callExtern (R "lbuf") "calloc" [R "c8", R "c8"] [.i64, .i64] .ptr
          , .nullPtr (R "pnull")
          , .ptrNe (R "buf_ok") (R "lbuf") (R "pnull")
          ]
      , .ifI64 (R "lin_res") (R "buf_ok")
          [ .ops
              [ .callI64 (R "lin_v") "tlean_v2_linear_check" [R "lbuf"]
              , .callVoidExtern "free" [R "lbuf"] [.ptr]
              ]
          ]
          (R "lin_v")
          []
          (R "c0")
      , .ops
          [ .cmpi64 (R "ok_lin") .eq (R "lin_res") (R "exp_lin")
          , .andi1 (R "all_v2_ok") (R "ok_csh") (R "ok_lin")
          , .selectI64 (R "rc") (R "all_v2_ok") (R "c0") (R "c1")
          ]
      ]
  , retVal := R "rc"
  }

/-- All v2 compiled functions emitted into `generated/tlean_kernel.mlir`. -/
def v2CompiledFuncs : List MLIRFunc :=
  [ lowerV2ChunkOf
  , lowerV2SlotOf
  , lowerV2PackHeader
  , lowerV2LinearCheck
  , lowerV2SelfCheckVerify
  ]

end Titanium.Codegen
