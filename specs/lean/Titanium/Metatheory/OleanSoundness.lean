import Titanium.Frontend.Olean

set_option maxRecDepth 4096

namespace Titanium.Metatheory

open Titanium.Frontend

theorem olean_rejects_empty : validateOleanBytes [] = false := rfl

theorem olean_rejects_bad_magic :
    validateOleanBytes [66, 65, 68, 0, 0] = false := rfl

theorem olean_deref_bounds (hdr : OleanHeader) (fileLen raw off : Nat)
    (h : derefOleanPtr hdr fileLen raw = some off) :
    hdr.hdrSize ≤ off ∧ off + 8 ≤ fileLen := by
  unfold derefOleanPtr at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨hc.1.1, hc.1.2⟩
      · cases h

private def u64Bytes (n : Nat) : List Nat :=
  let b0 := n % 256
  let n1 := n / 256
  let b1 := n1 % 256
  let n2 := n1 / 256
  let b2 := n2 % 256
  let n3 := n2 / 256
  let b3 := n3 % 256
  let n4 := n3 / 256
  let b4 := n4 % 256
  let n5 := n4 / 256
  let b5 := n5 % 256
  let n6 := n5 / 256
  let b6 := n6 % 256
  let b7 := (n6 / 256) % 256
  [b0, b1, b2, b3, b4, b5, b6, b7]

private def emptyArrayObj : List Nat :=
  [0, 0, 0, 0, 1, 0, 0, 246] ++ u64Bytes 0 ++ u64Bytes 0

private def minimalValidOleanV2 : List Nat :=
  -- Header (88 bytes): "olean", ver=2, flags=1, 73 zero bytes, baseAddr=0x1000 (4096)
  [111, 108, 101, 97, 110, 2, 1] ++ List.replicate 73 0 ++ u64Bytes 4096 ++
  -- offset 88: rootRaw = 4096 + 168 = 4264 (8 bytes -> 96)
  u64Bytes 4264 ++
  -- offset 96: empty Array 0 (24 bytes -> 120)
  emptyArrayObj ++
  -- offset 120: empty Array 1 (24 bytes -> 144)
  emptyArrayObj ++
  -- offset 144: empty Array 2 (24 bytes -> 168)
  emptyArrayObj ++
  -- offset 168: ModuleData root (rc=0, cs_sz=0, numObjs=5, tag=0) + 5 ptrs (48 bytes -> 216)
  [0, 0, 0, 0, 0, 0, 5, 0] ++
  u64Bytes (4096 + 96) ++
  u64Bytes (4096 + 120) ++
  u64Bytes (4096 + 144) ++
  u64Bytes (4096 + 96) ++
  u64Bytes (4096 + 96)

theorem olean_accepts_minimal_v2 :
    validateOleanBytes minimalValidOleanV2 = true := rfl

theorem olean_inspect_minimal_v2 :
    inspectOleanBytes minimalValidOleanV2 =
      some
        { version := 2
        , numImports := 0
        , numConsts := 0
        , numAxioms := 0
        , numDefns := 0
        , numThms := 0
        , numInducts := 0
        , numCtors := 0
        , numRecs := 0 } := rfl

theorem olean_inspect_rejects_bad_magic :
    inspectOleanBytes [66, 65, 68, 0, 0] = none := rfl

private def oneElemArrayObj (elemRaw : Nat) : List Nat :=
  [0, 0, 0, 0, 1, 0, 0, 246] ++ u64Bytes 1 ++ u64Bytes 1 ++ u64Bytes elemRaw

private def oleanV2WithOneAxiom : List Nat :=
  -- Offsets after hdr (88) + rootRaw (8) = 96:
  -- 96: emptyArrayObj (imps, 24 bytes -> 120)
  -- 120: strObj "ax" (35 bytes padded to 40 bytes? Wait: header 8 + sz 8 + cap 8 + len 8 + "ax\0" 3 + 5 pad = 40 -> 160)
  -- 160: Name.str(anon=1, strOff=120) (24 bytes -> 184)
  -- 184: Expr.sort(Level.zero=1) (24 bytes -> 208)
  -- 208: ConstantVal { name=160, lps=1, type=184 } (32 bytes -> 240)
  -- 240: AxiomVal { toConstantVal=208 } (16 bytes -> 256)
  -- 256: ConstantInfo.axiomInfo(240) (16 bytes -> 272)
  -- 272: cnames Array [160] (32 bytes -> 304)
  -- 304: consts Array [256] (32 bytes -> 336)
  -- 336: ModuleData root (48 bytes -> 384)
  [111, 108, 101, 97, 110, 2, 1] ++ List.replicate 73 0 ++ u64Bytes 4096 ++
  u64Bytes (4096 + 336) ++
  emptyArrayObj ++
  -- 120: String "ax" (tag=249, sz=3, cap=3, len=2, "ax\0" + 5 pad)
  [0, 0, 0, 0, 0, 0, 0, 249] ++ u64Bytes 3 ++ u64Bytes 3 ++ u64Bytes 2 ++ [97, 120, 0, 0, 0, 0, 0, 0] ++
  -- 160: Name.str (tag=1, numObjs=2, cs_sz=24)
  [0, 0, 0, 0, 24, 0, 2, 1] ++ u64Bytes 1 ++ u64Bytes (4096 + 120) ++
  -- 184: Expr.sort(Level.zero) (tag=3, numObjs=1, cs_sz=24)
  [0, 0, 0, 0, 24, 0, 1, 3] ++ u64Bytes 1 ++ u64Bytes 0 ++
  -- 208: ConstantVal (tag=0, numObjs=3, cs_sz=32)
  [0, 0, 0, 0, 32, 0, 3, 0] ++ u64Bytes (4096 + 160) ++ u64Bytes 1 ++ u64Bytes (4096 + 184) ++
  -- 240: AxiomVal (tag=0, numObjs=1, cs_sz=24)
  [0, 0, 0, 0, 24, 0, 1, 0] ++ u64Bytes (4096 + 208) ++
  -- 256: ConstantInfo.axiomInfo (tag=0, numObjs=1, cs_sz=16)
  [0, 0, 0, 0, 16, 0, 1, 0] ++ u64Bytes (4096 + 240) ++
  -- 272: cnames Array [160]
  oneElemArrayObj (4096 + 160) ++
  -- 304: consts Array [256]
  oneElemArrayObj (4096 + 256) ++
  -- 336: ModuleData root
  [0, 0, 0, 0, 0, 0, 5, 0] ++
  u64Bytes (4096 + 96) ++
  u64Bytes (4096 + 272) ++
  u64Bytes (4096 + 304) ++
  u64Bytes (4096 + 96) ++
  u64Bytes (4096 + 96)

theorem olean_inspect_axiom_const :
    inspectOleanBytes oleanV2WithOneAxiom =
      some
        { version := 2
        , numImports := 0
        , numConsts := 1
        , numAxioms := 1
        , numDefns := 0
        , numThms := 0
        , numInducts := 0
        , numCtors := 0
        , numRecs := 0 } := rfl

end Titanium.Metatheory
