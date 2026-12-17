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

end Titanium.Metatheory
