namespace Titanium.Kernel.V2

/-!
# TitaniumLEAN v2 (0.2.0) Unified 32-Bit Segmented Arena Specification

Constructive (0-axiom, 0-unsafe, Stage-2 self-host safe) specification of the
v2 32-bit segmented arena:
- 16-byte cache-packed nodes (`4 x u32`: 8-bit tag + 24-bit aux, `w1`, `w2`, `w3`)
- 2 MiB demand-grown segmented chunks (`131,072` nodes per chunk, shift `17`)
- Compact 32-bit indices (`ExprId`, `ValId`, `LevelId`, `ConstId`)
- Linear scratch tail `[committedId .. nextId)` with O(1) snapshot commit and
  zero-dirty-state rollback preserving all committed `Env` nodes `[0 .. committedId)`.
-/

/-- Fixed 16-byte cache-packed node footprint (4 x 32-bit words). -/
def V2_NODE_BYTES : Nat := 16

/-- 2 MiB per demand-grown segmented arena chunk. -/
def V2_CHUNK_BYTES : Nat := 2097152

/-- Number of 16-byte nodes per 2 MiB chunk (`2^17 = 131072`). -/
def V2_NODES_PER_CHUNK : Nat := 131072

/-- Bit shift for chunk index extraction (`id >>> 17`). -/
def V2_CHUNK_SHIFT : Nat := 17

/-- Bit mask for in-chunk slot extraction (`id &&& 131071`). -/
def V2_CHUNK_MASK : Nat := 131071

/-- Maximum number of 2 MiB chunks (`4096 * 2 MiB = 8 GiB`, `536,870,912` nodes). -/
def V2_MAX_CHUNKS : Nat := 4096

/-- Total addressable node capacity across all chunks (`< 2^31`). -/
def V2_MAX_NODES : Nat := V2_MAX_CHUNKS * V2_NODES_PER_CHUNK

/-- Strict 32-bit unsigned bound (`2^32`). -/
def V2_ID_BOUND : Nat := 4294967296

/-- Strict 32-bit word bound (`2^32`). -/
def V2_WORD32_BOUND : Nat := 4294967296

/-- Strict 8-bit tag bound (`2^8`). -/
def V2_TAG_BOUND : Nat := 256

/-- Strict 24-bit auxiliary/arity bound (`2^24`). -/
def V2_AUX_BOUND : Nat := 16777216

/-- Compact 32-bit expression node index. -/
structure ExprId where
  raw : Nat

/-- Compact 32-bit flat-spine NbE value index. -/
structure ValId where
  raw : Nat

/-- Compact 32-bit normalized universe level index. -/
structure LevelId where
  raw : Nat

/-- Compact 32-bit environment constant index. -/
structure ConstId where
  raw : Nat

/-- Predicate for a valid in-bounds segmented arena node index. -/
def isValidNodeId (id : Nat) : Bool :=
  Nat.blt id V2_MAX_NODES

/-- Predicate for a valid even 32-bit `ValId` (bit 0 reserved for `EQS` result bit). -/
def isEvenValIdV2 (id : Nat) : Bool :=
  (id % 2 == 0) && Nat.blt id V2_ID_BOUND

/-- Extract the 2 MiB chunk index containing node `id`. -/
def chunkOf (id : Nat) : Nat :=
  id / V2_NODES_PER_CHUNK

/-- Extract the in-chunk node slot index (`0 .. 131071`) of node `id`. -/
def slotOf (id : Nat) : Nat :=
  id % V2_NODES_PER_CHUNK

/-- Reconstruct a compact 32-bit node ID from `(chunk, slot)`. -/
def mkNodeId (chunk slot : Nat) : Nat :=
  chunk * V2_NODES_PER_CHUNK + slot

/-- Byte offset of `slot` within its 2 MiB chunk. -/
def chunkByteOffset (slot : Nat) : Nat :=
  slot * V2_NODE_BYTES

/-- Unpacked logical fields of a 16-byte v2 arena node. -/
structure PackedNode16 where
  tag : Nat
  aux : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat

/-- Raw 4 x 32-bit wire representation of a 16-byte v2 arena node. -/
structure RawNode16 where
  word0 : Nat
  word1 : Nat
  word2 : Nat
  word3 : Nat

/-- Pack logical node fields into 4 x 32-bit words (`16` bytes). -/
def packNode (n : PackedNode16) : RawNode16 :=
  { word0 := (n.tag % V2_TAG_BOUND) + (n.aux % V2_AUX_BOUND) * V2_TAG_BOUND
    word1 := n.w1 % V2_WORD32_BOUND
    word2 := n.w2 % V2_WORD32_BOUND
    word3 := n.w3 % V2_WORD32_BOUND }

/-- Unpack 4 x 32-bit words back into logical node fields. -/
def unpackNode (r : RawNode16) : PackedNode16 :=
  { tag := r.word0 % V2_TAG_BOUND
    aux := (r.word0 / V2_TAG_BOUND) % V2_AUX_BOUND
    w1 := r.word1 % V2_WORD32_BOUND
    w2 := r.word2 % V2_WORD32_BOUND
    w3 := r.word3 % V2_WORD32_BOUND }

/-- Constructive equality on `RawNode16` (0 axioms). -/
def rawNode16Eq (a b : RawNode16) : Bool :=
  (a.word0 == b.word0) &&
  (a.word1 == b.word1) &&
  (a.word2 == b.word2) &&
  (a.word3 == b.word3)

/-- Constructive equality on `PackedNode16` (0 axioms). -/
def packedNode16Eq (a b : PackedNode16) : Bool :=
  (a.tag == b.tag) &&
  (a.aux == b.aux) &&
  (a.w1 == b.w1) &&
  (a.w2 == b.w2) &&
  (a.w3 == b.w3)

/-- Constructive indexed lookup on `List` (0 axioms). -/
def v2ListGet {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => v2ListGet xs n

/-- Constructive `List.take` (0 axioms). -/
def v2ListTake {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: v2ListTake n xs

/-- Geometric chunk table growth (`x2`, capped at `V2_MAX_CHUNKS`). -/
def growChunks (cur : Nat) : Nat :=
  let doubled := cur * 2
  if Nat.ble doubled V2_MAX_CHUNKS then doubled else V2_MAX_CHUNKS

/-- Demand-grown segmented arena state.
    Committed `Env` nodes occupy `[0 .. committedId)` (immutable `omega`-graded).
    Active scratch nodes occupy `[committedId .. nextId)` (`1`-graded linear tail). -/
structure SegArena where
  numChunks : Nat
  nextId : Nat
  committedId : Nat
  nodes : List RawNode16

/-- Initial empty segmented arena with 1 pre-provisioned 2 MiB chunk. -/
def SegArena.empty : SegArena :=
  { numChunks := 1
    nextId := 0
    committedId := 0
    nodes := [] }

/-- Look up the packed 16-byte node at `id`. -/
def SegArena.get (a : SegArena) (id : Nat) : Option RawNode16 :=
  v2ListGet a.nodes id

/-- Allocate a new 16-byte node at `a.nextId`, growing the segmented chunk table
    geometrically on demand when `chunkOf a.nextId >= a.numChunks`. -/
def SegArena.alloc (a : SegArena) (node : PackedNode16) : Option (Nat × SegArena) :=
  if Nat.blt a.nextId V2_MAX_NODES then
    let needChunk := chunkOf a.nextId
    let nc := if Nat.blt needChunk a.numChunks then a.numChunks else growChunks a.numChunks
    let raw := packNode node
    some (a.nextId,
      { numChunks := nc
        nextId := a.nextId + 1
        committedId := a.committedId
        nodes := a.nodes ++ [raw] })
  else
    none

/-- Linear scan helper for hash-consing deduplication in the specification model. -/
def findRawNodeAux (target : RawNode16) : Nat → List RawNode16 → Option Nat
  | _, [] => none
  | idx, x :: xs =>
    if rawNode16Eq x target then some idx else findRawNodeAux target (idx + 1) xs

/-- Hash-consed interning: returns the existing node ID if an identical 16-byte node
    is already present in `a`, otherwise allocates a fresh slot. -/
def SegArena.intern (a : SegArena) (node : PackedNode16) : Option (Nat × SegArena) :=
  let raw := packNode node
  match findRawNodeAux raw 0 a.nodes with
  | some id => some (id, a)
  | none => a.alloc node

/-- Promote the linear scratch tail `[committedId .. nextId)` into an immutable
    `omega`-graded committed `Env` snapshot. -/
def SegArena.commitSnapshot (a : SegArena) : SegArena :=
  { numChunks := a.numChunks
    nextId := a.nextId
    committedId := a.nextId
    nodes := a.nodes }

/-- Roll back uncommitted linear scratch allocations back to `a.committedId`
    without modifying any committed node in `[0 .. a.committedId)`. -/
def SegArena.rollbackScratch (a : SegArena) : SegArena :=
  { numChunks := a.numChunks
    nextId := a.committedId
    committedId := a.committedId
    nodes := v2ListTake a.committedId a.nodes }

end Titanium.Kernel.V2
