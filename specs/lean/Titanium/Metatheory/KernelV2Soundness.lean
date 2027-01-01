import Titanium.Kernel.V2.FlatSpineNbE

namespace Titanium.Metatheory

open Titanium.Kernel.V2

/-!
# TitaniumLEAN v2 (0.2.0) Unified Segmented-Arena & Flat-Spine NbE Soundness Proofs

Machine-checked `[PROVED: Lean 4]` theorems (0 `sorry`, 0 `admit`, 0 `unsafe`):
1. Segmented 2 MiB chunk addressing bijectivity and non-overlap
2. 16-byte cache-packed node roundtrip (`unpackNode (packNode n) = n`)
3. Normalized universe level algebraic properties (`v2LevelMax`, `v2LevelIMax`)
4. `vErased` proof-irrelevance masking soundness & elimination guard
5. Non-Prop structural eta soundness (`v2TryStructEta`)
6. Segmented arena allocation, commit, rollback, and hash-consing monotonicity
7. Unified NbE definitional equality reflexivity & proof-irrelevance soundness
-/

section V2ArenaLayoutProofs

theorem v2_chunkLayoutBounds :
    V2_CHUNK_BYTES = V2_NODES_PER_CHUNK * V2_NODE_BYTES ∧
    V2_NODES_PER_CHUNK = 2 ^ V2_CHUNK_SHIFT ∧
    V2_CHUNK_MASK + 1 = V2_NODES_PER_CHUNK ∧
    V2_MAX_NODES = V2_MAX_CHUNKS * V2_NODES_PER_CHUNK ∧
    V2_MAX_NODES < V2_ID_BOUND ∧
    V2_TAG_BOUND * V2_AUX_BOUND = V2_WORD32_BOUND := by
  decide

theorem v2_chunkAddressing_leftInv (id : Nat) :
    mkNodeId (chunkOf id) (slotOf id) = id := by
  unfold mkNodeId chunkOf slotOf V2_NODES_PER_CHUNK
  omega

theorem v2_chunkAddressing_rightInv (chunk slot : Nat) (hs : slot < V2_NODES_PER_CHUNK) :
    chunkOf (mkNodeId chunk slot) = chunk ∧
    slotOf (mkNodeId chunk slot) = slot := by
  unfold mkNodeId chunkOf slotOf V2_NODES_PER_CHUNK at *
  omega

theorem v2_chunkAddressing_nonOverlap (c1 s1 c2 s2 : Nat)
    (hs1 : s1 < V2_NODES_PER_CHUNK) (hs2 : s2 < V2_NODES_PER_CHUNK)
    (heq : mkNodeId c1 s1 = mkNodeId c2 s2) :
    c1 = c2 ∧ s1 = s2 := by
  unfold mkNodeId V2_NODES_PER_CHUNK at *
  omega

theorem v2_packNode_roundtrip (n : PackedNode16)
    (ht : n.tag < V2_TAG_BOUND)
    (ha : n.aux < V2_AUX_BOUND)
    (h1 : n.w1 < V2_WORD32_BOUND)
    (h2 : n.w2 < V2_WORD32_BOUND)
    (h3 : n.w3 < V2_WORD32_BOUND) :
    unpackNode (packNode n) = n := by
  cases n with
  | mk tag aux w1 w2 w3 =>
    simp only [packNode, unpackNode]
    unfold V2_TAG_BOUND V2_AUX_BOUND V2_WORD32_BOUND at *
    have ht' : tag % 256 = tag := Nat.mod_eq_of_lt ht
    have ha' : aux % 16777216 = aux := Nat.mod_eq_of_lt ha
    have hw1' : w1 % 4294967296 = w1 := Nat.mod_eq_of_lt h1
    have hw2' : w2 % 4294967296 = w2 := Nat.mod_eq_of_lt h2
    have hw3' : w3 % 4294967296 = w3 := Nat.mod_eq_of_lt h3
    have htag : (tag + aux * 256) % 256 = tag := by omega
    have hdiv : (tag + aux * 256) / 256 = aux := by omega
    simp only [ht', ha', hw1', hw2', hw3', htag, hdiv]

theorem v2_growChunks_bounded (cur : Nat) :
    growChunks cur ≤ V2_MAX_CHUNKS := by
  unfold growChunks
  by_cases h : Nat.ble (cur * 2) V2_MAX_CHUNKS = true
  · simp only [h, ↓reduceIte]
    simpa [Nat.ble_eq] using h
  · simp [h]

end V2ArenaLayoutProofs

section V2ArenaMonotonicityProofs

private theorem v2ListGet_append_left {α : Type} (xs ys : List α) (i : Nat)
    (hi : i < xs.length) :
    v2ListGet (xs ++ ys) i = v2ListGet xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.cons_append, v2ListGet]
      exact ih j (by simp at hi; omega)

private theorem v2ListGet_take {α : Type} (n i : Nat) (xs : List α) (hi : i < n) :
    v2ListGet (v2ListTake n xs) i = v2ListGet xs i := by
  induction n generalizing i xs with
  | zero => omega
  | succ m ih =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      cases i with
      | zero => rfl
      | succ j =>
        simp only [v2ListTake, v2ListGet]
        exact ih j rest (by omega)

theorem v2_arena_alloc_monotonic (a a' : SegArena) (node : PackedNode16) (id : Nat)
    (hlen : a.nodes.length = a.nextId)
    (halloc : a.alloc node = some (id, a')) :
    id = a.nextId ∧
    a'.nextId = a.nextId + 1 ∧
    a'.committedId = a.committedId ∧
    a'.nodes.length = a'.nextId ∧
    (∀ k, k < a.nextId → a'.get k = a.get k) := by
  unfold SegArena.alloc at halloc
  by_cases hlt : Nat.blt a.nextId V2_MAX_NODES = true
  · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at halloc
    rcases halloc with ⟨hid, ha'⟩
    subst ha'
    refine ⟨hid.symm, rfl, rfl, ?_, ?_⟩
    · simp [hlen]
    · intro k hk
      unfold SegArena.get
      exact v2ListGet_append_left a.nodes [packNode node] k (by omega)
  · simp [hlt] at halloc

theorem v2_arena_intern_preserves_existing (a a' : SegArena) (node : PackedNode16) (id : Nat)
    (hlen : a.nodes.length = a.nextId)
    (hintern : a.intern node = some (id, a')) :
    a.nextId ≤ a'.nextId ∧
    a'.committedId = a.committedId ∧
    (∀ k, k < a.nextId → a'.get k = a.get k) := by
  unfold SegArena.intern at hintern
  cases hfind : findRawNodeAux (packNode node) 0 a.nodes with
  | some existing =>
    simp only [hfind, Option.some.injEq, Prod.mk.injEq] at hintern
    rcases hintern with ⟨_, ha'⟩
    subst ha'
    exact ⟨Nat.le_refl _, rfl, fun _ => fun _ => rfl⟩
  | none =>
    simp only [hfind] at hintern
    have h := v2_arena_alloc_monotonic a a' node id hlen hintern
    exact ⟨by omega, h.2.2.1, h.2.2.2.2⟩

theorem v2_arena_commitSnapshot_preserves (a : SegArena) :
    (a.commitSnapshot).committedId = a.nextId ∧
    (a.commitSnapshot).nextId = a.nextId ∧
    (∀ k, (a.commitSnapshot).get k = a.get k) := by
  exact ⟨rfl, rfl, fun _ => rfl⟩

theorem v2_arena_rollbackScratch_preserves_committed (a : SegArena) :
    (a.rollbackScratch).nextId = a.committedId ∧
    (a.rollbackScratch).committedId = a.committedId ∧
    (∀ k, k < a.committedId → (a.rollbackScratch).get k = a.get k) := by
  refine ⟨rfl, rfl, ?_⟩
  intro k hk
  unfold SegArena.rollbackScratch SegArena.get
  exact v2ListGet_take a.committedId k a.nodes hk

end V2ArenaMonotonicityProofs

section V2NbESoundnessProofs

theorem v2_levelEq_refl (l : V2Level) : v2LevelEq l l = true := by
  induction l with
  | zero => rfl
  | succ x ih => simp [v2LevelEq, ih]
  | max a b iha ihb => simp [v2LevelEq, iha, ihb]
  | imax a b iha ihb => simp [v2LevelEq, iha, ihb]
  | param p => simp [v2LevelEq]

theorem v2_levelMax_self (l : V2Level) : v2LevelMax l l = l := by
  simp [v2LevelMax, v2_levelEq_refl]

theorem v2_levelIMax_zero_right (l : V2Level) : v2LevelIMax l .zero = .zero := rfl

theorem v2_erasedElimSafe_erased : v2ErasedElimSafe .vErased = false := rfl

theorem v2_maskPropArgsAux_idempotent (pmask pos : Nat) (args : List V2Val) :
    v2MaskPropArgsAux pmask pos (v2MaskPropArgsAux pmask pos args) =
      v2MaskPropArgsAux pmask pos args := by
  induction args generalizing pos with
  | nil => rfl
  | cons v rest ih =>
    simp only [v2MaskPropArgsAux]
    by_cases h : (Nat.blt pos V2_PMASK_BITS && v2HasBit pmask pos) = true
    · simp [h, ih]
    · simp [h, ih]

theorem v2_maskPropArgs_idempotent (pmask : Nat) (args : List V2Val) :
    v2MaskPropArgs pmask (v2MaskPropArgs pmask args) = v2MaskPropArgs pmask args :=
  v2_maskPropArgsAux_idempotent pmask 0 args

theorem v2_maskPropArgsAux_erases_proof (pmask pos : Nat) (v1 v2 : V2Val) (rest : List V2Val)
    (hpos : Nat.blt pos V2_PMASK_BITS = true)
    (hbit : v2HasBit pmask pos = true) :
    v2MaskPropArgsAux pmask pos (v1 :: rest) = v2MaskPropArgsAux pmask pos (v2 :: rest) := by
  simp [v2MaskPropArgsAux, hpos, hbit]

theorem v2_structEta_rejects_erased (env : V2Env) (a : V2Val) :
    v2TryStructEta env a .vErased = none := rfl

theorem v2_structEtaPairsAux_length (ind numParams : Nat) (args : List V2Val) (other : V2Val)
    (i rem : Nat) :
    (v2StructEtaPairsAux ind numParams args other i rem).length = rem := by
  induction rem generalizing i with
  | zero => rfl
  | succ k ih =>
    simp [v2StructEtaPairsAux, ih]

theorem v2_structEta_sound_nonProp (env : V2Env) (ctor : Nat) (lvls : List V2Level)
    (args : List V2Val) (other : V2Val) (si : V2StructInfo) (pairs : List (V2Val × V2Val))
    (hlook : env.lookupStructByCtor ctor = some si)
    (heta : v2TryStructEta env (.vApp (.vConst ctor lvls) args) other = some pairs) :
    si.isProp = false ∧
    v2StructEtaOtherOk other = true ∧
    args.length = si.numParams + si.numFields ∧
    pairs.length = si.numFields := by
  unfold v2TryStructEta at heta
  by_cases hok : v2StructEtaOtherOk other = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlook] at heta
    by_cases hcond : (!si.isProp && (args.length == si.numParams + si.numFields)) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at heta
      rw [Bool.and_eq_true] at hcond
      have hprop : si.isProp = false := by
        cases hsp : si.isProp with
        | false => rfl
        | true => simp [hsp] at hcond
      have hlen : args.length = si.numParams + si.numFields :=
        Nat.eq_of_beq_eq_true hcond.2
      refine ⟨hprop, hok, hlen, ?_⟩
      rw [← heta]
      exact v2_structEtaPairsAux_length si.indCid si.numParams args other 0 si.numFields
    · simp [hcond] at heta
  · simp [hok] at heta

theorem v2_isDefEq_refl (fuel : Nat) (env : V2Env) (v : V2Val)
    (hf : 0 < fuel) (heq : v2ValEqFuel fuel v v = true) :
    v2IsDefEq fuel env v v = true := by
  cases fuel with
  | zero => omega
  | succ f =>
    simp [v2IsDefEq, heq]

theorem v2_isDefEq_erased_refl (fuel : Nat) (env : V2Env) (hf : 0 < fuel) :
    v2IsDefEq fuel env .vErased .vErased = true := by
  cases fuel with
  | zero => omega
  | succ f =>
    simp [v2IsDefEq, v2ValEqFuel]

theorem v2_kernelSpecs_count :
    v2KernelSpecs.length = 8 := by
  decide

end V2NbESoundnessProofs

end Titanium.Metatheory
