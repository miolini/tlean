import Titanium.Kernel.WhnfThunk

namespace Titanium.Metatheory

open Titanium.Kernel

/-!
# Wave 13-2 Metatheory Soundness Proofs (`WhnfThunkSoundness`)

Proves:
1. `packThunk_injective`, `unpackThunk_packThunk`, `isThunk_canonical_disjoint`:
   bit 63 (`THUNK_BIT = 2^63`) cleanly separates canonical `ExprId`s (`< 2^63`)
   from tagged lazy thunks `(1 << 63) | (envHandle << 32) | rawExpr`, and decoding
   recovers the exact `(envHandle, rawExpr)`.
2. `thunkForce_preserves_semantics` plus `sp_env` de Bruijn substitution laws
   (`expr_instantiate_instantiateMany`, `whnfEnvStep_app_denote`):
   forcing a thunk under `envHandle` and writing its canonical WHNF into the in-place
   call-by-need memo slot produces the exact same canonical expression as eager
   `Expr.instantiateMany` (`e_many`) + `whnf`, while preserving memo soundness and
   preventing fuel-exhausted poisoning.
3. `unusedSpineArg_skip_sound` (covering `Lam`, `Proj`, and `Rec`):
   when `reduceRec`, `Proj`, or `Lam` discards a spine argument, skipping
   materialization of its tagged thunk yields the identical result as materializing
   it first.
4. `l2ScratchWhnf_noPoisoning`:
   committed `e < WHNF_E_SCRATCH_BASE` routes to `OFF_STREAM_WH`, and a fuel-exhausted
   reduction (`trips > 0`), stale `K_SCRATCH_GEN`, or tagged thunk is never stored or
   returned as a cached complete L2 scratch WHNF.
5. `whnfThunkArena_disjoint` and `whnfThunkArena_indexDisjoint`:
   pairwise disjointness of all `WhnfThunk` sub-arenas inside `[300M .. 332M)`,
   leaving `[332M .. 360M)` untouched.
-/

/-! ## 1. Tagged 64-bit Spine/Env Word Injectivity and Disjointness -/

private theorem nat_ble_false_of_gt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true =>
    have hle : a ≤ b := Nat.ble_eq.mp hb
    omega

private theorem nat_blt_false_of_le {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true =>
    have hlt : a < b := Nat.blt_eq.mp hb
    omega

/-- Packing `(envHandle, rawExpr)` into a bit-63 tagged thunk word is injective
    on 32-bit `rawExpr` values. -/
theorem packThunk_injective (env1 env2 raw1 raw2 : Nat)
    (hr1 : raw1 < THUNK_EXPR_BOUND) (hr2 : raw2 < THUNK_EXPR_BOUND)
    (heq : packThunk env1 raw1 = packThunk env2 raw2) :
    env1 = env2 ∧ raw1 = raw2 := by
  dsimp [packThunk, THUNK_BIT, THUNK_EXPR_BOUND] at *
  omega

/-- Decoding a packed tagged lazy thunk recovers the exact `(envHandle, rawExpr)`
    and fits strictly below `2^64`. -/
theorem unpackThunk_packThunk (envHandle rawExpr : Nat)
    (he : envHandle < THUNK_ENV_BOUND) (hr : rawExpr < THUNK_EXPR_BOUND) :
    unpackThunk (packThunk envHandle rawExpr) = (envHandle, rawExpr) ∧
      packThunk envHandle rawExpr < THUNK_U64_BOUND := by
  dsimp [unpackThunk, unpackThunkEnv, unpackThunkExpr, packThunk,
         THUNK_BIT, THUNK_EXPR_BOUND, THUNK_ENV_BOUND, THUNK_U64_BOUND] at *
  have h1 : (9223372036854775808 + envHandle * 4294967296 + rawExpr - 9223372036854775808) /
      4294967296 = envHandle := by omega
  have h2 : (9223372036854775808 + envHandle * 4294967296 + rawExpr - 9223372036854775808) %
      4294967296 = rawExpr := by omega
  constructor
  · exact Prod.ext h1 h2
  · omega

/-- Bit 63 (`THUNK_BIT = 2^63`) strictly separates every canonical `ExprId < 2^63`
    from every tagged lazy thunk word `packThunk envHandle rawExpr`. -/
theorem isThunk_canonical_disjoint (exprId envHandle rawExpr : Nat)
    (hc : exprId < THUNK_BIT) :
    isCanonicalWord exprId = true ∧
    isThunkWord exprId = false ∧
    isThunkWord (packThunk envHandle rawExpr) = true ∧
    isCanonicalWord (packThunk envHandle rawExpr) = false ∧
    packThunk envHandle rawExpr ≠ exprId := by
  dsimp [isCanonicalWord, isThunkWord, packThunk, THUNK_BIT, THUNK_EXPR_BOUND] at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.blt_eq.mpr hc
  · exact nat_ble_false_of_gt hc
  · exact Nat.ble_eq.mpr (by omega)
  · exact nat_blt_false_of_le (by omega)
  · omega

/-! ## 2. Constructive List Helper Bridges -/

private theorem thunkListGet_append_left {α : Type} (xs ys : List α) (i : Nat)
    (hi : i < xs.length) :
    thunkListGet (xs ++ ys) i = thunkListGet xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.cons_append, thunkListGet]
      exact ih i' (by simpa using hi)

private theorem thunkListGet_append_right {α : Type} (xs ys : List α) (i : Nat) :
    thunkListGet (xs ++ ys) (xs.length + i) = thunkListGet ys i := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons]
    have h : rest.length + 1 + i = (rest.length + i) + 1 := by omega
    rw [h]
    exact ih

private theorem thunkListSet_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (thunkListSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' => simp [thunkListSet, ih]

private theorem thunkListGet_set_eq {α : Type} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    thunkListGet (thunkListSet xs i v) i = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [thunkListSet, thunkListGet]
      exact ih i' (by simpa using hi)

private theorem thunkListGet_set_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hne : i ≠ j) :
    thunkListGet (thunkListSet xs i v) j = thunkListGet xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [thunkListSet, thunkListGet]
        exact ih i' j' (by omega)

private theorem thunkListReplicate_length {α : Type} (n : Nat) (v : α) :
    (thunkListReplicate n v).length = n := by
  induction n with
  | zero => rfl
  | succ n' ih => simp [thunkListReplicate, ih]

private theorem thunkListMap_eq_map {α β : Type} (f : α → β) (xs : List α) :
    thunkListMap f xs = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [thunkListMap, ih]

private theorem thunkListTake_eq_listTake (n : Nat) (xs : List Expr) :
    thunkListTake n xs = listTake n xs := by
  induction xs generalizing n with
  | nil =>
    cases n <;> rfl
  | cons x rest ih =>
    cases n with
    | zero => rfl
    | succ n' => simp [thunkListTake, listTake, ih]

private theorem thunkListDrop_eq_listDrop (n : Nat) (xs : List Expr) :
    thunkListDrop n xs = listDrop n xs := by
  induction xs generalizing n with
  | nil =>
    cases n <;> rfl
  | cons x rest ih =>
    cases n with
    | zero => rfl
    | succ n' => simp [thunkListDrop, listDrop, ih]

private theorem thunkListGet_eq_listGetOpt (xs : List Expr) (i : Nat) :
    thunkListGet xs i = listGetOpt xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' => simp [thunkListGet, listGetOpt, ih]

private theorem thunkListGet_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    thunkListGet (thunkListMap f xs) i = (thunkListGet xs i).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' => simp [thunkListMap, thunkListGet, ih]

private theorem thunkListTake_map {α β : Type} (f : α → β) (n : Nat) (xs : List α) :
    thunkListTake n (thunkListMap f xs) = thunkListMap f (thunkListTake n xs) := by
  induction xs generalizing n with
  | nil =>
    cases n <;> rfl
  | cons x rest ih =>
    cases n with
    | zero => rfl
    | succ n' => simp [thunkListTake, thunkListMap, ih]

private theorem thunkListDrop_map {α β : Type} (f : α → β) (n : Nat) (xs : List α) :
    thunkListDrop n (thunkListMap f xs) = thunkListMap f (thunkListDrop n xs) := by
  induction xs generalizing n with
  | nil =>
    cases n <;> rfl
  | cons x rest ih =>
    cases n with
    | zero => rfl
    | succ n' => simp [thunkListDrop, thunkListMap, ih]

private theorem thunkListMap_append {α β : Type} (f : α → β) (xs ys : List α) :
    thunkListMap f (xs ++ ys) = thunkListMap f xs ++ thunkListMap f ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [thunkListMap, ih]

private theorem thunkListGet_lt_length {α : Type} (xs : List α) (i : Nat) (v : α)
    (h : thunkListGet xs i = some v) : i < xs.length := by
  induction xs generalizing i with
  | nil => simp [thunkListGet] at h
  | cons x rest ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [thunkListGet] at h
      have := ih i' h
      simp; omega

/-! ## 3. Pool Well-Formedness, Call-by-Need Memo Soundness, and `thunkForce_preserves_semantics` -/

/-- Structural well-formedness of a bump-allocated `WhnfEnvPool`:
    1. `vals` and `memos` have identical length (1-to-1 parallel arrays).
    2. Every allocated handle `h` has `memoBase = base` and `base + len <= vals.length`.
    3. Distinct handles occupy strictly non-overlapping slices in monotonic bump order. -/
def PoolWellFormed (pool : WhnfEnvPool) : Prop :=
  pool.vals.length = pool.memos.length ∧
  (∀ h m, pool.lookupMeta h = some m →
    h < pool.metas.length ∧ m.memoBase = m.base ∧ m.base + m.len ≤ pool.vals.length) ∧
  (∀ h1 h2 m1 m2, pool.lookupMeta h1 = some m1 → pool.lookupMeta h2 = some m2 →
    h1 < h2 → m1.base + m1.len ≤ m2.base)

/-- Semantic soundness invariant on `OFF_WENV_MEMO`: every populated in-place
    call-by-need memo entry equals `whnf whFuel env (materializeSlot pool matFuel slot)`
    for its corresponding snapshot slot. -/
def PoolMemoSound (env : Env) (whFuel matFuel : Nat) (pool : WhnfEnvPool) : Prop :=
  ∀ h idx cached,
    pool.readMemo h idx = some cached →
    ∃ slot, pool.readSlot h idx = some slot ∧
      cached = whnf whFuel env (materializeSlot pool matFuel slot)

private theorem writeMemo_vals (pool : WhnfEnvPool) (h bvarIdx : Nat) (v : Expr) :
    (pool.writeMemo h bvarIdx v).vals = pool.vals := by
  unfold WhnfEnvPool.writeMemo
  cases pool.lookupMeta h with
  | none => rfl
  | some m =>
    dsimp only
    cases m.memoIndex bvarIdx with
    | none => rfl
    | some _ => rfl

private theorem writeMemo_metas (pool : WhnfEnvPool) (h bvarIdx : Nat) (v : Expr) :
    (pool.writeMemo h bvarIdx v).metas = pool.metas := by
  unfold WhnfEnvPool.writeMemo
  cases pool.lookupMeta h with
  | none => rfl
  | some m =>
    dsimp only
    cases m.memoIndex bvarIdx with
    | none => rfl
    | some _ => rfl

/-- `materializeSlot` depends only on `vals` and `metas`, never on `memos`. -/
theorem materializeSlot_vals_metas_eq (pool1 pool2 : WhnfEnvPool)
    (hv : pool1.vals = pool2.vals) (hm : pool1.metas = pool2.metas) :
    ∀ (fuel : Nat) (slot : ThunkSlot),
      materializeSlot pool1 fuel slot = materializeSlot pool2 fuel slot := by
  intro fuel
  induction fuel with
  | zero =>
    intro slot
    cases slot <;> rfl
  | succ fuel' ih =>
    intro slot
    cases slot with
    | canonical e => rfl
    | thunk envHandle rawExpr =>
      simp only [materializeSlot, WhnfEnvPool.lookupMeta, hm, hv]
      cases hget : thunkListGet pool2.metas envHandle with
      | none => rfl
      | some m =>
        dsimp only
        have hmap : ∀ xs,
            thunkListMap (materializeSlot pool1 fuel') xs =
            thunkListMap (materializeSlot pool2 fuel') xs := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x rest ihx => simp [thunkListMap, ih x, ihx]
        rw [hmap]

/-- Writing an in-place call-by-need memo slot leaves `materializeSlot` and
    `materializeThunk` strictly unchanged for every thunk. -/
theorem materializeSlot_writeMemo (pool : WhnfEnvPool) (h bvarIdx : Nat) (v : Expr)
    (fuel : Nat) (slot : ThunkSlot) :
    materializeSlot (pool.writeMemo h bvarIdx v) fuel slot =
      materializeSlot pool fuel slot :=
  materializeSlot_vals_metas_eq (pool.writeMemo h bvarIdx v) pool
    (writeMemo_vals pool h bvarIdx v) (writeMemo_metas pool h bvarIdx v) fuel slot

theorem poolWellFormed_empty : PoolWellFormed WhnfEnvPool.empty := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h m hm
    simp [WhnfEnvPool.empty, WhnfEnvPool.lookupMeta, thunkListGet] at hm
  · intro h1 h2 m1 m2 hm1
    simp [WhnfEnvPool.empty, WhnfEnvPool.lookupMeta, thunkListGet] at hm1

theorem poolWellFormed_snapshot (pool : WhnfEnvPool) (workC : List ThunkSlot)
    (hwf : PoolWellFormed pool) :
    PoolWellFormed (pool.snapshot workC).1 := by
  obtain ⟨hlen, hmeta, hdisj⟩ := hwf
  simp only [WhnfEnvPool.snapshot]
  refine ⟨?_, ?_, ?_⟩
  · simp [List.length_append, hlen, thunkListReplicate_length]
  · intro h m hm
    simp only [WhnfEnvPool.lookupMeta] at hm
    by_cases hlt : h < pool.metas.length
    · rw [thunkListGet_append_left pool.metas _ h hlt] at hm
      obtain ⟨h1, h2, h3⟩ := hmeta h m hm
      refine ⟨?_, h2, ?_⟩
      · simp [List.length_append]; omega
      · simp [List.length_append]; omega
    · have hlt2 := thunkListGet_lt_length _ _ _ hm
      simp [List.length_append] at hlt2
      have heq : h = pool.metas.length := by omega
      subst heq
      have hget : thunkListGet (pool.metas ++ [{ base := pool.vals.length, len := workC.length, memoBase := pool.memos.length }]) pool.metas.length =
          some { base := pool.vals.length, len := workC.length, memoBase := pool.memos.length } := by
        simpa [thunkListGet] using
          thunkListGet_append_right pool.metas
            [{ base := pool.vals.length, len := workC.length, memoBase := pool.memos.length }] 0
      rw [hget] at hm
      injection hm with hmEq
      subst hmEq
      refine ⟨?_, hlen.symm, ?_⟩
      · simp [List.length_append]
      · simp [List.length_append]
  · intro h1 h2 m1 m2 hm1 hm2 hlt12
    simp only [WhnfEnvPool.lookupMeta] at hm1 hm2
    have hlt2 := thunkListGet_lt_length _ _ _ hm2
    simp [List.length_append] at hlt2
    have hlt1 : h1 < pool.metas.length := by omega
    rw [thunkListGet_append_left pool.metas _ h1 hlt1] at hm1
    by_cases h2old : h2 < pool.metas.length
    · rw [thunkListGet_append_left pool.metas _ h2 h2old] at hm2
      exact hdisj h1 h2 m1 m2 hm1 hm2 hlt12
    · have heq : h2 = pool.metas.length := by omega
      subst heq
      have hget : thunkListGet (pool.metas ++ [{ base := pool.vals.length, len := workC.length, memoBase := pool.memos.length }]) pool.metas.length =
          some { base := pool.vals.length, len := workC.length, memoBase := pool.memos.length } := by
        simpa [thunkListGet] using
          thunkListGet_append_right pool.metas
            [{ base := pool.vals.length, len := workC.length, memoBase := pool.memos.length }] 0
      rw [hget] at hm2
      injection hm2 with hm2Eq
      subst hm2Eq
      exact (hmeta h1 m1 hm1).2.2

theorem poolWellFormed_writeMemo (pool : WhnfEnvPool) (h bvarIdx : Nat) (v : Expr)
    (hwf : PoolWellFormed pool) :
    PoolWellFormed (pool.writeMemo h bvarIdx v) := by
  unfold WhnfEnvPool.writeMemo
  cases pool.lookupMeta h with
  | none => exact hwf
  | some m =>
    dsimp only
    cases m.memoIndex bvarIdx with
    | none => exact hwf
    | some idx =>
      dsimp only
      obtain ⟨hlen, hmeta, hdisj⟩ := hwf
      refine ⟨?_, hmeta, hdisj⟩
      simp [thunkListSet_length, hlen]

/-- In a well-formed pool, physical memo indices are globally injective on valid `(h, idx)` pairs. -/
private theorem pool_memoIndex_injective (pool : WhnfEnvPool) (hwf : PoolWellFormed pool)
    (h1 h2 idx1 idx2 : Nat) (m1 m2 : WhnfEnvMeta) (p1 p2 : Nat)
    (hm1 : pool.lookupMeta h1 = some m1) (hm2 : pool.lookupMeta h2 = some m2)
    (hp1 : m1.memoIndex idx1 = some p1) (hp2 : m2.memoIndex idx2 = some p2)
    (hpeq : p1 = p2) :
    h1 = h2 ∧ idx1 = idx2 := by
  obtain ⟨_, hmeta, hdisj⟩ := hwf
  unfold WhnfEnvMeta.memoIndex at hp1 hp2
  split at hp1
  · rename_i hlt1
    split at hp2
    · rename_i hlt2
      have hlt1' : idx1 < m1.len := Nat.blt_eq.mp hlt1
      have hlt2' : idx2 < m2.len := Nat.blt_eq.mp hlt2
      injection hp1 with hp1Eq
      injection hp2 with hp2Eq
      have hb1 := (hmeta h1 m1 hm1).2.1
      have hb2 := (hmeta h2 m2 hm2).2.1
      by_cases hh : h1 = h2
      · subst hh
        rw [hm1] at hm2
        injection hm2 with hmEq
        subst hmEq
        exact ⟨rfl, by omega⟩
      · have hord : h1 < h2 ∨ h2 < h1 := by omega
        rcases hord with h12 | h21
        · have hd := hdisj h1 h2 m1 m2 hm1 hm2 h12
          omega
        · have hd := hdisj h2 h1 m2 m1 hm2 hm1 h21
          omega
    · simp at hp2
  · simp at hp1

/-- Reading back the exact slot written by `writeMemo` returns `some v`. -/
theorem readMemo_writeMemo_same (pool : WhnfEnvPool) (hwf : PoolWellFormed pool)
    (h bvarIdx : Nat) (m : WhnfEnvMeta) (v : Expr)
    (hm : pool.lookupMeta h = some m) (hidx : bvarIdx < m.len) :
    (pool.writeMemo h bvarIdx v).readMemo h bvarIdx = some v := by
  obtain ⟨hlen, hmeta, _⟩ := hwf
  have hb := (hmeta h m hm).2.1
  have hbound := (hmeta h m hm).2.2
  have hmi : m.memoIndex bvarIdx = some (m.memoBase + (m.len - 1 - bvarIdx)) := by
    simp [WhnfEnvMeta.memoIndex, Nat.blt_eq, hidx]
  simp only [WhnfEnvPool.writeMemo, hm, hmi, WhnfEnvPool.readMemo]
  have hm' : WhnfEnvPool.lookupMeta
      { vals := pool.vals
      , memos := thunkListSet pool.memos (m.memoBase + (m.len - 1 - bvarIdx)) (some v)
      , metas := pool.metas } h = some m := hm
  rw [hm']
  dsimp only
  rw [hmi]
  dsimp only
  rw [thunkListGet_set_eq]
  omega

/-- Reading a different `(h', idx')` after `writeMemo h idx v` is unchanged. -/
theorem readMemo_writeMemo_other (pool : WhnfEnvPool) (hwf : PoolWellFormed pool)
    (h bvarIdx h' bvarIdx' : Nat) (v : Expr)
    (hne : h ≠ h' ∨ bvarIdx ≠ bvarIdx') :
    (pool.writeMemo h bvarIdx v).readMemo h' bvarIdx' = pool.readMemo h' bvarIdx' := by
  unfold WhnfEnvPool.writeMemo
  cases hm : pool.lookupMeta h with
  | none => rfl
  | some m =>
    dsimp only
    cases hmi : m.memoIndex bvarIdx with
    | none => rfl
    | some p =>
      dsimp only
      unfold WhnfEnvPool.readMemo WhnfEnvPool.lookupMeta
      cases hm' : thunkListGet pool.metas h' with
      | none => rfl
      | some m' =>
        dsimp only
        cases hmi' : m'.memoIndex bvarIdx' with
        | none => rfl
        | some p' =>
          dsimp only
          have hpne : p ≠ p' := by
            intro hpeq
            have ⟨hh, hi⟩ := pool_memoIndex_injective pool hwf h h' bvarIdx bvarIdx' m m' p p'
              hm hm' hmi hmi' hpeq
            rcases hne with h1 | h2
            · exact h1 hh
            · exact h2 hi
          rw [thunkListGet_set_ne pool.memos p p' (some v) hpne]

/-- Soundness of forcing a thunk under `envHandle` with in-place call-by-need memoization:
    1. Returns the exact same canonical expression as eager `e_many` (`materializeSlot`) + `whnf`.
    2. Preserves `PoolWellFormed` and `PoolMemoSound`.
    3. When `tripsDelta = 0`, populates the in-place memo slot so subsequent forces read
       the cached value directly without re-reducing.
    4. When `tripsDelta > 0`, leaves `pool` strictly unchanged (no poisoned memo). -/
theorem thunkForce_preserves_semantics (env : Env) (whFuel matFuel tripsDelta : Nat)
    (pool : WhnfEnvPool) (h bvarIdx : Nat) (m : WhnfEnvMeta) (slot : ThunkSlot)
    (hwf : PoolWellFormed pool)
    (hsound : PoolMemoSound env whFuel matFuel pool)
    (hm : pool.lookupMeta h = some m)
    (hidx : bvarIdx < m.len)
    (hslot : pool.readSlot h bvarIdx = some slot) :
    ∃ res pool',
      forcePoolSlot env whFuel matFuel tripsDelta pool h bvarIdx = some (res, pool') ∧
      res = whnf whFuel env (materializeSlot pool matFuel slot) ∧
      PoolWellFormed pool' ∧
      PoolMemoSound env whFuel matFuel pool' ∧
      (tripsDelta = 0 →
        pool'.readMemo h bvarIdx = some res ∧
        forcePoolSlot env whFuel matFuel 0 pool' h bvarIdx = some (res, pool')) ∧
      (0 < tripsDelta → pool' = pool) := by
  cases hrm : pool.readMemo h bvarIdx with
  | some cached =>
    obtain ⟨slot', hslot', heq⟩ := hsound h bvarIdx cached hrm
    rw [hslot] at hslot'
    injection hslot' with hsEq
    subst hsEq
    refine ⟨cached, pool, ?_, heq, hwf, hsound, ?_, fun _ => rfl⟩
    · simp [forcePoolSlot, hrm]
    · intro _
      refine ⟨hrm, ?_⟩
      simp [forcePoolSlot, hrm]
  | none =>
    let res := whnf whFuel env (materializeSlot pool matFuel slot)
    by_cases ht : tripsDelta = 0
    · subst ht
      let pool' := pool.writeMemo h bvarIdx res
      have hwf' : PoolWellFormed pool' := poolWellFormed_writeMemo pool h bvarIdx res hwf
      have hrm' : pool'.readMemo h bvarIdx = some res :=
        readMemo_writeMemo_same pool hwf h bvarIdx m res hm hidx
      have hv : pool'.vals = pool.vals := writeMemo_vals pool h bvarIdx res
      have hmt : pool'.metas = pool.metas := writeMemo_metas pool h bvarIdx res
      have hsound' : PoolMemoSound env whFuel matFuel pool' := by
        intro h' idx' c' hread'
        by_cases hsame : h = h' ∧ bvarIdx = idx'
        · obtain ⟨rfl, rfl⟩ := hsame
          rw [hrm'] at hread'
          injection hread' with hcEq
          subst hcEq
          refine ⟨slot, ?_, ?_⟩
          · simpa [WhnfEnvPool.readSlot, WhnfEnvPool.lookupMeta, hv, hmt] using hslot
          · rw [materializeSlot_writeMemo]
        · have hne : h ≠ h' ∨ bvarIdx ≠ idx' := by
            by_cases hh : h = h'
            · right; intro hi; exact hsame ⟨hh, hi⟩
            · left; exact hh
          rw [readMemo_writeMemo_other pool hwf h bvarIdx h' idx' res hne] at hread'
          obtain ⟨sl', hsl', hceq⟩ := hsound h' idx' c' hread'
          refine ⟨sl', ?_, ?_⟩
          · simpa [WhnfEnvPool.readSlot, WhnfEnvPool.lookupMeta, hv, hmt] using hsl'
          · rw [materializeSlot_writeMemo]
            exact hceq
      refine ⟨res, pool', ?_, rfl, hwf', hsound', ?_, fun hlt => by omega⟩
      · simp [forcePoolSlot, hrm, hslot, res, pool']
      · intro _
        refine ⟨hrm', ?_⟩
        simp [forcePoolSlot, hrm']
    · have hbeq : (tripsDelta == 0) = false := beq_false_of_ne ht
      refine ⟨res, pool, ?_, rfl, hwf, hsound, fun h0 => absurd h0 ht, fun _ => rfl⟩
      simp [forcePoolSlot, hrm, hslot, hbeq, res]

/-! ## 4. Exact De Bruijn Substitution Laws for `whnfEnvStep` (`App`, `Lam`, `LetE`) -/

/-- Instantiating at `depth` immediately cancels lifting by `1` at `depth`. -/
theorem expr_instantiate_lift_one (val : Expr) (depth : Nat) (e : Expr) :
    Expr.instantiate val depth (Expr.lift 1 depth e) = e := by
  induction e generalizing depth with
  | bvar idx =>
    simp only [Expr.lift]
    by_cases hlt : idx < depth
    · simp [hlt, Expr.instantiate]
    · have h1 : ¬ (idx + 1 < depth) := by omega
      have h2 : (idx + 1 == depth) = false := beq_false_of_ne (by omega)
      simp [hlt, h1, h2, Expr.instantiate]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ih1 ih2 => simp [Expr.lift, Expr.instantiate, ih1 depth, ih2 depth]
  | lam t b ih1 ih2 => simp [Expr.lift, Expr.instantiate, ih1 depth, ih2 (depth + 1)]
  | forallE t b ih1 ih2 => simp [Expr.lift, Expr.instantiate, ih1 depth, ih2 (depth + 1)]
  | letE t v b ih1 ih2 ih3 =>
    simp [Expr.lift, Expr.instantiate, ih1 depth, ih2 depth, ih3 (depth + 1)]
  | lit _ => rfl
  | proj s i e ih => simp [Expr.lift, Expr.instantiate, ih depth]

private theorem lift_succ_split (depth c : Nat) (x : Expr) :
    Expr.lift (depth + 1) c x = Expr.lift 1 (depth + c) (Expr.lift depth c x) := by
  induction x generalizing c with
  | bvar i =>
    simp only [Expr.lift]
    by_cases hlt : i < c
    · have hlt2 : i < depth + c := by omega
      simp [hlt, hlt2, Expr.lift]
    · have hge2 : ¬ (i + depth < depth + c) := by omega
      simp only [hlt, ↓reduceIte, Expr.lift, hge2]
      have hadd : i + (depth + 1) = i + depth + 1 := by omega
      rw [hadd]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ih1 ih2 => simp [Expr.lift, ih1 c, ih2 c]
  | lam t b ih1 ih2 =>
    simp only [Expr.lift, ih1 c]
    have hassoc : depth + (c + 1) = (depth + c) + 1 := by omega
    rw [ih2 (c + 1), hassoc]
  | forallE t b ih1 ih2 =>
    simp only [Expr.lift, ih1 c]
    have hassoc : depth + (c + 1) = (depth + c) + 1 := by omega
    rw [ih2 (c + 1), hassoc]
  | letE t v b ih1 ih2 ih3 =>
    simp only [Expr.lift, ih1 c, ih2 c]
    have hassoc : depth + (c + 1) = (depth + c) + 1 := by omega
    rw [ih3 (c + 1), hassoc]
  | lit _ => rfl
  | proj s i e ih => simp [Expr.lift, ih c]

private theorem instantiate_lift_zero_succ (val : Expr) (depth : Nat) (e : Expr) :
    Expr.instantiate val depth (Expr.lift (depth + 1) 0 e) = Expr.lift depth 0 e := by
  have h : Expr.lift (depth + 1) 0 e = Expr.lift 1 depth (Expr.lift depth 0 e) := by
    simpa using lift_succ_split depth 0 e
  rw [h]
  exact expr_instantiate_lift_one val depth (Expr.lift depth 0 e)

private theorem spineAt_none_ge_length (args : List Expr) (k : Nat)
    (h : Expr.spineAt k args = none) : args.length ≤ k := by
  induction args generalizing k with
  | nil => simp
  | cons a rest ih =>
    simp only [Expr.spineAt] at h
    by_cases hk0 : k = 0
    · subst hk0; simp at h
    · have hbz : Nat.beq k 0 = false := by
        cases k with
        | zero => exact absurd rfl hk0
        | succ _ => rfl
      rw [hbz] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have := ih (k - 1) h
      simp; omega

/-- Fundamental `sp_env` lambda/let substitution law:
    extending the lazy environment with `arg` at `BVar 0` and instantiating via
    `instantiateMany (arg :: args) depth e` is identical to eagerly substituting
    `args` under the binder and then performing a single beta/zeta `instantiate`. -/
theorem expr_instantiate_instantiateMany (arg : Expr) (args : List Expr)
    (depth : Nat) (e : Expr) :
    Expr.instantiate arg depth (Expr.instantiateMany args (depth + 1) e) =
      Expr.instantiateMany (arg :: args) depth e := by
  induction e generalizing depth with
  | bvar idx =>
    simp only [Expr.instantiateMany, Expr.lookupArgument]
    by_cases hlt : idx < depth
    · have hlt1 : idx < depth + 1 := by omega
      simp [hlt, hlt1, Expr.instantiate]
    · by_cases heq : idx = depth
      · subst heq
        have hlt1 : idx < idx + 1 := by omega
        have hnlt : ¬ (idx < idx) := by omega
        simp [hlt1, hnlt, Expr.instantiate, Expr.spineAt]
      · have hge1 : ¬ (idx < depth + 1) := by omega
        have hnz : Nat.beq (idx - depth) 0 = false := by
          have hpos : 0 < idx - depth := by omega
          cases hd : idx - depth with
          | zero => omega
          | succ _ => rfl
        have hsub : idx - depth - 1 = idx - (depth + 1) := by omega
        simp only [hlt, hge1, ↓reduceIte, Expr.spineAt, hnz, hsub]
        cases hsp : Expr.spineAt (idx - (depth + 1)) args with
        | some v =>
          exact instantiate_lift_zero_succ arg depth v
        | none =>
          have hlen : args.length ≤ idx - (depth + 1) :=
            spineAt_none_ge_length args (idx - (depth + 1)) hsp
          simp only [Expr.instantiate, List.length_cons]
          have h1 : ¬ (idx - args.length < depth) := by omega
          have h2 : (idx - args.length == depth) = false := beq_false_of_ne (by omega)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          have hsub2 : idx - args.length - 1 = idx - (args.length + 1) := by omega
          rw [hsub2]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ih1 ih2 =>
    simp [Expr.instantiateMany, Expr.instantiate, ih1 depth, ih2 depth]
  | lam t b ih1 ih2 =>
    simp [Expr.instantiateMany, Expr.instantiate, ih1 depth, ih2 (depth + 1)]
  | forallE t b ih1 ih2 =>
    simp [Expr.instantiateMany, Expr.instantiate, ih1 depth, ih2 (depth + 1)]
  | letE t v b ih1 ih2 ih3 =>
    simp [Expr.instantiateMany, Expr.instantiate, ih1 depth, ih2 depth, ih3 (depth + 1)]
  | lit _ => rfl
  | proj s i e ih =>
    simp [Expr.instantiateMany, Expr.instantiate, ih depth]

/-- Unwinding an `.app fn arg` head in `whnfEnvStep` pushes a tagged thunk in O(1)
    and preserves the exact canonical expression `denoteState` without calling `e_many`. -/
theorem whnfEnvStep_app_denote (env : Env) (whFuel matFuel tripsDelta : Nat)
    (pool : WhnfEnvPool) (envHandle : Option Nat) (fn arg : Expr) (spine : List ThunkSlot) :
    let st : WhnfEnvState := { head := .app fn arg, envHandle := envHandle, spine := spine }
    ∃ st',
      whnfEnvStep env whFuel matFuel tripsDelta pool st = some (st', pool) ∧
      denoteState pool (matFuel + 1) st' = denoteState pool (matFuel + 1) st := by
  refine ⟨{ head := fn, envHandle := envHandle, spine := wrapUnderEnv envHandle arg :: spine }, rfl, ?_⟩
  cases envHandle with
  | none =>
    simp [denoteState, denoteHead, wrapUnderEnv, thunkListMap, materializeSlot, mkAppList]
  | some h =>
    simp only [denoteState, denoteHead, wrapUnderEnv, thunkListMap, materializeThunk,
               materializeSlot, mkAppList]
    cases pool.lookupMeta h with
    | none => rfl
    | some m =>
      simp [Expr.instantiateMany]

/-! ## 5. Skipping Materialization of Unused Spine Arguments (`unusedSpineArg_skip_sound`) -/

/-- If `BVar depth` does not occur loose in `e`, `Expr.instantiate` is completely
    independent of the substituted argument expression. -/
theorem expr_instantiate_unused (v1 v2 : Expr) (depth : Nat) (e : Expr)
    (hunused : Expr.hasLooseBVar depth e = false) :
    Expr.instantiate v1 depth e = Expr.instantiate v2 depth e := by
  induction e generalizing depth with
  | bvar idx =>
    simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne] at hunused
    simp only [Expr.instantiate]
    have hne : (idx == depth) = false := beq_false_of_ne hunused
    simp [hne]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hunused
    simp [Expr.instantiate, ih1 depth hunused.1, ih2 depth hunused.2]
  | lam t b ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hunused
    simp [Expr.instantiate, ih1 depth hunused.1, ih2 (depth + 1) hunused.2]
  | forallE t b ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hunused
    simp [Expr.instantiate, ih1 depth hunused.1, ih2 (depth + 1) hunused.2]
  | letE t v b ih1 ih2 ih3 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hunused
    simp [Expr.instantiate, ih1 depth hunused.1.1, ih2 depth hunused.1.2, ih3 (depth + 1) hunused.2]
  | lit _ => rfl
  | proj s i e ih =>
    simp only [Expr.hasLooseBVar] at hunused
    simp [Expr.instantiate, ih depth hunused]

/-- `Lam` unused spine argument skip soundness: when a lambda body does not reference
    `BVar 0`, skipping materialization of its tagged thunk argument yields the exact
    same canonical expression as materializing it first. -/
theorem unusedLamArg_skip_sound (pool : WhnfEnvPool) (matFuel : Nat)
    (body placeholder : Expr) (argSlot : ThunkSlot)
    (hunused : Expr.hasLooseBVar 0 body = false) :
    Expr.instantiate placeholder 0 body =
      Expr.instantiate (materializeSlot pool matFuel argSlot) 0 body :=
  expr_instantiate_unused placeholder (materializeSlot pool matFuel argSlot) 0 body hunused

/-- `Proj` unused spine argument skip soundness: selecting field `si.numParams + idx`
    directly on a lazy `ThunkSlot` constructor spine and materializing only that field
    produces the exact same result as materializing every argument in the spine first
    (discarding all other spine thunks without materializing them). -/
theorem unusedProjArg_skip_sound (pool : WhnfEnvPool) (matFuel : Nat)
    (si : StructInfo) (idx ctorName : Nat) (ctorSpine : List ThunkSlot) :
    (reduceProjLazy si idx ctorName ctorSpine).map (materializeSlot pool matFuel) =
      if ctorName == si.ctorName &&
         (thunkListMap (materializeSlot pool matFuel) ctorSpine).length ==
           si.numParams + si.fieldTypes.length then
        listGetOpt (thunkListMap (materializeSlot pool matFuel) ctorSpine) (si.numParams + idx)
      else
        none := by
  unfold reduceProjLazy
  have hlen : (thunkListMap (materializeSlot pool matFuel) ctorSpine).length = ctorSpine.length := by
    rw [thunkListMap_eq_map, List.length_map]
  rw [hlen]
  split
  · rw [← thunkListGet_eq_listGetOpt, thunkListGet_map]
  · rfl

/-- `Rec` unused spine argument skip soundness: `reduceRecLazy` forces ONLY the major
    premise at `majorIdx`, discards all index arguments
    `[numParams + numMotives + numMinors .. majorIdx)` without materializing them,
    and keeps `prefixSlots` and `extraSlots` lazy; materializing its output yields
    the exact same `Option Expr` as eagerly materializing the entire spine first. -/
theorem unusedRecArg_skip_sound (whnfFn : Expr → Expr) (pool : WhnfEnvPool)
    (matFuel : Nat) (env : Env) (fnName : Nat) (ls : List Level)
    (recInfo : RecInfo) (spine : List ThunkSlot)
    (hrec : env.findRec fnName = some recInfo) :
    (reduceRecLazy whnfFn pool matFuel recInfo ls spine).map
      (fun p => mkAppList p.1 (thunkListMap (materializeSlot pool matFuel) p.2)) =
    reduceAppHead whnfFn env
      (mkAppList (.const fnName ls) (thunkListMap (materializeSlot pool matFuel) spine)) := by
  have hmk : ∀ (h : Expr) (xs : List Expr) (ac : List Expr),
      getAppFnArgsAux (mkAppList h xs) ac = getAppFnArgsAux h (xs ++ ac) := by
    intro h xs
    induction xs generalizing h with
    | nil => intro ac; rfl
    | cons x rs ihr =>
      intro ac
      simp only [mkAppList]
      rw [ihr (.app h x) ac]
      simp [getAppFnArgsAux]
  have hga : getAppFnArgs (mkAppList (.const fnName ls)
      (thunkListMap (materializeSlot pool matFuel) spine)) =
      (.const fnName ls, thunkListMap (materializeSlot pool matFuel) spine) := by
    unfold getAppFnArgs
    rw [hmk (.const fnName ls) (thunkListMap (materializeSlot pool matFuel) spine) []]
    simp [getAppFnArgsAux]
  unfold reduceAppHead reduceRecLazy
  rw [hga]
  simp only [hrec]
  split
  · rw [← thunkListGet_eq_listGetOpt, thunkListGet_map]
    cases hmaj : thunkListGet spine
        (recInfo.numParams + recInfo.numMotives + recInfo.numMinors + recInfo.numIndices) with
    | none => rfl
    | some majorSlot =>
      simp only [Option.map_some]
      generalize getAppFnArgs (whnfFn (materializeSlot pool matFuel majorSlot)) = majPair
      obtain ⟨mHead, mArgs⟩ := majPair
      cases mHead with
      | const ctorName _ =>
        dsimp only
        cases hrule : findRecRule recInfo.rules ctorName with
        | none => rfl
        | some rule =>
          dsimp only
          split
          · simp only [Option.map_some]
            congr 1
            rw [thunkListMap_append, thunkListMap_append]
            have hfields :
                thunkListMap (materializeSlot pool matFuel)
                  (thunkListMap ThunkSlot.canonical
                    (listTake rule.numFields (listDrop recInfo.numParams mArgs))) =
                listTake rule.numFields (listDrop recInfo.numParams mArgs) := by
              generalize listTake rule.numFields (listDrop recInfo.numParams mArgs) = fs
              induction fs with
              | nil => rfl
              | cons f rest ihf => simp [thunkListMap, materializeSlot, ihf]
            rw [hfields, ← thunkListTake_map, ← thunkListDrop_map,
                thunkListTake_eq_listTake, thunkListDrop_eq_listDrop]
          · rfl
      | bvar _ => rfl
      | sort _ => rfl
      | app _ _ => rfl
      | lam _ _ => rfl
      | forallE _ _ => rfl
      | letE _ _ _ => rfl
      | lit _ => rfl
      | proj _ _ _ => rfl
  · rfl

/-- Combined Wave 13-2 unused spine argument skip soundness theorem covering `Lam`,
    `Proj`, and `Rec` reductions over tagged lazy spine thunks. -/
theorem unusedSpineArg_skip_sound (whnfFn : Expr → Expr) (pool : WhnfEnvPool)
    (matFuel : Nat) (env : Env) :
    (∀ body placeholder argSlot, Expr.hasLooseBVar 0 body = false →
      Expr.instantiate placeholder 0 body =
        Expr.instantiate (materializeSlot pool matFuel argSlot) 0 body) ∧
    (∀ si idx ctorName ctorSpine,
      (reduceProjLazy si idx ctorName ctorSpine).map (materializeSlot pool matFuel) =
        if ctorName == si.ctorName &&
           (thunkListMap (materializeSlot pool matFuel) ctorSpine).length ==
             si.numParams + si.fieldTypes.length then
          listGetOpt (thunkListMap (materializeSlot pool matFuel) ctorSpine) (si.numParams + idx)
        else
          none) ∧
    (∀ fnName ls recInfo spine, env.findRec fnName = some recInfo →
      (reduceRecLazy whnfFn pool matFuel recInfo ls spine).map
        (fun p => mkAppList p.1 (thunkListMap (materializeSlot pool matFuel) p.2)) =
      reduceAppHead whnfFn env
        (mkAppList (.const fnName ls) (thunkListMap (materializeSlot pool matFuel) spine))) :=
  ⟨fun body placeholder argSlot h => unusedLamArg_skip_sound pool matFuel body placeholder argSlot h,
   fun si idx ctorName ctorSpine => unusedProjArg_skip_sound pool matFuel si idx ctorName ctorSpine,
   fun fnName ls recInfo spine hr => unusedRecArg_skip_sound whnfFn pool matFuel env fnName ls recInfo spine hr⟩

/-! ## 6. L2 Scratch WHNF Filter Anti-Poisoning Proofs (`l2ScratchWhnf_noPoisoning`) -/

/-- Direct-mapped L2 scratch slot index is strictly below `L2_SCRATCH_WH_CAP = 131072`. -/
theorem l2ScratchSlotIndex_lt_cap (exprId : Nat) :
    l2ScratchSlotIndex exprId < L2_SCRATCH_WH_CAP := by
  unfold l2ScratchSlotIndex L2_SCRATCH_WH_CAP
  exact Nat.mod_lt exprId (by omega)

/-- Committed/shared expressions (`exprId < WHNF_E_SCRATCH_BASE`) route to `OFF_STREAM_WH`
    and never return an L2 scratch hit. -/
theorem l2ScratchWhnf_routes_committed (table : Nat → L2ScratchWhnfEntry)
    (exprId curScratchGen : Nat) (hcomm : exprId < WHNF_E_SCRATCH_BASE) :
    l2ScratchWhnfLookup table exprId curScratchGen = .routeStreamWh := by
  unfold l2ScratchWhnfLookup routeWhnfCache
  have hblt : Nat.blt exprId WHNF_E_SCRATCH_BASE = true := Nat.blt_eq.mpr hcomm
  simp [hblt]

private theorem l2ScratchWhnfLookup_hit_valid (table : Nat → L2ScratchWhnfEntry)
    (exprId curScratchGen r : Nat)
    (hhit : l2ScratchWhnfLookup table exprId curScratchGen = .hitL2 r) :
    l2ScratchWhnfEntryValid (table (l2ScratchSlotIndex exprId)) exprId curScratchGen = true := by
  unfold l2ScratchWhnfLookup at hhit
  cases hrt : routeWhnfCache exprId with
  | streamWh =>
    rw [hrt] at hhit
    simp at hhit
  | l2Scratch =>
    rw [hrt] at hhit
    dsimp only at hhit
    cases hv : l2ScratchWhnfEntryValid (table (l2ScratchSlotIndex exprId)) exprId curScratchGen with
    | true => rfl
    | false =>
      rw [hv] at hhit
      simp at hhit

/-- A fuel-exhausted reduction (`tripsDelta > 0`), zero `K_SCRATCH_GEN`, committed key,
    or unmaterialized tagged thunk (`isThunkWord resultExpr = true`) is never stored
    as a complete L2 scratch WHNF entry, and any stale-generation, incomplete
    (`recordedFuel > 0`), or tagged-thunk table entry is never returned as `.hitL2 _`. -/
theorem l2ScratchWhnf_noPoisoning (table : Nat → L2ScratchWhnfEntry)
    (exprId resultExpr curScratchGen tripsDelta : Nat) :
    (0 < tripsDelta →
      l2ScratchWhnfStore exprId resultExpr curScratchGen tripsDelta = none) ∧
    (isThunkWord resultExpr = true →
      l2ScratchWhnfStore exprId resultExpr curScratchGen tripsDelta = none) ∧
    ((curScratchGen = 0 ∨ (table (l2ScratchSlotIndex exprId)).gen ≠ curScratchGen) →
      ∀ r, l2ScratchWhnfLookup table exprId curScratchGen ≠ .hitL2 r) ∧
    (0 < (table (l2ScratchSlotIndex exprId)).recordedFuel →
      ∀ r, l2ScratchWhnfLookup table exprId curScratchGen ≠ .hitL2 r) ∧
    (isThunkWord (table (l2ScratchSlotIndex exprId)).result = true →
      ∀ r, l2ScratchWhnfLookup table exprId curScratchGen ≠ .hitL2 r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro htr
    unfold l2ScratchWhnfStore l2ScratchWhnfCanStore
    have hbeq : (tripsDelta == 0) = false := beq_false_of_ne (by omega)
    simp [hbeq]
  · intro hth
    unfold l2ScratchWhnfStore l2ScratchWhnfCanStore
    have hcan : isCanonicalWord resultExpr = false := by
      dsimp [isThunkWord, isCanonicalWord] at *
      have hge : THUNK_BIT ≤ resultExpr := Nat.ble_eq.mp hth
      exact nat_blt_false_of_le hge
    simp [hcan]
  · intro hstale r hhit
    have hval := l2ScratchWhnfLookup_hit_valid table exprId curScratchGen r hhit
    unfold l2ScratchWhnfEntryValid at hval
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hval
    rcases hstale with h0 | hne
    · omega
    · exact hne hval.1.1.1.1.2
  · intro hinc r hhit
    have hval := l2ScratchWhnfLookup_hit_valid table exprId curScratchGen r hhit
    unfold l2ScratchWhnfEntryValid at hval
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hval
    omega
  · intro hth r hhit
    have hval := l2ScratchWhnfLookup_hit_valid table exprId curScratchGen r hhit
    unfold l2ScratchWhnfEntryValid at hval
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hval
    dsimp [isThunkWord, isCanonicalWord] at hth hval
    have h1 : THUNK_BIT ≤ (table (l2ScratchSlotIndex exprId)).result := Nat.ble_eq.mp hth
    have h2 : (table (l2ScratchSlotIndex exprId)).result < THUNK_BIT := Nat.blt_eq.mp hval.2
    omega

/-! ## 7. Sub-Arena Interval Disjointness Inside `[300,000,000 .. 332,000,000)` -/

/-- Pairwise disjointness and exact bounds of all four Wave 13-2 `WhnfThunk`
    sub-arenas inside the 32M-word slice `[300,000,000 .. 332,000,000)`, leaving
    `[332,000,000 .. 360,000,000)` completely untouched. -/
theorem whnfThunkArena_disjoint :
    WHNF_THUNK_ARENA_BASE = 300000000 ∧
    OFF_WENV_VAL = WHNF_THUNK_ARENA_BASE ∧
    OFF_WENV_VAL < OFF_WENV_VAL + WENV_VAL_CAP * WENV_VAL_STRIDE ∧
    OFF_WENV_VAL + WENV_VAL_CAP * WENV_VAL_STRIDE = OFF_WENV_MEMO ∧
    OFF_WENV_MEMO < OFF_WENV_MEMO + WENV_MEMO_CAP * WENV_MEMO_STRIDE ∧
    OFF_WENV_MEMO + WENV_MEMO_CAP * WENV_MEMO_STRIDE = OFF_WENV_META ∧
    OFF_WENV_META < OFF_WENV_META + WENV_META_CAP * WENV_META_STRIDE ∧
    OFF_WENV_META + WENV_META_CAP * WENV_META_STRIDE = OFF_L2_SCRATCH_WH ∧
    OFF_L2_SCRATCH_WH < OFF_L2_SCRATCH_WH + L2_SCRATCH_WH_CAP * L2_SCRATCH_WH_STRIDE ∧
    OFF_L2_SCRATCH_WH + L2_SCRATCH_WH_CAP * L2_SCRATCH_WH_STRIDE = OFF_WHNF_THUNK_END ∧
    OFF_WHNF_THUNK_END ≤ WHNF_THUNK_ARENA_LIMIT ∧
    WHNF_THUNK_ARENA_LIMIT < WHNF_THUNK_RESERVED_END := by
  dsimp [WHNF_THUNK_ARENA_BASE, WHNF_THUNK_ARENA_LIMIT, WHNF_THUNK_RESERVED_END,
         OFF_WENV_VAL, WENV_VAL_CAP, WENV_VAL_STRIDE,
         OFF_WENV_MEMO, WENV_MEMO_CAP, WENV_MEMO_STRIDE,
         OFF_WENV_META, WENV_META_CAP, WENV_META_STRIDE,
         OFF_L2_SCRATCH_WH, L2_SCRATCH_WH_CAP, L2_SCRATCH_WH_STRIDE,
         OFF_WHNF_THUNK_END]
  omega

/-- Concrete word-address pairwise disjointness for arbitrary valid element
    indices across all six unordered pairs of the four Wave 13-2 sub-arenas. -/
theorem whnfThunkArena_indexDisjoint
    (iVal iMemo iMeta oMeta iL2 oL2 : Nat)
    (hVal : iVal < WENV_VAL_CAP)
    (hMemo : iMemo < WENV_MEMO_CAP)
    (hMeta : iMeta < WENV_META_CAP) (hoMeta : oMeta < WENV_META_STRIDE)
    (hL2 : iL2 < L2_SCRATCH_WH_CAP) (hoL2 : oL2 < L2_SCRATCH_WH_STRIDE) :
    let aVal := OFF_WENV_VAL + iVal
    let aMemo := OFF_WENV_MEMO + iMemo
    let aMeta := OFF_WENV_META + iMeta * WENV_META_STRIDE + oMeta
    let aL2 := OFF_L2_SCRATCH_WH + iL2 * L2_SCRATCH_WH_STRIDE + oL2
    aVal < aMemo ∧ aMemo < aMeta ∧ aMeta < aL2 ∧ aL2 < WHNF_THUNK_ARENA_LIMIT := by
  dsimp [WHNF_THUNK_ARENA_BASE, WHNF_THUNK_ARENA_LIMIT,
         OFF_WENV_VAL, WENV_VAL_CAP, WENV_VAL_STRIDE,
         OFF_WENV_MEMO, WENV_MEMO_CAP, WENV_MEMO_STRIDE,
         OFF_WENV_META, WENV_META_CAP, WENV_META_STRIDE,
         OFF_L2_SCRATCH_WH, L2_SCRATCH_WH_CAP, L2_SCRATCH_WH_STRIDE] at *
  omega

end Titanium.Metatheory
