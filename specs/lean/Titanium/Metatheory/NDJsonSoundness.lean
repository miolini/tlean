import Titanium.Frontend.NDJson

namespace Titanium.Metatheory
open Titanium.Frontend

theorem ndAnonDistinct (a b : Nat) (ha : a < ndNameRoom true)
    (hb : b < ndNameRoom true) (same : ndSymbol a = ndSymbol b) : a = b := by
  change a < ndAnonSlot at ha
  change b < ndAnonSlot at hb
  simp only [ndSymbol, beq_iff_eq] at same
  split at same <;> split at same <;> omega

theorem ndAnonRoom (used : Bool) (i : Nat) (hi : i < ndNameRoom used)
    (reserved : i = 0 → used = true) :
    0 < ndSymbol i ∧ ndSymbol i < ndNameBound := by
  cases used <;> simp [ndSymbol, ndNameRoom, ndAnonSlot, ndNameBound] at * <;> split <;> omega

theorem ndInstallRoundTrip (forward reverse : Nat → Nat) (source slot : Nat)
    (existing : ∀ i, forward i ≠ 0 → reverse (forward i) = i)
    (fresh : ∀ i, forward i ≠ slot) (i : Nat)
    (set : ndInstall forward source slot i ≠ 0) :
    ndInstall reverse slot source (ndInstall forward source slot i) = i := by
  by_cases same : i = source
  · subst i
    simp [ndInstall]
  · simp [ndInstall, same] at set
    simp [ndInstall, same, fresh i, existing i set]

theorem ndDictionaryInjective (forward reverse : Nat → Nat)
    (roundTrip : ∀ i, forward i ≠ 0 → reverse (forward i) = i)
    (i j : Nat) (hi : forward i ≠ 0) (same : forward i = forward j) : i = j := by
  have hj : forward j ≠ 0 := same ▸ hi
  exact (roundTrip i hi).symm.trans ((congrArg reverse same).trans (roundTrip j hj))

theorem ndReservedSeparate (raw prior fresh slot : Nat) (name : raw ≠ 0)
    (valid : prior < ndAnonSlot)
    (ok : ndChooseSlot raw prior fresh true = some slot) :
    slot < ndAnonSlot := by
  simp [ndChooseSlot, name, ndNameRoom, Nat.blt_eq] at ok
  split at ok
  · split at ok <;> simp_all
  · simp_all

theorem ndNoSlotAlias (fresh : Nat) (full : ndNameBound ≤ fresh) :
    ndChooseSlot 0 0 fresh false = none ∧
    ndChooseSlot 1 0 fresh false = none := by
  simp [ndChooseSlot, ndNameRoom, Nat.blt_eq, Nat.not_lt.mpr full]

theorem ndParentUnmapped (raw slot : Nat) (nonzero : raw ≠ 0)
    (valid : slot < ndNameBound) : ndParentSlot raw 0 ≠ slot := by
  simp [ndParentSlot, nonzero, (Nat.ne_of_lt valid).symm]

theorem ndGroupProjectsOnly (req imp : Bool) (ctors indices : Nat) :
    ndGroupProjects true req imp ctors indices = true ↔
      req = true ∧ imp = false ∧ ctors = 1 ∧ indices = 0 := by
  simp [ndGroupProjects, and_assoc]

theorem ndMappingFailures :
    ndMappingLive 0 = false ∧ ndMappingLive (2^64 - 1) = false := by decide

theorem ndHeapAccept (live : Bool) (reader release : Nat) :
    ndHeapStatus live reader release = 0 ↔
      live = true ∧ release = 0 ∧ reader = 0 := by
  unfold ndHeapStatus
  split <;> simp_all

theorem ndHeapPreservesVerdict (reader : Nat) :
    ndHeapStatus true reader 0 = reader := rfl

theorem ndPageRange (address size : Nat) (h : ndPageBlock ≤ size) :
    ndPageSkip address + ndPageBytes size ≤ size := by
  have h₁ : ndPageSkip address ≤ ndPageBlock := Nat.sub_le _ _
  have h₂ : ndPageBytes size ≤ size - ndPageBlock := Nat.div_mul_le_self _ _
  exact Nat.le_trans (Nat.add_le_add h₁ h₂) (Nat.le_of_eq (Nat.add_sub_of_le h))

theorem ndPageAligned (address : Nat) :
    (address + ndPageSkip address) % ndPageBlock = 0 := by
  unfold ndPageSkip ndPageBlock
  omega

theorem ndAnyLF_eq (bs : List UInt8) : ndAnyLF bs = bs.contains 10 := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    have cmp : a.toNat = 10 ↔ a = (10 : UInt8) := @UInt8.toNat_inj a 10
    apply Bool.eq_iff_iff.mpr
    simp [ndAnyLF, ih, cmp, eq_comm (a := a)]

theorem ndBatchBounds (atByte available filled : Nat)
    (ok : ndBatchRoom atByte available filled = true) :
    atByte + 8 < available ∧ filled + 8 ≤ ndLineBound := by
  simpa [ndBatchRoom, ndBatchWidth, Nat.blt_eq, Nat.ble_eq] using ok

theorem ndBatchPreserves (xs bs ys tail line out : List UInt8)
    (h : ndBatchCopy line bs = some out) :
    bs.length = 8 ∧ (10 : UInt8) ∉ bs ∧ out.length ≤ ndLineBound ∧
    line ++ ndUnread (xs ++ bs ++ ys) xs.length tail =
      out ++ ndUnread (xs ++ bs ++ ys) (xs.length + 8) tail := by
  unfold ndBatchCopy at h
  split at h
  · rename_i ok
    simp [ndBatchWidth, Nat.ble_eq, ndAnyLF_eq] at ok
    have len := ok.1.1
    simp only [Option.some.injEq] at h
    subst out
    refine ⟨len, ok.1.2, ?_, ?_⟩
    · simpa [len] using ok.2
    · rw [← len, ← List.length_append]
      simp [ndUnread, List.drop_append, List.append_assoc]
  · contradiction

theorem ndReadNext (b : UInt8) (xs ys : List UInt8) (i : Nat)
    (h : i = xs.length) (tail : List UInt8) :
    ndUnread (xs ++ b :: ys) i tail = b :: ndUnread (xs ++ b :: ys) (i+1) tail := by
  subst i
  simp [ndUnread, List.drop_append]

theorem ndReadEnd (xs ys : List UInt8) : ndUnread xs xs.length ys = ys := by
  simp [ndUnread]

theorem ndMemoPositive (n : Nat) :
    0 < ndMemoCapacity n ∧ ndMemoCapacity n ≤ 262144 := by
  unfold ndMemoCapacity
  split
  · decide
  · split <;> decide

theorem ndDisjointComponents (p i j : Nat) (h : i < ndComponentBase) :
    ndDescriptor p false i ≠ ndDescriptor p true j := by
  simp only [ndDescriptor, Bool.false_eq_true, ite_false, ite_true]
  omega

theorem ndWordCutoff (a d : Nat) (hd : d < 10) :
    ndFitsWord a d = true ↔ a * 10 + d < 18446744073709551616 := by
  simp only [ndFitsWord, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro (h | ⟨h, ht⟩)
    · have bound := Nat.mul_le_mul_right 10 (Nat.succ_le_iff.mpr h)
      rw [Nat.succ_mul] at bound
      exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) bound) (by decide)
    · rw [Nat.eq_of_beq_eq_true h]
      exact Nat.add_lt_add_left ht _
  · intro h
    rcases Nat.lt_or_ge a 1844674407370955161 with lt | ge
    · exact .inl lt
    rcases Nat.lt_or_ge 1844674407370955161 a with gt | le
    · have bound := Nat.mul_le_mul_right 10 (Nat.succ_le_iff.mpr gt)
      exact (Nat.not_lt_of_ge (Nat.le_trans (by decide : 18446744073709551616 ≤
        1844674407370955162 * 10) (Nat.le_trans bound (Nat.le_add_right _ d))) h).elim
    · rw [Nat.le_antisymm le ge] at h ⊢
      change 1844674407370955161 * 10 + d < 1844674407370955161 * 10 + 6 at h
      exact .inr ⟨rfl, Nat.lt_of_add_lt_add_left h⟩

theorem ndDecimalEdge (p q d e : Nat) (hd : d < 10) (he : e < 10)
    (h : ndDecimalKey p d = ndDecimalKey q e) : p = q ∧ d = e := by
  unfold ndDecimalKey at h
  have base := Nat.add_right_cancel h
  have heq := congrArg (fun n => n % 10) base
  change (p * 10 + d) % 10 = (q * 10 + e) % 10 at heq
  rw [Nat.mul_comm p, Nat.mul_comm q, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt he] at heq
  rw [heq] at base
  exact ⟨Nat.mul_right_cancel (by decide : 0 < 10) (Nat.add_right_cancel base), heq⟩

theorem ndSpellsUnique (table : Nat → Nat) (slot : Nat) (xs ys : List Nat)
    (hx : ndSpells table slot xs) (hy : ndSpells table slot ys) : xs = ys := by
  induction xs generalizing slot ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (hy.1 hx).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (hx.1 hy).elim
    | cons y ys =>
      obtain ⟨_, hd, p, hp, hxs⟩ := hx
      obtain ⟨_, he, q, hq, hys⟩ := hy
      obtain ⟨rfl, rfl⟩ := ndDecimalEdge p q x y hd he (hp.symm.trans hq)
      rw [ih _ _ hxs hys]

theorem ndDecimalRegion :
    93000000 + ndNameBound ≤ 95100000 ∧ 95100000 + ndDecimalSlots ≤ 96000000 := by
  decide

theorem ndEqScoped (eq u : Nat) :
    ndDeclScoped [u] (ndEqType u) (ndReflType eq u) = true := by
  simp [ndDeclScoped, ndEqType, ndReflType, Kernel.Expr.levelParamsIn,
    Kernel.Expr.listLevelParamsIn, Kernel.Level.paramsIn, Kernel.Level.natListUnique,
    Kernel.Level.natInList]

theorem ndReflResult (eq u : Nat) (a b : Kernel.Expr)
    (h : ndReflType eq u = .forallE (.sort (.param u)) (.forallE (.bvar 0)
      (.app (.app (.app (.const eq [.param u]) (.bvar 1)) a) b))) : a = b := by
  simp [ndReflType] at h
  exact h.1.symm.trans h.2

theorem ndVisitKeyInjective (g h i j : Nat) (hi : i < 4294967296) (hj : j < 4294967296)
    (ok : ndVisitKey g i = ndVisitKey h j) : g = h ∧ i = j := by
  unfold ndVisitKey at ok
  omega

theorem ndVisitKeyFits (g i : Nat) (hg : g < 4294967296) (hi : i < 4294967296) :
    ndVisitKey g i < 18446744073709551616 := by
  unfold ndVisitKey
  omega

theorem ndScopedValue (params : List Nat) (ty value : Kernel.Expr)
    (ok : ndDeclScoped params ty value = true) :
    Kernel.Level.natListUnique params = true ∧
    Kernel.Expr.levelParamsIn params ty = true ∧ Kernel.Expr.levelParamsIn params value = true := by
  simpa [ndDeclScoped, and_assoc] using ok

theorem ndMinorsRetained (p m n f : Nat) :
    ndRuleArity p m n f = ndCtorArity p f + m + n := by
  unfold ndRuleArity ndCtorArity
  omega

theorem ndSlotInjective (i j : Nat) (h : ndExprSlot i = ndExprSlot j) : i = j :=
  Nat.succ.inj h

theorem ndRefEarlier (n i slot : Nat) (ok : ndExprRef n i = some slot) :
    i < n ∧ i < ndExprBound ∧ slot = i + 1 := by
  unfold ndExprRef at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    exact ⟨h.1, h.2, (Option.some.inj ok).symm⟩
  · contradiction

theorem ndCompactAppRefs (n id f a : Nat) (row : List Nat)
    (ok : ndCompactApp n id f a = some row) :
    n = id ∧ id < ndExprBound ∧ f < n ∧ a < n ∧ row = [id+1, f+1, a+1] := by
  simpa [ndCompactApp, ndCompactIndex, ndExprSlot, Nat.blt_eq, Nat.beq_eq, and_assoc,
    eq_comm (a := row)] using ok

theorem ndCompactBinderRefs (n ns id info name ty body : Nat) (row : List Nat)
    (ok : ndCompactBinder n ns id info name ty body = some row) :
    n = id ∧ id < ndExprBound ∧ info < 4 ∧ name < ns ∧ ty < n ∧ body < n ∧
      row = [id+1, info, name, ty+1, body+1] := by
  simpa [ndCompactBinder, ndCompactIndex, ndExprSlot, Nat.blt_eq, Nat.beq_eq, and_assoc,
    eq_comm (a := row)] using ok

theorem ndCompactConstantRefs (n ns hole id name : Nat) (row : List Nat)
    (ok : ndCompactConst n ns hole id name = some row) :
    n = id ∧ id < ndExprBound ∧ 0 < name ∧ name < ns ∧ name ≠ hole ∧ row = [id+1, name] := by
  simpa [ndCompactConst, ndCompactIndex, ndExprSlot, Nat.blt_eq, Nat.beq_eq, and_assoc,
    eq_comm (a := row)] using ok

theorem ndEntryPresent (id : Nat) (live : id ≠ 0) : ndExprEntry id = some id := by
  simp [ndExprEntry, live]

theorem ndEntryMissing (word : Nat) : ndExprEntry word = none ↔ word = 0 := by
  simp [ndExprEntry]

theorem ndEntryCopies (src dst id : Nat)
    (ok : ndExprEntry src = some id) (fresh : ndExprEntry dst = none) :
    id = src ∧ dst = 0 ∧ 0 < id := by
  simp only [ndEntryMissing] at fresh
  unfold ndExprEntry at ok
  split at ok <;> simp_all <;> omega

theorem ndCompactSentinel : ndExprBound < ndCompactLimit ∧ ndNameBound < ndCompactLimit := by
  decide

theorem ndCompactDigitBound (v d : Nat) (small : v < ndCompactLimit) (digit : d < 10) :
    ndCompactDigit v d < 2^32 ∧ ndCompactDigit v d / 10 = v ∧ ndCompactDigit v d % 10 = d := by
  unfold ndCompactDigit
  unfold ndCompactLimit ndExprBound at small
  omega

theorem ndMetadataEarlier (next i dst src : Nat)
    (ok : ndMetadataRef next i = some (dst, src)) :
    src < dst ∧ src = ndExprSlot i ∧ dst = ndExprSlot next := by
  unfold ndMetadataRef at ok
  cases h : ndExprRef next i <;> simp [h] at ok
  obtain ⟨hlt, _, rfl⟩ := ndRefEarlier _ _ _ h
  obtain ⟨rfl, rfl⟩ := ok
  exact ⟨Nat.succ_lt_succ hlt, rfl, rfl⟩

theorem ndNatRequiresSignature (p i u c : Nat) (s z n : Bool)
    (ok : ndNatSignature p i u c s z n = true) :
    p = 0 ∧ i = 0 ∧ u = 0 ∧ c = 2 ∧ s ∧ z ∧ n := by
  simp [ndNatSignature, and_assoc] at ok
  exact ok

theorem ndDefinitionPreservesBody (n name ty body : Nat) (params tokens : List Nat)
    (ok : ndDefinition n name ty body params = some tokens) :
    ty < n ∧ body < n ∧ tokens = name :: (ty+1) :: (body+1) :: params := by
  unfold ndDefinition at ok
  cases ht : ndExprRef n ty <;> cases hv : ndExprRef n body <;>
    simp [ht, hv] at ok
  obtain ⟨ht', _, rfl⟩ := ndRefEarlier _ _ _ ht
  obtain ⟨hv', _, rfl⟩ := ndRefEarlier _ _ _ hv
  exact ⟨ht', hv', ok.symm⟩

theorem ndFailureSticky (s : NDStream) (h : s.failed = true) (a b c d : Bool) :
    ndStep s a b c d = s := by
  cases s
  simp_all [ndStep]

theorem ndRejectBadBody (s : NDStream) (a c : Bool) :
    ndAccept (ndStep s a true c false) = false := by
  simp [ndStep, ndAccept]

theorem ndAcceptedDeclWasChecked (s : NDStream) (a c d : Bool)
    (ok : ndAccept (ndStep s a true c d) = true) :
    s.header = true ∧ a = false ∧ c = true ∧ d = true ∧
    (ndStep s a true c d).committed = s.committed + 1 := by
  unfold ndStep at *
  split at ok
  · simp [ndAccept] at ok
  · rename_i h
    simp at h
    cases a <;> cases hs : s.header <;> simp_all

end Titanium.Metatheory
