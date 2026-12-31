import Titanium.Kernel.FlatNbE
import Titanium.Metatheory.NbESoundness
import Titanium.Metatheory.ReduceSoundness

namespace Titanium.Metatheory

open Titanium.Kernel

/-!
# Wave 14-A + 14-B Flat-Spine Persistent-Session NbE Soundness Proofs (`[PROVED: Lean 4]`)

Machine-verified metatheory proofs for `Titanium.Kernel.FlatNbE`:
1. `gatherByMask_equiv`: trimmed closure capture evaluates identically to full frame
2. `localIdx_alpha_invariant`: type-counted locals are invariant to unrelated outer binders
3. `vPil_sound`, `evConstant_sound`, `evEta_sound`: lambda-type, constant, and eta soundness
4. `erasedProofIrrel_sound`, `erasedElimGuard_fallback`: proof-erasure and elim-guard soundness
5. `fnShape_arg_sound`, `fnShape_proj_sound`: `FN_ARG` and `FN_PROJ.up` fast-shape soundness
6. `eqsKey_injective` (+ bitwise equivalence): 64-bit `EQS` packing injectivity
7. `forms8_trans_sound`: `Forms[8]` ring-buffer common-value transitivity
8. `dualFlatNbECheck_sound` (+ `sessionReset_clears_all` and `shared` memo gating)
-/

/-! ### 1. Bitmask Algebra, `ExprInfo`, and `gatherByMask_equiv` -/

private theorem hasMaskBit_div2 (mask i : Nat) :
    hasMaskBit (mask / 2) i = hasMaskBit mask (i + 1) := by
  unfold hasMaskBit
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.div_div_eq_div_mul]

private theorem hasMaskBit_zero (mask : Nat) :
    hasMaskBit mask 0 = (mask % 2 == 1) := by
  simp [hasMaskBit]

private theorem hasMaskBit_pow2 (k i : Nat) :
    hasMaskBit (2 ^ k) i = (k == i) := by
  unfold hasMaskBit
  by_cases h : k = i
  · subst h
    rw [Nat.div_self (Nat.two_pow_pos k)]
    simp
  · by_cases hlt : k < i
    · have hpow : 2 ^ k < 2 ^ i := Nat.pow_lt_pow_right (by omega) hlt
      rw [Nat.div_eq_of_lt hpow]
      have hne : (k == i) = false := beq_false_of_ne h
      simp [hne]
    · have hgt : i < k := by omega
      have hsplit : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hsplit, Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
      have heven : 2 ^ (k - i) % 2 = 0 := by
        have hk : k - i = (k - i - 1) + 1 := by omega
        rw [hk, Nat.pow_succ]
        omega
      have hne : (k == i) = false := beq_false_of_ne h
      simp [heven, hne]

private theorem hasMaskBit_maskUnionBits (k a b i : Nat) :
    hasMaskBit (maskUnionBits k a b) i =
      (decide (i < k) && (hasMaskBit a i || hasMaskBit b i)) := by
  induction k generalizing a b i with
  | zero =>
    simp [maskUnionBits, hasMaskBit]
  | succ k ih =>
    cases i with
    | zero =>
      simp only [maskUnionBits, hasMaskBit_zero, Nat.zero_lt_succ, decide_true, Bool.true_and]
      cases ha : (a % 2 == 1) <;> cases hb : (b % 2 == 1) <;> simp <;> omega
    | succ i' =>
      rw [← hasMaskBit_div2]
      have hdiv : (maskUnionBits (k + 1) a b) / 2 = maskUnionBits k (a / 2) (b / 2) := by
        change ((if a % 2 == 1 || b % 2 == 1 then 1 else 0) +
          2 * maskUnionBits k (a / 2) (b / 2)) / 2 = maskUnionBits k (a / 2) (b / 2)
        split <;> omega
      rw [hdiv, ih (a / 2) (b / 2) i', hasMaskBit_div2, hasMaskBit_div2]
      have hlt : decide (i' < k) = decide (i' + 1 < k + 1) := by
        by_cases h : i' < k <;> simp [h] <;> omega
      rw [hlt]

theorem hasMaskBit_maskShiftDown (mask i : Nat) :
    hasMaskBit (maskShiftDown mask) i = hasMaskBit mask (i + 1) :=
  hasMaskBit_div2 mask i

private theorem maskSubsetBits_imp (k sub sup i : Nat)
    (hsub : maskSubsetBits k sub sup = true)
    (hi : i < k)
    (hbit : hasMaskBit sub i = true) :
    hasMaskBit sup i = true := by
  induction k generalizing sub sup i with
  | zero => omega
  | succ k ih =>
    simp only [maskSubsetBits, Bool.and_eq_true] at hsub
    rcases hsub with ⟨h0, hrest⟩
    cases i with
    | zero =>
      rw [hasMaskBit_zero] at hbit ⊢
      simpa [hbit] using h0
    | succ i' =>
      rw [← hasMaskBit_div2] at hbit ⊢
      exact ih (sub / 2) (sup / 2) i' hrest (by omega) hbit

theorem maskSubset62_imp (sub sup i : Nat)
    (hsub : maskSubset62 sub sup = true)
    (hi : i < INFO_MASK_BITS)
    (hbit : hasMaskBit sub i = true) :
    hasMaskBit sup i = true :=
  maskSubsetBits_imp INFO_MASK_BITS sub sup i hsub hi hbit

theorem exprInfoOf_pack_unpack (info : ExprInfo)
    (hmask : info.bvarMask62 < INFO_MASK_BOUND) :
    ExprInfo.unpack (ExprInfo.pack info) = info := by
  cases info with
  | mk m ov sh =>
    dsimp [ExprInfo.pack, ExprInfo.unpack, INFO_MASK_BOUND, INFO_OVER_WEIGHT, INFO_SHARED_WEIGHT] at *
    cases ov <;> cases sh <;> simp <;> omega

/-- Every loose bvar `i` occurring in `e` with `over = false` satisfies `i < 62`
    and has bit `i` set in `(exprInfoCore e).1`. -/
theorem exprInfoCore_covers_looseBVar (e : Expr) (i : Nat)
    (hloose : Expr.hasLooseBVar i e = true)
    (hover : (exprInfoCore e).2 = false) :
    i < INFO_MASK_BITS ∧ hasMaskBit (exprInfoCore e).1 i = true := by
  induction e generalizing i with
  | bvar idx =>
    simp only [Expr.hasLooseBVar, beq_iff_eq] at hloose
    subst hloose
    simp only [exprInfoCore] at hover ⊢
    cases hblt : Nat.blt idx INFO_MASK_BITS with
    | false =>
      rw [hblt] at hover
      simp at hover
    | true =>
      have hlt : idx < INFO_MASK_BITS := Nat.blt_eq.mp hblt
      simp only [↓reduceIte]
      exact ⟨hlt, by rw [hasMaskBit_pow2]; simp⟩
  | sort _ => simp [Expr.hasLooseBVar] at hloose
  | const _ _ => simp [Expr.hasLooseBVar] at hloose
  | lit _ => simp [Expr.hasLooseBVar] at hloose
  | app fn arg ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hloose
    simp only [exprInfoCore, Bool.or_eq_false_iff] at hover ⊢
    rcases hover with ⟨ho1, ho2⟩
    rcases hloose with h1 | h2
    · obtain ⟨hlt, hbit⟩ := ih1 i h1 ho1
      refine ⟨hlt, ?_⟩
      simp [maskUnion62, hasMaskBit_maskUnionBits, hlt, hbit]
    · obtain ⟨hlt, hbit⟩ := ih2 i h2 ho2
      refine ⟨hlt, ?_⟩
      simp [maskUnion62, hasMaskBit_maskUnionBits, hlt, hbit]
  | lam ty body ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hloose
    simp only [exprInfoCore, Bool.or_eq_false_iff] at hover ⊢
    rcases hover with ⟨ho1, ho2⟩
    rcases hloose with h1 | h2
    · obtain ⟨hlt, hbit⟩ := ih1 i h1 ho1
      refine ⟨hlt, ?_⟩
      simp [maskUnion62, hasMaskBit_maskUnionBits, hlt, hbit]
    · obtain ⟨hlt, hbit⟩ := ih2 (i + 1) h2 ho2
      have hlt' : i < INFO_MASK_BITS := by omega
      refine ⟨hlt', ?_⟩
      simp [maskUnion62, hasMaskBit_maskUnionBits, hasMaskBit_maskShiftDown, hlt', hbit]
  | forallE ty body ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hloose
    simp only [exprInfoCore, Bool.or_eq_false_iff] at hover ⊢
    rcases hover with ⟨ho1, ho2⟩
    rcases hloose with h1 | h2
    · obtain ⟨hlt, hbit⟩ := ih1 i h1 ho1
      refine ⟨hlt, ?_⟩
      simp [maskUnion62, hasMaskBit_maskUnionBits, hlt, hbit]
    · obtain ⟨hlt, hbit⟩ := ih2 (i + 1) h2 ho2
      have hlt' : i < INFO_MASK_BITS := by omega
      refine ⟨hlt', ?_⟩
      simp [maskUnion62, hasMaskBit_maskUnionBits, hasMaskBit_maskShiftDown, hlt', hbit]
  | letE ty val body ih1 ih2 ih3 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hloose
    simp only [exprInfoCore, Bool.or_eq_false_iff] at hover ⊢
    rcases hover with ⟨⟨ho1, ho2⟩, ho3⟩
    rcases hloose with (h1 | h2) | h3
    · obtain ⟨hlt, hbit⟩ := ih1 i h1 ho1
      refine ⟨hlt, ?_⟩
      simp [maskUnion62, hasMaskBit_maskUnionBits, hlt, hbit]
    · obtain ⟨hlt, hbit⟩ := ih2 i h2 ho2
      refine ⟨hlt, ?_⟩
      simp [maskUnion62, hasMaskBit_maskUnionBits, hlt, hbit]
    · obtain ⟨hlt, hbit⟩ := ih3 (i + 1) h3 ho3
      have hlt' : i < INFO_MASK_BITS := by omega
      refine ⟨hlt', ?_⟩
      simp [maskUnion62, hasMaskBit_maskUnionBits, hasMaskBit_maskShiftDown, hlt', hbit]
  | proj _ _ inner ih =>
    exact ih i hloose hover

/-- Looking up free bvar `idx` in `gatherByMask mask frame` at compact slot `maskSlot mask idx`
    yields the exact same value as looking up `idx` in the full `frame`, whenever bit `idx` is set. -/
theorem lookupTrimmed_gatherByMask_eq {α : Type} (frame : List α) (mask idx : Nat)
    (hbit : hasMaskBit mask idx = true) :
    lookupTrimmed mask (gatherByMask mask frame) idx = lookupFull frame idx := by
  unfold lookupTrimmed lookupFull
  simp only [hbit, ↓reduceIte]
  induction frame generalizing mask idx with
  | nil =>
    cases idx <;> simp [gatherByMask, flatListGetOpt]
  | cons v rest ih =>
    cases idx with
    | zero =>
      rw [hasMaskBit_zero] at hbit
      simp [gatherByMask, maskSlot, popcountBits, hbit, flatListGetOpt]
    | succ i' =>
      rw [← hasMaskBit_div2] at hbit
      unfold gatherByMask maskSlot popcountBits
      cases hm : (mask % 2 == 1) with
      | true =>
        simp only [↓reduceIte]
        have hadd : 1 + popcountBits i' (mask / 2) = (popcountBits i' (mask / 2)) + 1 := by omega
        rw [hadd]
        simpa [flatListGetOpt, maskSlot] using ih (mask / 2) i' hbit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, flatListGetOpt]
        simpa [maskSlot] using ih (mask / 2) i' hbit

/-- Trimmed capture length never exceeds `popcountBits k mask`. -/
theorem gatherByMask_length_le_popcount {α : Type} (frame : List α) (k mask : Nat)
    (hbound : mask < 2 ^ k) :
    (gatherByMask mask frame).length ≤ popcountBits k mask := by
  induction k generalizing frame mask with
  | zero =>
    have hm0 : mask = 0 := by simpa using hbound
    subst hm0
    clear hbound
    induction frame with
    | nil => simp [gatherByMask, popcountBits]
    | cons _ rest ih => simpa [gatherByMask, popcountBits] using ih
  | succ k ih =>
    cases frame with
    | nil => simp [gatherByMask]
    | cons v rest =>
      have hdiv : mask / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hbound
        omega
      have hrest := ih rest (mask / 2) hdiv
      unfold gatherByMask popcountBits
      cases hm : (mask % 2 == 1) <;> simp <;> omega

private theorem substFromMask_eq_substFromFrame_aux (e : Expr) (frame : List Expr)
    (mask depth : Nat)
    (hcov : ∀ i, Expr.hasLooseBVar (i + depth) e = true → hasMaskBit mask i = true) :
    substFromMask mask (gatherByMask mask frame) depth e = substFromFrame frame depth e := by
  induction e generalizing depth with
  | bvar idx =>
    simp only [substFromMask, substFromFrame]
    cases hlt : Nat.blt idx depth with
    | true => rfl
    | false =>
      have hnotlt : ¬ (idx < depth) := fun h => by
        have ht : Nat.blt idx depth = true := Nat.blt_eq.mpr h
        rw [ht] at hlt
        cases hlt
      have hsub : (idx - depth) + depth = idx := by omega
      have hloose : Expr.hasLooseBVar ((idx - depth) + depth) (.bvar idx) = true := by
        simp [Expr.hasLooseBVar, hsub]
      have hbit := hcov (idx - depth) hloose
      rw [lookupTrimmed_gatherByMask_eq frame mask (idx - depth) hbit]
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app fn arg ih1 ih2 =>
    simp only [substFromMask, substFromFrame]
    rw [ih1 depth, ih2 depth]
    · intro i hi
      exact hcov i (by simp [Expr.hasLooseBVar, hi])
    · intro i hi
      exact hcov i (by simp [Expr.hasLooseBVar, hi])
  | lam ty body ih1 ih2 =>
    simp only [substFromMask, substFromFrame]
    rw [ih1 depth, ih2 (depth + 1)]
    · intro i hi
      have hEq : i + (depth + 1) = (i + depth) + 1 := by omega
      rw [hEq] at hi
      exact hcov i (by simp [Expr.hasLooseBVar, hi])
    · intro i hi
      exact hcov i (by simp [Expr.hasLooseBVar, hi])
  | forallE ty body ih1 ih2 =>
    simp only [substFromMask, substFromFrame]
    rw [ih1 depth, ih2 (depth + 1)]
    · intro i hi
      have hEq : i + (depth + 1) = (i + depth) + 1 := by omega
      rw [hEq] at hi
      exact hcov i (by simp [Expr.hasLooseBVar, hi])
    · intro i hi
      exact hcov i (by simp [Expr.hasLooseBVar, hi])
  | letE ty val body ih1 ih2 ih3 =>
    simp only [substFromMask, substFromFrame]
    rw [ih1 depth, ih2 depth, ih3 (depth + 1)]
    · intro i hi
      have hEq : i + (depth + 1) = (i + depth) + 1 := by omega
      rw [hEq] at hi
      exact hcov i (by simp [Expr.hasLooseBVar, hi])
    · intro i hi
      exact hcov i (by simp [Expr.hasLooseBVar, hi])
    · intro i hi
      exact hcov i (by simp [Expr.hasLooseBVar, hi])
  | proj s idx inner ih =>
    simp only [substFromMask, substFromFrame]
    rw [ih depth]
    intro i hi
    exact hcov i (by simp [Expr.hasLooseBVar, hi])

/-- `gatherByMask_equiv`: trimmed closure capture (`gatherByMask mask frame`) evaluates
    identically to the full environment `frame` whenever `(exprInfoOf e rc).over = false`
    and all free bvars of `e` lie in `mask` (`maskSubset62 (exprInfoOf e rc).bvarMask62 mask = true`). -/
theorem gatherByMask_equiv (e : Expr) (frame : List Expr) (mask rc : Nat)
    (hover : (exprInfoOf e rc).over = false)
    (hsub : maskSubset62 (exprInfoOf e rc).bvarMask62 mask = true) :
    substFromMask mask (gatherByMask mask frame) 0 e = substFromFrame frame 0 e := by
  apply substFromMask_eq_substFromFrame_aux e frame mask 0
  intro i hi
  simp only [Nat.add_zero] at hi
  simp only [exprInfoOf] at hover hsub
  obtain ⟨hlt, hbit⟩ := exprInfoCore_covers_looseBVar e i hi hover
  exact maskSubset62_imp (exprInfoCore e).1 mask i hsub hlt hbit

/-! ### 2. Type-Counted Locals (`localIdx_alpha_invariant`) -/

private theorem countSameDom_append (dom : FlatVal) (xs ys : List FlatVal) :
    countSameDom dom (xs ++ ys) = countSameDom dom xs + countSameDom dom ys := by
  induction xs with
  | nil => simp [countSameDom]
  | cons d rest ih =>
    simp only [List.cons_append, countSameDom, ih]
    omega

private theorem countSameDom_unrelated_zero (dom : FlatVal) (unrelated : List FlatVal)
    (hunrel : ∀ d ∈ unrelated, FlatVal.eqb d dom = false) :
    countSameDom dom unrelated = 0 := by
  induction unrelated with
  | nil => rfl
  | cons d rest ih =>
    have hd : FlatVal.eqb d dom = false := hunrel d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, FlatVal.eqb x dom = false :=
      fun x hx => hunrel x (List.mem_cons_of_mem d hx)
    simp [countSameDom, hd, ih hrest]

/-- `localIdx_alpha_invariant`: type-counted locals `mkLocal(frame, dom)` preserve
    alpha-equivalence and canonical `ValId` identity completely independent of any
    outer or inner unrelated binders whose domain differs from `dom`. -/
theorem localIdx_alpha_invariant (openDoms unrelated : List FlatVal) (dom : FlatVal)
    (hunrel : ∀ d ∈ unrelated, FlatVal.eqb d dom = false) :
    mkLocal (unrelated ++ openDoms) dom = mkLocal openDoms dom ∧
    mkLocal (openDoms ++ unrelated) dom = mkLocal openDoms dom := by
  have hz := countSameDom_unrelated_zero dom unrelated hunrel
  constructor
  · simp [mkLocal, countSameDom_append, hz]
  · simp [mkLocal, countSameDom_append, hz]

/-! ### 3. Zero-Eval Lambda Type (`vPil_sound`), `evConstant_sound`, and `evEta_sound` -/

private theorem inferType_app_ok (fuel : Nat) (env : Env) (ctx : List Expr)
    (fn arg dom cod argTy : Expr)
    (hfn : inferType fuel env ctx fn = .ok (.forallE dom cod))
    (harg : inferType fuel env ctx arg = .ok argTy)
    (hdeq : isDefEqCtx fuel env ctx dom argTy = true) :
    inferType (fuel + 1) env ctx (.app fn arg) = .ok (Expr.instantiate arg 0 cod) := by
  have hwf : whnf fuel env (.forallE dom cod) = .forallE dom cod := by
    cases fuel <;> rfl
  unfold inferType at hfn harg ⊢
  unfold isDefEqCtx at hdeq
  simp only [kernelStep, hfn, hwf, harg, hdeq, ↓reduceIte]

/-- `vPil_sound`: zero-eval lambda type `mkLamType domVal lamVal = .vPil domVal lamVal`
    preserves the exact kernel typing judgment for `.lam dom body` and its application
    to any well-typed argument `arg` without eagerly evaluating the codomain body. -/
theorem vPil_sound (fuel : Nat) (env : Env) (ctx : List Expr)
    (dom body domTy bodyTy arg argTy : Expr) (u : Level)
    (domVal lamVal : FlatVal)
    (hdom : inferType fuel env ctx dom = .ok domTy)
    (hsort : ensureSort fuel env domTy = .ok u)
    (hbody : inferType fuel env (dom :: ctx) body = .ok bodyTy)
    (harg : inferType (fuel + 1) env ctx arg = .ok argTy)
    (hdeq : isDefEqCtx (fuel + 1) env ctx dom argTy = true) :
    mkLamType domVal lamVal = .vPil domVal lamVal ∧
    inferType (fuel + 1) env ctx (.lam dom body) = .ok (.forallE dom bodyTy) ∧
    inferType (fuel + 2) env ctx (.app (.lam dom body) arg) =
      .ok (Expr.instantiate arg 0 bodyTy) := by
  have hlam : inferType (fuel + 1) env ctx (.lam dom body) = .ok (.forallE dom bodyTy) := by
    unfold inferType at hdom hbody ⊢
    simp [kernelStep, hdom, hsort, hbody]
  have happ :
      inferType (fuel + 2) env ctx (.app (.lam dom body) arg) =
        .ok (Expr.instantiate arg 0 bodyTy) :=
    inferType_app_ok (fuel + 1) env ctx (.lam dom body) arg dom bodyTy argTy hlam harg hdeq
  exact ⟨rfl, hlam, happ⟩

private theorem isConstantBody_imp_not_hasLooseBVar0 (body : Expr)
    (hconst : isConstantBody body = true) :
    Expr.hasLooseBVar 0 body = false := by
  unfold isConstantBody exprInfoOf at hconst
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hconst
  rcases hconst with ⟨hover, hbit0⟩
  cases hloose : Expr.hasLooseBVar 0 body with
  | false => rfl
  | true =>
    have hcov := exprInfoCore_covers_looseBVar body 0 hloose hover
    rw [hbit0] at hcov
    cases hcov.2

private theorem instantiate_eq_unshift_of_not_loose (e arg : Expr) (cutoff : Nat)
    (hnot : Expr.hasLooseBVar cutoff e = false) :
    Expr.instantiate arg cutoff e = unshiftBVar cutoff e := by
  induction e generalizing cutoff with
  | bvar idx =>
    simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne] at hnot
    simp only [Expr.instantiate, unshiftBVar]
    by_cases hlt : idx < cutoff
    · have hgt : Nat.blt cutoff idx = false :=
        Bool.eq_false_iff.mpr (fun hc => by have := Nat.blt_eq.mp hc; omega)
      simp [hlt, hgt]
    · have hgt : cutoff < idx := by omega
      have hblt : Nat.blt cutoff idx = true := Nat.blt_eq.mpr hgt
      have hne : (idx == cutoff) = false := beq_false_of_ne hnot
      simp [hlt, hne, hblt]
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app fn a ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnot
    simp [Expr.instantiate, unshiftBVar, ih1 cutoff hnot.1, ih2 cutoff hnot.2]
  | lam ty b ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnot
    simp [Expr.instantiate, unshiftBVar, ih1 cutoff hnot.1, ih2 (cutoff + 1) hnot.2]
  | forallE ty b ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnot
    simp [Expr.instantiate, unshiftBVar, ih1 cutoff hnot.1, ih2 (cutoff + 1) hnot.2]
  | letE ty val b ih1 ih2 ih3 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnot
    simp [Expr.instantiate, unshiftBVar, ih1 cutoff hnot.1.1, ih2 cutoff hnot.1.2,
      ih3 (cutoff + 1) hnot.2]
  | proj s idx inner ih =>
    simp [Expr.instantiate, unshiftBVar, ih cutoff hnot]

/-- `evConstant_sound`: when `!(body.info & 1)` (`isConstantBody body = true`),
    instantiating and beta-reducing `.lam ty body` is completely independent of the argument,
    justifying collapsing to the single canonical constant closure `evConstant codVal`. -/
theorem evConstant_sound (fuel : Nat) (env : Env) (ty body arg1 arg2 : Expr)
    (codVal v1 v2 : FlatVal)
    (hconst : isConstantBody body = true) :
    Expr.instantiate arg1 0 body = unshiftBVar 0 body ∧
    whnf (fuel + 2) env (.app (.lam ty body) arg1) =
      whnf (fuel + 2) env (.app (.lam ty body) arg2) ∧
    applyConstantClosure codVal v1 = applyConstantClosure codVal v2 := by
  have hnot := isConstantBody_imp_not_hasLooseBVar0 body hconst
  have h1 := instantiate_eq_unshift_of_not_loose body arg1 0 hnot
  have h2 := instantiate_eq_unshift_of_not_loose body arg2 0 hnot
  refine ⟨h1, ?_, rfl⟩
  rw [whnf_beta_step, whnf_beta_step, h1, h2]

private theorem lift_unshift_of_not_loose (e : Expr) (cutoff : Nat)
    (hnot : Expr.hasLooseBVar cutoff e = false) :
    Expr.lift 1 cutoff (unshiftBVar cutoff e) = e := by
  induction e generalizing cutoff with
  | bvar idx =>
    simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne] at hnot
    simp only [unshiftBVar]
    by_cases hgt : cutoff < idx
    · have hblt : Nat.blt cutoff idx = true := Nat.blt_eq.mpr hgt
      simp only [hblt, ↓reduceIte, Expr.lift]
      have hge : ¬ (idx - 1 < cutoff) := by omega
      simp only [hge, ↓reduceIte]
      congr 1
      omega
    · have hlt : idx < cutoff := by omega
      have hblt : Nat.blt cutoff idx = false :=
        Bool.eq_false_iff.mpr (fun hc => by have := Nat.blt_eq.mp hc; omega)
      simp [hblt, Expr.lift, hlt]
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app fn a ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnot
    simp [unshiftBVar, Expr.lift, ih1 cutoff hnot.1, ih2 cutoff hnot.2]
  | lam ty b ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnot
    simp [unshiftBVar, Expr.lift, ih1 cutoff hnot.1, ih2 (cutoff + 1) hnot.2]
  | forallE ty b ih1 ih2 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnot
    simp [unshiftBVar, Expr.lift, ih1 cutoff hnot.1, ih2 (cutoff + 1) hnot.2]
  | letE ty val b ih1 ih2 ih3 =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnot
    simp [unshiftBVar, Expr.lift, ih1 cutoff hnot.1.1, ih2 cutoff hnot.1.2,
      ih3 (cutoff + 1) hnot.2]
  | proj s idx inner ih =>
    simp [unshiftBVar, Expr.lift, ih cutoff hnot]

private theorem etaContractBody_spec (body f : Expr)
    (heta : etaContractBody body = some f) :
    body = .app (Expr.lift 1 0 f) (.bvar 0) ∧
    ∀ arg, Expr.instantiate arg 0 body = .app f arg := by
  cases body with
  | app fn arg =>
    cases arg with
    | bvar idx =>
      cases idx with
      | zero =>
        simp only [etaContractBody] at heta
        split at heta
        · rename_i hconst
          injection heta with hf
          subst hf
          have hnot := isConstantBody_imp_not_hasLooseBVar0 fn hconst
          have hlift := lift_unshift_of_not_loose fn 0 hnot
          constructor
          · rw [hlift]
          · intro a
            simp [Expr.instantiate, instantiate_eq_unshift_of_not_loose fn a 0 hnot, lift_zero]
        · cases heta
      | succ _ => simp [etaContractBody] at heta
    | _ => simp [etaContractBody] at heta
  | _ => simp [etaContractBody] at heta

private theorem whnf_lam (fuel : Nat) (env : Env) (ty body : Expr) :
    whnf fuel env (.lam ty body) = .lam ty body := by
  cases fuel <;> rfl

/-- Neutral head shapes that participate in kernel eta conversion. -/
def isEtaNeutralHead : Expr → Bool
  | .bvar _ => true
  | .const _ _ => true
  | .app _ _ => true
  | _ => false

/-- `evEta_sound`: when `etaContractBody body = some f` (`fun x => f x` with `!(f.info & 1)`):
    (1) `evEta (.lam ty body) = f`,
    (2) applying `.lam ty body` to any `arg` beta-reduces identically to `.app f arg`, and
    (3) for any neutral WHNF `f`, `.lam ty body` is definitionally equal to `f` under `IsDefEq`. -/
theorem evEta_sound (fuel : Nat) (env : Env) (ctx : List Expr)
    (ty body f : Expr)
    (heta : etaContractBody body = some f)
    (hneutral : isEtaNeutralHead f = true)
    (hwhnf : whnf fuel env f = f)
    (hrefl : IsDefEq fuel env (ty :: ctx) body body) :
    evEta (.lam ty body) = f ∧
    (∀ arg, whnf (fuel + 2) env (.app (.lam ty body) arg) = whnf (fuel + 1) env (.app f arg)) ∧
    IsDefEq (fuel + 1) env ctx (.lam ty body) f := by
  obtain ⟨hbody, hinst⟩ := etaContractBody_spec body f heta
  refine ⟨by simp [evEta, heta], ?_, ?_⟩
  · intro arg
    rw [whnf_beta_step, hinst arg]
  · unfold IsDefEq isDefEqCtx at hrefl ⊢
    cases hf : f with
    | bvar i =>
      rw [hf] at hwhnf hbody
      simp [kernelStep, whnf_lam, hwhnf, hbody] at hrefl ⊢
      exact Or.inl (Or.inl hrefl)
    | const n ls =>
      rw [hf] at hwhnf hbody
      simp [kernelStep, whnf_lam, hwhnf, hbody] at hrefl ⊢
      exact Or.inl (Or.inl hrefl)
    | app f1 f2 =>
      rw [hf] at hwhnf hbody
      simp [kernelStep, whnf_lam, hwhnf, hbody] at hrefl ⊢
      exact Or.inl (Or.inl hrefl)
    | sort _ => simp [hf, isEtaNeutralHead] at hneutral
    | lam _ _ => simp [hf, isEtaNeutralHead] at hneutral
    | forallE _ _ => simp [hf, isEtaNeutralHead] at hneutral
    | letE _ _ _ => simp [hf, isEtaNeutralHead] at hneutral
    | lit _ => simp [hf, isEtaNeutralHead] at hneutral
    | proj _ _ _ => simp [hf, isEtaNeutralHead] at hneutral

/-! ### 4. Proof Erasure (`erasedProofIrrel_sound`) and `erasedElimGuard_fallback` -/

private theorem listNatBeq_sound (xs ys : List Nat) (h : listNatBeq xs ys = true) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [listNatBeq] at h
  | cons x xr ih =>
    cases ys with
    | nil => simp [listNatBeq] at h
    | cons y yr =>
      simp only [listNatBeq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ih yr h.2]

private theorem level_beq_sound (l1 l2 : Level) (h : (l1 == l2) = true) : l1 = l2 := by
  induction l1 generalizing l2 with
  | zero =>
    cases l2 with
    | zero => rfl
    | _ => cases h
  | succ a ih =>
    cases l2 with
    | succ b => exact congrArg Level.succ (ih b h)
    | _ => cases h
  | max a1 a2 ih1 ih2 =>
    cases l2 with
    | max b1 b2 =>
      have h' : (a1 == b1) = true ∧ (a2 == b2) = true := Bool.and_eq_true_iff.mp h
      rw [ih1 b1 h'.1, ih2 b2 h'.2]
    | _ => cases h
  | imax a1 a2 ih1 ih2 =>
    cases l2 with
    | imax b1 b2 =>
      have h' : (a1 == b1) = true ∧ (a2 == b2) = true := Bool.and_eq_true_iff.mp h
      rw [ih1 b1 h'.1, ih2 b2 h'.2]
    | _ => cases h
  | param n =>
    cases l2 with
    | param m =>
      have h' : n = m := beq_iff_eq.mp h
      rw [h']
    | _ => cases h

private theorem listLevelExactBeq_sound (xs ys : List Level)
    (h : listLevelExactBeq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [listLevelExactBeq] at h
  | cons x xr ih =>
    cases ys with
    | nil => simp [listLevelExactBeq] at h
    | cons y yr =>
      simp only [listLevelExactBeq, Bool.and_eq_true] at h
      rw [level_beq_sound x y h.1, ih yr h.2]

private theorem literal_eqb_sound (l1 l2 : Literal) (h : Literal.eqb l1 l2 = true) : l1 = l2 := by
  cases l1 with
  | natVal x =>
    cases l2 with
    | natVal y =>
      simp only [Literal.eqb, beq_iff_eq] at h
      rw [h]
    | strVal _ => simp [Literal.eqb] at h
  | strVal xs =>
    cases l2 with
    | natVal _ => simp [Literal.eqb] at h
    | strVal ys =>
      have hlist : ∀ a b : List Nat, Literal.eqb (.strVal a) (.strVal b) = true → a = b := by
        intro a
        induction a with
        | nil =>
          intro b hb
          cases b with
          | nil => rfl
          | cons _ _ => cases hb
        | cons x xr ih =>
          intro b hb
          cases b with
          | nil => cases hb
          | cons y yr =>
            have h' : (x == y) = true ∧ Literal.eqb (.strVal xr) (.strVal yr) = true :=
              Bool.and_eq_true_iff.mp hb
            rw [beq_iff_eq.mp h'.1, ih yr h'.2]
      exact congrArg Literal.strVal (hlist xs ys h)

private theorem exprExactBeq_sound (e1 e2 : Expr) (h : exprExactBeq e1 e2 = true) : e1 = e2 := by
  induction e1 generalizing e2 with
  | bvar i =>
    cases e2 <;> simp only [exprExactBeq] at h
    case bvar j => rw [beq_iff_eq.mp h]
    all_goals cases h
  | sort u =>
    cases e2 <;> simp only [exprExactBeq] at h
    case sort v => rw [level_beq_sound u v h]
    all_goals cases h
  | const n1 l1 =>
    cases e2 <;> simp only [exprExactBeq] at h
    case const n2 l2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, listLevelExactBeq_sound l1 l2 h.2]
    all_goals cases h
  | app f1 a1 ih1 ih2 =>
    cases e2 <;> simp only [exprExactBeq] at h
    case app f2 a2 =>
      simp only [Bool.and_eq_true] at h
      rw [ih1 f2 h.1, ih2 a2 h.2]
    all_goals cases h
  | lam t1 b1 ih1 ih2 =>
    cases e2 <;> simp only [exprExactBeq] at h
    case lam t2 b2 =>
      simp only [Bool.and_eq_true] at h
      rw [ih1 t2 h.1, ih2 b2 h.2]
    all_goals cases h
  | forallE t1 b1 ih1 ih2 =>
    cases e2 <;> simp only [exprExactBeq] at h
    case forallE t2 b2 =>
      simp only [Bool.and_eq_true] at h
      rw [ih1 t2 h.1, ih2 b2 h.2]
    all_goals cases h
  | letE t1 v1 b1 ih1 ih2 ih3 =>
    cases e2 <;> simp only [exprExactBeq] at h
    case letE t2 v2 b2 =>
      simp only [Bool.and_eq_true] at h
      rw [ih1 t2 h.1.1, ih2 v2 h.1.2, ih3 b2 h.2]
    all_goals cases h
  | lit l1 =>
    cases e2 <;> simp only [exprExactBeq] at h
    case lit l2 => rw [literal_eqb_sound l1 l2 h]
    all_goals cases h
  | proj s1 i1 t1 ih =>
    cases e2 <;> simp only [exprExactBeq] at h
    case proj s2 i2 t2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, ih t2 h.2]
    all_goals cases h

private theorem flatVal_eqb_sound_both :
    (∀ v1 v2 : FlatVal, FlatVal.eqb v1 v2 = true → v1 = v2) ∧
    (∀ xs ys : List FlatVal, FlatVal.listEqb xs ys = true → xs = ys) := by
  have h1 : ∀ (n : Nat) (v1 v2 : FlatVal), sizeOf v1 ≤ n → FlatVal.eqb v1 v2 = true → v1 = v2 := by
    intro n
    induction n with
    | zero =>
      intro v1 v2 hsz
      cases v1 <;> simp at hsz
    | succ n ih =>
      have ihList : ∀ (xs ys : List FlatVal), sizeOf xs ≤ n → FlatVal.listEqb xs ys = true → xs = ys := by
        intro xs
        induction xs with
        | nil =>
          intro ys _ heq
          cases ys with
          | nil => rfl
          | cons _ _ => simp [FlatVal.listEqb] at heq
        | cons x xr ihx =>
          intro ys hsz heq
          cases ys with
          | nil => simp [FlatVal.listEqb] at heq
          | cons y yr =>
            simp only [FlatVal.listEqb, Bool.and_eq_true] at heq
            have hx : x = y := ih x y (by simp at hsz; omega) heq.1
            have hxr : xr = yr := ihx yr (by simp at hsz; omega) heq.2
            rw [hx, hxr]
      intro v1 v2 hsz heq
      cases v1 <;> cases v2 <;> simp only [FlatVal.eqb] at heq
      case vSort.vSort u1 u2 =>
        rw [level_beq_sound u1 u2 heq]
      case vLocal.vLocal i1 d1 i2 d2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rw [heq.1, ih d1 d2 (by simp at hsz; omega) heq.2]
      case vConst.vConst c1 l1 c2 l2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rw [heq.1, listLevelExactBeq_sound l1 l2 heq.2]
      case vApp.vApp h1 a1 h2 a2 =>
        simp only [Bool.and_eq_true] at heq
        rw [ih h1 h2 (by simp at hsz; omega) heq.1,
            ihList a1 a2 (by simp at hsz; omega) heq.2]
      case vLam.vLam b1 l1 c1 b2 l2 c2 =>
        simp only [Bool.and_eq_true] at heq
        rw [exprExactBeq_sound b1 b2 heq.1.1,
            listLevelExactBeq_sound l1 l2 heq.1.2,
            ihList c1 c2 (by simp at hsz; omega) heq.2]
      case vPi.vPi d1 b1 l1 c1 d2 b2 l2 c2 =>
        simp only [Bool.and_eq_true] at heq
        rw [ih d1 d2 (by simp at hsz; omega) heq.1.1.1,
            exprExactBeq_sound b1 b2 heq.1.1.2,
            listLevelExactBeq_sound l1 l2 heq.1.2,
            ihList c1 c2 (by simp at hsz; omega) heq.2]
      case vPil.vPil d1 f1 d2 f2 =>
        simp only [Bool.and_eq_true] at heq
        rw [ih d1 d2 (by simp at hsz; omega) heq.1, ih f1 f2 (by simp at hsz; omega) heq.2]
      case vProj.vProj ind1 i1 s1 ind2 i2 s2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rw [heq.1.1, heq.1.2, ih s1 s2 (by simp at hsz; omega) heq.2]
      case vLitNat.vLitNat n1 n2 =>
        simp only [beq_iff_eq] at heq
        rw [heq]
      case vLitStr.vLitStr s1 s2 =>
        rw [listNatBeq_sound s1 s2 heq]
      case vErased.vErased => rfl
      all_goals cases heq
  constructor
  · intro v1 v2 heq
    exact h1 (sizeOf v1) v1 v2 (Nat.le_refl _) heq
  · intro xs
    induction xs with
    | nil =>
      intro ys heq
      cases ys with
      | nil => rfl
      | cons _ _ => simp [FlatVal.listEqb] at heq
    | cons x xr ih =>
      intro ys heq
      cases ys with
      | nil => simp [FlatVal.listEqb] at heq
      | cons y yr =>
        simp only [FlatVal.listEqb, Bool.and_eq_true] at heq
        rw [h1 (sizeOf x) x y (Nat.le_refl _) heq.1, ih yr heq.2]

theorem flatVal_eqb_sound (v1 v2 : FlatVal) (h : FlatVal.eqb v1 v2 = true) : v1 = v2 :=
  flatVal_eqb_sound_both.1 v1 v2 h

private theorem replacePropArgsAux_eq_of_eqArgsMaskedAux (pmask pos : Nat)
    (xs ys : List FlatVal) (heq : eqArgsMaskedAux pmask pos xs ys = true) :
    replacePropArgsAux pmask pos xs = replacePropArgsAux pmask pos ys := by
  induction xs generalizing pos ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [eqArgsMaskedAux] at heq
  | cons x xr ih =>
    cases ys with
    | nil => simp [eqArgsMaskedAux] at heq
    | cons y yr =>
      unfold eqArgsMaskedAux at heq
      dsimp only at heq
      cases hskip : (Nat.blt pos PMASK_ARG_BITS && hasMaskBit pmask pos) with
      | true =>
        simp only [hskip, Bool.true_or, Bool.true_and] at heq
        simp only [replacePropArgsAux, hskip, ↓reduceIte]
        exact congrArg (List.cons FlatVal.vErased) (ih (pos + 1) yr heq)
      | false =>
        simp only [hskip, Bool.false_or, Bool.and_eq_true] at heq
        simp only [replacePropArgsAux, hskip, Bool.false_eq_true, ↓reduceIte]
        rw [flatVal_eqb_sound x y heq.1, ih (pos + 1) yr heq.2]

/-- `erasedElimGuard_fallback`: eliminating singleton `.vErased` in `Rec` or `Proj`
    always returns `.fallback` (forcing delegation to the verified reference kernel). -/
theorem erasedElimGuard_fallback (kind : NbEElimKind) :
    erasedElimGuard kind .vErased = .fallback := by
  cases kind <;> rfl

/-- `erasedProofIrrel_sound`:
    (1) replacing `pmask`-selected proof arguments with `.vErased` maps any two spines
        matching on non-proof positions (`eqArgsMasked pmask xs ys = true`) to the exact
        same flat-spine `FlatVal` (one canonical hash-cons `ValId`), and
    (2) any two well-typed proof arguments `e1, e2` of definitionally equal `Prop` types
        `ty1, ty2` are definitionally equal in the verified kernel by proof irrelevance. -/
theorem erasedProofIrrel_sound (pmask : Nat) (head : FlatVal) (xs ys : List FlatVal)
    (fuel : Nat) (env : Env) (ctx : List Expr) (e1 e2 ty1 ty2 : Expr)
    (hmasked : eqArgsMasked pmask xs ys = true)
    (h1 : isSortOrForall (whnf fuel env e1) = false)
    (h2 : isSortOrForall (whnf fuel env e2) = false)
    (ht1 : inferType fuel env ctx (whnf fuel env e1) = .ok ty1)
    (ht2 : inferType fuel env ctx (whnf fuel env e2) = .ok ty2)
    (hprop : isPropType fuel env ctx ty1 = true)
    (hdeq : IsDefEq fuel env ctx ty1 ty2) :
    FlatVal.vApp head (replacePropArgsWithErased pmask xs) =
      FlatVal.vApp head (replacePropArgsWithErased pmask ys) ∧
    IsDefEq (fuel + 1) env ctx e1 e2 := by
  refine ⟨?_, IsDefEq.proofIrrel fuel env ctx e1 e2 ty1 ty2 h1 h2 ht1 ht2 hprop hdeq⟩
  congr 1
  exact replacePropArgsAux_eq_of_eqArgsMaskedAux pmask 0 xs ys hmasked

/-! ### 5. Fast-Shape Classifier (`fnShape_arg_sound`, `fnShape_proj_sound`) -/

private theorem peelLams_wrapLams_nonLam (doms : List Expr) (body : Expr)
    (hnonLam : ∀ d b, body ≠ .lam d b) :
    peelLams (wrapLams doms body) = (doms.length, body) := by
  induction doms with
  | nil =>
    cases body with
    | lam d b => exact absurd rfl (hnonLam d b)
    | _ => rfl
  | cons d ds ih =>
    simp [wrapLams, peelLams, ih]

private theorem lambdaTail_wrapLams (doms : List Expr) (body : Expr) :
    lambdaTail doms.length (wrapLams doms body) = some body := by
  induction doms with
  | nil => rfl
  | cons d ds ih => simp [wrapLams, lambdaTail, ih]

private theorem spineAt_eq_listGetOpt (i : Nat) (xs : List Expr) :
    Expr.spineAt i xs = listGetOpt xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [Expr.spineAt, listGetOpt]
      change Expr.spineAt i' rest = listGetOpt rest i'
      exact ih i'

private theorem flatListGetOpt_append_left {α : Type} (xs ys : List α) (i : Nat)
    (hi : i < xs.length) :
    flatListGetOpt (xs ++ ys) i = flatListGetOpt xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.cons_append, flatListGetOpt]
      exact ih i' (by simp at hi; omega)

private theorem flatListGetOpt_append_right {α : Type} (xs ys : List α) (i : Nat)
    (hi : xs.length ≤ i) :
    flatListGetOpt (xs ++ ys) i = flatListGetOpt ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons x rest ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simp only [List.cons_append, flatListGetOpt, List.length_cons]
      have hsub : i' + 1 - (rest.length + 1) = i' - rest.length := by omega
      rw [hsub]
      exact ih i' (by simp at hi; omega)

private theorem flatListGetOpt_reverse {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    flatListGetOpt xs.reverse (xs.length - 1 - i) = flatListGetOpt xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    simp only [List.reverse_cons, List.length_cons]
    cases i with
    | zero =>
      have hlen : rest.reverse.length = rest.length := List.length_reverse
      have hidx : rest.length + 1 - 1 - 0 = rest.reverse.length := by omega
      rw [hidx, flatListGetOpt_append_right _ _ _ (Nat.le_refl _)]
      simp [flatListGetOpt]
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hlen : rest.reverse.length = rest.length := List.length_reverse
      have hlt : rest.length + 1 - 1 - (i' + 1) < rest.reverse.length := by omega
      have hsub : rest.length + 1 - 1 - (i' + 1) = rest.length - 1 - i' := by omega
      rw [flatListGetOpt_append_left _ _ _ hlt, hsub]
      exact ih i' hi'

private theorem listGetOpt_eq_flatListGetOpt (xs : List Expr) (i : Nat) :
    listGetOpt xs i = flatListGetOpt xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i'

/-- `fnShape_arg_sound`: an `FN_ARG` definition `fun x_0 .. x_{k-1} => x_i` is classified
    as `.fnArg k i`, its verified kernel multi-arg `batchBeta` reduces directly to `args[i]`,
    and `evalFnShape` returns the corresponding `FlatVal` slot `vArgs[i]`. -/
theorem fnShape_arg_sound (isEta isCtor isCases : Nat → Bool)
    (doms args : List Expr) (vArgs : List FlatVal)
    (i numParams ctorId : Nat) (a : Expr) (va : FlatVal)
    (hlen : args.length = doms.length)
    (hvlen : vArgs.length = doms.length)
    (hi : i < doms.length)
    (ha : listGetOpt args i = some a)
    (hva : flatListGetOpt vArgs i = some va) :
    classifyFnShape isEta isCtor isCases (wrapLams doms (.bvar (doms.length - 1 - i))) =
      .fnArg doms.length i ∧
    batchBeta (wrapLams doms (.bvar (doms.length - 1 - i))) args.reverse = some a ∧
    evalFnShape (.fnArg doms.length i) vArgs numParams ctorId = some va := by
  have hpeel := peelLams_wrapLams_nonLam doms (.bvar (doms.length - 1 - i)) (by intro d b h; cases h)
  have hlt : doms.length - 1 - i < doms.length := by omega
  have hblt : Nat.blt (doms.length - 1 - i) doms.length = true := Nat.blt_eq.mpr hlt
  have hidx : doms.length - 1 - (doms.length - 1 - i) = i := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [classifyFnShape, hpeel, hblt, hidx]
  · unfold batchBeta
    have hrevLen : args.reverse.length = doms.length := by rw [List.length_reverse, hlen]
    rw [hrevLen, lambdaTail_wrapLams]
    simp only [Expr.instantiateMany, Expr.lookupArgument, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    rw [spineAt_eq_listGetOpt, listGetOpt_eq_flatListGetOpt, ← hlen,
        flatListGetOpt_reverse args i (by omega), ← listGetOpt_eq_flatListGetOpt, ha]
    dsimp only
    rw [lift_zero]
  · simp [evalFnShape, hvlen, hva]

private theorem getAppFnArgs_mkAppList_aux (fn : Expr) (acc args : List Expr) :
    getAppFnArgsAux (mkAppList fn args) acc = getAppFnArgsAux fn (args ++ acc) := by
  induction args generalizing fn acc with
  | nil => rfl
  | cons a rest ih =>
    simp [mkAppList, ih, getAppFnArgsAux]

private theorem getAppFnArgs_mkAppList_const (cid : Nat) (ls : List Level) (args : List Expr) :
    getAppFnArgs (mkAppList (.const cid ls) args) = (.const cid ls, args) := by
  unfold getAppFnArgs
  rw [getAppFnArgs_mkAppList_aux]
  simp [getAppFnArgsAux]

/-- `fnShape_proj_sound`: an `FN_PROJ.up` superclass projection `fun ... s => s.idx`
    is classified as `.fnProj ind idx arity true`, its kernel `batchBeta` reduces directly
    to `.proj ind idx structExpr`, and when `structExpr` reduces in `whnf` to the structure
    constructor `mkAppList (.const si.ctorName ls) cargs`, kernel `whnf` extracts field `idx`
    matching eager `fieldOrStuck` / `evalFnShape`. -/
theorem fnShape_proj_sound (isEta isCtor isCases : Nat → Bool)
    (env : Env) (fuel ind idx : Nat) (si : StructInfo) (ls : List Level)
    (doms revInit cargs : List Expr) (structExpr fld : Expr)
    (vArgs vcArgs : List FlatVal) (vFld : FlatVal)
    (heta : isEta ind = true)
    (hpos : 0 < doms.length)
    (hlen : (structExpr :: revInit).length = doms.length)
    (hvlen : vArgs.length = doms.length)
    (hstruct : env.findStruct ind = some si)
    (hwhnf : whnf fuel env structExpr = mkAppList (.const si.ctorName ls) cargs)
    (hcargsLen : cargs.length = si.numParams + si.fieldTypes.length)
    (hfld : listGetOpt cargs (si.numParams + idx) = some fld)
    (hvStruct : flatListGetOpt vArgs (doms.length - 1) = some (.vApp (.vConst si.ctorName ls) vcArgs))
    (hvFld : flatListGetOpt vcArgs (si.numParams + idx) = some vFld) :
    classifyFnShape isEta isCtor isCases (wrapLams doms (.proj ind idx (.bvar 0))) =
      .fnProj ind idx doms.length true ∧
    batchBeta (wrapLams doms (.proj ind idx (.bvar 0))) (structExpr :: revInit) =
      some (.proj ind idx structExpr) ∧
    whnf (fuel + 1) env (.proj ind idx structExpr) = whnf fuel env fld ∧
    evalFnShape (.fnProj ind idx doms.length true) vArgs si.numParams si.ctorName = some vFld := by
  have hpeel := peelLams_wrapLams_nonLam doms (.proj ind idx (.bvar 0)) (by intro d b h; cases h)
  have hblt : Nat.blt 0 doms.length = true := Nat.blt_eq.mpr hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [classifyFnShape, hpeel, hblt, heta]
  · unfold batchBeta
    rw [hlen, lambdaTail_wrapLams]
    simp [Expr.instantiateMany, Expr.lookupArgument, Expr.spineAt, lift_zero]
  · simp [whnf, hwhnf, hstruct, getAppFnArgs_mkAppList_const, hcargsLen, hfld]
  · simp [evalFnShape, hvlen, hblt, hvStruct, fieldOrStuck, hvFld]

/-! ### 6. 64-Bit `EQS` Key Packing (`eqsKey_injective`) -/

private theorem add_mul_pow2_eq_lor (lo hi k : Nat) (hlo : lo < 2 ^ k) :
    lo + hi * 2 ^ k = lo ||| (hi <<< k) := by
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow]
  by_cases hiLt : i < k
  · have hge : ¬ (k ≤ i) := by omega
    have hdiv : (lo + hi * 2 ^ k) / 2 ^ i = lo / 2 ^ i + hi * 2 ^ (k - i) := by
      have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have heven : (hi * 2 ^ (k - i)) % 2 = 0 := by
      have hk : k - i = (k - i - 1) + 1 := by omega
      rw [hk, Nat.pow_succ, ← Nat.mul_assoc]
      omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hdiv,
      hge, decide_false, Bool.false_and, Bool.or_false]
    congr 1
    omega
  · have hge : k ≤ i := by omega
    have hloBit : lo.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      omega)
    have hdiv : (lo + hi * 2 ^ k) / 2 ^ i = hi / 2 ^ (i - k) := by
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hstep : (lo + hi * 2 ^ k) / 2 ^ k = hi := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlo, Nat.zero_add]
      rw [hstep]
    rw [hloBit, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hge, decide_true, Bool.true_and]

private theorem ble_true_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq.mpr h

private theorem ble_false_of_gt {a b : Nat} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr (fun hc => by have := Nat.ble_eq.mp hc; omega)

/-- `eqsKey` is symmetric in its two `ValId` operands. -/
theorem eqsKey_symm (a b : Nat) (res : Bool) :
    eqsKey a b res = eqsKey b a res := by
  unfold eqsKey
  by_cases h : a ≤ b
  · by_cases heq : a = b
    · subst heq; rfl
    · rw [ble_true_of_le h, ble_false_of_gt (by omega)]
      simp
  · rw [ble_false_of_gt (by omega), ble_true_of_le (by omega)]
    simp

/-- Exact equivalence between constructive `eqsKey` and bitwise 64-bit packing
    `((min(a,b) <<< 32) ||| max(a,b)) ||| resBit` on even 32-bit `ValId`s. -/
theorem eqsKey_eq_bitwise (a b : Nat) (res : Bool)
    (ha : isEvenValId a = true) (hb : isEvenValId b = true) :
    eqsKey a b res = (((min a b <<< 32) ||| max a b) ||| (if res then 1 else 0)) := by
  simp only [isEvenValId, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, FLAT_VAL_ID_BOUND] at ha hb
  have hlo : (if Nat.ble a b then a else b) = min a b := by
    by_cases h : a ≤ b
    · rw [ble_true_of_le h, Nat.min_eq_left h]; rfl
    · rw [ble_false_of_gt (by omega), Nat.min_eq_right (by omega)]; rfl
  have hhi : (if Nat.ble a b then b else a) = max a b := by
    by_cases h : a ≤ b
    · rw [ble_true_of_le h, Nat.max_eq_right h]; rfl
    · rw [ble_false_of_gt (by omega), Nat.max_eq_left (by omega)]; rfl
  have hmaxEven : max a b % 2 = 0 := by
    by_cases h : a ≤ b
    · rw [Nat.max_eq_right h]; exact hb.1
    · rw [Nat.max_eq_left (by omega)]; exact ha.1
  have hmaxLt : max a b < 2 ^ 32 := by
    by_cases h : a ≤ b
    · rw [Nat.max_eq_right h]; exact hb.2
    · rw [Nat.max_eq_left (by omega)]; exact ha.2
  have hlow32 : max a b + (if res then 1 else 0) < 2 ^ 32 := by
    cases res <;> simp <;> omega
  have hhiBit : max a b + (if res then 1 else 0) = max a b ||| (if res then 1 else 0) := by
    have hbit : (if res then 1 else 0) < 2 ^ 1 := by cases res <;> decide
    have hlor := add_mul_pow2_eq_lor (if res then 1 else 0) (max a b / 2) 1 hbit
    have hshift : (max a b / 2) <<< 1 = max a b := by
      rw [Nat.shiftLeft_eq]
      omega
    have hsum : (if res then 1 else 0) + (max a b / 2) * 2 ^ 1 =
        max a b + (if res then 1 else 0) := by
      cases res <;> simp <;> omega
    rw [hsum, hshift, Nat.or_comm] at hlor
    exact hlor
  have htop := add_mul_pow2_eq_lor (max a b + (if res then 1 else 0)) (min a b) 32 hlow32
  have hcalc :
      eqsKey a b res = (max a b + (if res then 1 else 0)) + min a b * 2 ^ 32 := by
    unfold eqsKey
    rw [hlo, hhi]
    have hpow32 : FLAT_VAL_ID_BOUND = 2 ^ 32 := rfl
    rw [hpow32]
    dsimp only
    clear hhiBit htop
    omega
  rw [hcalc, htop, Nat.or_comm, hhiBit, Nat.or_assoc]

/-- `eqsKey_injective`: packing `(min(a,b) << 32 | max(a,b)) | resBit` on even 32-bit
    `ValId`s uniquely determines `(min(a,b), max(a,b), resBit)`. -/
theorem eqsKey_injective (a1 b1 a2 b2 : Nat) (r1 r2 : Bool)
    (ha1 : isEvenValId a1 = true) (hb1 : isEvenValId b1 = true)
    (ha2 : isEvenValId a2 = true) (hb2 : isEvenValId b2 = true)
    (heq : eqsKey a1 b1 r1 = eqsKey a2 b2 r2) :
    min a1 b1 = min a2 b2 ∧ max a1 b1 = max a2 b2 ∧ r1 = r2 := by
  simp only [isEvenValId, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, FLAT_VAL_ID_BOUND] at ha1 hb1 ha2 hb2
  unfold eqsKey at heq
  dsimp [FLAT_VAL_ID_BOUND] at heq
  have h1 : (if Nat.ble a1 b1 then a1 else b1) = min a1 b1 := by
    by_cases h : a1 ≤ b1
    · rw [ble_true_of_le h, Nat.min_eq_left h]; rfl
    · rw [ble_false_of_gt (by omega), Nat.min_eq_right (by omega)]; rfl
  have h2 : (if Nat.ble a1 b1 then b1 else a1) = max a1 b1 := by
    by_cases h : a1 ≤ b1
    · rw [ble_true_of_le h, Nat.max_eq_right h]; rfl
    · rw [ble_false_of_gt (by omega), Nat.max_eq_left (by omega)]; rfl
  have h3 : (if Nat.ble a2 b2 then a2 else b2) = min a2 b2 := by
    by_cases h : a2 ≤ b2
    · rw [ble_true_of_le h, Nat.min_eq_left h]; rfl
    · rw [ble_false_of_gt (by omega), Nat.min_eq_right (by omega)]; rfl
  have h4 : (if Nat.ble a2 b2 then b2 else a2) = max a2 b2 := by
    by_cases h : a2 ≤ b2
    · rw [ble_true_of_le h, Nat.max_eq_right h]; rfl
    · rw [ble_false_of_gt (by omega), Nat.max_eq_left (by omega)]; rfl
  rw [h1, h2, h3, h4] at heq
  have hm1E : max a1 b1 % 2 = 0 := by
    by_cases h : a1 ≤ b1
    · rw [Nat.max_eq_right h]; exact hb1.1
    · rw [Nat.max_eq_left (by omega)]; exact ha1.1
  have hm2E : max a2 b2 % 2 = 0 := by
    by_cases h : a2 ≤ b2
    · rw [Nat.max_eq_right h]; exact hb2.1
    · rw [Nat.max_eq_left (by omega)]; exact ha2.1
  have hm1L : max a1 b1 < 4294967296 := by
    by_cases h : a1 ≤ b1
    · rw [Nat.max_eq_right h]; exact hb1.2
    · rw [Nat.max_eq_left (by omega)]; exact ha1.2
  have hm2L : max a2 b2 < 4294967296 := by
    by_cases h : a2 ≤ b2
    · rw [Nat.max_eq_right h]; exact hb2.2
    · rw [Nat.max_eq_left (by omega)]; exact ha2.2
  cases r1 <;> cases r2 <;> simp at heq ⊢ <;> omega

/-- Every packed `eqsKey` on valid even 32-bit `ValId`s fits strictly inside 64 bits. -/
theorem eqsKey_lt_u64 (a b : Nat) (res : Bool)
    (ha : isEvenValId a = true) (hb : isEvenValId b = true) :
    eqsKey a b res < 2 ^ 64 := by
  simp only [isEvenValId, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, FLAT_VAL_ID_BOUND] at ha hb
  unfold eqsKey
  dsimp [FLAT_VAL_ID_BOUND]
  cases h : Nat.ble a b <;> cases res <;> simp <;> omega

/-- Round-trip unpacking recovers `(min(a,b), max(a,b), res)` from `eqsKey a b res`. -/
theorem eqsKey_roundtrip (a b : Nat) (res : Bool)
    (ha : isEvenValId a = true) (hb : isEvenValId b = true) :
    eqsKeyLo (eqsKey a b res) = min a b ∧
    eqsKeyHi (eqsKey a b res) = max a b ∧
    eqsKeyRes (eqsKey a b res) = res := by
  simp only [isEvenValId, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, FLAT_VAL_ID_BOUND] at ha hb
  unfold eqsKeyLo eqsKeyHi eqsKeyRes eqsKey
  dsimp [FLAT_VAL_ID_BOUND]
  by_cases h : a ≤ b
  · rw [ble_true_of_le h, Nat.min_eq_left h, Nat.max_eq_right h]
    cases res <;> simp <;> omega
  · rw [ble_false_of_gt (by omega), Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
    cases res <;> simp <;> omega

/-! ### 7. `Forms[8]` Ring-Buffer Transitivity (`forms8_trans_sound`) -/

private theorem flatListTake_length_le {α : Type} (n : Nat) (xs : List α) :
    (flatListTake n xs).length ≤ n := by
  induction n generalizing xs with
  | zero => simp [flatListTake]
  | succ n ih =>
    cases xs with
    | nil => simp [flatListTake]
    | cons x rest =>
      simp only [flatListTake, List.length_cons]
      have h := ih rest
      omega

/-- `formsPush` always keeps the unfolding buffer within capacity `FORMS_CAP = 8`. -/
theorem formsPush_length_le {α : Type} (buf : List α) (x : α) :
    (formsPush buf x).length ≤ FORMS_CAP :=
  flatListTake_length_le FORMS_CAP (x :: buf)

private theorem formsCommon_spec {α : Type} (eqb : α → α → Bool) (buf1 buf2 : List α) (c : α)
    (hfound : formsCommon eqb buf1 buf2 = some c) :
    c ∈ buf1 ∧ ∃ y ∈ buf2, eqb c y = true := by
  induction buf1 with
  | nil => simp [formsCommon] at hfound
  | cons x xs ih =>
    unfold formsCommon at hfound
    cases hany : buf2.any (fun y => eqb x y) with
    | true =>
      simp only [hany, ↓reduceIte, Option.some.injEq] at hfound
      subst hfound
      simp only [List.any_eq_true] at hany
      exact ⟨List.mem_cons_self .., hany⟩
    | false =>
      simp only [hany, Bool.false_eq_true, ↓reduceIte] at hfound
      obtain ⟨hmem, hy⟩ := ih hfound
      exact ⟨List.mem_cons_of_mem x hmem, hy⟩

/-- `forms8_trans_sound`: if every entry in `buf1` is definitionally equivalent (`R`) to `lhs`,
    every entry in `buf2` is equivalent to `rhs`, and `formsCommon` finds a common value
    between the two `Forms[8]` ring buffers, then `R lhs rhs` holds by symmetry and transitivity. -/
theorem forms8_trans_sound {α : Type} (R : α → α → Prop) (eqb : α → α → Bool)
    (hsym : ∀ x y, R x y → R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (heqb : ∀ x y, eqb x y = true → R x y)
    (lhs rhs common : α) (buf1 buf2 : List α)
    (hbuf1 : ∀ x ∈ buf1, R lhs x)
    (hbuf2 : ∀ y ∈ buf2, R rhs y)
    (hhit : formsCommon eqb buf1 buf2 = some common) :
    R lhs rhs := by
  obtain ⟨hc1, y, hy2, hcy⟩ := formsCommon_spec eqb buf1 buf2 common hhit
  exact htrans lhs common rhs (hbuf1 common hc1)
    (htrans common y rhs (heqb common y hcy) (hsym rhs y (hbuf2 y hy2)))

/-! ### 8. `shared`-Gated Memoization, `VALS_KEEP` Session Reset, and `dualFlatNbECheck_sound` -/

/-- Non-shared expressions (`info.shared = false`) bypass memo lookup completely. -/
theorem memoLookup_unshared_none (info : ExprInfo) (table : List MemoEntry) (key : MemoKey)
    (hunshared : info.shared = false) :
    memoLookup info table key = none := by
  simp [memoLookup, memoAllowed, hunshared]

/-- Non-shared expressions (`info.shared = false`) never pollute the memo table. -/
theorem memoInsert_unshared_noop (info : ExprInfo) (table : List MemoEntry) (entry : MemoEntry)
    (hunshared : info.shared = false) :
    memoInsert info table entry = table := by
  simp [memoInsert, memoAllowed, hunshared]

/-- Bounded session reset (`valsTop > valsKeep`) atomically clears `vals`, `valHt`, `memo`,
    and `eqs` together and advances `epoch`, guaranteeing zero stale `ValId`s survive reset. -/
theorem sessionReset_clears_all (st : SessionState)
    (htrigger : needsSessionReset st = true) :
    let st' := sessionReset st
    st'.epoch = st.epoch + 1 ∧
    st'.valsTop = 0 ∧
    st'.vals = [] ∧
    st'.valHt = [] ∧
    st'.memo = [] ∧
    st'.eqs = [] := by
  simp [sessionReset, htrigger]

/-- `dualFlatNbECheck_sound`: whenever the fast engine `fast` is accept-sound for `ref`,
    any declaration accepted by `dualFlatNbECheck fast ref` is valid under `ref`. -/
theorem dualFlatNbECheck_sound
    (fast : Env → Decl → NbEResult) (ref : Env → Decl → Bool)
    (hsound : AcceptSound fast ref) (env : Env) (d : Decl)
    (hacc : dualFlatNbECheck fast ref env d = true) :
    ref env d = true := by
  unfold dualFlatNbECheck at hacc
  cases h : fast env d with
  | accept => exact hsound env d h
  | fallback =>
    rw [h] at hacc
    exact hacc

/-- Unconditional completeness of `dualFlatNbECheck`. -/
theorem dualFlatNbECheck_complete
    (fast : Env → Decl → NbEResult) (ref : Env → Decl → Bool)
    (env : Env) (d : Decl) (href : ref env d = true) :
    dualFlatNbECheck fast ref env d = true := by
  unfold dualFlatNbECheck
  cases fast env d with
  | accept => rfl
  | fallback => exact href

/-- Exact boolean equivalence between `dualFlatNbECheck fast ref` and `ref`. -/
theorem dualFlatNbECheck_eq_ref
    (fast : Env → Decl → NbEResult) (ref : Env → Decl → Bool)
    (hsound : AcceptSound fast ref) (env : Env) (d : Decl) :
    dualFlatNbECheck fast ref env d = ref env d := by
  cases href : ref env d with
  | true => exact dualFlatNbECheck_complete fast ref env d href
  | false =>
    cases hdual : dualFlatNbECheck fast ref env d with
    | false => rfl
    | true =>
      have ht := dualFlatNbECheck_sound fast ref hsound env d hdual
      rw [href] at ht
      cases ht

/-- The concrete Wave 14-A/14-B accept-only fast checker `flatNbECheckDecl` is accept-sound
    relative to the verified reference kernel `checkDecl`. -/
theorem flatNbECheckDecl_acceptSound (fuel : Nat) :
    AcceptSound (flatNbECheckDecl fuel) (refCheckDeclBool fuel) :=
  nbeCheckDecl_acceptSound fuel

end Titanium.Metatheory
