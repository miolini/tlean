import Titanium.Kernel.NbE

namespace Titanium.Metatheory

open Titanium.Kernel

/-- Accept-soundness predicate for a fast-path accept-only declaration checker `fast`
    relative to a reference kernel checker `ref`. -/
def AcceptSound (fast : Env → Decl → NbEResult) (ref : Env → Decl → Bool) : Prop :=
  ∀ (env : Env) (d : Decl), fast env d = .accept → ref env d = true

/-- Accept-only soundness of `dualCheckDecl`: whenever `fast` is accept-sound for `ref`,
    any declaration accepted by `dualCheckDecl fast ref` is accepted by `ref`. -/
theorem dualCheckDecl_sound
    (fast : Env → Decl → NbEResult) (ref : Env → Decl → Bool)
    (hsound : AcceptSound fast ref) (env : Env) (d : Decl)
    (hacc : dualCheckDecl fast ref env d = true) :
    ref env d = true := by
  unfold dualCheckDecl at hacc
  cases h : fast env d with
  | accept => exact hsound env d h
  | fallback =>
    rw [h] at hacc
    exact hacc

/-- Unconditional completeness of `dualCheckDecl`: every declaration accepted by `ref`
    is also accepted by `dualCheckDecl fast ref`, regardless of `fast`. -/
theorem dualCheckDecl_complete
    (fast : Env → Decl → NbEResult) (ref : Env → Decl → Bool)
    (env : Env) (d : Decl) (href : ref env d = true) :
    dualCheckDecl fast ref env d = true := by
  unfold dualCheckDecl
  cases fast env d with
  | accept => rfl
  | fallback => exact href

/-- Exact equivalence of `dualCheckDecl fast ref` and `ref` whenever `fast` is accept-sound. -/
theorem dualCheckDecl_iff_ref
    (fast : Env → Decl → NbEResult) (ref : Env → Decl → Bool)
    (hsound : AcceptSound fast ref) (env : Env) (d : Decl) :
    dualCheckDecl fast ref env d = true ↔ ref env d = true :=
  ⟨dualCheckDecl_sound fast ref hsound env d, dualCheckDecl_complete fast ref env d⟩

/-- Boolean equality between `dualCheckDecl fast ref` and `ref` whenever `fast` is accept-sound. -/
theorem dualCheckDecl_eq_ref
    (fast : Env → Decl → NbEResult) (ref : Env → Decl → Bool)
    (hsound : AcceptSound fast ref) (env : Env) (d : Decl) :
    dualCheckDecl fast ref env d = ref env d := by
  cases href : ref env d with
  | true => exact dualCheckDecl_complete fast ref env d href
  | false =>
    cases hdual : dualCheckDecl fast ref env d with
    | false => rfl
    | true =>
      have ht := dualCheckDecl_sound fast ref hsound env d hdual
      rw [href] at ht
      cases ht

/-- Helper: when `nbeCheckDeclHeader env d = true`, `env.addDecl d` succeeds. -/
private theorem addDecl_ok_of_header (env : Env) (d : Decl)
    (h1 : env.contains d.name = false)
    (h2 : d.deps.contains d.name = false)
    (h3 : d.deps.all (fun (dep : Nat) => env.contains dep) = true)
    (h4 : env.decls.length < env.capacity) :
    env.addDecl d = .ok { env with decls := d :: env.decls } := by
  unfold Env.addDecl
  have hge : ¬ (env.decls.length ≥ env.capacity) := Nat.not_le.mpr h4
  have hnotmem : d.name ∉ d.deps := by simpa using h2
  simp [h1, hnotmem, h3, hge]

/-- The concrete Wave 12-B accept-only fast checker `nbeCheckDecl` is accept-sound
    relative to the verified kernel `checkDecl`. -/
theorem nbeCheckDecl_acceptSound (fuel : Nat) :
    AcceptSound (nbeCheckDecl fuel) (refCheckDeclBool fuel) := by
  intro env d hacc
  cases fuel with
  | zero => cases hacc
  | succ f1 =>
    cases f1 with
    | zero => cases hacc
    | succ f =>
      simp only [nbeCheckDecl] at hacc
      cases hhdr : nbeCheckDeclHeader env d with
      | false => simp [hhdr] at hacc
      | true =>
        simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
        simp only [nbeCheckDeclHeader, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hhdr
        rcases hhdr with ⟨⟨⟨⟨⟨⟨huniq, hlpTy⟩, hcsTy⟩, hnotCont⟩, hnotSelf⟩, hallDeps⟩, hcap⟩
        have hadd := addDecl_ok_of_header env d hnotCont hnotSelf hallDeps hcap
        cases hty : d.type with
        | sort uTy =>
          rw [hty] at hlpTy hcsTy
          cases hval : d.value with
          | none =>
            simp only [refCheckDeclBool, checkDecl, huniq, hty, hval, hlpTy, hcsTy,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hinf : inferType (f + 1 + 1) env [] (.sort uTy) = .ok (.sort (.succ uTy)) := rfl
            have hens : ensureSort (f + 1 + 1) env (.sort (.succ uTy)) = .ok (.succ uTy) := rfl
            simp [hinf, hens, hadd]
          | some v =>
            cases hv : v with
            | sort uVal =>
              simp only [hty, hval, hv] at hacc
              split at hacc
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                rcases hcond with ⟨⟨hlpV, hcsV⟩, heqv⟩
                simp only [refCheckDeclBool, checkDecl, huniq, hty, hval, hv, hlpTy, hcsTy,
                  hlpV, hcsV, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hinfTy : inferType (f + 1 + 1) env [] (.sort uTy) = .ok (.sort (.succ uTy)) := rfl
                have hensTy : ensureSort (f + 1 + 1) env (.sort (.succ uTy)) = .ok (.succ uTy) := rfl
                have hinfVal : inferType (f + 1 + 1) env [] (.sort uVal) = .ok (.sort (.succ uVal)) := rfl
                have hdeq : isDefEqCtx (f + 1 + 1) env [] (.sort uTy) (.sort (.succ uVal)) = true := by
                  simp [isDefEqCtx, kernelStep, whnf, heqv]
                simp [hinfTy, hensTy, hinfVal, hdeq, hadd]
              · cases hacc
            | _ =>
              simp [hty, hval, hv] at hacc
        | _ =>
          simp [hty] at hacc

/-- Combining `nbeCheckDecl` with `refCheckDeclBool` yields a checker identical to `refCheckDeclBool`. -/
theorem dualCheckDecl_nbeCheckDecl_eq_ref (fuel : Nat) (env : Env) (d : Decl) :
    dualCheckDecl (nbeCheckDecl fuel) (refCheckDeclBool fuel) env d =
      refCheckDeclBool fuel env d :=
  dualCheckDecl_eq_ref (nbeCheckDecl fuel) (refCheckDeclBool fuel)
    (nbeCheckDecl_acceptSound fuel) env d

/-- Bitwise OR equals addition on disjoint bit ranges: `lo < 2^k -> lo + hi * 2^k = lo ||| (hi <<< k)`. -/
private theorem add_mul_two_pow_eq_lor (lo hi k : Nat) (hlo : lo < 2 ^ k) :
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

/-- Exact equivalence between constructive `vAppKey` and 64-bit bitwise packing
    `(3 ||| (fnVal <<< 8) ||| (argVal <<< 32))` on 24-bit `ValId`s. -/
theorem vAppKey_eq_bitwise (fnVal argVal : Nat) (hfn : fnVal < VAL_ID_BOUND) :
    vAppKey fnVal argVal = (3 ||| (fnVal <<< 8) ||| (argVal <<< 32)) := by
  have h1 : 3 + fnVal * 2 ^ 8 = 3 ||| (fnVal <<< 8) :=
    add_mul_two_pow_eq_lor 3 fnVal 8 (by decide)
  have hbound : 3 + fnVal * 2 ^ 8 < 2 ^ 32 := by
    dsimp [VAL_ID_BOUND] at hfn
    omega
  have h2 := add_mul_two_pow_eq_lor (3 + fnVal * 2 ^ 8) argVal 32 hbound
  calc
    vAppKey fnVal argVal = (3 + fnVal * 2 ^ 8) + argVal * 2 ^ 32 := by
      simp [vAppKey, VAL_TAG_APP]
    _ = (3 + fnVal * 2 ^ 8) ||| (argVal <<< 32) := h2
    _ = (3 ||| (fnVal <<< 8)) ||| (argVal <<< 32) := by rw [h1]

/-- 64-bit `VApp` hash-cons key `vAppKey` is injective on 24-bit `ValId`s (`< 2^24`). -/
theorem vAppKey_injective (fn1 arg1 fn2 arg2 : Nat)
    (hfn1 : fn1 < VAL_ID_BOUND) (_harg1 : arg1 < VAL_ID_BOUND)
    (hfn2 : fn2 < VAL_ID_BOUND) (_harg2 : arg2 < VAL_ID_BOUND)
    (heq : vAppKey fn1 arg1 = vAppKey fn2 arg2) :
    fn1 = fn2 ∧ arg1 = arg2 := by
  dsimp [vAppKey, VAL_TAG_APP, VAL_ID_BOUND] at heq hfn1 hfn2
  omega

/-- Bitwise 64-bit `VApp` hash-cons key `(3 ||| (fnVal <<< 8) ||| (argVal <<< 32))`
    is injective on 24-bit `ValId`s (`< 2^24`). -/
theorem vAppKey_bitwise_injective (fn1 arg1 fn2 arg2 : Nat)
    (hfn1 : fn1 < VAL_ID_BOUND) (harg1 : arg1 < VAL_ID_BOUND)
    (hfn2 : fn2 < VAL_ID_BOUND) (harg2 : arg2 < VAL_ID_BOUND)
    (heq : (3 ||| (fn1 <<< 8) ||| (arg1 <<< 32)) =
           (3 ||| (fn2 <<< 8) ||| (arg2 <<< 32))) :
    fn1 = fn2 ∧ arg1 = arg2 := by
  rw [← vAppKey_eq_bitwise fn1 arg1 hfn1, ← vAppKey_eq_bitwise fn2 arg2 hfn2] at heq
  exact vAppKey_injective fn1 arg1 fn2 arg2 hfn1 harg1 hfn2 harg2 heq

/-- Every valid 24-bit `VApp` hash-cons key fits strictly inside an unsigned 64-bit word. -/
theorem vAppKey_lt_u64 (fnVal argVal : Nat)
    (hfn : fnVal < VAL_ID_BOUND) (harg : argVal < VAL_ID_BOUND) :
    vAppKey fnVal argVal < 2 ^ 64 := by
  dsimp [vAppKey, VAL_TAG_APP, VAL_ID_BOUND] at *
  omega

/-- Distinct low-byte variant tags (`< 256`) produce disjoint hash-cons keys. -/
theorem vKey_tag_disjoint (tag1 tag2 p1 p2 : Nat)
    (ht1 : tag1 < 256) (ht2 : tag2 < 256) (hne : tag1 ≠ tag2) :
    tag1 + p1 * 256 ≠ tag2 + p2 * 256 := by
  omega

/-- `vSortKey` equals `VAL_TAG_SORT ||| (lvlId <<< 8)` and is injective on level IDs. -/
theorem vSortKey_eq_bitwise (lvlId : Nat) :
    vSortKey lvlId = (VAL_TAG_SORT ||| (lvlId <<< 8)) := by
  simpa [vSortKey, VAL_TAG_SORT] using add_mul_two_pow_eq_lor 0 lvlId 8 (by decide)

theorem vSortKey_injective (l1 l2 : Nat) (heq : vSortKey l1 = vSortKey l2) :
    l1 = l2 := by
  dsimp [vSortKey, VAL_TAG_SORT] at heq
  omega

/-- `vLVarKey` equals `VAL_TAG_LVAR ||| (depth <<< 8)` and is injective on depths. -/
theorem vLVarKey_eq_bitwise (depth : Nat) :
    vLVarKey depth = (VAL_TAG_LVAR ||| (depth <<< 8)) := by
  simpa [vLVarKey, VAL_TAG_LVAR] using add_mul_two_pow_eq_lor 1 depth 8 (by decide)

theorem vLVarKey_injective (d1 d2 : Nat) (heq : vLVarKey d1 = vLVarKey d2) :
    d1 = d2 := by
  dsimp [vLVarKey, VAL_TAG_LVAR] at heq
  omega

/-- `vConstKey` equals `VAL_TAG_CONST ||| (cid <<< 8) ||| (lvlListId <<< 32)` and is injective. -/
theorem vConstKey_eq_bitwise (cid lvlListId : Nat) (hcid : cid < VAL_ID_BOUND) :
    vConstKey cid lvlListId = (VAL_TAG_CONST ||| (cid <<< 8) ||| (lvlListId <<< 32)) := by
  have h1 : 2 + cid * 2 ^ 8 = 2 ||| (cid <<< 8) :=
    add_mul_two_pow_eq_lor 2 cid 8 (by decide)
  have hbound : 2 + cid * 2 ^ 8 < 2 ^ 32 := by
    dsimp [VAL_ID_BOUND] at hcid
    omega
  have h2 := add_mul_two_pow_eq_lor (2 + cid * 2 ^ 8) lvlListId 32 hbound
  calc
    vConstKey cid lvlListId = (2 + cid * 2 ^ 8) + lvlListId * 2 ^ 32 := by
      simp [vConstKey, VAL_TAG_CONST]
    _ = (2 + cid * 2 ^ 8) ||| (lvlListId <<< 32) := h2
    _ = (VAL_TAG_CONST ||| (cid <<< 8)) ||| (lvlListId <<< 32) := by
      rw [h1]; rfl

theorem vConstKey_injective (c1 l1 c2 l2 : Nat)
    (hc1 : c1 < VAL_ID_BOUND) (hc2 : c2 < VAL_ID_BOUND)
    (heq : vConstKey c1 l1 = vConstKey c2 l2) :
    c1 = c2 ∧ l1 = l2 := by
  dsimp [vConstKey, VAL_TAG_CONST, VAL_ID_BOUND] at heq hc1 hc2
  omega

/-- `vProjKey` equals `VAL_TAG_PROJ ||| (cid <<< 8) ||| (idx <<< 24) ||| (structVal <<< 32)`
    and is injective on `(16-bit cid, 8-bit idx, structVal)`. -/
theorem vProjKey_eq_bitwise (cid idx structVal : Nat)
    (hcid : cid < 2 ^ 16) (hidx : idx < 2 ^ 8) :
    vProjKey cid idx structVal =
      (VAL_TAG_PROJ ||| (cid <<< 8) ||| (idx <<< 24) ||| (structVal <<< 32)) := by
  have h1 : 4 + cid * 2 ^ 8 = 4 ||| (cid <<< 8) :=
    add_mul_two_pow_eq_lor 4 cid 8 (by decide)
  have hb1 : 4 + cid * 2 ^ 8 < 2 ^ 24 := by omega
  have h2 := add_mul_two_pow_eq_lor (4 + cid * 2 ^ 8) idx 24 hb1
  have hb2 : 4 + cid * 2 ^ 8 + idx * 2 ^ 24 < 2 ^ 32 := by omega
  have h3 := add_mul_two_pow_eq_lor (4 + cid * 2 ^ 8 + idx * 2 ^ 24) structVal 32 hb2
  calc
    vProjKey cid idx structVal =
        (4 + cid * 2 ^ 8 + idx * 2 ^ 24) + structVal * 2 ^ 32 := by
      simp [vProjKey, VAL_TAG_PROJ]
    _ = (4 + cid * 2 ^ 8 + idx * 2 ^ 24) ||| (structVal <<< 32) := h3
    _ = ((4 + cid * 2 ^ 8) ||| (idx <<< 24)) ||| (structVal <<< 32) := by rw [h2]
    _ = ((VAL_TAG_PROJ ||| (cid <<< 8)) ||| (idx <<< 24)) ||| (structVal <<< 32) := by
      rw [h1]; rfl

theorem vProjKey_injective (c1 i1 s1 c2 i2 s2 : Nat)
    (hc1 : c1 < 2 ^ 16) (hi1 : i1 < 2 ^ 8)
    (hc2 : c2 < 2 ^ 16) (hi2 : i2 < 2 ^ 8)
    (heq : vProjKey c1 i1 s1 = vProjKey c2 i2 s2) :
    c1 = c2 ∧ i1 = i2 ∧ s1 = s2 := by
  dsimp [vProjKey, VAL_TAG_PROJ] at heq
  omega

/-- Definitional equality predicate backed by the verified kernel `isDefEqCtx`. -/
def IsDefEq (fuel : Nat) (env : Env) (ctx : List Expr) (e1 e2 : Expr) : Prop :=
  isDefEqCtx fuel env ctx e1 e2 = true

/-- Proof irrelevance under `IsDefEq`: any two non-type proofs of definitionally equal
    `Prop` types are definitionally equal in the verified kernel. -/
theorem IsDefEq.proofIrrel (fuel : Nat) (env : Env) (ctx : List Expr)
    (e1 e2 ty1 ty2 : Expr)
    (h1 : isSortOrForall (whnf fuel env e1) = false)
    (h2 : isSortOrForall (whnf fuel env e2) = false)
    (ht1 : inferType fuel env ctx (whnf fuel env e1) = .ok ty1)
    (ht2 : inferType fuel env ctx (whnf fuel env e2) = .ok ty2)
    (hprop : isPropType fuel env ctx ty1 = true)
    (hdeq : IsDefEq fuel env ctx ty1 ty2) :
    IsDefEq (fuel + 1) env ctx e1 e2 := by
  unfold isPropType at hprop
  cases htySort : inferType fuel env ctx ty1 with
  | error _ => simp [htySort] at hprop
  | ok tySort =>
    simp only [htySort] at hprop
    cases hens : ensureSort fuel env tySort with
    | error _ => simp [hens] at hprop
    | ok u =>
      simp only [hens] at hprop
      unfold IsDefEq isDefEqCtx at hdeq ⊢
      unfold inferType at ht1 ht2 htySort
      simp only [kernelStep]
      have hite : ∀ (b c : Bool), c = true → (if b = true then true else c) = true := by
        intro b c hc
        cases b <;> simp [hc]
      apply hite
      simp [h1, h2, ht1, ht2, htySort, hens, uniqueInhabitant, hprop, hdeq]

/-- Eliminating a canonical `vProof` in `Rec` or `Proj` always returns `.fallback`. -/
theorem vProofElimFallback (kind : NbEElimKind) (propTyVal : Nat) :
    nbeElimGuard kind (.vProof propTyVal) = .fallback := by
  cases kind <;> rfl

/-- Combined soundness of `VProof` canonicalization:
    (1) any two well-typed proofs of definitionally equal `Prop` types are definitionally
        equal under `IsDefEq` (`IsDefEq.proofIrrel`), and
    (2) eliminating a `vProof` scrutinee in `Rec` or `Proj` always returns `.fallback`
        (`vProofElimFallback`). -/
theorem vProof_sound (fuel : Nat) (env : Env) (ctx : List Expr)
    (e1 e2 ty1 ty2 : Expr) (kind : NbEElimKind) (propTyVal : Nat)
    (h1 : isSortOrForall (whnf fuel env e1) = false)
    (h2 : isSortOrForall (whnf fuel env e2) = false)
    (ht1 : inferType fuel env ctx (whnf fuel env e1) = .ok ty1)
    (ht2 : inferType fuel env ctx (whnf fuel env e2) = .ok ty2)
    (hprop : isPropType fuel env ctx ty1 = true)
    (hdeq : IsDefEq fuel env ctx ty1 ty2) :
    IsDefEq (fuel + 1) env ctx e1 e2 ∧
      nbeElimGuard kind (.vProof propTyVal) = .fallback :=
  ⟨IsDefEq.proofIrrel fuel env ctx e1 e2 ty1 ty2 h1 h2 ht1 ht2 hprop hdeq,
   vProofElimFallback kind propTyVal⟩

/-- Exact Wave 12-B NbE arena layout disjointness and containment strictly inside
    `[300,000,000 .. 360,000,000)` (`V_AOS`, `V_HC`, `V_ENV`, `V_LVL`, `V_LVL_MEMO`,
    `NBE_LCTX`, `NBE_DAG`, `V_DEQ_MEMO`). -/
theorem nbeArenaLayout_disjoint :
    300000000 = OFF_NBE_BASE ∧
    OFF_NBE_BASE = OFF_V_AOS ∧
    OFF_V_AOS + V_AOS_CAP * V_AOS_STRIDE = OFF_V_HC ∧
    OFF_V_HC + V_HC_CAP * V_HC_STRIDE = OFF_V_ENV ∧
    OFF_V_ENV + V_ENV_CAP * V_ENV_STRIDE = OFF_V_LVL ∧
    OFF_V_LVL + V_LVL_CAP * V_LVL_STRIDE = OFF_V_LVL_MEMO ∧
    OFF_V_LVL_MEMO + V_LVL_MEMO_CAP * V_LVL_MEMO_STRIDE = OFF_NBE_LCTX ∧
    OFF_NBE_LCTX + NBE_LCTX_CAP * NBE_LCTX_STRIDE = OFF_NBE_DAG ∧
    OFF_NBE_DAG + NBE_DAG_CAP * NBE_DAG_STRIDE = OFF_V_DEQ_MEMO ∧
    OFF_V_DEQ_MEMO + V_DEQ_CAP * V_DEQ_STRIDE = OFF_NBE_END ∧
    OFF_V_AOS < OFF_V_HC ∧
    OFF_V_HC < OFF_V_ENV ∧
    OFF_V_ENV < OFF_V_LVL ∧
    OFF_V_LVL < OFF_V_LVL_MEMO ∧
    OFF_V_LVL_MEMO < OFF_NBE_LCTX ∧
    OFF_NBE_LCTX < OFF_NBE_DAG ∧
    OFF_NBE_DAG < OFF_V_DEQ_MEMO ∧
    OFF_V_DEQ_MEMO < OFF_NBE_END ∧
    OFF_NBE_END < OFF_NBE_LIMIT ∧
    OFF_NBE_LIMIT = 360000000 := by
  decide

/-- Parametric index bounds: every valid entry `(i, w)` in `V_AOS`, `V_HC`, `NBE_DAG`,
    and `V_DEQ_MEMO` lands strictly inside its own sub-arena and inside `[300M .. 360M)`. -/
theorem nbeArenaLayout_indexBounds
    (iAos wAos iHc wHc iDag wDag iDeq wDeq : Nat)
    (hAos : iAos < V_AOS_CAP) (hwAos : wAos < V_AOS_STRIDE)
    (hHc : iHc < V_HC_CAP) (hwHc : wHc < V_HC_STRIDE)
    (hDag : iDag < NBE_DAG_CAP) (hwDag : wDag < NBE_DAG_STRIDE)
    (hDeq : iDeq < V_DEQ_CAP) (hwDeq : wDeq < V_DEQ_STRIDE) :
    (OFF_NBE_BASE ≤ OFF_V_AOS + iAos * V_AOS_STRIDE + wAos ∧
     OFF_V_AOS + iAos * V_AOS_STRIDE + wAos < OFF_V_HC) ∧
    (OFF_V_HC ≤ OFF_V_HC + iHc * V_HC_STRIDE + wHc ∧
     OFF_V_HC + iHc * V_HC_STRIDE + wHc < OFF_V_ENV) ∧
    (OFF_NBE_DAG ≤ OFF_NBE_DAG + iDag * NBE_DAG_STRIDE + wDag ∧
     OFF_NBE_DAG + iDag * NBE_DAG_STRIDE + wDag < OFF_V_DEQ_MEMO) ∧
    (OFF_V_DEQ_MEMO ≤ OFF_V_DEQ_MEMO + iDeq * V_DEQ_STRIDE + wDeq ∧
     OFF_V_DEQ_MEMO + iDeq * V_DEQ_STRIDE + wDeq < OFF_NBE_LIMIT) := by
  dsimp [OFF_NBE_BASE, OFF_NBE_LIMIT,
    OFF_V_AOS, V_AOS_CAP, V_AOS_STRIDE,
    OFF_V_HC, V_HC_CAP, V_HC_STRIDE,
    OFF_V_ENV, V_ENV_CAP, V_ENV_STRIDE,
    OFF_V_LVL, V_LVL_CAP, V_LVL_STRIDE,
    OFF_V_LVL_MEMO, V_LVL_MEMO_CAP, V_LVL_MEMO_STRIDE,
    OFF_NBE_LCTX, NBE_LCTX_CAP, NBE_LCTX_STRIDE,
    OFF_NBE_DAG, NBE_DAG_CAP, NBE_DAG_STRIDE,
    OFF_V_DEQ_MEMO, V_DEQ_CAP, V_DEQ_STRIDE] at *
  omega

end Titanium.Metatheory
