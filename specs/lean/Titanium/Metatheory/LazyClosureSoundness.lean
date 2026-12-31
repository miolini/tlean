import Titanium.Kernel.LazyClosure

namespace Titanium.Metatheory

open Titanium.Kernel

/-!
# Wave 12-C Metatheory Soundness Proofs

Proves:
1. Flat bump-frame push/pop/lookup correctness, 64-bit `LazyClo` packing injectivity,
   and bounded deferred arg-pair queue capacity (`<= 6`).
2. `symPlanCheck_instEq` & `symPlanCheck_sound`: verified compiled symbolic equality plans
   imply exact instantiated expression equality and kernel definitional equality.
3. `bvarMaskCache_sound` (via mutual induction on `kernelStep`): free-BVar-masked
   context-reusable `inferType` and `isDefEqCtx` cache soundness.
4. `lazyArenaLayout_disjoint` & `lazyArenaLayout_indexBounds`: pairwise interval
   disjointness of all 11 Wave 12-C sub-arenas strictly inside `[300M .. 360M)` and
   strictly within `LAZY_K_HEAP_WORDS = 2,143,450,496 < 2^31`.
5. `dualLazyCheck_sound` & `lazyCheckDecl_acceptSound`: accept-only fast engine
   soundness relative to the verified reference kernel `checkDecl`.
-/

/-! ## 1. Flat Bump-Frame Stack, `LazyClo` Packing, and Bounded Deferred Queue -/

/-- Pushing a flat frame onto the bump stack and popping back to `savedBase`
    restores the exact prior stack without leaking slots. -/
theorem lazyEnvPush_pop (stack args : List LazyClo) :
    let pushed := lazyEnvPush stack args
    lazyEnvPop pushed.1 pushed.2.1 = stack := by
  simp [lazyEnvPush, lazyEnvPop]

private theorem lazyCloAt_append_right (xs ys : List LazyClo) (i : Nat) :
    lazyCloAt (xs ++ ys) (xs.length + i) = lazyCloAt ys i := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons]
    have h : rest.length + 1 + i = (rest.length + i) + 1 := by omega
    rw [h]
    exact ih

/-- Looking up De Bruijn index `idx < args.length` in a freshly pushed flat frame
    returns the exact closure at `args.length - 1 - idx`. -/
theorem lazyEnvPush_lookup (stack args : List LazyClo) (idx : Nat)
    (hidx : idx < args.length) :
    let pushed := lazyEnvPush stack args
    lazyEnvLookup pushed.1 pushed.2.1 pushed.2.2 idx =
      lazyCloAt args (args.length - 1 - idx) := by
  simp only [lazyEnvPush, lazyEnvLookup, Nat.blt_eq, hidx, ↓reduceIte]
  exact lazyCloAt_append_right stack args (args.length - 1 - idx)

/-- 64-bit `LazyClo` word 0 packing (`exprId + lenvId * 2^32`) is injective on 32-bit fields. -/
theorem packLazyCloWord0_injective (c1 c2 : LazyClo)
    (he1 : c1.exprId < LAZY_FIELD32_BOUND) (he2 : c2.exprId < LAZY_FIELD32_BOUND)
    (heq : packLazyCloWord0 c1 = packLazyCloWord0 c2) :
    c1.exprId = c2.exprId ∧ c1.lenvId = c2.lenvId := by
  dsimp [packLazyCloWord0, LAZY_FIELD32_BOUND] at *
  omega

/-- 64-bit `LazyClo` word 1 packing (`envBase + envLen * 2^32`) is injective on 32-bit fields. -/
theorem packLazyCloWord1_injective (c1 c2 : LazyClo)
    (hb1 : c1.envBase < LAZY_FIELD32_BOUND) (hb2 : c2.envBase < LAZY_FIELD32_BOUND)
    (heq : packLazyCloWord1 c1 = packLazyCloWord1 c2) :
    c1.envBase = c2.envBase ∧ c1.envLen = c2.envLen := by
  dsimp [packLazyCloWord1, LAZY_FIELD32_BOUND] at *
  omega

/-- Packed 64-bit `LazyClo` words fit strictly inside `< 2^64` on 32-bit fields. -/
theorem packLazyClo_lt_u64 (c : LazyClo)
    (he : c.exprId < LAZY_FIELD32_BOUND) (hl : c.lenvId < LAZY_FIELD32_BOUND)
    (hb : c.envBase < LAZY_FIELD32_BOUND) (hn : c.envLen < LAZY_FIELD32_BOUND) :
    packLazyCloWord0 c < 2 ^ 64 ∧ packLazyCloWord1 c < 2 ^ 64 := by
  dsimp [packLazyCloWord0, packLazyCloWord1, LAZY_FIELD32_BOUND] at *
  omega

/-- Pushing onto the bounded deferred arg-pair queue preserves `length <= LAZY_DEFER_MAX`
    and returns `none` on overflow (`q.length >= 6`). -/
theorem deferPush_bound {α : Type} (q : List α) (pair : α) (q' : List α)
    (h : deferPush q pair = some q') :
    q'.length = q.length + 1 ∧ q'.length ≤ LAZY_DEFER_MAX := by
  unfold deferPush at h
  cases hlt : Nat.blt q.length LAZY_DEFER_MAX with
  | false => simp [hlt] at h
  | true =>
    simp only [hlt, ↓reduceIte] at h
    injection h with hq
    subst hq
    have hlt' : q.length < LAZY_DEFER_MAX := Nat.blt_eq.mp hlt
    exact ⟨rfl, hlt'⟩

theorem deferPush_overflow_none {α : Type} (q : List α) (pair : α)
    (hfull : LAZY_DEFER_MAX ≤ q.length) :
    deferPush q pair = none := by
  unfold deferPush
  cases hlt : Nat.blt q.length LAZY_DEFER_MAX with
  | false => rfl
  | true =>
    have hlt' : q.length < LAZY_DEFER_MAX := Nat.blt_eq.mp hlt
    omega

/-! ## 2. Compiled Symbolic Equality Plan Soundness (`symPlanCheck_sound`) -/

private theorem level_eqb_eq : ∀ (l1 l2 : Level), Level.eqb l1 l2 = true → l1 = l2 := by
  intro l1
  induction l1 with
  | zero =>
    intro l2 h
    cases l2 <;> first | rfl | (simp [Level.eqb] at h)
  | succ a ih =>
    intro l2 h
    cases l2 with
    | succ b => rw [ih b h]
    | _ => simp [Level.eqb] at h
  | max a1 a2 ih1 ih2 =>
    intro l2 h
    cases l2 with
    | max b1 b2 =>
      simp only [Level.eqb, Bool.and_eq_true] at h
      rw [ih1 b1 h.1, ih2 b2 h.2]
    | _ => simp [Level.eqb] at h
  | imax a1 a2 ih1 ih2 =>
    intro l2 h
    cases l2 with
    | imax b1 b2 =>
      simp only [Level.eqb, Bool.and_eq_true] at h
      rw [ih1 b1 h.1, ih2 b2 h.2]
    | _ => simp [Level.eqb] at h
  | param n1 =>
    intro l2 h
    cases l2 with
    | param n2 =>
      have hn : n1 = n2 := beq_iff_eq.mp h
      rw [hn]
    | _ => simp [Level.eqb] at h

private theorem lazyListNatEqb_eq : ∀ (xs ys : List Nat), lazyListNatEqb xs ys = true → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons _ _ => simp [lazyListNatEqb] at h
  | cons x xr ih =>
    intro ys h
    cases ys with
    | nil => simp [lazyListNatEqb] at h
    | cons y yr =>
      simp only [lazyListNatEqb, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ih yr h.2]

private theorem lazyLitEqb_eq (l1 l2 : Literal) (h : lazyLitEqb l1 l2 = true) : l1 = l2 := by
  cases l1 with
  | natVal x =>
    cases l2 with
    | natVal y =>
      have hxy : x = y := beq_iff_eq.mp h
      rw [hxy]
    | strVal _ => simp [lazyLitEqb] at h
  | strVal xs =>
    cases l2 with
    | natVal _ => simp [lazyLitEqb] at h
    | strVal ys => rw [lazyListNatEqb_eq xs ys h]

private theorem lazyListLevelEqb_eq :
    ∀ (xs ys : List Level), lazyListLevelEqb xs ys = true → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons _ _ => simp [lazyListLevelEqb] at h
  | cons x xr ih =>
    intro ys h
    cases ys with
    | nil => simp [lazyListLevelEqb] at h
    | cons y yr =>
      simp only [lazyListLevelEqb, Bool.and_eq_true] at h
      rw [level_eqb_eq x y h.1, ih yr h.2]

private theorem lazyExprEqb_eq : ∀ (e1 e2 : Expr), lazyExprEqb e1 e2 = true → e1 = e2 := by
  intro e1
  induction e1 with
  | bvar i1 =>
    intro e2 h
    cases e2 with
    | bvar i2 => rw [beq_iff_eq.mp h]
    | _ => simp [lazyExprEqb] at h
  | sort u1 =>
    intro e2 h
    cases e2 with
    | sort u2 => rw [level_eqb_eq u1 u2 h]
    | _ => simp [lazyExprEqb] at h
  | const n1 ls1 =>
    intro e2 h
    cases e2 with
    | const n2 ls2 =>
      simp only [lazyExprEqb, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, lazyListLevelEqb_eq ls1 ls2 h.2]
    | _ => simp [lazyExprEqb] at h
  | app f1 a1 ih1 ih2 =>
    intro e2 h
    cases e2 with
    | app f2 a2 =>
      simp only [lazyExprEqb, Bool.and_eq_true] at h
      rw [ih1 f2 h.1, ih2 a2 h.2]
    | _ => simp [lazyExprEqb] at h
  | lam t1 b1 ih1 ih2 =>
    intro e2 h
    cases e2 with
    | lam t2 b2 =>
      simp only [lazyExprEqb, Bool.and_eq_true] at h
      rw [ih1 t2 h.1, ih2 b2 h.2]
    | _ => simp [lazyExprEqb] at h
  | forallE t1 b1 ih1 ih2 =>
    intro e2 h
    cases e2 with
    | forallE t2 b2 =>
      simp only [lazyExprEqb, Bool.and_eq_true] at h
      rw [ih1 t2 h.1, ih2 b2 h.2]
    | _ => simp [lazyExprEqb] at h
  | letE t1 v1 b1 ih1 ih2 ih3 =>
    intro e2 h
    cases e2 with
    | letE t2 v2 b2 =>
      simp only [lazyExprEqb, Bool.and_eq_true] at h
      rw [ih1 t2 h.1.1, ih2 v2 h.1.2, ih3 b2 h.2]
    | _ => simp [lazyExprEqb] at h
  | lit l1 =>
    intro e2 h
    cases e2 with
    | lit l2 => rw [lazyLitEqb_eq l1 l2 h]
    | _ => simp [lazyExprEqb] at h
  | proj s1 k1 x1 ih =>
    intro e2 h
    cases e2 with
    | proj s2 k2 x2 =>
      simp only [lazyExprEqb, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, ih x2 h.2]
    | _ => simp [lazyExprEqb] at h

private theorem lazyOptExprEqb_eq (o1 o2 : Option Expr) (h : lazyOptExprEqb o1 o2 = true) :
    o1 = o2 := by
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some _ => simp [lazyOptExprEqb] at h
  | some a =>
    cases o2 with
    | none => simp [lazyOptExprEqb] at h
    | some b => exact congrArg some (lazyExprEqb_eq a b h)

private theorem isClosedAt_mono (e : Expr) (d1 d2 : Nat) (hle : d1 ≤ d2)
    (hc : isClosedAt d1 e = true) : isClosedAt d2 e = true := by
  induction e generalizing d1 d2 with
  | bvar idx =>
    simp only [isClosedAt, Nat.blt_eq] at hc ⊢
    omega
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app f a ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨ih1 d1 d2 hle hc.1, ih2 d1 d2 hle hc.2⟩
  | lam t b ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨ih1 d1 d2 hle hc.1, ih2 (d1 + 1) (d2 + 1) (by omega) hc.2⟩
  | forallE t b ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨ih1 d1 d2 hle hc.1, ih2 (d1 + 1) (d2 + 1) (by omega) hc.2⟩
  | letE t v b ih1 ih2 ih3 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨ih1 d1 d2 hle hc.1.1, ih2 d1 d2 hle hc.1.2⟩,
           ih3 (d1 + 1) (d2 + 1) (by omega) hc.2⟩
  | proj _ _ x ih =>
    exact ih d1 d2 hle hc

private theorem isClosedAt_lift (e : Expr) (amount cutoff : Nat)
    (hc : isClosedAt cutoff e = true) : Expr.lift amount cutoff e = e := by
  induction e generalizing cutoff with
  | bvar idx =>
    simp only [isClosedAt, Nat.blt_eq] at hc
    simp [Expr.lift, hc]
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app f a ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc
    simp [Expr.lift, ih1 cutoff hc.1, ih2 cutoff hc.2]
  | lam t b ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc
    simp [Expr.lift, ih1 cutoff hc.1, ih2 (cutoff + 1) hc.2]
  | forallE t b ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc
    simp [Expr.lift, ih1 cutoff hc.1, ih2 (cutoff + 1) hc.2]
  | letE t v b ih1 ih2 ih3 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc
    simp [Expr.lift, ih1 cutoff hc.1.1, ih2 cutoff hc.1.2, ih3 (cutoff + 1) hc.2]
  | proj _ _ x ih =>
    simp [Expr.lift, ih cutoff hc]

private theorem isClosedAt_instantiateMany (env : LazySubst) (e : Expr) (depth : Nat)
    (hc : isClosedAt depth e = true) : Expr.instantiateMany env depth e = e := by
  induction e generalizing depth with
  | bvar idx =>
    simp only [isClosedAt, Nat.blt_eq] at hc
    simp [Expr.instantiateMany, Expr.lookupArgument, hc]
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app f a ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc
    simp [Expr.instantiateMany, ih1 depth hc.1, ih2 depth hc.2]
  | lam t b ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc
    simp [Expr.instantiateMany, ih1 depth hc.1, ih2 (depth + 1) hc.2]
  | forallE t b ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc
    simp [Expr.instantiateMany, ih1 depth hc.1, ih2 (depth + 1) hc.2]
  | letE t v b ih1 ih2 ih3 =>
    simp only [isClosedAt, Bool.and_eq_true] at hc
    simp [Expr.instantiateMany, ih1 depth hc.1.1, ih2 depth hc.1.2, ih3 (depth + 1) hc.2]
  | proj _ _ x ih =>
    simp [Expr.instantiateMany, ih depth hc]

private theorem symPlanCheck_leftConst (env1 env2 : LazySubst) (depth i1 : Nat) (other : Expr)
    (hnlt : Nat.blt i1 depth = false) (hclosed0 : isClosedAt 0 other = true)
    (hchk : symPlanCheck env1 env2 [.eqBVarLeftConst (i1 - depth) other] = true) :
    Expr.instantiateMany env1 depth (.bvar i1) = Expr.instantiateMany env2 depth other := by
  simp only [symPlanCheck, symPlanOpCheck, Bool.and_true] at hchk
  cases hs1 : Expr.spineAt (i1 - depth) env1 with
  | none => simp [hs1] at hchk
  | some v1 =>
    simp only [hs1] at hchk
    have hv : v1 = other := lazyExprEqb_eq v1 other hchk
    rw [hv] at hs1
    have hn1 : ¬ (i1 < depth) := by
      intro hlt
      have ht : Nat.blt i1 depth = true := Nat.blt_eq.mpr hlt
      rw [ht] at hnlt
      cases hnlt
    have hlift := isClosedAt_lift other depth 0 hclosed0
    have hclosedD := isClosedAt_mono other 0 depth (Nat.zero_le depth) hclosed0
    have hinst := isClosedAt_instantiateMany env2 other depth hclosedD
    rw [hinst]
    simp [Expr.instantiateMany, Expr.lookupArgument, hn1, hs1, hlift]

private theorem symPlanCheck_rightConst (env1 env2 : LazySubst) (depth i2 : Nat) (other : Expr)
    (hnlt : Nat.blt i2 depth = false) (hclosed0 : isClosedAt 0 other = true)
    (hchk : symPlanCheck env1 env2 [.eqBVarRightConst other (i2 - depth)] = true) :
    Expr.instantiateMany env1 depth other = Expr.instantiateMany env2 depth (.bvar i2) := by
  simp only [symPlanCheck, symPlanOpCheck, Bool.and_true] at hchk
  cases hs2 : Expr.spineAt (i2 - depth) env2 with
  | none => simp [hs2] at hchk
  | some v2 =>
    simp only [hs2] at hchk
    have hv : other = v2 := lazyExprEqb_eq other v2 hchk
    rw [← hv] at hs2
    have hn2 : ¬ (i2 < depth) := by
      intro hlt
      have ht : Nat.blt i2 depth = true := Nat.blt_eq.mpr hlt
      rw [ht] at hnlt
      cases hnlt
    have hlift := isClosedAt_lift other depth 0 hclosed0
    have hclosedD := isClosedAt_mono other 0 depth (Nat.zero_le depth) hclosed0
    have hinst := isClosedAt_instantiateMany env1 other depth hclosedD
    rw [hinst]
    simp [Expr.instantiateMany, Expr.lookupArgument, hn2, hs2, hlift]

/-- Plan checking distributes cleanly over concatenated sub-plans. -/
theorem symPlanCheck_append (env1 env2 : LazySubst) (p1 p2 : SymPlan) :
    symPlanCheck env1 env2 (p1 ++ p2) =
      (symPlanCheck env1 env2 p1 && symPlanCheck env1 env2 p2) := by
  induction p1 with
  | nil => simp [symPlanCheck]
  | cons op rest ih =>
    simp [symPlanCheck, ih, Bool.and_assoc]

/-- Exact instantiation equality theorem for compiled symbolic equality plans:
    if `compileSymPlan depth tyExpr1 domExpr2 = some plan` and `symPlanCheck env1 env2 plan = true`,
    then `Expr.instantiateMany env1 depth tyExpr1 = Expr.instantiateMany env2 depth domExpr2`. -/
theorem symPlanCheck_instEq (tyExpr1 domExpr2 : Expr) (depth : Nat)
    (env1 env2 : LazySubst) (plan : SymPlan)
    (hcomp : compileSymPlan depth tyExpr1 domExpr2 = some plan)
    (hchk : symPlanCheck env1 env2 plan = true) :
    Expr.instantiateMany env1 depth tyExpr1 = Expr.instantiateMany env2 depth domExpr2 := by
  induction tyExpr1 generalizing domExpr2 depth plan with
  | bvar i1 =>
    cases domExpr2 with
    | bvar i2 =>
      simp only [compileSymPlan] at hcomp
      cases h1 : Nat.blt i1 depth with
      | true =>
        cases h2 : Nat.blt i2 depth with
        | true =>
          simp only [h1, h2, Bool.and_self, ↓reduceIte] at hcomp
          split at hcomp
          · rename_i heq
            have hi : i1 = i2 := beq_iff_eq.mp heq
            subst hi
            have hlt1 : i1 < depth := Nat.blt_eq.mp h1
            simp [Expr.instantiateMany, Expr.lookupArgument, hlt1]
          · cases hcomp
        | false =>
          simp [h1, h2] at hcomp
      | false =>
        cases h2 : Nat.blt i2 depth with
        | true =>
          simp [h1, h2] at hcomp
        | false =>
          simp only [h1, h2, Bool.not_false, Bool.and_self, ↓reduceIte] at hcomp
          injection hcomp with hp
          subst hp
          simp only [symPlanCheck, symPlanOpCheck, Bool.and_true] at hchk
          cases hs1 : Expr.spineAt (i1 - depth) env1 with
          | none => simp [hs1] at hchk
          | some v1 =>
            cases hs2 : Expr.spineAt (i2 - depth) env2 with
            | none => simp [hs1, hs2] at hchk
            | some v2 =>
              simp only [hs1, hs2] at hchk
              have hv : v1 = v2 := lazyExprEqb_eq v1 v2 hchk
              subst hv
              have hn1 : ¬ (i1 < depth) := by
                intro hlt; have ht := Nat.blt_eq.mpr hlt; rw [ht] at h1; cases h1
              have hn2 : ¬ (i2 < depth) := by
                intro hlt; have ht := Nat.blt_eq.mpr hlt; rw [ht] at h2; cases h2
              simp [Expr.instantiateMany, Expr.lookupArgument, hn1, hn2, hs1, hs2]
    | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
      simp only [compileSymPlan] at hcomp
      split at hcomp
      · rename_i hcond
        injection hcomp with hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact symPlanCheck_leftConst env1 env2 depth i1 _ hcond.1 hcond.2 hchk
      · cases hcomp
  | sort u1 =>
    cases domExpr2 with
    | bvar i2 =>
      simp only [compileSymPlan, compileSymPlanRightBVar] at hcomp
      split at hcomp
      · rename_i hcond
        injection hcomp with hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact symPlanCheck_rightConst env1 env2 depth i2 (.sort u1) hcond.1 hcond.2 hchk
      · cases hcomp
    | sort u2 =>
      simp only [compileSymPlan] at hcomp
      split at hcomp
      · rename_i hu
        rw [level_eqb_eq u1 u2 hu]
        rfl
      · cases hcomp
    | _ => simp [compileSymPlan] at hcomp
  | const n1 ls1 =>
    cases domExpr2 with
    | bvar i2 =>
      simp only [compileSymPlan, compileSymPlanRightBVar] at hcomp
      split at hcomp
      · rename_i hcond
        injection hcomp with hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact symPlanCheck_rightConst env1 env2 depth i2 (.const n1 ls1) hcond.1 hcond.2 hchk
      · cases hcomp
    | const n2 ls2 =>
      simp only [compileSymPlan] at hcomp
      split at hcomp
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rw [hcond.1, lazyListLevelEqb_eq ls1 ls2 hcond.2]
        rfl
      · cases hcomp
    | _ => simp [compileSymPlan] at hcomp
  | lit l1 =>
    cases domExpr2 with
    | bvar i2 =>
      simp only [compileSymPlan, compileSymPlanRightBVar] at hcomp
      split at hcomp
      · rename_i hcond
        injection hcomp with hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact symPlanCheck_rightConst env1 env2 depth i2 (.lit l1) hcond.1 hcond.2 hchk
      · cases hcomp
    | lit l2 =>
      simp only [compileSymPlan] at hcomp
      split at hcomp
      · rename_i hl
        rw [lazyLitEqb_eq l1 l2 hl]
        rfl
      · cases hcomp
    | _ => simp [compileSymPlan] at hcomp
  | app f1 a1 ih1 ih2 =>
    cases domExpr2 with
    | bvar i2 =>
      simp only [compileSymPlan, compileSymPlanRightBVar] at hcomp
      split at hcomp
      · rename_i hcond
        injection hcomp with hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact symPlanCheck_rightConst env1 env2 depth i2 (.app f1 a1) hcond.1 hcond.2 hchk
      · cases hcomp
    | app f2 a2 =>
      simp only [compileSymPlan, combineSymPlans] at hcomp
      cases hf : compileSymPlan depth f1 f2 with
      | none => simp [hf] at hcomp
      | some p1 =>
        cases ha : compileSymPlan depth a1 a2 with
        | none => simp [hf, ha] at hcomp
        | some p2 =>
          simp only [hf, ha] at hcomp
          injection hcomp with hp
          subst hp
          rw [symPlanCheck_append, Bool.and_eq_true] at hchk
          simp [Expr.instantiateMany, ih1 f2 depth p1 hf hchk.1, ih2 a2 depth p2 ha hchk.2]
    | _ => simp [compileSymPlan] at hcomp
  | lam t1 b1 ih1 ih2 =>
    cases domExpr2 with
    | bvar i2 =>
      simp only [compileSymPlan, compileSymPlanRightBVar] at hcomp
      split at hcomp
      · rename_i hcond
        injection hcomp with hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact symPlanCheck_rightConst env1 env2 depth i2 (.lam t1 b1) hcond.1 hcond.2 hchk
      · cases hcomp
    | lam t2 b2 =>
      simp only [compileSymPlan, combineSymPlans] at hcomp
      cases ht : compileSymPlan depth t1 t2 with
      | none => simp [ht] at hcomp
      | some p1 =>
        cases hb : compileSymPlan (depth + 1) b1 b2 with
        | none => simp [ht, hb] at hcomp
        | some p2 =>
          simp only [ht, hb] at hcomp
          injection hcomp with hp
          subst hp
          rw [symPlanCheck_append, Bool.and_eq_true] at hchk
          simp [Expr.instantiateMany, ih1 t2 depth p1 ht hchk.1, ih2 b2 (depth + 1) p2 hb hchk.2]
    | _ => simp [compileSymPlan] at hcomp
  | forallE t1 b1 ih1 ih2 =>
    cases domExpr2 with
    | bvar i2 =>
      simp only [compileSymPlan, compileSymPlanRightBVar] at hcomp
      split at hcomp
      · rename_i hcond
        injection hcomp with hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact symPlanCheck_rightConst env1 env2 depth i2 (.forallE t1 b1) hcond.1 hcond.2 hchk
      · cases hcomp
    | forallE t2 b2 =>
      simp only [compileSymPlan, combineSymPlans] at hcomp
      cases ht : compileSymPlan depth t1 t2 with
      | none => simp [ht] at hcomp
      | some p1 =>
        cases hb : compileSymPlan (depth + 1) b1 b2 with
        | none => simp [ht, hb] at hcomp
        | some p2 =>
          simp only [ht, hb] at hcomp
          injection hcomp with hp
          subst hp
          rw [symPlanCheck_append, Bool.and_eq_true] at hchk
          simp [Expr.instantiateMany, ih1 t2 depth p1 ht hchk.1, ih2 b2 (depth + 1) p2 hb hchk.2]
    | _ => simp [compileSymPlan] at hcomp
  | letE t1 v1 b1 ih1 ih2 ih3 =>
    cases domExpr2 with
    | bvar i2 =>
      simp only [compileSymPlan, compileSymPlanRightBVar] at hcomp
      split at hcomp
      · rename_i hcond
        injection hcomp with hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact symPlanCheck_rightConst env1 env2 depth i2 (.letE t1 v1 b1) hcond.1 hcond.2 hchk
      · cases hcomp
    | letE t2 v2 b2 =>
      simp only [compileSymPlan, combineSymPlans] at hcomp
      cases ht : compileSymPlan depth t1 t2 with
      | none => simp [ht] at hcomp
      | some p1 =>
        cases hv : compileSymPlan depth v1 v2 with
        | none => simp [ht, hv] at hcomp
        | some p2 =>
          cases hb : compileSymPlan (depth + 1) b1 b2 with
          | none => simp [ht, hv, hb] at hcomp
          | some p3 =>
            simp only [ht, hv, hb] at hcomp
            injection hcomp with hp
            subst hp
            rw [symPlanCheck_append, symPlanCheck_append, Bool.and_eq_true, Bool.and_eq_true] at hchk
            simp [Expr.instantiateMany, ih1 t2 depth p1 ht hchk.1.1,
              ih2 v2 depth p2 hv hchk.1.2, ih3 b2 (depth + 1) p3 hb hchk.2]
    | _ => simp [compileSymPlan] at hcomp
  | proj s1 k1 x1 ih =>
    cases domExpr2 with
    | bvar i2 =>
      simp only [compileSymPlan, compileSymPlanRightBVar] at hcomp
      split at hcomp
      · rename_i hcond
        injection hcomp with hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact symPlanCheck_rightConst env1 env2 depth i2 (.proj s1 k1 x1) hcond.1 hcond.2 hchk
      · cases hcomp
    | proj s2 k2 x2 =>
      simp only [compileSymPlan] at hcomp
      split at hcomp
      · rename_i hsk
        simp only [Bool.and_eq_true, beq_iff_eq] at hsk
        rcases hsk with ⟨hs, hk⟩
        subst hs; subst hk
        simp [Expr.instantiateMany, ih x2 depth plan hcomp hchk]
      · cases hcomp
    | _ => simp [compileSymPlan] at hcomp

/-- Soundness of compiled symbolic equality plans (`symPlanCheck_sound`):
    if a compiled plan for `(tyExpr1, domExpr2)` verifies for `(env1, env2)`, then
    the instantiated types are syntactically identical and definitionally equal
    under `isDefEqCtx` (for any self-convertible type). -/
theorem symPlanCheck_sound
    (fuel : Nat) (env : Env) (ctx : List Expr)
    (tyExpr1 domExpr2 : Expr) (env1 env2 : LazySubst) (plan : SymPlan)
    (hcomp : compileSymPlan 0 tyExpr1 domExpr2 = some plan)
    (hchk : symPlanCheck env1 env2 plan = true)
    (hrefl : isDefEqCtx fuel env ctx
      (Expr.instantiateMany env1 0 tyExpr1)
      (Expr.instantiateMany env1 0 tyExpr1) = true) :
    Expr.instantiateMany env1 0 tyExpr1 = Expr.instantiateMany env2 0 domExpr2 ∧
      isDefEqCtx fuel env ctx
        (Expr.instantiateMany env1 0 tyExpr1)
        (Expr.instantiateMany env2 0 domExpr2) = true := by
  have heq := symPlanCheck_instEq tyExpr1 domExpr2 0 env1 env2 plan hcomp hchk
  exact ⟨heq, by rw [← heq]; exact hrefl⟩

/-! ## 3. Free-BVar-Masked Context-Reusable `infer` Cache Soundness (`bvarMaskCache_sound`) -/

/-- Shifting a bitmask under one binder sets bit 0 and shifts bit `i` to `i + 1`. -/
theorem maskBit_shift_zero (mask : Nat) :
    maskBit (mask * 2 + 1) 0 = true := by
  simp [maskBit]

theorem maskBit_shift_succ (mask i : Nat) :
    maskBit (mask * 2 + 1) (i + 1) = maskBit mask i := by
  unfold maskBit
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hdiv : (mask * 2 + 1) / 2 = mask := by omega
  rw [hdiv]

/-- Going under a binder (`depth + 1`) is equivalent to shifting `mask` to `mask * 2 + 1`. -/
theorem exprUsesOnlyMask_succ_depth (mask depth : Nat) (e : Expr) :
    exprUsesOnlyMask mask (depth + 1) e = exprUsesOnlyMask (mask * 2 + 1) depth e := by
  induction e generalizing depth with
  | bvar idx =>
    simp only [exprUsesOnlyMask, Nat.blt_eq]
    by_cases hlt : idx < depth
    · have hlt1 : idx < depth + 1 := by omega
      simp [hlt, hlt1]
    · by_cases heq : idx = depth
      · subst heq
        have hlt1 : idx < idx + 1 := by omega
        simp [hlt1, Nat.sub_self, maskBit_shift_zero]
      · have hn1 : ¬ (idx < depth + 1) := by omega
        have hsub : idx - depth = (idx - (depth + 1)) + 1 := by omega
        simp [hlt, hn1, hsub, maskBit_shift_succ]
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app f a ih1 ih2 => simp [exprUsesOnlyMask, ih1 depth, ih2 depth]
  | lam t b ih1 ih2 => simp [exprUsesOnlyMask, ih1 depth, ih2 (depth + 1)]
  | forallE t b ih1 ih2 => simp [exprUsesOnlyMask, ih1 depth, ih2 (depth + 1)]
  | letE t v b ih1 ih2 ih3 => simp [exprUsesOnlyMask, ih1 depth, ih2 depth, ih3 (depth + 1)]
  | proj _ _ x ih => simp [exprUsesOnlyMask, ih depth]

private theorem maskBit_zero (i : Nat) : maskBit 0 i = false := by
  simp [maskBit]

private theorem maskBit_two_pow (i : Nat) : maskBit (2 ^ i) i = true := by
  unfold maskBit
  rw [Nat.div_self (Nat.two_pow_pos i)]
  decide

private theorem maskOrAux_lt (k a b : Nat) : maskOrAux k a b < 2 ^ k := by
  induction k generalizing a b with
  | zero => simp [maskOrAux]
  | succ k ih =>
    simp only [maskOrAux]
    have hlt := ih (a / 2) (b / 2)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    split <;> omega

private theorem maskBit_maskOrAux (k a b i : Nat) (hi : i < k) :
    maskBit (maskOrAux k a b) i = (maskBit a i || maskBit b i) := by
  induction k generalizing a b i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp only [maskOrAux, maskBit, Nat.pow_zero, Nat.div_one]
      by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb] <;> omega
    | succ i' =>
      have hi' : i' < k := by omega
      have hsub : maskBit (maskOrAux (k + 1) a b) (i' + 1) =
          maskBit (maskOrAux k (a / 2) (b / 2)) i' := by
        have hm : maskOrAux (k + 1) a b =
            (if a % 2 == 1 || b % 2 == 1 then 1 else 0) + 2 * maskOrAux k (a / 2) (b / 2) := rfl
        rw [hm]
        unfold maskBit
        have hpow : 2 ^ (i' + 1) = 2 * 2 ^ i' := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hdiv :
            ((if a % 2 == 1 || b % 2 == 1 then 1 else 0) + 2 * maskOrAux k (a / 2) (b / 2)) / 2 =
              maskOrAux k (a / 2) (b / 2) := by
          cases (a % 2 == 1 || b % 2 == 1) <;> simp <;> omega
        rw [hdiv]
      rw [hsub, ih (a / 2) (b / 2) i' hi']
      have hdivA : maskBit (a / 2) i' = maskBit a (i' + 1) := by
        unfold maskBit
        have hpow : 2 ^ (i' + 1) = 2 * 2 ^ i' := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdivB : maskBit (b / 2) i' = maskBit b (i' + 1) := by
        unfold maskBit
        have hpow : 2 ^ (i' + 1) = 2 * 2 ^ i' := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
      rw [hdivA, hdivB]

private theorem maskBit_lt_pow (m k i : Nat) (hm : m < 2 ^ k) (hge : k ≤ i) :
    maskBit m i = false := by
  unfold maskBit
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
  have hdiv : m / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hm hpow)
  simp [hdiv]

private theorem exprUsesOnlyMask_mono (m1 m2 depth : Nat) (e : Expr)
    (hsub : ∀ i, maskBit m1 i = true → maskBit m2 i = true)
    (he : exprUsesOnlyMask m1 depth e = true) :
    exprUsesOnlyMask m2 depth e = true := by
  induction e generalizing depth with
  | bvar idx =>
    simp only [exprUsesOnlyMask] at he ⊢
    cases hlt : Nat.blt idx depth with
    | true => rfl
    | false =>
      simp only [hlt, Bool.false_eq_true, ↓reduceIte] at he ⊢
      exact hsub (idx - depth) he
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app f a ih1 ih2 =>
    simp only [exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    exact ⟨ih1 depth he.1, ih2 depth he.2⟩
  | lam t b ih1 ih2 =>
    simp only [exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    exact ⟨ih1 depth he.1, ih2 (depth + 1) he.2⟩
  | forallE t b ih1 ih2 =>
    simp only [exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    exact ⟨ih1 depth he.1, ih2 (depth + 1) he.2⟩
  | letE t v b ih1 ih2 ih3 =>
    simp only [exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    exact ⟨⟨ih1 depth he.1.1, ih2 depth he.1.2⟩, ih3 (depth + 1) he.2⟩
  | proj _ _ x ih => exact ih depth he

/-- Every mask returned by `exprBVarMask` fits in 64 bits and soundly covers all
    free BVars in `e`. -/
theorem exprBVarMask_sound (depth : Nat) (e : Expr) (mask : Nat)
    (hm : exprBVarMask depth e = some mask) :
    mask < 2 ^ BVAR_MASK_BITS ∧ exprUsesOnlyMask mask depth e = true := by
  induction e generalizing depth mask with
  | bvar idx =>
    unfold exprBVarMask at hm
    cases hlt : Nat.blt idx depth with
    | true =>
      simp only [hlt, ↓reduceIte] at hm
      injection hm with h0
      subst h0
      exact ⟨by decide, by simp [exprUsesOnlyMask, hlt]⟩
    | false =>
      simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hm
      cases h64 : Nat.blt (idx - depth) BVAR_MASK_BITS with
      | false => simp [h64] at hm
      | true =>
        simp only [h64, ↓reduceIte] at hm
        injection hm with hpow
        subst hpow
        have h64' : idx - depth < BVAR_MASK_BITS := Nat.blt_eq.mp h64
        exact ⟨Nat.pow_lt_pow_right (by omega) h64',
               by simp [exprUsesOnlyMask, hlt, maskBit_two_pow]⟩
  | sort _ =>
    injection hm with h0; subst h0
    exact ⟨by decide, rfl⟩
  | const _ _ =>
    injection hm with h0; subst h0
    exact ⟨by decide, rfl⟩
  | lit _ =>
    injection hm with h0; subst h0
    exact ⟨by decide, rfl⟩
  | app f a ih1 ih2 =>
    unfold exprBVarMask combineMask64 at hm
    cases hf : exprBVarMask depth f with
    | none => simp [hf] at hm
    | some m1 =>
      cases ha : exprBVarMask depth a with
      | none => simp [hf, ha] at hm
      | some m2 =>
        simp only [hf, ha] at hm
        injection hm with hOr
        subst hOr
        have ⟨h1lt, h1u⟩ := ih1 depth m1 hf
        have ⟨h2lt, h2u⟩ := ih2 depth m2 ha
        refine ⟨maskOrAux_lt BVAR_MASK_BITS m1 m2, ?_⟩
        simp only [exprUsesOnlyMask, Bool.and_eq_true]
        constructor
        · apply exprUsesOnlyMask_mono m1 (maskOr64 m1 m2) depth f _ h1u
          intro i hi
          by_cases h64 : i < BVAR_MASK_BITS
          · rw [maskOr64, maskBit_maskOrAux BVAR_MASK_BITS m1 m2 i h64, hi, Bool.true_or]
          · have hf0 := maskBit_lt_pow m1 BVAR_MASK_BITS i h1lt (Nat.not_lt.mp h64)
            rw [hf0] at hi; cases hi
        · apply exprUsesOnlyMask_mono m2 (maskOr64 m1 m2) depth a _ h2u
          intro i hi
          by_cases h64 : i < BVAR_MASK_BITS
          · rw [maskOr64, maskBit_maskOrAux BVAR_MASK_BITS m1 m2 i h64, hi, Bool.or_true]
          · have hf0 := maskBit_lt_pow m2 BVAR_MASK_BITS i h2lt (Nat.not_lt.mp h64)
            rw [hf0] at hi; cases hi
  | lam t b ih1 ih2 =>
    unfold exprBVarMask combineMask64 at hm
    cases ht : exprBVarMask depth t with
    | none => simp [ht] at hm
    | some m1 =>
      cases hb : exprBVarMask (depth + 1) b with
      | none => simp [ht, hb] at hm
      | some m2 =>
        simp only [ht, hb] at hm
        injection hm with hOr
        subst hOr
        have ⟨h1lt, h1u⟩ := ih1 depth m1 ht
        have ⟨h2lt, h2u⟩ := ih2 (depth + 1) m2 hb
        refine ⟨maskOrAux_lt BVAR_MASK_BITS m1 m2, ?_⟩
        simp only [exprUsesOnlyMask, Bool.and_eq_true]
        constructor
        · apply exprUsesOnlyMask_mono m1 (maskOr64 m1 m2) depth t _ h1u
          intro i hi
          by_cases h64 : i < BVAR_MASK_BITS
          · rw [maskOr64, maskBit_maskOrAux BVAR_MASK_BITS m1 m2 i h64, hi, Bool.true_or]
          · have hf0 := maskBit_lt_pow m1 BVAR_MASK_BITS i h1lt (Nat.not_lt.mp h64)
            rw [hf0] at hi; cases hi
        · apply exprUsesOnlyMask_mono m2 (maskOr64 m1 m2) (depth + 1) b _ h2u
          intro i hi
          by_cases h64 : i < BVAR_MASK_BITS
          · rw [maskOr64, maskBit_maskOrAux BVAR_MASK_BITS m1 m2 i h64, hi, Bool.or_true]
          · have hf0 := maskBit_lt_pow m2 BVAR_MASK_BITS i h2lt (Nat.not_lt.mp h64)
            rw [hf0] at hi; cases hi
  | forallE t b ih1 ih2 =>
    unfold exprBVarMask combineMask64 at hm
    cases ht : exprBVarMask depth t with
    | none => simp [ht] at hm
    | some m1 =>
      cases hb : exprBVarMask (depth + 1) b with
      | none => simp [ht, hb] at hm
      | some m2 =>
        simp only [ht, hb] at hm
        injection hm with hOr
        subst hOr
        have ⟨h1lt, h1u⟩ := ih1 depth m1 ht
        have ⟨h2lt, h2u⟩ := ih2 (depth + 1) m2 hb
        refine ⟨maskOrAux_lt BVAR_MASK_BITS m1 m2, ?_⟩
        simp only [exprUsesOnlyMask, Bool.and_eq_true]
        constructor
        · apply exprUsesOnlyMask_mono m1 (maskOr64 m1 m2) depth t _ h1u
          intro i hi
          by_cases h64 : i < BVAR_MASK_BITS
          · rw [maskOr64, maskBit_maskOrAux BVAR_MASK_BITS m1 m2 i h64, hi, Bool.true_or]
          · have hf0 := maskBit_lt_pow m1 BVAR_MASK_BITS i h1lt (Nat.not_lt.mp h64)
            rw [hf0] at hi; cases hi
        · apply exprUsesOnlyMask_mono m2 (maskOr64 m1 m2) (depth + 1) b _ h2u
          intro i hi
          by_cases h64 : i < BVAR_MASK_BITS
          · rw [maskOr64, maskBit_maskOrAux BVAR_MASK_BITS m1 m2 i h64, hi, Bool.or_true]
          · have hf0 := maskBit_lt_pow m2 BVAR_MASK_BITS i h2lt (Nat.not_lt.mp h64)
            rw [hf0] at hi; cases hi
  | letE t v b ih1 ih2 ih3 =>
    unfold exprBVarMask combineMask64 at hm
    cases ht : exprBVarMask depth t with
    | none => simp [ht] at hm
    | some m1 =>
      cases hv : exprBVarMask depth v with
      | none => simp [ht, hv] at hm
      | some m2 =>
        cases hb : exprBVarMask (depth + 1) b with
        | none => simp [ht, hv, hb] at hm
        | some m3 =>
          simp only [ht, hv, hb] at hm
          injection hm with hOr
          subst hOr
          have ⟨h1lt, h1u⟩ := ih1 depth m1 ht
          have ⟨h2lt, h2u⟩ := ih2 depth m2 hv
          have ⟨h3lt, h3u⟩ := ih3 (depth + 1) m3 hb
          refine ⟨maskOrAux_lt BVAR_MASK_BITS (maskOr64 m1 m2) m3, ?_⟩
          simp only [exprUsesOnlyMask, Bool.and_eq_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · apply exprUsesOnlyMask_mono m1 (maskOr64 (maskOr64 m1 m2) m3) depth t _ h1u
            intro i hi
            by_cases h64 : i < BVAR_MASK_BITS
            · rw [maskOr64, maskBit_maskOrAux BVAR_MASK_BITS _ m3 i h64,
                  maskOr64, maskBit_maskOrAux BVAR_MASK_BITS m1 m2 i h64, hi]
              simp
            · have hf0 := maskBit_lt_pow m1 BVAR_MASK_BITS i h1lt (Nat.not_lt.mp h64)
              rw [hf0] at hi; cases hi
          · apply exprUsesOnlyMask_mono m2 (maskOr64 (maskOr64 m1 m2) m3) depth v _ h2u
            intro i hi
            by_cases h64 : i < BVAR_MASK_BITS
            · rw [maskOr64, maskBit_maskOrAux BVAR_MASK_BITS _ m3 i h64,
                  maskOr64, maskBit_maskOrAux BVAR_MASK_BITS m1 m2 i h64, hi]
              simp
            · have hf0 := maskBit_lt_pow m2 BVAR_MASK_BITS i h2lt (Nat.not_lt.mp h64)
              rw [hf0] at hi; cases hi
          · apply exprUsesOnlyMask_mono m3 (maskOr64 (maskOr64 m1 m2) m3) (depth + 1) b _ h3u
            intro i hi
            by_cases h64 : i < BVAR_MASK_BITS
            · rw [maskOr64, maskBit_maskOrAux BVAR_MASK_BITS _ m3 i h64, hi, Bool.or_true]
            · have hf0 := maskBit_lt_pow m3 BVAR_MASK_BITS i h3lt (Nat.not_lt.mp h64)
              rw [hf0] at hi; cases hi
  | proj _ _ x ih => exact ih depth mask hm

/-- Soundness of the 64-bit runtime checker `ctxAgreeOnMaskB`. -/
theorem ctxAgreeOnMaskB_sound (mask : Nat) (env1 env2 : List Expr)
    (h64 : mask < 2 ^ BVAR_MASK_BITS)
    (hchk : ctxAgreeOnMaskB mask env1 env2 = true) :
    ctxAgreeOnMask mask env1 env2 := by
  intro i hi
  by_cases hlt : i < BVAR_MASK_BITS
  · have hgo : ∀ k, ctxAgreeOnMaskBGo mask env1 env2 k = true →
        ∀ j, j < k → maskBit mask j = true → ctxGet env1 j = ctxGet env2 j := by
      intro k
      induction k with
      | zero => intro _ j hj; omega
      | succ k ih =>
        intro hk j hj hmj
        simp only [ctxAgreeOnMaskBGo, Bool.and_eq_true] at hk
        rcases hk with ⟨hok, hrest⟩
        by_cases hjk : j = k
        · subst hjk
          simp only [hmj, ↓reduceIte] at hok
          exact lazyOptExprEqb_eq (ctxGet env1 j) (ctxGet env2 j) hok
        · exact ih hrest j (by omega) hmj
    exact hgo BVAR_MASK_BITS hchk i hlt hi
  · have hf0 := maskBit_lt_pow mask BVAR_MASK_BITS i h64 (Nat.not_lt.mp hlt)
    rw [hf0] at hi
    cases hi

/-- Well-formed closedness invariant on a kernel environment `env`: every declaration
    type/value, structure field type, and recursor rule RHS has no loose BVars. -/
def EnvClosed (env : Env) : Prop :=
  (∀ name d, env.find name = some d →
    exprUsesOnlyMask 0 0 d.type = true ∧
    (∀ v, d.value = some v → exprUsesOnlyMask 0 0 v = true)) ∧
  (∀ sName si, env.findStruct sName = some si →
    ∀ idx fld, listGetOpt si.fieldTypes idx = some fld →
      exprUsesOnlyMask 0 (si.numParams + idx) fld = true) ∧
  (∀ rName ri, env.findRec rName = some ri →
    ∀ ctor rule, findRecRule ri.rules ctor = some rule →
      exprUsesOnlyMask 0 0 rule.rhs = true)

private theorem exprUsesOnlyMask_of_zero (mask depth : Nat) (e : Expr)
    (h0 : exprUsesOnlyMask 0 depth e = true) :
    exprUsesOnlyMask mask depth e = true :=
  exprUsesOnlyMask_mono 0 mask depth e (fun i hi => by rw [maskBit_zero] at hi; cases hi) h0

private theorem exprUsesOnlyMask_substLevels (mask depth : Nat)
    (ps : List Nat) (ls : List Level) (e : Expr)
    (he : exprUsesOnlyMask mask depth e = true) :
    exprUsesOnlyMask mask depth (Expr.substLevels ps ls e) = true := by
  induction e generalizing depth with
  | bvar _ => exact he
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app f a ih1 ih2 =>
    simp only [Expr.substLevels, exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    exact ⟨ih1 depth he.1, ih2 depth he.2⟩
  | lam t b ih1 ih2 =>
    simp only [Expr.substLevels, exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    exact ⟨ih1 depth he.1, ih2 (depth + 1) he.2⟩
  | forallE t b ih1 ih2 =>
    simp only [Expr.substLevels, exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    exact ⟨ih1 depth he.1, ih2 (depth + 1) he.2⟩
  | letE t v b ih1 ih2 ih3 =>
    simp only [Expr.substLevels, exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    exact ⟨⟨ih1 depth he.1.1, ih2 depth he.1.2⟩, ih3 (depth + 1) he.2⟩
  | proj _ _ x ih => exact ih depth he

private theorem exprUsesOnlyMask_lift_zero (mask amount d : Nat) (e : Expr)
    (he : exprUsesOnlyMask mask d e = true) :
    exprUsesOnlyMask mask (amount + d) (Expr.lift amount d e) = true := by
  induction e generalizing d with
  | bvar idx =>
    simp only [exprUsesOnlyMask, Nat.blt_eq] at he
    simp only [Expr.lift]
    by_cases hlt : idx < d
    · have hlt2 : idx < amount + d := by omega
      simp [hlt, exprUsesOnlyMask, Nat.blt_eq, hlt2]
    · simp only [hlt, ↓reduceIte] at he ⊢
      have hn : ¬ (idx + amount < amount + d) := by omega
      have hsub : idx + amount - (amount + d) = idx - d := by omega
      simp [exprUsesOnlyMask, Nat.blt_eq, hn, hsub, he]
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app f a ih1 ih2 =>
    simp only [Expr.lift, exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    exact ⟨ih1 d he.1, ih2 d he.2⟩
  | lam t b ih1 ih2 =>
    simp only [Expr.lift, exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    have hb := ih2 (d + 1) he.2
    have hadd : amount + (d + 1) = amount + d + 1 := by omega
    rw [hadd] at hb
    exact ⟨ih1 d he.1, hb⟩
  | forallE t b ih1 ih2 =>
    simp only [Expr.lift, exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    have hb := ih2 (d + 1) he.2
    have hadd : amount + (d + 1) = amount + d + 1 := by omega
    rw [hadd] at hb
    exact ⟨ih1 d he.1, hb⟩
  | letE t v b ih1 ih2 ih3 =>
    simp only [Expr.lift, exprUsesOnlyMask, Bool.and_eq_true] at he ⊢
    have hb := ih3 (d + 1) he.2
    have hadd : amount + (d + 1) = amount + d + 1 := by omega
    rw [hadd] at hb
    exact ⟨⟨ih1 d he.1.1, ih2 d he.1.2⟩, hb⟩
  | proj _ _ x ih => exact ih d he

private theorem exprUsesOnlyMask_instantiate (mask depth : Nat) (val body : Expr)
    (hv : exprUsesOnlyMask mask 0 val = true)
    (hb : exprUsesOnlyMask mask (depth + 1) body = true) :
    exprUsesOnlyMask mask depth (Expr.instantiate val depth body) = true := by
  induction body generalizing depth with
  | bvar idx =>
    simp only [exprUsesOnlyMask, Nat.blt_eq] at hb
    simp only [Expr.instantiate]
    by_cases hlt : idx < depth
    · simp [hlt, exprUsesOnlyMask, Nat.blt_eq]
    · by_cases heq : idx == depth
      · simp only [hlt, ↓reduceIte, heq]
        have hlift := exprUsesOnlyMask_lift_zero mask depth 0 val hv
        simpa using hlift
      · simp only [hlt, ↓reduceIte, heq, Bool.false_eq_true]
        have hne : idx ≠ depth := by simpa [beq_iff_eq] using heq
        have hn1 : ¬ (idx < depth + 1) := by omega
        have hn2 : ¬ (idx - 1 < depth) := by omega
        simp only [hn1, ↓reduceIte] at hb
        have hsub : idx - 1 - depth = idx - (depth + 1) := by omega
        simp [exprUsesOnlyMask, Nat.blt_eq, hn2, hsub, hb]
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app f a ih1 ih2 =>
    simp only [Expr.instantiate, exprUsesOnlyMask, Bool.and_eq_true] at hb ⊢
    exact ⟨ih1 depth hb.1, ih2 depth hb.2⟩
  | lam t b ih1 ih2 =>
    simp only [Expr.instantiate, exprUsesOnlyMask, Bool.and_eq_true] at hb ⊢
    exact ⟨ih1 depth hb.1, ih2 (depth + 1) hb.2⟩
  | forallE t b ih1 ih2 =>
    simp only [Expr.instantiate, exprUsesOnlyMask, Bool.and_eq_true] at hb ⊢
    exact ⟨ih1 depth hb.1, ih2 (depth + 1) hb.2⟩
  | letE t v b ih1 ih2 ih3 =>
    simp only [Expr.instantiate, exprUsesOnlyMask, Bool.and_eq_true] at hb ⊢
    exact ⟨⟨ih1 depth hb.1.1, ih2 depth hb.1.2⟩, ih3 (depth + 1) hb.2⟩
  | proj _ _ x ih => exact ih depth hb

private theorem exprUsesOnlyMask_getAppFnArgsAux (mask : Nat) (e : Expr) (acc : List Expr)
    (he : exprUsesOnlyMask mask 0 e = true)
    (hacc : ∀ a ∈ acc, exprUsesOnlyMask mask 0 a = true) :
    exprUsesOnlyMask mask 0 (getAppFnArgsAux e acc).1 = true ∧
      ∀ a ∈ (getAppFnArgsAux e acc).2, exprUsesOnlyMask mask 0 a = true := by
  induction e generalizing acc with
  | app f a ih1 _ =>
    simp only [exprUsesOnlyMask, Bool.and_eq_true] at he
    apply ih1 (a :: acc) he.1
    intro x hx
    cases hx with
    | head => exact he.2
    | tail _ hmem => exact hacc x hmem
  | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
    exact ⟨he, hacc⟩

private theorem exprUsesOnlyMask_mkAppList (mask : Nat) (fn : Expr) (args : List Expr)
    (hfn : exprUsesOnlyMask mask 0 fn = true)
    (hargs : ∀ a ∈ args, exprUsesOnlyMask mask 0 a = true) :
    exprUsesOnlyMask mask 0 (mkAppList fn args) = true := by
  induction args generalizing fn with
  | nil => exact hfn
  | cons a rest ih =>
    apply ih (.app fn a)
    · simp only [exprUsesOnlyMask, Bool.and_eq_true]
      exact ⟨hfn, hargs a (.head _)⟩
    · intro x hx
      exact hargs x (.tail _ hx)

private theorem listGetOpt_mem (xs : List Expr) (idx : Nat) (x : Expr)
    (h : listGetOpt xs idx = some x) : x ∈ xs := by
  induction xs generalizing idx with
  | nil => simp [listGetOpt] at h
  | cons a rest ih =>
    cases idx with
    | zero =>
      simp only [listGetOpt] at h
      injection h with ha
      subst ha
      exact .head _
    | succ n =>
      exact .tail _ (ih n h)

private theorem listTake_mem (n : Nat) (xs : List Expr) (x : Expr)
    (h : x ∈ listTake n xs) : x ∈ xs := by
  induction n generalizing xs with
  | zero => simp [listTake] at h
  | succ k ih =>
    cases xs with
    | nil => simp [listTake] at h
    | cons a rest =>
      simp only [listTake] at h
      cases h with
      | head => exact .head _
      | tail _ hmem => exact .tail _ (ih rest hmem)

private theorem listDrop_mem (n : Nat) (xs : List Expr) (x : Expr)
    (h : x ∈ listDrop n xs) : x ∈ xs := by
  induction n generalizing xs with
  | zero => exact h
  | succ k ih =>
    cases xs with
    | nil => simp [listDrop] at h
    | cons a rest =>
      exact .tail _ (ih rest h)

private theorem exprUsesOnlyMask_reduceAppHead (mask : Nat) (env : Env)
    (henv : EnvClosed env)
    (whnfStep : Expr → Expr)
    (hwh : ∀ t, exprUsesOnlyMask mask 0 t = true → exprUsesOnlyMask mask 0 (whnfStep t) = true)
    (e res : Expr)
    (he : exprUsesOnlyMask mask 0 e = true)
    (hred : reduceAppHead whnfStep env e = some res) :
    exprUsesOnlyMask mask 0 res = true := by
  have ⟨_, hargs⟩ := exprUsesOnlyMask_getAppFnArgsAux mask e [] he (fun _ h => by cases h)
  unfold reduceAppHead at hred
  generalize hga : getAppFnArgs e = p at hred
  have hargs' : ∀ a ∈ p.2, exprUsesOnlyMask mask 0 a = true := by
    rw [← hga]; exact hargs
  cases hp1 : p.1 with
  | const fnName ls =>
    simp only [hp1] at hred
    cases hrec : env.findRec fnName with
    | some recInfo =>
      simp only [hrec] at hred
      split at hred
      · cases hmaj : listGetOpt p.2
            (recInfo.numParams + recInfo.numMotives + recInfo.numMinors + recInfo.numIndices) with
        | none => simp [hmaj] at hred
        | some major =>
          simp only [hmaj] at hred
          have hmajMask : exprUsesOnlyMask mask 0 major = true :=
            hargs' major (listGetOpt_mem p.2 _ major hmaj)
          have hmw := hwh major hmajMask
          have ⟨_, hmargs⟩ := exprUsesOnlyMask_getAppFnArgsAux mask (whnfStep major) [] hmw
            (fun _ h => by cases h)
          generalize hgam : getAppFnArgs (whnfStep major) = mp at hred
          have hmargs' : ∀ a ∈ mp.2, exprUsesOnlyMask mask 0 a = true := by
            rw [← hgam]; exact hmargs
          cases hmp1 : mp.1 with
          | const ctorName _ =>
            simp only [hmp1] at hred
            cases hrule : findRecRule recInfo.rules ctorName with
            | none => simp [hrule] at hred
            | some rule =>
              simp only [hrule] at hred
              split at hred
              · injection hred with hres
                subst hres
                have hrhs0 := henv.2.2 fnName recInfo hrec ctorName rule hrule
                have hrhs : exprUsesOnlyMask mask 0
                    (Expr.substLevels recInfo.levelParams ls rule.rhs) = true :=
                  exprUsesOnlyMask_substLevels mask 0 recInfo.levelParams ls rule.rhs
                    (exprUsesOnlyMask_of_zero mask 0 rule.rhs hrhs0)
                apply exprUsesOnlyMask_mkAppList mask _ _ hrhs
                intro a ha
                simp only [List.mem_append] at ha
                rcases ha with (h1 | h2) | h3
                · exact hargs' a (listTake_mem _ p.2 a h1)
                · exact hmargs' a (listDrop_mem _ mp.2 a (listTake_mem _ _ a h2))
                · exact hargs' a (listDrop_mem _ p.2 a h3)
              · cases hred
          | _ => simp [hmp1] at hred
      · cases hred
    | none =>
      simp only [hrec] at hred
      cases hql : env.quotLiftName with
      | none => simp [hql] at hred
      | some qLift =>
        simp only [hql] at hred
        split at hred
        · cases hqm : env.quotMkName with
          | none => simp [hqm] at hred
          | some qMk =>
            simp only [hqm] at hred
            cases hf : listGetOpt p.2 3 with
            | none => simp [hf] at hred
            | some f =>
              simp only [hf] at hred
              cases hmaj : listGetOpt p.2 5 with
              | none => simp [hmaj] at hred
              | some major =>
                simp only [hmaj] at hred
                have hfMask := hargs' f (listGetOpt_mem p.2 3 f hf)
                have hmajMask := hargs' major (listGetOpt_mem p.2 5 major hmaj)
                have hmw := hwh major hmajMask
                have ⟨_, hmargs⟩ := exprUsesOnlyMask_getAppFnArgsAux mask (whnfStep major) [] hmw
                  (fun _ h => by cases h)
                generalize hgam : getAppFnArgs (whnfStep major) = mp at hred
                have hmargs' : ∀ a ∈ mp.2, exprUsesOnlyMask mask 0 a = true := by
                  rw [← hgam]; exact hmargs
                cases hmp1 : mp.1 with
                | const cName mLs =>
                  simp only [hmp1] at hred
                  split at hred
                  · cases ha : listGetOpt mp.2 2 with
                    | none => simp [ha] at hred
                    | some a =>
                      simp only [ha] at hred
                      injection hred with hres
                      subst hres
                      have haMask := hmargs' a (listGetOpt_mem mp.2 2 a ha)
                      apply exprUsesOnlyMask_mkAppList mask (.app f a) (listDrop 6 p.2)
                      · simp [exprUsesOnlyMask, hfMask, haMask]
                      · intro x hx
                        exact hargs' x (listDrop_mem 6 p.2 x hx)
                  · cases hred
                | _ => simp [hmp1] at hred
        · cases hred
  | _ => simp [hp1] at hred

/-- `whnf` preserves `exprUsesOnlyMask mask 0` under a closed environment `env`. -/
theorem exprUsesOnlyMask_whnf (fuel : Nat) (env : Env) (henv : EnvClosed env)
    (mask : Nat) (e : Expr) (he : exprUsesOnlyMask mask 0 e = true) :
    exprUsesOnlyMask mask 0 (whnf fuel env e) = true := by
  induction fuel generalizing e with
  | zero => exact he
  | succ fuel' ih =>
    cases e with
    | bvar _ => exact he
    | sort _ => exact he
    | lam _ _ => exact he
    | forallE _ _ => exact he
    | lit l =>
      cases l with
      | natVal n =>
        cases n with
        | zero =>
          simp only [whnf]
          cases env.natZeroName <;> rfl
        | succ k =>
          simp only [whnf]
          cases env.natSuccName <;> rfl
      | strVal _ => rfl
    | proj sName idx target =>
      have ht := ih target he
      simp only [whnf]
      cases hst : env.findStruct sName with
      | none => exact ht
      | some si =>
        have ⟨_, htargs⟩ := exprUsesOnlyMask_getAppFnArgsAux mask (whnf fuel' env target) [] ht
          (fun _ h => by cases h)
        generalize hga : getAppFnArgs (whnf fuel' env target) = tp
        have htargs' : ∀ a ∈ tp.2, exprUsesOnlyMask mask 0 a = true := by
          rw [← hga]; exact htargs
        cases tp.1 with
        | const cName _ =>
          simp only
          split
          · cases hfld : listGetOpt tp.2 (si.numParams + idx) with
            | none => exact ht
            | some fld => exact ih fld (htargs' fld (listGetOpt_mem tp.2 _ fld hfld))
          · exact ht
        | _ => exact ht
    | const name ls =>
      simp only [whnf]
      cases hf : env.find name with
      | none => exact he
      | some d =>
        simp only
        split
        · cases hv : d.value with
          | none => exact he
          | some v =>
            have hv0 := (henv.1 name d hf).2 v hv
            exact ih _ (exprUsesOnlyMask_substLevels mask 0 d.levelParams ls v
              (exprUsesOnlyMask_of_zero mask 0 v hv0))
        · exact he
    | letE _ val body =>
      simp only [exprUsesOnlyMask, Bool.and_eq_true] at he
      simp only [whnf]
      exact ih _ (exprUsesOnlyMask_instantiate mask 0 val body he.1.2 he.2)
    | app fn arg =>
      simp only [exprUsesOnlyMask, Bool.and_eq_true] at he
      have hfn := ih fn he.1
      simp only [whnf]
      cases hfnw : whnf fuel' env fn with
      | lam _ body =>
        rw [hfnw] at hfn
        simp only [exprUsesOnlyMask, Bool.and_eq_true] at hfn
        exact ih _ (exprUsesOnlyMask_instantiate mask 0 arg body he.2 hfn.2)
      | const _ _ =>
        have happ : exprUsesOnlyMask mask 0 (.app (whnf fuel' env fn) arg) = true := by
          simp only [exprUsesOnlyMask, Bool.and_eq_true]
          exact ⟨hfn, he.2⟩
        rw [hfnw] at happ
        cases hred : reduceAppHead (whnf fuel' env) env (.app (.const _ _) arg) with
        | none => exact happ
        | some reduced =>
          exact ih reduced (exprUsesOnlyMask_reduceAppHead mask env henv
            (whnf fuel' env) (fun t ht => ih t ht) _ reduced happ hred)
      | app _ _ =>
        have happ : exprUsesOnlyMask mask 0 (.app (whnf fuel' env fn) arg) = true := by
          simp only [exprUsesOnlyMask, Bool.and_eq_true]
          exact ⟨hfn, he.2⟩
        rw [hfnw] at happ
        cases hred : reduceAppHead (whnf fuel' env) env (.app (.app _ _) arg) with
        | none => exact happ
        | some reduced =>
          exact ih reduced (exprUsesOnlyMask_reduceAppHead mask env henv
            (whnf fuel' env) (fun t ht => ih t ht) _ reduced happ hred)
      | bvar _ | sort _ | forallE _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
        rw [hfnw] at hfn
        exact (Bool.and_eq_true _ _).mpr ⟨hfn, he.2⟩

private theorem ctxAgreeOnMask_cons (mask : Nat) (dom : Expr) (ctx1 ctx2 : List Expr)
    (hagree : ctxAgreeOnMask mask ctx1 ctx2) :
    ctxAgreeOnMask (mask * 2 + 1) (dom :: ctx1) (dom :: ctx2) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ k =>
    rw [maskBit_shift_succ] at hi
    exact hagree k hi

private theorem expr_lift_add (a b d : Nat) (e : Expr) :
    Expr.lift a d (Expr.lift b d e) = Expr.lift (a + b) d e := by
  induction e generalizing d with
  | bvar idx =>
    by_cases hlt : idx < d
    · simp [Expr.lift, hlt]
    · have hn : ¬ (idx + b < d) := by omega
      simp [Expr.lift, hlt, hn]
      omega
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app f x ih1 ih2 => simp [Expr.lift, ih1 d, ih2 d]
  | lam t bo ih1 ih2 => simp [Expr.lift, ih1 d, ih2 (d + 1)]
  | forallE t bo ih1 ih2 => simp [Expr.lift, ih1 d, ih2 (d + 1)]
  | letE t v bo ih1 ih2 ih3 => simp [Expr.lift, ih1 d, ih2 d, ih3 (d + 1)]
  | proj _ _ x ih => simp [Expr.lift, ih d]

private theorem ctxMaskClosed_cons (mask : Nat) (dom : Expr) (ctx : List Expr)
    (hdom : exprUsesOnlyMask mask 0 dom = true)
    (hclosed : ctxMaskClosed mask ctx) :
    ctxMaskClosed (mask * 2 + 1) (dom :: ctx) := by
  intro i ty hi hget
  cases i with
  | zero =>
    simp only [ctxGet] at hget
    injection hget with hty
    subst hty
    have hlift := exprUsesOnlyMask_lift_zero mask 1 0 dom hdom
    simpa [exprUsesOnlyMask_succ_depth] using hlift
  | succ k =>
    rw [maskBit_shift_succ] at hi
    simp only [ctxGet] at hget
    have hprev := hclosed k ty hi hget
    have hlift1 := exprUsesOnlyMask_lift_zero mask 1 0 (Expr.lift (k + 1) 0 ty) hprev
    rw [expr_lift_add 1 (k + 1) 0 ty] at hlift1
    have hadd : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hadd] at hlift1
    simpa [exprUsesOnlyMask_succ_depth] using hlift1

/-- Mutual fuel induction establishing free-BVar-masked context-reusability for BOTH
    kernel `inferType` and `isDefEqCtx` (plus mask preservation of inferred types). -/
theorem kernelStep_bvarMask_invariant (fuel : Nat) (env : Env) (henv : EnvClosed env) :
    (∀ (mask : Nat) (ctx1 ctx2 : List Expr) (e : Expr),
      exprUsesOnlyMask mask 0 e = true →
      ctxMaskClosed mask ctx1 →
      ctxAgreeOnMask mask ctx1 ctx2 →
      (kernelStep fuel env).1 ctx1 e = (kernelStep fuel env).1 ctx2 e ∧
      (∀ ty, (kernelStep fuel env).1 ctx1 e = .ok ty → exprUsesOnlyMask mask 0 ty = true)) ∧
    (∀ (mask : Nat) (ctx1 ctx2 : List Expr) (e1 e2 : Expr),
      exprUsesOnlyMask mask 0 e1 = true →
      exprUsesOnlyMask mask 0 e2 = true →
      ctxMaskClosed mask ctx1 →
      ctxAgreeOnMask mask ctx1 ctx2 →
      (kernelStep fuel env).2 ctx1 e1 e2 = (kernelStep fuel env).2 ctx2 e1 e2) := by
  induction fuel with
  | zero =>
    constructor
    · intro mask ctx1 ctx2 e _ _ _
      exact ⟨rfl, fun _ h => by cases h⟩
    · intro mask ctx1 ctx2 e1 e2 _ _ _ _
      rfl
  | succ fuel' ih =>
    rcases ih with ⟨ihInf, ihDeq⟩
    constructor
    · -- Part A: `inferNext`
      intro mask ctx1 ctx2 e he hcl hagree
      cases e with
      | bvar idx =>
        simp only [exprUsesOnlyMask, Nat.blt_eq, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at he
        have hget := hagree idx he
        dsimp only [kernelStep]
        rw [hget]
        constructor
        · rfl
        · intro ty hty
          cases hg : ctxGet ctx2 idx with
          | none => simp [hg] at hty
          | some rawTy =>
            simp only [hg] at hty
            injection hty with hEq
            subst hEq
            rw [← hget] at hg
            exact hcl idx rawTy he hg
      | sort u =>
        dsimp only [kernelStep]
        exact ⟨rfl, fun ty hty => by injection hty with hEq; subst hEq; rfl⟩
      | const name ls =>
        dsimp only [kernelStep]
        constructor
        · rfl
        · intro ty hty
          cases hf : env.find name with
          | none => simp [hf] at hty
          | some d =>
            simp only [hf] at hty
            split at hty
            · injection hty with hEq
              subst hEq
              have hd0 := (henv.1 name d hf).1
              exact exprUsesOnlyMask_substLevels mask 0 d.levelParams ls d.type
                (exprUsesOnlyMask_of_zero mask 0 d.type hd0)
            · cases hty
      | lit l =>
        dsimp only [kernelStep]
        constructor
        · rfl
        · intro ty hty
          cases l with
          | natVal _ =>
            cases hn : env.natTypeName with
            | none => simp [hn] at hty
            | some n =>
              simp only [hn] at hty
              split at hty
              · injection hty with hEq; subst hEq; rfl
              · cases hty
          | strVal _ =>
            cases hs : env.stringTypeName with
            | none => simp [hs] at hty
            | some s =>
              simp only [hs] at hty
              split at hty
              · injection hty with hEq; subst hEq; rfl
              · cases hty
      | forallE dom body =>
        simp only [exprUsesOnlyMask, Bool.and_eq_true] at he
        have ⟨hdomEq, _⟩ := ihInf mask ctx1 ctx2 dom he.1 hcl hagree
        have hbodyMask : exprUsesOnlyMask (mask * 2 + 1) 0 body = true := by
          simpa [exprUsesOnlyMask_succ_depth] using he.2
        have ⟨hbodyEq, _⟩ := ihInf (mask * 2 + 1) (dom :: ctx1) (dom :: ctx2) body hbodyMask
          (ctxMaskClosed_cons mask dom ctx1 he.1 hcl)
          (ctxAgreeOnMask_cons mask dom ctx1 ctx2 hagree)
        dsimp only [kernelStep, inferCodomain]
        rw [hdomEq, hbodyEq]
        constructor
        · rfl
        · intro ty hty
          cases hd : (kernelStep fuel' env).1 ctx2 dom with
          | error _ => simp [hd] at hty
          | ok domTy =>
            simp only [hd] at hty
            cases hs1 : ensureSort fuel' env domTy with
            | error _ => simp [hs1] at hty
            | ok u1 =>
              simp only [hs1] at hty
              cases hb : (kernelStep fuel' env).1 (dom :: ctx2) body with
              | error _ => simp [hb] at hty
              | ok bTy =>
                simp only [hb] at hty
                cases hs2 : ensureSort fuel' env bTy with
                | error _ => simp [hs2] at hty
                | ok u2 =>
                  simp only [hs2] at hty
                  injection hty with hEq; subst hEq; rfl
      | lam dom body =>
        simp only [exprUsesOnlyMask, Bool.and_eq_true] at he
        have ⟨hdomEq, _⟩ := ihInf mask ctx1 ctx2 dom he.1 hcl hagree
        have hbodyMask : exprUsesOnlyMask (mask * 2 + 1) 0 body = true := by
          simpa [exprUsesOnlyMask_succ_depth] using he.2
        have ⟨hbodyEq, hbodyOk⟩ := ihInf (mask * 2 + 1) (dom :: ctx1) (dom :: ctx2) body hbodyMask
          (ctxMaskClosed_cons mask dom ctx1 he.1 hcl)
          (ctxAgreeOnMask_cons mask dom ctx1 ctx2 hagree)
        dsimp only [kernelStep]
        rw [hdomEq, hbodyEq]
        constructor
        · rfl
        · intro ty hty
          cases hd : (kernelStep fuel' env).1 ctx2 dom with
          | error _ => simp [hd] at hty
          | ok domTy =>
            simp only [hd] at hty
            cases hs1 : ensureSort fuel' env domTy with
            | error _ => simp [hs1] at hty
            | ok _ =>
              simp only [hs1] at hty
              cases hbRes : (kernelStep fuel' env).1 (dom :: ctx2) body with
              | error _ => simp [hbRes] at hty
              | ok bodyTy =>
                simp only [hbRes] at hty
                injection hty with hEq
                subst hEq
                rw [← hbodyEq] at hbRes
                have hbt := hbodyOk bodyTy hbRes
                simp only [exprUsesOnlyMask, Bool.and_eq_true]
                exact ⟨he.1, by simpa [exprUsesOnlyMask_succ_depth] using hbt⟩
      | app fn arg =>
        simp only [exprUsesOnlyMask, Bool.and_eq_true] at he
        have ⟨hfnEq, hfnOk⟩ := ihInf mask ctx1 ctx2 fn he.1 hcl hagree
        have ⟨hargEq, hargOk⟩ := ihInf mask ctx1 ctx2 arg he.2 hcl hagree
        dsimp only [kernelStep]
        cases hfn1 : (kernelStep fuel' env).1 ctx1 fn with
        | error msg =>
          rw [hfn1] at hfnEq
          rw [← hfnEq]
          exact ⟨rfl, fun _ h => by cases h⟩
        | ok fnTy =>
          have hfn2 : (kernelStep fuel' env).1 ctx2 fn = .ok fnTy := by rw [← hfnEq, hfn1]
          have hfnTyMask := hfnOk fnTy hfn1
          have hwhMask := exprUsesOnlyMask_whnf fuel' env henv mask fnTy hfnTyMask
          rw [hfn2]
          dsimp only
          cases hwh : whnf fuel' env fnTy with
          | forallE dom cod =>
            rw [hwh] at hwhMask
            simp only [exprUsesOnlyMask, Bool.and_eq_true] at hwhMask
            cases ha1 : (kernelStep fuel' env).1 ctx1 arg with
            | error msg =>
              rw [ha1] at hargEq
              rw [← hargEq]
              exact ⟨rfl, fun _ h => by cases h⟩
            | ok argTy =>
              have ha2 : (kernelStep fuel' env).1 ctx2 arg = .ok argTy := by rw [← hargEq, ha1]
              have hargTyMask := hargOk argTy ha1
              have hdeq := ihDeq mask ctx1 ctx2 dom argTy hwhMask.1 hargTyMask hcl hagree
              rw [ha2]
              dsimp only
              rw [hdeq]
              constructor
              · rfl
              · intro ty hty
                split at hty
                · injection hty with hEq
                  subst hEq
                  exact exprUsesOnlyMask_instantiate mask 0 arg cod he.2 hwhMask.2
                · cases hty
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
            exact ⟨rfl, fun _ h => by cases h⟩
      | proj sName idx target =>
        have ⟨htEq, htOk⟩ := ihInf mask ctx1 ctx2 target he hcl hagree
        dsimp only [kernelStep]
        cases hst : env.findStruct sName with
        | none => exact ⟨rfl, fun _ h => by cases h⟩
        | some si =>
          dsimp only
          cases ht1 : (kernelStep fuel' env).1 ctx1 target with
          | error msg =>
            rw [ht1] at htEq
            rw [← htEq]
            exact ⟨rfl, fun _ h => by cases h⟩
          | ok targetTy =>
            have ht2 : (kernelStep fuel' env).1 ctx2 target = .ok targetTy := by rw [← htEq, ht1]
            have htTyMask := htOk targetTy ht1
            have hwhMask := exprUsesOnlyMask_whnf fuel' env henv mask targetTy htTyMask
            have ⟨_, htArgsMask⟩ := exprUsesOnlyMask_getAppFnArgsAux mask (whnf fuel' env targetTy)
              [] hwhMask (fun _ h => by cases h)
            rw [ht2]
            dsimp only
            generalize hga : getAppFnArgs (whnf fuel' env targetTy) = tp
            have htArgsMask' : ∀ a ∈ tp.2, exprUsesOnlyMask mask 0 a = true := by
              rw [← hga]; exact htArgsMask
            rcases tp with ⟨tp1, tp2⟩
            cases tp1 with
            | const hName ls =>
              dsimp only
              split
              · rename_i hcond
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                cases hgetFld : listGetOpt si.fieldTypes idx with
                | none => exact ⟨rfl, fun _ h => by cases h⟩
                | some fldTyRaw =>
                  have hfld0 := henv.2.1 sName si hst idx fldTyRaw hgetFld
                  have hfldSub : exprUsesOnlyMask mask (tp2.length + idx)
                      (Expr.substLevels si.levelParams ls fldTyRaw) = true := by
                    rw [hcond.2]
                    exact exprUsesOnlyMask_substLevels mask (si.numParams + idx)
                      si.levelParams ls fldTyRaw
                      (exprUsesOnlyMask_of_zero mask (si.numParams + idx) fldTyRaw hfld0)
                  dsimp only
                  have hUseFld : ∀ (e0 : Expr), exprUsesOnlyMask mask 0 e0 = true →
                      (if si.isPropStruct = true then
                        match (kernelStep fuel' env).1 ctx1 e0 with
                        | Except.error msg => Except.error msg
                        | Except.ok fldSort =>
                          match ensureSort fuel' env fldSort with
                          | Except.error msg => Except.error msg
                          | Except.ok u =>
                            if Level.isZero (Level.normalize u) = true then Except.ok e0
                            else Except.error "illegal projection from Prop structure"
                      else Except.ok e0) =
                      (if si.isPropStruct = true then
                        match (kernelStep fuel' env).1 ctx2 e0 with
                        | Except.error msg => Except.error msg
                        | Except.ok fldSort =>
                          match ensureSort fuel' env fldSort with
                          | Except.error msg => Except.error msg
                          | Except.ok u =>
                            if Level.isZero (Level.normalize u) = true then Except.ok e0
                            else Except.error "illegal projection from Prop structure"
                      else Except.ok e0) ∧
                      (∀ ty,
                        (if si.isPropStruct = true then
                          match (kernelStep fuel' env).1 ctx1 e0 with
                          | Except.error msg => Except.error msg
                          | Except.ok fldSort =>
                            match ensureSort fuel' env fldSort with
                            | Except.error msg => Except.error msg
                            | Except.ok u =>
                              if Level.isZero (Level.normalize u) = true then Except.ok e0
                              else Except.error "illegal projection from Prop structure"
                        else Except.ok e0) = Except.ok ty →
                        exprUsesOnlyMask mask 0 ty = true) := by
                    intro e0 he0
                    cases si.isPropStruct with
                    | false =>
                      exact ⟨rfl, fun ty hty => by injection hty with hEq; subst hEq; exact he0⟩
                    | true =>
                      have ⟨hfsEq, _⟩ := ihInf mask ctx1 ctx2 e0 he0 hcl hagree
                      rw [hfsEq]
                      constructor
                      · rfl
                      · intro ty hty
                        cases hfs : (kernelStep fuel' env).1 ctx2 e0 with
                        | error _ => simp [hfs] at hty
                        | ok fldSort =>
                          simp only [hfs] at hty
                          cases hs : ensureSort fuel' env fldSort with
                          | error _ => simp [hs] at hty
                          | ok u =>
                            simp only [hs] at hty
                            by_cases hz : Level.isZero (Level.normalize u) = true
                            · simp only [hz, ↓reduceIte] at hty
                              injection hty with hEq; subst hEq; exact he0
                            · simp only [hz, ↓reduceIte] at hty
                              cases hty
                  apply hUseFld
                  have hCap : ∀ (f : Nat → Nat → List Expr) (g : List Expr → Expr → Expr),
                      (∀ i, f i 0 = []) →
                      (∀ i n, f i (n + 1) = .proj sName i target :: f (i + 1) n) →
                      (∀ e0, g [] e0 = e0) →
                      (∀ v r e0, g (v :: r) e0 = g r (Expr.instantiate v r.length e0)) →
                      exprUsesOnlyMask mask 0
                        (g (tp2 ++ f 0 idx) (Expr.substLevels si.levelParams ls fldTyRaw)) = true := by
                    intro f g hf0 hfs hg0 hgc
                    have hPrior : ∀ i n, (f i n).length = n ∧
                        ∀ x ∈ f i n, exprUsesOnlyMask mask 0 x = true := by
                      intro i n
                      induction n generalizing i with
                      | zero =>
                        rw [hf0 i]
                        exact ⟨rfl, fun _ h => by cases h⟩
                      | succ k ihk =>
                        rw [hfs i k]
                        have ⟨hlen, hmem⟩ := ihk (i + 1)
                        refine ⟨by simp [hlen], fun x hx => ?_⟩
                        cases hx with
                        | head => exact he
                        | tail _ hm => exact hmem x hm
                    have hGo : ∀ (vals : List Expr) (body : Expr),
                        (∀ v ∈ vals, exprUsesOnlyMask mask 0 v = true) →
                        exprUsesOnlyMask mask vals.length body = true →
                        exprUsesOnlyMask mask 0 (g vals body) = true := by
                      intro vals
                      induction vals with
                      | nil => intro body _ hb; rw [hg0]; exact hb
                      | cons v rest ihr =>
                        intro body hvs hb
                        rw [hgc]
                        apply ihr (Expr.instantiate v rest.length body)
                        · intro x hx; exact hvs x (.tail _ hx)
                        · exact exprUsesOnlyMask_instantiate mask rest.length v body
                            (hvs v (.head _)) hb
                    apply hGo
                    · intro x hx
                      simp only [List.mem_append] at hx
                      rcases hx with h1 | h2
                      · exact htArgsMask' x h1
                      · exact (hPrior 0 idx).2 x h2
                    · rw [List.length_append, (hPrior 0 idx).1]
                      exact hfldSub
                  exact hCap _ _ (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
              · exact ⟨rfl, fun _ h => by cases h⟩
            | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
              exact ⟨rfl, fun _ h => by cases h⟩
      | letE ty val body =>
        simp only [exprUsesOnlyMask, Bool.and_eq_true] at he
        rcases he with ⟨⟨htyM, hvalM⟩, hbodyM⟩
        have ⟨htyEq, _⟩ := ihInf mask ctx1 ctx2 ty htyM hcl hagree
        have ⟨hvalEq, hvalOk⟩ := ihInf mask ctx1 ctx2 val hvalM hcl hagree
        have hinstM := exprUsesOnlyMask_instantiate mask 0 val body hvalM hbodyM
        have ⟨hinstEq, hinstOk⟩ := ihInf mask ctx1 ctx2 (Expr.instantiate val 0 body)
          hinstM hcl hagree
        dsimp only [kernelStep]
        rw [htyEq]
        cases hty2 : (kernelStep fuel' env).1 ctx2 ty with
        | error _ => exact ⟨rfl, fun _ h => by cases h⟩
        | ok tySort =>
          dsimp only
          cases hs : ensureSort fuel' env tySort with
          | error _ => exact ⟨rfl, fun _ h => by cases h⟩
          | ok _ =>
            dsimp only
            cases hv1 : (kernelStep fuel' env).1 ctx1 val with
            | error _ =>
              rw [hv1] at hvalEq
              rw [← hvalEq]
              exact ⟨rfl, fun _ h => by cases h⟩
            | ok valTy =>
              have hv2 : (kernelStep fuel' env).1 ctx2 val = .ok valTy := by rw [← hvalEq, hv1]
              have hvalTyM := hvalOk valTy hv1
              have hdeq := ihDeq mask ctx1 ctx2 ty valTy htyM hvalTyM hcl hagree
              rw [hv2]
              dsimp only
              rw [hdeq]
              split
              · exact ⟨hinstEq, hinstOk⟩
              · exact ⟨rfl, fun _ h => by cases h⟩
    · -- Part B: `defEqNext`
      intro mask ctx1 ctx2 e1 e2 he1 he2 hcl hagree
      have hw1M := exprUsesOnlyMask_whnf fuel' env henv mask e1 he1
      have hw2M := exprUsesOnlyMask_whnf fuel' env henv mask e2 he2
      dsimp only [kernelStep]
      generalize hw1eq : whnf fuel' env e1 = w1
      generalize hw2eq : whnf fuel' env e2 = w2
      rw [hw1eq] at hw1M
      rw [hw2eq] at hw2M
      have hLiftMask : ∀ w, exprUsesOnlyMask mask 0 w = true →
          exprUsesOnlyMask (mask * 2 + 1) 0 (.app (Expr.lift 1 0 w) (.bvar 0)) = true := by
        intro w hw
        simp only [exprUsesOnlyMask, Bool.and_eq_true]
        refine ⟨?_, by simp [maskBit_shift_zero]⟩
        have hl := exprUsesOnlyMask_lift_zero mask 1 0 w hw
        simpa [exprUsesOnlyMask_succ_depth] using hl
      -- Step 1, 2 & 3: combine `structEq`, `structEtaEq`, and proof-irrelevance directly
      have hIteCong : ∀ (a b c d : Bool), a = b → c = d →
          (if a = true then true else c) = (if b = true then true else d) := by
        intro a b c d hab hcd; rw [hab, hcd]
      apply hIteCong
      · -- `structEtaEq` agrees
        apply hIteCong
        · -- `structEq` agrees
          cases w1 with
          | bvar i =>
            cases w2 with
            | lam ty2 b2 =>
              simp only [exprUsesOnlyMask, Bool.and_eq_true] at hw2M
              exact ihDeq (mask * 2 + 1) (ty2 :: ctx1) (ty2 :: ctx2)
                (.app (Expr.lift 1 0 (.bvar i)) (.bvar 0)) b2
                (hLiftMask (.bvar i) hw1M)
                (by simpa [exprUsesOnlyMask_succ_depth] using hw2M.2)
                (ctxMaskClosed_cons mask ty2 ctx1 hw2M.1 hcl)
                (ctxAgreeOnMask_cons mask ty2 ctx1 ctx2 hagree)
            | _ => rfl
          | sort _ => cases w2 <;> rfl
          | const n1 ls1 =>
            cases w2 with
            | lam ty2 b2 =>
              simp only [exprUsesOnlyMask, Bool.and_eq_true] at hw2M
              exact ihDeq (mask * 2 + 1) (ty2 :: ctx1) (ty2 :: ctx2)
                (.app (Expr.lift 1 0 (.const n1 ls1)) (.bvar 0)) b2
                (hLiftMask (.const n1 ls1) hw1M)
                (by simpa [exprUsesOnlyMask_succ_depth] using hw2M.2)
                (ctxMaskClosed_cons mask ty2 ctx1 hw2M.1 hcl)
                (ctxAgreeOnMask_cons mask ty2 ctx1 ctx2 hagree)
            | _ => rfl
          | app f1 a1 =>
            simp only [exprUsesOnlyMask, Bool.and_eq_true] at hw1M
            cases w2 with
            | app f2 a2 =>
              simp only [exprUsesOnlyMask, Bool.and_eq_true] at hw2M
              dsimp only
              rw [ihDeq mask ctx1 ctx2 f1 f2 hw1M.1 hw2M.1 hcl hagree,
                  ihDeq mask ctx1 ctx2 a1 a2 hw1M.2 hw2M.2 hcl hagree]
            | lam ty2 b2 =>
              simp only [exprUsesOnlyMask, Bool.and_eq_true] at hw2M
              exact ihDeq (mask * 2 + 1) (ty2 :: ctx1) (ty2 :: ctx2)
                (.app (Expr.lift 1 0 (.app f1 a1)) (.bvar 0)) b2
                (hLiftMask (.app f1 a1) (by simp [exprUsesOnlyMask, hw1M]))
                (by simpa [exprUsesOnlyMask_succ_depth] using hw2M.2)
                (ctxMaskClosed_cons mask ty2 ctx1 hw2M.1 hcl)
                (ctxAgreeOnMask_cons mask ty2 ctx1 ctx2 hagree)
            | _ => rfl
          | lam ty1 b1 =>
            simp only [exprUsesOnlyMask, Bool.and_eq_true] at hw1M
            cases w2 with
            | lam ty2 b2 =>
              simp only [exprUsesOnlyMask, Bool.and_eq_true] at hw2M
              dsimp only [equalBinders]
              rw [ihDeq mask ctx1 ctx2 ty1 ty2 hw1M.1 hw2M.1 hcl hagree,
                  ihDeq (mask * 2 + 1) (ty1 :: ctx1) (ty1 :: ctx2) b1 b2
                    (by simpa [exprUsesOnlyMask_succ_depth] using hw1M.2)
                    (by simpa [exprUsesOnlyMask_succ_depth] using hw2M.2)
                    (ctxMaskClosed_cons mask ty1 ctx1 hw1M.1 hcl)
                    (ctxAgreeOnMask_cons mask ty1 ctx1 ctx2 hagree)]
            | bvar _ | const _ _ | app _ _ =>
              exact ihDeq (mask * 2 + 1) (ty1 :: ctx1) (ty1 :: ctx2) b1
                (.app (Expr.lift 1 0 _) (.bvar 0))
                (by simpa [exprUsesOnlyMask_succ_depth] using hw1M.2)
                (hLiftMask _ hw2M)
                (ctxMaskClosed_cons mask ty1 ctx1 hw1M.1 hcl)
                (ctxAgreeOnMask_cons mask ty1 ctx1 ctx2 hagree)
            | _ => rfl
          | forallE ty1 b1 =>
            simp only [exprUsesOnlyMask, Bool.and_eq_true] at hw1M
            cases w2 with
            | forallE ty2 b2 =>
              simp only [exprUsesOnlyMask, Bool.and_eq_true] at hw2M
              dsimp only [equalBinders]
              rw [ihDeq mask ctx1 ctx2 ty1 ty2 hw1M.1 hw2M.1 hcl hagree,
                  ihDeq (mask * 2 + 1) (ty1 :: ctx1) (ty1 :: ctx2) b1 b2
                    (by simpa [exprUsesOnlyMask_succ_depth] using hw1M.2)
                    (by simpa [exprUsesOnlyMask_succ_depth] using hw2M.2)
                    (ctxMaskClosed_cons mask ty1 ctx1 hw1M.1 hcl)
                    (ctxAgreeOnMask_cons mask ty1 ctx1 ctx2 hagree)]
            | _ => rfl
          | letE _ _ _ => cases w2 <;> rfl
          | lit _ => cases w2 <;> rfl
          | proj s1 i1 t1 =>
            cases w2 with
            | proj s2 i2 t2 =>
              dsimp only
              rw [ihDeq mask ctx1 ctx2 t1 t2 hw1M hw2M hcl hagree]
            | _ => rfl
        · -- `checkEta w1 w2 || checkEta w2 w1` agrees
          congr 1
          · -- `checkEta w1 w2`
            have ⟨_, hcArgsM⟩ := exprUsesOnlyMask_getAppFnArgsAux mask w1 [] hw1M
              (fun _ h => by cases h)
            have ⟨hoInfEq, _⟩ := ihInf mask ctx1 ctx2 w2 hw2M hcl hagree
            generalize hga : getAppFnArgs w1 = cp
            have hcArgsM' : ∀ a ∈ cp.2, exprUsesOnlyMask mask 0 a = true := by
              rw [← hga]; exact hcArgsM
            rcases cp with ⟨cp1, cp2⟩
            cases cp1 with
            | const cName _ =>
              dsimp only
              cases env.findStructByCtor cName with
              | none => rfl
              | some si =>
                simp only [hoInfEq]
                split
                · cases (kernelStep fuel' env).1 ctx2 w2 with
                  | error _ => rfl
                  | ok otherTy =>
                    dsimp only
                    cases (getAppFnArgs (whnf fuel' env otherTy)).1 with
                    | const oName _ =>
                      dsimp only
                      congr 1
                      have hfsM : ∀ f ∈ listDrop si.numParams cp2, exprUsesOnlyMask mask 0 f = true :=
                        fun x hx => hcArgsM' x (listDrop_mem si.numParams cp2 x hx)
                      generalize listDrop si.numParams cp2 = fs at hfsM ⊢
                      generalize (0 : Nat) = fidx
                      induction fs generalizing fidx with
                      | nil => rfl
                      | cons f rest ihr =>
                        change ((kernelStep fuel' env).2 ctx1 (.proj si.structName fidx w2) f && _) =
                               ((kernelStep fuel' env).2 ctx2 (.proj si.structName fidx w2) f && _)
                        rw [ihDeq mask ctx1 ctx2 (.proj si.structName fidx w2) f
                              hw2M (hfsM f (.head _)) hcl hagree,
                            ihr (fun x hx => hfsM x (.tail _ hx)) (fidx + 1)]
                    | _ => rfl
                · rfl
            | _ => rfl
          · -- `checkEta w2 w1`
            have ⟨_, hcArgsM⟩ := exprUsesOnlyMask_getAppFnArgsAux mask w2 [] hw2M
              (fun _ h => by cases h)
            have ⟨hoInfEq, _⟩ := ihInf mask ctx1 ctx2 w1 hw1M hcl hagree
            generalize hga : getAppFnArgs w2 = cp
            have hcArgsM' : ∀ a ∈ cp.2, exprUsesOnlyMask mask 0 a = true := by
              rw [← hga]; exact hcArgsM
            rcases cp with ⟨cp1, cp2⟩
            cases cp1 with
            | const cName _ =>
              dsimp only
              cases env.findStructByCtor cName with
              | none => rfl
              | some si =>
                simp only [hoInfEq]
                split
                · cases (kernelStep fuel' env).1 ctx2 w1 with
                  | error _ => rfl
                  | ok otherTy =>
                    dsimp only
                    cases (getAppFnArgs (whnf fuel' env otherTy)).1 with
                    | const oName _ =>
                      dsimp only
                      congr 1
                      have hfsM : ∀ f ∈ listDrop si.numParams cp2, exprUsesOnlyMask mask 0 f = true :=
                        fun x hx => hcArgsM' x (listDrop_mem si.numParams cp2 x hx)
                      generalize listDrop si.numParams cp2 = fs at hfsM ⊢
                      generalize (0 : Nat) = fidx
                      induction fs generalizing fidx with
                      | nil => rfl
                      | cons f rest ihr =>
                        change ((kernelStep fuel' env).2 ctx1 (.proj si.structName fidx w1) f && _) =
                               ((kernelStep fuel' env).2 ctx2 (.proj si.structName fidx w1) f && _)
                        rw [ihDeq mask ctx1 ctx2 (.proj si.structName fidx w1) f
                              hw1M (hfsM f (.head _)) hcl hagree,
                            ihr (fun x hx => hfsM x (.tail _ hx)) (fidx + 1)]
                    | _ => rfl
                · rfl
            | _ => rfl
      · -- Proof irrelevance / `uniqueInhabitant` branch
        have ⟨hw1InfEq, hw1InfOk⟩ := ihInf mask ctx1 ctx2 w1 hw1M hcl hagree
        have ⟨hw2InfEq, hw2InfOk⟩ := ihInf mask ctx1 ctx2 w2 hw2M hcl hagree
        split
        · rfl
        · cases h1 : (kernelStep fuel' env).1 ctx1 w1 with
          | error _ =>
            rw [h1] at hw1InfEq
            rw [← hw1InfEq]
          | ok ty1 =>
            have h1' : (kernelStep fuel' env).1 ctx2 w1 = .ok ty1 := by rw [← hw1InfEq, h1]
            have hty1M := hw1InfOk ty1 h1
            rw [h1']
            dsimp only
            cases h2 : (kernelStep fuel' env).1 ctx1 w2 with
            | error _ =>
              rw [h2] at hw2InfEq
              rw [← hw2InfEq]
            | ok ty2 =>
              have h2' : (kernelStep fuel' env).1 ctx2 w2 = .ok ty2 := by rw [← hw2InfEq, h2]
              have hty2M := hw2InfOk ty2 h2
              have ⟨hty1InfEq, _⟩ := ihInf mask ctx1 ctx2 ty1 hty1M hcl hagree
              have hdeqTy := ihDeq mask ctx1 ctx2 ty1 ty2 hty1M hty2M hcl hagree
              rw [h2']
              dsimp only
              rw [hty1InfEq, hdeqTy]

/-- Free-BVar-masked context-reusable `infer` cache soundness (`bvarMaskCache_sound`):
    if `e` only references free BVars in `mask`, `mask` is dependency-closed in `env1`,
    and `env1`/`env2` agree on all indices in `mask`, then `inferType` under `env1`
    produces the exact same result as `inferType` under `env2`. -/
theorem bvarMaskCache_sound (fuel : Nat) (env : Env) (henv : EnvClosed env)
    (mask : Nat) (env1 env2 : List Expr) (e : Expr)
    (he : exprUsesOnlyMask mask 0 e = true)
    (hcl : ctxMaskClosed mask env1)
    (hagree : ctxAgreeOnMask mask env1 env2) :
    inferType fuel env env1 e = inferType fuel env env2 e :=
  ((kernelStep_bvarMask_invariant fuel env henv).1 mask env1 env2 e he hcl hagree).1

/-- Corollary directly driven by the 64-bit `exprBVarMask` computer and runtime
    `ctxAgreeOnMaskB` bitmask check. -/
theorem bvarMaskCache_runtime_sound (fuel : Nat) (env : Env) (henv : EnvClosed env)
    (mask : Nat) (env1 env2 : List Expr) (e : Expr)
    (hmask : exprBVarMask 0 e = some mask)
    (hcl : ctxMaskClosed mask env1)
    (hagreeB : ctxAgreeOnMaskB mask env1 env2 = true) :
    inferType fuel env env1 e = inferType fuel env env2 e := by
  have ⟨h64, he⟩ := exprBVarMask_sound 0 e mask hmask
  have hagree := ctxAgreeOnMaskB_sound mask env1 env2 h64 hagreeB
  exact bvarMaskCache_sound fuel env henv mask env1 env2 e he hcl hagree

/-! ## 4. Giant Zero-Reset Arena Layout Disjointness (`lazyArenaLayout_disjoint`) -/

/-- Exact pairwise interval disjointness of all 11 Wave 12-C sub-arenas strictly inside
    `[300,000,000 .. 360,000,000)`, disjoint from legacy `[0 .. 300M)` and
    `OFF_EXP_E_MAP = 360M .. K_HEAP_WORDS`, with `LAZY_K_HEAP_WORDS = 2,143,450,496 < 2^31`. -/
theorem lazyArenaLayout_disjoint :
    LAZY_LEGACY_END = OFF_LAZY_BASE ∧
    OFF_LAZY_BASE = 300000000 ∧
    OFF_LAZY_BASE = OFF_C_PROP_PARAM_MASK ∧
    OFF_C_PROP_PARAM_MASK + LAZY_C_CAP * LAZY_C_STRIDE = OFF_LAZY_ENV_SLOTS ∧
    OFF_LAZY_ENV_SLOTS + LAZY_ENV_CAP * LAZY_ENV_STRIDE = OFF_LAZY_LENV ∧
    OFF_LAZY_LENV + LAZY_LENV_CAP * LAZY_LENV_STRIDE = OFF_LAZY_LCTX ∧
    OFF_LAZY_LCTX + LAZY_LCTX_CAP * LAZY_LCTX_STRIDE = OFF_LAZY_INF_CACHE ∧
    OFF_LAZY_INF_CACHE + LAZY_INF_CAP * LAZY_INF_STRIDE = OFF_LAZY_WHNF_CACHE ∧
    OFF_LAZY_WHNF_CACHE + LAZY_WHNF_CAP * LAZY_WHNF_STRIDE = OFF_LAZY_DEQ_CACHE ∧
    OFF_LAZY_DEQ_CACHE + LAZY_DEQ_CAP * LAZY_DEQ_STRIDE = OFF_LAZY_SYM_PLAN_IDX ∧
    OFF_LAZY_SYM_PLAN_IDX + LAZY_SYM_IDX_CAP * LAZY_SYM_IDX_STRIDE = OFF_LAZY_SYM_PLAN_OPS ∧
    OFF_LAZY_SYM_PLAN_OPS + LAZY_SYM_OPS_CAP * LAZY_SYM_OPS_STRIDE = OFF_LAZY_BVAR_MASK ∧
    OFF_LAZY_BVAR_MASK + LAZY_BVAR_MASK_CAP * LAZY_BVAR_MASK_STRIDE = OFF_LAZY_DEFERRED_Q ∧
    OFF_LAZY_DEFERRED_Q + LAZY_DEFER_Q_CAP * LAZY_DEFER_Q_STRIDE = OFF_LAZY_END ∧
    OFF_C_PROP_PARAM_MASK < OFF_LAZY_ENV_SLOTS ∧
    OFF_LAZY_ENV_SLOTS < OFF_LAZY_LENV ∧
    OFF_LAZY_LENV < OFF_LAZY_LCTX ∧
    OFF_LAZY_LCTX < OFF_LAZY_INF_CACHE ∧
    OFF_LAZY_INF_CACHE < OFF_LAZY_WHNF_CACHE ∧
    OFF_LAZY_WHNF_CACHE < OFF_LAZY_DEQ_CACHE ∧
    OFF_LAZY_DEQ_CACHE < OFF_LAZY_SYM_PLAN_IDX ∧
    OFF_LAZY_SYM_PLAN_IDX < OFF_LAZY_SYM_PLAN_OPS ∧
    OFF_LAZY_SYM_PLAN_OPS < OFF_LAZY_BVAR_MASK ∧
    OFF_LAZY_BVAR_MASK < OFF_LAZY_DEFERRED_Q ∧
    OFF_LAZY_DEFERRED_Q < OFF_LAZY_END ∧
    OFF_LAZY_END < OFF_LAZY_LIMIT ∧
    OFF_LAZY_LIMIT = 360000000 ∧
    OFF_LAZY_LIMIT < LAZY_K_HEAP_WORDS ∧
    LAZY_K_HEAP_WORDS = 2143450496 ∧
    LAZY_K_HEAP_WORDS < 2 ^ 31 := by
  decide

/-- Parametric index bounds: every valid entry `(i, w)` in key Wave 12-C sub-arenas
    (`OFF_C_PROP_PARAM_MASK`, `OFF_LAZY_ENV_SLOTS`, `OFF_LAZY_INF_CACHE`,
    `OFF_LAZY_SYM_PLAN_OPS`, `OFF_LAZY_DEFERRED_Q`) lands strictly inside its own
    sub-arena and strictly inside `[300M .. 360M)`. -/
theorem lazyArenaLayout_indexBounds
    (iProp iEnv wEnv iInf wInf iOps iDef wDef : Nat)
    (hProp : iProp < LAZY_C_CAP)
    (hEnv : iEnv < LAZY_ENV_CAP) (hwEnv : wEnv < LAZY_ENV_STRIDE)
    (hInf : iInf < LAZY_INF_CAP) (hwInf : wInf < LAZY_INF_STRIDE)
    (hOps : iOps < LAZY_SYM_OPS_CAP)
    (hDef : iDef < LAZY_DEFER_Q_CAP) (hwDef : wDef < LAZY_DEFER_Q_STRIDE) :
    (OFF_LAZY_BASE ≤ OFF_C_PROP_PARAM_MASK + iProp ∧
     OFF_C_PROP_PARAM_MASK + iProp < OFF_LAZY_ENV_SLOTS) ∧
    (OFF_LAZY_ENV_SLOTS ≤ OFF_LAZY_ENV_SLOTS + iEnv * LAZY_ENV_STRIDE + wEnv ∧
     OFF_LAZY_ENV_SLOTS + iEnv * LAZY_ENV_STRIDE + wEnv < OFF_LAZY_LENV) ∧
    (OFF_LAZY_INF_CACHE ≤ OFF_LAZY_INF_CACHE + iInf * LAZY_INF_STRIDE + wInf ∧
     OFF_LAZY_INF_CACHE + iInf * LAZY_INF_STRIDE + wInf < OFF_LAZY_WHNF_CACHE) ∧
    (OFF_LAZY_SYM_PLAN_OPS ≤ OFF_LAZY_SYM_PLAN_OPS + iOps ∧
     OFF_LAZY_SYM_PLAN_OPS + iOps < OFF_LAZY_BVAR_MASK) ∧
    (OFF_LAZY_DEFERRED_Q ≤ OFF_LAZY_DEFERRED_Q + iDef * LAZY_DEFER_Q_STRIDE + wDef ∧
     OFF_LAZY_DEFERRED_Q + iDef * LAZY_DEFER_Q_STRIDE + wDef < OFF_LAZY_LIMIT) := by
  dsimp [OFF_LAZY_BASE, OFF_LAZY_LIMIT,
    OFF_C_PROP_PARAM_MASK, LAZY_C_CAP, LAZY_C_STRIDE,
    OFF_LAZY_ENV_SLOTS, LAZY_ENV_CAP, LAZY_ENV_STRIDE,
    OFF_LAZY_LENV, LAZY_LENV_CAP, LAZY_LENV_STRIDE,
    OFF_LAZY_LCTX, LAZY_LCTX_CAP, LAZY_LCTX_STRIDE,
    OFF_LAZY_INF_CACHE, LAZY_INF_CAP, LAZY_INF_STRIDE,
    OFF_LAZY_WHNF_CACHE, LAZY_WHNF_CAP, LAZY_WHNF_STRIDE,
    OFF_LAZY_DEQ_CACHE, LAZY_DEQ_CAP, LAZY_DEQ_STRIDE,
    OFF_LAZY_SYM_PLAN_IDX, LAZY_SYM_IDX_CAP, LAZY_SYM_IDX_STRIDE,
    OFF_LAZY_SYM_PLAN_OPS, LAZY_SYM_OPS_CAP, LAZY_SYM_OPS_STRIDE,
    OFF_LAZY_BVAR_MASK, LAZY_BVAR_MASK_CAP, LAZY_BVAR_MASK_STRIDE,
    OFF_LAZY_DEFERRED_Q, LAZY_DEFER_Q_CAP, LAZY_DEFER_Q_STRIDE] at *
  omega

/-! ## 5. Accept-Only Soundness (`dualLazyCheck_sound`) -/

/-- Accept-soundness predicate for an accept-only lazy closure checker `fast`
    relative to a reference kernel checker `ref`. -/
def LazyAcceptSound (fast : Env → Decl → LazyResult) (ref : Env → Decl → Bool) : Prop :=
  ∀ (env : Env) (d : Decl), fast env d = .accept → ref env d = true

/-- Accept-only soundness of `dualLazyCheck`: whenever `fast` is accept-sound for `ref`,
    any declaration accepted by `dualLazyCheck fast ref` is accepted by `ref`. -/
theorem dualLazyCheck_sound
    (fast : Env → Decl → LazyResult) (ref : Env → Decl → Bool)
    (hsound : LazyAcceptSound fast ref) (env : Env) (d : Decl)
    (hacc : dualLazyCheck fast ref env d = true) :
    ref env d = true := by
  unfold dualLazyCheck at hacc
  cases h : fast env d with
  | accept => exact hsound env d h
  | fallback =>
    rw [h] at hacc
    exact hacc

/-- Unconditional completeness of `dualLazyCheck`: every declaration accepted by `ref`
    is accepted by `dualLazyCheck fast ref`. -/
theorem dualLazyCheck_complete
    (fast : Env → Decl → LazyResult) (ref : Env → Decl → Bool)
    (env : Env) (d : Decl) (href : ref env d = true) :
    dualLazyCheck fast ref env d = true := by
  unfold dualLazyCheck
  cases fast env d with
  | accept => rfl
  | fallback => exact href

/-- Exact equivalence of `dualLazyCheck fast ref` and `ref` whenever `fast` is accept-sound. -/
theorem dualLazyCheck_eq_ref
    (fast : Env → Decl → LazyResult) (ref : Env → Decl → Bool)
    (hsound : LazyAcceptSound fast ref) (env : Env) (d : Decl) :
    dualLazyCheck fast ref env d = ref env d := by
  cases href : ref env d with
  | true => exact dualLazyCheck_complete fast ref env d href
  | false =>
    cases hdual : dualLazyCheck fast ref env d with
    | false => rfl
    | true =>
      have ht := dualLazyCheck_sound fast ref hsound env d hdual
      rw [href] at ht
      cases ht

private theorem lazyAddDecl_ok_of_header (env : Env) (d : Decl)
    (h1 : env.contains d.name = false)
    (h2 : d.deps.contains d.name = false)
    (h3 : d.deps.all (fun (dep : Nat) => env.contains dep) = true)
    (h4 : env.decls.length < env.capacity) :
    env.addDecl d = .ok { env with decls := d :: env.decls } := by
  unfold Env.addDecl
  have hge : ¬ (env.decls.length ≥ env.capacity) := Nat.not_le.mpr h4
  have hnotmem : d.name ∉ d.deps := by simpa using h2
  simp [h1, hnotmem, h3, hge]

/-- The concrete Wave 12-C accept-only checker `lazyCheckDecl` is accept-sound
    relative to the verified reference kernel `checkDecl`. -/
theorem lazyCheckDecl_acceptSound (fuel : Nat) :
    LazyAcceptSound (lazyCheckDecl fuel) (lazyRefCheckDeclBool fuel) := by
  intro env d hacc
  cases fuel with
  | zero => cases hacc
  | succ f1 =>
    cases f1 with
    | zero => cases hacc
    | succ f =>
      simp only [lazyCheckDecl] at hacc
      cases hhdr : lazyCheckDeclHeader env d with
      | false => simp [hhdr] at hacc
      | true =>
        simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
        simp only [lazyCheckDeclHeader, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hhdr
        rcases hhdr with ⟨⟨⟨⟨⟨⟨huniq, hlpTy⟩, hcsTy⟩, hnotCont⟩, hnotSelf⟩, hallDeps⟩, hcap⟩
        have hadd := lazyAddDecl_ok_of_header env d hnotCont hnotSelf hallDeps hcap
        cases hty : d.type with
        | sort uTy =>
          rw [hty] at hlpTy hcsTy
          cases hval : d.value with
          | none =>
            simp only [lazyRefCheckDeclBool, checkDecl, huniq, hty, hval, hlpTy, hcsTy,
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
                simp only [lazyRefCheckDeclBool, checkDecl, huniq, hty, hval, hv, hlpTy, hcsTy,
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

/-- Combining `lazyCheckDecl` with `lazyRefCheckDeclBool` yields a checker identical
    to `lazyRefCheckDeclBool`. -/
theorem dualLazyCheck_lazyCheckDecl_eq_ref (fuel : Nat) (env : Env) (d : Decl) :
    dualLazyCheck (lazyCheckDecl fuel) (lazyRefCheckDeclBool fuel) env d =
      lazyRefCheckDeclBool fuel env d :=
  dualLazyCheck_eq_ref (lazyCheckDecl fuel) (lazyRefCheckDeclBool fuel)
    (lazyCheckDecl_acceptSound fuel) env d

end Titanium.Metatheory
