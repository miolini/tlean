import Titanium.Compiler.QTT
import Titanium.Compiler.Staging
import Titanium.Compiler.LinearIR
import Titanium.Compiler.LowerMLIR

namespace Titanium.Metatheory

open Titanium.Compiler
open Titanium.Codegen

/-! ## Part 1: QTT Rig Semiring Laws and Erasure Observational Equivalence -/

theorem rig_add_comm (a b : Rig) : Rig.add a b = Rig.add b a := by
  cases a <;> cases b <;> rfl

theorem rig_add_assoc (a b c : Rig) :
    Rig.add (Rig.add a b) c = Rig.add a (Rig.add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem rig_add_zero (a : Rig) : Rig.add a .zero = a := by
  cases a <;> rfl

theorem rig_zero_add (a : Rig) : Rig.add .zero a = a := by
  cases a <;> rfl

theorem rig_mul_comm (a b : Rig) : Rig.mul a b = Rig.mul b a := by
  cases a <;> cases b <;> rfl

theorem rig_mul_assoc (a b c : Rig) :
    Rig.mul (Rig.mul a b) c = Rig.mul a (Rig.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem rig_mul_one (a : Rig) : Rig.mul a .one = a := by
  cases a <;> rfl

theorem rig_one_mul (a : Rig) : Rig.mul .one a = a := by
  cases a <;> rfl

theorem rig_mul_zero (a : Rig) : Rig.mul a .zero = .zero := by
  cases a <;> rfl

theorem rig_zero_mul (a : Rig) : Rig.mul .zero a = .zero := by
  cases a <;> rfl

theorem rig_left_distrib (a b c : Rig) :
    Rig.mul a (Rig.add b c) = Rig.add (Rig.mul a b) (Rig.mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem rig_add_eq_zero {a b : Rig} (h : Rig.add a b = .zero) :
    a = .zero ∧ b = .zero := by
  cases a <;> cases b <;> simp [Rig.add] at h <;> exact ⟨rfl, rfl⟩

theorem rig_add_ne_zero_left {a b : Rig} (h : a ≠ .zero) : Rig.add a b ≠ .zero := by
  intro hz
  exact h (rig_add_eq_zero hz).1

theorem rig_add_ne_zero_right {a b : Rig} (h : b ≠ .zero) : Rig.add a b ≠ .zero := by
  intro hz
  exact h (rig_add_eq_zero hz).2

theorem rig_mul_ne_zero {a b : Rig} (ha : a ≠ .zero) (hb : b ≠ .zero) :
    Rig.mul a b ≠ .zero := by
  cases a <;> cases b <;> simp [Rig.mul] at *

theorem rig_canUse_zero_iff (u : Rig) : Rig.canUse .zero u = true ↔ u = .zero := by
  cases u <;> simp [Rig.canUse]

/-- Observational equivalence relation on `CoreVal` modulo `Zero`-graded closure slots. -/
inductive CoreValRel : CoreVal → CoreVal → Prop where
  | nat (v : Nat) : CoreValRel (.nat v) (.nat v)
  | unit : CoreValRel .unit .unit
  | clo {n : Nat} (q : Rig) (env1 env2 : List CoreVal) (body : CoreExpr (n + 1))
      (hBodyWF : wellGraded (.lam q body) = true)
      (hAgree : ∀ (i : Fin n), countVarUse (i.val + 1) body ≠ .zero →
        CoreValRel (envGetCore env1 i.val) (envGetCore env2 i.val)) :
      CoreValRel (.clo q env1 body) (.clo q env2 body)

theorem coreValRel_toNat {v1 v2 : CoreVal} (h : CoreValRel v1 v2) :
    coreValToNat v1 = coreValToNat v2 := by
  cases h <;> rfl

/-- QTT zero-grade irrelevance: `Zero`-graded environment slots do not affect
    `One`/`Omega` evaluation results of any well-graded `CoreExpr`. -/
theorem qtt_zero_irrelevance (fuel : Nat) :
    ∀ {n : Nat} (e : CoreExpr n) (env1 env2 : List CoreVal),
      wellGraded e = true →
      (∀ (i : Fin n), countVarUse i.val e ≠ .zero →
        CoreValRel (envGetCore env1 i.val) (envGetCore env2 i.val)) →
      CoreValRel (evalCore fuel env1 e) (evalCore fuel env2 e) := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _
    exact .unit
  | succ f ih =>
    intro n e env1 env2 hWF hEnv
    cases e with
    | var idx =>
      simp only [evalCore]
      apply hEnv idx
      simp [countVarUse]
    | lit v =>
      exact .nat v
    | erased =>
      exact .unit
    | binOp op lhs rhs =>
      simp only [wellGraded, Bool.and_eq_true] at hWF
      have hL : CoreValRel (evalCore f env1 lhs) (evalCore f env2 lhs) := by
        apply ih lhs env1 env2 hWF.1
        intro i hi
        exact hEnv i (rig_add_ne_zero_left hi)
      have hR : CoreValRel (evalCore f env1 rhs) (evalCore f env2 rhs) := by
        apply ih rhs env1 env2 hWF.2
        intro i hi
        exact hEnv i (rig_add_ne_zero_right hi)
      simp only [evalCore, coreValRel_toNat hL, coreValRel_toNat hR]
      exact .nat _
    | lam q body =>
      exact .clo q env1 env2 body hWF hEnv
    | app q fn arg =>
      simp only [wellGraded, Bool.and_eq_true] at hWF
      have hFn : CoreValRel (evalCore f env1 fn) (evalCore f env2 fn) := by
        apply ih fn env1 env2 hWF.1
        intro i hi
        exact hEnv i (rig_add_ne_zero_left hi)
      simp only [evalCore]
      generalize evalCore f env1 fn = fv1 at hFn ⊢
      generalize evalCore f env2 fn = fv2 at hFn ⊢
      cases hFn with
      | nat _ => exact .unit
      | unit => exact .unit
      | clo q' cloEnv1 cloEnv2 body hBodyWF hAgree =>
        by_cases hq : (q == q') = true
        · simp only [hq, ite_true]
          have hqq : q = q' := by cases q <;> cases q' <;> first | rfl | exact absurd hq (by decide)
          subst hqq
          simp only [wellGraded, Bool.and_eq_true] at hBodyWF
          apply ih body (evalCore f env1 arg :: cloEnv1) (evalCore f env2 arg :: cloEnv2) hBodyWF.2
          intro j hj
          cases j using Fin.cases with
          | zero =>
            simp only [Fin.val_zero, envGetCore]
            cases hq0 : q with
            | zero =>
              rw [hq0] at hBodyWF
              have hz := (rig_canUse_zero_iff _).mp hBodyWF.1
              exact absurd hz hj
            | one =>
              apply ih arg env1 env2 hWF.2
              intro i hi
              apply hEnv i
              simp only [countVarUse, hq0]
              exact rig_add_ne_zero_right (rig_mul_ne_zero (by decide) hi)
            | omega =>
              apply ih arg env1 env2 hWF.2
              intro i hi
              apply hEnv i
              simp only [countVarUse, hq0]
              exact rig_add_ne_zero_right (rig_mul_ne_zero (by decide) hi)
          | succ i =>
            simp only [Fin.val_succ, envGetCore]
            exact hAgree i hj
        · simp only [hq, Bool.false_eq_true, ite_false]
          exact .unit
    | letE q val body =>
      simp only [wellGraded, Bool.and_eq_true] at hWF
      simp only [evalCore]
      apply ih body (evalCore f env1 val :: env1) (evalCore f env2 val :: env2) hWF.2
      intro j hj
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, envGetCore]
        cases hq0 : q with
        | zero =>
          rw [hq0] at hWF
          have hz := (rig_canUse_zero_iff _).mp hWF.1.1
          exact absurd hz hj
        | one =>
          apply ih val env1 env2 hWF.1.2
          intro i hi
          apply hEnv i
          simp only [countVarUse, hq0]
          exact rig_add_ne_zero_left (rig_mul_ne_zero (by decide) hi)
        | omega =>
          apply ih val env1 env2 hWF.1.2
          intro i hi
          apply hEnv i
          simp only [countVarUse, hq0]
          exact rig_add_ne_zero_left (rig_mul_ne_zero (by decide) hi)
      | succ i =>
        simp only [Fin.val_succ, envGetCore]
        exact hEnv i (rig_add_ne_zero_right hj)
    | ifZero c t branch =>
      simp only [wellGraded, Bool.and_eq_true] at hWF
      have hC : CoreValRel (evalCore f env1 c) (evalCore f env2 c) := by
        apply ih c env1 env2 hWF.1.1
        intro i hi
        exact hEnv i (rig_add_ne_zero_left hi)
      simp only [evalCore, coreValRel_toNat hC]
      split
      · apply ih t env1 env2 hWF.1.2
        intro i hi
        exact hEnv i (rig_add_ne_zero_right (rig_add_ne_zero_left hi))
      · apply ih branch env1 env2 hWF.2
        intro i hi
        exact hEnv i (rig_add_ne_zero_right (rig_add_ne_zero_right hi))

/-- QTT erasure observational equivalence for `Zero`-graded `letE` bindings:
    replacing any `Zero`-graded value `val1` with `val2` (or `.erased`) preserves
    the exact `Nat` evaluation result. -/
theorem qtt_let_zero_obs_equiv (fuel : Nat) {n : Nat}
    (val1 val2 : CoreExpr n) (body : CoreExpr (n + 1)) (env : List CoreVal)
    (hBodyWF : wellGraded body = true)
    (hUnused : countVarUse 0 body = .zero)
    (hEnvSelf : ∀ (i : Fin n), countVarUse (i.val + 1) body ≠ .zero →
      CoreValRel (envGetCore env i.val) (envGetCore env i.val)) :
    coreValToNat (evalCore (fuel + 1) env (.letE .zero val1 body)) =
    coreValToNat (evalCore (fuel + 1) env (.letE .zero val2 body)) := by
  simp only [evalCore]
  apply coreValRel_toNat
  apply qtt_zero_irrelevance fuel body (evalCore fuel env val1 :: env) (evalCore fuel env val2 :: env) hBodyWF
  intro j hj
  cases j using Fin.cases with
  | zero => exact absurd hUnused hj
  | succ i => exact hEnvSelf i hj

/-- QTT erasure observational equivalence for `Zero`-graded lambda applications:
    two arguments `arg1` and `arg2` applied to `lam .zero body` produce the exact
    same `Nat` result. -/
theorem qtt_app_zero_obs_equiv (fuel : Nat) {n : Nat}
    (body : CoreExpr (n + 1)) (arg1 arg2 : CoreExpr n) (env : List CoreVal)
    (hBodyWF : wellGraded body = true)
    (hUnused : countVarUse 0 body = .zero)
    (hEnvSelf : ∀ (i : Fin n), countVarUse (i.val + 1) body ≠ .zero →
      CoreValRel (envGetCore env i.val) (envGetCore env i.val)) :
    coreValToNat (evalCore (fuel + 2) env (.app .zero (.lam .zero body) arg1)) =
    coreValToNat (evalCore (fuel + 2) env (.app .zero (.lam .zero body) arg2)) := by
  simp only [evalCore]
  apply coreValRel_toNat
  apply qtt_zero_irrelevance (fuel + 1) body (evalCore (fuel + 1) env arg1 :: env) (evalCore (fuel + 1) env arg2 :: env) hBodyWF
  intro j hj
  cases j using Fin.cases with
  | zero => exact absurd hUnused hj
  | succ i => exact hEnvSelf i hj

/-- Predicate identifying the first-order computational fragment of `CoreExpr`
    (no higher-order `lam`/`app`). -/
def isFirstOrderCore : {n : Nat} → CoreExpr n → Bool
  | _, .var _ => true
  | _, .lit _ => true
  | _, .binOp _ l r => isFirstOrderCore l && isFirstOrderCore r
  | _, .lam _ _ => false
  | _, .app _ _ _ => false
  | _, .letE _ val body => isFirstOrderCore val && isFirstOrderCore body
  | _, .ifZero c t f => isFirstOrderCore c && isFirstOrderCore t && isFirstOrderCore f
  | _, .erased => true

/-- Value correspondence between `CoreVal` and `ErasedVal` for first-order values. -/
inductive CoreErasedValRel : CoreVal → ErasedVal → Prop where
  | nat (v : Nat) : CoreErasedValRel (.nat v) (.nat v)
  | unit : CoreErasedValRel .unit .unit

theorem coreErasedValRel_toNat {v1 : CoreVal} {v2 : ErasedVal} (h : CoreErasedValRel v1 v2) :
    coreValToNat v1 = erasedValToNat v2 := by
  cases h <;> rfl

/-- QTT erasure soundness (`eraseCore`): stripping all `Zero`-graded terms preserves
    big-step evaluation semantics on well-graded first-order `CoreExpr`. -/
theorem qtt_erase_sound (fuel : Nat) :
    ∀ {n : Nat} (e : CoreExpr n) (env1 : List CoreVal) (env2 : List ErasedVal),
      wellGraded e = true →
      isFirstOrderCore e = true →
      (∀ (i : Fin n), countVarUse i.val e ≠ .zero →
        CoreErasedValRel (envGetCore env1 i.val) (envGetErased env2 i.val)) →
      CoreErasedValRel (evalCore fuel env1 e) (evalErased fuel env2 (eraseCore e)) := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _
    exact .unit
  | succ f ih =>
    intro n e env1 env2 hWF hFO hEnv
    cases e with
    | var idx =>
      simp only [eraseCore, evalCore, evalErased]
      apply hEnv idx
      simp [countVarUse]
    | lit v =>
      exact .nat v
    | erased =>
      exact .unit
    | lam _ _ =>
      simp [isFirstOrderCore] at hFO
    | app _ _ _ =>
      simp [isFirstOrderCore] at hFO
    | binOp op lhs rhs =>
      simp only [wellGraded, Bool.and_eq_true] at hWF
      simp only [isFirstOrderCore, Bool.and_eq_true] at hFO
      have hL := ih lhs env1 env2 hWF.1 hFO.1 (fun i hi => hEnv i (rig_add_ne_zero_left hi))
      have hR := ih rhs env1 env2 hWF.2 hFO.2 (fun i hi => hEnv i (rig_add_ne_zero_right hi))
      simp only [eraseCore, evalCore, evalErased, coreErasedValRel_toNat hL, coreErasedValRel_toNat hR]
      exact .nat _
    | letE q val body =>
      simp only [wellGraded, Bool.and_eq_true] at hWF
      simp only [isFirstOrderCore, Bool.and_eq_true] at hFO
      cases q with
      | zero =>
        simp only [eraseCore, evalCore, evalErased]
        apply ih body (evalCore f env1 val :: env1) (evalErased f env2 .unit :: env2) hWF.2 hFO.2
        intro j hj
        cases j using Fin.cases with
        | zero =>
          have hz := (rig_canUse_zero_iff _).mp hWF.1.1
          exact absurd hz hj
        | succ i =>
          exact hEnv i (rig_add_ne_zero_right hj)
      | one =>
        simp only [eraseCore, evalCore, evalErased]
        have hV := ih val env1 env2 hWF.1.2 hFO.1 (fun i hi =>
          hEnv i (rig_add_ne_zero_left (rig_mul_ne_zero (by decide) hi)))
        apply ih body (evalCore f env1 val :: env1) (evalErased f env2 (eraseCore val) :: env2) hWF.2 hFO.2
        intro j hj
        cases j using Fin.cases with
        | zero => exact hV
        | succ i => exact hEnv i (rig_add_ne_zero_right hj)
      | omega =>
        simp only [eraseCore, evalCore, evalErased]
        have hV := ih val env1 env2 hWF.1.2 hFO.1 (fun i hi =>
          hEnv i (rig_add_ne_zero_left (rig_mul_ne_zero (by decide) hi)))
        apply ih body (evalCore f env1 val :: env1) (evalErased f env2 (eraseCore val) :: env2) hWF.2 hFO.2
        intro j hj
        cases j using Fin.cases with
        | zero => exact hV
        | succ i => exact hEnv i (rig_add_ne_zero_right hj)
    | ifZero c t branch =>
      simp only [wellGraded, Bool.and_eq_true] at hWF
      simp only [isFirstOrderCore, Bool.and_eq_true] at hFO
      have hC := ih c env1 env2 hWF.1.1 hFO.1.1 (fun i hi => hEnv i (rig_add_ne_zero_left hi))
      simp only [eraseCore, evalCore, evalErased, coreErasedValRel_toNat hC]
      split
      · exact ih t env1 env2 hWF.1.2 hFO.1.2 (fun i hi => hEnv i (rig_add_ne_zero_right (rig_add_ne_zero_left hi)))
      · exact ih branch env1 env2 hWF.2 hFO.2 (fun i hi => hEnv i (rig_add_ne_zero_right (rig_add_ne_zero_right hi)))

/-! ## Part 2: 2LTT Staging Big-Step Semantic Preservation -/

/-- Environment agreement between the compile-time `metaEnv`, unified `fullEnv`, and
    residual runtime `objEnv`. -/
def StagedEnvAgree (metaEnv : List (Option Nat)) (fullEnv objEnv : List Nat) : Prop :=
  (∀ (idx v : Nat), metaEnvGet metaEnv idx = some v → natEnvGet fullEnv idx = v) ∧
  (∀ (idx : Nat), metaEnvGet metaEnv idx = none →
    natEnvGet fullEnv idx = natEnvGet objEnv (objIndex metaEnv idx))

theorem stagedEnvAgree_cons_meta {metaEnv : List (Option Nat)} {fullEnv objEnv : List Nat}
    (v : Nat) (h : StagedEnvAgree metaEnv fullEnv objEnv) :
    StagedEnvAgree (some v :: metaEnv) (v :: fullEnv) objEnv := by
  constructor
  · intro idx w hw
    cases idx with
    | zero =>
      simp only [metaEnvGet, Option.some.injEq] at hw
      subst hw
      rfl
    | succ k =>
      exact h.1 k w hw
  · intro idx hn
    cases idx with
    | zero => simp [metaEnvGet] at hn
    | succ k => exact h.2 k hn

theorem stagedEnvAgree_cons_obj {metaEnv : List (Option Nat)} {fullEnv objEnv : List Nat}
    (v : Nat) (h : StagedEnvAgree metaEnv fullEnv objEnv) :
    StagedEnvAgree (none :: metaEnv) (v :: fullEnv) (v :: objEnv) := by
  constructor
  · intro idx w hw
    cases idx with
    | zero => simp [metaEnvGet] at hw
    | succ k => exact h.1 k w hw
  · intro idx hn
    cases idx with
    | zero => rfl
    | succ k => exact h.2 k hn

theorem stageCheck_shape_irrel (e : StagedExpr) :
    ∀ (m1 m2 : List (Option Nat)) (st : Stage),
      (∀ (idx : Nat), (metaEnvGet m1 idx).isSome = (metaEnvGet m2 idx).isSome) →
      stageCheck m1 st e = stageCheck m2 st e := by
  induction e with
  | var idx =>
    intro m1 m2 st hShape
    have hs := hShape idx
    cases st <;> cases h1 : metaEnvGet m1 idx <;> cases h2 : metaEnvGet m2 idx <;>
      simp_all [stageCheck]
  | lit st0 _ =>
    intro _ _ st _
    cases st <;> cases st0 <;> rfl
  | binOp st0 _ _ _ ihl ihr =>
    intro m1 m2 st hShape
    cases st <;> cases st0
    · simp [stageCheck, ihl m1 m2 .metaStage hShape, ihr m1 m2 .metaStage hShape]
    · rfl
    · rfl
    · simp [stageCheck, ihl m1 m2 .objStage hShape, ihr m1 m2 .objStage hShape]
  | metaLet val body ihv ihb =>
    intro m1 m2 st hShape
    have hCons : ∀ (idx : Nat),
        (metaEnvGet (some 0 :: m1) idx).isSome = (metaEnvGet (some 0 :: m2) idx).isSome := by
      intro idx
      cases idx with
      | zero => rfl
      | succ k => exact hShape k
    simp [stageCheck, ihv m1 m2 .metaStage hShape, ihb (some 0 :: m1) (some 0 :: m2) st hCons]
  | metaIfZero c t f ihc iht ihf =>
    intro m1 m2 st hShape
    simp [stageCheck, ihc m1 m2 .metaStage hShape, iht m1 m2 st hShape, ihf m1 m2 st hShape]
  | objLet val body ihv ihb =>
    intro m1 m2 st hShape
    have hCons : ∀ (idx : Nat),
        (metaEnvGet (none :: m1) idx).isSome = (metaEnvGet (none :: m2) idx).isSome := by
      intro idx
      cases idx with
      | zero => rfl
      | succ k => exact hShape k
    cases st <;> simp [stageCheck, ihv m1 m2 .objStage hShape, ihb (none :: m1) (none :: m2) .objStage hCons]
  | objIfZero c t f ihc iht ihf =>
    intro m1 m2 st hShape
    cases st <;> simp [stageCheck, ihc m1 m2 .objStage hShape, iht m1 m2 .objStage hShape, ihf m1 m2 .objStage hShape]
  | lift inner ihi =>
    intro m1 m2 st hShape
    cases st <;> simp [stageCheck, ihi m1 m2 .metaStage hShape]

theorem stageCheck_cons_meta_val (v : Nat) (m : List (Option Nat)) (st : Stage) (e : StagedExpr) :
    stageCheck (some v :: m) st e = stageCheck (some 0 :: m) st e := by
  apply stageCheck_shape_irrel
  intro idx
  cases idx <;> rfl

/-- Compile-time `Stage.metaStage` evaluation agrees with unified big-step `evalStaged`. -/
theorem evalMeta_sound (e : StagedExpr) :
    ∀ (metaEnv : List (Option Nat)) (fullEnv objEnv : List Nat),
      StagedEnvAgree metaEnv fullEnv objEnv →
      stageCheck metaEnv .metaStage e = true →
      evalMeta metaEnv e = evalStaged fullEnv e := by
  induction e with
  | var idx =>
    intro metaEnv fullEnv objEnv hAgree hChk
    simp only [stageCheck] at hChk
    cases hm : metaEnvGet metaEnv idx with
    | none => simp [hm] at hChk
    | some v =>
      simp only [evalMeta, evalStaged, hm]
      exact (hAgree.1 idx v hm).symm
  | lit _ _ =>
    intro _ _ _ _ _
    rfl
  | binOp st op l r ihl ihr =>
    intro metaEnv fullEnv objEnv hAgree hChk
    cases st with
    | objStage => simp [stageCheck] at hChk
    | metaStage =>
      simp only [stageCheck, Bool.and_eq_true] at hChk
      simp only [evalMeta, evalStaged,
        ihl metaEnv fullEnv objEnv hAgree hChk.1,
        ihr metaEnv fullEnv objEnv hAgree hChk.2]
  | metaLet val body ihv ihb =>
    intro metaEnv fullEnv objEnv hAgree hChk
    simp only [stageCheck, Bool.and_eq_true] at hChk
    have hv := ihv metaEnv fullEnv objEnv hAgree hChk.1
    simp only [evalMeta, evalStaged, hv]
    apply ihb (some (evalStaged fullEnv val) :: metaEnv) (evalStaged fullEnv val :: fullEnv) objEnv
      (stagedEnvAgree_cons_meta _ hAgree)
    rw [stageCheck_cons_meta_val]
    exact hChk.2
  | metaIfZero c t f ihc iht ihf =>
    intro metaEnv fullEnv objEnv hAgree hChk
    simp only [stageCheck, Bool.and_eq_true] at hChk
    have hc := ihc metaEnv fullEnv objEnv hAgree hChk.1.1
    simp only [evalMeta, evalStaged, hc]
    split
    · exact iht metaEnv fullEnv objEnv hAgree hChk.1.2
    · exact ihf metaEnv fullEnv objEnv hAgree hChk.2
  | objLet _ _ _ _ =>
    intro _ _ _ _ hChk
    simp [stageCheck] at hChk
  | objIfZero _ _ _ _ _ _ =>
    intro _ _ _ _ hChk
    simp [stageCheck] at hChk
  | lift _ _ =>
    intro _ _ _ _ hChk
    simp [stageCheck] at hChk

/-- 2LTT staging big-step semantic preservation: specializing any well-staged `Stage.objStage`
    expression to closure-free `FOExpr` preserves exact big-step evaluation. -/
theorem staging_bigstep_preservation (e : StagedExpr) :
    ∀ (metaEnv : List (Option Nat)) (fullEnv objEnv : List Nat),
      StagedEnvAgree metaEnv fullEnv objEnv →
      stageCheck metaEnv .objStage e = true →
      evalFO objEnv (specializeExpr metaEnv e) = evalStaged fullEnv e := by
  induction e with
  | var idx =>
    intro metaEnv fullEnv objEnv hAgree hChk
    simp only [stageCheck] at hChk
    cases hm : metaEnvGet metaEnv idx with
    | some v => simp [hm] at hChk
    | none =>
      simp only [specializeExpr, evalFO, evalStaged, hm]
      exact (hAgree.2 idx hm).symm
  | lit _ _ =>
    intro _ _ _ _ _
    rfl
  | binOp st op l r ihl ihr =>
    intro metaEnv fullEnv objEnv hAgree hChk
    cases st with
    | metaStage => simp [stageCheck] at hChk
    | objStage =>
      simp only [stageCheck, Bool.and_eq_true] at hChk
      simp only [specializeExpr, evalFO, evalStaged,
        ihl metaEnv fullEnv objEnv hAgree hChk.1,
        ihr metaEnv fullEnv objEnv hAgree hChk.2]
  | metaLet val body _ ihb =>
    intro metaEnv fullEnv objEnv hAgree hChk
    simp only [stageCheck, Bool.and_eq_true] at hChk
    have hv := evalMeta_sound val metaEnv fullEnv objEnv hAgree hChk.1
    simp only [specializeExpr, evalStaged, hv]
    apply ihb (some (evalStaged fullEnv val) :: metaEnv) (evalStaged fullEnv val :: fullEnv) objEnv
      (stagedEnvAgree_cons_meta _ hAgree)
    rw [stageCheck_cons_meta_val]
    exact hChk.2
  | metaIfZero c t f _ iht ihf =>
    intro metaEnv fullEnv objEnv hAgree hChk
    simp only [stageCheck, Bool.and_eq_true] at hChk
    have hc := evalMeta_sound c metaEnv fullEnv objEnv hAgree hChk.1.1
    simp only [specializeExpr, evalStaged, hc]
    split
    · exact iht metaEnv fullEnv objEnv hAgree hChk.1.2
    · exact ihf metaEnv fullEnv objEnv hAgree hChk.2
  | objLet val body ihv ihb =>
    intro metaEnv fullEnv objEnv hAgree hChk
    simp only [stageCheck, Bool.and_eq_true] at hChk
    have hv := ihv metaEnv fullEnv objEnv hAgree hChk.1
    simp only [specializeExpr, evalFO, evalStaged, hv]
    exact ihb (none :: metaEnv) (evalStaged fullEnv val :: fullEnv) (evalStaged fullEnv val :: objEnv)
      (stagedEnvAgree_cons_obj _ hAgree) hChk.2
  | objIfZero c t f ihc iht ihf =>
    intro metaEnv fullEnv objEnv hAgree hChk
    simp only [stageCheck, Bool.and_eq_true] at hChk
    have hc := ihc metaEnv fullEnv objEnv hAgree hChk.1.1
    simp only [specializeExpr, evalFO, evalStaged, hc]
    split
    · exact iht metaEnv fullEnv objEnv hAgree hChk.1.2
    · exact ihf metaEnv fullEnv objEnv hAgree hChk.2
  | lift inner _ =>
    intro metaEnv fullEnv objEnv hAgree hChk
    simp only [stageCheck] at hChk
    simp only [specializeExpr, evalFO, evalStaged]
    exact evalMeta_sound inner metaEnv fullEnv objEnv hAgree hChk

/-! ## Part 3: Linear Ownership Non-Aliasing and In-Place Mutation Refinement -/

/-- Disjointness of flat arena addresses for distinct 1-graded owned buffers
    within fixed buffer stride. -/
theorem linear_ownership_non_aliasing (stride b1 b2 i1 i2 : Nat)
    (hb : b1 ≠ b2) (hi1 : i1 < stride) (hi2 : i2 < stride) :
    flatAddr stride b1 i1 ≠ flatAddr stride b2 i2 := by
  unfold flatAddr
  intro hEq
  have hpos : 0 < stride := Nat.lt_of_le_of_lt (Nat.zero_le i1) hi1
  have h1 : (b1 * stride + i1) / stride = b1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi1, Nat.add_zero]
  have h2 : (b2 * stride + i2) / stride = b2 := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi2, Nat.add_zero]
  exact hb (by rw [← h1, ← h2, hEq])

/-- Writing to an owned buffer `b1` never alters reads from a distinct owned buffer `b2`. -/
theorem linear_write_disjoint_buf (stride b1 b2 i1 i2 v : Nat)
    (heap : List (Nat × Nat)) (hb : b1 ≠ b2) (hi1 : i1 < stride) (hi2 : i2 < stride) :
    slotGet (slotSet heap (flatAddr stride b1 i1) v) (flatAddr stride b2 i2) =
    slotGet heap (flatAddr stride b2 i2) := by
  have hne := linear_ownership_non_aliasing stride b1 b2 i1 i2 hb hi1 hi2
  simp [slotGet, slotSet, beq_iff_eq, hne]

/-- Refinement invariant relating a flat in-place mutable heap to a functional multi-buffer arena. -/
def HeapRefinesArena (stride : Nat) (heap : List (Nat × Nat))
    (arena : List (Nat × List (Nat × Nat))) : Prop :=
  ∀ (buf idx : Nat), idx < stride →
    slotGet heap (flatAddr stride buf idx) = slotGet (funcBufGet arena buf) idx

/-- Bounds predicate ensuring every `bufRead`/`bufWrite` executed by `ops` stays within `stride`. -/
inductive LinearOpsInBounds (stride : Nat) :
    List LinearOp → List (Nat × Nat) → List (Nat × List (Nat × Nat)) → Prop where
  | nil (regs : List (Nat × Nat)) (arena : List (Nat × List (Nat × Nat))) :
      LinearOpsInBounds stride [] regs arena
  | constVal (dst v : Nat) (rest : List LinearOp) (regs : List (Nat × Nat))
      (arena : List (Nat × List (Nat × Nat)))
      (hRest : LinearOpsInBounds stride rest (linRegSet regs dst v) arena) :
      LinearOpsInBounds stride (.constVal dst v :: rest) regs arena
  | binOp (dst : Nat) (bop : CoreBinOp) (l r : Nat) (rest : List LinearOp)
      (regs : List (Nat × Nat)) (arena : List (Nat × List (Nat × Nat)))
      (hRest : LinearOpsInBounds stride rest
        (linRegSet regs dst (evalCoreBinOp bop (linRegGet regs l) (linRegGet regs r))) arena) :
      LinearOpsInBounds stride (.binOp dst bop l r :: rest) regs arena
  | bufRead (dst buf idxReg : Nat) (rest : List LinearOp)
      (regs : List (Nat × Nat)) (arena : List (Nat × List (Nat × Nat)))
      (hIdx : linRegGet regs idxReg < stride)
      (hRest : LinearOpsInBounds stride rest
        (linRegSet regs dst (slotGet (funcBufGet arena buf) (linRegGet regs idxReg))) arena) :
      LinearOpsInBounds stride (.bufRead dst buf idxReg :: rest) regs arena
  | bufWrite (buf idxReg valReg : Nat) (rest : List LinearOp)
      (regs : List (Nat × Nat)) (arena : List (Nat × List (Nat × Nat)))
      (hIdx : linRegGet regs idxReg < stride)
      (hRest : LinearOpsInBounds stride rest regs
        (funcBufSet arena buf (slotSet (funcBufGet arena buf) (linRegGet regs idxReg) (linRegGet regs valReg)))) :
      LinearOpsInBounds stride (.bufWrite buf idxReg valReg :: rest) regs arena
  | selectVal (dst c t f : Nat) (rest : List LinearOp)
      (regs : List (Nat × Nat)) (arena : List (Nat × List (Nat × Nat)))
      (hRest : LinearOpsInBounds stride rest
        (linRegSet regs dst (if linRegGet regs c != 0 then linRegGet regs t else linRegGet regs f)) arena) :
      LinearOpsInBounds stride (.selectVal dst c t f :: rest) regs arena

theorem heapRefinesArena_write (stride buf idx v : Nat)
    (heap : List (Nat × Nat)) (arena : List (Nat × List (Nat × Nat)))
    (hRef : HeapRefinesArena stride heap arena) (hIdx : idx < stride) :
    HeapRefinesArena stride
      (slotSet heap (flatAddr stride buf idx) v)
      (funcBufSet arena buf (slotSet (funcBufGet arena buf) idx v)) := by
  intro b' i' hi'
  by_cases hb : buf = b'
  · subst hb
    simp only [funcBufGet, funcBufSet, beq_self_eq_true, ite_true]
    by_cases hi : idx = i'
    · subst hi
      simp [slotGet, slotSet]
    · have hAddrNe : flatAddr stride buf idx ≠ flatAddr stride buf i' := by
        unfold flatAddr
        omega
      simp only [slotGet, slotSet, beq_iff_eq, hAddrNe, hi, ite_false]
      exact hRef buf i' hi'
  · have hAddrNe := linear_ownership_non_aliasing stride buf b' idx i' hb hIdx hi'
    simp only [funcBufGet, funcBufSet, slotGet, slotSet, beq_iff_eq, hb, hAddrNe, ite_false]
    exact hRef b' i' hi'

/-- In-place mutation refinement theorem: for any in-bounds `LinearOp` sequence,
    flat-heap in-place execution computes the exact same registers and refines the
    functional multi-buffer state transition on all `(buf, idx)` with `idx < stride`. -/
theorem linear_in_place_refines_functional (stride : Nat)
    (ops : List LinearOp) (regs : List (Nat × Nat))
    (heap : List (Nat × Nat)) (arena : List (Nat × List (Nat × Nat)))
    (hRef : HeapRefinesArena stride heap arena)
    (hBounds : LinearOpsInBounds stride ops regs arena) :
    (evalLinearInPlace stride ops regs heap).1 = (evalLinearFunctional ops regs arena).1 ∧
    HeapRefinesArena stride
      (evalLinearInPlace stride ops regs heap).2
      (evalLinearFunctional ops regs arena).2 := by
  induction hBounds generalizing heap with
  | nil _ _ =>
    exact ⟨rfl, hRef⟩
  | constVal dst v rest regs arena _ ih =>
    exact ih heap hRef
  | binOp dst bop l r rest regs arena _ ih =>
    exact ih heap hRef
  | bufRead dst buf idxReg rest regs arena hIdx _ ih =>
    simp only [evalLinearInPlace, evalLinearFunctional]
    rw [hRef buf (linRegGet regs idxReg) hIdx]
    exact ih heap hRef
  | bufWrite buf idxReg valReg rest regs arena hIdx _ ih =>
    simp only [evalLinearInPlace, evalLinearFunctional]
    exact ih (slotSet heap (flatAddr stride buf (linRegGet regs idxReg)) (linRegGet regs valReg))
      (heapRefinesArena_write stride buf (linRegGet regs idxReg) (linRegGet regs valReg) heap arena hRef hIdx)
  | selectVal dst c t f rest regs arena _ ih =>
    exact ih heap hRef

/-! ## Part 4: LinearIR -> TypedSSA and TypedSSA -> MLIR Semantic Preservation -/

theorem evalSSAVal_succ {ctx : SSACtx} {t u : SSAType} (v : Nat) (env : List Nat) (x : SSAVal ctx t) :
    evalSSAVal (v :: env) (SSAVal.succ (u := u) x) = evalSSAVal env x := rfl

theorem lookupRegVal_weaken {ctx : SSACtx} {u : SSAType}
    (v : Nat) (env : List Nat) (zeroVal : SSAVal ctx .i64)
    (m : List (Nat × SSAVal ctx .i64)) (r : Nat) :
    evalSSAVal (v :: env) (lookupRegVal (SSAVal.succ (u := u) zeroVal) (weakenRegMap (u := u) m) r) =
    evalSSAVal env (lookupRegVal zeroVal m r) := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [weakenRegMap, List.map_cons, lookupRegVal]
    split
    · rfl
    · exact ih

/-- LinearIR-to-TypedSSA lowering soundness: `lowerLinearOps` computes the exact same
    return value and final flat heap as `evalLinearInPlace`. -/
theorem lowerLinearOps_sound (stride : Nat) (ops : List LinearOp) (retReg : Nat) :
    ∀ {ctx : SSACtx} (env : List Nat) (basePtr : SSAVal ctx .ptr) (zeroVal : SSAVal ctx .i64)
      (regMap : List (Nat × SSAVal ctx .i64)) (regs : List (Nat × Nat)) (heap : List (Nat × Nat)),
      evalSSAVal env basePtr = 0 →
      evalSSAVal env zeroVal = 0 →
      (∀ (r : Nat), evalSSAVal env (lookupRegVal zeroVal regMap r) = linRegGet regs r) →
      evalSSABlock env heap (lowerLinearOps stride basePtr zeroVal regMap ops retReg) =
      (linRegGet (evalLinearInPlace stride ops regs heap).1 retReg,
       (evalLinearInPlace stride ops regs heap).2) := by
  induction ops with
  | nil =>
    intro _ env basePtr zeroVal regMap regs heap _ _ hMap
    simp only [lowerLinearOps, evalSSABlock, evalLinearInPlace, hMap]
  | cons op rest ih =>
    intro _ env basePtr zeroVal regMap regs heap hBase hZero hMap
    cases op with
    | constVal dst v =>
      simp only [lowerLinearOps, evalSSABlock, evalSSAInstr, evalLinearInPlace]
      apply ih (v :: env) (.succ basePtr) (.succ zeroVal) ((dst, .zero) :: weakenRegMap regMap)
        (linRegSet regs dst v) heap hBase hZero
      intro r
      simp only [lookupRegVal, linRegSet, linRegGet]
      split
      · rfl
      · rw [lookupRegVal_weaken, hMap]
    | binOp dst bop l r =>
      cases bop with
      | add =>
        simp only [lowerLinearOps, evalSSABlock, evalSSAInstr, evalLinearInPlace, evalCoreBinOp, hMap]
        apply ih _ (.succ basePtr) (.succ zeroVal) ((dst, .zero) :: weakenRegMap regMap) _ heap hBase hZero
        intro reg
        simp only [lookupRegVal, linRegSet, linRegGet]
        split
        · rfl
        · rw [lookupRegVal_weaken, hMap]
      | sub =>
        simp only [lowerLinearOps, evalSSABlock, evalSSAInstr, evalLinearInPlace, evalCoreBinOp, hMap]
        apply ih _ (.succ basePtr) (.succ zeroVal) ((dst, .zero) :: weakenRegMap regMap) _ heap hBase hZero
        intro reg
        simp only [lookupRegVal, linRegSet, linRegGet]
        split
        · rfl
        · rw [lookupRegVal_weaken, hMap]
      | mul =>
        simp only [lowerLinearOps, evalSSABlock, evalSSAInstr, evalLinearInPlace, evalCoreBinOp, hMap]
        apply ih _ (.succ basePtr) (.succ zeroVal) ((dst, .zero) :: weakenRegMap regMap) _ heap hBase hZero
        intro reg
        simp only [lookupRegVal, linRegSet, linRegGet]
        split
        · rfl
        · rw [lookupRegVal_weaken, hMap]
      | eq =>
        simp only [lowerLinearOps, evalSSABlock, evalSSAInstr, evalLinearInPlace, evalCoreBinOp,
          evalSSAVal_succ, hMap, hZero]
        have hSel :
            (if (if (linRegGet regs l == linRegGet regs r) = true then 1 else 0) != 0 then 1 else 0) =
            (if (linRegGet regs l == linRegGet regs r) = true then 1 else 0) := by
          split <;> rfl
        simp only [evalSSAVal, SSAVal.toIndex, natEnvGet]
        apply ih _ (.succ (.succ (.succ basePtr))) (.succ (.succ (.succ zeroVal)))
          ((dst, .zero) :: weakenRegMap (weakenRegMap (weakenRegMap regMap))) _ heap hBase hZero
        intro reg
        simp only [lookupRegVal, linRegSet, linRegGet]
        by_cases hReg : (dst == reg) = true
        · simp only [hReg, ite_true]; exact hSel
        · simp only [hReg, Bool.false_eq_true, ite_false]
          rw [lookupRegVal_weaken, lookupRegVal_weaken, lookupRegVal_weaken, hMap]
      | lt =>
        simp only [lowerLinearOps, evalSSABlock, evalSSAInstr, evalLinearInPlace, evalCoreBinOp,
          evalSSAVal_succ, hMap, hZero]
        have hSel :
            (if (if linRegGet regs l < linRegGet regs r then 1 else 0) != 0 then 1 else 0) =
            (if linRegGet regs l < linRegGet regs r then 1 else 0) := by
          split <;> rfl
        simp only [evalSSAVal, SSAVal.toIndex, natEnvGet]
        apply ih _ (.succ (.succ (.succ basePtr))) (.succ (.succ (.succ zeroVal)))
          ((dst, .zero) :: weakenRegMap (weakenRegMap (weakenRegMap regMap))) _ heap hBase hZero
        intro reg
        simp only [lookupRegVal, linRegSet, linRegGet]
        by_cases hReg : (dst == reg) = true
        · simp only [hReg, ite_true]; exact hSel
        · simp only [hReg, Bool.false_eq_true, ite_false]
          rw [lookupRegVal_weaken, lookupRegVal_weaken, lookupRegVal_weaken, hMap]
    | bufRead dst buf idxReg =>
      simp only [lowerLinearOps, evalSSABlock, evalSSAInstr, evalLinearInPlace, flatAddr,
        evalSSAVal_succ, hMap, hBase, Nat.zero_add]
      simp only [evalSSAVal, SSAVal.toIndex, natEnvGet]
      apply ih _ (.succ (.succ (.succ (.succ basePtr)))) (.succ (.succ (.succ (.succ zeroVal))))
        ((dst, .zero) :: weakenRegMap (weakenRegMap (weakenRegMap (weakenRegMap regMap)))) _ heap hBase hZero
      intro reg
      simp only [lookupRegVal, linRegSet, linRegGet]
      split
      · rfl
      · rw [lookupRegVal_weaken, lookupRegVal_weaken, lookupRegVal_weaken, lookupRegVal_weaken, hMap]
    | bufWrite buf idxReg valReg =>
      simp only [lowerLinearOps, evalSSABlock, evalSSAInstr, evalLinearInPlace, flatAddr,
        evalSSAVal_succ, hMap, hBase, Nat.zero_add]
      simp only [evalSSAVal, SSAVal.toIndex, natEnvGet]
      apply ih _ (.succ (.succ (.succ basePtr))) (.succ (.succ (.succ zeroVal)))
        (weakenRegMap (weakenRegMap (weakenRegMap regMap))) regs _ hBase hZero
      intro reg
      rw [lookupRegVal_weaken, lookupRegVal_weaken, lookupRegVal_weaken, hMap]
    | selectVal dst condReg tReg fReg =>
      simp only [lowerLinearOps, evalSSABlock, evalSSAInstr, evalLinearInPlace,
        evalSSAVal_succ, hMap, hZero]
      have hSel :
          (if (if (linRegGet regs condReg == 0) = true then 1 else 0) != 0
           then linRegGet regs fReg else linRegGet regs tReg) =
          (if linRegGet regs condReg != 0 then linRegGet regs tReg else linRegGet regs fReg) := by
        cases h : linRegGet regs condReg <;> rfl
      simp only [evalSSAVal, SSAVal.toIndex, natEnvGet]
      apply ih _ (.succ (.succ basePtr)) (.succ (.succ zeroVal))
        ((dst, .zero) :: weakenRegMap (weakenRegMap regMap)) _ heap hBase hZero
      intro reg
      simp only [lookupRegVal, linRegSet, linRegGet]
      by_cases hReg : (dst == reg) = true
      · simp only [hReg, ite_true]; exact hSel
      · simp only [hReg, Bool.false_eq_true, ite_false]
        rw [lookupRegVal_weaken, lookupRegVal_weaken, hMap]

/-- End-to-end LinearIR -> TypedSSA refinement of functional arena transitions. -/
theorem lowerLinearToSSA_refines_functional (p : LinearProg)
    (heap : List (Nat × Nat)) (arena : List (Nat × List (Nat × Nat)))
    (hRef : HeapRefinesArena p.bufStride heap arena)
    (hBounds : LinearOpsInBounds p.bufStride p.ops [] arena) :
    (evalSSAFunc (lowerLinearToSSA p) [0] heap).1 =
      linRegGet (evalLinearFunctional p.ops [] arena).1 p.retReg ∧
    HeapRefinesArena p.bufStride
      (evalSSAFunc (lowerLinearToSSA p) [0] heap).2
      (evalLinearFunctional p.ops [] arena).2 := by
  have hLin := linear_in_place_refines_functional p.bufStride p.ops [] heap arena hRef hBounds
  have hSSA : evalSSAFunc (lowerLinearToSSA p) [0] heap =
      (linRegGet (evalLinearInPlace p.bufStride p.ops [] heap).1 p.retReg,
       (evalLinearInPlace p.bufStride p.ops [] heap).2) := by
    simp only [evalSSAFunc, lowerLinearToSSA, evalSSABlock, evalSSAInstr]
    exact lowerLinearOps_sound p.bufStride p.ops p.retReg [0, 0] (.succ .zero) .zero [] [] heap
      rfl rfl (fun _ => rfl)
  rw [hSSA]
  exact ⟨by rw [hLin.1], hLin.2⟩

/-- Predicate identifying pure (memory-free) `TypedSSA` instructions and blocks
    for direct verification against `MLIR.evalOps` and `MLIR.evalFunc`. -/
def isPureSSAInstr {ctx : SSACtx} {t : SSAType} : SSAInstr ctx t → Bool
  | .loadI64 _ => false
  | _ => true

def isPureSSABlock {ctx : SSACtx} {r : SSAType} : SSABlock ctx r → Bool
  | .ret _ => true
  | .letInstr instr next => isPureSSAInstr instr && isPureSSABlock next
  | .storeAndCont _ _ _ => false

theorem ssaVal_toIndex_lt {ctx : SSACtx} {t : SSAType} (v : SSAVal ctx t) :
    v.toIndex < ctx.length := by
  induction v with
  | zero => simp [SSAVal.toIndex]
  | succ _ ih => simp [SSAVal.toIndex]; omega

theorem ssaValToReg_succ (numParams ctxLen : Nat) {ctx : SSACtx} {t u : SSAType}
    (v : SSAVal ctx t) :
    ssaValToReg numParams (ctxLen + 1) (SSAVal.succ (u := u) v) =
    ssaValToReg numParams ctxLen v := by
  unfold ssaValToReg
  have hEq : ctxLen + 1 - 1 - (v.toIndex + 1) = ctxLen - 1 - v.toIndex := by omega
  simp only [SSAVal.toIndex, hEq]

theorem ssaValToReg_zero (numParams ctxLen : Nat) (hge : numParams ≤ ctxLen)
    {ctx : SSACtx} {t : SSAType} :
    ssaValToReg numParams (ctxLen + 1) (SSAVal.zero : SSAVal (t :: ctx) t) =
    Reg.tmp (ctxLen - numParams) := by
  unfold ssaValToReg
  have hNotLt : ¬ (ctxLen + 1 - 1 - 0 < numParams) := by omega
  have hSub : ctxLen + 1 - 1 - 0 - numParams = ctxLen - numParams := by omega
  simp only [SSAVal.toIndex, hNotLt, ite_false, hSub]

theorem ssaValToReg_ne_fresh (numParams ctxLen : Nat) (hge : numParams ≤ ctxLen)
    {ctx : SSACtx} {t : SSAType} (v : SSAVal ctx t) (hLen : ctxLen = ctx.length) :
    ssaValToReg numParams ctxLen v ≠ Reg.tmp (ctxLen - numParams) := by
  have hLt : v.toIndex < ctxLen := by rw [hLen]; exact ssaVal_toIndex_lt v
  unfold ssaValToReg
  dsimp only
  split
  · intro h
    cases h
  · intro h
    injection h with hEq
    omega

/-- Agreement between `TypedSSA` `Nat` environment and MLIR `Reg` environment. -/
def SSARegEnvAgree (numParams : Nat) (ctx : SSACtx)
    (env : List Nat) (regs : List (Reg × Nat)) : Prop :=
  ∀ {t : SSAType} (v : SSAVal ctx t),
    regGet regs (ssaValToReg numParams ctx.length v) = evalSSAVal env v

theorem regGet_regSet_self (regs : List (Reg × Nat)) (r : Reg) (v : Nat) :
    regGet (regSet regs r v) r = v := by
  simp [regGet, regSet]

theorem regGet_regSet_ne (regs : List (Reg × Nat)) (r1 r2 : Reg) (v : Nat) (hne : r1 ≠ r2) :
    regGet (regSet regs r1 v) r2 = regGet regs r2 := by
  simp [regGet, regSet, hne]

/-- `TypedSSA -> MLIR` semantic preservation against `MLIR.evalOpsWith`. -/
theorem lowerSSABlock_evalOpsWith_sound (numParams : Nat)
    (evalCall : String → List Nat → Nat)
    {ctx : SSACtx} {r : SSAType} (blk : SSABlock ctx r) :
    ∀ (env : List Nat) (regs : List (Reg × Nat)),
      numParams ≤ ctx.length →
      isPureSSABlock blk = true →
      SSARegEnvAgree numParams ctx env regs →
      regGet (evalOpsWith evalCall (lowerSSABlock numParams ctx.length blk).1 regs)
        (lowerSSABlock numParams ctx.length blk).2 =
      (evalSSABlock env [] blk).1 := by
  induction blk with
  | ret v =>
    intro env regs _ _ hAgree
    simp only [lowerSSABlock, evalOpsWith, evalSSABlock]
    exact hAgree v
  | storeAndCont _ _ _ _ =>
    intro _ _ _ hPure _
    simp [isPureSSABlock] at hPure
  | @letInstr ctx' _ _ instr next ih =>
    intro env regs hGe hPure hAgree
    simp only [isPureSSABlock, Bool.and_eq_true] at hPure
    simp only [lowerSSABlock, evalOpsWith, evalSSABlock]
    have hStep :
        regGet (evalOpsWith evalCall
          (lowerSSABlock numParams (ctx'.length + 1) next).1
          (regSet regs (Reg.tmp (ctx'.length - numParams)) (evalSSAInstr env [] instr)))
          (lowerSSABlock numParams (ctx'.length + 1) next).2 =
        (evalSSABlock (evalSSAInstr env [] instr :: env) [] next).1 := by
      have hCall := ih (evalSSAInstr env [] instr :: env)
        (regSet regs (Reg.tmp (ctx'.length - numParams)) (evalSSAInstr env [] instr))
        (by simp; omega) hPure.2
      simp only [List.length_cons] at hCall
      apply hCall
      intro _ w
      cases w with
      | zero =>
        simp only [List.length_cons]
        rw [ssaValToReg_zero numParams ctx'.length hGe, regGet_regSet_self]
        rfl
      | succ v =>
        simp only [List.length_cons]
        rw [ssaValToReg_succ numParams ctx'.length v]
        have hne : Reg.tmp (ctx'.length - numParams) ≠ ssaValToReg numParams ctx'.length v :=
          Ne.symm (ssaValToReg_ne_fresh numParams ctx'.length hGe v rfl)
        rw [regGet_regSet_ne _ _ _ _ hne]
        exact hAgree v
    cases instr with
    | constI64 v =>
      simpa [lowerSSAInstr, evalSSAInstr] using hStep
    | addI64 l r =>
      simpa [lowerSSAInstr, evalSSAInstr, hAgree l, hAgree r] using hStep
    | subI64 l r =>
      simpa [lowerSSAInstr, evalSSAInstr, hAgree l, hAgree r] using hStep
    | mulI64 l r =>
      simpa [lowerSSAInstr, evalSSAInstr, hAgree l, hAgree r] using hStep
    | cmpEqI64 l r =>
      simpa [lowerSSAInstr, evalSSAInstr, evalPred, hAgree l, hAgree r] using hStep
    | cmpLtI64 l r =>
      simpa [lowerSSAInstr, evalSSAInstr, evalPred, hAgree l, hAgree r] using hStep
    | selectI64 c tVal fVal =>
      simpa [lowerSSAInstr, evalSSAInstr, hAgree c, hAgree tVal, hAgree fVal] using hStep
    | gepI64 base idx =>
      simpa [lowerSSAInstr, evalSSAInstr, hAgree base, hAgree idx] using hStep
    | loadI64 _ =>
      simp [isPureSSAInstr] at hPure

/-- `TypedSSA -> MLIR` semantic preservation against `MLIR.evalOps`. -/
theorem lowerSSABlock_evalOps_sound (numParams callFuel : Nat) (fnEnv : List (String × MLIRFunc))
    {ctx : SSACtx} {r : SSAType} (blk : SSABlock ctx r)
    (env : List Nat) (regs : List (Reg × Nat))
    (hGe : numParams ≤ ctx.length)
    (hPure : isPureSSABlock blk = true)
    (hAgree : SSARegEnvAgree numParams ctx env regs) :
    regGet (evalOps callFuel fnEnv (lowerSSABlock numParams ctx.length blk).1 regs)
      (lowerSSABlock numParams ctx.length blk).2 =
    (evalSSABlock env [] blk).1 :=
  lowerSSABlock_evalOpsWith_sound numParams _ blk env regs hGe hPure hAgree

private theorem regGet_append_right (xs ys : List (Reg × Nat)) (r : Reg)
    (hMiss : ∀ p ∈ xs, p.1 ≠ r) :
    regGet (xs ++ ys) r = regGet ys r := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hne : k ≠ r := hMiss (k, v) (List.Mem.head _)
    simp only [List.cons_append, regGet, hne, ite_false]
    exact ih (fun p hp => hMiss p (List.Mem.tail _ hp))

private theorem mem_fst_of_mem_zip {α β : Type} {xs : List α} {ys : List β} {p : α × β}
    (hp : p ∈ xs.zip ys) : p.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => cases hp
  | cons x xs' ih =>
    cases ys with
    | nil => cases hp
    | cons y ys' =>
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih htl)

private theorem regGet_zip_reverse_params (numParams : Nat) :
    ∀ (idx : Nat) (tys : SSACtx) (args : List Nat),
      idx + tys.length = numParams →
      args.length = tys.length →
      ∀ (k : Nat), k < tys.length →
        regGet (((lowerSSAParamsGo numParams idx tys).map Prod.fst).zip args).reverse
          (Reg.param (numParams - 1 - (idx + k))) = natEnvGet args k := by
  intro idx tys
  induction tys generalizing idx with
  | nil =>
    intro _ _ _ k hk
    cases hk
  | cons _ rest ih =>
    intro args hSum hLen k hk
    cases args with
    | nil => simp at hLen
    | cons a as =>
      simp only [lowerSSAParamsGo, List.map_cons, List.zip_cons_cons, List.reverse_cons]
      cases k with
      | zero =>
        have hMiss : ∀ p ∈ (((lowerSSAParamsGo numParams (idx + 1) rest).map Prod.fst).zip as).reverse,
            p.1 ≠ Reg.param (numParams - 1 - (idx + 0)) := by
          intro p hp
          rw [List.mem_reverse] at hp
          have hMemFst : p.1 ∈ (lowerSSAParamsGo numParams (idx + 1) rest).map Prod.fst :=
            mem_fst_of_mem_zip hp
          have hBound : ∀ (j : Nat) (ts : SSACtx) (r : Reg),
              r ∈ (lowerSSAParamsGo numParams j ts).map Prod.fst →
              ∃ m, j ≤ m ∧ m < j + ts.length ∧ r = Reg.param (numParams - 1 - m) := by
            intro j ts
            induction ts generalizing j with
            | nil => intro _ hr; cases hr
            | cons _ ts' ihts =>
              intro r hr
              simp only [lowerSSAParamsGo, List.map_cons, List.mem_cons] at hr
              rcases hr with rfl | hr'
              · exact ⟨j, Nat.le_refl j, by simp, rfl⟩
              · rcases ihts (j + 1) r hr' with ⟨m, hm1, hm2, rfl⟩
                exact ⟨m, by omega, by simp; omega, rfl⟩
          rcases hBound (idx + 1) rest p.1 hMemFst with ⟨m, hm1, hm2, hEq⟩
          rw [hEq]
          intro hParam
          injection hParam with hNat
          simp only [List.length_cons] at hSum
          omega
        rw [regGet_append_right _ _ _ hMiss]
        simp [regGet, natEnvGet]
      | succ k' =>
        simp only [List.length_cons] at hSum hLen hk
        have hRec := ih (idx + 1) as (by omega) (by omega) k' (by omega)
        have hIdxEq : idx + (k' + 1) = idx + 1 + k' := by omega
        rw [hIdxEq]
        have hInLeft :
            regGet ((((lowerSSAParamsGo numParams (idx + 1) rest).map Prod.fst).zip as).reverse ++
              [(Reg.param (numParams - 1 - idx), a)])
              (Reg.param (numParams - 1 - (idx + 1 + k'))) =
            regGet (((lowerSSAParamsGo numParams (idx + 1) rest).map Prod.fst).zip as).reverse
              (Reg.param (numParams - 1 - (idx + 1 + k'))) := by
          have hFound : ∀ (xs : List (Reg × Nat)) (r : Reg) (tail : List (Reg × Nat)),
              (∃ v, (r, v) ∈ xs) → regGet (xs ++ tail) r = regGet xs r := by
            intro xs r tail hEx
            induction xs with
            | nil =>
              rcases hEx with ⟨_, hMem⟩
              cases hMem
            | cons hd tl ihxs =>
              rcases hd with ⟨rk, rv⟩
              by_cases hEq : rk = r
              · subst hEq
                simp [regGet]
              · simp only [List.cons_append, regGet, hEq, ite_false]
                apply ihxs
                rcases hEx with ⟨v, hMem⟩
                simp only [List.mem_cons] at hMem
                rcases hMem with hHead | hTail
                · injection hHead with hK _
                  exact absurd hK.symm hEq
                · exact ⟨v, hTail⟩
          apply hFound
          have hMemZip : ∀ (j : Nat) (ts : SSACtx) (ys : List Nat) (m : Nat),
              ys.length = ts.length → m < ts.length →
              (Reg.param (numParams - 1 - (j + m)), natEnvGet ys m) ∈
                ((lowerSSAParamsGo numParams j ts).map Prod.fst).zip ys := by
            intro j ts
            induction ts generalizing j with
            | nil => intro _ _ _ hm; cases hm
            | cons _ ts' ihts =>
              intro ys m hyl hm
              cases ys with
              | nil => simp at hyl
              | cons y ys' =>
                simp only [lowerSSAParamsGo, List.map_cons, List.zip_cons_cons]
                cases m with
                | zero => exact List.Mem.head _
                | succ m' =>
                  simp only [List.length_cons] at hyl hm
                  have hSub := ihts (j + 1) ys' m' (by omega) (by omega)
                  have hAdd : j + (m' + 1) = j + 1 + m' := by omega
                  rw [hAdd]
                  exact List.Mem.tail _ hSub
          exact ⟨natEnvGet as k', List.mem_reverse.mpr (hMemZip (idx + 1) rest as k' (by omega) (by omega))⟩
        rw [hInLeft, hRec]
        rfl

/-- Full function-level `TypedSSA -> MLIR` semantic preservation against `MLIR.evalFunc`. -/
theorem lowerSSAFunc_evalFunc_sound (fnEnv : List (String × MLIRFunc))
    (f : SSAFunc) (args : List Nat)
    (hPure : isPureSSABlock f.body = true)
    (hArgs : args.length = f.params.length) :
    evalFunc fnEnv (lowerSSAFunc f) args = (evalSSAFunc f args []).1 := by
  unfold evalFunc evalFuncFuel
  simp only [lowerSSAFunc, evalSSAFunc]
  have hAgree : SSARegEnvAgree f.params.length f.params args
      (((lowerSSAParamsGo f.params.length 0 f.params).map Prod.fst).zip args).reverse := by
    intro _ v
    have hLt : v.toIndex < f.params.length := ssaVal_toIndex_lt v
    have hSlotLt : f.params.length - 1 - v.toIndex < f.params.length := by omega
    unfold ssaValToReg
    simp only [hSlotLt, ite_true]
    have hGet := regGet_zip_reverse_params f.params.length 0 f.params args
      (by omega) hArgs v.toIndex hLt
    simpa [Nat.zero_add, evalSSAVal] using hGet
  exact lowerSSABlock_evalOpsWith_sound f.params.length _ f.body args
    (((lowerSSAParamsGo f.params.length 0 f.params).map Prod.fst).zip args).reverse
    (Nat.le_refl _) hPure hAgree

/-- Structural preservation for `lowerLinearToMLIR`: lowered functions use only flat
    typed `MLIROp`s (`stmts = []`), single `.ptr` arena parameter, and `.i64` return type. -/
theorem lowerLinearToMLIR_wellTyped (p : LinearProg) :
    (lowerLinearToMLIR p).name = p.name ∧
    (lowerLinearToMLIR p).params = [(Reg.param 0, .ptr)] ∧
    (lowerLinearToMLIR p).retTy = .i64 ∧
    (lowerLinearToMLIR p).stmts = [] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end Titanium.Metatheory
