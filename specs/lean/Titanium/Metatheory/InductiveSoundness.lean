import Titanium.Kernel.Inductive
import Titanium.Metatheory.LevelSoundness
import Titanium.Kernel.TypeCheck

namespace Titanium.Metatheory

open Titanium.Kernel

theorem retryOnlyField (mode : Nat) (direct changed : Bool) :
    fieldRetry mode direct changed = true ↔ mode = 2 ∧ direct = false ∧ changed = true := by
  simp [fieldRetry, and_assoc]

theorem retryStillPositive (name mode : Nat) (changed : Bool) (e : Expr)
    (ok : positiveAfterHead name mode false changed e = true) :
    mode = 2 ∧ changed = true ∧ isStrictlyPositiveArg name e = true := by
  simpa [positiveAfterHead, fieldRetry, and_assoc] using ok

theorem rejectHiddenNegativeDomain (name : Nat) (levels : List Level) (body : Expr) :
    positiveAfterHead name 2 false true (.forallE (.const name levels) body) = false := by
  simp [positiveAfterHead, isStrictlyPositiveArg, occursConst]

/-- Strict positivity accepts `Nat.succ : Nat -> Nat`. -/
theorem isStrictlyPositive_accepts_nat_succ :
    isStrictlyPositive 1 (.forallE (.const 1 []) (.const 1 [])) = true :=
  rfl

/-- Strict positivity rejects negative occurrence `(Bad -> Prop) -> Bad`. -/
theorem isStrictlyPositive_rejects_negative :
    isStrictlyPositive 1 (.forallE (.forallE (.const 1 []) (.sort .zero)) (.const 1 [])) = false :=
  rfl

/-- `Type` inductives always allow elimination into any universe `u`. -/
theorem allowLargeElim_type_ind (ctors : List CtorInfo) (u : Level) :
    allowLargeElim false ctors u = true :=
  rfl

/-- `False` (0-constructor `Prop` inductive) eliminates into any universe `u`. -/
theorem allowLargeElim_false_prop (u : Level) :
    allowLargeElim true [] u = true := by
  simp [allowLargeElim]

/-- Any `Prop` inductive can eliminate into `Prop` (`Level.zero`). -/
theorem allowLargeElim_into_prop (ctors : List CtorInfo) :
    allowLargeElim true ctors .zero = true :=
  rfl

/-- Multi-constructor `Prop` inductives (e.g. `Or`) cannot eliminate into `Type u`. -/
theorem allowLargeElim_rejects_or_into_type (c1 c2 : CtorInfo) (u : Level) :
    allowLargeElim true [c1, c2] (.succ u) = false := by
  have nonzero (l : Level) : l.pushSucc.isZero = false := by cases l <;> rfl
  simp [allowLargeElim, Level.normalize, nonzero]

/-- `isDefEqCtx` equates distinct proofs of the same `Prop` via proof irrelevance. -/
theorem isDefEqCtx_proof_irrel (env : Env) :
    isDefEqCtx 10 env [.bvar 1, .bvar 0, .sort .zero] (.bvar 0) (.bvar 1) = true :=
  rfl

/-- `isDefEq` rejects distinct bound variables without proof irrelevance. -/
theorem isDefEq_distinct_bvars_false (env : Env) :
    isDefEq 10 env (.bvar 0) (.bvar 1) = false :=
  rfl

/-- Strict positivity rejects nested negative occurrences inside type applications `F (Bad -> Prop) -> Bad`. -/
theorem isStrictlyPositive_rejects_nested_app_negative :
    isStrictlyPositive 1 (.forallE (.app (.const 2 []) (.forallE (.const 1 []) (.sort .zero))) (.const 1 [])) = false :=
  rfl

/-- Strict positivity rejects constructors not returning the inductive type (`Prop` or another type). -/
theorem isStrictlyPositive_rejects_bad_return_sort :
    isStrictlyPositive 1 (.forallE (.const 2 []) (.sort .zero)) = false :=
  rfl

/-- Strict positivity rejects constructors returning a different inductive constant. -/
theorem isStrictlyPositive_rejects_wrong_return_ind :
    isStrictlyPositive 1 (.forallE (.const 1 []) (.const 2 [])) = false :=
  rfl

/-- Strict positivity accepts indexed constructors `∀ (n : Nat), Vec n -> Vec n`. -/
theorem isStrictlyPositive_accepts_indexed_app :
    isStrictlyPositive 1
      (.forallE (.const 2 []) (.forallE (.app (.const 1 []) (.bvar 0)) (.app (.const 1 []) (.bvar 1)))) = true :=
  rfl

/-- `isDefEqCtx` equates `f p1` and `f p2` structurally via proof irrelevance on `p1, p2 : P : Prop`. -/
theorem isDefEqCtx_proof_irrel_under_app (env : Env) :
    isDefEqCtx 10 env [.forallE (.bvar 2) (.bvar 3), .bvar 1, .bvar 0, .sort .zero]
      (.app (.bvar 0) (.bvar 1)) (.app (.bvar 0) (.bvar 2)) = true :=
  rfl

/-- `isDefEqCtx` pushes binder types into `ctx` under lambdas for proof irrelevance. -/
theorem isDefEqCtx_proof_irrel_under_lam (env : Env) :
    isDefEqCtx 10 env [.sort .zero]
      (.lam (.bvar 0) (.lam (.bvar 1) (.bvar 1)))
      (.lam (.bvar 0) (.lam (.bvar 1) (.bvar 0))) = true :=
  rfl

/-- `inferType` accepts `g x` when `g : B p1 -> P`, `x : B p2`, and `p1, p2 : P : Prop`. -/
theorem inferType_app_uses_proof_irrel (env : Env) :
    inferType 12 env
      [ .app (.bvar 3) (.bvar 1)
      , .forallE (.app (.bvar 2) (.bvar 1)) (.bvar 4)
      , .bvar 2
      , .bvar 1
      , .forallE (.bvar 0) (.sort (.succ .zero))
      , .sort .zero
      ] (.app (.bvar 1) (.bvar 0)) = .ok (.bvar 5) :=
  rfl

/-- `inferType` rejects `g x` when `g : B p1 -> T`, `x : B p2`, and `p1, p2 : T : Type 0`. -/
theorem inferType_app_rejects_type_irrel (env : Env) :
    inferType 12 env
      [ .app (.bvar 3) (.bvar 1)
      , .forallE (.app (.bvar 2) (.bvar 1)) (.bvar 4)
      , .bvar 2
      , .bvar 1
      , .forallE (.bvar 0) (.sort (.succ .zero))
      , .sort (.succ .zero)
      ] (.app (.bvar 1) (.bvar 0)) = .error "application type mismatch" :=
  rfl

private def natRecEnv : Env :=
  { decls := []
    capacity := 8
    recs :=
      [ { name := 10
          indName := 1
          numParams := 0
          numMotives := 1
          numMinors := 2
          numIndices := 0
          rules :=
            [ { ctorName := 11
                numFields := 0
                rhs := .lam (.sort .zero) (.lam (.sort .zero) (.lam (.sort .zero) (.bvar 1))) }
            , { ctorName := 12
                numFields := 1
                rhs := .lam (.sort .zero) (.lam (.sort .zero) (.lam (.sort .zero) (.lam (.sort .zero)
                  (.app (.app (.bvar 1) (.bvar 0))
                    (.app (.app (.app (.app (.const 10 []) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))) }
            ]
          isPropInd := false
          canLargeElim := true }
      ]
  }

/-- `whnf` performs iota-reduction on `Nat.rec motive z s Nat.zero -> z`. -/
theorem whnf_iota_nat_rec_zero :
    whnf 12 natRecEnv (.app (.app (.app (.app (.const 10 []) (.const 30 [])) (.const 31 [])) (.const 32 [])) (.const 11 [])) =
      .const 31 [] :=
  rfl

/-- `whnf` performs iota-reduction on `Nat.rec motive z s (Nat.succ n)`. -/
theorem whnf_iota_nat_rec_succ :
    whnf 14 natRecEnv
      (.app (.app (.app (.app (.const 10 []) (.const 30 [])) (.const 31 [])) (.const 32 []))
        (.app (.const 12 []) (.const 33 []))) =
      .app (.app (.const 32 []) (.const 33 []))
        (.app (.app (.app (.app (.const 10 []) (.const 30 [])) (.const 31 [])) (.const 32 [])) (.const 33 [])) :=
  rfl

/-- `whnf` performs quotient computation `Quot.lift α r β f h (Quot.mk α r a) -> f a` with valid arity. -/
theorem whnf_quot_lift_mk :
    whnf 12 { decls := [], capacity := 8, quotLiftName := some 20, quotMkName := some 21 }
      (.app (.app (.app (.app (.app (.app (.const 20 [.zero, .zero]) (.const 1 [])) (.const 2 [])) (.const 3 [])) (.const 4 [])) (.const 5 []))
        (.app (.app (.app (.const 21 [.zero]) (.const 1 [])) (.const 2 [])) (.const 6 []))) =
      .app (.const 4 []) (.const 6 []) :=
  rfl

/-- `whnf` refuses quotient computation when `Quot.lift` has wrong universe level arity. -/
theorem whnf_quot_lift_bad_arity :
    whnf 12 { decls := [], capacity := 8, quotLiftName := some 20, quotMkName := some 21 }
      (.app (.app (.app (.app (.app (.app (.const 20 []) (.const 1 [])) (.const 2 [])) (.const 3 [])) (.const 4 [])) (.const 5 []))
        (.app (.app (.app (.const 21 [.zero]) (.const 1 [])) (.const 2 [])) (.const 6 []))) =
      (.app (.app (.app (.app (.app (.app (.const 20 []) (.const 1 [])) (.const 2 [])) (.const 3 [])) (.const 4 [])) (.const 5 []))
        (.app (.app (.app (.const 21 [.zero]) (.const 1 [])) (.const 2 [])) (.const 6 []))) :=
  rfl

/-- `checkDecl` rejects duplicate universe parameter names. -/
theorem checkDecl_rejects_dup_level_param (env : Env) :
    checkDecl 10 env { name := 1, levelParams := [0, 0], type := .sort .zero, deps := [] } =
      .error "duplicate universe parameter" :=
  rfl

/-- `checkDecl` rejects undeclared universe parameters in declaration types. -/
theorem checkDecl_rejects_undeclared_level_param (env : Env) :
    checkDecl 10 env { name := 1, levelParams := [], type := .sort (.param 0), deps := [] } =
      .error "undeclared universe parameter" :=
  rfl

/-- `checkDecl` rejects constant references missing from `deps`. -/
theorem checkDecl_rejects_missing_const_dep (env : Env) :
    checkDecl 10 env { name := 2, levelParams := [], type := .const 1 [], deps := [] } =
      .error "undeclared dependency in type" :=
  rfl

/-- `addInductive` rejects non-strictly-positive constructors. -/
theorem addInductive_rejects_non_positive :
    addInductive { decls := [], capacity := 4 }
      { name := 1, type := .sort .zero, deps := [] }
      [{ name := 2, indName := 1, numParams := 0, numFields := 1, cidx := 0, allFieldsProp := false,
         type := .forallE (.forallE (.const 1 []) (.sort .zero)) (.const 1 []) }]
      { name := 3, indName := 1, numParams := 0, numMotives := 1, numMinors := 1, numIndices := 0,
        rules := [], isPropInd := true, canLargeElim := false }
      .zero = .error "non-strictly-positive constructor" :=
  rfl

/-- `addInductive` rejects illegal large elimination from multi-constructor `Prop`. -/
theorem addInductive_rejects_unsound_large_elim :
    addInductive { decls := [], capacity := 4 }
      { name := 1, type := .sort .zero, deps := [] }
      [ { name := 2, indName := 1, numParams := 0, numFields := 0, cidx := 0, allFieldsProp := true, type := .const 1 [] }
      , { name := 3, indName := 1, numParams := 0, numFields := 0, cidx := 1, allFieldsProp := true, type := .const 1 [] }
      ]
      { name := 4, indName := 1, numParams := 0, numMotives := 1, numMinors := 2, numIndices := 0,
        rules := [], isPropInd := true, canLargeElim := true }
      (.succ .zero) = .error "illegal large elimination from Prop" :=
  rfl

/-- `addInductive` accepts a valid inductive (`Nat`) and registers both its decl and recursor. -/
theorem addInductive_accepts_valid_nat :
    ∃ env', addInductive { decls := [], capacity := 4 }
      { name := 1, type := .sort (.succ .zero), deps := [] }
      [ { name := 2, indName := 1, numParams := 0, numFields := 0, cidx := 0, allFieldsProp := false, type := .const 1 [] }
      , { name := 3, indName := 1, numParams := 0, numFields := 1, cidx := 1, allFieldsProp := false,
          type := .forallE (.const 1 []) (.const 1 []) }
      ]
      { name := 4, indName := 1, numParams := 0, numMotives := 1, numMinors := 2, numIndices := 0,
        rules := [], isPropInd := false, canLargeElim := true }
      (.succ .zero) = .ok env' ∧ env'.contains 1 = true ∧ (env'.findRec 4).isSome = true :=
  ⟨_, rfl, rfl, rfl⟩

theorem forwardHeaderIdentity (a b k x y : Nat)
    (ok : pendingInductive a b k x y = true) :
    a ≠ 0 ∧ a = b ∧ k = 6 ∧ x = y := by
  simpa [pendingInductive, and_assoc] using ok

theorem unaryNegativeField (member : Nat → Bool) (depth : Nat) (dom cod : Expr) :
    unaryParameterField member depth (.forallE dom cod) = false := rfl

theorem unaryMutualBarrier (check : Nat → Bool) (owners : List Nat)
    (h : unaryBlock check owners = true) (id : Nat) (member : id ∈ owners) :
    check id = true := (List.all_eq_true.mp h) id member

theorem unaryParameterOnly (member : Nat → Bool) (owner depth head i : Nat)
    (body : Expr) (ok : unaryParameterBody member owner depth
      (.forallE (.app (.const head []) (.bvar i)) body) = true) :
    member head = true ∧ i = depth ∧ unaryParameterBody member owner (depth+1) body = true := by
  change ((true && member head && i == depth) &&
    unaryParameterBody member owner (depth+1) body) = true at ok
  simpa [and_assoc] using ok

theorem nestedDomainForbidden (g : Nat) (p : Bool) :
    nestedFieldMode g 1 p = 1 := by simp [nestedFieldMode]

theorem nestedArgumentNeedsCertificate (g m : Nat) (p : Bool)
    (ok : nestedFieldMode g m p = 2) : g ≠ 0 ∧ m = 2 ∧ p = true := by
  simp [nestedFieldMode] at ok
  simpa [and_assoc] using ok

theorem majorParamsRegistered (n m : Nat) : majorParamCount n (m+1) = m := by
  simp [majorParamCount]

theorem ordinaryMajorParams (n : Nat) : majorParamCount n 0 = n := by
  simp [majorParamCount]

theorem groupShapeCounts (d k m n : Nat) (cs : List Nat)
    (ok : groupShape d k m n cs = true) : d + k = m ∧ cs.length = m ∧ cs.sum = n := by
  simp [groupShape] at ok
  exact ⟨ok.1.1.2, ok.1.2, ok.2⟩

theorem groupMinorPosition (n offset fields : Nat) (inside : offset < n) :
    groupMinor n offset fields + offset + 1 = n + fields := by
  unfold groupMinor
  omega

theorem groupMotivePosition (m n i fields : Nat) (inside : i < m) :
    groupMotive m n i fields + i + 1 = m + n + fields := by
  unfold groupMotive
  omega

theorem groupPublication (a b : Nat) (types rules : Bool)
    (ok : groupReady a b types rules = true) :
    b ≠ 0 ∧ a = b ∧ types = true ∧ rules = true := by
  simpa [groupReady, and_assoc] using ok

theorem primaryRecursorChecked (owner parent : Nat) (recComponent : Bool) :
    primaryRecursor owner parent recComponent = true ↔ owner = parent ∧ recComponent = true := by
  simp [primaryRecursor]

theorem ruleSpineChecked (i n f head : Nat) (pre data recs : Bool)
    (h : validRuleSpine i n f head pre data recs = true) :
    head + i + 1 = n + f ∧ pre = true ∧ data = true ∧ recs = true := by
  simp only [validRuleSpine, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi, rfl⟩, hp⟩, hd⟩, hr⟩ := h
  exact ⟨groupMinorPosition _ _ _ hi, hp, hd, hr⟩

theorem ruleMajorIsField (field localCount fields : Nat) (h : field < fields) :
    localCount ≤ ruleMajorIndex field localCount ∧
    ruleMajorIndex field localCount < fields + localCount ∧
    ruleMajorIndex field localCount - localCount = field := by
  unfold ruleMajorIndex
  omega

theorem ruleDomainKeepsEarlier (i cutoff minors : Nat) (h : i < cutoff) :
    ruleDomain (.bvar i) cutoff minors = .bvar i := by
  simp [ruleDomain, Expr.lift, h]

theorem featuresK (p d i j e l r : Bool) (n f a : Nat)
    (h : featuresOK p d i true j e l r n f a = true) :
    p = true ∧ n = 1 ∧ f = 0 := by
  simp [featuresOK, eligibleK] at h
  exact ⟨h.1.1.1.2.1.1, h.1.1.1.2.1.2, h.1.1.1.2.2⟩

theorem featuresEta (p d i k j l r : Bool) (n f a : Nat)
    (h : featuresOK p d i k j true l r n f a = true) :
    j = true ∧ r = false ∧ i = false ∧ n = 1 ∧ a = 0 := by
  simp [featuresOK, eligibleProjections] at h
  have hp := h.1.1.2.resolve_left (by simp [h.1.2.1])
  exact ⟨h.1.2.1, h.1.2.2, hp.1.1, hp.1.2, hp.2⟩

theorem featuresLarge (p i k j e r : Bool) (n f a : Nat)
    (h : featuresOK p false i k j e true r n f a = true) :
    i = false ∧ (n = 0 ∨ (n = 1 ∧ (e = true ∨ k = true))) := by
  simp [featuresOK, eligibleLarge] at h
  exact h.2

theorem impredicativeInProp (p d k j e l r : Bool) (n f a : Nat)
    (h : featuresOK p d true k j e l r n f a = true) :
    p = true ∧ l = false ∧ j = false := by
  simp [featuresOK, eligibleProjections, eligibleLarge] at h
  exact ⟨h.1.1.1.1, h.2, h.1.1.2⟩

theorem fieldUniverseBound (field result : Level)
    (ok : fieldUniverseOK false field result = true) (v : Nat → Nat) :
    field.eval v ≤ result.eval v := by
  have hb : Level.casesLE Level.guardBudget field.normalize result.normalize = true := ok
  simpa only [eval_normalize] using eval_casesLE v _ _ _ hb

theorem legacyLargeField (proofField occurs : Bool)
    (ok : exposesField true proofField occurs = true) :
    proofField = true ∨ occurs = true := by
  simpa [exposesField] using ok

theorem constructorParamInScope (fields params i : Nat) (lt : i < params) :
    fields ≤ constructorParamIndex fields params i ∧
    constructorParamIndex fields params i < fields + params := by
  unfold constructorParamIndex
  omega

end Titanium.Metatheory
