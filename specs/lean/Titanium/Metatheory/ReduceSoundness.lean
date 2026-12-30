import Titanium.Kernel.TypeCheck

namespace Titanium.Metatheory

open Titanium.Kernel

/-- Shifting by `0` is the identity on any `Expr`. -/
theorem lift_zero (cutoff : Nat) (e : Expr) :
    Expr.lift 0 cutoff e = e := by
  induction e generalizing cutoff with
  | bvar idx =>
    simp only [Expr.lift]
    split <;> simp
  | sort _ => rfl
  | const _ _ => rfl
  | app fn arg ih1 ih2 =>
    simp [Expr.lift, ih1 cutoff, ih2 cutoff]
  | lam ty body ih1 ih2 =>
    simp [Expr.lift, ih1 cutoff, ih2 (cutoff + 1)]
  | forallE ty body ih1 ih2 =>
    simp [Expr.lift, ih1 cutoff, ih2 (cutoff + 1)]
  | letE ty val body ih1 ih2 ih3 =>
    simp [Expr.lift, ih1 cutoff, ih2 cutoff, ih3 (cutoff + 1)]
  | lit _ => rfl
  | proj s idx e ih =>
    simp [Expr.lift, ih cutoff]

/-- `whnf` performs a β-reduction step on `(.lam ty body).app arg`. -/
theorem whnf_beta_step (fuel : Nat) (env : Env) (ty body arg : Expr) :
    whnf (fuel + 2) env (.app (.lam ty body) arg) = whnf (fuel + 1) env (Expr.instantiate arg 0 body) :=
  rfl

/-- `whnf` performs a ζ-reduction step on `letE ty val body`. -/
theorem whnf_zeta_step (fuel : Nat) (env : Env) (ty val body : Expr) :
    whnf (fuel + 1) env (.letE ty val body) = whnf fuel env (Expr.instantiate val 0 body) :=
  rfl

/-- `inferType` assigns `Sort (.succ u)` to `Sort u`. -/
theorem inferType_sort (fuel : Nat) (env : Env) (ctx : List Expr) (u : Level) :
    inferType (fuel + 1) env ctx (.sort u) = .ok (.sort (.succ u)) :=
  rfl

/-- `inferType` enforces impredicativity: `∀ (_ : Type u) (p : Prop), p : Prop`. -/
theorem inferType_forallE_impredicative_prop (env : Env) (u : Level) :
    inferType 10 env [] (.forallE (.sort (.succ u)) (.forallE (.sort .zero) (.bvar 0))) =
      .ok (.sort .zero) :=
  rfl

/-- `inferType` infers the polymorphic identity `λ (α : Type) (x : α) => x`. -/
theorem inferType_poly_id (env : Env) :
    inferType 10 env [] (.lam (.sort (.succ .zero)) (.lam (.bvar 0) (.bvar 0))) =
      .ok (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.bvar 1))) :=
  rfl

/-- `inferType` rejects applying a non-function (`Prop Prop`). -/
theorem inferType_rejects_non_fn_app (env : Env) :
    ∃ msg, inferType 10 env [] (.app (.sort .zero) (.sort .zero)) = .error msg :=
  ⟨"expected function type", rfl⟩

/-- `checkDecl` rejects `Prop : Prop` (ill-typed definition). -/
theorem checkDecl_rejects_ill_typed_def (env : Env) :
    ∃ msg, checkDecl 10 env { name := 1, type := .sort .zero, deps := [], value := some (.sort .zero) } = .error msg :=
  ⟨"definition value type mismatch", rfl⟩

/-- `Level.subst` with empty parameter lists is the identity. -/
theorem level_subst_nil (l : Level) : Level.subst [] [] l = l := by
  induction l with
  | zero => rfl
  | succ inner ih => simp [Level.subst, ih]
  | max l1 l2 ih1 ih2 => simp [Level.subst, ih1, ih2]
  | imax l1 l2 ih1 ih2 => simp [Level.subst, ih1, ih2]
  | param _ => rfl

/-- `Expr.substLevels` with empty parameter lists is the identity. -/
theorem expr_substLevels_nil (e : Expr) : Expr.substLevels [] [] e = e := by
  induction e with
  | bvar _ => rfl
  | sort u => simp [Expr.substLevels, level_subst_nil]
  | const name ls =>
    simp [Expr.substLevels]
    induction ls with
    | nil => rfl
    | cons x xs ih => simp [level_subst_nil, ih]
  | app fn arg ih1 ih2 => simp [Expr.substLevels, ih1, ih2]
  | lam ty body ih1 ih2 => simp [Expr.substLevels, ih1, ih2]
  | forallE ty body ih1 ih2 => simp [Expr.substLevels, ih1, ih2]
  | letE ty val body ih1 ih2 ih3 => simp [Expr.substLevels, ih1, ih2, ih3]
  | lit _ => rfl
  | proj s idx e ih => simp [Expr.substLevels, ih]

/-- `isDefEq` immediately rejects comparing a lambda to a sort (no eta). -/
theorem isDefEq_lam_sort_false (fuel : Nat) (env : Env) (ty body : Expr) (u : Level) :
    isDefEq (fuel + 1) env (.lam ty body) (.sort u) = false := by
  cases fuel <;> rfl

/-- `isDefEq` immediately rejects comparing a sort to a lambda (no eta). -/
theorem isDefEq_sort_lam_false (fuel : Nat) (env : Env) (u : Level) (ty body : Expr) :
    isDefEq (fuel + 1) env (.sort u) (.lam ty body) = false := by
  cases fuel <;> rfl

/-- `inferType` rejects constant references with mismatched universe parameter arity. -/
theorem inferType_const_arity_mismatch :
    ∃ msg, inferType 10
      { decls := [{ name := 1, levelParams := [0], type := .sort (.param 0), deps := [] }]
      , capacity := 4 } [] (.const 1 []) = .error msg :=
  ⟨"universe level arity mismatch", rfl⟩

/-- `inferType` instantiates universe parameters in constant types. -/
theorem inferType_const_level_subst :
    inferType 10
      { decls := [{ name := 1, levelParams := [0], type := .sort (.param 0), deps := [] }]
      , capacity := 4 } [] (.const 1 [.succ .zero]) = .ok (.sort (.succ .zero)) :=
  rfl

private def pairEnv (isProp : Bool) (sndTy : Expr) : Env :=
  { decls :=
      [ { name := 1, type := .sort (if isProp then .zero else .succ .zero), deps := [] }
      , { name := 2, type := .forallE (.sort .zero) (.forallE sndTy (.const 1 [])), deps := [1] }
      , { name := 3, type := .const 1 [], deps := [1] }
      , { name := 4, type := .sort .zero, deps := [] }
      , { name := 5, type := .sort (.succ .zero), deps := [] }
      ]
  , capacity := 8
  , structs :=
      [ { structName := 1, ctorName := 2, levelParams := [], numParams := 0
        , fieldTypes := [.sort .zero, sndTy], isPropStruct := isProp }
      ]
  , natTypeName := some 4
  , stringTypeName := some 5
  }

/-- `whnf` reduces a structure projection `.proj s 1 (ctor a b)` to its second field `b`. -/
theorem whnf_proj_ctor :
    whnf 10 (pairEnv false (.sort .zero))
      (.proj 1 1 (.app (.app (.const 2 []) (.sort .zero)) (.sort .zero))) = .sort .zero :=
  rfl

/-- `inferType` types `.lit (.natVal 42)` as `Nat` when `natTypeName` is registered. -/
theorem inferType_nat_lit :
    inferType 10 (pairEnv false (.sort .zero)) [] (.lit (.natVal 42)) = .ok (.const 4 []) :=
  rfl

/-- `inferType` types `.lit (.strVal ...)` as `String` when `stringTypeName` is registered. -/
theorem inferType_str_lit :
    inferType 10 (pairEnv false (.sort .zero)) [] (.lit (.strVal [104, 105])) = .ok (.const 5 []) :=
  rfl

/-- `inferType` infers the field type of `.proj 1 0 (.const 3 [])`. -/
theorem inferType_proj_pair :
    inferType 10 (pairEnv false (.sort .zero)) [] (.proj 1 0 (.const 3 [])) = .ok (.sort .zero) :=
  rfl

/-- `inferType` rejects projecting a `Type`-valued field from a `Prop` structure. -/
theorem inferType_proj_prop_guard_rejects_type_field :
    ∃ msg, inferType 10 (pairEnv true (.sort (.succ .zero))) [] (.proj 1 1 (.const 3 [])) = .error msg :=
  ⟨"illegal projection from Prop structure", rfl⟩

/-- `isDefEq` validates structure eta `Pair.mk (Pair.1 p) (Pair.2 p) == p`. -/
theorem isDefEq_struct_eta :
    isDefEq 10 (pairEnv false (.sort .zero))
      (.app (.app (.const 2 []) (.proj 1 0 (.const 3 []))) (.proj 1 1 (.const 3 [])))
      (.const 3 []) = true :=
  rfl

theorem wideMajorExact (succId n : Nat) (h : 2^64 ≤ n) :
    wideMajor succId n = .app (.const succId []) (.lit (.natVal (n - 1))) ∧ (n - 1).succ = n := by
  exact ⟨rfl, by omega⟩

theorem smallBasePowerExact (x y z : Nat) (h : smallBasePower x y = some z) :
    x ^ y = z := by
  unfold smallBasePower at h
  split at h
  · rename_i eq
    simp only [beq_iff_eq] at eq
    simp [eq, ← Option.some.inj h]
  · rename_i neq
    split at h
    · rename_i lt
      simp only [Nat.blt_eq] at lt
      simp only [beq_iff_eq] at neq
      have : x = 0 ∨ x = 1 := by omega
      rw [← Option.some.inj h]
      rcases this with rfl | rfl
      · exact Nat.zero_pow (by omega)
      · exact Nat.one_pow _
    · contradiction

theorem residueStepPreserves (a b e d : Nat) :
    let t := residueStep a b e d
    residueValue t.1 t.2.1 t.2.2 d = residueValue a b e d := by
  have hp : b ^ e = b ^ (e % 2) * (b*b) ^ (e/2) := by
    rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div]
  have hh (x : Nat) :
      x * ((b*b % d) ^ (e/2)) % d = x * (b*b) ^ (e/2) % d := by
    rw [← Nat.mul_mod_mod, ← Nat.pow_mod (b*b), Nat.mul_mod_mod]
  dsimp [residueValue, residueStep]
  rw [hh, hp, ← Nat.mul_assoc]
  rcases Nat.mod_two_eq_zero_or_one e with eq | eq <;> simp [eq, Nat.mod_mul_mod]

theorem residueFactorFits (a b d : Nat) (ha : a < d) (hb : b < d)
    (hd : d ≤ 2^32) : a*b < 2^64 := by
  have h := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_lt_of_le ha hd) (Nat.lt_of_lt_of_le hb hd)
  exact h

theorem allFieldsUnique (xs : List (Bool × Bool)) (p u : Bool)
    (ok : uniqueFamily true xs = true) (mem : (p,u) ∈ xs) :
    p = true ∨ u = true := by
  simp only [uniqueFamily, Bool.true_and] at ok
  induction xs with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    simp only [allUniqueFields, Bool.and_eq_true, Bool.or_eq_true] at ok
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact ok.1
    · exact ih tail ok.2

theorem cacheUniqueClosed (np nl : Nat) (proved : Bool)
    (h : rememberUnique np nl proved = true) :
    np = 0 ∧ nl = 0 ∧ proved = true := by
  simpa [rememberUnique, and_assoc] using h

theorem kMajorPremises (k p eq : Bool) (nf : Nat) (h : checkedKMajor k p eq nf = true) :
    k = true ∧ p = true ∧ eq = true ∧ nf = 0 := by
  simpa [checkedKMajor, and_assoc] using h

theorem etaBindsRemaining (m c : Bool) (haveArgs total : Nat)
    (h : expandEta m c haveArgs total = true) :
    m = true ∧ c = true ∧ 0 < total - haveArgs ∧ haveArgs + (total - haveArgs) = total := by
  simp only [expandEta, Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨h.1.1, h.1.2, by omega, by omega⟩

theorem conversionMemoFailure (budget recorded : Nat) :
    conversionMemoHit budget (conversionResultCode recorded false) = true ↔
      recorded = budget := by
  simp [conversionMemoHit, conversionResultCode]

theorem conversionMemoSuccess (budget recorded : Nat) :
    conversionMemoHit budget (conversionResultCode recorded true) = true := by
  simp [conversionMemoHit, conversionResultCode]

theorem noPartialReduction (start finish : Nat) (h : reductionTrips start ≤ finish) :
    finishedReduction start finish = false := by
  cases ok : finishedReduction start finish with
  | false => rfl
  | true =>
    simp [finishedReduction, Nat.blt_eq] at ok
    have step : reductionTrips start = start + 1 := by
      simp [reductionTrips, Nat.blt_eq, ok.2]
    omega

theorem boundedHeadMatch (recorded requested result : Nat)
    (r : result < typeMemoBase) (pos : 0 < recorded) :
    headMemoMatch requested (headMemoWord recorded result false) = true ↔
      recorded = requested := by
  unfold headMemoMatch headMemoWord typeMemoBase
  unfold typeMemoBase at r
  simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, beq_iff_eq]
  omega

theorem completeHeadMatch (recorded requested result : Nat)
    (r : result < typeMemoBase) :
    headMemoMatch requested (headMemoWord recorded result true) = true := by
  simp [headMemoMatch, headMemoWord, Nat.div_eq_of_lt r]

theorem shiftEquationsExact (left : Bool) (f : Nat → Nat → Nat)
    (checked : shiftEquations left f) (x y : Nat) :
    f x y = shiftValue left x y := by
  induction y generalizing x with
  | zero => simp [checked.1, shiftValue]
  | succ n ih =>
    rw [checked.2]
    cases left
    · simp [ih, shiftValue, Nat.div_div_eq_div_mul, Nat.pow_succ]
    · simp [ih, shiftValue, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]

theorem largeRightShift (x bits y : Nat) (hx : x < 2^bits) (hy : bits ≤ y) :
    shiftValue false x y = 0 :=
  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hy))

theorem shiftZero (left : Bool) (y : Nat) : shiftValue left 0 y = 0 := by
  cases left <;> simp [shiftValue]

theorem zeroConstructorChecked (v t h id levels z s : Nat)
    (got : literalConstructorCode v t h id levels z s = 1) :
    v = 0 ∧ t = 2 ∧ id ≠ 0 ∧ id = z ∧ levels = 0 := by
  unfold literalConstructorCode at got
  split at got <;> split at got <;> simp_all <;> omega

theorem successorConstructorChecked (v t h id levels z s : Nat)
    (got : literalConstructorCode v t h id levels z s = 2) :
    v ≠ 0 ∧ t = 3 ∧ h = 2 ∧ id ≠ 0 ∧ id = s ∧ levels = 0 := by
  unfold literalConstructorCode at got
  split at got <;> split at got <;> simp_all <;> omega

theorem literalStepDecreases (value : Nat) (pos : value ≠ 0) :
    value - 1 < value ∧ literalPredecessor value = .lit (.natVal (value-1)) :=
  ⟨by omega, rfl⟩

theorem predecessorCongruence (v s : Nat) (pos : v ≠ 0) (arg : Expr)
    (eq : Expr → Expr → Prop)
    (app : ∀ x y, eq x y → eq (.app (.const s []) x) (.app (.const s []) y))
    (checked : eq (literalPredecessor v) arg) :
    eq (wideMajor s v) (.app (.const s []) arg) ∧ (v-1)+1 = v :=
  ⟨app _ _ checked, by omega⟩

theorem prefixCongruence (same : Nat → Expr → Expr → Bool) (eq : Expr → Expr → Prop)
    (evidence : ∀ n a b, same n a b = true → eq a b)
    (app : ∀ f g x y, eq f g → eq x y → eq (.app f x) (.app g y))
    (fuel : Nat) (a b : Expr) (ok : comparePrefix same fuel a b = true) : eq a b := by
  induction fuel generalizing a b with
  | zero => contradiction
  | succ n ih =>
    cases a <;> cases b <;> simp only [comparePrefix, Bool.and_eq_true] at ok <;>
      first | contradiction | exact evidence _ _ _ ok | exact app _ _ _ _ (ih _ _ ok.1) (evidence _ _ _ ok.2)

theorem closedPowerStuck (original : Nat) :
    closedPowerResult original 0 true true = original := rfl

/-- Peeling a 2-step `letE` telescope in `whnf` matches nested single-step
    zeta reductions. -/
theorem whnf_let_telescope_2 (fuel : Nat) (env : Env) (ty1 v1 ty2 v2 body : Expr) :
    whnf (fuel + 2) env (.letE ty1 v1 (.letE ty2 v2 body)) =
      whnf fuel env (Expr.instantiate (Expr.instantiate v1 0 v2) 0 (Expr.instantiate v1 1 body)) :=
  rfl

/-- Batch-substituting a 2-element `let` telescope agrees with sequential
    single-step instantiation when the second value is closed (`lift 0 = id`). -/
theorem instantiate_let_telescope_closed_2 (v1 v2 body : Expr)
    (hv2 : Expr.instantiate v1 0 v2 = v2) :
    Expr.instantiate (Expr.instantiate v1 0 v2) 0 (Expr.instantiate v1 1 body) =
      Expr.instantiate v2 0 (Expr.instantiate v1 1 body) := by
  rw [hv2]

/-- Universe level substitution leaves `bvar`s unchanged. -/
theorem expr_substLevels_bvar (params : List Nat) (lvls : List Level) (i : Nat) :
    Expr.substLevels params lvls (.bvar i) = .bvar i :=
  rfl

/-- Universe level substitution leaves literals unchanged. -/
theorem expr_substLevels_lit (params : List Nat) (lvls : List Level) (l : Literal) :
    Expr.substLevels params lvls (.lit l) = .lit l :=
  rfl

/-- Universe level substitution leaves `const`s with empty level arguments unchanged. -/
theorem expr_substLevels_const_empty (params : List Nat) (lvls : List Level) (name : Nat) :
    Expr.substLevels params lvls (.const name []) = .const name [] :=
  rfl

/-- Contracting a 2-lambda telescope against two spine arguments agrees with
    nested single-step beta reductions. -/
theorem whnf_beta_2_spine (fuel : Nat) (env : Env) (ty1 ty2 body a1 a2 : Expr) :
    whnf (fuel + 3) env (.app (.app (.lam ty1 (.lam ty2 body)) a1) a2) =
      whnf (fuel + 2) env (Expr.instantiate a2 0 (Expr.instantiate a1 1 body)) :=
  rfl

end Titanium.Metatheory
