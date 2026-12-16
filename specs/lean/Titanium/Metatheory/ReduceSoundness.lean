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
      .ok (.sort .zero) := by
  simp [inferType, ensureSort, whnf, ctxGet, Expr.lift, Level.normalize]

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

end Titanium.Metatheory
