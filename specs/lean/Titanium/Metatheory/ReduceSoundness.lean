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

end Titanium.Metatheory
