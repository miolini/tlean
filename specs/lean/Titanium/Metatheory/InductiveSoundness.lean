import Titanium.Kernel.Inductive
import Titanium.Kernel.TypeCheck

namespace Titanium.Metatheory

open Titanium.Kernel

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
  simp [allowLargeElim, Level.normalize, Level.isZero]

/-- `isDefEqCtx` equates distinct proofs of the same `Prop` via proof irrelevance. -/
theorem isDefEqCtx_proof_irrel (env : Env) :
    isDefEqCtx 10 env [.bvar 1, .bvar 0, .sort .zero] (.bvar 0) (.bvar 1) = true :=
  rfl

/-- `isDefEq` rejects distinct bound variables without proof irrelevance. -/
theorem isDefEq_distinct_bvars_false (env : Env) :
    isDefEq 10 env (.bvar 0) (.bvar 1) = false :=
  rfl

/-- Quotient computation rule reduces `Quot.lift f h (Quot.mk r a)` to `f a`. -/
theorem reduceQuotLift_eq (f a : Expr) :
    reduceQuotLift f a = .app f a :=
  rfl

end Titanium.Metatheory
