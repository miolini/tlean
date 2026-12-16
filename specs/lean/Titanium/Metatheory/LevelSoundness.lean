import Titanium.Kernel.Level
import Titanium.Kernel.Env

namespace Titanium.Metatheory

open Titanium.Kernel

/-- Evaluating `imax l zero` always yields `0`. -/
theorem eval_imax_zero (v : Nat → Nat) (l : Level) :
    Level.eval v (.imax l .zero) = 0 := rfl

/-- Universe `max` evaluation is commutative. -/
theorem eval_max_comm (v : Nat → Nat) (l1 l2 : Level) :
    Level.eval v (.max l1 l2) = Level.eval v (.max l2 l1) := by
  simp [Level.eval, Nat.max_comm]

/-- Universe `max` evaluation is idempotent. -/
theorem eval_max_idem (v : Nat → Nat) (l : Level) :
    Level.eval v (.max l l) = Level.eval v l :=
  Nat.max_self _

private theorem level_beq_eq {a b : Level} (h : Level.eqb a b = true) : a = b := by
  induction a generalizing b with
  | zero => cases b <;> first | rfl | cases h
  | succ a iha =>
    cases b with
    | succ b => exact congrArg Level.succ (iha h)
    | _ => cases h
  | max a1 a2 ih1 ih2 =>
    cases b with
    | max b1 b2 =>
      have h' : (Level.eqb a1 b1 && Level.eqb a2 b2) = true := h
      rw [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | imax a1 a2 ih1 ih2 =>
    cases b with
    | imax b1 b2 =>
      have h' : (Level.eqb a1 b1 && Level.eqb a2 b2) = true := h
      rw [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | param x =>
    cases b with
    | param y => exact congrArg Level.param (beq_iff_eq.mp h)
    | _ => cases h

private theorem isZero_eq_zero {l : Level} (h : l.isZero = true) : l = .zero := by
  cases l <;> first | rfl | cases h

/-- Helper: `mkMax` preserves semantic evaluation. -/
theorem eval_mkMax (v : Nat → Nat) (n1 n2 : Level) :
    Level.eval v (Level.mkMax n1 n2) = Nat.max (Level.eval v n1) (Level.eval v n2) := by
  unfold Level.mkMax
  split
  · rename_i h1
    rw [isZero_eq_zero h1]
    simp [Level.eval]
  · split
    · rename_i h2
      rw [isZero_eq_zero h2]
      simp [Level.eval]
    · split
      · rename_i h3
        rw [level_beq_eq h3]
        simp
      · rfl

/-- `Level.normalize` preserves semantic evaluation for every valuation `v`. -/
theorem eval_normalize (v : Nat → Nat) (l : Level) :
    Level.eval v (Level.normalize l) = Level.eval v l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [Level.normalize, Level.eval, ih]
  | max l1 l2 ih1 ih2 =>
    simp [Level.normalize, Level.eval, eval_mkMax, ih1, ih2]
  | imax l1 l2 ih1 ih2 =>
    simp [Level.normalize]
    cases h2 : Level.normalize l2 with
    | zero =>
      have : Level.eval v l2 = 0 := by rw [← ih2, h2]; rfl
      simp [Level.eval, this]
    | succ k =>
      simp [Level.eval, eval_mkMax, ih1, ← ih2, h2]
    | max _ _ => simp [Level.eval, ih1, ← ih2, h2]
    | imax _ _ => simp [Level.eval, ih1, ← ih2, h2]
    | param _ => simp [Level.eval, ih1, ← ih2, h2]
  | param _ => rfl

/-- `Env.addDecl` always rejects duplicate declaration names. -/
theorem addDecl_rejects_dup (env : Env) (d : Decl) (h : env.contains d.name = true) :
    ∃ msg, env.addDecl d = .error msg :=
  ⟨"duplicate declaration", by simp [Env.addDecl, h]⟩

/-- `Env.addDecl` always rejects self-cyclic declarations. -/
theorem addDecl_rejects_self_cycle (env : Env) (d : Decl) (h : d.deps.contains d.name = true) :
    ∃ msg, env.addDecl d = .error msg := by
  by_cases hdup : env.contains d.name = true
  · exact ⟨"duplicate declaration", by simp [Env.addDecl, hdup]⟩
  · have hfalse : env.contains d.name = false := Bool.eq_false_iff.mpr hdup
    have hmem : d.name ∈ d.deps := by simpa using h
    exact ⟨"self-cyclic dependency", by unfold Env.addDecl; simp [hfalse, hmem]⟩

end Titanium.Metatheory
