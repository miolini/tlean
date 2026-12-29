import Titanium.Kernel.Level
import Titanium.Kernel.Env

namespace Titanium.Metatheory

open Titanium.Kernel

/-- Evaluating `imax l zero` always yields `0`. -/
theorem eval_imax_zero (v : Nat → Nat) (l : Level) :
    Level.eval v (.imax l .zero) = 0 := rfl

/-- Once the second argument evaluates to zero, the first argument
    cannot change the result. This also covers a reduced second argument. -/
theorem eval_imax_zero_right (v : Nat → Nat) (a b : Level)
    (h : Level.eval v b = 0) : Level.eval v (.imax a b) = 0 := by
  simp only [Level.eval, h] <;> rfl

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
    | param y => exact congrArg Level.param (Nat.eq_of_beq_eq_true h)
    | _ => cases h

private theorem isZero_eq_zero {l : Level} (h : l.isZero = true) : l = .zero := by
  cases l <;> first | rfl | cases h

/-- Coverage only removes a summand bounded under every valuation. -/
theorem eval_covers (v : Nat → Nat) (upper x : Level) (ok : Level.covers upper x = true) :
    Level.eval v x ≤ Level.eval v upper := by
  have base (x a : Level) (h : x.isZero = true ∨ a.eqb x = true) :
      Level.eval v x ≤ Level.eval v a := by
    rcases h with z | e
    · rw [isZero_eq_zero z]
      exact Nat.zero_le _
    · rw [level_beq_eq e]
      exact Nat.le_refl _
  induction upper generalizing x with
  | succ a ih =>
    simp only [Level.covers, Bool.or_eq_true] at ok
    rcases ok with ok | ok
    · exact base _ _ ok
    cases x with
    | succ b => exact Nat.succ_le_succ (ih b ok)
    | _ => exact Nat.le.step (ih _ ok)
  | max a b iha ihb =>
    simp only [Level.covers, Bool.or_eq_true] at ok
    rcases ok with h | ha | hb
    · exact base _ _ h
    · exact Nat.le_trans (iha x ha) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ihb x hb) (Nat.le_max_right _ _)
  | _ =>
    simp [Level.covers] at ok
    all_goals exact base _ _ ok

/-- Helper: `mkMax` preserves semantic evaluation. -/
theorem eval_mkMax (v : Nat → Nat) (n1 n2 : Level) :
    Level.eval v (Level.mkMax n1 n2) = Nat.max (Level.eval v n1) (Level.eval v n2) := by
  unfold Level.mkMax
  split
  · exact (Nat.max_eq_right (eval_covers v _ _ (by assumption))).symm
  · split
    · exact (Nat.max_eq_left (eval_covers v _ _ (by assumption))).symm
    · rfl

theorem eval_pushSucc (v : Nat → Nat) (l : Level) :
    Level.eval v (Level.pushSucc l) = Level.eval v l + 1 := by
  induction l with
  | max a b ha hb =>
    simp only [Level.pushSucc, Level.eval, ha, hb]
    exact Nat.succ_max_succ _ _
  | _ => rfl

theorem eval_piLevel (v : Nat → Nat) (a b : Level) :
    (a.piLevel b).eval v = Level.eval v (.imax a b) := by
  unfold Level.piLevel
  split
  · rename_i simple
    simp only [Bool.or_eq_true] at simple
    rcases simple with ((z | z) | e) | one
    · rw [isZero_eq_zero z]
      rfl
    · rw [isZero_eq_zero z]
      simp [Level.eval]
    · rw [level_beq_eq e]
      simp [Level.eval]
    · rw [level_beq_eq one]
      simp only [Level.eval]
      split
      · exact Nat.eq_of_beq_eq_true (by assumption)
      · rename_i n
        exact (Nat.max_eq_right (Nat.pos_of_ne_zero (fun h => n (by rw [h]; rfl)))).symm
  · rfl

/-- `Level.normalize` preserves semantic evaluation for every valuation `v`. -/
theorem eval_normalize (v : Nat → Nat) (l : Level) :
    Level.eval v (Level.normalize l) = Level.eval v l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [Level.normalize, eval_pushSucc, Level.eval, ih]
  | max l1 l2 ih1 ih2 =>
    simp [Level.normalize, Level.eval, eval_mkMax, ih1, ih2]
  | imax l1 l2 ih1 ih2 =>
    simp [Level.normalize]
    split
    · rename_i zero
      have z : Level.eval v l2 = 0 := by rw [← ih2, level_beq_eq zero]; rfl
      rw [eval_imax_zero_right v _ _ z]
      rfl
    split
    · rename_i h
      have le : Level.eval v l2 ≠ 0 → Level.eval v l1 ≤ Level.eval v l2 := by
        intro nonzero
        rcases h with smaller | one
        · rw [← ih1, ← ih2]
          exact eval_covers v _ _ smaller
        · rw [← ih1, level_beq_eq one]
          exact Nat.pos_of_ne_zero nonzero
      simp only [ih2, Level.eval]
      split
      · exact Nat.eq_of_beq_eq_true (by assumption)
      · rename_i nz
        exact (Nat.max_eq_right (le (fun h0 => nz (by rw [h0]; rfl)))).symm
    split
    · rename_i pos
      have positive : 1 ≤ Level.eval v l2 := by
        rw [← ih2]
        exact eval_covers v _ _ pos
      rw [eval_mkMax, ih1, ih2]
      simp only [Level.eval]
      split
      · rename_i h
        exact False.elim (Nat.ne_of_gt positive (Nat.eq_of_beq_eq_true h))
      · rfl
    simp only [Level.eval, ih1, ih2]
  | param _ => rfl

theorem eval_boundedBy (v : Nat → Nat) (x upper : Level) (ok : x.boundedBy upper = true) :
    x.eval v ≤ upper.eval v := by
  induction x generalizing upper with
  | max l r hl hr =>
    simp only [Level.boundedBy, Bool.and_eq_true] at ok
    exact Nat.max_le.mpr ⟨hl _ ok.1, hr _ ok.2⟩
  | succ l ih =>
    cases upper with
    | succ r => exact Nat.succ_le_succ (ih r ok)
    | _ => exact eval_covers v _ _ ok
  | imax l r hl hr =>
    cases upper with
    | imax a b =>
      simp only [Level.boundedBy, Bool.and_eq_true] at ok
      have left := hl a ok.1
      have right := hr b ok.2
      simp only [Level.eval, beq_iff_eq]
      split
      · exact Nat.zero_le _
      · split
        · omega
        · exact Nat.max_le.mpr ⟨Nat.le_trans left (Nat.le_max_left _ _),
            Nat.le_trans right (Nat.le_max_right _ _)⟩
    | _ => exact eval_covers v _ _ ok
  | _ => exact eval_covers v _ _ ok

theorem eval_subst_single (v w : Nat → Nat) (p : Nat) (r : Level)
    (hp : r.eval w = v p) (other : ∀ q, p ≠ q → w q = v q) (x : Level) :
    (Level.subst [p] [r] x).eval w = x.eval v := by
  induction x with
  | zero => rfl
  | succ a ih => simp only [Level.subst, Level.eval, ih]
  | max a b ha hb | imax a b ha hb => simp only [Level.subst, Level.eval, ha, hb]
  | param q =>
    by_cases h : p = q
    · subst q
      simpa [Level.subst, Level.lookupLevelParam, Level.eval] using hp
    · simpa [Level.subst, Level.lookupLevelParam, Level.eval, h] using other q h

theorem eval_specialize (v w : Nat → Nat) (p : Nat) (r : Level)
    (hp : r.eval w = v p) (other : ∀ q, p ≠ q → w q = v q) (x : Level) :
    (Level.specialize p r x).eval w = x.eval v := by
  rw [Level.specialize, eval_normalize, eval_subst_single v w p r hp other]

theorem eval_casesLE (v : Nat → Nat) (steps : Nat) (x y : Level)
    (ok : Level.casesLE steps x y = true) : x.eval v ≤ y.eval v := by
  induction steps generalizing v x y with
  | zero => exact eval_boundedBy v _ _ ok
  | succ n ih =>
    rw [Level.casesLE] at ok
    split at ok
    · exact eval_boundedBy v _ _ (by assumption)
    · split at ok
      · contradiction
      · rename_i p _
        rw [Bool.and_eq_true] at ok
        cases h : v p with
        | zero =>
          have hp : Level.eval v .zero = v p := h.symm
          have he := eval_specialize v v p .zero hp (fun _ _ => rfl)
          simpa only [he] using ih v _ _ ok.1
        | succ k =>
          let w := fun q => if p = q then k else v q
          have hp : Level.eval w (.succ (.param p)) = v p := by simp [Level.eval, w, h]
          have he := eval_specialize v w p _ hp (fun q neq => by simp [w, neq])
          simpa only [he] using ih w _ _ ok.2

theorem eval_equivalent (v : Nat → Nat) (x y : Level) (ok : x.equivalent y = true) :
    x.eval v = y.eval v := by
  simp only [Level.equivalent, Bool.or_eq_true, Bool.and_eq_true] at ok
  rw [← eval_normalize v x, ← eval_normalize v y]
  rcases ok with same | ⟨a, b⟩
  · rw [level_beq_eq same]
  · exact Nat.le_antisymm (eval_casesLE v _ _ _ a) (eval_casesLE v _ _ _ b)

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
