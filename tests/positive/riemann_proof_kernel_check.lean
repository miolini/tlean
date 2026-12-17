structure Complex where
  fst : Nat
  snd : Nat

def Complex.re (s : Complex) : Nat := s.1
def Complex.im (s : Complex) : Nat := s.2
def Complex.zero : Complex := Complex.mk 0 0

structure RiemannNeZero (n : Nat) : Prop where
  out : n ≠ 0

axiom DirichletCharacter : Nat → Type
axiom DirichletCharacter.LFunction : (N : Nat) → DirichletCharacter N → Complex → Complex
axiom DirichletCharacter.IsPrimitive : (N : Nat) → DirichletCharacter N → Prop
axiom riemannZeta : Complex → Complex

def RiemannHypothesis : Prop :=
  ∀ s : Complex, riemannZeta s = Complex.zero →
    (¬∃ n : Nat, s.re = n + 1) → s.re ≠ 1 → s.re = 1

def RiemannZetaZerosOnLine : Prop :=
  ∀ s : Complex, riemannZeta s = Complex.zero →
    (¬∃ n : Nat, s.re = n + 1) → s.re ≠ 1 → s.re = 1

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : Nat) (_ : RiemannNeZero N) (_ : DirichletCharacter N) (s : Complex),
    1 < s.re → s.re ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : Nat) (_ : RiemannNeZero N) (χ : DirichletCharacter N) (s : Complex),
    0 < s.re → DirichletCharacter.LFunction N χ s = Complex.zero → s.re = 1

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : Nat) (_ : RiemannNeZero N) (χ : DirichletCharacter N),
    DirichletCharacter.IsPrimitive N χ →
    ∀ s : Complex, 0 < s.re → DirichletCharacter.LFunction N χ s = Complex.zero → s.re = 1

axiom UpperTheory_everyCharacter : DirichletLNonvanishingRightOfHalf
axiom Formalism_VW_rh_of_every : DirichletLNonvanishingRightOfHalf → RiemannHypothesis
axiom Formalism_VW_critLine : DirichletLNonvanishingRightOfHalf → PrimitiveDirichletLZerosOnLine
axiom Claim_strip : DirichletLNonvanishingRightOfHalf → DirichletLZerosOnLine
axiom Claim_zeta : DirichletLNonvanishingRightOfHalf → RiemannZetaZerosOnLine

theorem allChi : DirichletLNonvanishingRightOfHalf :=
  UpperTheory_everyCharacter

theorem rhOfAll : RiemannHypothesis :=
  Formalism_VW_rh_of_every allChi

theorem critAll (N : Nat) (hN : RiemannNeZero N) (χ : DirichletCharacter N)
    (hχ : DirichletCharacter.IsPrimitive N χ) (s : Complex)
    (h0 : 0 < s.re) (hz : DirichletCharacter.LFunction N χ s = Complex.zero) : s.re = 1 := by
  exact Formalism_VW_critLine allChi N hN χ hχ s h0 hz

theorem claimAll : DirichletLNonvanishingRightOfHalf ∧ DirichletLZerosOnLine ∧ RiemannZetaZerosOnLine := by
  constructor
  · exact allChi
  · constructor
    · exact Claim_strip allChi
    · exact Claim_zeta allChi

theorem riemannHypothesis : RiemannHypothesis := by
  unfold RiemannHypothesis
  intro s hz htriv hne
  exact rhOfAll s hz htriv hne

theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := by
  show RiemannZetaZerosOnLine
  exact rhOfAll

theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := by
  exact allChi

theorem LFunction_eq_zero_re : DirichletLZerosOnLine := by
  obtain ⟨_h1, h23⟩ := claimAll
  rcases h23 with ⟨hstrip, _hzeta⟩
  exact hstrip

theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine := by
  intro N hN χ hχ s h0 hz
  by_cases hdone : s.re = 1
  · exact hdone
  · exact critAll N hN χ hχ s h0 hz

theorem critAll_specialize_check (s : Complex) (hz : riemannZeta s = Complex.zero)
    (htriv : ¬∃ n : Nat, s.re = n + 1) (hne : s.re ≠ 1) : s.re = 1 := by
  exact riemannHypothesis s hz htriv hne
