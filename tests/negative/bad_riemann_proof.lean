structure Complex where
  fst : Nat
  snd : Nat

def Complex.re (s : Complex) : Nat := s.1
def Complex.im (s : Complex) : Nat := s.2
def Complex.zero : Complex := Complex.mk 0 0

axiom riemannZeta : Complex → Complex

def RiemannZetaZerosOnLine : Prop :=
  ∀ s : Complex, riemannZeta s = Complex.zero → s.re = 1

theorem bad_riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := by
  intro s hz
  omega
