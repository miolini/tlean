-- Positive regression test: type-synonym instance filtering + Proj-vs-Proj & proof-irrel unification

class BaseD (α : Type) where
  dval : α

class SuperC (α : Type) where
  cval : α

instance baseToSuper (α : Type) [d : BaseD α] : SuperC α where
  cval := @BaseD.dval α d

def SynType (α : Type) : Type := α

instance instSynSuper (α : Type) [c : SuperC α] : SuperC (SynType α) where
  cval := @SuperC.cval α c

structure MyScalar where
  n : Nat

instance instMyScalarD : BaseD MyScalar where
  dval := MyScalar.mk 42

abbrev getSuperC (α : Type) [c : SuperC α] : SuperC α := c

theorem syn_super_match :
    getSuperC MyScalar = baseToSuper MyScalar := rfl

theorem pf_one : (0 : Nat) = 0 := rfl
theorem pf_two : (0 : Nat) = 0 := rfl
theorem pf_lam1 (n : Nat) : n = n := rfl
theorem pf_lam2 (n : Nat) : n = n := rfl

structure InnerRec where
  val : Nat
  pf : (0 : Nat) = 0
  fpf : ∀ n : Nat, n = n

structure LeftWrap where
  inner : InnerRec

structure RightWrap where
  inner : InnerRec

structure DepTag (r : InnerRec) where
  tag : Nat

def leftVal : LeftWrap :=
  LeftWrap.mk (InnerRec.mk 7 pf_one (fun n => pf_lam1 n))

def rightVal : RightWrap :=
  RightWrap.mk (InnerRec.mk 7 pf_two (fun n => pf_lam2 n))

def takeLeft (b : LeftWrap) (t : DepTag b.inner) : Nat := t.tag

def rightWitness : DepTag rightVal.inner :=
  @DepTag.mk rightVal.inner 99

def proj_vs_proj_irrel_ok : Nat :=
  takeLeft leftVal rightWitness
