structure MyR where
  val : Nat

structure MyC where
  re : MyR
  im : MyR

def MyDC (_N : Nat) : Type := MyC

def MyDC.IsPrim {N : Nat} (chi : MyDC N) : Prop :=
  chi.re.val = 1

class MyClass (n : Nat) where
  ok : Prop

instance : OfNat MyR 0 := @OfNat.mk MyR 0 (MyR.mk 0)
instance : OfNat MyR 1 := @OfNat.mk MyR 1 (MyR.mk 1)
instance : OfNat MyR 2 := @OfNat.mk MyR 2 (MyR.mk 2)
instance : OfNat MyC 1 := @OfNat.mk MyC 1 (MyC.mk (MyR.mk 1) (MyR.mk 0))
instance : OfNat MyC 2 := @OfNat.mk MyC 2 (MyC.mk (MyR.mk 2) (MyR.mk 0))
instance : Add MyC := @Add.mk MyC (fun (a : MyC) (b : MyC) => MyC.mk (MyR.mk (a.re.val + b.re.val)) (MyR.mk 0))
instance : Mul MyC := @Mul.mk MyC (fun (a : MyC) (b : MyC) => MyC.mk (MyR.mk (a.re.val * b.re.val)) (MyR.mk 0))
instance : Neg MyC := @Neg.mk MyC (fun (a : MyC) => a)
instance : Div MyR := @Div.mk MyR (fun (a : MyR) (_ : MyR) => a)
instance : LT MyR := @LT.mk MyR (fun (a : MyR) (b : MyR) => a.val < b.val)

def useMyClass {N : Nat} [MyClass N] (_chi : MyDC N) : MyC :=
  MyC.mk (MyR.mk 0) (MyR.mk 0)

def testStmt (s : MyC) : Prop :=
  ∀ (N : Nat) [MyClass N] (chi : MyDC N), chi.IsPrim →
    1 / 2 < s.re → 0 < s.re → 0 = s.re → s = -2 * ((2 : MyC) + 1) → useMyClass chi ≠ 1 → True
