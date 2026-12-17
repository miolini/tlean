-- Positive differential test for Task 102:
-- Polymorphic OfNat, Add, Sub, Mul, Div, Neg, LT, LE, Coe, and attribute metadata.

axiom MyC : Type
axiom mkC : Nat → Nat → MyC
axiom myRe : MyC → Nat
axiom myIm : MyC → Nat

noncomputable instance : OfNat MyC 1 := @OfNat.mk MyC 1 (mkC 1 0)

noncomputable instance : OfNat MyC 2 := @OfNat.mk MyC 2 (mkC 2 0)

noncomputable instance : Add MyC := @Add.mk MyC (fun (x : MyC) (y : MyC) => mkC (myRe x + myRe y) (myIm x + myIm y))

noncomputable instance : Sub MyC := @Sub.mk MyC (fun (x : MyC) (y : MyC) => mkC (myRe x - myRe y) (myIm x - myIm y))

noncomputable instance : Mul MyC := @Mul.mk MyC (fun (x : MyC) (y : MyC) => mkC (myRe x * myRe y) (myIm x * myIm y))

noncomputable instance : Div MyC := @Div.mk MyC (fun (x : MyC) (y : MyC) => mkC (myRe x / myRe y) (myIm x / myIm y))

noncomputable instance : Neg MyC := @Neg.mk MyC (fun (x : MyC) => mkC (myRe x) (myIm x))

noncomputable instance : LT MyC := @LT.mk MyC (fun (x : MyC) (y : MyC) => myRe x < myRe y)

noncomputable instance : LE MyC := @LE.mk MyC (fun (x : MyC) (y : MyC) => myRe x ≤ myRe y)

noncomputable instance : Coe Nat MyC := @Coe.mk Nat MyC (fun (n : Nat) => mkC n 0)

noncomputable def myOne : MyC := 1

noncomputable def mySum (z : MyC) : MyC := z + 1 - 1 * 2 / 2

noncomputable def myNeg (z : MyC) : MyC := -z

noncomputable def myCoe (n : Nat) : MyC := (n : MyC)

def myOrdProp (x y : MyC) : Prop := x < y ∧ x ≤ y ∧ y > x ∧ y ≥ x

theorem myOne_eq : (1 : MyC) = (1 : MyC) := by rfl

attribute [simp] myOne_eq
