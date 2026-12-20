structure MyProd (α : Type) (β : Type) where
  fst : α
  snd : β

axiom p0 : MyProd Nat Nat
theorem myprod_eta : MyProd.mk p0.fst p0.snd = p0 := rfl

structure Wrap where
  val : Nat

axiom w0 : Wrap
theorem wrap_eta_l : Wrap.mk w0.val = w0 := rfl
theorem wrap_eta_r : w0 = Wrap.mk w0.val := rfl

structure Pair2 (α : Type) (β : Type) where
  fst : α
  snd : β

axiom q0 : Pair2 Nat Nat
theorem pair2_eta : Pair2.mk q0.fst q0.snd = q0 := rfl
