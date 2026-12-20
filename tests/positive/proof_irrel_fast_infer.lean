-- Regression test for proof irrelevance via fast infer_only and nested let/struct projections.
theorem p_true_a : True := True.intro
theorem p_true_b : True := True.intro

structure Inner where
  val : Nat
  ok : True

structure Outer where
  inner : Inner
  ok : True

def mkA (n : Nat) : Outer :=
  let i : Inner := Inner.mk n p_true_a;
  Outer.mk i p_true_a

def mkB (n : Nat) : Outer :=
  let i : Inner := Inner.mk n p_true_b;
  Outer.mk i p_true_b

theorem outer_proof_irrel_rfl : mkA 7 = mkB 7 := rfl
theorem outer_proof_irrel_by : mkA 7 = mkB 7 := by rfl
theorem outer_proj_eq : (Outer.inner (mkA 42)).val = 42 := rfl
