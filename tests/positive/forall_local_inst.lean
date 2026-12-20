-- Positive regression test: quantified local instance hypotheses via Pi-stripping in synth_inst

class MyNZ (n : Nat) : Type where
  ok : Nat

def useNZ (n : Nat) [c : MyNZ n] : Nat := @MyNZ.ok n c

def testTyped (ι : Type) (N : ι → Nat) [∀ (i : ι), MyNZ (N i)] (i : ι) : Nat :=
  useNZ (N i)

def testUntyped (ι : Type) (N : ι → Nat) [∀ i, MyNZ (N i)] (i : ι) : Nat :=
  useNZ (N i)

def testTwoArg (ι : Type) (κ : Type) (M : ι → κ → Nat)
    [∀ (i : ι) (j : κ), MyNZ (M i j)] (i : ι) (j : κ) : Nat :=
  useNZ (M i j)
