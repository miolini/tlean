-- Regression test for deep let/fun reduction, structure projection, and kernel def-eq fuel.
structure Wrap (α : Type) where
  val : α

def add1 (x : Nat) : Nat := x + 1

def deepLetChain (x : Nat) : Nat :=
  let a1 := add1 x; let a2 := add1 a1; let a3 := add1 a2; let a4 := add1 a3;
  let a5 := add1 a4; let a6 := add1 a5; let a7 := add1 a6; let a8 := add1 a7;
  let a9 := add1 a8; let a10 := add1 a9; let a11 := add1 a10; let a12 := add1 a11;
  let a13 := add1 a12; let a14 := add1 a13; let a15 := add1 a14; let a16 := add1 a15;
  let a17 := add1 a16; let a18 := add1 a17; let a19 := add1 a18; let a20 := add1 a19;
  a20

def wrap5Fun (v : Nat) : Nat :=
  (fun y : Nat =>
    Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ y))))
  ) v

def wrap5Struct (v : Nat) : Nat :=
  let w := Wrap.mk (Wrap.mk (Wrap.mk (Wrap.mk (Wrap.mk v))));
  w.val.val.val.val.val

theorem deep_let_chain_eq : deepLetChain 22 = 42 := rfl
theorem wrap5_fun_eq : wrap5Fun 37 = 42 := rfl
theorem wrap5_struct_eq : wrap5Struct 42 = 42 := rfl
