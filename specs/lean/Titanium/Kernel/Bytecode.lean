import Titanium.Kernel.Level

namespace Titanium.Kernel

/-- Constructive bitwise AND on `Nat` with early zero-termination (0 axioms). -/
def natBitAndAux (fuel a b : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    if a == 0 || b == 0 then
      0
    else
      let bit := if a % 2 == 1 && b % 2 == 1 then 1 else 0
      bit + 2 * natBitAndAux fuel' (a / 2) (b / 2)

/-- Constructive 64-bit bitwise AND on `Nat` (0 axioms). -/
def natBitAnd (a b : Nat) : Nat :=
  natBitAndAux 64 a b

namespace Bytecode

/-- Fixed-width 2-byte `(opcode, arg)` instructions for the TitaniumLEAN kernel check VM. -/
inductive Instr where
  | halt
  | push (val : Nat)
  | levelSucc
  | levelMax
  | levelIMax
  | envCanCommit
  | indLargeElim
  | proofIrrel
  | assertEq
  deriving BEq, Repr

/-- Encode a single instruction into `[opcode, arg]` bytes (0 axioms). -/
def encodeInstr : Instr → List Nat
  | .halt => [0, 0]
  | .push v => [1, v % 256]
  | .levelSucc => [2, 0]
  | .levelMax => [3, 0]
  | .levelIMax => [4, 0]
  | .envCanCommit => [5, 0]
  | .indLargeElim => [6, 0]
  | .proofIrrel => [7, 0]
  | .assertEq => [8, 0]

/-- Encode a program of instructions into a flat byte list (0 axioms). -/
def encodeProgram : List Instr → List Nat
  | [] => []
  | i :: rest => encodeInstr i ++ encodeProgram rest

/-- Constructive VM state with bounded stack height (max 256). -/
structure VMState where
  stack : List Nat := []
  err : Bool := false
  done : Bool := false
  deriving BEq, Repr

/-- Execute a single `(op, arg)` instruction on `st` (0 axioms). -/
def stepBytecode (st : VMState) (op arg : Nat) : VMState :=
  if st.done || st.err then
    st
  else
    match op with
    | 0 => { st with done := true }
    | 1 =>
      if st.stack.length >= 256 then
        { st with err := true, done := true }
      else
        { st with stack := arg :: st.stack }
    | 2 =>
      match st.stack with
      | a :: rest => { st with stack := (a + 1) :: rest }
      | [] => { st with err := true, done := true }
    | 3 =>
      match st.stack with
      | [] => { st with err := true, done := true }
      | b :: s1 =>
        match s1 with
        | [] => { st with err := true, done := true }
        | a :: rest => { st with stack := Nat.max a b :: rest }
    | 4 =>
      match st.stack with
      | [] => { st with err := true, done := true }
      | b :: s1 =>
        match s1 with
        | [] => { st with err := true, done := true }
        | a :: rest =>
          let v := if b == 0 then 0 else Nat.max a b
          { st with stack := v :: rest }
    | 5 =>
      match st.stack with
      | [] => { st with err := true, done := true }
      | k :: s1 =>
        match s1 with
        | [] => { st with err := true, done := true }
        | c :: s2 =>
          match s2 with
          | [] => { st with err := true, done := true }
          | b :: s3 =>
            match s3 with
            | [] => { st with err := true, done := true }
            | d :: s4 =>
              match s4 with
              | [] => { st with err := true, done := true }
              | e :: rest =>
                let ok :=
                  (natBitAnd e b == 0) &&
                  (natBitAnd d b == 0) &&
                  (natBitAnd d e == d) &&
                  (c < k)
                { st with stack := (if ok then 1 else 0) :: rest }
    | 6 =>
      match st.stack with
      | [] => { st with err := true, done := true }
      | target :: s1 =>
        match s1 with
        | [] => { st with err := true, done := true }
        | allProp :: s2 =>
          match s2 with
          | [] => { st with err := true, done := true }
          | numCtors :: s3 =>
            match s3 with
            | [] => { st with err := true, done := true }
            | isProp :: rest =>
              let ok :=
                isProp == 0 || target == 0 || numCtors == 0 || (numCtors == 1 && allProp > 0)
              { st with stack := (if ok then 1 else 0) :: rest }
    | 7 =>
      match st.stack with
      | [] => { st with err := true, done := true }
      | typeSort :: s1 =>
        match s1 with
        | [] => { st with err := true, done := true }
        | typesEq :: s2 =>
          match s2 with
          | [] => { st with err := true, done := true }
          | structEq :: rest =>
            let ok := structEq > 0 || (typesEq > 0 && typeSort == 0)
            { st with stack := (if ok then 1 else 0) :: rest }
    | 8 =>
      match st.stack with
      | [] => { st with err := true, done := true }
      | expected :: s1 =>
        match s1 with
        | [] => { st with err := true, done := true }
        | actual :: rest =>
          if actual == expected then
            { st with stack := rest }
          else
            { st with err := true, done := true }
    | _ => { st with err := true, done := true }

/-- Run a bytecode byte stream from `st`, returning the final `VMState` (0 axioms). -/
def runBytesFrom (st : VMState) (bytes : List Nat) : VMState :=
  if st.done || st.err then
    st
  else
    match bytes with
    | [] => st
    | op :: tail =>
      match tail with
      | [] => { st with err := true, done := true }
      | arg :: rest => runBytesFrom (stepBytecode st op arg) rest

/-- Run a bytecode byte stream and return exit code `0` on success, `1` on error (0 axioms). -/
def runBytecodeBytes (bytes : List Nat) : Nat :=
  let final := runBytesFrom {} bytes
  if final.err then 1 else 0

/-- Compile any `Level` AST into bytecode instructions evaluating `Level.eval val l` (0 axioms). -/
def compileLevelToBytecode (val : Nat → Nat) : Level → List Instr
  | .zero => [.push 0]
  | .succ inner => compileLevelToBytecode val inner ++ [.levelSucc]
  | .max l1 l2 => compileLevelToBytecode val l1 ++ compileLevelToBytecode val l2 ++ [.levelMax]
  | .imax l1 l2 => compileLevelToBytecode val l1 ++ compileLevelToBytecode val l2 ++ [.levelIMax]
  | .param id => [.push (val id)]

/-- Positive bytecode test: `imax 3 0 = 0` and `imax 3 2 = 3`. -/
def progValidLevelIMax : List Instr :=
  [ .push 3, .push 0, .levelIMax, .push 0, .assertEq
  , .push 3, .push 2, .levelIMax, .push 3, .assertEq
  , .halt
  ]

/-- Positive bytecode test: valid `Env.addDecl` commit and `False -> Type` large elim. -/
def progValidEnvAndInd : List Instr :=
  [ .push 1, .push 1, .push 2, .push 1, .push 3, .envCanCommit, .push 1, .assertEq
  , .push 1, .push 0, .push 0, .push 1, .indLargeElim, .push 1, .assertEq
  , .halt
  ]

/-- Positive bytecode test: `Prop` proof irrelevance accepted and `Type` irrelevance rejected. -/
def progValidProofIrrel : List Instr :=
  [ .push 0, .push 1, .push 0, .proofIrrel, .push 1, .assertEq
  , .push 0, .push 1, .push 1, .proofIrrel, .push 0, .assertEq
  , .halt
  ]

/-- Adversarial negative bytecode test: asserting a duplicate commit succeeds must fail (`1`). -/
def progRejectDupCommit : List Instr :=
  [ .push 3, .push 1, .push 2, .push 2, .push 3, .envCanCommit, .push 1, .assertEq
  , .halt
  ]

/-- Adversarial negative bytecode test: asserting `Or -> Type` large elim succeeds must fail (`1`). -/
def progRejectUnsoundLargeElim : List Instr :=
  [ .push 1, .push 2, .push 0, .push 1, .indLargeElim, .push 1, .assertEq
  , .halt
  ]

/-- Adversarial negative bytecode test: stack underflow on `levelMax` must fail (`1`). -/
def progRejectStackUnderflow : List Instr :=
  [ .push 2, .levelMax, .halt ]

end Bytecode

end Titanium.Kernel