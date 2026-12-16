import Titanium.Kernel.TypeCheck

namespace Titanium.Kernel.ExprArena

/-- Flat arena node storing expression structure, inferred type summary, and WHNF summary (0 axioms). -/
structure ArenaNode where
  tag : Nat
  a : Nat
  b : Nat
  c : Nat
  valid : Bool
  tyTag : Nat
  tyA : Nat
  tyB : Nat
  tyC : Nat
  whnfTag : Nat
  whnfA : Nat
  scope : Nat
  deriving BEq, Repr

/-- Default invalid node returned on out-of-bounds reads. -/
def emptyNode : ArenaNode :=
  { tag := 0, a := 0, b := 0, c := 0, valid := false
  , tyTag := 0, tyA := 0, tyB := 0, tyC := 0, whnfTag := 0, whnfA := 0, scope := 0 }

/-- Constructive 0-axiom lookup by allocation index `idx`. -/
def arenaGet (nodes : List ArenaNode) (idx : Nat) : ArenaNode :=
  match nodes with
  | [] => emptyNode
  | n :: rest =>
    match idx with
    | 0 => n
    | idx' + 1 => arenaGet rest idx'

/-- Constructive 0-axiom append-to-end allocation. -/
def arenaPush (nodes : List ArenaNode) (n : ArenaNode) : List ArenaNode :=
  match nodes with
  | [] => [n]
  | x :: rest => x :: arenaPush rest n

/-- Constructive 0-axiom local context lookup. -/
def ctxGetOpt (ctx : List Nat) (idx : Nat) : Option Nat :=
  match ctx with
  | [] => none
  | tyN :: rest =>
    match idx with
    | 0 => some tyN
    | idx' + 1 => ctxGetOpt rest idx'

def natGet (xs : List Nat) (idx : Nat) (default : Nat) : Nat :=
  match xs with
  | [] => default
  | x :: rest =>
    match idx with
    | 0 => x
    | idx' + 1 => natGet rest idx' default

/-- Constructive 0-axiom append-to-end for `Nat` lists. -/
def natPush (xs : List Nat) (v : Nat) : List Nat :=
  match xs with
  | [] => [v]
  | x :: rest => x :: natPush rest v

/-- A node is accessible in `curScope` if it is closed (`0`) or was checked in `curScope`. -/
def scopeAccessible (nodeScope curScope : Nat) : Bool :=
  nodeScope == 0 || nodeScope == curScope

/-- A binder body's scope must be either closed (`0`) or a direct child scope of `curScope`
    whose recorded domain equals `dom`. -/
def bodyScopeValid (scopeParents scopeDoms : List Nat) (bodyScope curScope dom : Nat) : Bool :=
  bodyScope == 0 ||
    (natGet scopeParents bodyScope 256 == curScope &&
     natGet scopeDoms bodyScope 256 == dom)

/-- Domain type matches `arg`'s type either structurally or via WHNF `Sort u`. -/
def domMatchesType (domN : ArenaNode) (tyTag tyA tyB : Nat) : Bool :=
  (domN.tag == tyTag && domN.a == tyA && domN.b == tyB) ||
    (domN.whnfTag == 0 && tyTag == 0 && domN.whnfA == tyA)

/-- Decode an arena node back into a `Titanium.Kernel.Expr` (0 axioms). -/
def arenaDecode (fuel : Nat) (nodes : List ArenaNode) (id : Nat) : Option Expr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let n := arenaGet nodes id
    if !n.valid then
      none
    else
      match n.tag with
      | 0 => some (.sort (Nat.rec .zero (fun _ acc => .succ acc) n.a))
      | 1 => some (.bvar n.a)
      | 2 => some (.const n.a [])
      | 3 =>
        match arenaDecode fuel' nodes n.a with
        | none => none
        | some fn =>
          match arenaDecode fuel' nodes n.b with
          | none => none
          | some arg => some (.app fn arg)
      | 4 =>
        match arenaDecode fuel' nodes n.a with
        | none => none
        | some dom =>
          match arenaDecode fuel' nodes n.b with
          | none => none
          | some body => some (.lam dom body)
      | 5 =>
        match arenaDecode fuel' nodes n.a with
        | none => none
        | some dom =>
          match arenaDecode fuel' nodes n.b with
          | none => none
          | some body => some (.forallE dom body)
      | 6 =>
        match arenaDecode fuel' nodes n.a with
        | none => none
        | some ty =>
          match arenaDecode fuel' nodes n.b with
          | none => none
          | some val =>
            match arenaDecode fuel' nodes n.c with
            | none => none
            | some body => some (.letE ty val body)
      | _ => none

/-- Fixed-width 4-byte `TEBC v1` instruction set for the flat `Expr` arena checker. -/
inductive ArenaInstr where
  | halt
  | allocNode (tag a b : Nat)
  | allocLet (ty val body : Nat)
  | pushCtx (tyNode : Nat)
  | popCtx
  | checkWhnf (nodeId expTag expA : Nat)
  | checkType (nodeId expTyTag expTyA : Nat)
  | commitConst (tyNode : Nat)
  deriving BEq, Repr

/-- Encode a single `ArenaInstr` into 4 bytes `[op, a, b, c]` (0 axioms). -/
def encodeArenaInstr : ArenaInstr → List Nat
  | .halt => [0, 0, 0, 0]
  | .allocNode tag a b => [1, tag % 256, a % 256, b % 256]
  | .allocLet ty val body => [2, ty % 256, val % 256, body % 256]
  | .pushCtx tyNode => [3, tyNode % 256, 0, 0]
  | .popCtx => [4, 0, 0, 0]
  | .checkWhnf nodeId expTag expA => [5, nodeId % 256, expTag % 256, expA % 256]
  | .checkType nodeId expTyTag expTyA => [6, nodeId % 256, expTyTag % 256, expTyA % 256]
  | .commitConst tyNode => [7, tyNode % 256, 0, 0]

/-- Encode an arena program into a flat byte list (0 axioms). -/
def encodeArenaProgram : List ArenaInstr → List Nat
  | [] => []
  | i :: rest => encodeArenaInstr i ++ encodeArenaProgram rest

/-- Constructive flat `Expr` arena VM state (bounded max 256 nodes, max 16 context entries). -/
structure ExprArenaState where
  nodes : List ArenaNode := []
  ctx : List Nat := []
  curScope : Nat := 0
  nextScope : Nat := 0
  ctxScopes : List Nat := []
  scopeParents : List Nat := [0]
  scopeDoms : List Nat := [256]
  consts : List Nat := []
  err : Bool := false
  done : Bool := false
  deriving BEq, Repr

private def typeSummaryOfNode (nodes : List ArenaNode) (n : ArenaNode) : Nat × Nat × Nat × Nat :=
  if n.whnfTag == 0 then
    (0, n.whnfA, 0, 0)
  else if n.tag == 5 then
    let codN := arenaGet nodes n.b
    (5, n.a, codN.tag, codN.a)
  else
    (n.tag, n.a, n.b, n.c)

private def mkCheckedNode (nodes : List ArenaNode) (ctx scopeParents scopeDoms consts : List Nat)
    (curScope tag a b c : Nat) : ArenaNode :=
  let id := nodes.length
  match tag with
  | 0 =>
    { tag := 0, a := a, b := 0, c := 0, valid := true
    , tyTag := 0, tyA := a + 1, tyB := 0, tyC := 0, whnfTag := 0, whnfA := a, scope := curScope }
  | 1 =>
    match ctxGetOpt ctx a with
    | none => emptyNode
    | some tyN =>
      let n := arenaGet nodes tyN
      let ts := typeSummaryOfNode nodes n
      { tag := 1, a := a, b := 0, c := 0, valid := n.valid
      , tyTag := ts.1, tyA := ts.2.1, tyB := ts.2.2.1, tyC := ts.2.2.2
      , whnfTag := 1, whnfA := a, scope := curScope }
  | 2 =>
    if a < consts.length then
      let tyId := natGet consts a 256
      if tyId < id then
        let n := arenaGet nodes tyId
        if n.valid then
          let ts := typeSummaryOfNode nodes n
          { tag := 2, a := a, b := 0, c := 0, valid := true
          , tyTag := ts.1, tyA := ts.2.1, tyB := ts.2.2.1, tyC := ts.2.2.2
          , whnfTag := 2, whnfA := a, scope := curScope }
        else
          emptyNode
      else
        emptyNode
    else
      emptyNode
  | 3 =>
    if a < id && b < id then
      let fnN := arenaGet nodes a
      let argN := arenaGet nodes b
      if fnN.valid && argN.valid &&
         scopeAccessible fnN.scope curScope && scopeAccessible argN.scope curScope &&
         fnN.tyTag == 5 then
        let domN := arenaGet nodes fnN.tyA
        if domMatchesType domN argN.tyTag argN.tyA argN.tyB then
          let (wt, wa) :=
            if fnN.tag == 4 then
              let bodyN := arenaGet nodes fnN.b
              if bodyN.tag == 1 && bodyN.a == 0 then
                (argN.whnfTag, argN.whnfA)
              else
                (bodyN.whnfTag, bodyN.whnfA)
            else
              (3, a)
          { tag := 3, a := a, b := b, c := 0, valid := true
          , tyTag := fnN.tyB, tyA := fnN.tyC, tyB := 0, tyC := 0
          , whnfTag := wt, whnfA := wa, scope := curScope }
        else
          emptyNode
      else
        emptyNode
    else
      emptyNode
  | 4 =>
    if a < id && b < id then
      let domN := arenaGet nodes a
      let bodyN := arenaGet nodes b
      if domN.valid && bodyN.valid && domN.tyTag == 0 &&
         scopeAccessible domN.scope curScope &&
         bodyScopeValid scopeParents scopeDoms bodyN.scope curScope a then
        { tag := 4, a := a, b := b, c := 0, valid := true
        , tyTag := 5, tyA := a, tyB := bodyN.tyTag, tyC := bodyN.tyA
        , whnfTag := 4, whnfA := a, scope := curScope }
      else
        emptyNode
    else
      emptyNode
  | 5 =>
    if a < id && b < id then
      let domN := arenaGet nodes a
      let bodyN := arenaGet nodes b
      if domN.valid && bodyN.valid && domN.tyTag == 0 && bodyN.tyTag == 0 &&
         scopeAccessible domN.scope curScope &&
         bodyScopeValid scopeParents scopeDoms bodyN.scope curScope a then
        let imax := if bodyN.tyA == 0 then 0 else Nat.max domN.tyA bodyN.tyA
        { tag := 5, a := a, b := b, c := 0, valid := true
        , tyTag := 0, tyA := imax, tyB := 0, tyC := 0
        , whnfTag := 5, whnfA := a, scope := curScope }
      else
        emptyNode
    else
      emptyNode
  | 6 =>
    if a < id && b < id && c < id then
      let tyN := arenaGet nodes a
      let valN := arenaGet nodes b
      let bodyN := arenaGet nodes c
      if tyN.valid && valN.valid && bodyN.valid && tyN.tyTag == 0 &&
         scopeAccessible tyN.scope curScope && scopeAccessible valN.scope curScope &&
         bodyScopeValid scopeParents scopeDoms bodyN.scope curScope a &&
         domMatchesType tyN valN.tyTag valN.tyA valN.tyB then
        let (wt, wa) :=
          if bodyN.tag == 1 && bodyN.a == 0 then
            (valN.whnfTag, valN.whnfA)
          else
            (bodyN.whnfTag, bodyN.whnfA)
        { tag := 6, a := a, b := b, c := c, valid := true
        , tyTag := bodyN.tyTag, tyA := bodyN.tyA, tyB := bodyN.tyB, tyC := bodyN.tyC
        , whnfTag := wt, whnfA := wa, scope := curScope }
      else
        emptyNode
    else
      emptyNode
  | _ => emptyNode

/-- Execute one 4-byte instruction `(op, a, b, c)` on `ExprArenaState` (0 axioms). -/
def stepArena (st : ExprArenaState) (op a b c : Nat) : ExprArenaState :=
  if st.done || st.err then
    st
  else
    match op with
    | 0 => { st with done := true }
    | 1 =>
      if st.nodes.length >= 256 then
        { st with err := true, done := true }
      else
        let node := mkCheckedNode st.nodes st.ctx st.scopeParents st.scopeDoms st.consts st.curScope a b c 0
        { st with nodes := arenaPush st.nodes node }
    | 2 =>
      if st.nodes.length >= 256 then
        { st with err := true, done := true }
      else
        let node := mkCheckedNode st.nodes st.ctx st.scopeParents st.scopeDoms st.consts st.curScope 6 a b c
        { st with nodes := arenaPush st.nodes node }
    | 3 =>
      if st.ctx.length >= 16 || st.nextScope >= 255 || a >= st.nodes.length then
        { st with err := true, done := true }
      else
        let tyN := arenaGet st.nodes a
        if tyN.valid && tyN.tyTag == 0 && scopeAccessible tyN.scope st.curScope then
          let newSc := st.nextScope + 1
          { st with
            ctx := a :: st.ctx
            ctxScopes := st.curScope :: st.ctxScopes
            scopeParents := natPush st.scopeParents st.curScope
            scopeDoms := natPush st.scopeDoms a
            curScope := newSc
            nextScope := newSc }
        else
          { st with err := true, done := true }
    | 4 =>
      match st.ctx with
      | [] => { st with err := true, done := true }
      | _ :: rest =>
        match st.ctxScopes with
        | [] => { st with err := true, done := true }
        | prevSc :: restSc =>
          { st with ctx := rest, ctxScopes := restSc, curScope := prevSc }
    | 5 =>
      if a >= st.nodes.length then
        { st with err := true, done := true }
      else
        let n := arenaGet st.nodes a
        if n.valid && n.scope == 0 && n.whnfTag == b && n.whnfA == c then
          st
        else
          { st with err := true, done := true }
    | 6 =>
      if a >= st.nodes.length then
        { st with err := true, done := true }
      else
        let n := arenaGet st.nodes a
        if n.valid && n.scope == 0 && n.tyTag == b && n.tyA == c then
          st
        else
          { st with err := true, done := true }
    | 7 =>
      if st.curScope != 0 || st.consts.length >= 64 || a >= st.nodes.length then
        { st with err := true, done := true }
      else
        let tyN := arenaGet st.nodes a
        if tyN.valid && tyN.tyTag == 0 && tyN.scope == 0 then
          { st with consts := natPush st.consts a }
        else
          { st with err := true, done := true }
    | _ => { st with err := true, done := true }

/-- Run a 4-byte aligned arena bytecode stream from `st` (0 axioms, explicit single-level matches). -/
def runArenaFrom (st : ExprArenaState) (bytes : List Nat) : ExprArenaState :=
  if st.done || st.err then
    st
  else
    match bytes with
    | [] => st
    | op :: r1 =>
      match r1 with
      | [] => { st with err := true, done := true }
      | a :: r2 =>
        match r2 with
        | [] => { st with err := true, done := true }
        | b :: r3 =>
          match r3 with
          | [] => { st with err := true, done := true }
          | c :: rest => runArenaFrom (stepArena st op a b c) rest

/-- Run a 4-byte arena bytecode stream and return `0` on success, `1` on error (0 axioms). -/
def runArenaBytes (bytes : List Nat) : Nat :=
  let final := runArenaFrom {} bytes
  if final.err then 1 else 0

/-- Positive test: `Sort 0 : Sort 1`. -/
def progArenaSort0 : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .checkType 0 0 1
  , .halt
  ]

/-- Positive test: impredicative `∀ (_ : Type 0) (p : Prop), p : Prop`. -/
def progArenaImpredProp : List ArenaInstr :=
  [ .allocNode 0 1 0
  , .pushCtx 0
  , .allocNode 0 0 0
  , .pushCtx 1
  , .allocNode 1 0 0
  , .popCtx
  , .allocNode 5 1 2
  , .popCtx
  , .allocNode 5 0 3
  , .checkType 4 0 0
  , .halt
  ]

/-- Positive test: `(λ (x : Type 0) => x) Prop` WHNF = `Sort 0` and type = `Sort 1`. -/
def progArenaBetaId : List ArenaInstr :=
  [ .allocNode 0 1 0
  , .pushCtx 0
  , .allocNode 1 0 0
  , .popCtx
  , .allocNode 4 0 1
  , .allocNode 0 0 0
  , .allocNode 3 2 3
  , .checkWhnf 4 0 0
  , .checkType 4 0 1
  , .halt
  ]

/-- Positive test: `let x : Type 0 := Prop in x` WHNF = `Sort 0` and type = `Sort 1`. -/
def progArenaZetaLet : List ArenaInstr :=
  [ .allocNode 0 1 0
  , .allocNode 0 0 0
  , .pushCtx 0
  , .allocNode 1 0 0
  , .popCtx
  , .allocLet 0 1 2
  , .checkWhnf 3 0 0
  , .checkType 3 0 1
  , .halt
  ]

/-- Negative test: applying non-function `Prop Prop` must fail (`1`). -/
def progArenaRejectNonFnApp : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .allocNode 3 0 0
  , .checkType 1 0 1
  , .halt
  ]

/-- Negative test: `(λ (x : Prop) => x) Type 0` domain mismatch must fail (`1`). -/
def progArenaRejectDomMismatch : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .pushCtx 0
  , .allocNode 1 0 0
  , .popCtx
  , .allocNode 4 0 1
  , .allocNode 0 1 0
  , .allocNode 3 2 3
  , .checkType 4 0 0
  , .halt
  ]

/-- Negative test: unbound `bvar 0` in empty ctx must fail (`1`). -/
def progArenaRejectUnboundBVar : List ArenaInstr :=
  [ .allocNode 1 0 0
  , .checkType 0 0 0
  , .halt
  ]

/-- Positive test: WHNF domain matching `(λ (x : ((λ T : Type 1 => T) Type 0)) => x) Prop`. -/
def progArenaWhnfDomBeta : List ArenaInstr :=
  [ .allocNode 0 2 0
  , .pushCtx 0
  , .allocNode 1 0 0
  , .popCtx
  , .allocNode 4 0 1
  , .allocNode 0 1 0
  , .allocNode 3 2 3
  , .pushCtx 4
  , .allocNode 1 0 0
  , .popCtx
  , .allocNode 4 4 5
  , .allocNode 0 0 0
  , .allocNode 3 6 7
  , .checkWhnf 8 0 0
  , .checkType 8 0 1
  , .halt
  ]

/-- Positive test: commit `Const 0 : Prop -> Prop` and `Const 1 : Prop`, then check `App (Const 0) (Const 1) : Prop`. -/
def progArenaConstApp : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .pushCtx 0
  , .allocNode 0 0 0
  , .popCtx
  , .allocNode 5 0 1
  , .commitConst 2
  , .commitConst 0
  , .allocNode 2 0 0
  , .allocNode 2 1 0
  , .allocNode 3 3 4
  , .checkType 5 0 0
  , .halt
  ]

/-- Negative test: binder-type forging (`pushCtx Prop`, `bvar 0`, `popCtx`, `Lam Type0 (bvar 0)`) must fail (`1`). -/
def progArenaRejectBinderForge : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .pushCtx 0
  , .allocNode 1 0 0
  , .popCtx
  , .allocNode 0 1 0
  , .allocNode 4 2 1
  , .checkType 3 5 2
  , .halt
  ]

/-- Negative test: escaped `bvar 0` used after `popCtx` must fail (`1`). -/
def progArenaRejectEscapedBVar : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .pushCtx 0
  , .allocNode 1 0 0
  , .popCtx
  , .checkType 1 0 0
  , .halt
  ]

end Titanium.Kernel.ExprArena