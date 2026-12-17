import Titanium.Kernel.TypeCheck

namespace Titanium.Kernel.ExprArena

/-- Flat arena node storing expression structure, inferred type summary, and WHNF summary (0 axioms). -/
structure ArenaNode where
  tag : Nat
  a : Nat
  b : Nat
  c : Nat
  valid : Bool
  tyKind : Nat
  tyVal : Nat
  tyCodKind : Nat
  tyCodVal : Nat
  whnfTag : Nat
  whnfA : Nat
  scope : Nat
  deriving BEq, Repr

/-- Default invalid node returned on out-of-bounds reads. -/
def emptyNode : ArenaNode :=
  { tag := 0, a := 0, b := 0, c := 0, valid := false
  , tyKind := 0, tyVal := 0, tyCodKind := 0, tyCodVal := 0
  , whnfTag := 0, whnfA := 0, scope := 0 }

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

/-- Canonical `(tyKind, tyVal)` for a type node ID `tyId`. -/
def typeOfTypeNode (nodes : List ArenaNode) (tyId : Nat) : Nat × Nat :=
  let n := arenaGet nodes tyId
  if n.whnfTag == 0 then
    (0, n.whnfA)
  else
    (1, tyId)

/-- Shallow structural/WHNF equality on closed/atomic arena node IDs. -/
def nodeShallowEq (nodes : List ArenaNode) (id1 id2 : Nat) : Bool :=
  if id1 == id2 then
    true
  else
    let n1 := arenaGet nodes id1
    let n2 := arenaGet nodes id2
    (n1.whnfTag == 0 && n2.whnfTag == 0 && n1.whnfA == n2.whnfA) ||
      (n1.tag == 2 && n2.tag == 2 && n1.a == n2.a)

/-- Domain type `domId` matches `arg`'s canonical type (`Sort`, `NodeRef`, or `LamPi`). -/
def domMatchesType (nodes : List ArenaNode) (domId : Nat) (arg : ArenaNode) : Bool :=
  let domN := arenaGet nodes domId
  if domN.whnfTag == 0 then
    (arg.tyKind == 0 && arg.tyVal == domN.whnfA) ||
      (arg.tyKind == 1 &&
       (arenaGet nodes arg.tyVal).whnfTag == 0 &&
       (arenaGet nodes arg.tyVal).whnfA == domN.whnfA)
  else if domN.tag == 5 then
    if arg.tyKind == 1 then
      arg.tyVal == domId ||
        (let atN := arenaGet nodes arg.tyVal
         atN.tag == 5 && nodeShallowEq nodes domN.a atN.a && nodeShallowEq nodes domN.b atN.b)
    else if arg.tyKind == 2 then
      nodeShallowEq nodes domN.a arg.tyVal &&
        (let domCod := arenaGet nodes domN.b
         if domCod.whnfTag == 0 then
           arg.tyCodKind == 0 && arg.tyCodVal == domCod.whnfA
         else
           arg.tyCodKind == 1 && nodeShallowEq nodes domN.b arg.tyCodVal)
    else
      false
  else
    arg.tyKind == 1 && nodeShallowEq nodes domId arg.tyVal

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
  | checkHasType (tyNode valNode : Nat)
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
  | .checkHasType tyNode valNode => [8, tyNode % 256, valNode % 256, 0]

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

private def mkCheckedNode (nodes : List ArenaNode) (ctx scopeParents scopeDoms consts : List Nat)
    (curScope tag a b c : Nat) : ArenaNode :=
  let id := nodes.length
  match tag with
  | 0 =>
    { tag := 0, a := a, b := 0, c := 0, valid := true
    , tyKind := 0, tyVal := a + 1, tyCodKind := 0, tyCodVal := 0
    , whnfTag := 0, whnfA := a, scope := curScope }
  | 1 =>
    match ctxGetOpt ctx a with
    | none => emptyNode
    | some tyId =>
      let n := arenaGet nodes tyId
      let tv := typeOfTypeNode nodes tyId
      { tag := 1, a := a, b := 0, c := 0, valid := n.valid
      , tyKind := tv.1, tyVal := tv.2, tyCodKind := 0, tyCodVal := 0
      , whnfTag := 1, whnfA := a, scope := curScope }
  | 2 =>
    if a < consts.length then
      let tyId := natGet consts a 256
      if tyId < id then
        let n := arenaGet nodes tyId
        if n.valid then
          let tv := typeOfTypeNode nodes tyId
          { tag := 2, a := a, b := 0, c := 0, valid := true
          , tyKind := tv.1, tyVal := tv.2, tyCodKind := 0, tyCodVal := 0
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
         scopeAccessible fnN.scope curScope && scopeAccessible argN.scope curScope then
        let (wt, wa) :=
          if fnN.tag == 4 then
            let bodyN := arenaGet nodes fnN.b
            if bodyN.tag == 1 && bodyN.a == 0 then
              (argN.whnfTag, argN.whnfA)
            else
              (bodyN.whnfTag, bodyN.whnfA)
          else
            (3, a)
        if fnN.tyKind == 1 then
          let piN := arenaGet nodes fnN.tyVal
          if piN.tag == 5 && domMatchesType nodes piN.a argN then
            let codN := arenaGet nodes piN.b
            if codN.tag == 1 && codN.a == 0 then
              let (rk, rv) := if argN.whnfTag == 0 then (0, argN.whnfA) else (1, b)
              { tag := 3, a := a, b := b, c := 0, valid := true
              , tyKind := rk, tyVal := rv, tyCodKind := 0, tyCodVal := 0
              , whnfTag := wt, whnfA := wa, scope := curScope }
            else if codN.whnfTag == 0 then
              { tag := 3, a := a, b := b, c := 0, valid := true
              , tyKind := 0, tyVal := codN.whnfA, tyCodKind := 0, tyCodVal := 0
              , whnfTag := wt, whnfA := wa, scope := curScope }
            else if codN.scope == 0 then
              { tag := 3, a := a, b := b, c := 0, valid := true
              , tyKind := 1, tyVal := piN.b, tyCodKind := 0, tyCodVal := 0
              , whnfTag := wt, whnfA := wa, scope := curScope }
            else
              emptyNode
          else
            emptyNode
        else if fnN.tyKind == 2 then
          if domMatchesType nodes fnN.tyVal argN then
            if fnN.tyCodKind == 0 then
              { tag := 3, a := a, b := b, c := 0, valid := true
              , tyKind := 0, tyVal := fnN.tyCodVal, tyCodKind := 0, tyCodVal := 0
              , whnfTag := wt, whnfA := wa, scope := curScope }
            else if fnN.tyCodKind == 1 then
              let codN := arenaGet nodes fnN.tyCodVal
              if codN.tag == 1 && codN.a == 0 then
                let (rk, rv) := if argN.whnfTag == 0 then (0, argN.whnfA) else (1, b)
                { tag := 3, a := a, b := b, c := 0, valid := true
                , tyKind := rk, tyVal := rv, tyCodKind := 0, tyCodVal := 0
                , whnfTag := wt, whnfA := wa, scope := curScope }
              else if codN.whnfTag == 0 then
                { tag := 3, a := a, b := b, c := 0, valid := true
                , tyKind := 0, tyVal := codN.whnfA, tyCodKind := 0, tyCodVal := 0
                , whnfTag := wt, whnfA := wa, scope := curScope }
              else if codN.scope == 0 then
                { tag := 3, a := a, b := b, c := 0, valid := true
                , tyKind := 1, tyVal := fnN.tyCodVal, tyCodKind := 0, tyCodVal := 0
                , whnfTag := wt, whnfA := wa, scope := curScope }
              else
                emptyNode
            else if fnN.tyCodKind == 2 then
              let innerLam := arenaGet nodes fnN.tyCodVal
              if innerLam.valid && innerLam.tyKind == 2 then
                { tag := 3, a := a, b := b, c := 0, valid := true
                , tyKind := 2, tyVal := innerLam.tyVal
                , tyCodKind := innerLam.tyCodKind, tyCodVal := innerLam.tyCodVal
                , whnfTag := wt, whnfA := wa, scope := curScope }
              else
                emptyNode
            else
              emptyNode
          else
            emptyNode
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
      if domN.valid && bodyN.valid && domN.tyKind == 0 &&
         scopeAccessible domN.scope curScope &&
         bodyScopeValid scopeParents scopeDoms bodyN.scope curScope a then
        let cv := if bodyN.tyKind == 2 then b else bodyN.tyVal
        { tag := 4, a := a, b := b, c := 0, valid := true
        , tyKind := 2, tyVal := a, tyCodKind := bodyN.tyKind, tyCodVal := cv
        , whnfTag := 4, whnfA := a, scope := curScope }
      else
        emptyNode
    else
      emptyNode
  | 5 =>
    if a < id && b < id then
      let domN := arenaGet nodes a
      let bodyN := arenaGet nodes b
      if domN.valid && bodyN.valid && domN.tyKind == 0 && bodyN.tyKind == 0 &&
         scopeAccessible domN.scope curScope &&
         bodyScopeValid scopeParents scopeDoms bodyN.scope curScope a then
        let imax := if bodyN.tyVal == 0 then 0 else Nat.max domN.tyVal bodyN.tyVal
        { tag := 5, a := a, b := b, c := 0, valid := true
        , tyKind := 0, tyVal := imax, tyCodKind := 0, tyCodVal := 0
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
      if tyN.valid && valN.valid && bodyN.valid && tyN.tyKind == 0 &&
         scopeAccessible tyN.scope curScope && scopeAccessible valN.scope curScope &&
         bodyScopeValid scopeParents scopeDoms bodyN.scope curScope a &&
         domMatchesType nodes a valN then
        let (wt, wa) :=
          if bodyN.tag == 1 && bodyN.a == 0 then
            (valN.whnfTag, valN.whnfA)
          else
            (bodyN.whnfTag, bodyN.whnfA)
        if bodyN.tyKind == 0 then
          { tag := 6, a := a, b := b, c := c, valid := true
          , tyKind := 0, tyVal := bodyN.tyVal, tyCodKind := 0, tyCodVal := 0
          , whnfTag := wt, whnfA := wa, scope := curScope }
        else if bodyN.tyKind == 1 then
          let btN := arenaGet nodes bodyN.tyVal
          if btN.tag == 1 && btN.a == 0 then
            let (rk, rv) := if valN.whnfTag == 0 then (0, valN.whnfA) else (1, b)
            { tag := 6, a := a, b := b, c := c, valid := true
            , tyKind := rk, tyVal := rv, tyCodKind := 0, tyCodVal := 0
            , whnfTag := wt, whnfA := wa, scope := curScope }
          else if btN.whnfTag == 0 then
            { tag := 6, a := a, b := b, c := c, valid := true
            , tyKind := 0, tyVal := btN.whnfA, tyCodKind := 0, tyCodVal := 0
            , whnfTag := wt, whnfA := wa, scope := curScope }
          else if btN.scope == 0 then
            { tag := 6, a := a, b := b, c := c, valid := true
            , tyKind := 1, tyVal := bodyN.tyVal, tyCodKind := 0, tyCodVal := 0
            , whnfTag := wt, whnfA := wa, scope := curScope }
          else
            emptyNode
        else if bodyN.tyKind == 2 && bodyN.scope == 0 then
          { tag := 6, a := a, b := b, c := c, valid := true
          , tyKind := 2, tyVal := bodyN.tyVal
          , tyCodKind := bodyN.tyCodKind, tyCodVal := bodyN.tyCodVal
          , whnfTag := wt, whnfA := wa, scope := curScope }
        else
          emptyNode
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
        if tyN.valid && tyN.tyKind == 0 && scopeAccessible tyN.scope st.curScope then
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
        let typeOk :=
          if b == 0 then
            n.tyKind == 0 && n.tyVal == c
          else if b == 5 then
            (n.tyKind == 1 && (arenaGet st.nodes n.tyVal).tag == 5 && (arenaGet st.nodes n.tyVal).a == c) ||
              (n.tyKind == 2 && n.tyVal == c)
          else
            n.tyKind == 1 && (arenaGet st.nodes n.tyVal).tag == b && (arenaGet st.nodes n.tyVal).a == c
        if n.valid && n.scope == 0 && typeOk then
          st
        else
          { st with err := true, done := true }
    | 7 =>
      if st.curScope != 0 || st.consts.length >= 64 || a >= st.nodes.length then
        { st with err := true, done := true }
      else
        let tyN := arenaGet st.nodes a
        if tyN.valid && tyN.tyKind == 0 && tyN.scope == 0 then
          { st with consts := natPush st.consts a }
        else
          { st with err := true, done := true }
    | 8 =>
      if a >= st.nodes.length || b >= st.nodes.length then
        { st with err := true, done := true }
      else
        let tyN := arenaGet st.nodes a
        let valN := arenaGet st.nodes b
        if tyN.valid && valN.valid && tyN.scope == 0 && valN.scope == 0 &&
           tyN.tyKind == 0 && domMatchesType st.nodes a valN then
          st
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

/-- Positive test: curried `Const 0 : Prop -> Prop -> Type 0` applied twice to `Const 1 : Prop` has type `Type 0` (`Sort 1`). -/
def progArenaCurriedConst : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .allocNode 0 1 0
  , .allocNode 5 0 1
  , .allocNode 5 0 2
  , .commitConst 3
  , .commitConst 0
  , .allocNode 2 0 0
  , .allocNode 2 1 0
  , .allocNode 3 4 5
  , .allocNode 3 6 5
  , .checkType 7 0 1
  , .halt
  ]

/-- Negative test: curried `Const 0 : Prop -> Prop -> Type 0` applied twice claiming `Prop` (`Sort 0`) must fail (`1`). -/
def progArenaRejectCurriedForge : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .allocNode 0 1 0
  , .allocNode 5 0 1
  , .allocNode 5 0 2
  , .commitConst 3
  , .commitConst 0
  , .allocNode 2 0 0
  , .allocNode 2 1 0
  , .allocNode 3 4 5
  , .allocNode 3 6 5
  , .checkType 7 0 0
  , .halt
  ]

/-- Positive test: higher-order `Const 0 : (Prop -> Prop) -> Prop` applied to `λ (p : Prop) => p` has type `Prop`. -/
def progArenaHigherOrder : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .pushCtx 0
  , .allocNode 0 0 0
  , .popCtx
  , .allocNode 5 0 1
  , .pushCtx 2
  , .allocNode 0 0 0
  , .popCtx
  , .allocNode 5 2 3
  , .commitConst 4
  , .allocNode 2 0 0
  , .pushCtx 0
  , .allocNode 1 0 0
  , .popCtx
  , .allocNode 4 0 6
  , .allocNode 3 5 7
  , .checkType 8 0 0
  , .halt
  ]

/-- Negative test: higher-order `Const 0 : (Prop -> Prop) -> Prop` applied to `λ (_ : Prop) => Type 0` must fail (`1`). -/
def progArenaRejectHigherOrderMismatch : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .pushCtx 0
  , .allocNode 0 0 0
  , .popCtx
  , .allocNode 5 0 1
  , .pushCtx 2
  , .allocNode 0 0 0
  , .popCtx
  , .allocNode 5 2 3
  , .commitConst 4
  , .allocNode 2 0 0
  , .pushCtx 0
  , .allocNode 0 1 0
  , .popCtx
  , .allocNode 4 0 6
  , .allocNode 3 5 7
  , .checkType 8 0 0
  , .halt
  ]

/-- Positive test: dependent `Const 0 : ∀ (A : Type 0), A` applied to `Prop` has type `Prop` (`Sort 0`). -/
def progArenaDepApp : List ArenaInstr :=
  [ .allocNode 0 1 0
  , .pushCtx 0
  , .allocNode 1 0 0
  , .popCtx
  , .allocNode 5 0 1
  , .commitConst 2
  , .allocNode 2 0 0
  , .allocNode 0 0 0
  , .allocNode 3 3 4
  , .checkType 5 0 0
  , .halt
  ]

/-- Positive test: `checkHasType` verifies `(λ (p : Prop) => p) : (Prop -> Prop)`. -/
def progArenaCheckHasType : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .allocNode 5 0 0
  , .pushCtx 0
  , .allocNode 1 0 0
  , .popCtx
  , .allocNode 4 0 2
  , .checkHasType 1 3
  , .halt
  ]

/-- Negative test: `checkHasType` rejects `(λ (p : Prop) => Type 0) : (Prop -> Prop)`. -/
def progArenaRejectCheckHasType : List ArenaInstr :=
  [ .allocNode 0 0 0
  , .allocNode 0 1 0
  , .allocNode 5 0 0
  , .pushCtx 0
  , .allocNode 0 1 0
  , .popCtx
  , .allocNode 4 0 3
  , .checkHasType 2 4
  , .halt
  ]

end Titanium.Kernel.ExprArena