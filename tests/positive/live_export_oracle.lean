import Lean
open Lean

def myPropId : Prop → Prop := fun p => p
axiom myAxiomP : Prop
axiom myAxiomF : Prop → Prop
def myConstApp : Prop := myAxiomF myAxiomP
axiom myDepAx : (A : Type) → A
def myDepApp : Prop := myDepAx Prop
def myLet : Type := let x : Type := Prop; x
def myK : Prop → Prop → Prop := fun p _ => p
def mySecond : Prop → Prop → Prop := fun _ q => q
def myPolyId : (A : Type) → A → A := fun _ x => x
theorem myPolyIdProp : (P : Prop) → P → P := fun _ h => h

structure EmitSt where
  nextN : Nat := 1
  nextU : Nat := 1
  nextE : Nat := 1
  names : List (Name × Nat) := []
  univs : List (Level × Nat) := [(.zero, 0)]
  exprs : List (Expr × Nat) := []
  lines : List String := ["0.1.0", "#QUOT"]

abbrev EmitM := StateT EmitSt IO

def emitName (nm : Name) : EmitM Nat := do
  let st ← get
  match st.names.find? (fun p => p.1 == nm) with
  | some (_, id) => pure id
  | none =>
    match nm with
    | .anonymous => pure 0
    | .str p s =>
      let pid ← emitName p
      let st' ← get
      let id := st'.nextN
      set { st' with
        nextN := id + 1
        names := (nm, id) :: st'.names
        lines := st'.lines ++ [s!"{id} #NS {pid} {s}"] }
      pure id
    | .num p k =>
      let pid ← emitName p
      let st' ← get
      let id := st'.nextN
      set { st' with
        nextN := id + 1
        names := (nm, id) :: st'.names
        lines := st'.lines ++ [s!"{id} #NI {pid} {k}"] }
      pure id

def emitLevel (l : Level) : EmitM Nat := do
  let st ← get
  match st.univs.find? (fun p => p.1 == l) with
  | some (_, id) => pure id
  | none =>
    match l with
    | .zero => pure 0
    | .succ inner =>
      let u ← emitLevel inner
      let st' ← get
      let id := st'.nextU
      set { st' with
        nextU := id + 1
        univs := (l, id) :: st'.univs
        lines := st'.lines ++ [s!"{id} #US {u}"] }
      pure id
    | _ => throw <| IO.userError s!"unsupported level {l}"

def emitBinderTag : BinderInfo → String
  | .default => "#BD"
  | .implicit => "#BI"
  | .strictImplicit => "#BS"
  | .instImplicit => "#BC"

partial def emitExpr (e : Expr) : EmitM Nat := do
  let st ← get
  match st.exprs.find? (fun p => p.1 == e) with
  | some (_, id) => pure id
  | none =>
    match e with
    | .bvar idx =>
      let id := st.nextE
      set { st with nextE := id + 1, exprs := (e, id) :: st.exprs, lines := st.lines ++ [s!"{id} #EV {idx}"] }
      pure id
    | .sort l =>
      let u ← emitLevel l
      let st' ← get
      let id := st'.nextE
      set { st' with nextE := id + 1, exprs := (e, id) :: st'.exprs, lines := st'.lines ++ [s!"{id} #ES {u}"] }
      pure id
    | .const nm _ =>
      let nid ← emitName nm
      let st' ← get
      let id := st'.nextE
      set { st' with nextE := id + 1, exprs := (e, id) :: st'.exprs, lines := st'.lines ++ [s!"{id} #EC {nid}"] }
      pure id
    | .app f a =>
      let fid ← emitExpr f
      let aid ← emitExpr a
      let st' ← get
      let id := st'.nextE
      set { st' with nextE := id + 1, exprs := (e, id) :: st'.exprs, lines := st'.lines ++ [s!"{id} #EA {fid} {aid}"] }
      pure id
    | .lam nm dom body bi =>
      let nid ← emitName nm
      let did ← emitExpr dom
      let bid ← emitExpr body
      let st' ← get
      let id := st'.nextE
      set { st' with
        nextE := id + 1
        exprs := (e, id) :: st'.exprs
        lines := st'.lines ++ [s!"{id} #EL {emitBinderTag bi} {nid} {did} {bid}"] }
      pure id
    | .forallE nm dom body bi =>
      let nid ← emitName nm
      let did ← emitExpr dom
      let bid ← emitExpr body
      let st' ← get
      let id := st'.nextE
      set { st' with
        nextE := id + 1
        exprs := (e, id) :: st'.exprs
        lines := st'.lines ++ [s!"{id} #EP {emitBinderTag bi} {nid} {did} {bid}"] }
      pure id
    | .letE nm ty val body _ =>
      let nid ← emitName nm
      let tid ← emitExpr ty
      let vid ← emitExpr val
      let bid ← emitExpr body
      let st' ← get
      let id := st'.nextE
      set { st' with
        nextE := id + 1
        exprs := (e, id) :: st'.exprs
        lines := st'.lines ++ [s!"{id} #EZ {nid} {tid} {vid} {bid}"] }
      pure id
    | _ => throw <| IO.userError "unsupported expr in live_export_oracle"

#eval show MetaM Unit from do
  let env ← getEnv
  let decls : List Name :=
    [`myPropId, `myAxiomP, `myAxiomF, `myConstApp, `myDepAx, `myDepApp, `myLet,
     `myK, `mySecond, `myPolyId, `myPolyIdProp]
  let (_, st) ← (do
    for nm in decls do
      match env.find? nm with
      | none => throw <| IO.userError s!"missing decl {nm}"
      | some (.axiomInfo ai) =>
        let nid ← emitName nm
        let tid ← emitExpr ai.type
        modify fun (s : EmitSt) => { s with lines := s.lines ++ [s!"#AX {nid} {tid}"] }
      | some (.defnInfo di) =>
        let nid ← emitName nm
        let tid ← emitExpr di.type
        let vid ← emitExpr di.value
        modify fun (s : EmitSt) => { s with lines := s.lines ++ [s!"#DEF {nid} {tid} {vid}"] }
      | some (.thmInfo ti) =>
        let nid ← emitName nm
        let tid ← emitExpr ti.type
        let vid ← emitExpr ti.value
        modify fun (s : EmitSt) => { s with lines := s.lines ++ [s!"#DEF {nid} {tid} {vid}"] }
      | some _ => throw <| IO.userError s!"unexpected decl kind {nm}"
  ).run {}
  for line in st.lines do
    IO.println line
