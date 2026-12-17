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

-- v0.3.0: universe polymorphism (#UP, #UM, #UIM, polymorphic #AX/#DEF/#EC)
axiom myUnivAx.{u} : Sort u
axiom myUnivMaxAx.{u} : Sort (max u 1)
axiom myUnivImaxAx.{u} : Sort (imax 1 u)
def myUnivSortId.{u} : Sort (u + 1) := Sort u
def myUnivInst : Type 1 := myUnivSortId.{1}

-- v0.3.0: delta type aliases
def myAliasProp : Type := Prop
axiom myAliasP : myAliasProp
def myAliasFn : myAliasProp := myAxiomP → myAxiomP
theorem myAliasId : myAliasFn := fun h => h

-- v0.3.0: 0-param inductives & structures (#IND)
inductive MyEmpty : Type
inductive MyUnit : Type
  | unit : MyUnit
inductive MyBool : Type
  | false : MyBool
  | true : MyBool
structure MyPair where
  fst : MyBool
  snd : MyBool
structure MyAndProp : Prop where
  left : myAxiomP
  right : myAxiomP

axiom myPairVal : MyPair
axiom myAndVal : MyAndProp

-- v0.4.0: multi-binder (3+ binders), multi-universe {u, v}, parameterized inductive, beta+zeta reduction
def myCompose3.{u, v, w} (α : Type u) (β : Type v) (γ : Type w) (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)

def myPairType.{u, v} (α : Sort u) (β : Sort v) : Sort (imax (imax u v) v) :=
  (α → β) → β

inductive MyOption (α : Type) : Type
  | none : MyOption α
  | some : α → MyOption α

def myBetaZeta : MyBool :=
  (fun (x : MyBool) => let y : MyBool := x; y) MyBool.true

def myRecIota : MyBool.rec (motive := fun _ => Type) MyBool (MyBool → MyBool) MyBool.false :=
  MyBool.true

-- Add genuine kernel Expr.proj and Expr.lit (.natVal 42) checked by Lean 4 kernel
#eval show MetaM Unit from do
  Lean.addDecl (.defnDecl {
    name := `myPairFst
    levelParams := []
    type := .const `MyBool []
    value := .proj `MyPair 0 (.const `myPairVal [])
    hints := .abbrev
    safety := .safe
  })
  Lean.addDecl (.thmDecl {
    name := `myAndLeft
    levelParams := []
    type := .const `myAxiomP []
    value := .proj `MyAndProp 0 (.const `myAndVal [])
  })
  Lean.addDecl (.defnDecl {
    name := `myNat42
    levelParams := []
    type := .const `Nat []
    value := .lit (.natVal 42)
    hints := .abbrev
    safety := .safe
  })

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
    | .max a b =>
      let u1 ← emitLevel a
      let u2 ← emitLevel b
      let st' ← get
      let id := st'.nextU
      set { st' with
        nextU := id + 1
        univs := (l, id) :: st'.univs
        lines := st'.lines ++ [s!"{id} #UM {u1} {u2}"] }
      pure id
    | .imax a b =>
      let u1 ← emitLevel a
      let u2 ← emitLevel b
      let st' ← get
      let id := st'.nextU
      set { st' with
        nextU := id + 1
        univs := (l, id) :: st'.univs
        lines := st'.lines ++ [s!"{id} #UIM {u1} {u2}"] }
      pure id
    | .param nm =>
      let nid ← emitName nm
      let st' ← get
      let id := st'.nextU
      set { st' with
        nextU := id + 1
        univs := (l, id) :: st'.univs
        lines := st'.lines ++ [s!"{id} #UP {nid}"] }
      pure id
    | .mvar _ => throw <| IO.userError s!"unsupported level mvar {l}"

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
    | .const nm lvls =>
      let nid ← emitName nm
      let lvlIds ← lvls.mapM emitLevel
      let st' ← get
      let id := st'.nextE
      let suffix := if lvlIds.isEmpty then "" else " " ++ String.intercalate " " (lvlIds.map toString)
      set { st' with nextE := id + 1, exprs := (e, id) :: st'.exprs, lines := st'.lines ++ [s!"{id} #EC {nid}{suffix}"] }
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
    | .proj sName idx sExpr =>
      let snid ← emitName sName
      let seid ← emitExpr sExpr
      let st' ← get
      let id := st'.nextE
      set { st' with
        nextE := id + 1
        exprs := (e, id) :: st'.exprs
        lines := st'.lines ++ [s!"{id} #EJ {snid} {idx} {seid}"] }
      pure id
    | .lit (.natVal n) =>
      let st' ← get
      let id := st'.nextE
      set { st' with
        nextE := id + 1
        exprs := (e, id) :: st'.exprs
        lines := st'.lines ++ [s!"{id} #EN {n}"] }
      pure id
    | _ => throw <| IO.userError "unsupported expr in live_export_oracle"

#eval show MetaM Unit from do
  let env ← getEnv
  let decls : List Name :=
    [`myPropId, `myAxiomP, `myAxiomF, `myConstApp, `myDepAx, `myDepApp, `myLet,
     `myK, `mySecond, `myPolyId, `myPolyIdProp,
     `myUnivAx, `myUnivMaxAx, `myUnivImaxAx, `myUnivSortId, `myUnivInst,
     `myAliasProp, `myAliasP, `myAliasFn, `myAliasId,
     `MyEmpty, `MyUnit, `MyBool, `MyPair, `MyAndProp,
     `myPairVal, `myPairFst, `myAndVal, `myAndLeft,
     `Nat, `myNat42,
     `myCompose3, `myPairType, `MyOption, `myBetaZeta, `MyBool.rec, `myRecIota]
  let (_, st) ← (do
    for nm in decls do
      if nm == `Nat then
        let nid ← emitName `Nat
        let tid ← emitExpr (.sort (.succ .zero))
        modify fun (s : EmitSt) => { s with lines := s.lines ++ [s!"#AX {nid} {tid}"] }
      else
        match env.find? nm with
        | none => throw <| IO.userError s!"missing decl {nm}"
        | some (.axiomInfo ai) =>
          let nid ← emitName nm
          let ups ← ai.levelParams.mapM emitName
          let tid ← emitExpr ai.type
          let suffix := if ups.isEmpty then "" else " " ++ String.intercalate " " (ups.map toString)
          modify fun (s : EmitSt) => { s with lines := s.lines ++ [s!"#AX {nid} {tid}{suffix}"] }
        | some (.defnInfo di) =>
          let nid ← emitName nm
          let ups ← di.levelParams.mapM emitName
          let tid ← emitExpr di.type
          let vid ← emitExpr di.value
          let suffix := if ups.isEmpty then "" else " " ++ String.intercalate " " (ups.map toString)
          modify fun (s : EmitSt) => { s with lines := s.lines ++ [s!"#DEF {nid} {tid} {vid}{suffix}"] }
        | some (.thmInfo ti) =>
          let nid ← emitName nm
          let ups ← ti.levelParams.mapM emitName
          let tid ← emitExpr ti.type
          let vid ← emitExpr ti.value
          let suffix := if ups.isEmpty then "" else " " ++ String.intercalate " " (ups.map toString)
          modify fun (s : EmitSt) => { s with lines := s.lines ++ [s!"#DEF {nid} {tid} {vid}{suffix}"] }
        | some (.inductInfo ii) =>
          let nid ← emitName nm
          let tid ← emitExpr ii.type
          let mut ctorTokens : List String := []
          for cnm in ii.ctors do
            match env.find? cnm with
            | some (.ctorInfo ci) =>
              let cnid ← emitName cnm
              let ctid ← emitExpr ci.type
              ctorTokens := ctorTokens ++ [toString cnid, toString ctid]
            | _ => throw <| IO.userError s!"missing ctor {cnm}"
          let ctorSuffix := if ctorTokens.isEmpty then "" else " " ++ String.intercalate " " ctorTokens
          modify fun (s : EmitSt) => {
            s with lines := s.lines ++ [s!"#IND {ii.numParams} {nid} {tid} {ii.ctors.length}{ctorSuffix}"] }
        | some (.recInfo ri) =>
          let nid ← emitName nm
          let ups ← ri.levelParams.mapM emitName
          let tid ← emitExpr ri.type
          let mut ruleTokens : List String := []
          for r in ri.rules do
            let cnid ← emitName r.ctor
            let rhsid ← emitExpr r.rhs
            ruleTokens := ruleTokens ++ [toString cnid, toString r.nfields, toString rhsid]
          let ruleSuffix := if ruleTokens.isEmpty then "" else " " ++ String.intercalate " " ruleTokens
          let uSuffix := if ups.isEmpty then "" else " " ++ String.intercalate " " (ups.map toString)
          modify fun (s : EmitSt) => {
            s with lines := s.lines ++ [s!"#REC {nid} {tid} {ri.numParams} {ri.numIndices} {ri.numMotives} {ri.numMinors} {ri.rules.length}{ruleSuffix}{uSuffix}"] }
        | some _ => throw <| IO.userError s!"unexpected decl kind {nm}"
  ).run {}
  for line in st.lines do
    IO.println line
