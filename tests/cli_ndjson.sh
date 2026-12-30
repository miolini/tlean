#!/usr/bin/env bash
# Differential tests on fresh official Lean exports. Never supply an empty
# export as a positive fixture, even if the exporter returns success.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
toolchain=$(cd "$repo/specs/lean" && lean --print-prefix)
export LEAN_SYSROOT="$toolchain" PATH="$toolchain/bin:$PATH" LEAN_PATH=.
scratch=$(mktemp -d)
trap 'rm -f "$scratch"/*; rmdir "$scratch"' EXIT
cd "$scratch"
cp "$repo/tests/ndjson/Group38.ndjson" Group38.ndjson
cp "$repo/tests/ndjson/Eta38.ndjson" Eta38.ndjson
cp "$repo/tests/ndjson/Guards38.ndjson" Guards38.ndjson
cp "$repo/tests/ndjson/Or38.ndjson" Or38.ndjson
cp "$repo/tests/ndjson/Witnesses38.ndjson" Witnesses38.ndjson
cp "$repo/tests/ndjson/Relations38.ndjson" Relations38.ndjson
cp "$repo/tests/ndjson/Links38.ndjson" Links38.ndjson
cp "$repo/tests/ndjson/Related38.ndjson" Related38.ndjson
cp "$repo/tests/ndjson/Evidence38.ndjson" Evidence38.ndjson
cp "$repo/tests/ndjson/Decision34.ndjson" Decision34.ndjson
cp "$repo/tests/ndjson/LegacyProof34.ndjson" LegacyProof34.ndjson
cp "$repo/tests/ndjson/Certificate38.ndjson" Certificate38.ndjson
cp "$repo/tests/ndjson/Duplex38.ndjson" Duplex38.ndjson
cp "$repo/tests/ndjson/Quot38.ndjson" Quot38.ndjson
cp "$repo/tests/ndjson/Bytes38.ndjson" Bytes38.ndjson
cp "$repo/tests/ndjson/BinderReuse38.ndjson" BinderReuse38.ndjson

cat > RflClaim.lean <<'LEAN'
theorem byComputation : decide ((7 : Int64).toInt = 7) = true := Eq.refl true
theorem useComputation : (7 : Int64).toInt = 7 := of_decide_eq_true byComputation
theorem falseComputation : decide ((7 : Int64).toInt = 8) = false := Eq.refl false

LEAN
lean -DwarningAsError=true -o RflClaim.olean RflClaim.lean
leanexport RflClaim -- falseComputation useComputation > claims.ndjson

cat > Copied.lean <<'LEAN'
import Lean
open Lean Elab Command
universe u v

def sourcePair (α : Type u) (β : Type v) (a : α) (b : β) := (a,b)

def otherPair (α : Type u) (β : Type v) (a : α) (b : β) := id (a,b)

run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``sourcePair | throwError "expected definition"
  let fresh ← mkFreshUserName d.name
  addDecl <| .defnDecl { d with name := fresh }
  let us := d.levelParams.map Level.param
  let a := mkConst d.name us
  let b := mkConst fresh us
  let type ← Meta.mkEq a b
  let value ← Meta.mkEqRefl a
  addDecl <| .thmDecl { name := `copiedPair, levelParams := d.levelParams, type, value }
LEAN
lean -DwarningAsError=true -o Copied.olean Copied.lean
leanexport Copied -- otherPair copiedPair > freshCopy.ndjson

cat > GeneratedTwin.lean <<'LEAN'
import Lean
open Lean Elab Command Meta

structure Twin where
  left : Nat
  right : Nat

run_cmd liftTermElabM do
  let rv ← getConstInfoRec ``Twin.rec
  let value ← forallTelescope rv.type fun xs _ => do
    let major := xs[rv.getMajorIdx]!
    let result := mkAppN xs[rv.getFirstMinorIdx]! #[major.proj ``Twin 0, major.proj ``Twin 1]
    mkLambdaFVars xs result
  let name ← mkFreshUserName rv.name
  addDecl <| .defnDecl { rv with name, value, hints := .abbrev, safety := .safe }
  let us := rv.levelParams.map Level.param
  addDecl <| .defnDecl {
    name := `twinElim
    levelParams := rv.levelParams
    type := rv.type, value := mkConst name us, hints := .abbrev, safety := .safe }
LEAN
lean -DwarningAsError=true -o GeneratedTwin.olean GeneratedTwin.lean
leanexport GeneratedTwin -- twinElim > twinElim.ndjson

cat > GeneratedCouple.lean <<'LEAN'
import Lean
open Lean Elab Command Meta

structure Couple where
  left : Nat
  right : Nat

run_cmd liftTermElabM do
  let rv ← getConstInfoRec ``Couple.rec
  let value ← forallTelescope rv.type fun xs _ => do
    let major := xs[rv.getMajorIdx]!
    let result := mkAppN xs[rv.getFirstMinorIdx]! #[mkApp (mkConst ``Couple.left) major,
      mkApp (mkConst ``Couple.right) major]
    mkLambdaFVars xs result
  let name ← mkFreshUserName rv.name
  addDecl <| .defnDecl { rv with name, value, hints := .abbrev, safety := .safe }
  let us := rv.levelParams.map Level.param
  addDecl <| .defnDecl {
    name := `coupleElim
    levelParams := rv.levelParams
    type := rv.type, value := mkConst name us, hints := .abbrev, safety := .safe }
LEAN
lean -DwarningAsError=true -o GeneratedCouple.olean GeneratedCouple.lean
leanexport GeneratedCouple -- coupleElim > coupleElim.ndjson

cat > Context.lean <<'LEAN'
theorem proofInScope (h k : True) : h = k := rfl
theorem dataInScope (a _b : Nat) : a = a := rfl
theorem dataSecond (_a b : Nat) : b = b := rfl
LEAN
lean -DwarningAsError=true -o Context.olean Context.lean
leanexport Context -- proofInScope dataInScope dataSecond > threeScopes.ndjson
printf 'theorem badSiblings (x y : Nat) : x = y := rfl\n' > Siblings.lean
if lean -DwarningAsError=true Siblings.lean > siblings.log 2>&1; then
  echo "Official Lean accepted unrelated natural numbers" >&2
  exit 1
fi
grep -qi 'error:' siblings.log

# Build a compact expression DAG in official Lean with two shared children
# at each of 36 layers. Avoid materializing the expanded syntax tree.
cat > Occurrence.lean <<'LEAN'
import Lean
open Lean in
elab "sharedProp" : term => do
  let mut p := mkConst ``True
  for _ in [:36] do
    p := mkApp2 (mkConst ``And) p p
  return p
set_option genSizeOf false in
inductive SharedDomain : Prop where
  | mk : SharedDomain → (sharedProp → SharedDomain) → SharedDomain
open Lean in
elab "tallFunction" : term => do
  let mut body := mkBVar 1099
  for _ in [:1100] do
    body := mkLambda `x .default (mkConst ``Nat) body
  return body
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def deepContext := tallFunction
open Lean in
elab "fullContextFunction" : term => do
  let mut body := mkBVar 8191
  for _ in [:8192] do
    body := mkLambda `x .default (mkConst ``Nat) body
  return body
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def fullContext := fullContextFunction
open Lean in
elab "linkedValues" : term => do
  let mut body := mkBVar 0
  for _ in [:1023] do
    body := .letE `v (mkConst ``Nat) (mkBVar 0) body false
  return .letE `v (mkConst ``Nat) (mkNatLit 1) body false
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def sharedChain : Nat := linkedValues
open Lean in
run_cmd do
  for (str, value) in [("mark", 1), ("mark\x00a", 2), ("mark\x00b", 3), ("markÿa", 4)] do
    Lean.Elab.Command.liftCoreM <| Lean.addDecl (.defnDecl {
      name := .str .anonymous str
      levelParams := []
      type := mkConst ``Nat
      value := mkNatLit value
      hints := .abbrev
      safety := .safe })
open Lean in
elab "markedSum" : term => do
  let mut total := mkNatLit 0
  for str in ["mark", "mark\x00a", "mark\x00b", "markÿa"] do
    total := mkApp2 (mkConst ``Nat.add) total (mkConst (.str .anonymous str))
  return total
theorem nulNameSum : markedSum = 10 := rfl
open Lean in
elab "longApplication" : term => do
  let mut body := mkNatLit 0
  for _ in [:10000] do
    body := mkApp (mkConst ``Nat.succ) body
  return body
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
def deepSteps : Nat := longApplication
def erasedArg (n : Nat) (_ : Fin (n + 1)) : Nat := 0
theorem erasedEq (n : Nat) (a b : Fin (n + 1)) : erasedArg n a = erasedArg n b := rfl
open Lean in
elab "longSum" : term => do
  let mut body := mkNatLit 0
  for _ in [:20000] do
    body := mkApp2 (mkConst ``Nat.add) body (mkNatLit 1)
  return body
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
def deepSum : Nat := longSum
inductive CounterPath where
  | base
  | more : CounterPath → CounterPath
noncomputable def tallPath (n : Nat) : CounterPath :=
  Nat.rec (motive := fun _ => CounterPath) CounterPath.base (fun _ ih => .more ih) n
noncomputable def doublePath (n : Nat) : CounterPath :=
  Nat.rec (motive := fun _ => CounterPath) CounterPath.base (fun _ ih => .more (.more ih)) n
def discardPath (_ : CounterPath) : CounterPath := CounterPath.base
def wrapPath (x : CounterPath) : CounterPath := discardPath (.more x)
attribute [local irreducible] tallPath doublePath
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem discardLarge : wrapPath (tallPath 48000) = wrapPath (doublePath 24001) := rfl
noncomputable def appendPath (x y : CounterPath) : CounterPath :=
  CounterPath.rec y (fun _ n => .more n) x
noncomputable def copyPath (x : CounterPath) : CounterPath :=
  CounterPath.rec CounterPath.base (fun _ n => appendPath n (.more .base)) x
noncomputable def pathEmpty (x : CounterPath) : Bool :=
  CounterPath.rec true (fun _ _ => false) x
open Lean in
elab "longPath" : term => do
  let mut body := mkConst ``CounterPath.base
  for _ in [:720] do
    body := mkApp (mkConst ``CounterPath.more) body
  return body
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem blockedReduction : pathEmpty (copyPath longPath) = false := rfl
LEAN
lean -DwarningAsError=true -o Occurrence.olean Occurrence.lean
leanexport Occurrence -- SharedDomain > SharedDomain.ndjson
grep -Fq '"str":"SharedDomain"' SharedDomain.ndjson
leanexport Occurrence -- deepContext > deepContext.ndjson
grep -Fq '"str":"deepContext"' deepContext.ndjson
leanexport Occurrence -- fullContext > fullContext.ndjson
leanexport Occurrence -- sharedChain > sharedChain.ndjson
grep -Fq '"bvar":8191' fullContext.ndjson
leanexport Occurrence -- nulNameSum > nulNameSum.ndjson
grep -Fq '"str":"nulNameSum"' nulNameSum.ndjson
leanexport Occurrence -- deepSteps > deepSteps.ndjson
grep -Fq '"str":"deepSteps"' deepSteps.ndjson
for name in deepSum erasedEq discardLarge; do
  leanexport Occurrence -- "$name" > "$name.ndjson"
  grep -Fq "\"str\":\"$name\"" "$name.ndjson"
done
leanexport Occurrence -- blockedReduction > blockedReduction.ndjson
grep -Fq '"str":"blockedReduction"' blockedReduction.ndjson

cat > Elementary.lean <<'LEAN'
universe u v w
def arrowTy (a _b : Type) : Type := a → a
set_option genSizeOf false in
section
def firstTy (a _b : Type) : Type := a
inductive AliasRec (α : Type) where
  | base
  | step : firstTy (AliasRec α) (AliasRec α) → AliasRec α
inductive AliasFn (α : Type) where
  | base
  | step : (α → firstTy (AliasFn α) α) → AliasFn α
end
inductive Tree (α : Type u) where
  | leaf : α → Tree α
  | node : List (Tree α) → Tree α
inductive Parcel (α : Type) where
  | wrap (x : α)
inductive Stem where
  | leaf
  | node (child : Parcel Stem)
theorem stemValue : @Stem.rec (fun _ => Nat) (fun _ => Nat)
    10 (fun _ v => v + 1) (fun _ v => v) (.node (.wrap .leaf)) = 11 := rfl
inductive PlainBag (α : Type u) where
  | wrap (xs : List α)

inductive PlainGraph (α : Type u) (β : Type v) where
  | wrap (xs : List (α × β))

inductive NestedRecord where
  | atom
  | many (xs : PlainBag NestedRecord)
  | fields (xs : PlainGraph Nat NestedRecord)

inductive BadBag (α : Type u) where
  | wrap (xs : List (α → α))

inductive BadGraph (α : Type u) (β : Type v) where
  | wrap (xs : List (α × (β → α)))

inductive Packet (α : Type u) where
  | nil
  | first (a : α)
  | second (b : α)
  | pair (a b : α)

inductive ContraPacket (α : Type u) where
  | nil
  | first (a : α)
  | second (b : α)
  | pair (a : α) (f : α → α)

inductive PacketTree where
  | tip
  | branch (xs : PlainGraph Nat (Packet PacketTree))

inductive EtaTree (α : Type u) where
  | leaf (x : α)
  | fork (p : Nat × EtaTree α)

theorem etaPair {α : Type u} (p : Nat × EtaTree α) (base : Nat) :
    @EtaTree.rec_1 α (fun _ => Nat) (fun _ => Nat)
      (fun _ => base) (fun _ z => z) (fun n _ _ => n) p = p.1 := rfl

theorem etaPairRev {α : Type u} (p : Nat × EtaTree α) (base : Nat) :
    p.1 = @EtaTree.rec_1 α (fun _ => Nat) (fun _ => Nat)
      (fun _ => base) (fun _ z => z) (fun n _ _ => n) p := rfl

theorem transportWitness (n : Nat) : n = n := rfl

def transportedIndex (n : Nat) : Nat :=
  Eq.ndrec (motive := fun _ => Nat) n
    (transportWitness (n+n+n+n+n+n+n+n+n+n+n+n+n+n+n+n+n+
      n+n+n+n+n+n+n+n+n+n+n+n+n+n+n+n+n))

theorem indexValue (n : Nat) : transportedIndex n = n := rfl
theorem indexClosed : transportedIndex 23 = Nat.succ 22 := rfl

inductive KeyTree (α : Type u) (β : α → Type v) where
  | node (size : Nat) (key : α) (value : β key) (left right : KeyTree α β)
  | empty

inductive IndexedData (α : Type u) (β : α → Type v) (cmp : α → α → Ordering) where
  | mk (tree : KeyTree α β)

inductive MapData (α : Type u) (β : Type v) (cmp : α → α → Ordering) where
  | mk (tree : IndexedData α (fun _ => β) cmp)

inductive NegativeMap (α : Type u) (β : Type v) (cmp : α → α → Ordering) where
  | mk (tree : IndexedData α (fun _ => β → β) cmp)

inductive Dictionary where
  | atom
  | obj (d : MapData Nat Dictionary compare)

inductive BranchData (α : Type u) where
  | tree (children : Array (BranchData α))
  | values (items : Array α)

inductive StoreData (α : Type u) where
  | mk (root : BranchData α) (tail : Array α) (size : Nat)

inductive DelayedData (α : Type u) where
  | mk (force : Unit → α)

inductive ContraDelayed (α : Type u) where
  | mk (force : α → α)

inductive SeparatedData (α : Type u) (β : Type v) where
  | first (x : Array α)
  | second (y : Array β)

inductive NestedStore where
  | atom
  | store (xs : StoreData NestedStore)
  | later (xs : DelayedData NestedStore)
  | side (xs : SeparatedData Nat NestedStore)

inductive NegativeFirst (α : Type u) (β : Type v) where
  | first (x : Array (α → α))
  | second (y : Array β)

inductive LeftStore where
  | atom
  | side (xs : SeparatedData LeftStore Nat)
  | both (xs : SeparatedData LeftStore LeftStore)

inductive CellChoice (α : Type u) (β : Type v) (γ : Type w) where
  | both (a : α) (b : β)
  | next (c : γ)
  | empty

inductive ChoiceTree (α : Type u) (β : Type v) where
  | leaf (a : α)
  | branch (xs : Array (CellChoice α β (ChoiceTree α β)))

inductive ChoiceUnary (α : Type u) (β : Type v) where
  | branch (x : CellChoice α β (ChoiceUnary α β))

inductive ContraChoice (α : Type u) (β : Type v) (γ : Type w) where
  | both (a : α) (b : β)
  | next (f : γ → α)
  | empty

inductive NoPayload (α : Type) where
inductive EmptyStem where
  | leaf
  | node (children : NoPayload EmptyStem)
mutual
  inductive ChainLeft (α : Type) where
    | link (x : α) (tail : ChainRight α)
  inductive ChainRight (α : Type) where
    | nil
    | link (x : α) (tail : ChainLeft α)
end
inductive BranchChain where
  | leaf
  | node (children : ChainRight BranchChain)
inductive Contra (α : Type) where
  | mk (f : α → α)
inductive BranchArrow where
  | leaf : BranchArrow
  | branch : (Nat → Nat → List BranchArrow) → BranchArrow
inductive Grove (α : Type u) where
  | node : α → Array (Grove α) → Grove α
mutual
  inductive GroveA (α : Type u) where
    | root : α → GroveB α → GroveA α
  inductive GroveB (α : Type u) where
    | nil : GroveB α
    | cons : GroveA α → GroveB α → GroveB α
end
theorem treeSum : @Tree.rec Nat (fun _ => Nat) (fun _ => Nat)
    (fun x => x) (fun _ n => n) 0 (fun _ _ h _ => h) (.node [.leaf 17]) = 17 := rfl
theorem groveSum : @Grove.rec Nat (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun x _ n => x + n) (fun _ n => n) 0 (fun _ _ h _ => h)
    (.node 2 ⟨[.node 3 ⟨[]⟩]⟩) = 5 := rfl
theorem pairSum : @GroveA.rec Nat (fun _ => Nat) (fun _ => Nat)
    (fun x _ n => x + n) 0 (fun _ _ h _ => h)
    (.root 4 (.cons (.root 7 .nil) .nil)) = 11 := rfl
inductive PredWitness (A : Type) : Prop where
  | intro (value : A)
set_option inductive.autoPromoteIndices false in
inductive ExposedField (A : Type) : A → Prop where
  | intro (value : A) : ExposedField A value
inductive LargeCarrier : Type 2 where
  | intro (A : Type 1)
structure Marker (α : Type) where
structure LetWitness (x z : Nat) where
  cert : (let y : Nat := x; Nat.add y y) = z
theorem letWitnessEq (x z : Nat) (w : LetWitness x z) : w = w := rfl

def LambdaDomain := Nat
theorem lambdaDomainEq (_flag : Bool) (f : (Nat → Nat) → Nat) :
    f (fun x : Nat => x) = f (fun y : LambdaDomain => y) := rfl

def selectBranch (xs : List Nat) (nonempty empty : Nat → Nat) : Nat :=
  match xs with
  | [] => empty 7
  | x :: _ => nonempty x
theorem branchEmpty :
    selectBranch [] (fun _ => 0) (fun x => x) =
    selectBranch [] (fun _ => 1) (fun x => x) := rfl
theorem branchCons :
    selectBranch [3] (fun x => Nat.succ x) (fun _ => 0) =
    selectBranch [3] (fun _ => 4) (fun _ => 1) := rfl

theorem proofWindow (p q : Prop) (bad : q) (h : p) : p :=
  let a := h
  let b := (fun x _ : p => x) a a
  let c := (fun x _ : p => x) b b
  let d := (fun x _ : p => x) c c
  let e := (fun x _ : p => x) d d
  let f := (fun x _ : p => x) e e
  let g := (fun x _ : p => x) f f
  let k := (fun x _ : p => x) g g
  (fun x _ : p => x) k ((fun _ : q => a) bad)

theorem proofCascade (x : Nat)
    (h : (if x = 1 then true else if x = 2 then true else if x = 3 then true else
      if x = 4 then true else if x = 5 then true else if x = 6 then true else
      if x = 7 then true else if x = 8 then true else if x = 9 then true else
      if x = 10 then true else if x = 11 then true else if x = 12 then true else false) = false) : x ≠ 12 := by
  have h1 : x ≠ 1 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h1] at h
  have h2 : x ≠ 2 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h2] at h
  have h3 : x ≠ 3 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h3] at h
  have h4 : x ≠ 4 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h4] at h
  have h5 : x ≠ 5 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h5] at h
  have h6 : x ≠ 6 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h6] at h
  have h7 : x ≠ 7 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h7] at h
  have h8 : x ≠ 8 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h8] at h
  have h9 : x ≠ 9 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h9] at h
  have h10 : x ≠ 10 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h10] at h
  have h11 : x ≠ 11 := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h11] at h
  have h12 : x ≠ 12 := fun e => by rw [ite_eq_left e] at h; cases h
  exact h12

theorem letWindow7 (x : Nat) : Nat.succ x = Nat.succ x :=
  let a1 := Nat.succ x
  let a2 := a1
  let a3 := a2
  let a4 := a3
  let a5 := a4
  let a6 := a5
  let h : a6 = Nat.succ x := rfl
  h

theorem letWindow8 (x : Nat) : Nat.succ x = Nat.succ x :=
  let a1 := Nat.succ x
  let a2 := a1
  let a3 := a2
  let a4 := a3
  let a5 := a4
  let a6 := a5
  let a7 := a6
  let h : a7 = Nat.succ x := rfl
  h

def sharedPair (n : Nat) : Nat → Nat :=
  let base := Nat.succ n
  let pair := (base, base)
  fun y => Nat.add pair.1 (Nat.add pair.2 y)

theorem sharedEq (n : Nat) : Nat.succ n = Nat.succ n :=
  let a := Nat.succ n
  let b := a
  Eq.refl b

theorem sharedLocal (n : Nat) : Nat.succ n = Nat.succ n :=
  let a := Nat.succ n
  let h : a = Nat.succ n := rfl
  h

def repeatEight (f : Nat → Nat) (x : Nat) : Nat := f (f (f (f (f (f (f (f x)))))))

def repeatForty (f : Nat → Nat) (x : Nat) : Nat :=
  repeatEight f (repeatEight f (repeatEight f (repeatEight f (repeatEight f x))))

def dataWindow (n : Nat) : {b : Nat // repeatForty Nat.succ b = repeatForty Nat.succ (Nat.succ n)} :=
  let a := Nat.succ n
  let b := a
  ⟨b, rfl⟩

theorem sharedDeep (n : Nat) : repeatForty Nat.succ (Nat.succ n) = repeatForty Nat.succ (Nat.succ n) :=
  let a := Nat.succ n
  let b := a
  let h : repeatForty Nat.succ b = repeatForty Nat.succ (Nat.succ n) := rfl
  h

inductive PairTree where
  | tip
  | node (xs : List (Nat × PairTree))

inductive Twin (A : Type u) (B : Type v) where
  | mk (a : A) (b : B)

inductive TwinTree where
  | tip
  | node (xs : Twin Nat TwinTree)

noncomputable def pairCount : PairTree → Nat :=
  fun t => @PairTree.rec (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    1 (fun _ h => h) 0 (fun _ _ i j => Nat.add i j) (fun _ _ h => h) t

theorem pairCountOne : pairCount (.node [(2, .tip)]) = 1 := rfl

theorem wrapPair (p : PSigma (fun _ : Nat => Nat)) :
    PSigma.casesOn (motive := fun _ => Nat) p
      (fun x y => x * x * x * x + x * x * x * y + x * x * y * y + x * y * y * y + y) =
    PSigma.rec (motive := fun _ => Nat)
      (fun x y => (fun a b =>
        a * a * a * a + a * a * a * b + a * a * b * b + a * b * b * b + b) x y) p := rfl

structure WideArgs (A B C D E F G H I J K L M N O P Q : Type) where
  left : A
  middle : I
  right : Q
  run : A → I → Q

def wideApply {A B C D E F G H I J K L M N O P Q : Type}
    (w : WideArgs A B C D E F G H I J K L M N O P Q) : Q :=
  w.run w.left w.middle

structure ApplyAt where
  run : (Nat → Nat) → Nat → Nat

def evaluator : ApplyAt := ⟨fun f n => f n⟩

theorem projectedCall (x y : Nat) :
    evaluator.run (fun _ => x) y = evaluator.run (fun z => z) x := rfl

def withBase (base : Nat) (f : Nat → Nat) (arg : Nat) : Nat :=
  Nat.add base (f arg)

theorem projectedLarge (x y : Nat) :
    evaluator.run (withBase (x * x * x + x * x * y + x * y * y + y * y * y) (fun _ => x)) y =
    evaluator.run (withBase (x * x * x + x * x * y + x * y * y + y * y * y) (fun z => z)) x :=
  rfl

def pointValue (x _y n : Nat) : Nat := Nat.add x n

theorem samePoint (x y : Nat) :
    evaluator.run (withBase (x * x * x + x * x * y + x * y * y + y * y * y) (fun n => Nat.add x n)) x =
    evaluator.run (withBase (x * x * x + x * x * y + x * y * y + y * y * y) (pointValue x y)) x :=
  rfl

def fixedAt (_base : Nat) (f : Nat → Nat) (x _y : Nat) : Nat := f x

theorem projectedLocal (f : Nat → Nat) (x y : Nat) :
    evaluator.run f x =
    evaluator.run (fixedAt (x * x * x + x * x * y + x * y * y + y * y * y) f x) y := rfl

theorem projectedLocalRev (f : Nat → Nat) (x y : Nat) :
    evaluator.run (fixedAt (x * x * x + x * x * y + x * y * y + y * y * y) f x) y =
    evaluator.run f x := rfl

def asFunction (f : Nat → Nat) (z : Nat) : Nat := f z

theorem projectedMixed (f : Nat → Nat) (x y : Nat) :
    evaluator.run (asFunction f) x =
    evaluator.run (fixedAt (x * x * x + x * x * y + x * y * y + y * y * y) (asFunction f) x) y := rfl

theorem projectedMixedRev (f : Nat → Nat) (x y : Nat) :
    evaluator.run (fixedAt (x * x * x + x * x * y + x * y * y + y * y * y) (asFunction f) x) y =
    evaluator.run (asFunction f) x := rfl

abbrev FramePair (A : Type u) := (Nat → A) → (Nat → A) → Prop

inductive Relates (A : Type u) (p : A → Prop) : FramePair A where
  | intro (x y : Nat → A) : p (x 0) → p (y 0) → Relates A p x y

theorem relatesSelf (A : Type u) (p : A → Prop) (x : Nat → A)
    (h : p (x 0)) : Relates A p x x := .intro x x h h

mutual
  inductive LayerA (α : Type) : Nat → Type where
    | leaf (a : α) : LayerA α 0
    | fork {n : Nat} : LayerB α n → LayerC α n → LayerA α (Nat.succ n)
  inductive LayerB (α : Type) : Nat → Type where
    | node {n : Nat} : LayerA α n → LayerB α n
  inductive LayerC (α : Type) : Nat → Type where
    | branch {n : Nat} : (Nat → LayerA α n) → LayerC α n
end

def layerOne (a : Nat) : LayerA Nat 1 :=
  .fork (.node (.leaf a)) (.branch (fun _ => .leaf a))

theorem layerScoreOne :
  @LayerA.rec Nat (fun _ _ => Nat) (fun _ _ => Nat) (fun _ _ => Nat)
    (fun x => x) (fun {_} _ _ a b => a + b) (fun {_} _ a => a)
    (fun {_} _ f => f 0) 1 (layerOne 2) = 4 := rfl

def scopedSort (n : Nat) (h : n = n) : Type :=
  Eq.rec (motive := fun (_ : Nat) _ => Type) Prop h

def scopedForall (n : Nat) (p : ∀ h : n = n, scopedSort n h) : Prop :=
  ∀ h : n = n, p h

def scopedMapped (v : ∀ m : Nat, m = m)
    (p : ∀ m : Nat, scopedSort m (v m)) : Prop :=
  ∀ m : Nat, p m

def scopedUnder (n : Nat) (v : ∀ m : Nat, m = m)
    (p : ∀ m : Nat, scopedSort m (v m)) : Prop :=
  ∀ k : Nat, p (k+n)

mutual
  inductive LeftSteps (n : Nat) : Nat → Prop where
    | base : LeftSteps n n
    | cross {m : Nat} : (∀ _ : Nat, RightSteps n m) → LeftSteps n m
    | step {m : Nat} : RightSteps n m → LeftSteps n (Nat.succ m)
  inductive RightSteps (n : Nat) : Nat → Prop where
    | back {m : Nat} : LeftSteps n m → RightSteps n m
    | both {m : Nat} : LeftSteps n m → (∀ i (_ : Nat), LeftSteps n i) → RightSteps n (Nat.succ m)
end

theorem stepsCross (n : Nat) : LeftSteps n n := .cross (fun _ => .back .base)

mutual
  inductive Marked : Nat → Prop where
    | first : Marked 0
    | cross {a b : Nat} : Linked a b → Marked b
  inductive Linked : Nat → Nat → Prop where
    | same {a : Nat} : Marked a → Linked a a
    | next {a b : Nat} : Linked a b → Marked b → Linked a (Nat.succ b)
end

theorem firstLinked : Linked 0 0 := .same .first
theorem markedOne : Marked 1 := .cross (.next firstLinked .first)

theorem sharedBeta (m n : Nat) :
    Nat.add m n = (fun a b => Nat.add a b) m n := rfl

theorem sharedBetaTail (m n : Nat) :
    (fun a => Nat.sub a) m n = Nat.sub m n := rfl

theorem transportedProof (p q : Prop) (h : p = q) (hp : p) (f : q → Nat) :
    f (Eq.mpr h.symm hp) = f (Eq.ndrec (motive := fun x : Prop => x) hp h) := rfl

def keepLeft (x _y : Nat) : Nat := x
def keepRight (_x y : Nat) : Nat := y
theorem transportedData (x y : Nat) : keepLeft x y = keepRight y x := rfl

structure DataField where
  payload : Nat
inductive ColorTag where
  | red
  | blue
theorem emptyNeutral (x y : PUnit.{u}) : x = y := rfl
theorem markerEta (α : Type) (x y : Marker α) : x = y := rfl
theorem fieldEta (x : DataField) : DataField.mk x.payload = x := rfl
theorem dataFieldEq (x _y : DataField) : x = x := rfl
theorem colorEq (x _y : ColorTag) : x = x := rfl
theorem nulOnly : "\x00" = "\x00" := rfl
theorem nulMiddle : "A\x00Bÿ😀\x00" = "A\x00Bÿ😀\x00" := rfl
theorem nulLeading : "\x00\x00A" = "\x00\x00A" := rfl
theorem nulExpansion : "\x00" = String.ofList [Char.ofNat 0] := rfl
theorem unicodeRefl : "αλ😀" = "αλ😀" := rfl
theorem emptyRefl : "" = "" := rfl
theorem decideString : ("abc" : String) = "abc" := by decide
theorem divRefl : 123 / 3 = 41 := rfl
theorem remRefl : 123 % 5 = 3 := rfl
theorem divLarge : 987654321 / 7 = 141093474 := rfl
theorem remLarge : 987654321 % 7 = 3 := rfl
theorem divZero : 371 / 0 = 0 := rfl
theorem remZero : 371 % 0 = 371 := rfl
theorem divSmall : 4 / 9 = 0 := rfl
theorem remSmall : 4 % 9 = 4 := rfl
theorem zeroMod (k : Nat) : 0 % k = 0 := rfl
theorem modOpen (x : Nat) : 3 % (x + 4) = 3 := rfl
theorem bigDiv : 18446744073709551616 / 256 = 72057594037927936 := rfl
theorem bigMod : 18446744073709551616 % 256 = 0 := rfl
theorem wideDiv : 340282366920938463463374607431768211455 / 18446744073709551616 = 18446744073709551615 := rfl
theorem wideMod : 340282366920938463463374607431768211455 % 18446744073709551616 = 18446744073709551615 := rfl
theorem wideSmall : 65 % 18446744073709551616 = 65 := rfl
theorem wideSub : 18446744073709551616 - 1 = 18446744073709551615 := rfl
theorem wideModZero : 18446744073709551616 % 0 = 18446744073709551616 := rfl
theorem wideDivZero : 18446744073709551616 / 0 = 0 := rfl
theorem subRefl : 100 - 77 = 23 := rfl
theorem truncateSub : 10 - 90 = 0 := rfl
opaque alphaSeal : Nat := 1
opaque betaSeal : Nat := 2
theorem distinctSeals (_p : betaSeal = betaSeal) : alphaSeal = alphaSeal := Eq.refl alphaSeal
theorem proofParameter (P : Prop) (h k : P) (f : P → Nat) : f h = f k := rfl
theorem betaParameter (P : Prop) (h k : P) (f : P → Nat) : f h = (fun x => f x) k := rfl
theorem quotientApp {A : Sort u} {B : Sort v} (r : A → A → Prop)
    (f : A → B) (respect : ∀ a b, r a b → f a = f b) (a : A) :
    Quot.lift f respect (Quot.mk r a) = f a := rfl
theorem quotientPred {A : Sort u} (r : A → A → Prop) (m : Quot r → Prop)
    (minor : ∀ a, m (Quot.mk r a)) (a : A) :
    Quot.ind (β := m) minor (Quot.mk r a) = minor a := rfl
def choosePair (rows : List Nat) (x : Nat) : Nat × List Nat :=
  rows.foldl (fun s n => (s.1 + n, n :: s.2)) (x, [])

def unpackRows (rows : List Nat) (x : Nat) : Nat × Bool :=
  match choosePair rows x with
  | (sum, _) => (sum, true)

def unpackResult (rows : List Nat) (x : Nat) : Nat × Nat :=
  match unpackRows rows x with
  | (sum, _) => (sum, x)

theorem foldedProjection (rows : List Nat) (x : Nat) :
    (unpackResult rows x).1 = (choosePair rows x).1 := rfl

theorem structElim (p : Nat × Bool) : Prod.rec (fun x _ => x) p = p.1 := rfl
theorem nestedProof (P : Nat → Prop) (n : Nat) (h : P n) (e : n = n)
    (f : P n → Nat) :
    f (Eq.ndrec (motive := P) (Eq.ndrec (motive := P) h e) e) =
    f (Eq.ndrec (motive := P) h e) := rfl

theorem nestedProofRev (P : Nat → Prop) (n : Nat) (h : P n) (e : n = n)
    (f : P n → Nat) :
    f (Eq.ndrec (motive := P) h e) =
    f (Eq.ndrec (motive := P) (Eq.ndrec (motive := P) h e) e) := rfl

def moveData (a _b c : Nat) := Nat.add a c

theorem nestedData (n m : Nat) :
    moveData (moveData n m n) m 0 = moveData n m n := rfl

theorem nestedDataRev (n m : Nat) :
    moveData n m n = moveData (moveData n m n) m 0 := rfl

theorem holdWitness (P : Nat → Prop) (n : Nat) (h : P n) : P n := h

theorem opaqueWitness (P : Nat → Prop) (n : Nat) (h : P n) (e : n = n)
    (f : P n → Nat) :
    f (holdWitness P n h) = f (Eq.ndrec (motive := P) h e) := rfl

theorem opaqueWitnessRev (P : Nat → Prop) (n : Nat) (h : P n) (e : n = n)
    (f : P n → Nat) :
    f (Eq.ndrec (motive := P) h e) = f (holdWitness P n h) := rfl

opaque hiddenNat (n : Nat) : Nat := n

theorem opaqueValue (n m : Nat) (e : m = m) :
    hiddenNat n = Eq.ndrec (motive := fun _ => Nat) (hiddenNat n) e := rfl

theorem opaqueValueRev (n m : Nat) (e : m = m) :
    Eq.ndrec (motive := fun _ => Nat) (hiddenNat n) e = hiddenNat n := rfl

theorem witnessProof (p : Nat → Prop) (x y : Nat) (hx : p x) (hy : p y)
    (f : (∃ n, p n) → Nat) : f ⟨x, hx⟩ = f ⟨y, hy⟩ := rfl

theorem witnessData (p : Nat → Prop) (x y : Nat) (hx : p x) (_hy : p y)
    (f : {n // p n} → Nat) : f ⟨x, hx⟩ = f ⟨x, hx⟩ := rfl

theorem witnessOther (p : Nat → Prop) (x y : Nat) (_hx : p x) (hy : p y)
    (f : {n // p n} → Nat) : f ⟨y, hy⟩ = f ⟨y, hy⟩ := rfl

theorem telescopeProof (A : Type) (P : A → A → Prop) (x y : A)
    (h k : ∀ a b, P a b) : h x y = k x y := rfl
theorem telescopeData (A : Type) (P : A → A → Type) (x y : A)
    (h _k : ∀ a b, P a b) : h x y = h x y := rfl
theorem telescopeOther (A : Type) (P : A → A → Type) (x y : A)
    (_h k : ∀ a b, P a b) : k x y = k x y := rfl
def passArrow (A : Sort u) (x : A) : A := x
theorem hiddenProof (P : Nat → Prop) (x : Nat) (f g : ∀ a, P a) :
    passArrow (∀ a, P a) f x = passArrow (∀ a, P a) g x := rfl
def reorder (x y z : Nat) := fun (f : Nat → Nat → Nat → Nat) => f z x y
theorem letPair (x y : Nat) (f : Nat → Nat → Nat) :
    (let a := x
     f a y) = (let b := y
               f x b) := rfl
theorem wrapLet (x y : Nat) (f : Nat → Nat → Nat) :
    (let a := x
     f a y) = (fun t => let b := t
                        f x b) y := rfl
structure BinaryFields (α : Type) where
  combine : α → α → α
  holds : α → α → Prop
  extra : Nat

def natFields (n : Nat) : BinaryFields Nat := ⟨fun a b => Nat.add a b, Eq, n⟩
def chooseLast (_n _a b : Nat) : Nat := b

theorem applyOperation (x y : Nat) :
    (natFields x).combine (chooseLast x y x) (chooseLast x x y) =
    (natFields y).combine (chooseLast y y x) (chooseLast y x y) := rfl

theorem applyPredicate (x y : Nat) :
    (natFields x).holds (chooseLast x y x) y =
    (natFields y).holds (chooseLast y y x) y := rfl

structure TwinFunctions where
  apply : Nat → Nat → Nat

theorem twinApply (f : TwinFunctions) (x y : Nat) :
    (fun a b => f.apply b a) x y = f.apply y x := rfl

theorem twinOrder (f g : Nat → Nat → Nat) (x y : Nat) :
    (fun a b => f b a) x y = (fun a b => f a b) y x ∧
      (fun a b => g a b) x y = g x y := ⟨rfl, rfl⟩

theorem betaScoped (x y z : Nat) : reorder x y z = (fun f => f z x y) := rfl
theorem betaDirect (x y z : Nat) (f : Nat → Nat → Nat → Nat) :
    (fun a b c => f b c a) x y z = f y z x := rfl
def keepFirst (x _y : Nat) := x
theorem equalPrefix (x y : Nat) : keepFirst (x + 0) y = keepFirst x y := rfl
def ignoreHead (A B : Type) (_x : A) (y : B) := y
theorem checkedArgs (a : Nat) (b : Bool) : ignoreHead Nat Bool a b = b := rfl
def depFamily (A : Type) (P : A → Type) (x : A) (v : P x) := v
theorem dependentArgs (A : Type) (P : A → Type) (x : A) (v : P x) :
    depFamily A P x v = v := rfl
def returnFunction (A : Type) (x : A) : A := x
theorem revealedTail (x : Nat) : returnFunction (Nat → Nat) (fun n => n) x = x := rfl
def longApply (x : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => x
theorem splitArgs : longApply 31 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17
    18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 = 31 := rfl
def underBinders (x : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => x
theorem deepSubst : underBinders 41 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 = 41 := rfl
def groupedImp (_A : Sort u) (_B : Sort v) (_C : Sort w)
    (x : Sort (imax (max u (max v (w+1))) u)) :
    Sort (imax (max (max u v) (w+1)) u) := x
def impredDomain (P : Sort u) : Sort u := Nat → P
def mixedOffset (_a : Sort u) (_b : Sort v) (_c : Sort w)
    (x : Sort (max ((max u v)+1) w)) : Sort (max (u+1) (max (v+1) w)) := x
def nestedSucc (α : Type u) (β : Sort v) : Sort (max (u+1) v) := PProd β α
def maxWord : Nat := 18446744073709551615
def aboveWord : Nat := 18446744073709551616
theorem sameBig : (18446744073709551616 : Nat) = 18446744073709551616 := rfl
theorem manyDigits : (123456789012345678901234567890123456789012345678901234567890 : Nat) =
    123456789012345678901234567890123456789012345678901234567890 := rfl
def regroup (_A : Sort u) (_B : Sort v) (_C : Sort w) (α : Sort (max (max u v) w)) : Sort (max u (max v w)) := α
def regroupSucc (_A : Sort u) (_B : Sort v) (_C : Sort w) (α : Sort (max (max (u+1) (v+2)) (w+1))) : Sort (max (v+2) (max (u+1) (w+1))) := α
theorem throwRefl (A : Type u) (m : Type v → Type w) (h : {α : Type v} → A → m α) : HEq (@h) (@h) := HEq.refl _
theorem catchRefl (A : Type u) (m : Type v → Type w) (h : {α : Type v} → m α → (A → m α) → m α) : HEq (@h) (@h) := HEq.refl _
inductive OtherEq (α : Sort u) (a : α) : Prop → Prop where
  | refl : OtherEq α a True
def idU (α : Sort u) (x : α) : α := x
def withLet (P : Prop) : Prop := let Q := P; Q
opaque sealed (P : Prop) (h : P) : P := h
theorem keep (P : Prop) (p : P) : P := p
theorem keep₂ (P : Prop) (p : P) : P := keep P p
theorem boolId (b : Bool) : b = b := rfl
theorem swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.right, h.left⟩
theorem either (P Q : Prop) (p : P) : P ∨ Q := Or.inl p
def inc (n : Nat) : Nat := n + 1
theorem two : 1 + 1 = 2 := rfl
def earlierNat (n : Nat) := Nat.rec (motive := fun _ => Nat) 0 (fun m _ => m) n
theorem wideEarlier : earlierNat 18446744073709551616 = 18446744073709551615 := rfl
theorem widerEarlier :
    earlierNat 340282366920938463463374607431768211456 =
      340282366920938463463374607431768211455 := rfl
theorem openPredecessor (a : Nat) :
    Nat.sub a 18446744073709551616 = Nat.pred (Nat.sub a 18446744073709551615) := rfl
theorem openOffset (a : Nat) :
    a + 18446744073709551616 = a + 18446744073709551615 + 1 := rfl
set_option exponentiation.threshold 65541 in
theorem oneLargePow : Nat.pow 1 65541 = 1 := rfl
set_option exponentiation.threshold 65541 in
theorem zeroLargePow : Nat.pow 0 65541 = 0 := rfl
set_option exponentiation.threshold 65541 in
theorem residueLarge : Nat.mod (Nat.pow 2 65540) 3 = 1 := rfl
set_option exponentiation.threshold 65541 in
theorem residueOdd : Nat.mod (Nat.pow 3 65541) 7 = 6 := rfl
set_option exponentiation.threshold 65541 in
theorem residueWrap : Nat.mod (Nat.pow 4294967295 65541) 4294967296 = 4294967295 := rfl
def fieldLeft (x : Nat) : Nat × Nat := (0, x)
def fieldRight (x : Nat) : Nat × Nat := (0, x)
def fieldSteps : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => fieldSteps n (x + 1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem tripProduct : Nat.mul 3 (fieldSteps 650 0) = 1950 := rfl

def atTag (tag value : Nat) := (tag, value)
theorem relatedInputs (x y : Nat) :
    (atTag (id x) (id x)).2 = (atTag (id y) (id x)).2 := rfl

theorem sharedSub :
    fieldSteps 32768 1 - 1 = fieldSteps 32768 1 - 1 := rfl
def sameFields (x y : Nat) : Nat × Nat := (0, x + y)
theorem sharedHeadField (x y : Nat) : (sameFields x 3).1 = (sameFields y 5).1 := rfl
theorem projectionFirst (x y : Nat) : (fieldLeft x).1 = (fieldRight y).1 := rfl
theorem projectionCost : (fieldLeft (fieldSteps 32768 0)).1 =
    (fieldRight (fieldSteps 32769 0)).1 := rfl
def pairedSteps (n : Nat) : Nat × Nat := (n, fieldSteps 32768 n)
def fieldArg (x : Nat) : Nat := x
theorem sameProducer (x : Nat) : (pairedSteps x).2 = (pairedSteps (fieldArg x)).2 := rfl
def again0 (p : Prop) := p
def again1 (p : Prop) := again0 (again0 p)
def again2 (p : Prop) := again1 (again1 p)
def again3 (p : Prop) := again2 (again2 p)
def again4 (p : Prop) := again3 (again3 p)
def again5 (p : Prop) := again4 (again4 p)
def again6 (p : Prop) := again5 (again5 p)
def again7 (p : Prop) := again6 (again6 p)
def again8 (p : Prop) := again7 (again7 p)
def again9 (p : Prop) := again8 (again8 p)
def again10 (p : Prop) := again9 (again9 p)
def again11 (p : Prop) := again10 (again10 p)
def again12 (p : Prop) := again11 (again11 p)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem resumeConversion (p _q : Prop) (h : p) : again12 p := h
theorem residueUnit : Nat.mod (Nat.pow 0 0) 1 = 0 := rfl
theorem residueZero : Nat.mod (Nat.pow 5 4) 0 = 625 := rfl
def foldBranches : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => foldBranches n (x + x) + foldBranches n (x + x + 1)
theorem foldedPrimitive : foldBranches 9 0 + 0 = Nat.add (foldBranches 9 0) 0 := by
  let n := foldBranches 9 0
  exact (show n + 0 = Nat.add n 0 from rfl)
theorem openPrimitive (x y : Nat) : x + y = Nat.add x y := rfl
def offsetAnchor : Nat := 19
theorem heldAddOffset : [offsetAnchor, 12345].sum = offsetAnchor + (12344 + 1) := rfl
def zeroAnchor : Nat := 0
def zeroTimes (a b : Nat) : Nat := a * b
theorem heldMulOffset : zeroTimes zeroAnchor 3 = zeroAnchor * 7 := rfl
theorem openBranches (_other b : Bool) :
    Bool.rec (motive := fun _ => Nat) 212 235 b =
    Bool.rec (motive := fun _ => Nat) 212 (234 + 1) (id b) := rfl
theorem selectedMajor (n m : Nat) :
    Bool.rec (motive := fun _ => Nat) 212 n false =
    Bool.rec (motive := fun _ => Nat) 212 m false := rfl
theorem foldOffsets (x : Nat) : (x + 2) + 3 = x + 5 := rfl
theorem unfoldOffsets (x : Nat) : x + 5 = (x + 2) + 3 := rfl
theorem foldListOffset (x : Nat) : [2, x + 1, 1].sum = 2 + (x + (2 + 0)) := rfl
theorem rawOffsets (x : Nat) : Nat.add (Nat.add x 2) 3 = Nat.add x 5 := rfl
theorem chosenPair (a b : Nat) :
    Bool.rec (motive := fun _ => Nat) (a + b) (b + a) true = b + a := rfl
theorem foldValues (n : Nat) : [2, n, 1].sum = 2 + (n + (1 + 0)) := rfl
def heldValue : Nat := 9
def otherValue : Nat := 6
def selected (b : Bool) : Nat := cond b heldValue otherValue
theorem takeLeft : selected true = heldValue := rfl
theorem takeRight : otherValue = selected false := rfl
def constantBody (_ : Nat) : Nat := heldValue
theorem dropInput : constantBody 11 = constantBody 12 := rfl
theorem selectBoth : selected true =
    Bool.rec (motive := fun _ => Nat) otherValue heldValue true := rfl
def nextViaRec : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 5 (fun _ a => Nat.succ a)
theorem nextAtTwo : nextViaRec 2 = 7 := rfl
theorem nextOpen (n : Nat) : nextViaRec n =
    Nat.rec (motive := fun _ => Nat) 5 (fun _ a => Nat.succ a) n := rfl
theorem twoSteps : Nat.succ (Nat.succ Nat.zero) = 2 := rfl
theorem twoStepsSymm : 2 = Nat.succ (Nat.succ Nat.zero) := rfl
theorem zeroStep : Nat.zero = 0 := rfl
theorem manySteps : Nat.succ (Nat.succ 1234567) = 1234569 := rfl
def selectEntry : List Nat → Nat → Nat
  | [], _ => 919
  | x :: _, 0 => x
  | _ :: xs, n + 1 => selectEntry xs n
def selectChanged : List Nat → Nat → Nat
  | [], _ => 341
  | x :: _, 0 => x
  | _ :: xs, n + 1 => selectChanged xs (n / 2)
def selectAdded : List Nat → Nat → Nat
  | [], _ => 9
  | x :: _, 0 => x
  | _ :: xs, n + 1 => Nat.add 3 (selectAdded xs n)
def entries : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 27, 1, 2, 3]
theorem entryEnd : selectEntry entries 15 = 27 := rfl
theorem entryShort : selectEntry entries 22 = 919 := rfl
theorem entryChanged : selectChanged entries 15 = 8 := rfl
theorem entryAdded : selectAdded entries 15 = 72 := rfl
theorem entryOpen (i : Nat) : selectEntry [1,2,3,4,i,6,7,8,i,10,i,12,i,14,15,16] 12 = i := rfl
theorem runShiftHigh : Nat.shiftRight (Nat.shiftLeft 19 33150) 33149 = 38 := rfl
theorem carryAcross : Nat.shiftRight (Nat.add (Nat.shiftLeft 1 13606) (Nat.shiftLeft 1 13606)) 13607 = 1 := rfl
theorem runLow : Nat.sub (Nat.add (Nat.shiftLeft 1 41001) 18446744073709551618)
    (Nat.shiftLeft 1 41001) = 18446744073709551618 := rfl
theorem runBorrow : Nat.shiftRight (Nat.sub (Nat.shiftLeft 1 33150) 1) 33086 =
    18446744073709551615 := rfl
theorem runDecimal : Nat.shiftRight (Nat.sub (Nat.shiftLeft 1 33150) 1) 33085 =
    36893488147419103231 := rfl
theorem runBoundary : Nat.shiftRight (Nat.sub (Nat.shiftLeft 1 13607)
    (Nat.shiftLeft 1 13606)) 13604 = 4 := rfl
theorem runSaturate : Nat.sub (Nat.shiftLeft 7 35000) (Nat.shiftLeft 1 35003) = 0 := rfl
theorem runZero : Nat.shiftRight (Nat.shiftLeft 1 41001) 41002 = 0 := rfl
set_option shiftLeft.threshold 104002 in
theorem runProduct : Nat.sub
    (Nat.mul (Nat.sub (Nat.shiftLeft 1 60001) 1) (Nat.sub (Nat.shiftLeft 1 44000) 1))
    (Nat.sub (Nat.sub (Nat.shiftLeft 1 104001) (Nat.shiftLeft 1 60001))
      (Nat.shiftLeft 1 44000)) = 1 := rfl
theorem runPredecessor : Nat.shiftRight (earlierNat (Nat.shiftLeft 1 45000)) 44998 = 3 := rfl
theorem runEqual : Nat.beq (Nat.shiftLeft 3 50000)
    (Nat.add (Nat.shiftLeft 1 50000) (Nat.shiftLeft 1 50001)) = true := rfl
theorem runCompare : Nat.ble (Nat.shiftLeft 1 45000) (Nat.shiftLeft 2 44998) = false := rfl
set_option exponentiation.threshold 65536 in
theorem limbPowZero : Nat.pow (Nat.shiftLeft 1 51001) 0 = 1 := rfl
set_option exponentiation.threshold 65536 in
theorem limbPowSmall : Nat.shiftRight (Nat.pow 3 9301) 14723 = 436680 := rfl
set_option exponentiation.threshold 65536 in
theorem limbPowLarge : Nat.shiftRight (Nat.pow 1000003 32000) 637800 = 1289 := rfl
set_option exponentiation.threshold 65536 in
theorem limbPowCarry : Nat.shiftRight (Nat.pow 18446744073709551617 257) 16384 = 18446744073709551873 := rfl
theorem limbDivCuts : Nat.shiftRight (Nat.div (Nat.sub (Nat.shiftLeft 1 40000) 1) (Nat.sub (Nat.shiftLeft 1 400) 1)) 39598 = 4 := rfl
theorem limbDivNear : Nat.div (Nat.shiftLeft 17 40011) (Nat.shiftLeft 9 40011) = 1 := rfl
theorem limbDivSmall : Nat.div 87 (Nat.shiftLeft 1 18000) = 0 := rfl
theorem limbDivZero : Nat.div (Nat.shiftLeft 1 25000) 0 = 0 := rfl
theorem limbModZero : Nat.shiftRight (Nat.mod (Nat.shiftLeft 7 25000) 0) 25000 = 7 := rfl
theorem limbModWide : Nat.mod (Nat.add (Nat.shiftLeft 9 25000) 13) (Nat.shiftLeft 3 24999) = 13 := rfl
set_option exponentiation.threshold 65536 in
theorem limbModBits : Nat.mod (Nat.pow 1000003 32000) 2305843009213693951 = 34238353347407940 := rfl
theorem limbModEdge : Nat.mod (Nat.sub (Nat.shiftLeft 1 50123) 1) 18446744073709551613 = 11567601610119991039 := rfl
theorem limbModUnit : Nat.mod (Nat.shiftLeft 1 18000) 1 = 0 := rfl
set_option exponentiation.threshold 65536 in
theorem limbHalf : Nat.shiftRight (Nat.div (Nat.pow 1000003 32000) 2) 637800 = 644 := rfl
theorem limbRadixQuot : Nat.shiftRight (Nat.div (Nat.shiftLeft 19 44040) 4294967296) 44008 = 19 := rfl
theorem limbRadixMod : Nat.mod (Nat.add (Nat.shiftLeft 1 20000) 4294967295) 4294967296 = 4294967295 := rfl
set_option exponentiation.threshold 65536 in
theorem limbQuotCarry : Nat.shiftRight (Nat.div (Nat.pow 5 7100) 4277777777) 16431 = 6791314 := rfl
set_option exponentiation.threshold 65536 in
theorem limbShortMod : Nat.mod (Nat.pow 5 7100) 4277777777 = 427851113 := rfl
set_option exponentiation.threshold 4294967295 in
theorem limbOneMax : Nat.pow 1 4294967295 = 1 := rfl
set_option exponentiation.threshold 4294967295 in
theorem limbZeroMax : Nat.pow 0 4294967295 = 0 := rfl
theorem colAndWord : Nat.land 18446744072957914705 9223372041149743099 = 9223372040398106193 := rfl
theorem colAndWide : Nat.land 18446744073709551618 9223372036854775811 = 2 := rfl
theorem colAndRun : Nat.shiftRight (Nat.land (Nat.sub (Nat.shiftLeft 1 37828) 1) (Nat.shiftLeft 13 37825)) 37824 = 10 := rfl
theorem colAndLeft : Nat.land 0 123456789 = 0 := rfl
theorem colAndRight : Nat.land 123456789 0 = 0 := rfl
theorem colOrWord : Nat.lor 18446744072957914705 9223372041149743099 = 18446744073709551611 := rfl
theorem colOrWide : Nat.lor 18446744073709551618 9223372036854775811 = 27670116110564327427 := rfl
theorem colOrRun : Nat.shiftRight (Nat.lor (Nat.sub (Nat.shiftLeft 1 37828) 1) (Nat.shiftLeft 13 37825)) 37824 = 31 := rfl
theorem colOrLeft : Nat.lor 0 123456789 = 123456789 := rfl
theorem colOrRight : Nat.lor 123456789 0 = 123456789 := rfl
theorem colXorWord : Nat.xor 18446744072957914705 9223372041149743099 = 9223372033311445418 := rfl
theorem colXorWide : Nat.xor 18446744073709551618 9223372036854775811 = 27670116110564327425 := rfl
theorem colXorRun : Nat.shiftRight (Nat.xor (Nat.sub (Nat.shiftLeft 1 37828) 1) (Nat.shiftLeft 13 37825)) 37824 = 21 := rfl
theorem colXorLeft : Nat.xor 0 123456789 = 123456789 := rfl
theorem colXorRight : Nat.xor 123456789 0 = 123456789 := rfl
theorem packedCarry : Nat.succ 99999999999999999999999999999999999999 =
    100000000000000000000000000000000000000 := rfl
theorem packedBack : Nat.sub 100000000000000000000000000000000000000 1 =
    99999999999999999999999999999999999999 := rfl
theorem packedFirst : Nat.sub 1393796574908163946345982396544122221494272 1393796574908163946345982392040522594123776 =
    4503599627370496 := rfl
theorem packedMiddle : Nat.sub 1393796657984913682903224448528463861645312 1393796574908163946345982392040522594123776 =
    83076749736557242056487941267521536 := rfl
theorem packedLast : Nat.sub 1570807929387536079817305702829066913209207600238192230400 1569275433846670190958947355801916604025588861116008628224 =
    1532495540865888858358347027150309183618739122183602176 := rfl
theorem packedOdd : Nat.add (Nat.shiftLeft 1 140) 9123456789 =
    1393796574908163946345982392040531717580565 := rfl
theorem packedEven : Nat.add (Nat.shiftLeft 1 190) 9988776655 =
    1569275433846670190958947355801916604025588861125997404879 := rfl
theorem packedPower : Nat.pow 100000000000000000000000000000000000011 2 =
    10000000000000000000000000000000000002200000000000000000000000000000000000121 := rfl
theorem packedFold : Nat.div 1569275433846670190958947355801916604025588861116008628301 1393796574908163946345982392040522594123776 =
    1125899906842624 := rfl
theorem packedRepeat : Nat.sub (Nat.add (Nat.shiftLeft 1 601) 1393796574908163946345982392040522594123785) 1393796574908163946345982392040522594123784 =
    8299031137761985917024815727382322302024892464484873799991314659381305622825816292799414097894207588576395773222601578364790302150823550615773749668227927374122363606803019047370753 := rfl
noncomputable def spineOrder : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun a b => Nat.add (Nat.mul 100 a) b) (fun _ ih a b => ih b a)
noncomputable def spineForce (v : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (f 0) (fun n _ => f (Nat.succ n)) v
noncomputable def spineCount : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun a => a)
    (fun _ ih a => spineForce (Nat.add a 1) (fun b => ih b))
theorem spineOdd : spineOrder 5 4 2 = 204 := rfl
theorem spineEven : spineOrder 6 4 2 = 402 := rfl
theorem spineBase : spineOrder 0 3 8 = 308 := rfl
set_option maxHeartbeats 16000000 in
theorem spineNested : Nat.mul 3 (spineCount 2400 7) = 7221 := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem spineChain : Nat.mul 2 (spineCount 1300 (spineCount 1200 1)) = 5002 := by decide +kernel
def leafChoose (x y : Nat) : Nat → Nat := fun z => Nat.add x (Nat.add y z)
theorem leafNested : leafChoose 6 8 9 = 23 := rfl
theorem leafCaptured : (fun x y : Nat => (fun _z : Nat => x) y) 5 6 = 5 := rfl
theorem leafOrder : (fun x y z : Nat => Nat.sub x (Nat.sub y z)) 9 7 4 = 6 := rfl
theorem shiftedWord : Nat.shiftLeft 9 2 = 36 := rfl
theorem unshiftedWord : Nat.shiftRight 37 2 = 9 := rfl
theorem shiftedWide : Nat.shiftLeft 3 64 = 55340232221128654848 := rfl
theorem unshiftedWide : Nat.shiftRight 55340232221128654848 64 = 3 := rfl
theorem emptyShift : Nat.shiftLeft 0 18446744073709551616 = 0 := rfl
theorem hugeShift : Nat.shiftRight 42 18446744073709551616 = 0 := rfl
theorem natPow32 : (2 : Nat) ^ 32 = 4294967296 := rfl
theorem natPow64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
theorem natPow128 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := rfl
theorem bigSucc : Nat.succ 18446744073709551615 = 18446744073709551616 := rfl
theorem bigProd : (4294967296 : Nat) * 4294967296 = 18446744073709551616 := rfl
theorem bigSum : (18446744073709551616 : Nat) + 1 = 18446744073709551617 := rfl
theorem bigDecide : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
theorem bigLe : (18446744073709551616 : Nat) ≤ 18446744073709551617 := by decide
theorem decNat : Nat.beq 11 11 = true := rfl
theorem addNat : Nat.add 8192 16384 = 24576 := rfl
theorem mulNat : Nat.mul 10000 45 = 450000 := rfl
def Nat.firstTest (a _b : Nat) : Nat := a
theorem evalFirstTest : Nat.firstTest 4 5 = 4 := rfl
def Nat.zeroTest (_a _b : Nat) : Bool := false
theorem evalZeroTest : Nat.zeroTest 3 3 = false := rfl
LEAN
lean -DwarningAsError=true -o Elementary.olean Elementary.lean
for n in PairTree TwinTree Marked LeftSteps Relates LayerA; do
  leanexport Elementary -- "$n" > "$n.ndjson"
  grep -Fq "\"str\":\"$n\"" "$n.ndjson"
  grep -Fq '{"inductive":' "$n.ndjson"
done
for n in treeSum groveSum pairSum stemValue idU withLet sealed keep keep₂ boolId swap either inc two regroup regroupSucc throwRefl catchRefl quotientApp quotientPred structElim foldedProjection \
      distinctSeals proofParameter betaParameter \
      emptyNeutral markerEta dataFieldEq colorEq fieldEta letWitnessEq \
      transportedProof transportedData \
      sharedPair sharedEq sharedLocal sharedDeep dataWindow proofWindow proofCascade letWindow7 letWindow8 \
      sharedBeta sharedBetaTail \
      pairCountOne wrapPair markedOne stepsCross layerScoreOne scopedForall scopedMapped scopedUnder relatesSelf projectedCall projectedLarge projectedLocal projectedLocalRev \
      projectedMixed projectedMixedRev samePoint wideApply etaPair etaPairRev \
      indexClosed indexValue \
      opaqueWitness opaqueWitnessRev opaqueValue opaqueValueRev \
      nestedProof nestedProofRev nestedData nestedDataRev \
      branchEmpty branchCons \
      lambdaDomainEq \
      nulOnly nulLeading nulMiddle nulExpansion \
      unicodeRefl emptyRefl decideString subRefl truncateSub \
      divRefl remRefl divLarge remLarge divZero remZero divSmall remSmall zeroMod modOpen \
      bigDiv bigMod wideDiv wideMod wideSmall wideSub wideModZero wideDivZero \
    checkedArgs dependentArgs revealedTail splitArgs equalPrefix betaScoped betaDirect twinApply twinOrder applyOperation applyPredicate relatedInputs sharedSub letPair wrapLet \
      telescopeProof telescopeData telescopeOther hiddenProof \
      deepSubst groupedImp impredDomain mixedOffset nestedSucc maxWord aboveWord sameBig manyDigits \
      wideEarlier widerEarlier openPredecessor openOffset oneLargePow zeroLargePow \
      residueLarge residueOdd residueWrap residueUnit residueZero resumeConversion tripProduct projectionFirst projectionCost sharedHeadField sameProducer \
      heldAddOffset heldMulOffset openBranches selectedMajor foldOffsets unfoldOffsets foldListOffset rawOffsets foldedPrimitive openPrimitive \
      chosenPair foldValues takeLeft takeRight selectBoth dropInput \
      nextAtTwo nextOpen twoSteps twoStepsSymm zeroStep manySteps \
      entryEnd entryShort entryChanged entryAdded entryOpen \
      limbPowZero limbPowSmall limbPowLarge limbPowCarry limbDivCuts \
      limbDivNear limbDivSmall limbDivZero limbModZero limbModWide \
      limbModBits limbModEdge limbModUnit \
      limbHalf limbRadixQuot limbRadixMod limbQuotCarry limbShortMod \
      limbOneMax limbZeroMax \
      colAndWord colAndWide colAndRun colAndLeft colAndRight \
      colOrWord colOrWide colOrRun colOrLeft colOrRight \
      colXorWord colXorWide colXorRun colXorLeft colXorRight \
      packedCarry packedBack packedFirst packedMiddle packedLast \
      packedOdd packedEven packedPower packedFold packedRepeat \
      spineOdd spineEven spineBase spineNested spineChain \
      leafNested leafCaptured leafOrder \
      runShiftHigh carryAcross runLow runBorrow runDecimal runBoundary runSaturate \
      runZero runProduct runPredecessor runEqual runCompare \
shiftedWord unshiftedWord shiftedWide unshiftedWide emptyShift hugeShift \
      natPow32 natPow64 natPow128 bigSucc bigProd bigSum bigDecide bigLe \
      decNat addNat mulNat evalFirstTest evalZeroTest; do
  leanexport Elementary -- "$n" > "$n.ndjson"
  grep -q "\"str\":\"$n\"" "$n.ndjson"
  grep -Eq '^\{"(thm|def|opaque)"' "$n.ndjson"
done
leanexport Elementary -- arrowTy AliasRec AliasFn > AliasCtor.ndjson
grep -q '"str":"AliasFn"' AliasCtor.ndjson
# Reuse earlier definitions and re-enter open contexts after two large checks.
leanexport Elementary -- foldListOffset chosenPair > scratchUse.ndjson
leanexport Elementary -- witnessProof > witnessProof.ndjson
leanexport Elementary -- witnessData witnessOther > witnesses.ndjson
leanexport Elementary -- telescopeProof telescopeData telescopeOther > telescope.ndjson
leanexport Elementary -- Contra Stem > withContra.ndjson
leanexport Elementary -- ContraChoice ChoiceUnary > choicePair.ndjson
leanexport Elementary -- ChoiceTree > ChoiceTree.ndjson
leanexport Elementary -- BadGraph BadBag NestedRecord > wrappedData.ndjson
leanexport Elementary -- ContraPacket PacketTree > bothPackets.ndjson
leanexport Elementary -- NegativeFirst LeftStore > bothFirst.ndjson
leanexport Elementary -- ContraDelayed NestedStore > covStore.ndjson
leanexport Elementary -- NegativeMap Dictionary > mapTrees.ndjson
leanexport Lean.Data.Json.Basic -- Lean.Json > mapJson.ndjson
leanexport Lean.Data.PersistentHashMap -- Lean.PersistentHashMap.Node > hashMapNode.ndjson
for n in EmptyStem BranchChain Tree Grove GroveA BranchArrow PredWitness ExposedField LargeCarrier; do
  leanexport Elementary -- "$n" > "$n.ndjson"
  grep -q '^{"inductive":' "$n.ndjson"
done
leanexport Init.Data.Int.DivMod.Bootstrap -- Int.emod_add_mul_ediv > intDivMod.ndjson
leanexport Init.Data.Fin.Lemmas -- Fin.reverseInduction > finReverse.ndjson
leanexport Init.Data.String.Decode -- \
    '_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₄_eq_some_iff_utf8EncodeChar_eq' > decodeFour.ndjson
grep -Fq '"str":"assemble₄_eq_some_iff_utf8EncodeChar_eq"' decodeFour.ndjson
leanexport Init.Data.List.Sort.Impl -- \
    '_private.Init.Data.List.Sort.Impl.0.List.MergeSort.Internal.mergeSortTR₂.run._mutual.eq_def' > sortRun.ndjson
grep -Fq '"str":"mergeSortTR₂"' sortRun.ndjson
grep -Fq '"str":"eq_def"' sortRun.ndjson
leanexport Init -- "Int.Internal.Linear.Expr.toPoly'_k.go_eq" > linearGo.ndjson
grep -Fq '"str":"go_eq"' linearGo.ndjson
leanexport Init.Data.SInt.Lemmas -- \
    '_private.Init.Data.SInt.Lemmas.0.Int32.toISize_ne_minValue._proof_1_3' > intWidth.ndjson
grep -Fq '"str":"_proof_1_3"' intWidth.ndjson
leanexport Init.Data.UInt.Bitwise -- UInt8.not_neg_one > uint8Complement.ndjson
grep -Fq '"str":"not_neg_one"' uint8Complement.ndjson
leanexport Init.Data.UInt.Bitwise -- UInt64.not_neg_one > uint64Complement.ndjson
grep -Fq '"str":"not_neg_one"' uint64Complement.ndjson
leanexport Init.Data.Nat.Mod -- Nat.mul_lt_mul_left > natMulLt.ndjson
grep -Fq '"str":"emod_add_mul_ediv"' intDivMod.ndjson
grep -Fq '"str":"reverseInduction"' finReverse.ndjson
grep -Fq '"str":"mul_lt_mul_left"' natMulLt.ndjson
leanexport Init.Data.List.Lemmas -- PUnit.ext_iff > punitExt.ndjson
grep -Fq '"str":"ext_iff"' punitExt.ndjson
leanexport Init.Data.String.Basic -- UInt8.size_dvd_usizeSize > sizeDivides.ndjson
grep -Fq '"str":"size_dvd_usizeSize"' sizeDivides.ndjson
grep -q '^{"thm":' sizeDivides.ndjson
leanexport Init.Data.List.Basic -- List.map_eq_mapTR > mapTR.ndjson
leanexport Init.Data.Array.Basic -- Lean.Meta.Simp.Config.noConfusionType > simpCases.ndjson
leanexport Init.PropLemmas -- Lean.Meta.instReprConfig_1.repr > reprConfig.ndjson
grep -Fq '"str":"map_eq_mapTR"' mapTR.ndjson
grep -Fq '"str":"noConfusionType"' simpCases.ndjson
grep -Fq '"str":"instReprConfig_1"' reprConfig.ndjson
leanexport Init.Prelude -- 'Lean.Syntax.getHeadInfo?' > 'Lean.Syntax.getHeadInfo?.ndjson'
grep -Fq '"str":"getHeadInfo?"' 'Lean.Syntax.getHeadInfo?.ndjson'
for n in List.below Fin.noConfusion BitVec.noConfusion DecidableRel; do
  leanexport Init.Prelude -- "$n" > "$n.ndjson"
  grep -q '"def"' "$n.ndjson"
  grep -Fq "\"str\":\"${n##*.}\"" "$n.ndjson"
done
for n in BitVec.decEq._proof_1 Classical.choice Quot.sound Nat.modCore_lt Trans.noConfusion; do
  leanexport Init.Prelude -- "$n" > "$n.ndjson"
done
leanexport Init -- propext > propext.ndjson
leanexport Init.Prelude -- sorryAx > Missing.ndjson
grep -q '^{"thm":' BitVec.decEq._proof_1.ndjson
grep -q '^{"quot":' Quot.sound.ndjson
leanexport Init.Prelude -- eq_of_heq > eq_of_heq.ndjson
grep -q '"str":"eq_of_heq"' eq_of_heq.ndjson
grep -q '^{"thm":' eq_of_heq.ndjson
leanexport Init.Prelude -- MonadExceptOf.noConfusionType > noConfusion.ndjson
grep -q '"str":"noConfusionType"' noConfusion.ndjson
grep -q '^{"def":' noConfusion.ndjson
leanexport Elementary -- OtherEq > OtherEq.ndjson
grep -q '"str":"OtherEq"' OtherEq.ndjson
grep -q '^{"inductive":' OtherEq.ndjson
printf 'theorem falseId (P Q : Prop) (p : P) : Q := p\n' > Wrong.lean
if lean -DwarningAsError=true Wrong.lean > wrong.log 2>&1; then
  echo "Official Lean accepted the invalid statement" >&2
  exit 1
fi
grep -qi 'type mismatch' wrong.log
cat > WrongSeal.lean <<'LEAN'
opaque alphaSeal : Nat := 1
opaque betaSeal : Nat := 2
theorem switched : alphaSeal = alphaSeal := Eq.refl betaSeal
LEAN
if lean -DwarningAsError=true WrongSeal.lean > wrong_seal.log 2>&1; then
  echo "Lean unexpectedly accepted distinct opaque terms" >&2
  exit 1
fi
grep -qi 'type mismatch' wrong_seal.log
printf 'theorem falseSum : 1 + 1 = 3 := rfl\n' > WrongSum.lean
if lean -DwarningAsError=true WrongSum.lean > wrong_sum.log 2>&1; then
  echo "Official Lean accepted a wrong sum" >&2
  exit 1
fi
grep -qi 'error:' wrong_sum.log
printf 'theorem falseBig : (18446744073709551616 : Nat) = 18446744073709551617 := rfl\n' > WrongBig.lean
if lean -DwarningAsError=true WrongBig.lean > wrong_big.log 2>&1; then
  echo "Official Lean accepted distinct natural literals as equal" >&2
  exit 1
fi
grep -qi 'error:' wrong_big.log

cat > LegacyImax.lean <<'LEAN'
universe u v
def imaxAbsorb (_a : Sort u) (_b : Sort v) (α : Sort (imax u v)) : Sort (max (imax u v) v) := α
LEAN
if lean -DwarningAsError=true LegacyImax.lean > legacy_imax.log 2>&1; then
  echo "Expected the pinned 4.37 kernel to reject imax absorption" >&2
  exit 1
fi
grep -qi 'type mismatch' legacy_imax.log

# These are mutations of test data, never an alternative checker.
python3 - <<'PY'
import copy
import json
from pathlib import Path

def rows(name):
    return [json.loads(row) for row in Path(name + ".ndjson").read_text().splitlines()]

def dump(name, data, **options):
    Path(name + ".ndjson").write_text("\n".join(json.dumps(r, **options) for r in data))

# Use the same DAG for the compact and general paths. Include every
# compact layout, whitespace, escaped keys, and noncanonical key order.
base = rows("two")
def canonical(row):
    return json.dumps(row, separators=(",", ":"), ensure_ascii=False)
def single_change(name, key, change):
    data = [canonical(r) for r in base]
    i = next(i for i, r in enumerate(base) if key in r and
             (key != "const" or not r[key]["us"]))
    old = data[i]
    data[i] = change(copy.deepcopy(base[i]), old)
    assert data[i] != old
    Path(name + ".ndjson").write_text("\n".join(data))
dump("spaced_two", base)
dump("compact_two", base, separators=(",", ":"))
dump("reordered_two", [dict(reversed(r.items())) for r in base], separators=(",", ":"))
single_change("escaped_two", "app", lambda _, s: s.replace('"fn"', '"\\u0066n"'))
single_change("app_digit", "app", lambda _, s: s.replace('"arg":', '"arg":0'))
single_change("app_suffix", "app", lambda _, s: s + "x")
single_change("app_end", "app", lambda _, s: s[:-1])
single_change("app_empty", "app", lambda r, s: s.replace('"fn":' + str(r["app"]["fn"]), '"fn":'))
single_change("const_long", "const", lambda _, s: s.replace('"name":', '"name":18446744073709551616'))
single_change("const_null", "const", lambda r, s: s.replace('"name":' + str(r["const"]["name"]), '"name":0'))
single_change("binder_missing", "lam", lambda _, s: s.replace('"type":', '"tYpe":'))
single_change("binder_kind", "forallE",
              lambda r, s: s.replace('"' + r["forallE"]["binderInfo"] + '"', '"invalid"'))
def self_ref(r, key, field):
    r[key][field] = r["ie"]
    return canonical(r)
for key, field in (("app", "fn"), ("app", "arg"), ("lam", "body"), ("forallE", "type")):
    single_change("self_" + field, key, lambda r, _: self_ref(r, key, field))

# Keep both lambda binders but use the first argument twice in the
# recursive major. Copy the path to the rule root to isolate the edit.
x = rows("BranchArrow")
block = x.pop()
terms = [r for r in x if "ie" in r]
rule = next(p for r in block["inductive"]["recs"] for p in r["rules"]
            if p["ctor"] == block["inductive"]["ctors"][1]["name"])
parents = []
t = terms[rule["rhs"]]
while "lam" in t:
    parents.append(("lam", "body", t["lam"]))
    t = terms[t["lam"]["body"]]
for key, child in (("app", "arg"), ("lam", "body"), ("lam", "body"), ("app", "arg")):
    parents.append((key, child, t[key]))
    t = terms[t[key][child]]
major = t["app"]
first = terms[major["fn"]]["app"]["arg"]
assert terms[first]["bvar"] == 1 and terms[major["arg"]]["bvar"] == 0
x.append({"ie": len(terms), "app": dict(major, arg=first)})
for key, child, payload in reversed(parents):
    x.append({"ie": x[-1]["ie"] + 1, key: {**payload, child: x[-1]["ie"]}})
rule["rhs"] = x[-1]["ie"]
dump("repeated_local", x + [block])

# The same family occurs first in a direct field, then under an arrow
# in the domain of the second field. The second occurrence is forbidden.
x = rows("SharedDomain")
terms = {r["ie"]: r for r in x if "ie" in r}
ctor = x[-1]["inductive"]["ctors"][0]
first = terms[ctor["type"]]["forallE"]
second = terms[first["body"]]["forallE"]
pair = terms[terms[second["type"]]["forallE"]["type"]]["app"]
assert terms[pair["fn"]]["app"]["arg"] == pair["arg"]
assert first["type"] < pair["fn"]
pair["arg"] = first["type"]
dump("shared_negative", x)

# A mutual block must have matching members, universes, minor premises
# and complete, distinct recursors, including all auxiliary equations.
x = rows("GroveA")
group = x[-1]["inductive"]
group["types"][1]["all"].reverse()
dump("mutual_order", x)
group["types"][1]["all"].reverse()
group["types"][1]["name"] = group["types"][0]["name"]
dump("mutual_header", x)
x = rows("GroveA")
terms = {r["ie"]: r for r in x if "ie" in r}
root = x[-1]["inductive"]["ctors"][0]
outer = terms[root["type"]]["forallE"]
inner = terms[terms[outer["body"]]["forallE"]["body"]]["forallE"]
# Replace GroveB a by (GroveB a -> a) in a field of GroveA a.
target = next(k for k, r in terms.items() if r.get("bvar") == 2)
for typ, body in ((inner["type"], target), (len(terms), inner["body"]),
                  (terms[outer["body"]]["forallE"]["type"], len(terms) + 1),
                  (outer["type"], len(terms) + 2)):
    x.insert(-1, {"ie": len(terms), "forallE": dict(outer, type=typ, body=body)})
    terms[len(terms)] = x[-2]
root["type"] = len(terms) - 1
dump("mutual_negative", x)
# Use a type parameter in function domain position. Ordinary declarations
# of Contra are valid, but its argument cannot justify nested recursion.
# Replace the single-payload sum with a variant whose last parameter
# appears in a function domain. Both types are valid on their own.
x = rows("choicePair")
ids = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
boundary = next(i for i, r in enumerate(x)
                if "inductive" in r and r["inductive"]["types"][0]["name"] == ids["CellChoice"])
uses = [r["const"] for r in x[boundary+1:]
        if r.get("const", {}).get("name") == ids["CellChoice"]]
assert uses
for use in uses:
    use["name"] = ids["ContraChoice"]
dump("choice_negative", x)

# Preserve the outer tree while corrupting the third nested recursor.
for case in ("choice_fields", "choice_result", "choice_duplicate"):
    x = rows("ChoiceTree")
    aux = next(rec for rec in x[-1]["inductive"]["recs"] if len(rec["rules"]) == 3)
    both, single, empty = aux["rules"]
    assert [both["nfields"], single["nfields"], empty["nfields"]] == [2, 1, 0]
    if case == "choice_fields":
        single["nfields"] = 0
    elif case == "choice_result":
        empty["rhs"] = single["rhs"]
    else:
        both["ctor"] = single["ctor"]
    dump(case, x)

# Reuse a checked container with a negative domain in place of
# the corresponding wrapper, keeping the number of fields fixed.
for case, good, bad in (("badBagField", "PlainBag", "BadBag"),
                        ("badGraphField", "PlainGraph", "BadGraph")):
    x = rows("wrappedData")
    names = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
    boundary = next(i for i, r in enumerate(x) if "inductive" in r and
                    r["inductive"]["types"][0]["name"] == names[good])
    uses = [r["const"] for r in x[boundary+1:] if r.get("const", {}).get("name") == names[good]]
    assert uses
    for use in uses:
        use["name"] = names[bad]
    dump(case, x)

# The first three constructors agree. The final payload contains a
# negative occurrence, so testing a prefix of the constructors is insufficient.
x = rows("bothPackets")
ids = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
boundary = next(i for i, r in enumerate(x) if "inductive" in r and
                r["inductive"]["types"][0]["name"] == ids["Packet"])
uses = [r["const"] for r in x[boundary+1:] if r.get("const", {}).get("name") == ids["Packet"]]
assert uses
for use in uses:
    use["name"] = ids["ContraPacket"]
dump("negativePacket", x)
x = rows("bothPackets")
aux = next(rec for rec in x[-1]["inductive"]["recs"] if len(rec["rules"]) == 4)
aux["rules"][-1]["rhs"] = aux["rules"][1]["rhs"]
dump("badPacketRec", x)

# The neutral pair supplies its own type parameters. Replacing either
# equality's right hand side with the unrelated base argument must fail.
for name in ("etaPair", "etaPairRev"):
    x = rows(name)
    terms = {r["ie"]: r for r in x if "ie" in r}
    goal = terms[x[-1]["thm"]["type"]]
    for _ in range(3):
        goal = terms[goal["forallE"]["body"]]
    base = next(i for i, t in terms.items() if t.get("bvar") == 0)
    assert base < goal["ie"] and terms[goal["app"]["arg"]]["app"]
    goal["app"]["arg"] = base
    dump("wrong_" + name, x)

x = rows("indexClosed")
next(r for r in x if r.get("natVal") == "22")["natVal"] = "21"
dump("wrongIndexClosed", x)

# Keep both ordinary declarations intact. Replace a later nested
# application by a map whose payload occurs in a function domain.
x = rows("mapTrees")
ids = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
boundary = next(i for i, r in enumerate(x) if "inductive" in r and
                r["inductive"]["types"][0]["name"] == ids["MapData"])
uses = [r["const"] for r in x[boundary+1:] if r.get("const", {}).get("name") == ids["MapData"]]
assert uses
for use in uses:
    use["name"] = ids["NegativeMap"]
dump("negativeMap", x)
x = rows("mapTrees")
tree = next(r for r in x if "inductive" in r and
            r["inductive"]["types"][0]["name"] == ids["KeyTree"])
ctor = tree["inductive"]["ctors"][0]["name"]
aux = next(r for r in x[-1]["inductive"]["recs"] if r["rules"][0]["ctor"] == ctor)
aux["rules"][0]["rhs"] = aux["rules"][1]["rhs"]
dump("badMapRec", x)

# Replace a delayed value by a function with a parameter in its domain.
x = rows("covStore")
ids = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
boundary = next(i for i, r in enumerate(x) if "inductive" in r and
                r["inductive"]["types"][0]["name"] == ids["DelayedData"])
uses = [r["const"] for r in x[boundary+1:] if r.get("const", {}).get("name") == ids["DelayedData"]]
assert uses
for use in uses:
    use["name"] = ids["ContraDelayed"]
dump("negativeDelay", x)
x = rows("covStore")
tree = next(r for r in x if "inductive" in r and
            r["inductive"]["types"][0]["name"] == ids["BranchData"])
ctor = tree["inductive"]["ctors"][0]["name"]
aux = next(r for r in x[-1]["inductive"]["recs"] if r["rules"][0]["ctor"] == ctor)
aux["rules"][0]["rhs"] = aux["rules"][1]["rhs"]
dump("badStoreRec", x)

# The first payload must also stay positive.
x = rows("bothFirst")
ids = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
boundary = next(i for i, r in enumerate(x) if "inductive" in r and
                r["inductive"]["types"][0]["name"] == ids["SeparatedData"])
uses = [r["const"] for r in x[boundary+1:] if r.get("const", {}).get("name") == ids["SeparatedData"]]
assert uses
for use in uses:
    use["name"] = ids["NegativeFirst"]
dump("negativeFirst", x)

# A definitionally equal body is insufficient for generated group metadata.
x = rows("freshCopy")
ids = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
defs = [r["def"] for r in x if "def" in r]
original = next(d for d in defs if d["name"] == ids["sourcePair"])
other = next(d for d in defs if d["name"] == ids["otherPair"])
alias = next(d for d in defs if d["all"] == [original["name"]] and d != original)
assert alias["type"] == original["type"] == other["type"]
assert alias["value"] == original["value"] != other["value"]
alias["value"] = other["value"]
dump("copyOtherBody", x)
alias["value"] = original["value"]
alias["levelParams"].reverse()
dump("copyReverseLevels", x)
alias["levelParams"].reverse()
alias["all"] = [other["name"]]
dump("copyOtherGroup", x)
alias["all"] = [original["name"]]
marker = next(r["str"] for r in x if r.get("str", {}).get("str") == "_hygCtx" and
              r["in"] > original["name"])
marker["str"] = "_changed"
dump("copyOtherMarker", x)

# Recheck a closed Boolean claim and consume it in a later theorem.
x = rows("claims")
ids = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
def byName(label):
    return next(r for r in x if r.get("thm", {}).get("name") == ids[label])
claim = byName("byComputation")
otherType = byName("falseComputation")["thm"]["type"]
original = claim.pop("thm")
claim["axiom"] = {k: original[k] for k in ("levelParams", "name", "type")}
claim["axiom"]["isUnsafe"] = False
dump("computedClaim", x)
claim["axiom"]["isUnsafe"] = True
dump("unsafeClaim", x)
claim["axiom"]["isUnsafe"] = False
terms = {r["ie"]: r for r in x if "ie" in r}
target = terms[original["type"]]["app"]
assert terms[otherType]["app"]["arg"] != target["arg"]
target["fn"] = terms[otherType]["app"]["fn"]
dump("falseClaim", x)

# Reordered copies retain ordinary declaration checking and need a matching source at EOF.
x = rows("freshCopy")
ids = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
defs = [r["def"] for r in x if "def" in r]
original = next(d for d in defs if d["name"] == ids["sourcePair"])
other = next(d for d in defs if d["name"] == ids["otherPair"])
alias = next(d for d in defs if d["all"] == [original["name"]] and d != original)
assert alias["type"] == original["type"] == other["type"]
assert alias["value"] == original["value"] != other["value"]
src = x.pop(next(i for i,r in enumerate(x) if r.get("def") == original))
after = 1 + next(i for i,r in enumerate(x) if r.get("def") == alias)
dump("missingSource", x[:after])
x.insert(after, src)
dump("laterCopy", x)
original["value"] = other["value"]
dump("laterBody", x)
original["value"] = alias["value"]
original["levelParams"].reverse()
dump("laterLevels", x)

# A compiled structure eliminator uses its parent group and ordered projections.
x = rows("twinElim")
wrapper = next(r["def"] for r in x if "def" in r and r["def"]["all"] != [r["def"]["name"]])
owner, = wrapper["all"]
ind = next(r["inductive"] for r in x if "inductive" in r and r["inductive"]["ctors"][0]["induct"] == owner)
wrapper["all"] = [ind["recs"][0]["name"]]
dump("wrongTwinOwner", x)
wrapper["all"] = [owner]
proj = [r["proj"] for r in x if r.get("proj", {}).get("typeName") == owner]
assert [p["idx"] for p in proj] == [0, 1]
proj[1]["idx"] = 0
dump("repeatTwinField", x)
proj[1]["idx"] = 1
marker = next(r["str"] for r in x if r.get("str", {}).get("str") == "_hyg")
marker["str"] = "_copy"
dump("wrongTwinPath", x)

# Named accessors must reduce to the same ordered projections.
x = rows("coupleElim")
fields = {r["str"]["str"]: r["in"] for r in x if r.get("str", {}).get("str") in ("left", "right")}
accessor = next(r["const"] for r in x if r.get("const", {}).get("name") == fields["right"])
accessor["name"] = fields["left"]
dump("wrongAccessor", x)
accessor["name"] = fields["right"]
defs = {r["def"]["name"]:r["def"] for r in x if "def" in r}
defs[fields["right"]]["value"] = defs[fields["left"]]["value"]
dump("wrongAccessorBody", x)

x = rows("withContra")
names = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
terms = {r["ie"]: r for r in x if "ie" in r}
node = x[-1]["inductive"]["ctors"][1]
field = terms[node["type"]]["forallE"]["type"]
assert terms[terms[field]["app"]["fn"]]["const"]["name"] == names["Parcel"]
contra = next(k for k, r in terms.items() if r.get("const", {}).get("name") == names["Contra"])
assert contra < field
terms[field]["app"]["fn"] = contra
dump("negativeContainer", x)
x = rows("stemValue")
next(r for r in x if r.get("natVal") == "11")["natVal"] = "12"
dump("wrongStem", x)
for case in ("nested_count", "wrong_motive", "same_rec", "other_rule", "no_equation",
             "rec_universe", "rec_field", "wrong_minor"):
    x = rows("Tree")
    group = x[-1]["inductive"]
    parent, child = group["recs"]
    if case == "nested_count":
        group["types"][0]["numNested"] = 0
    elif case == "wrong_motive":
        parent["numMotives"] += 1
    elif case == "same_rec":
        child["type"] = parent["type"]
    elif case == "other_rule":
        child["rules"][0]["ctor"] = group["ctors"][0]["name"]
    elif case == "no_equation":
        child["rules"].pop()
    elif case == "rec_universe":
        child["levelParams"].reverse()
    else:
        terms = {r["ie"]: r for r in x if "ie" in r}
        body = parent["rules"][1]["rhs"]
        while "lam" in terms[body]:
            body = terms[body]["lam"]["body"]
        if case == "rec_field":
            call = terms[body]["app"]["arg"]
            terms[call]["app"]["arg"] = next(k for k, r in terms.items() if r.get("bvar") == 1)
        else:
            head = terms[body]["app"]["fn"]
            terms[head]["app"]["fn"] = next(k for k, r in terms.items() if r.get("bvar") == 4)
    dump(case, x)
x = rows("Lean.Syntax.getHeadInfo?")
decl = x[-1]["opaque"]
assert len(decl["all"]) == 2
decl["all"] = [decl["name"], decl["name"]]
dump("duplicate_group", x)
x = rows("groveSum")
answer = next(r for r in x if r.get("natVal") == "5")
answer["natVal"] = "6"
dump("wrong_nested_value", x)

# A proof-irrelevance result cannot cross into a different context
# with the same depth and the same pair of variable indices.
x = rows("threeScopes")
t = {r["ie"]: r for r in x if "ie" in r}
eqs = [r["thm"] for r in x if "thm" in r]
assert len(eqs) == 3
def right(d):
    ty = d["type"]
    while "forallE" in t[ty]:
        ty = t[ty]["forallE"]["body"]
    return t[ty]["app"]
assert t[right(eqs[1])["arg"]]["bvar"] == 1
assert t[right(eqs[0])["arg"]]["bvar"] == 0
right(eqs[1])["arg"] = right(eqs[0])["arg"]
dump("mixedScopes", x, separators=(",", ":"))
dump("dataOnly", [r for r in x if r.get("thm") != eqs[0]])

# Changing the witness of an existential is allowed only with a proof
# of the corresponding predicate. Replace hy with hx without changing y.
for name in ("nestedData", "nestedDataRev"):
    data = rows(name)
    terms = {r["ie"]: r for r in data if "ie" in r}
    target = terms[data[-1]["thm"]["type"]]
    for _ in range(2):
        target = terms[target["forallE"]["body"]]
    lhs = terms[terms[target["app"]["fn"]]["app"]["arg"]]
    rhs = terms[target["app"]["arg"]]
    outer, inner = (lhs, rhs) if name == "nestedData" else (rhs, lhs)
    first = terms[terms[outer["app"]["fn"]]["app"]["fn"]]
    assert first["app"]["arg"] == inner["ie"]
    nonzero = inner["app"]["arg"]
    assert terms[nonzero]["bvar"] == 1 and nonzero < outer["ie"]
    outer["app"]["arg"] = nonzero
    dump("wrong_" + name, data)

# A proof with an opaque head may agree with a transport by proof
# irrelevance. Replacing opaque data by its body must still fail.
for name in ("opaqueValue", "opaqueValueRev"):
    data = rows(name)
    terms = {r["ie"]: r for r in data if "ie" in r}
    target = terms[data[-1]["thm"]["type"]]
    for _ in range(3):
        target = terms[target["forallE"]["body"]]
    lhs = terms[terms[target["app"]["fn"]]["app"]["arg"]]
    rhs = terms[target["app"]["arg"]]
    hidden, transport = (lhs, rhs) if name == "opaqueValue" else (rhs, lhs)
    first = terms[terms[transport["app"]["fn"]]["app"]["fn"]]
    assert first["app"]["arg"] == hidden["ie"]
    raw = hidden["app"]["arg"]
    assert terms[raw]["bvar"] == 2 and raw < first["ie"]
    first["app"]["arg"] = raw
    dump("wrong_" + name, data)

data = rows("witnessProof")
terms = {r["ie"]: r for r in data if "ie" in r}
goal = terms[data[-1]["thm"]["type"]]
for _ in range(6):
    goal = terms[goal["forallE"]["body"]]
rhs = terms[goal["app"]["arg"]]
lhs = terms[terms[goal["app"]["fn"]]["app"]["arg"]]
right_arg = terms[rhs["app"]["arg"]]
left_arg = terms[lhs["app"]["arg"]]
hx = left_arg["app"]["arg"]
assert terms[hx]["bvar"] == 2 and terms[right_arg["app"]["arg"]]["bvar"] == 1
assert hx < right_arg["ie"]
right_arg["app"]["arg"] = hx
dump("wrong_witness_proof", data)

# Two elements of a subtype with distinct data are not interchangeable.
data = rows("witnesses")
last = [r["thm"] for r in data if "thm" in r][-2:]
assert last[0]["type"] != last[1]["type"] and last[0]["value"] != last[1]["value"]
last[1]["value"] = last[0]["value"]
dump("wrong_witness_data", data)

# Preserve expression sharing between the proof and data contexts.
# Earlier proof irrelevance cannot justify equality of two data values.
x = rows("telescope")
t = {r["ie"]: r for r in x if "ie" in r}
eqs = [r["thm"] for r in x if "thm" in r]
assert len(eqs) == 3
assert right(eqs[0])["arg"] == right(eqs[2])["arg"] != right(eqs[1])["arg"]
right(eqs[1])["arg"] = right(eqs[0])["arg"]
dump("wrong_telescope", x, separators=(",", ":"))
dump("wrong_data_result", [r for r in x if r.get("thm") != eqs[0]])

# The same bound variable must be checked under a compatible domain.
# Keep the right body untouched but replace the Nat alias with Bool.
x = rows("lambdaDomainEq")
terms = [r for r in x if "ie" in r]
flag = terms[x[-1]["thm"]["type"]]["forallE"]
goal = terms[terms[flag["body"]]["forallE"]["body"]]["app"]
lhs = terms[terms[goal["fn"]]["app"]["arg"]]["app"]
rhs = terms[goal["arg"]]["app"]
left = terms[lhs["arg"]]["lam"]
right = terms[rhs["arg"]]["lam"]
assert left["body"] == right["body"] and left["type"] != right["type"]
assert flag["type"] < rhs["arg"] and flag["type"] != right["type"]
right["type"] = flag["type"]
dump("wrong_lambda_domain", x)

# Change only a selected branch, keeping the replacement a Nat function.
# Equality must still check the results of both complete applications.
for case in ("branchEmpty", "branchCons"):
    data = rows(case)
    terms = [r for r in data if "ie" in r]
    goal = terms[data[-1]["thm"]["type"]]["app"]
    lhs = terms[terms[goal["fn"]]["app"]["arg"]]["app"]
    rhs = terms[goal["arg"]]
    selected = rhs if case == "branchEmpty" else terms[rhs["app"]["fn"]]
    other = terms[rhs["app"]["fn"]]["app"]["arg"] if case == "branchEmpty" else lhs["arg"]
    assert other < selected["ie"] and other != selected["app"]["arg"]
    assert terms[other]["lam"]["type"] == terms[selected["app"]["arg"]]["lam"]["type"]
    selected["app"]["arg"] = other
    dump("wrong_" + case, data)

# Keep both lets and the proof, but change the first initializer to n.
data = rows("dataWindow")
terms = {r["ie"]: r for r in data if "ie" in r}
body = terms[data[-1]["def"]["value"]]["lam"]["body"]
outer = terms[body]["letE"]
inner = terms[outer["body"]]["letE"]
n = terms[outer["value"]]["app"]["arg"]
assert terms[n]["bvar"] == 0 and inner["value"] == n
outer["value"] = n
dump("wrong_dataWindow", data)

# The first binding has type p. Seven more share its proof.
# At depth seven, index eight refers to the original proof of q.
data = rows("proofWindow")
terms = {r["ie"]: r for r in data if "ie" in r}
lets = [r for r in data if "letE" in r]
assert len(lets) == 8
assert terms[lets[-1]["letE"]["value"]]["bvar"] == 0
foreign = next(i for i, t in terms.items() if t.get("bvar") == 8)
assert foreign < lets[0]["ie"] and foreign != lets[0]["letE"]["value"]
lets[0]["letE"]["value"] = foreign
dump("wrong_proofWindow", data)

# Preserve the shared let spine and change x ≠ 12 to x ≠ x in its result.
data = rows("proofCascade")
terms = {r["ie"]: r for r in data if "ie" in r}
root = terms[data[-1]["thm"]["value"]]
for _ in range(2):
    root = terms[root["lam"]["body"]]
for _ in range(12):
    root = terms[root["letE"]["body"]]
assert root["bvar"] == 0
ty = terms[data[-1]["thm"]["type"]]
for _ in range(2):
    ty = terms[ty["forallE"]["body"]]
lhs = terms[ty["app"]["fn"]]["app"]["arg"]
assert terms[lhs]["bvar"] == 1 and lhs != ty["app"]["arg"]
ty["app"]["arg"] = lhs
dump("wrong_proofCascade", data)

# The last binding depends on the initializer across the scan boundary.
for count in (7, 8):
    name = "letWindow" + str(count)
    data = rows(name)
    lets = [r["letE"] for r in data if "letE" in r]
    assert len(lets) == count
    # Replace the final equality proof with the preceding natural number.
    assert lets[1]["value"] != lets[0]["value"]
    lets[0]["value"] = lets[1]["value"]
    dump("wrong_" + name, data)

# Structural descent must still check the innermost initializer of a long chain.
data = rows("sharedChain")
lets = [r["letE"] for r in data if "letE" in r]
assert len(lets) == 1024 and lets[0]["type"] != lets[0]["value"]
lets[0]["value"] = lets[0]["type"]
dump("wrong_sharedChain", data)

# A product recursor must recurse on the second field. The first
# field is in scope but has a different type.
for name in ("PairTree", "TwinTree"):
    data = rows(name)
    terms = {r["ie"]: r for r in data if "ie" in r}
    group = data[-1]["inductive"]
    rule = next(rec["rules"][0] for rec in group["recs"]
                if len(rec["rules"]) == 1 and rec["rules"][0]["nfields"] == 2)
    body = terms[rule["rhs"]]
    while "lam" in body:
        body = terms[body["lam"]["body"]]
    call = terms[body["app"]["arg"]]
    assert terms[call["app"]["arg"]]["bvar"] == 0
    first = next(i for i, r in terms.items() if r.get("bvar") == 1)
    assert first < call["ie"]
    call["app"]["arg"] = first
    dump("wrong_" + name, data)

# Change just one dependent index or one major in a recursive call.
def relation_body(term, key, count):
    for _ in range(count):
        term = terms[term[key]["body"]]
    return term


# In the last minor the second recursive field takes two arguments.
# Swap equal-typed arguments while keeping the number of lambdas fixed.
# Data motives carry the recursor universe and require every recursive call.
x = rows("LayerA")
block = x[-1]["inductive"]
recIds = {r["name"] for r in block["recs"]}
calls = [r["const"] for r in x if r.get("const", {}).get("name") in recIds]
assert len(recIds) == len(calls) == 3
assert len(calls[0]["us"]) == 1 and calls[0]["us"][0] != 0
u = calls[0]["us"][0]
calls[0]["us"][0] = 0
dump("wrongLayerUniverse", x)
calls[0]["us"][0] = u
saved = calls[-1]["name"]
calls[-1]["name"] = calls[0]["name"]
dump("wrongLayerCall", x)
calls[-1]["name"] = saved
rec = next(r for r in block["recs"] if len(r["rules"]) == 2)
last = rec["rules"].pop()
dump("missingLayerRule", x)
rec["rules"].append(last)
block["types"][0]["numIndices"] += 1
dump("wrongLayerIndex", x)

# The codomain must reduce to a sort with its own binder still live.
for name in ("scopedForall", "scopedMapped", "scopedUnder"):
    x = rows(name)
    terms = {r["ie"]: r for r in x if "ie" in r}
    ids = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
    nat = next(i for i,r in terms.items() if r.get("const", {}).get("name") == ids["Nat"])
    value = next(r["def"]["value"] for r in x if r.get("def", {}).get("name") == ids["scopedSort"])
    inner = terms[value]["lam"]["body"]
    assert nat < inner
    terms[inner]["lam"]["body"] = nat
    dump("notSort_" + name, x)

data = rows("LeftSteps")
terms = {r["ie"]: r for r in data if "ie" in r}
group = data[-1]["inductive"]
assert all(t["numParams"] == 1 and t["isReflexive"] for t in group["types"])
rec = next(r for r in group["recs"] if r["rules"][-1]["nfields"] == 3)
body = relation_body(terms[rec["rules"][-1]["rhs"]], "lam", 11)
call = relation_body(terms[body["app"]["arg"]], "lam", 2)
major = terms[call["app"]["arg"]]
first = terms[major["app"]["fn"]]
a, b = first["app"]["arg"], major["app"]["arg"]
assert terms[a]["bvar"] == 1 and terms[b]["bvar"] == 0
assert a < major["ie"] and b < first["ie"]
first["app"]["arg"], major["app"]["arg"] = b, a
dump("wrong_steps_order", data)
first["app"]["arg"], major["app"]["arg"] = a, b

# Replace the shared parameter of the recursive call with a local Nat.
prefix = call
for _ in range(9):
    prefix = terms[prefix["app"]["fn"]]
param = prefix["app"]["arg"]
assert terms[param]["bvar"] == 12 and b < prefix["ie"]
prefix["app"]["arg"] = b
dump("wrong_steps_parameter", data)
prefix["app"]["arg"] = param
group["types"][-1]["isReflexive"] = False
dump("wrong_steps_reflexive", data)

# The two versions carry the same hypothesis telescope. In both, the
# second hypothesis must apply the proof field to both local variables.
for name in ("LeftSteps", "Links38"):
    data = rows(name)
    terms = {r["ie"]: r for r in data if "ie" in r}
    rec = data[-1]["inductive"]["recs"][0]
    minor = relation_body(terms[rec["type"]], "forallE", 7)
    branch = terms[minor["forallE"]["type"]]
    binder = relation_body(branch, "forallE", 4)
    hyp = relation_body(terms[binder["forallE"]["type"]], "forallE", 2)
    major = terms[hyp["app"]["arg"]]
    first = terms[major["app"]["fn"]]
    a = first["app"]["arg"]
    assert terms[a]["bvar"] == 1 and terms[major["app"]["arg"]]["bvar"] == 0
    assert a < major["ie"]
    major["app"]["arg"] = a
    dump("wrong_steps_hyp_" + name, data)

data = rows("foldedProjection")
terms = {r["ie"]: r for r in data if "ie" in r}
target = terms[data[-1]["thm"]["type"]]
for _ in range(2):
    target = terms[target["forallE"]["body"]]
point = next(i for i, r in terms.items() if r.get("bvar") == 0)
assert point < target["ie"] and "app" in terms[target["app"]["arg"]]
target["app"]["arg"] = point
dump("wrong_folded_projection", data)

for field in (1, 2, 4):
    data = rows("wideApply")
    first = next(row["proj"] for row in data if "proj" in row and row["proj"]["idx"] == 0)
    first["idx"] = field
    dump(f"wrong_wide_{field}", data)

data = rows("wideApply")
projection = next(row for row in data if "proj" in row and row["proj"]["idx"] == 3)
other = next(row["ie"] for row in data if row.get("bvar") == 1)
assert other < projection["ie"]
projection["proj"]["struct"] = other
dump("wrong_wide_target", data)

for name in ("Relates", "Related38"):
    for arity in (1, 3):
        data = rows(name)
        group = data[-1]["inductive"]
        for declaration in (group["types"][0], group["recs"][0]):
            assert declaration["numIndices"] == declaration["numParams"] == 2
            declaration["numIndices"] = arity
        dump(f"wrong_fold_{arity}_{name}", data)
    data = rows(name)
    terms = {row["ie"]: row for row in data if "ie" in row}
    owner = data[-1]["inductive"]["types"][0]
    tail = terms[owner["type"]]
    for _ in range(owner["numParams"]):
        tail = terms[tail["forallE"]["body"]]
    assert terms[tail["app"]["arg"]]["bvar"] == 1
    invalid = next(i for i, t in terms.items() if t.get("bvar") == 0)
    assert invalid < tail["ie"]
    tail["app"]["arg"] = invalid
    dump("wrong_fold_argument_" + name, data)

data = rows("Marked")
terms = {r["ie"]: r for r in data if "ie" in r}
group = data[-1]["inductive"]
rec = next(r for r in group["recs"] if r["numIndices"] == 2)
assert len(rec["rules"]) == 2 and rec["rules"][1]["nfields"] == 4
body = relation_body(terms[rec["rules"][1]["rhs"]], "lam", 10)
call = terms[body["app"]["arg"]]
index = terms[call["app"]["fn"]]
assert terms[call["app"]["arg"]]["bvar"] == 0
assert terms[index["app"]["arg"]]["bvar"] == 2
a = next(i for i, r in terms.items() if r.get("bvar") == 3)
prior = next(i for i, r in terms.items() if r.get("bvar") == 1)
assert a < index["ie"] and prior < call["ie"]
old_arg = index["app"]["arg"]
index["app"]["arg"] = a
dump("wrong_relation_index", data)
index["app"]["arg"] = old_arg
call["app"]["arg"] = prior
dump("wrong_relation_major", data)

# A minor contains one induction hypothesis for each recursive field.
data = rows("Marked")
terms = {r["ie"]: r for r in data if "ie" in r}
group = data[-1]["inductive"]
rec = next(r for r in group["recs"] if r["numIndices"] == 2)
minor = relation_body(terms[rec["type"]], "forallE", 5)
branch = terms[minor["forallE"]["type"]]
first = relation_body(branch, "forallE", 4)
second = relation_body(first, "forallE", 1)
assert first["forallE"]["type"] < second["ie"]
assert first["forallE"]["type"] != second["forallE"]["type"]
second["forallE"]["type"] = first["forallE"]["type"]
dump("wrong_relation_hyp", data)

data = rows("Marked")
group = data[-1]["inductive"]
rec = next(r for r in group["recs"] if r["numIndices"] == 2)
rec["numIndices"] = 1
dump("wrong_relation_count", data)

data = rows("Marked")
group = data[-1]["inductive"]
for rec in group["recs"]:
    rec["rules"] = []
dump("wrong_relation_rules", data)

# Format 3.2 retains the minor premises but omits the equations.
data = rows("Marked")
data[0]["meta"]["format"]["version"] = "3.2.0"
for row in data:
    if "inductive" not in row:
        continue
    group = row["inductive"]
    small = len(group["types"]) == 2
    for t in group["types"]:
        t.pop("isReflexive")
        record = not small and len(t["ctors"]) == 1
        t.update(hasEta=record, hasLargeElim=not small, hasProjections=record,
                 isImpredicative=small, isK=False)
    if small:
        original = [r["rules"] for r in group["recs"]]
        for rec in group["recs"]:
            rec["rules"] = []
dump("modernRelations", data)
group = data[-1]["inductive"]
group["recs"][0]["rules"] = original[0]
dump("wrong_modern_rules", data)
group["recs"][0]["rules"] = []
group["types"][1]["hasLargeElim"] = True
dump("wrong_relation_elim", data)
group["types"][1]["hasLargeElim"] = False
terms = {r["ie"]: r for r in data if "ie" in r}
rec = next(r for r in group["recs"] if r["numIndices"] == 2)
minor = relation_body(terms[rec["type"]], "forallE", 5)
branch = terms[minor["forallE"]["type"]]
first = relation_body(branch, "forallE", 4)
second = relation_body(first, "forallE", 1)
second["forallE"]["type"] = first["forallE"]["type"]
dump("wrong_modern_hyp", data)

# Equal points and a shared transparent producer still require conversion
# of the supplied functions. Replace pointValue x y by pointValue y y.
data = rows("samePoint")
terms = {r["ie"]: r for r in data if "ie" in r}
goal = terms[data[-1]["thm"]["type"]]
for _ in range(2):
    goal = terms[goal["forallE"]["body"]]
lhs = terms[terms[goal["app"]["fn"]]["app"]["arg"]]
rhs = terms[goal["app"]["arg"]]
assert lhs["app"]["arg"] == rhs["app"]["arg"]
producer = terms[terms[rhs["app"]["fn"]]["app"]["arg"]]
fn = terms[producer["app"]["arg"]]
first = terms[fn["app"]["fn"]]
assert terms[first["app"]["arg"]]["bvar"] == 1
assert terms[fn["app"]["arg"]]["bvar"] == 0
assert fn["app"]["arg"] < first["ie"]
first["app"]["arg"] = fn["app"]["arg"]
dump("wrong_samePoint", data)

# Equal outputs at these two inputs do not imply equality at every input.
# In either orientation change only the point of the bound function.
for name in ("projectedLocal", "projectedLocalRev", "projectedMixed", "projectedMixedRev"):
    data = rows(name)
    terms = {r["ie"]: r for r in data if "ie" in r}
    goal = terms[data[-1]["thm"]["type"]]
    for _ in range(3):
        goal = terms[goal["forallE"]["body"]]
    lhs = terms[terms[goal["app"]["fn"]]["app"]["arg"]]
    rhs = terms[goal["app"]["arg"]]
    direct, fixed = (lhs, rhs) if name in ("projectedLocal", "projectedMixed") else (rhs, lhs)
    assert terms[direct["app"]["arg"]]["bvar"] == 1
    assert terms[fixed["app"]["arg"]]["bvar"] == 0
    assert fixed["app"]["arg"] < direct["ie"]
    direct["app"]["arg"] = fixed["app"]["arg"]
    dump("wrong_" + name, data)

for name in ("projectedCall", "projectedLarge"):
    data = rows(name)
    terms = {r["ie"]: r for r in data if "ie" in r}
    goal = terms[data[-1]["thm"]["type"]]
    for _ in range(2):
        goal = terms[goal["forallE"]["body"]]
    lhs = terms[terms[goal["app"]["fn"]]["app"]["arg"]]
    rhs = terms[goal["app"]["arg"]]
    assert terms[lhs["app"]["arg"]]["bvar"] == 0
    assert terms[rhs["app"]["arg"]]["bvar"] == 1
    rhs["app"]["arg"] = lhs["app"]["arg"]
    dump("wrong_" + name, data)

data = rows("wrapPair")
terms = {r["ie"]: r for r in data if "ie" in r}
goal = terms[terms[data[-1]["thm"]["type"]]["forallE"]["body"]]
rhs = terms[goal["app"]["arg"]]
branch = terms[terms[rhs["app"]["fn"]]["app"]["arg"]]
call = terms[terms[branch["lam"]["body"]]["lam"]["body"]]["app"]
inner = terms[call["fn"]]["app"]
assert terms[inner["arg"]]["bvar"] == 1 and terms[call["arg"]]["bvar"] == 0
inner["arg"], call["arg"] = call["arg"], inner["arg"]
dump("wrong_wrapPair", data)

data = rows("pairCountOne")
terms = {r["ie"]: r for r in data if "ie" in r}
goal = terms[data[-1]["thm"]["type"]]
two = next(i for i, r in terms.items() if r.get("natVal") == "2")
assert two < goal["ie"] and goal["app"]["arg"] != two
goal["app"]["arg"] = two
dump("wrong_pairCountOne", data)

# Keep both arguments in scope but replace the final argument by
# the first. Test both full beta contraction and argument replay.
for name in ("sharedBeta", "sharedBetaTail"):
    data = rows(name)
    terms = {r["ie"]: r for r in data if "ie" in r}
    eq = terms[data[-1]["thm"]["type"]]
    for _ in range(2):
        eq = terms[eq["forallE"]["body"]]
    lhs = terms[eq["app"]["fn"]]["app"]["arg"]
    rhs = eq["app"]["arg"]
    outer = terms[rhs if name == "sharedBeta" else lhs]["app"]
    inner = terms[outer["fn"]]["app"]
    assert "lam" in terms[inner["fn"]]
    assert terms[inner["arg"]]["bvar"] == 1 and terms[outer["arg"]]["bvar"] == 0
    outer["arg"] = inner["arg"]
    dump("wrong_" + name, data)

# Specialization must use the checked value. The type of sharedEq's
# abstract body is a = a. Substituting n cannot prove succ n = succ n.
for name in ("sharedEq", "sharedLocal", "sharedDeep"):
    data = rows(name)
    terms = {r["ie"]: r for r in data if "ie" in r}
    outer = terms[terms[data[-1]["thm"]["value"]]["lam"]["body"]]
    index = next(i for i, r in terms.items() if r.get("bvar") == 0)
    assert "letE" in terms[outer["letE"]["body"]]
    assert index < outer["ie"] and outer["letE"]["value"] != index
    outer["letE"]["value"] = index
    dump("wrong_" + name, data)

# Use the outer Nat where the second let expects Nat x Nat.
data = rows("sharedPair")
terms = {r["ie"]: r for r in data if "ie" in r}
outer = terms[terms[data[-1]["def"]["value"]]["lam"]["body"]]["letE"]
inner = terms[outer["body"]]["letE"]
assert inner["type"] != outer["type"] and outer["value"] < outer["body"]
inner["value"] = outer["value"]
dump("wrong_sharedPair", data)

# Keep both data operands well typed but change the selected value.
# A match of their types alone cannot justify data equality.
data = rows("transportedData")
terms = [r for r in data if "ie" in r]
goal = terms[data[-1]["thm"]["type"]]
for _ in range(2):
    goal = terms[goal["forallE"]["body"]]
rhs = terms[goal["app"]["arg"]]["app"]
assert terms[rhs["arg"]]["bvar"] == 1
rhs["arg"] = terms[rhs["fn"]]["app"]["arg"]
assert terms[rhs["arg"]]["bvar"] == 0
dump("wrong_transport_data", data)

# The transported value must still supply the equality used in Eq.ndrec.
data = rows("transportedProof")
terms = [r for r in data if "ie" in r]
goal = terms[data[-1]["thm"]["type"]]
for _ in range(5):
    goal = terms[goal["forallE"]["body"]]
rhs = terms[goal["app"]["arg"]]["app"]
transport = terms[rhs["arg"]]["app"]
assert terms[transport["arg"]]["bvar"] == 2
transport["arg"] = terms[terms[transport["fn"]]["app"]["fn"]]["app"]["arg"]
assert terms[transport["arg"]]["bvar"] == 1
dump("wrong_transport_proof", data)

# Change just one child of the let in the field lambda. The constructor
# and the recursor type still carry the original field domain.
for part in ("type", "value", "body"):
    data = rows("letWitnessEq")
    name = next(r["in"] for r in data if r.get("str") == {"pre": 0, "str": "LetWitness"})
    block = next(r["inductive"] for r in data if "inductive" in r and
                 r["inductive"]["types"][0]["name"] == name)
    terms = [r for r in data if "ie" in r]
    rule = block["recs"][0]["rules"][0]
    target = terms[rule["rhs"]]
    while "lam" in target:
        domain = terms[target["lam"]["type"]]
        target = terms[target["lam"]["body"]]
    eq = domain["app"]
    node = terms[terms[eq["fn"]]["app"]["arg"]]
    binding = node["letE"]
    replacement = {"type": next(t["ie"] for t in terms if t.get("sort") == 0),
                   "value": eq["arg"],
                   "body": terms[binding["body"]]["app"]["arg"]}[part]
    assert replacement != binding[part] and replacement < node["ie"]
    binding[part] = replacement
    dump("wrong_let_" + part, data)

# Modify a field or recursive major without changing the number of
# binders, constructor, minor premise, or universe arguments.
def altered_equation(owner, ordinal, recursive):
    data = rows("dataFieldEq")
    name = next(r["in"] for r in data if r.get("str") == {"pre": 0, "str": owner})
    i = next(i for i, r in enumerate(data) if "inductive" in r and
             r["inductive"]["types"][0]["name"] == name)
    block = data[i]
    rule = block["inductive"]["recs"][0]["rules"][ordinal]
    terms = [r for r in data[:i] if "ie" in r]
    out = data[:i]
    def add(**node):
        idx = len(terms)
        terms.append(dict(node, ie=idx))
        out.append(terms[-1])
        return idx
    t = terms[rule["rhs"]]
    binders = []
    while "lam" in t:
        binders.append(t["lam"])
        t = terms[t["lam"]["body"]]
    app = t["app"]
    arg = terms[app["arg"]]
    if recursive:
        arg = terms[arg["app"]["arg"]]
    assert arg["bvar"] == 0
    replacement = add(natVal="0")
    if recursive:
        replacement = add(app=dict(terms[app["arg"]]["app"], arg=replacement))
    node = add(app=dict(app, arg=replacement))
    for b in reversed(binders):
        node = add(lam=dict(b, body=node))
    rule["rhs"] = node
    return out + [block]

dump("ignored_field", altered_equation("DataField", 0, False))
dump("constant_major", altered_equation("Nat", 1, True))
x = rows("dataFieldEq")
owner = next(r["in"] for r in x if r.get("str") == {"pre": 0, "str": "DataField"})
next(r["str"] for r in x if r.get("str") == {"pre": owner, "str": "rec"})["str"] = "alt"
dump("wrong_rec_name", x)

# Neither a nonempty record nor an enumeration supports zero-field eta.
for case in ("dataFieldEq", "colorEq"):
    x = rows(case)
    terms = {r["ie"]: r for r in x if "ie" in r}
    ty = x[-1]["thm"]["type"]
    while "forallE" in terms[ty]:
        ty = terms[ty]["forallE"]["body"]
    eq = terms[ty]["app"]
    assert terms[eq["arg"]]["bvar"] == 1
    eq["arg"] = next(i for i, t in terms.items() if t.get("bvar") == 0)
    dump("wrong_" + case, x)

# Change the last argument of a telescope without changing the target.
# An open application and one returning a lambda must both fail.
# A primitive target still has to match both arguments.
x = rows("openPrimitive")
terms = {r["ie"]: r for r in x if "ie" in r}
body = x[-1]["thm"]["type"]
for _ in range(2):
    body = terms[body]["forallE"]["body"]
rhs = terms[terms[body]["app"]["arg"]]["app"]
first = terms[rhs["fn"]]["app"]["arg"]
assert terms[first]["bvar"] == 1 and terms[rhs["arg"]]["bvar"] == 0
rhs["arg"] = first
dump("wrong_openPrimitive", x)

# Beta and zeta must still compare the substituted arguments.
for case in ("letPair", "wrapLet"):
    x = rows(case)
    terms = {r["ie"]: r for r in x if "ie" in r}
    body = x[-1]["thm"]["type"]
    for _ in range(3):
        body = terms[body]["forallE"]["body"]
    eq = terms[body]["app"]
    left = terms[terms[eq["fn"]]["app"]["arg"]]["letE"]
    right = terms[eq["arg"]]
    if case == "letPair":
        assert right["letE"]["value"] != left["value"]
        right["letE"]["value"] = left["value"]
    else:
        assert right["app"]["arg"] != left["value"]
        right["app"]["arg"] = left["value"]
    dump("wrong_" + case, x)

# A producer and its input heads agree, but the selected value changes.
data = rows("relatedInputs")
terms = {r["ie"]: r for r in data if "ie" in r}
ty = terms[data[-1]["thm"]["type"]]
for _ in range(2):
    ty = terms[ty["forallE"]["body"]]
rhs = terms[ty["app"]["arg"]]["app"]
pair = terms[rhs["arg"]]["app"]
tag = terms[pair["fn"]]["app"]["arg"]
assert terms[terms[tag]["app"]["arg"]]["bvar"] == 0
assert terms[terms[pair["arg"]]["app"]["arg"]]["bvar"] == 1
pair["arg"] = tag
dump("wrong_relatedInputs", data)

# Rebuild only the RHS application spine with a fresh constant node.
# The level list, instance and both operands are exactly the same.
data = rows("sharedSub")
thm = data.pop()["thm"]
terms = {r["ie"]: r for r in data if "ie" in r}
ty = terms[thm["type"]]["app"]
cur = ty["arg"]
args = []
while "app" in terms[cur]:
    args.append(terms[cur]["app"]["arg"])
    cur = terms[cur]["app"]["fn"]
assert len(args) == 6 and "const" in terms[cur]
def copy_op_node(item):
    i = len(terms)
    terms[i] = {"ie": i, **item}
    data.append(terms[i])
    return i
op = copy_op_node({"const": terms[cur]["const"]})
for arg in reversed(args):
    op = copy_op_node({"app": {"fn": op, "arg": arg}})
thm["type"] = copy_op_node({"app": {"fn": ty["fn"], "arg": op}})
dump("sharedSubCopy", data + [{"thm": thm}])

# The dictionary and the first argument are unchanged. Swap the last
# input of just the right-hand operation or predicate.
for name in ("applyOperation", "applyPredicate"):
    data = rows(name)
    terms = {r["ie"]: r for r in data if "ie" in r}
    ty = terms[data[-1]["thm"]["type"]]
    for _ in range(2):
        ty = terms[ty["forallE"]["body"]]
    rhs = terms[ty["app"]["arg"]]["app"]
    first = terms[terms[rhs["fn"]]["app"]["arg"]]["app"]
    change = terms[rhs["arg"]]["app"] if name == "applyOperation" else rhs
    assert terms[change["arg"]]["bvar"] == 0 and terms[first["arg"]]["bvar"] == 1
    change["arg"] = first["arg"]
    dump("wrong_" + name, data)

# Keep both function heads. Change only the last argument on the right.
for name in ("twinApply", "twinOrder"):
    data = rows(name)
    terms = {r["ie"]: r for r in data if "ie" in r}
    ty = terms[data[-1]["thm"]["type"]]
    while "forallE" in ty:
        ty = terms[ty["forallE"]["body"]]
    if name == "twinOrder":
        ty = terms[terms[ty["app"]["fn"]]["app"]["arg"]]
    rhs = terms[ty["app"]["arg"]]["app"]
    prior = terms[rhs["fn"]]["app"]["arg"]
    assert terms[prior]["bvar"] == 0 and terms[rhs["arg"]]["bvar"] == 1
    rhs["arg"] = prior
    dump("wrong_" + name, data)

for case in ("betaScoped", "betaDirect"):
    x = rows(case)
    terms = {r["ie"]: r for r in x if "ie" in r}
    body = x[-1]["thm"]["type"]
    while "forallE" in terms[body]:
        body = terms[body]["forallE"]["body"]
    lhs = terms[terms[body]["app"]["fn"]]["app"]["arg"]
    last = terms[lhs]["app"]
    prior = terms[last["fn"]]["app"]
    assert terms[prior["arg"]]["bvar"] == terms[last["arg"]]["bvar"] + 1
    last["arg"] = prior["arg"]
    dump("wrong_" + case, x)

# Mutate the first of two arguments and keep the last one the same.
x = rows("equalPrefix")
terms = {r["ie"]: r for r in x if "ie" in r}
body = x[-1]["thm"]["type"]
while "forallE" in terms[body]:
    body = terms[body]["forallE"]["body"]
rhs = terms[terms[body]["app"]["arg"]]["app"]
first = terms[rhs["fn"]]["app"]
assert terms[first["arg"]]["bvar"] == 1 and terms[rhs["arg"]]["bvar"] == 0
first["arg"] = rhs["arg"]
dump("wrong_equalPrefix", x)

# The ignored argument must still be checked against its dependent
# domain. Keep the returned value and equality proof unchanged.
x = rows("checkedArgs")
terms = {r["ie"]: r for r in x if "ie" in r}
body = x[-1]["thm"]["type"]
while "forallE" in terms[body]:
    body = terms[body]["forallE"]["body"]
lhs = terms[terms[body]["app"]["fn"]]["app"]["arg"]
last_app = terms[lhs]["app"]
before = terms[last_app["fn"]]["app"]
assert terms[before["arg"]]["bvar"] == 1 and terms[last_app["arg"]]["bvar"] == 0
before["arg"] = last_app["arg"]
dump("wrong_ignored", x, separators=(",", ":"))
x = rows("splitArgs")
target = next(r for r in x if r.get("bvar") == 34)
target["bvar"] = 33
dump("wrong_split", x)

# Replace a bound variable above the old four-bit range. A substitution
# through a long lambda chain must still reach the outer argument.
x = rows("deepSubst")
target = next(r for r in x if r.get("bvar") == 17)
target["bvar"] = 16
dump("other_binder", x)

# Remove w from the result of a mixed-offset universe bound.
x = rows("mixedOffset")
levels = {r["il"]: r for r in x if "il" in r}
out = next(r["sort"] for r in reversed(x) if "sort" in r)
tail = levels[levels[out]["max"][1]]["max"]
assert "succ" in levels[tail[0]] and "param" in levels[tail[1]]
tail[1] = tail[0]
dump("missing_offset", x)

# The long application chain exceeds the previous traversal budget.
# A bad argument deep in the chain must still prevent acceptance.
x = rows("reprConfig")
terms = {r["ie"]: r for r in x if "ie" in r}
depth = {}
for i, r in terms.items():
    if "app" in r:
        depth[i] = 1 + max(depth[r["app"][k]] for k in ("fn", "arg"))
    else:
        depth[i] = 1
i = max(depth, key=depth.get)
assert depth[i] > 256
while depth[i] > 16:
    app = terms[i]["app"]
    i = max((app["fn"], app["arg"]), key=depth.get)
assert x.index(terms[i]) > max(j for j, r in enumerate(x[:-1]) if 'def' in r)
terms[i].clear()
terms[i].update(ie=i, bvar=1000)
dump("unbound_deep", x)

# Index 8191 is valid only under at least 8192 binders. Exercise both
# the reader bound and the kernel scope of an otherwise identical body.
x = rows("fullContext")
outer = [r for r in x if r.get("bvar") == 8191]
assert len(outer) == 1
outer[0]["bvar"] = 8192
dump("wrong_full_reader", x)
outer[0]["bvar"] = 8191
terms = [r for r in x if "ie" in r]
decl = x[-1]["def"]
decl["type"] = terms[decl["type"]]["forallE"]["body"]
decl["value"] = terms[decl["value"]]["lam"]["body"]
dump("wrong_full_scope", x)

# The body selects the outermost binder of a 1100-argument function.
x = rows("deepContext")
outer = [r for r in x if r.get("bvar") == 1099]
assert len(outer) == 1
outer[0]["bvar"] = 1100
dump("deepUnbound", x)

# Corrupt the innermost successor while preserving the complete application chain.
x = rows("deepSteps")
terms = {r["ie"]: r for r in x if "ie" in r}
decl = x[-1]["def"]
step = decl["value"]
succ = terms[step]["app"]["fn"]
for _ in range(9999):
    step = terms[step]["app"]["arg"]
    assert terms[step]["app"]["fn"] == succ
terms[step]["app"]["arg"] = decl["type"]
dump("wrongStep", x)

# A left-associated sum has two applications per layer. Replace the first zero by its type.
x = rows("deepSum")
terms = {r["ie"]: r for r in x if "ie" in r}
decl = x[-1]["def"]
step = decl["value"]
for _ in range(20000):
    partial = terms[terms[step]["app"]["fn"]]["app"]
    step = partial["arg"]
assert terms[terms[terms[step]["app"]["fn"]]["app"]["arg"]]["natVal"] == "0" and decl["type"] < step
partial["arg"] = decl["type"]
dump("wrongSum", x)

# The final pass must compare the proposition under both binders.
x = rows("resumeConversion")
terms = {r["ie"]: r for r in x if "ie" in r}
cursor = x[-1]["thm"]["type"]
for _ in range(3):
    binder = terms[cursor]["forallE"]
    cursor = binder["body"]
goal = terms[cursor]["app"]
assert terms[goal["arg"]]["bvar"] == 2 and terms[binder["type"]]["bvar"] == 1
goal["arg"] = binder["type"]
dump("wrongResume", x)

# A closed primitive can exhaust several head passes. Its result still has to match.
x = rows("tripProduct")
product = [r for r in x if r.get("natVal") == "1950"]
assert len(product) == 1
product[0]["natVal"] = "1951"
dump("wrongTripProduct", x)

# Force the projection to return the input instead of a constant.
# The projected result must still match when the producer heads agree.
x = rows("sharedHeadField")
terms = {r["ie"]: r for r in x if "ie" in r}
field = next(r["in"] for r in x if r.get("str", {}).get("str") == "sameFields")
value = next(r["def"]["value"] for r in x if r.get("def", {}).get("name") == field)
pair = terms[terms[terms[value]["lam"]["body"]]["lam"]["body"]]["app"]
var = next(r["ie"] for r in x if r.get("bvar") == 1)
assert var < pair["fn"]
terms[pair["fn"]]["app"]["arg"] = var
dump("wrongSharedField", x)

x = rows("projectionFirst")
terms = {r["ie"]: r for r in x if "ie" in r}
field = next(r["in"] for r in x if r.get("str", {}).get("str") == "fieldRight")
value = next(r["def"]["value"] for r in x if r.get("def", {}).get("name") == field)
pair = terms[terms[value]["lam"]["body"]]["app"]
assert terms[pair["arg"]]["bvar"] == 0 and pair["arg"] < pair["fn"]
terms[pair["fn"]]["app"]["arg"] = pair["arg"]
dump("wrongField", x)

# A blocked major must still select the right constructor.
x = rows("blockedReduction")
terms = {r["ie"]: r for r in x if "ie" in r}
eq = terms[x[-1]["thm"]["type"]]["app"]
names = {r["in"]: r["str"] for r in x if "in" in r and "str" in r}
false_name = names[terms[eq["arg"]]["const"]["name"]]
assert false_name["str"] == "false"
true_name = next(i for i, s in names.items() if s == {"pre": false_name["pre"], "str": "true"})
eq["arg"] = next(i for i, t in terms.items() if t.get("const", {}).get("name") == true_name)
dump("wrongBlocked", x)

# For the right imax, drop v from its left side or change its
# zero condition from u to v. Each change breaks universe conversion.
for part in (0, 1):
    x = rows("groupedImp")
    levels = {r["il"]: r for r in x if "il" in r}
    lhs, rhs = [row["imax"] for row in x if "imax" in row]
    assert lhs[1] == rhs[1]
    uv, w1 = levels[rhs[0]]["max"]
    u, v = levels[uv]["max"]
    if part == 0:
        levels[rhs[0]]["max"] = [u, w1]
    else:
        rhs[1] = v
    dump("different_imax" + str(part), x)

# imax 1 u reduces to u. Replacing Nat by Type raises the domain
# universe to 2 and invalidates the original result sort for u = 1.
# Trust only the standard signatures. A quarantined placeholder is never usable.
for source in ("Classical.choice", "propext", "Quot.sound", "Missing"):
    x = rows(source)
    assert x[-1]["axiom"]["isUnsafe"] is False
    x[-1]["axiom"]["isUnsafe"] = True
    dump("unsafe_" + source, x)
    x[-1]["axiom"]["isUnsafe"] = False
    x[-1]["axiom"]["type"] = 0
    dump("mistyped_" + source, x)
x = rows("Missing")
dump("repeat_marker", x + [x[-1]])
dump("use_marker", x + [{"ie": sum("ie" in row for row in x),
                         "const": {"name": x[-1]["axiom"]["name"], "us": [0]}}])
x = rows("Classical.choice")
component = next(row["str"] for row in x if row.get("str", {}).get("str") == "intro")
component["str"] = "other"
dump("unknown_intro", x)
for kind in ("type", "ctor", "lift", "ind"):
    x = rows("Quot.sound")
    q = next(row["quot"] for row in x if row.get("quot", {}).get("kind") == kind)
    q["kind"] = "ctor" if kind != "ctor" else "type"
    dump("swapped_" + kind, x)
    q["kind"] = kind
    q["type"] = 0
    dump("mistyped_" + kind, x)

x = rows("distinctSeals")
terms = {row["ie"]: row for row in x if "ie" in row}
domain = terms[x[-1]["thm"]["type"]]["forallE"]["type"]
other = terms[domain]["app"]["arg"]
body = terms[x[-1]["thm"]["value"]]["lam"]["body"]
assert other != terms[body]["app"]["arg"]
terms[body]["app"]["arg"] = other
dump("distinct_opaque", x)

# Compare distinct literal records. Differences after an embedded
# zero, repeated zeros and the Unicode scalar 255 must remain visible.
for source, expected, altered in (
        ("nulOnly", "\0", "ÿ"),
        ("nulLeading", "\0\0A", "\0A"),
        ("nulMiddle", "A\0Bÿ😀\0", "A\0Cÿ😀\0")):
    data = rows(source)
    terms = [r for r in data if "ie" in r]
    proof = terms[data[-1]["thm"]["value"]]["app"]
    assert terms[proof["arg"]]["strVal"] == expected
    index = len(terms)
    data.insert(-1, {"ie": index, "strVal": expected})
    data.insert(-1, {"ie": index + 1, "app": {"fn": proof["fn"], "arg": index}})
    data[-1]["thm"]["value"] = index + 1
    dump("dup_" + source, data, ensure_ascii=True)
    data[-3]["strVal"] = altered
    dump("wrong_" + source, data, ensure_ascii=True)

# Raw bytes are still validated before unescaping. A zero escape
# cannot truncate a key or a name used by the declaration reader.
raw_nul = Path("nulOnly.ndjson").read_bytes()
assert b"\\u0000" in raw_nul
Path("wrong_nulRaw.ndjson").write_bytes(raw_nul.replace(b"\\u0000", b"\0", 1))
Path("wrong_nulByte.ndjson").write_bytes(raw_nul.replace(b"\\u0000", b"\xff", 1))
Path("wrong_nulKey.ndjson").write_bytes(raw_nul.replace(b'"strVal":', b'"strVal\\u0000":', 1))
nul_name = rows("nulOnly")
name = next(r["str"] for r in nul_name if r.get("str", {}).get("str") == "nulOnly")
name["str"] += "\0"
dump("nulName", nul_name)

# A zero within a name is part of the component. The suffix,
# the plain prefix and the scalar 255 all remain distinguishable.
names = rows("nulNameSum")
parts = [r["str"] for r in names if r.get("str", {}).get("str", "").startswith("mark")]
assert [r["str"] for r in parts] == ["mark", "mark\0a", "mark\0b", "markÿa"]
parts[2]["str"] = parts[1]["str"]
dump("wrong_nulAlias", names)
names = rows("nulNameSum")
ids = {r["str"]["str"]: r["in"] for r in names if "in" in r and "str" in r}
uses = [r["const"] for r in names if r.get("const", {}).get("name") == ids["mark\0b"]]
assert len(uses) == 1
uses[0]["name"] = ids["mark\0a"]
dump("wrong_nulSum", names)


for source, field, correct, wrong in (
        ("unicodeRefl", "strVal", "αλ😀", "αλ😁"),
        ("Bytes38", "byteArrayVal", "00ff04", "00ff05")):
    x = rows(source)
    terms = {row["ie"]: row for row in x if "ie" in row}
    proof = terms[x[-1]["thm"]["value"]]
    original = proof["app"]["arg"]
    assert terms[original][field] == correct
    index = len(terms)
    x.insert(-1, {"ie": index, field: correct})
    x.insert(-1, {"ie": index + 1, "app": {"fn": proof["app"]["fn"], "arg": index}})
    x[-1]["thm"]["value"] = index + 1
    dump("duplicate_" + source, x, ensure_ascii=True)
    x[-3][field] = wrong
    dump("wrong_" + source, x)
    # Decoded values are linked from the last to the first. Change one
    # element in the first group so the common tail is over 2,000 long.
    count = 768
    terms[original][field] = correct * count
    x[-3][field] = correct * count
    dump("long_" + source, x, ensure_ascii=True)
    x[-3][field] = wrong + correct * (count - 1)
    dump("wrong_long_" + source, x, ensure_ascii=True)
x = rows("Bytes38")
payload = next(r for r in x if "byteArrayVal" in r)
for name, value in (("odd_hex", "0ff"), ("non_hex", "00z1"), ("upper_hex", "00FF04")):
    payload["byteArrayVal"] = value
    dump(name, x)
for source in ("Quot38", "Quot.sound"):
    x = rows(source)
    # Keep the preceding inductives in their original layout and
    # change the result sort of the quotient declaration only.
    q = next(r["quot"] for r in x if r.get("quot", {}).get("kind") == "type")
    terms = {row["ie"]: row for row in x if "ie" in row}
    body = terms[terms[q["type"]]["forallE"]["body"]]["forallE"]
    assert "sort" in terms[body["body"]]
    body["body"] = next(i for i, row in terms.items() if row.get("sort") == 0)
    dump("wrong_sort_" + source, x)

x = rows("impredDomain")
one = next(row["il"] for row in x if row.get("succ") == 0)
universe = next(row["ie"] for row in x if row.get("sort") == one)
terms = {row["ie"]: row for row in x if "ie" in row}
pi = terms[terms[x[-1]["def"]["value"]]["lam"]["body"]]["forallE"]
assert "const" in terms[pi["type"]]
pi["type"] = universe
dump("higher_domain", x)

# The Lean 4.34 fixture uses a checked theorem as the major of And.rec.
# Keep the proof term intact while changing only its declaration kind.
x = rows("LegacyProof34")
row = next(r for r in x if "thm" in r)
row["opaque"] = dict(row.pop("thm"), isUnsafe=False)
dump("sealed_proof_34", x)

# Rebuild the last reflexivity proof at 8. The expected result stays 7.
x = rows("LegacyProof34")
last = x.pop()
proof = x.pop()
assert last["thm"]["value"] == proof["ie"] and "app" in proof
literal = {"ie": proof["ie"], "natVal": "8"}
proof["ie"] += 1
proof["app"]["arg"] = literal["ie"]
last["thm"]["value"] = proof["ie"]
dump("wrong_proof_34", x + [literal, proof, last])

# A theorem carrying ordinary data must fail its Prop check.
x = rows("LegacyProof34")
name = next(r["in"] for r in x if r.get("str") == {"pre": 0, "str": "Nat"})
ty = next(r["ie"] for r in x if r.get("const", {}).get("name") == name)
body = next(r["ie"] for r in x if r.get("natVal") == "7")
x[-1]["thm"].update(type=ty, value=body)
dump("data_proof_34", x)

# The legacy division guards use two decision recursors. Change each
# numeric result, each worker, the comparison and one recursor rule.
for lit in ("101820", "3"):
    x = rows("Decision34")
    result = next(r for r in x if r.get("natVal") == lit)
    result["natVal"] = str(int(lit) + 1)
    dump("bad_decision_" + lit, x)

for component in ("div", "modCore"):
    x = rows("Decision34")
    parent = 0
    for part in ("Nat", component, "go", "_f"):
        parent = next(r["in"] for r in x if r.get("str") == {"pre": parent, "str": part})
    decl = next(r["def"] for r in x if r.get("def", {}).get("name") == parent)
    terms = {r["ie"]: r for r in x if "ie" in r}
    body = terms[decl["value"]]["lam"]
    for _ in range(5):
        body = terms[body["body"]]["lam"]
    body["body"] = next(i for i, t in terms.items() if t.get("natVal") == "0")
    dump("bad_legacy_" + component, x)

x = rows("Decision34")
nat = next(r["in"] for r in x if r.get("str") == {"pre": 0, "str": "Nat"})
lt = next(r["in"] for r in x if r.get("str") == {"pre": nat, "str": "decLt"})
decl = next(r["def"] for r in x if r.get("def", {}).get("name") == lt)
terms = {r["ie"]: r for r in x if "ie" in r}
body = terms[terms[decl["value"]]["lam"]["body"]]["lam"]["body"]
test = terms[terms[body]["app"]["fn"]]["app"]
assert terms[terms[test["arg"]]["app"]["arg"]]["bvar"] == 1
test["arg"] = terms[test["arg"]]["app"]["arg"]
dump("bad_legacy_test", x)

x = rows("Decision34")
dec = next(r["in"] for r in x if r.get("str") == {"pre": 0, "str": "Decidable"})
block = next(r["inductive"] for r in x if "inductive" in r and r["inductive"]["types"][0]["name"] == dec)
rules = block["recs"][0]["rules"]
assert len(rules) == 2 and rules[0]["rhs"] != rules[1]["rhs"]
rules[0]["rhs"] = rules[1]["rhs"]
dump("bad_legacy_route", x)

# Change only the body of an existing, correctly typed operation.
# All of its worker declarations and dependencies remain in the stream.
for case, component in (("divRefl", "div"), ("remRefl", "mod")):
    x = rows(case)
    nat = next(r["in"] for r in x if r.get("str") == {"pre": 0, "str": "Nat"})
    op = next(r["in"] for r in x if r.get("str") == {"pre": nat, "str": component})
    decl = next(r["def"] for r in x if r.get("def", {}).get("name") == op)
    terms = {r["ie"]: r for r in x if "ie" in r}
    body = terms[terms[decl["value"]]["lam"]["body"]]["lam"]
    body["body"] = next(i for i, r in terms.items() if r.get("bvar") == 1)
    dump("changed_" + component, x)

for case, result in (("divLarge", 141093474), ("remLarge", 3)):
    x = rows(case)
    ty = x[-1]["thm"]["type"]
    terms = {r["ie"]: r for r in x if "ie" in r}
    right = terms[terms[ty]["app"]["arg"]]["app"]
    lit = terms[terms[right["fn"]]["app"]["arg"]]
    assert lit["natVal"] == str(result)
    lit["natVal"] = str(result + 1)
    dump("wrong_" + case, x)

# Give the result its own literal so sharing with the dividend cannot
# change the operation or its proof, including division by zero.
for case, value in (("bigDiv", 2**56), ("bigMod", 0), ("wideDiv", 2**64 - 1),
                    ("wideMod", 2**64 - 1), ("wideSmall", 65), ("wideSub", 2**64 - 1),
                    ("wideModZero", 2**64), ("wideDivZero", 0)):
    x = rows(case)
    decl = x.pop()
    terms = {r["ie"]: r for r in x if "ie" in r}
    eq = terms[decl["thm"]["type"]]["app"]
    rhs = len(terms)
    x.append({"ie": rhs, "natVal": str(value + 1)})
    x.append({"ie": rhs + 1, "app": {"fn": eq["fn"], "arg": rhs}})
    decl["thm"]["type"] = rhs + 1
    dump("wrong_" + case, x + [decl])

# A type-correct change to a helper must disable specialization as well.
for case, component in (("divRefl", "div"), ("remRefl", "modCore")):
    x = rows(case)
    parent = 0
    for part in ("Nat", component, "go", "_f"):
        parent = next(r["in"] for r in x if r.get("str") == {"pre": parent, "str": part})
    decl = next(r["def"] for r in x if r.get("def", {}).get("name") == parent)
    terms = {r["ie"]: r for r in x if "ie" in r}
    inner = terms[decl["value"]]["lam"]
    for _ in range(5):
        inner = terms[inner["body"]]["lam"]
    inner["body"] = next(i for i, t in terms.items() if t.get("natVal") == "0")
    dump("changed_worker_" + component, x)

# A familiar name and type do not authorize a primitive. Rename two
# kernel-checked definitions whose equations disagree with add and beq.
for proof, source, target in (("evalFirstTest", "firstTest", "add"),
                              ("evalZeroTest", "zeroTest", "beq")):
    x = rows(proof)
    ids = {row["str"]["str"]: row["in"] for row in x
           if "str" in row and not row["str"]["pre"]}
    keys = [row["str"] for row in x
            if "str" in row and row["str"]["pre"] == ids["Nat"]]
    assert source in [k["str"] for k in keys] and target not in [k["str"] for k in keys]
    next(k for k in keys if k["str"] == source)["str"] = target
    dump("renamed_" + target, x)
    theorem = x.pop()["thm"]
    terms = {row["ie"]: row for row in x if "ie" in row}
    ty = copy.deepcopy(terms[theorem["type"]])
    expr = len(terms)
    if target == "add":
        x.append({"ie": expr, "natVal": "9"})
    else:
        yes = next(row["in"] for row in x if row.get("str") == {"pre": ids["Bool"], "str": "true"})
        x.append({"ie": expr, "const": {"name": yes, "us": []}})
    ty["ie"] = expr + 1
    ty["app"]["arg"] = expr
    theorem["type"] = ty["ie"]
    dump("forged_" + target, x + [ty, {"thm": theorem}])

# Both complement equalities must survive retries at a larger reduction
# budget. The argument to complement is -1. Use its 1 on the RHS only.
for case in ("uint8Complement", "uint64Complement"):
    x = rows(case)
    thm = x.pop()["thm"]
    terms = {r["ie"]: r for r in x if "ie" in r}
    lhs = terms[terms[thm["type"]]["app"]["fn"]]["app"]["arg"]
    one = terms[terms[lhs]["app"]["arg"]]["app"]["arg"]
    target = copy.deepcopy(terms[thm["type"]])
    target["app"]["arg"] = one
    target["ie"] = thm["type"] = len(terms)
    dump("wrong_" + case, x + [target, {"thm": thm}])

# Replace both arguments to the application common to the proof and
# type. The literal zero on the result side stays unchanged.
x = rows("zeroLargePow")
thm = x.pop()["thm"]
terms = {r["ie"]: r for r in x if "ie" in r}
ty = terms[thm["type"]]["app"]
lhs = terms[terms[ty["fn"]]["app"]["arg"]]["app"]
op = terms[lhs["fn"]]["app"]["fn"]
def fresh(row):
    i = len(terms)
    terms[i] = {"ie": i, **row}
    x.append(terms[i])
    return i
def apply(f, arg):
    return fresh({"app": {"fn": f, "arg": arg}})
new_lhs = apply(apply(op, fresh({"natVal": "2"})), fresh({"natVal": str(2**64)}))
thm["type"] = apply(apply(terms[ty["fn"]]["app"]["fn"], new_lhs), ty["arg"])
thm["value"] = apply(terms[thm["value"]]["app"]["fn"], new_lhs)
dump("wrong_hugePower", x + [{"thm": thm}])

# Replace the implementation by fun x _ => x. The type and zero
# equation still hold. The successor equation must prevent acceleration.
for source, op in (("shiftedWord", "shiftLeft"), ("unshiftedWord", "shiftRight")):
    x = rows(source)
    ident = next(r["in"] for r in x if r.get("str", {}).get("str") == op)
    fn = next(r["def"] for r in x if r.get("def", {}).get("name") == ident)
    terms = {r["ie"]: r for r in x if "ie" in r}
    body = terms[terms[fn["value"]]["lam"]["body"]]["lam"]
    body["body"] = next(i for i, row in terms.items() if row.get("bvar") == 1)
    dump("changed_" + op, x)

# Keep each public operation, type and truth table. Change its shared
# worker entry to return x. Ordinary reduction must now prove x=x
# and reject the former bitwise result, even under the original names.
for source in ("colAndWord", "colOrWord", "colXorWord"):
    x = rows(source)
    ident = next(r["in"] for r in x if r.get("str", {}).get("str") == "bitwise")
    fn = next(r["def"] for r in x if r.get("def", {}).get("name") == ident)
    terms = {r["ie"]: r for r in x if "ie" in r}
    fx = terms[terms[fn["value"]]["lam"]["body"]]["lam"]
    inner = terms[fx["body"]]["lam"]
    inner["body"] = next(i for i, t in terms.items() if t.get("bvar") == 1)
    dump("changed_" + source, x)
    thm = x.pop()["thm"]
    out = copy.deepcopy(terms[thm["type"]])
    lhs = terms[terms[out["app"]["fn"]]["app"]["arg"]]["app"]
    out["app"]["arg"] = terms[lhs["fn"]]["app"]["arg"]
    out["ie"] = thm["type"] = len(terms)
    dump("first_" + source, x + [out, {"thm": thm}])

# Change just the name, keeping the other operation's table, and
# then ask for the value suggested by that name.
for source, old, new, target in (
        ("colAndWord", "land", "lor", "colOrWord"),
        ("colOrWord", "lor", "xor", "colXorWord"),
        ("colXorWord", "xor", "land", "colAndWord")):
    x = rows(source)
    key = next(r["str"] for r in x if r.get("str", {}).get("str") == old)
    key["str"] = new
    dump("retitled_" + source, x)
    oracle = rows(target)
    ref = {r["ie"]: r for r in oracle if "ie" in r}
    expected = ref[oracle[-1]["thm"]["type"]]["app"]["arg"]
    if "app" in ref[expected]:
        expected = ref[ref[expected]["app"]["fn"]]["app"]["arg"]
    thm = x.pop()["thm"]
    terms = {r["ie"]: r for r in x if "ie" in r}
    out = copy.deepcopy(terms[thm["type"]])
    out["app"]["arg"] = len(terms)
    out["ie"] = thm["type"] = len(terms) + 1
    dump("wrong_retitled_" + source,
         x + [{"ie": len(terms), "natVal": ref[expected]["natVal"]}, out, {"thm": thm}])

# Change the worker's odd branch inside the two positive inputs.
# With AND as the table this implementation returns zero on all pairs.
x = rows("colAndWord")
bit = next(r["in"] for r in x if r.get("str", {}).get("str") == "bitwise")
worker = next(r["in"] for r in x if r.get("str", {}).get("pre") == bit
              and r["str"]["str"] == "_unary")
root = next(r["def"]["value"] for r in x if r.get("def", {}).get("name") == worker)
terms = {r["ie"]: r for r in x if "ie" in r}
zero = next(i for i,t in terms.items() if t.get("natVal") == "0")
last = max(i for i,t in terms.items() if i < root and "letE" in t)
decision = terms[last]["letE"]["body"]
while "letE" in terms[decision]:
    decision = terms[decision]["letE"]["body"]
yes = terms[terms[decision]["app"]["fn"]]["app"]["arg"]
total = terms[yes]["lam"]["body"]
terms[total]["app"]["arg"] = zero
dump("changed_bit_step", x)
thm = x.pop()["thm"]
out = copy.deepcopy(terms[thm["type"]])
out["app"]["arg"] = zero
out["ie"] = thm["type"] = len(terms)
dump("zero_bit_step", x + [out, {"thm": thm}])

# A changed major and a changed minor independently break congruence.
x = rows("openBranches")
terms = {r["ie"]: r for r in x if "ie" in r}
eq = terms[terms[terms[x[-1]["thm"]["type"]]["forallE"]["body"]]["forallE"]["body"]]
rhs = terms[eq["app"]["arg"]]["app"]
assert terms[terms[rhs["arg"]]["app"]["arg"]]["bvar"] == 0
terms[rhs["arg"]]["app"]["arg"] = next(i for i, r in terms.items() if r.get("bvar") == 1)
dump("wrongMajor", x)
x = rows("openBranches")
next(r for r in x if r.get("natVal") == "234")["natVal"] = "233"
dump("wrongMinor", x)

# Offset addition cannot wrap. Mutate just the word literals.
x = rows("heldAddOffset")
next(r for r in x if r.get("natVal") == "12344")["natVal"] = "12343"
dump("wrongAnchor", x)
for case in ("foldOffsets", "unfoldOffsets", "rawOffsets"):
    x = rows(case)
    value = next(r for r in x if r.get("natVal") == "5")
    value["natVal"] = "4"
    dump("wrong_" + case, x)
x = rows("rawOffsets")
for row in x:
    if row.get("natVal") == "2":
        row["natVal"] = str(2**64 - 1)
    elif row.get("natVal") == "5":
        row["natVal"] = "2"
dump("wrappedOffsets", x)

# A selected application has to agree at every argument.
for case in ("chosenPair", "scratchUse"):
    x = rows(case)
    terms = {r["ie"]: r for r in x if "ie" in r}
    body = x[-1]["thm"]["type"]
    for _ in range(2):
        body = terms[body]["forallE"]["body"]
    target = terms[body]["app"]
    selected = terms[target["arg"]]["app"]
    # Replace b + a by the other branch a + b. The same head cannot justify rfl.
    major = terms[terms[target["fn"]]["app"]["arg"]]["app"]
    branches = terms[major["fn"]]["app"]
    other = terms[branches["fn"]]["app"]["arg"]
    assert terms[other]["app"]["arg"] != selected["arg"]
    assert terms[terms[other]["app"]["fn"]]["app"]["fn"] == terms[selected["fn"]]["app"]["fn"]
    target["arg"] = other
    dump("wrong_" + case, x)

# A projected tail and a sum with the same head can differ in one argument.
x = rows("foldValues")
terms = {r["ie"]: r for r in x if "ie" in r}
body = terms[x[-1]["thm"]["type"]]["forallE"]["body"]
total = terms[terms[body]["app"]["arg"]]["app"]
inner = terms[total["arg"]]["app"]
variable = terms[inner["fn"]]["app"]
assert terms[variable["arg"]]["bvar"] == 0
variable["arg"] = terms[total["fn"]]["app"]["arg"]
dump("wrong_foldValues", x)

# Comparing a selected branch with a constant still checks which
# constructor fired. Changing only the expected result must fail.
for case, wrong in (("takeLeft", "otherValue"), ("takeRight", "heldValue")):
    x = rows(case)
    terms = {r["ie"]: r for r in x if "ie" in r}
    name = next(r["in"] for r in x if r.get("str", {}).get("str") == wrong)
    result = next(i for i, t in terms.items() if t.get("const", {}).get("name") == name)
    ty = terms[x[-1]["thm"]["type"]]["app"]
    slot = ty if case == "takeLeft" else terms[ty["fn"]]["app"]
    assert result < ty["fn"]
    slot["arg"] = result
    dump("wrong_" + case, x)

# Use the type Nat as a term where the discarded argument requires a Nat.
x = rows("dropInput")
terms = {r["ie"]: r for r in x if "ie" in r}
ty = terms[x[-1]["thm"]["type"]]["app"]
nat_type = terms[terms[ty["fn"]]["app"]["fn"]]["app"]["arg"]
terms[ty["arg"]]["app"]["arg"] = nat_type
dump("illTypedDropped", x)

# Opposite Boolean result with the original large operands and proof.
for source, expected, other in (("runEqual", "true", "false"), ("runCompare", "false", "true")):
    x = rows(source)
    names = {r["in"]: r["str"] for r in x if "in" in r and "str" in r}
    terms = {r["ie"]: r for r in x if "ie" in r}
    ty = terms[x[-1]["thm"]["type"]]["app"]
    name = names[terms[ty["arg"]]["const"]["name"]]
    assert name["str"] == expected
    rhs = next(i for i, s in names.items() if s == {"pre": name["pre"], "str": other})
    ty["arg"] = next(i for i, t in terms.items() if t.get("const", {}).get("name") == rhs)
    assert ty["arg"] < x[-1]["thm"]["type"]
    dump("wrong_" + source, x)

# Change only the final result of the theorem, even if its literal
# is shared with the expression under test. Keep the proof unchanged.
for source, wrong in (("wideEarlier", 2**64), ("widerEarlier", 2**128 - 2),
                      ("oneLargePow", 0), ("zeroLargePow", 1),
                      ("nextAtTwo", 8), ("twoSteps", 1), ("twoStepsSymm", 3), ("zeroStep", 1), ("manySteps", 1234568),
                      ("limbPowZero", 0), ("limbPowSmall", 0), ("limbPowLarge", 0),
                      ("limbPowCarry", 0), ("limbDivCuts", 0), ("limbDivNear", 0),
                      ("limbDivSmall", 1), ("limbDivZero", 1), ("limbModZero", 0),
                      ("limbModWide", 0), ("limbModBits", 0), ("limbModEdge", 0),
                      ("limbModUnit", 1),
                      ("limbHalf", 0), ("limbRadixQuot", 0), ("limbRadixMod", 0),
                      ("limbQuotCarry", 0), ("limbShortMod", 0),
                      ("limbOneMax", 0), ("limbZeroMax", 1),
                      ("colAndWord", 0), ("colAndWide", 0), ("colAndRun", 0),
                      ("colAndLeft", 1), ("colAndRight", 1), ("colOrWord", 0),
                      ("colOrWide", 0), ("colOrRun", 0), ("colOrLeft", 0),
                      ("colOrRight", 0), ("colXorWord", 0), ("colXorWide", 0),
                      ("colXorRun", 0), ("colXorLeft", 0), ("colXorRight", 0),
                      ("packedCarry", 0), ("packedBack", 0), ("packedFirst", 0),
                      ("packedMiddle", 0), ("packedLast", 0), ("packedOdd", 0),
                      ("packedEven", 0), ("packedPower", 0), ("packedFold", 0),
                      ("packedRepeat", 0),
                      ("spineOdd", 402), ("spineEven", 204), ("spineBase", 803),
                      ("spineNested", 7220), ("spineChain", 5001),
                      ("leafNested", 24), ("leafCaptured", 6), ("leafOrder", 7),
                      ("runShiftHigh", 37), ("carryAcross", 0), ("runLow", 2**64 + 3), ("runBorrow", 2**64),
                      ("runDecimal", 2**65-2), ("runBoundary", 3), ("runSaturate", 1),
                      ("runZero", 1), ("runProduct", 0), ("runPredecessor", 2),
                      ("entryEnd", 8), ("entryShort", 1), ("entryChanged", 27), ("entryAdded", 27),
                      ("shiftedWord", 37), ("unshiftedWord", 8),
                      ("shiftedWide", 0), ("unshiftedWide", 4),
                      ("emptyShift", 2), ("hugeShift", 1),
                      ("residueLarge", 2), ("residueOdd", 5),
                      ("residueWrap", 0), ("residueUnit", 1), ("residueZero", 0)):
    x = rows(source)
    theorem = x.pop()["thm"]
    terms = {r["ie"]: r for r in x if "ie" in r}
    ty = copy.deepcopy(terms[theorem["type"]])
    i = len(terms)
    x.append({"ie": i, "natVal": str(wrong)})
    ty["ie"] = i + 1
    ty["app"]["arg"] = i
    theorem["type"] = i + 1
    dump("wrong_" + source, x + [ty, {"thm": theorem}])

for source, value in (("natPow64", 2**64), ("natPow128", 2**128),
                      ("bigProd", 2**64), ("bigSum", 2**64 + 1), ("bigSucc", 2**64)):
    x = rows(source)
    result = next(row for row in x if row.get("natVal") == str(value))
    result["natVal"] = str(value + 2)
    dump("wrong_" + source, x)

# The same number of fields, parameters and indices does not suffice to
# register equality. OtherEq's index is Prop instead of the parameter type.
x = rows("OtherEq")
assert not any(row.get("str", {}).get("str") == "Eq" for row in x)
root = next(row["str"] for row in x if row.get("str", {}).get("str") == "OtherEq")
assert root["pre"] == 0
root["str"] = "Eq"
dump("wrong_equality", x)
# Removing a summand on either side must fail conversion, including when
# the remaining side is bounded by the complete maximum.
for index in (1, 3):
    x = rows("regroup")
    maxima = [r for r in x if "max" in r]
    assert len(maxima) == 4
    assert maxima[1]["max"][0] == maxima[0]["il"]
    assert maxima[3]["max"][1] == maxima[2]["il"]
    maxima[index]["max"] = maxima[0]["max"]
    dump("missing_summand" + str(index), x)
# Give the right side of a numeral equality its own literal and OfNat
# applications. Keep the exported proof and the left side unchanged.
def second_literal(value):
    data = rows("sameBig")
    decl = data.pop()
    terms = {r["ie"]: r for r in data if "ie" in r}
    literal, = [r["ie"] for r in data if "natVal" in r]
    eq = terms[decl["thm"]["type"]]["app"]
    rhs = eq["arg"]
    assert terms[eq["fn"]]["app"]["arg"] == rhs
    fresh = len(terms)
    data.append({"ie": fresh, "natVal": value})
    changed = {literal: fresh}
    for idx in range(literal + 1, rhs + 1):
        if "app" not in terms[idx]:
            continue
        app = terms[idx]["app"]
        if any(ref in changed for ref in app.values()):
            fresh += 1
            changed[idx] = fresh
            data.append({"ie": fresh, "app": {k: changed.get(v, v) for k, v in app.items()}})
    data.append({"ie": fresh + 1, "app": {"fn": eq["fn"], "arg": changed[rhs]}})
    decl["thm"]["type"] = fresh + 1
    return data + [decl]

dump("repeat_big", second_literal(str(1 << 64)))
dump("different_big", second_literal(str((1 << 64) + 1)))
dump("low_word", second_literal("0"))
dump("twice_big", second_literal(str(1 << 65)))
for name, value in (("digit_limit", "9" * 4096), ("too_many_digits", "9" * 4097),
                    ("bad_decimal", "9" * 30 + "x"), ("extra_zero", "0" + "9" * 25)):
    x = rows("sameBig")
    next(row for row in x if "natVal" in row)["natVal"] = value
    dump(name, x)
# These changes preserve the shared domains of both recursors.
# Evidence itself has type Prop but cannot replace either hypothesis.
for node, case in ((39, "badDirectHyp"), (45, "badContainerHyp")):
    x = rows("Evidence38")
    terms = {r["ie"]: r for r in x if "ie" in r}
    assert terms[node]["forallE"]["type"] in (18, 41)
    terms[node]["forallE"]["type"] = 28
    dump(case, x)
# Replace Evidence.step c in the result by Evidence.basic.
x = rows("Evidence38")
terms = {r["ie"]: r for r in x if "ie" in r}
assert terms[38]["app"]["arg"] == 37
terms[38]["app"]["arg"] = 33
dump("badSmallConstructor", x)
x = rows("Evidence38")
x[-1]["inductive"]["types"][0]["numNested"] = 0
dump("badSmallCount", x)
# Change a recursive premise to a well-typed but unrelated domain.
for node, original, case in ((158, 9, "badWitnessHyp"), (177, 166, "badIndexHyp")):
    x = rows("Certificate38")
    terms = {r["ie"]: r for r in x if "ie" in r}
    assert terms[node]["forallE"]["type"] == original
    terms[node]["forallE"]["type"] = 1
    dump(case, x)
x = rows("Certificate38")
x[-1]["inductive"]["recs"][1]["numIndices"] = 0
dump("badWitnessTail", x)
x = rows("Certificate38")
x[-1]["inductive"]["types"][0]["isImpredicative"] = False
dump("badWitnessFlags", x)
# Replace the predicate at the field by fun n => F a n -> F a n.
# The recursive occurrence in the domain of the arrow is forbidden.
x = rows("Certificate38")
block = x.pop()
terms = {r["ie"]: r for r in x if "ie" in r}
assert max(terms) == 198 and terms[127]["app"] == {"arg": 5, "fn": 126}
x += [
    {"ie": 199, "app": {"fn": 113, "arg": 8}},
    {"ie": 200, "app": {"fn": 199, "arg": 12}},
    {"ie": 201, "forallE": dict(terms[135]["forallE"], type=127, body=200)},
    {"ie": 202, "lam": dict(terms[128]["lam"], body=201)},
    {"ie": 203, "app": {"fn": 125, "arg": 202}},
    {"ie": 204, "forallE": dict(terms[135]["forallE"], type=203)},
    {"ie": 205, "forallE": dict(terms[136]["forallE"], body=204)},
]
block["inductive"]["ctors"][1]["type"] = 205
dump("negativeWitness", x + [block])
# The three constructor premises of both predicate recursors must be
# present in order even though neither recursor has reduction rules.
x = rows("Witnesses38")
g = x[-1]["inductive"]
assert all(r["rules"] == [] and r["numMinors"] == 3 for r in g["recs"])
for t in g["types"]:
    t.update(isImpredicative=True, hasProjections=False)
dump("smallPredicates", x)
for i in (0, 1):
    g["types"][i]["isImpredicative"] = False
    dump("mixedImp" + str(i), x)
    g["types"][i]["isImpredicative"] = True
g["types"][1]["hasLargeElim"] = True
dump("mixedPredicate", x)
g["types"][1].update(hasLargeElim=False, hasProjections=True)
dump("projectPredicate", x)
x = rows("Witnesses38")
terms = {r["ie"]: r for r in x if "ie" in r}
# Repeat Present.seen in place of Present.heard. Both applications
# type-check and both recursors still agree on the minor domains.
assert terms[10]["app"]["arg"] == 9
terms[10]["app"]["arg"] = terms[7]["app"]["arg"]
dump("duplicatePredicateCase", x)
x = rows("Witnesses38")
x[-1]["inductive"]["recs"][0]["numMinors"] -= 1
dump("shortPredicate", x)
x = rows("Witnesses38")
x[-1]["inductive"]["recs"][0]["rules"] = [{"ctor": 5, "nfields": 0, "rhs": 29}]
dump("predicateRule", x)
modern = rows("Or38")
assert modern[0]["meta"]["format"]["version"] == "3.2.0"
group = next(r["inductive"] for r in modern if "inductive" in r)
assert not group["types"][0]["hasLargeElim"]
assert group["recs"][0]["rules"] == [] and group["recs"][0]["numMinors"] == 2
group["recs"][0]["numMinors"] = 0
dump("missing_minors", modern)
group["recs"][0]["numMinors"] = 2
group["types"][0]["hasLargeElim"] = True
dump("missing_rules", modern)
p = rows("keep")
assert p[0]["meta"]["format"]["version"] == "3.1.0"
assert p[-1]["thm"]["value"] != 0 and {"ie": 0, "sort": 0} in p
dump("ordered", p, sort_keys=True, ensure_ascii=True)
dump("reversed", [dict(reversed(list(row.items()))) for row in p])
dump("unicode", rows("keep₂"), ensure_ascii=True)
x = copy.deepcopy(p)
x[1]["str"]["str"] = 'ok"\\\t\n😀'
dump("escapes", x)
for version in ("3.0.0", "3.2.0", "9.9.9"):
    x = copy.deepcopy(p)
    x[0]["meta"]["format"]["version"] = version
    dump("version" + version, x)
x = copy.deepcopy(p)
new_id = sum("ie" in row for row in p)
x.insert(-1, {"ie": new_id, "mdata": {"expr": x[-1]["thm"]["value"], "data": {}}})
x[-1]["thm"]["value"] = new_id
dump("metadata", x)
x[-2]["mdata"]["expr"] = new_id
dump("self_metadata", x)
for k, v in (("value", 0), ("type", 0), ("all", []), ("name", 0)):
    x = copy.deepcopy(p)
    x[-1]["thm"][k] = v
    dump("bad_" + k, x)
x = copy.deepcopy(p)
x[-1]["thm"]["value"] = new_id
dump("forward", x)
x = copy.deepcopy(p)
x[1]["in"] += 1
dump("gap", x)
x = copy.deepcopy(p)
x[-1]["thm"]["extra"] = True
dump("extra", x)
x = rows("idU")
params = x[-1]["def"]["levelParams"]
assert len(params) == 1
x[-1]["def"]["levelParams"] = []
dump("free_universe", x)
x[-1]["def"]["levelParams"] = params * 2
dump("repeated_universe", x)
x = rows("idU")
d = x[-1].pop("def")
d.pop("hints")
d.pop("safety")
x[-1]["thm"] = d
dump("nonprop", x)
x = rows("two")
values = [r for r in x if r.get("natVal") == "2"]
assert len(values) == 1
values[0]["natVal"] = "3"
dump("wrong_sum", x)
x = rows("sealed")
x[-1]["opaque"]["isUnsafe"] = True
dump("unsafe_opaque", x)
x = rows("boolId")
first = next(r["inductive"] for r in x if "inductive" in r)
first["ctors"][0]["numFields"] += 1
dump("wrong_field_count", x)
first["ctors"][0]["numFields"] -= 1
first["recs"][0]["rules"][0]["nfields"] += 1
dump("wrong_rule_count", x)
first["recs"][0]["rules"][0]["nfields"] -= 1
first["recs"][0]["rules"][0]["rhs"] = 0
dump("wrong_rule_body", x)
# Replace the transparent type abbreviation by a type-correct arrow
# with the recursive occurrence in its domain.
x = rows("AliasCtor")
ids = {r["str"]["str"]: r["in"] for r in x if "str" in r and r["str"]["pre"] == 0}
definitions = {r["def"]["name"]: r["def"] for r in x if "def" in r}
first = definitions[ids["firstTy"]]
arrow = definitions[ids["arrowTy"]]
assert arrow["value"] < first["value"]
first["value"] = arrow["value"]
dump("negative_alias", x)

# Only the unindexed single-constructor type has projection permission.
x = rows("Group38")
types = next(row["inductive"]["types"] for row in x
             if len(row.get("inductive", {}).get("types", [])) == 2)
assert types[0]["hasProjections"] and not types[1]["hasProjections"]
types[0]["hasProjections"] = False
dump("missing_group_projection", x)
types[0]["hasProjections"] = True
types[1]["hasProjections"] = True
dump("bad_group_projection", x)
x = rows("Group38")
pos = next(i for i, r in enumerate(x) if r.get("def", {}).get("name") == 0)
dump("duplicate_anon", x[:pos+1] + x[pos:])
true_id = next(r["in"] for r in x if r.get("str", {}).get("str") == "true")
x[pos]["def"]["value"] = next(r["ie"] for r in x if r.get("const", {}).get("name") == true_id)
dump("wrong_anon", x, separators=(",", ":"))
# A namespace prefix uses a raw dictionary index but no kernel slot.
# Shift every name in a checked theorem. Keep expression and level indices fixed.
def shift_names(value, offset, key=None):
    if isinstance(value, list):
        return [shift_names(v, offset, key) for v in value]
    if isinstance(value, dict):
        return {k: shift_names(v, offset, k) for k, v in value.items()}
    if type(value) is int and value and key in (
            "name", "in", "pre", "induct", "param", "levelParams", "typeName",
            "ctor", "ctors", "all"):
        return value + offset
    return value

base_window = rows("letWindow8")
spaced = shift_names(base_window, 2)
spaced[1:1] = [{"in": 1, "str": {"pre": 0, "str": "Reserve"}},
               {"in": 2, "num": {"pre": 1, "i": 0}}]
dump("slot_shift", spaced, separators=(",", ":"))
dump("slot_shift_general", spaced)
# The recursor must use the raw parent of the original inductive.
wrong_parent = copy.deepcopy(spaced)
rec = next(r for r in wrong_parent if r.get("str", {}).get("str") == "rec")
assert rec["str"]["pre"] == 3
rec["str"]["pre"] = 1
dump("slot_wrong_parent", wrong_parent)
# Unused dictionary entries still participate in duplicate detection.
dup = copy.deepcopy(spaced)
dup[2] = {"in": 2, "str": {"pre": 0, "str": "Reserve"}}
dump("slot_duplicate", dup)
bad_slot = shift_names(rows("wrong_letWindow8"), 2)
bad_slot[1:1] = spaced[1:3]
dump("slot_bad_proof", bad_slot, separators=(",", ":"))


# The same constructor and field types do not suffice if eta is off.
for structure in ("Small", "Select"):
    x = rows("Eta38")
    rec_id = next(r["in"] for r in x if r.get("str") == {"pre": 0, "str": structure})
    ty = next(r["inductive"]["types"][0] for r in x if "inductive" in r
              and r["inductive"]["types"][0]["name"] == rec_id)
    assert ty["hasEta"]
    ty["hasEta"] = False
    dump("eta_off_" + structure, x)

x = rows("Eta38")
mark = next(r["in"] for r in x if r.get("str") == {"pre": 0, "str": "markK"})
x = x[:next(i for i, r in enumerate(x) if r.get("thm", {}).get("name") == mark)+1]
proof = x.pop()["thm"]
terms = {r["ie"]: r for r in x if "ie" in r}
param = terms[proof["type"]]["forallE"]
eq = terms[param["body"]]["app"]
i = len(terms)
x.extend([{"ie": i, "natVal": "8"},
          {"ie": i+1, "app": dict(eq, arg=i)},
          {"ie": i+2, "forallE": dict(param, body=i+1)}])
proof["type"] = i+2
dump("wrong_k_result", x + [{"thm": proof}])

# The first declaration uses imax u v = max (imax u v) v.
# Keep only this declaration so each negative fails at its own term.
x = rows("Guards38")
x = x[:next(i for i, row in enumerate(x) if "def" in row) + 1]
g = next(row for row in x if "max" in row)
assert g["max"] == [3, 2]
g["max"] = [1, 2]
dump("imax_zero_case", x)
g["max"] = [2, 2]
dump("imax_successor_case", x)
g["max"] = [3, 2]
x[0]["meta"]["format"]["version"] = "3.1.0"
dump("imax_legacy", x)

# The constructor's data field is legal only in an impredicative
# predicate. Format 3.2 omits its Prop-only computation rule.
x = rows("PredWitness")
x[0]["meta"]["format"]["version"] = "3.2.0"
g = x[-1]["inductive"]
t = g["types"][0]
assert not g["recs"][0]["levelParams"] and not g["recs"][0]["k"]
t.pop("isReflexive")
t.update(hasEta=False, hasLargeElim=False, hasProjections=False,
         isImpredicative=True, isK=False)
g["recs"][0]["rules"] = []
dump("imp_predicate", x)
t["isImpredicative"] = False
dump("pred_data_field", x)

# Lower only the result universe, leaving the same constructor and
# elimination rule. The field Type 1 itself lives in Type 2.
x = rows("LargeCarrier")
g = x[-1]["inductive"]
terms = {r["ie"]: r for r in x if "ie" in r}
field = terms[g["ctors"][0]["type"]]["forallE"]["type"]
assert terms[field]["sort"] != terms[g["types"][0]["type"]]["sort"]
g["types"][0]["type"] = field
dump("small_carrier", x)

x = rows("boolId")
for row in x:
    if "inductive" not in row:
        continue
    block = row["inductive"]
    t = block["types"][0]
    t.pop("isReflexive")
    t.update(hasEta=False, hasLargeElim=True, hasProjections=False,
             isImpredicative=False, isK=block["recs"][0]["k"])
dump("old_header", x)
x[0]["meta"]["format"]["version"] = "3.2.0"
dump("modern", x)
# Keep the payload and recursor unchanged while varying capability bits.
# An enum cannot have projections, eta, K, or impredicativity.
enum = next(r["inductive"] for r in x if "inductive" in r and len(r["inductive"]["ctors"]) == 2)
t = enum["types"][0]
for flag in ("hasProjections", "hasEta", "isImpredicative"):
    t[flag] = True
    dump("bad_" + flag, x)
    t[flag] = False
t["isK"] = enum["recs"][0]["k"] = True
dump("bad_enum_k", x)
t["isK"] = enum["recs"][0]["k"] = False
eq = next(r["inductive"] for r in x if "inductive" in r and r["inductive"]["recs"][0]["k"])
eq["types"][0]["isK"] = eq["recs"][0]["k"] = False
dump("large_without_k", x)
eq["types"][0]["isK"] = eq["recs"][0]["k"] = True
block["types"][0]["isK"] = not block["recs"][0]["k"]
dump("bad_k", x)
x = rows("fieldEta")
x[0]["meta"]["format"]["version"] = "3.2.0"
data_id = next(r["in"] for r in x if r.get("str") == {"pre": 0, "str": "DataField"})
for row in x:
    if "inductive" in row:
        g = row["inductive"]
        t = g["types"][0]
        t.pop("isReflexive")
        record = t["name"] == data_id
        t.update(hasEta=record, hasLargeElim=True, hasProjections=record,
                 isImpredicative=False, isK=g["recs"][0]["k"])
        if record:
            data_type = t
assert any("proj" in r for r in x)
dump("field_eta_enabled", x)
data_type["hasEta"] = False
dump("field_eta_disabled", x)
data_type["hasProjections"] = False
dump("field_proj_disabled", x)
dump("header_only", p[:1])
dump("no_decl", p[:-1])
dump("no_header", p[1:])
dump("second_header", p + p[:1])
dump("unknown", p + [{"unknown": 1}])
dump("late_error", p + [{"ie": new_id, "bvar": -1}])
dump("sticky", p[:1] + [{"unknown": 1}] + p[1:])
dump("untrusted", p[:-1] + [{"axiom": {"name": 1, "type": 4,
     "isUnsafe": False, "levelParams": []}}])
raw = Path("keep.ndjson").read_bytes()
# Each byte of an eight-byte window can be a line ending.
# A newline inside a quoted key must still end its record and fail.
head, rest = raw.split(b"\n", 1)
key = head.index(b'"meta"') + 2
for lane in range(8):
    pad = (lane - (len(head) - 1)) % 8
    padded = head + b" " * pad + b"\n" + rest
    assert (padded.index(b"\n") - 1) % 8 == lane
    Path(f"lane{lane}.ndjson").write_bytes(padded)
    pad = 8 + (lane - (key - 1)) % 8
    split_key = head[:1] + b" " * pad + head[1:key] + b"\n" + head[key:] + b"\n" + rest
    assert (split_key.index(b"\n") - 1) % 8 == lane
    Path(f"lane_bad{lane}.ndjson").write_bytes(split_key)
# The opening brace is consumed by format detection before the first block.
for size in (65536, 65537, 65538, 131073):
    body = raw.rstrip()
    Path(f"block{size}.ndjson").write_bytes(
        body[:1] + b" " * (size - len(body)) + body[1:])
encoded = raw.replace(b'"keep"', '"δelta"'.encode(), 1)
first = encoded.index('δ'.encode())
split = encoded[:1] + b" " * (65536 - first) + encoded[1:]
assert split[65536:65538] == 'δ'.encode()
Path("split_char.ndjson").write_bytes(split)
Path("split_bad.ndjson").write_bytes(split[:65537] + b"!" + split[65538:])
Path("block_bad.ndjson").write_bytes(Path("block65537.ndjson").read_bytes() + b"\n{")
# Same bucket (42923) for two different decoded components at the root.
fresh = max(row.get("in", 0) for row in p) + 1
colliding = [{"in": fresh + i, "str": {"pre": 0, "str": component}}
             for i, component in enumerate(("tag1140", "tag4004", "tag1140"))]
dump("shared_bucket", p + colliding[:2])
dump("bucket_repeat", p + colliding)
Path("crlf.ndjson").write_bytes(b" \t" + raw.replace(b"\n", b"\r\n"))
Path("duplicate.ndjson").write_bytes(raw.replace(b'"ie":0', b'"ie":0,"\\u0069e":0', 1))
Path("overflow.ndjson").write_bytes(raw.replace(b'"ie":0', b'"ie":18446744073709551616', 1))
Path("leading_zero.ndjson").write_bytes(raw.replace(b'"ie":0', b'"ie":00', 1))
Path("surrogate.ndjson").write_bytes(raw.replace(b'"keep"', b'"\\ud800"', 1))
Path("bad_utf8.ndjson").write_bytes(raw.replace(b'"keep"', b'"\xc0\x80"', 1))
Path("truncated.ndjson").write_bytes(raw.rstrip()[:-1])
Path("nul.ndjson").write_bytes(raw + b'\0')
Path("overlong.ndjson").write_bytes(raw + b'{' + b' ' * 1048576 + b'}')
Path("deep.ndjson").write_bytes(raw + b'{"ie":7,"bvar":' + b'[' * 65 + b']' * 65 + b'}')
# Keep the theorem and proof unchanged while moving the final application
# across the former boundary. Both arguments pass through metadata aliases.
large = rows("two")
decl = large.pop()
terms = {r["ie"]: r for r in large if "ie" in r}
app = terms[decl["thm"]["value"]]["app"]
high = 2**21
# More dictionary entries than kernel slots. The shifted theorem still
# uses the same number of live symbols as the unshifted theorem.
shifted_window = shift_names(base_window, high)
with Path("largeNames.ndjson").open("w") as out:
    print(canonical(shifted_window[0]), file=out)
    for i in range(1, high+1):
        out.write('{"in":%d,"num":{"i":%d,"pre":0}}\n' % (i, i))
    for row in shifted_window[1:]:
        print(canonical(row), file=out)

with Path("largeMap.ndjson").open("w") as out:
    for row in large:
        print(canonical(row), file=out)
    for i in range(len(terms), high):
        out.write('{"ie":%d,"sort":0}\n' % i)
    for j, part in enumerate(("fn", "arg")):
        print(canonical({"ie": high+j, "mdata": {"expr": app[part], "data": {}}}), file=out)
    print(canonical({"app": {"arg": high+1, "fn": high}, "ie": high+2}), file=out)
    decl["thm"]["value"] = high+2
    print(canonical(decl), file=out)

# The legacy format permits sparse ids. Check the last valid slot,
# duplicate detection, a missing reference and independent name limits.
def sparse(name, pos, use, extra="", ident=1):
    text = f"0.1.0\n{ident} #NS 0 idProp\n{pos} #ES 0\n{extra}"
    text += f"2 #EP 0 1 {use} {use}\n3 #EV 0\n4 #EL 0 1 {use} 3\n#DEF 1 2 4\n"
    Path(name + ".ndjson").write_text(text)
last = 2**27-1
sparse("lastExpression", last, last)
sparse("overExpression", last+1, last+1)
sparse("duplicateExpression", last, last, f"{last} #ES 0\n")
sparse("missingExpression", last, last-1)
sparse("overName", last, last, ident=2**21)

# The same digit check allows the full word in a legacy #EN payload.
for name, n in (("wordToken", 2**64-1), ("overflowToken", 2**64)):
    Path(name + ".ndjson").write_text("0.1.0\n1 #EN %d\n" % n)
    Path(name + "Name.ndjson").write_text("0.1.0\n1 #NI 0 %d\n" % n)

PY

expect() {
  local expected=$1 name=$2 rc=0
  "$checker" --check-export "$name.ndjson" > result.log 2>&1 || rc=$?
  if [[ $rc != "$expected" ]]; then
    echo "$checker $name file returned $rc, expected $expected" >&2
    cat result.log >&2
    exit 1
  fi
  rc=0
  "$checker" --check-export - < "$name.ndjson" > result.log 2>&1 || rc=$?
  if [[ $rc != "$expected" ]]; then
    echo "$checker $name stdin returned $rc, expected $expected" >&2
    cat result.log >&2
    exit 1
  fi
}

for stage in "$@"; do
  checker="$repo/build/$stage"
  "$checker" --features | grep -q "export-ndjson"
  "$checker" --help | grep -q "Lean NDJSON"
  for offset in {0..7}; do
    expect 0 "lane$offset"
    expect 1 "lane_bad$offset"
  done
  for name in scratchUse largeMap largeNames lastExpression wordToken wordTokenName AliasCtor telescope witnessProof witnesses blockedReduction deepSteps deepSum erasedEq discardLarge deepContext fullContext sharedChain threeScopes spaced_two compact_two reordered_two escaped_two \
      BinderReuse38 \
      choicePair ChoiceTree hashMapNode wrappedData bothPackets etaPair etaPairRev \
      mapTrees mapJson covStore bothFirst freshCopy laterCopy twinElim coupleElim claims computedClaim \
      indexClosed indexValue \
      EmptyStem BranchChain stemValue withContra Tree Grove GroveA BranchArrow SharedDomain PredWitness ExposedField LargeCarrier treeSum groveSum pairSum 'Lean.Syntax.getHeadInfo?' \
      idU withLet sealed keep keep₂ boolId swap either inc two regroup regroupSucc throwRefl catchRefl quotientApp quotientPred structElim foldedProjection \
      distinctSeals proofParameter betaParameter \
      emptyNeutral markerEta dataFieldEq colorEq fieldEta letWitnessEq \
      transportedProof transportedData \
      sharedPair sharedEq sharedLocal sharedDeep dataWindow proofWindow proofCascade letWindow7 letWindow8 \
      sharedBeta sharedBetaTail \
      PairTree TwinTree pairCountOne wrapPair Marked markedOne modernRelations projectedCall projectedLarge projectedLocal projectedLocalRev \
      projectedMixed projectedMixedRev samePoint \
      scopedForall scopedMapped scopedUnder LayerA layerScoreOne LeftSteps stepsCross Links38 Relates relatesSelf Related38 wideApply \
      opaqueWitness opaqueWitnessRev opaqueValue opaqueValueRev \
      nestedProof nestedProofRev nestedData nestedDataRev \
      branchEmpty branchCons \
      lambdaDomainEq \
      nulOnly nulLeading nulMiddle nulExpansion \
      unicodeRefl emptyRefl decideString subRefl truncateSub \
      divRefl remRefl divLarge remLarge divZero remZero divSmall remSmall zeroMod modOpen \
      bigDiv bigMod wideDiv wideMod wideSmall wideSub wideModZero wideDivZero \
      checkedArgs dependentArgs revealedTail splitArgs equalPrefix betaScoped betaDirect twinApply twinOrder applyOperation applyPredicate relatedInputs sharedSub sharedSubCopy letPair wrapLet \
      telescopeProof telescopeData telescopeOther hiddenProof \
      deepSubst groupedImp impredDomain mixedOffset nestedSucc maxWord aboveWord sameBig manyDigits \
      wideEarlier widerEarlier openPredecessor openOffset oneLargePow zeroLargePow \
      residueLarge residueOdd residueWrap residueUnit residueZero resumeConversion tripProduct projectionFirst projectionCost sharedHeadField sameProducer \
      heldAddOffset heldMulOffset openBranches selectedMajor foldOffsets unfoldOffsets foldListOffset rawOffsets foldedPrimitive openPrimitive \
      chosenPair foldValues takeLeft takeRight selectBoth dropInput \
      nextAtTwo nextOpen twoSteps twoStepsSymm zeroStep manySteps \
      entryEnd entryShort entryChanged entryAdded entryOpen \
      limbPowZero limbPowSmall limbPowLarge limbPowCarry limbDivCuts \
      limbDivNear limbDivSmall limbDivZero limbModZero limbModWide \
      limbModBits limbModEdge limbModUnit \
      limbHalf limbRadixQuot limbRadixMod limbQuotCarry limbShortMod \
      limbOneMax limbZeroMax \
      retitled_colAndWord retitled_colOrWord retitled_colXorWord \
      zero_bit_step first_colAndWord first_colOrWord first_colXorWord \
      colAndWord colAndWide colAndRun colAndLeft colAndRight \
      colOrWord colOrWide colOrRun colOrLeft colOrRight \
      colXorWord colXorWide colXorRun colXorLeft colXorRight \
      packedCarry packedBack packedFirst packedMiddle packedLast \
      packedOdd packedEven packedPower packedFold packedRepeat \
      spineOdd spineEven spineBase spineNested spineChain \
      leafNested leafCaptured leafOrder \
      runShiftHigh carryAcross runLow runBorrow runDecimal runBoundary runSaturate \
      runZero runProduct runPredecessor runEqual runCompare \
shiftedWord unshiftedWord shiftedWide unshiftedWide emptyShift hugeShift \
      natPow32 natPow64 natPow128 bigSucc bigProd bigSum bigDecide bigLe \
      decNat addNat mulNat evalFirstTest evalZeroTest \
      intDivMod finReverse natMulLt uint8Complement uint64Complement decodeFour intWidth sortRun linearGo punitExt sizeDivides mapTR simpCases reprConfig Quot38 Bytes38 duplicate_unicodeRefl duplicate_Bytes38 \
      nulName nulNameSum \
      dup_nulOnly dup_nulLeading dup_nulMiddle \
      long_unicodeRefl long_Bytes38 \
      Nat.modCore_lt Trans.noConfusion renamed_add renamed_beq Classical.choice Quot.sound propext Missing BitVec.decEq._proof_1 \
      OtherEq eq_of_heq noConfusion List.below Fin.noConfusion BitVec.noConfusion DecidableRel repeat_big digit_limit \
      ordered reversed unicode escapes version3.0.0 version3.2.0 metadata modern Group38 Witnesses38 Relations38 LegacyProof34 Decision34 Evidence38 Certificate38 Duplex38 smallPredicates Eta38 Guards38 imp_predicate field_eta_enabled Or38 crlf \
      slot_shift slot_shift_general \
      block65536 block65537 block65538 block131073 split_char shared_bucket; do
    expect 0 "$name"
  done
  if [[ $(uname -s) == Linux ]]; then
    # Constrain address space in a subshell. The reader must not start
    # when the sparse reservation fails, even on a valid first record.
    (ulimit -v 1048576 && expect 2 telescope)
  fi
  for name in overExpression duplicateExpression missingExpression overName overflowToken overflowTokenName \
      slot_wrong_parent slot_duplicate slot_bad_proof \
      negative_alias missing_group_projection bad_group_projection duplicate_anon wrong_anon \
      eta_off_Small eta_off_Select wrong_k_result \
      imax_zero_case imax_successor_case imax_legacy \
      pred_data_field small_carrier bad_hasProjections bad_hasEta bad_isImpredicative bad_enum_k \
      large_without_k field_eta_disabled field_proj_disabled \
      wrong_lambda_domain \
      wrong_branchEmpty wrong_branchCons \
      wrong_PairTree wrong_TwinTree wrong_pairCountOne wrong_wrapPair wrong_projectedCall wrong_projectedLarge \
      wrong_projectedLocal wrong_projectedLocalRev \
      wrong_projectedMixed wrong_projectedMixedRev wrong_samePoint \
      wrong_wide_1 wrong_wide_2 wrong_wide_4 wrong_wide_target wrong_folded_projection \
      wrong_fold_1_Relates wrong_fold_3_Relates wrong_fold_argument_Relates \
      wrong_fold_1_Related38 wrong_fold_3_Related38 wrong_fold_argument_Related38 \
      wrongLayerUniverse wrongLayerCall missingLayerRule wrongLayerIndex \
      notSort_scopedForall notSort_scopedMapped notSort_scopedUnder \
      wrong_steps_order wrong_steps_parameter wrong_steps_reflexive \
      wrong_steps_hyp_LeftSteps wrong_steps_hyp_Links38 \
      wrong_relation_index wrong_relation_major wrong_relation_hyp wrong_relation_count \
      wrong_relation_rules wrong_modern_rules wrong_relation_elim wrong_modern_hyp \
      wrong_sharedBeta wrong_sharedBetaTail \
      wrong_dataWindow wrong_proofWindow wrong_proofCascade wrong_letWindow7 wrong_letWindow8 \
      wrong_sharedEq wrong_sharedLocal wrong_sharedDeep wrong_sharedPair wrong_sharedChain \
      wrong_transport_proof wrong_transport_data \
      wrong_let_type wrong_let_value wrong_let_body \
      ignored_field constant_major wrong_rec_name \
      wrong_witness_proof wrong_witness_data wrong_nestedData wrong_nestedDataRev \
      wrong_opaqueValue wrong_opaqueValueRev \
      wrong_telescope wrong_data_result wrong_dataFieldEq wrong_colorEq mixedScopes dataOnly app_digit app_suffix app_end app_empty const_long const_null binder_missing \
      binder_kind self_fn self_arg self_body self_type \
      choice_negative choice_fields choice_result choice_duplicate badBagField badGraphField \
      negativePacket badPacketRec wrong_etaPair wrong_etaPairRev wrongIndexClosed \
      negativeMap badMapRec negativeDelay badStoreRec negativeFirst \
      copyOtherBody copyReverseLevels copyOtherGroup copyOtherMarker missingSource laterBody laterLevels \
      wrongTwinOwner repeatTwinField wrongTwinPath wrongAccessor wrongAccessorBody unsafeClaim falseClaim \
      mutual_order mutual_header mutual_negative shared_negative repeated_local negativeContainer wrongStem nested_count wrong_motive same_rec \
      other_rule no_equation rec_universe rec_field wrong_minor duplicate_group wrong_nested_value \
      version9.9.9 self_metadata bad_value bad_type bad_all bad_name forward \
      gap extra higher_domain nonprop free_universe repeated_universe wrong_field_count \
      different_big twice_big low_word too_many_digits bad_decimal extra_zero \
      sealed_proof_34 wrong_proof_34 data_proof_34 \
      bad_decision_101820 bad_decision_3 bad_legacy_div bad_legacy_modCore bad_legacy_test bad_legacy_route \
      changed_worker_div changed_worker_modCore changed_div changed_mod wrong_divLarge wrong_remLarge \
      wrong_bigDiv wrong_bigMod wrong_wideDiv wrong_wideMod wrong_wideSmall wrong_wideSub \
      wrong_wideModZero wrong_wideDivZero \
      wrong_wideEarlier wrong_widerEarlier wrong_oneLargePow wrong_zeroLargePow \
      wrong_uint8Complement wrong_uint64Complement wrong_hugePower changed_shiftLeft changed_shiftRight \
      wrongMajor wrongMinor wrongAnchor wrong_foldOffsets wrong_unfoldOffsets wrong_rawOffsets wrappedOffsets \
      wrong_chosenPair wrong_scratchUse wrong_foldValues wrong_takeLeft wrong_takeRight illTypedDropped \
      wrong_nextAtTwo wrong_twoSteps wrong_twoStepsSymm wrong_zeroStep wrong_manySteps \
      wrong_limbPowZero wrong_limbPowSmall wrong_limbPowLarge wrong_limbPowCarry \
      wrong_limbDivCuts wrong_limbDivNear wrong_limbDivSmall wrong_limbDivZero \
      wrong_limbModZero wrong_limbModWide wrong_limbModBits wrong_limbModEdge \
      wrong_limbModUnit \
      wrong_limbHalf wrong_limbRadixQuot wrong_limbRadixMod wrong_limbQuotCarry \
      wrong_limbShortMod \
      wrong_limbOneMax wrong_limbZeroMax \
      wrong_retitled_colAndWord wrong_retitled_colOrWord wrong_retitled_colXorWord \
      changed_bit_step changed_colAndWord changed_colOrWord changed_colXorWord \
      wrong_colAndWord wrong_colAndWide wrong_colAndRun wrong_colAndLeft \
      wrong_colAndRight wrong_colOrWord wrong_colOrWide wrong_colOrRun \
      wrong_colOrLeft wrong_colOrRight wrong_colXorWord wrong_colXorWide \
      wrong_colXorRun wrong_colXorLeft wrong_colXorRight \
      wrong_packedCarry wrong_packedBack wrong_packedFirst wrong_packedMiddle \
      wrong_packedLast wrong_packedOdd wrong_packedEven wrong_packedPower \
      wrong_packedFold wrong_packedRepeat \
      wrong_spineOdd wrong_spineEven wrong_spineBase wrong_spineNested \
      wrong_spineChain \
      wrong_leafNested wrong_leafCaptured wrong_leafOrder \
      wrong_runShiftHigh wrong_carryAcross wrong_runLow wrong_runBorrow wrong_runDecimal wrong_runBoundary wrong_runSaturate \
      wrong_runZero wrong_runProduct wrong_runPredecessor wrong_runEqual wrong_runCompare \
      wrong_entryEnd wrong_entryShort wrong_entryChanged wrong_entryAdded \
wrong_shiftedWord wrong_unshiftedWord wrong_shiftedWide wrong_unshiftedWide \
      wrong_emptyShift wrong_hugeShift \
      wrong_residueLarge wrong_residueOdd wrong_residueWrap wrong_residueUnit wrong_residueZero \
      forged_add forged_beq wrong_natPow64 wrong_natPow128 wrong_bigProd wrong_bigSum wrong_bigSucc \
      unsafe_Classical.choice unsafe_propext unsafe_Quot.sound unsafe_Missing \
      mistyped_Classical.choice mistyped_propext mistyped_Quot.sound mistyped_Missing \
      wrong_long_unicodeRefl wrong_long_Bytes38 \
      wrong_nulOnly wrong_nulLeading wrong_nulMiddle \
      wrong_nulRaw wrong_nulByte wrong_nulKey wrong_nulAlias wrong_nulSum \
      wrong_unicodeRefl wrong_Bytes38 wrong_sort_Quot38 wrong_sort_Quot.sound \
      odd_hex non_hex upper_hex \
      distinct_opaque repeat_marker use_marker unknown_intro swapped_type swapped_ctor swapped_lift swapped_ind \
      mistyped_type mistyped_ctor mistyped_lift mistyped_ind \
      missing_offset wrongField wrongSharedField wrongTripProduct wrongBlocked wrongResume wrongStep wrongSum wrong_full_reader wrong_full_scope deepUnbound unbound_deep wrong_betaScoped wrong_betaDirect wrong_twinApply wrong_twinOrder wrong_applyOperation wrong_applyPredicate wrong_relatedInputs wrong_openPrimitive wrong_letPair wrong_wrapLet wrong_equalPrefix wrong_ignored wrong_split other_binder wrong_equality different_imax0 different_imax1 missing_summand1 missing_summand3 \
      wrong_rule_count wrong_rule_body wrong_sum unsafe_opaque old_header badDirectHyp badContainerHyp badSmallConstructor badSmallCount \
      badWitnessHyp badIndexHyp badWitnessTail badWitnessFlags negativeWitness \
    mixedImp0 mixedImp1 mixedPredicate projectPredicate duplicatePredicateCase shortPredicate predicateRule \
    missing_minors missing_rules bad_k header_only no_decl no_header \
      second_header unknown late_error sticky untrusted duplicate overflow leading_zero \
      surrogate bad_utf8 truncated nul overlong deep block_bad split_bad bucket_repeat; do
    expect 1 "$name"
  done
  expect 1 bad_value
  line=$(awk 'END { print NR }' bad_value.ndjson)
  grep -Fqx "[tlean] NDJSON line $line" result.log
  if grep -Fq "[trace-reject]" result.log; then
    echo "$checker bad_value emitted [trace-reject] without --trace-reject" >&2
    exit 1
  fi
  tr_rc=0
  "$checker" --trace-reject --check-export bad_value.ndjson > trace_reject.log 2>&1 || tr_rc=$?
  test "$tr_rc" -eq 1
  grep -Fq "[trace-reject]" trace_reject.log
  expect 1 header_only
  grep -Fqx "[tlean] NDJSON contains no checked declaration" result.log
  for legacy in valid_recursive_nat reject_wrong_ind_result reject_non_positive_ind; do
    expected=1
    if [[ $legacy == valid_* ]]; then expected=0; fi
    rc=0
    "$checker" --check-export "$repo/tests/export/$legacy.export" > result.log 2>&1 || rc=$?
    test "$rc" -eq "$expected"
  done
  echo "[OK] $stage NDJSON exports and negative controls passed through file and stdin"
done
test "$#" -gt 0
