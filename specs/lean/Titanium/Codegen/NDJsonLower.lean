import Titanium.Codegen.ExportLower
import Titanium.Frontend.NDJson

namespace Titanium.Codegen
open Titanium.Frontend
open Titanium.Kernel

/-!
Structured expressions for the streaming NDJSON reader. Each builder
threads a fresh SSA register index through typed MLIR statements. Binding
a result evaluates it once, including calls that advance the input.
-/
private abbrev NX := Nat → List MLIRStmt × Reg × Nat

private def nv (name : String) : NX :=
  fun i => ([], Reg.named name, i)

private def nc (n : Nat) : NX :=
  fun i => ([.ops [.constI64 (.tmp i) n]], Reg.tmp i, i + 1)

private def nb (op : Reg → Reg → Reg → MLIROp) (x y : NX) : NX :=
  fun i =>
    let a := x i
    let b := y a.2.2
    let r := Reg.tmp b.2.2
    (a.1 ++ b.1 ++ [.ops [op r a.2.1 b.2.1]], r, b.2.2 + 1)

private def nadd (x y : NX) : NX := nb MLIROp.addi64 x y
private def nsub (x y : NX) : NX := nb MLIROp.subi64 x y
private def nmul (x y : NX) : NX := nb MLIROp.mulI64 x y
private def nand (x y : NX) : NX := nb MLIROp.andi64 x y
private def nor (x y : NX) : NX := nb MLIROp.ori64 x y
private def nxor (x y : NX) : NX := nb MLIROp.xori64 x y
private def nshl (x y : NX) : NX := nb MLIROp.shli64 x y
private def nshr (x y : NX) : NX := nb MLIROp.shrui64 x y

private def ncmp (p : CmpPred) (x y : NX) : NX :=
  fun i =>
    let a := x i
    let b := y a.2.2
    let n := b.2.2
    (a.1 ++ b.1 ++ [.ops
        [ .cmpi64 (.tmp n) p a.2.1 b.2.1
        , .constI64 (.tmp (n+1)) 1, .constI64 (.tmp (n+2)) 0
        , .selectI64 (.tmp (n+3)) (.tmp n) (.tmp (n+1)) (.tmp (n+2)) ]],
     Reg.tmp (n+3), n+4)

private def neqv (x y : NX) : NX := ncmp .eq x y
private def nlt (x y : NX) : NX := ncmp .ult x y
private def nis (x : NX) (n : Nat) : NX := neqv x (nc n)
private def nnot (x : NX) : NX := nis x 0
private def ninc (x : NX) : NX := nadd x (nc 1)
private def nrange (x : NX) (lo hi : Nat) : NX :=
  nand (nnot (nlt x (nc lo))) (nlt x (nc hi))

private def nall (xs : List NX) : NX := xs.foldl nand (nc 1)
private def nany (xs : List NX) : NX := xs.foldl nor (nc 0)

private def nbranch (test yes no : NX) : NX :=
  fun i =>
    let a := test i
    let n := a.2.2
    let y := yes (n+2)
    let z := no y.2.2
    let r := Reg.tmp z.2.2
    (a.1 ++
       [ .ops [.constI64 (.tmp n) 0, .cmpi64 (.tmp (n+1)) .ugt a.2.1 (.tmp n)]
       , .ifI64 r (.tmp (n+1)) y.1 y.2.1 z.1 z.2.1 ],
     r, z.2.2 + 1)

private def nargs (xs : List NX) (start : Nat) : List MLIRStmt × List Reg × Nat :=
  xs.foldl (fun acc x =>
    let a := x acc.2.2
    (acc.1 ++ a.1, acc.2.1 ++ [a.2.1], a.2.2)) ([], [], start)

private def ncall (fn : String) (xs : List NX) : NX :=
  fun i =>
    let a := nargs xs i
    let r := Reg.tmp a.2.2
    (a.1 ++ [.ops [.callI64 r fn ([Reg.named "st"] ++ a.2.1)]], r, a.2.2 + 1)

private def nseq (xs : List NX) : NX :=
  fun i => xs.foldl (fun acc x =>
    let a := x acc.2.2
    (acc.1 ++ a.1, a.2.1, a.2.2)) ([], Reg.named "st", i)

private def nbind (name : String) (x : NX) : NX :=
  fun i =>
    let a := x i
    let t := Reg.tmp a.2.2
    (a.1 ++ [.ops [.constI64 t 0, .addi64 (.named name) a.2.1 t]], Reg.named name, a.2.2 + 1)

private def nlet1 (x : NX) (f : NX → NX) : NX :=
  fun i =>
    let a := x i
    let body := f (fun j => ([], a.2.1, j)) a.2.2
    (a.1 ++ body.1, body.2.1, body.2.2)

/-- The first state register is the continuation flag. Loop results are
    projected only after the final transition has completed. -/
private def nloop (label : String) (names : List String) (init step : List NX) (out : Nat) : NX :=
  fun i =>
    let a := nargs init i
    let n := a.2.2
    let params := (List.range names.length).map (fun k => Reg.tmp (n+k))
    let next := n + names.length
    let b := nargs step (next+2)
    (a.1 ++
       [ .whileStmts label a.2.1 params
           [.constI64 (.tmp next) 0, .cmpi64 (.tmp (next+1)) .ugt (.tmp n) (.tmp next)]
           (.tmp (next+1)) (names.map Reg.named) b.1 b.2.1 ],
     Reg.proj label out, b.2.2)

private def ngetExprWord (wordOff : Nat) (x : NX) : NX :=
  fun i =>
    let rx := x i
    let n := rx.2.2
    (rx.1 ++ [.ops
      [ .constI64 (.tmp n) (OFF_E_AOS + wordOff)
      , .constI64 (.tmp (n + 1)) 2
      , .shli64 (.tmp (n + 2)) rx.2.1 (.tmp (n + 1))
      , .addi64 (.tmp (n + 3)) (.tmp n) (.tmp (n + 2))
      , .gepI64 (.tmp (n + 4)) (.named "st") (.tmp (n + 3))
      , .loadI64Ptr (.tmp (n + 5)) (.tmp (n + 4))
      ]],
     Reg.tmp (n + 5), n + 6)

private def nget (base : Nat) (x : NX) : NX :=
  if base == OFF_E_TAG then
    fun i =>
      let w := ngetExprWord 0 x i
      let n := w.2.2
      (w.1 ++ [.ops [.constI64 (.tmp n) E_TAG_MASK, .andi64 (.tmp (n + 1)) w.2.1 (.tmp n)]],
       Reg.tmp (n + 1), n + 2)
  else if base == OFF_E_A then
    ngetExprWord 1 x
  else if base == OFF_E_B then
    ngetExprWord 2 x
  else if base == OFF_E_C then
    ngetExprWord 3 x
  else if base == OFF_E_DEF then
    fun i =>
      let w := ngetExprWord 0 x i
      let n := w.2.2
      (w.1 ++ [.ops [.constI64 (.tmp n) E_DEF_SHIFT, .shrui64 (.tmp (n + 1)) w.2.1 (.tmp n)]],
       Reg.tmp (n + 1), n + 2)
  else
    fun i =>
      let a := nadd (nc base) x i
      let n := a.2.2
      (a.1 ++ [.ops [.gepI64 (.tmp n) (.named "st") a.2.1, .loadI64Ptr (.tmp (n+1)) (.tmp n)]],
       Reg.tmp (n+1), n+2)

private def nstoreExpr4 (id w0 w1 w2 w3 : NX) : NX :=
  fun i =>
    let ri := id i
    let r0 := w0 ri.2.2
    let r1 := w1 r0.2.2
    let r2 := w2 r1.2.2
    let r3 := w3 r2.2.2
    let n := r3.2.2
    (ri.1 ++ r0.1 ++ r1.1 ++ r2.1 ++ r3.1 ++ [.ops
      [ .constI64 (.tmp n) OFF_E_AOS
      , .constI64 (.tmp (n + 1)) 2
      , .shli64 (.tmp (n + 2)) ri.2.1 (.tmp (n + 1))
      , .addi64 (.tmp (n + 3)) (.tmp n) (.tmp (n + 2))
      , .gepI64 (.tmp (n + 4)) (.named "st") (.tmp (n + 3))
      , .storeI64Ptr r0.2.1 (.tmp (n + 4))
      , .constI64 (.tmp (n + 5)) 1
      , .gepI64 (.tmp (n + 6)) (.tmp (n + 4)) (.tmp (n + 5))
      , .storeI64Ptr r1.2.1 (.tmp (n + 6))
      , .gepI64 (.tmp (n + 7)) (.tmp (n + 4)) (.tmp (n + 1))
      , .storeI64Ptr r2.2.1 (.tmp (n + 7))
      , .constI64 (.tmp (n + 8)) 3
      , .gepI64 (.tmp (n + 9)) (.tmp (n + 4)) (.tmp (n + 8))
      , .storeI64Ptr r3.2.1 (.tmp (n + 9))
      ]],
     ri.2.1, n + 10)

private def E_SCOPE_MASK_HI : Nat := 18446744073708503040
private def E_SCOPE_ONE : Nat := 1048576
private def E_BELOW_BIT : Nat := 131072
private def E_FV_LP_MASK : Nat := 786432
private def E_PROJ_COPY_MASK : Nat := 18446744073709420544

/-- Parse-time 64-bit `ExprInfo` word bit layout for committed expressions:
    - Bits `0..60` (61 bits): `bvarMask`, bit `i` set iff `bvar i` occurs free.
    - Bit `61`: `INFO_OVER`, set iff any `bvar i` with `i >= 61` occurs free.
    - Bits `0..61` (62 bits): `INFO_MASK62` (`bvarMask | OVER`).
    - Bit `62`: `INFO_SEEN`, set on 1st parent reference.
    - Bit `63`: `INFO_SHARED`, set on 2nd+ parent reference. -/
def INFO_BVAR_MASK : Nat := 2305843009213693951
def INFO_OVER : Nat := 2305843009213693952
def INFO_MASK62 : Nat := 4611686018427387903
def INFO_SEEN : Nat := 4611686018427387904
def INFO_SHARED : Nat := 9223372036854775808
def NBE_INFO_CAP : Nat := E_COMMIT_CAP

/-- Load `einfo[id]`, update `SEEN`/`SHARED` bits in place only if not already
    `INFO_SHARED` (bit 63 = sign bit, avoiding redundant RMW dirtying of hot
    shared cache lines), and return the pre-update 64-bit `ExprInfo` word.
    Requires `%einfo : !llvm.ptr` in scope. -/
private def ninfoTouch (id : NX) : NX :=
  fun i =>
    let rx := id i
    let n := rx.2.2
    (rx.1 ++
      [ .ops
          [ .gepI64 (.tmp n) (.named "einfo") rx.2.1
          , .loadI64Ptr (.tmp (n + 1)) (.tmp n)
          , .constI64 (.tmp (n + 2)) 0
          , .cmpi64 (.tmp (n + 3)) .slt (.tmp (n + 1)) (.tmp (n + 2))
          ]
      , .ifI64 (.tmp (n + 11)) (.tmp (n + 3))
          []
          (.tmp (n + 2))
          [ .ops
              [ .constI64 (.tmp (n + 4)) 1
              , .shli64 (.tmp (n + 5)) (.tmp (n + 1)) (.tmp (n + 4))
              , .constI64 (.tmp (n + 6)) INFO_SHARED
              , .andi64 (.tmp (n + 7)) (.tmp (n + 5)) (.tmp (n + 6))
              , .constI64 (.tmp (n + 8)) INFO_SEEN
              , .ori64 (.tmp (n + 9)) (.tmp (n + 1)) (.tmp (n + 8))
              , .ori64 (.tmp (n + 10)) (.tmp (n + 9)) (.tmp (n + 7))
              , .storeI64Ptr (.tmp (n + 10)) (.tmp n)
              ]
          ]
          (.tmp (n + 2))
      ],
     Reg.tmp (n + 1), n + 12)

/-- Store `val` into `einfo[id]`. Requires `%einfo : !llvm.ptr` in scope. -/
private def ninfoStore (id val : NX) : NX :=
  fun i =>
    let ri := id i
    let rv := val ri.2.2
    let n := rv.2.2
    (ri.1 ++ rv.1 ++ [.ops
      [ .gepI64 (.tmp n) (.named "einfo") ri.2.1
      , .storeI64Ptr rv.2.1 (.tmp n)
      ]],
     rv.2.1, n + 1)

/-- Load `einfo[id]` if `K_NBE_INFO_PTR` is non-null and `id < NBE_INFO_CAP`;
    otherwise return `INFO_OVER` to trigger the conservative fallback. -/
private def ninfoLoadOrOver (id : NX) : NX :=
  fun i =>
    let rx := id i
    let n := rx.2.2
    (rx.1 ++
      [ .ops
          [ .constI64 (.tmp n) K_NBE_INFO_PTR
          , .gepI64 (.tmp (n + 1)) (.named "st") (.tmp n)
          , .loadPtr (.tmp (n + 2)) (.tmp (n + 1))
          , .nullPtr (.tmp (n + 3))
          , .ptrNe (.tmp (n + 4)) (.tmp (n + 2)) (.tmp (n + 3))
          , .constI64 (.tmp (n + 5)) NBE_INFO_CAP
          , .cmpi64 (.tmp (n + 6)) .ult rx.2.1 (.tmp (n + 5))
          , .andi1 (.tmp (n + 7)) (.tmp (n + 4)) (.tmp (n + 6))
          , .constI64 (.tmp (n + 8)) INFO_OVER ]
      , .ifI64 (.tmp (n + 9)) (.tmp (n + 7))
          [ .ops
              [ .gepI64 (.tmp (n + 10)) (.tmp (n + 2)) rx.2.1
              , .loadI64Ptr (.tmp (n + 11)) (.tmp (n + 10)) ] ]
          (.tmp (n + 11))
          [] (.tmp (n + 8)) ],
     Reg.tmp (n + 9), n + 12)

/-- Branchless `bvar idx` info word (mask shift amount to `< 64` to avoid LLVM poison). -/
private def ninfoBVar (idx : NX) : NX :=
  fun i =>
    let rx := idx i
    let n := rx.2.2
    (rx.1 ++ [.ops
      [ .constI64 (.tmp n) 63
      , .andi64 (.tmp (n + 1)) rx.2.1 (.tmp n)
      , .constI64 (.tmp (n + 2)) 1
      , .shli64 (.tmp (n + 3)) (.tmp (n + 2)) (.tmp (n + 1))
      , .constI64 (.tmp (n + 4)) 61
      , .cmpi64 (.tmp (n + 5)) .ult rx.2.1 (.tmp (n + 4))
      , .constI64 (.tmp (n + 6)) INFO_OVER
      , .selectI64 (.tmp (n + 7)) (.tmp (n + 5)) (.tmp (n + 3)) (.tmp (n + 6))
      ]],
     Reg.tmp (n + 7), n + 8)

private def ninfoApp (slot f a : NX) : NX :=
  nlet1 (ninfoTouch f) (fun ifn =>
    nlet1 (ninfoTouch a) (fun iarg =>
      ninfoStore slot (nand (nor ifn iarg) (nc INFO_MASK62))))

private def ninfoBinder (slot d b : NX) : NX :=
  nlet1 (ninfoTouch d) (fun idom =>
    nlet1 (ninfoTouch b) (fun ibod =>
      ninfoStore slot
        (nor (nand idom (nc INFO_MASK62))
          (nor (nshr (nand ibod (nc INFO_BVAR_MASK)) (nc 1))
               (nand ibod (nc INFO_OVER))))))

private def ninfoLet (slot t v b : NX) : NX :=
  nlet1 (ninfoTouch t) (fun ity =>
    nlet1 (ninfoTouch v) (fun ival =>
      nlet1 (ninfoTouch b) (fun ibod =>
        ninfoStore slot
          (nor (nand (nor ity ival) (nc INFO_MASK62))
            (nor (nshr (nand ibod (nc INFO_BVAR_MASK)) (nc 1))
                 (nand ibod (nc INFO_OVER)))))))

private def ninfoProj (slot s : NX) : NX :=
  nlet1 (ninfoTouch s) (fun ist =>
    ninfoStore slot (nand ist (nc INFO_MASK62)))

private def njoinHi (sa sb : NX) : NX :=
  fun i =>
    let ra := sa i
    let rb := sb ra.2.2
    let n := rb.2.2
    (ra.1 ++ rb.1 ++ [.ops
      [ .constI64 (.tmp n) 0
      , .cmpi64 (.tmp (n + 1)) .eq ra.2.1 (.tmp n)
      , .cmpi64 (.tmp (n + 2)) .eq rb.2.1 (.tmp n)
      , .ori1 (.tmp (n + 3)) (.tmp (n + 1)) (.tmp (n + 2))
      , .cmpi64 (.tmp (n + 4)) .ult ra.2.1 rb.2.1
      , .selectI64 (.tmp (n + 5)) (.tmp (n + 4)) rb.2.1 ra.2.1
      , .selectI64 (.tmp (n + 6)) (.tmp (n + 3)) (.tmp n) (.tmp (n + 5))
      ]],
     Reg.tmp (n + 6), n + 7)

private def nunderHi (sb : NX) : NX :=
  fun i =>
    let rb := sb i
    let n := rb.2.2
    (rb.1 ++ [.ops
      [ .constI64 (.tmp n) E_SCOPE_ONE
      , .cmpi64 (.tmp (n + 1)) .ugt rb.2.1 (.tmp n)
      , .subi64 (.tmp (n + 2)) rb.2.1 (.tmp n)
      , .selectI64 (.tmp (n + 3)) (.tmp (n + 1)) (.tmp (n + 2)) rb.2.1
      ]],
     Reg.tmp (n + 3), n + 4)

private def nword0App (wf wa : NX) : NX :=
  nlet1 (njoinHi (nand wf (nc E_SCOPE_MASK_HI)) (nand wa (nc E_SCOPE_MASK_HI))) (fun scopeHi =>
    nor scopeHi
      (nor (nand (nand wf wa) (nc E_BELOW_BIT))
        (nor (nand (nor wf wa) (nc E_FV_LP_MASK)) (nc 65539))))

private def nword0Binder (tag wt wb : NX) : NX :=
  nlet1 (njoinHi (nand wt (nc E_SCOPE_MASK_HI)) (nunderHi (nand wb (nc E_SCOPE_MASK_HI)))) (fun scopeHi =>
    nor scopeHi
      (nor (nand (nand wt wb) (nc E_BELOW_BIT))
        (nor (nand (nor wt wb) (nc E_FV_LP_MASK)) (nor (nc E_ALLOC_FLAG) tag))))

private def nword0Let (wt wv wb : NX) : NX :=
  nlet1 (njoinHi (nand wt (nc E_SCOPE_MASK_HI)) (nand wv (nc E_SCOPE_MASK_HI))) (fun domHi =>
    nlet1 (njoinHi domHi (nunderHi (nand wb (nc E_SCOPE_MASK_HI)))) (fun scopeHi =>
      nor scopeHi
        (nor (nand (nand (nand wt wv) wb) (nc E_BELOW_BIT))
          (nor (nand (nor (nor wt wv) wb) (nc E_FV_LP_MASK)) (nc 65542)))))

private def nword0Proj (ws : NX) : NX :=
  nor (nand ws (nc E_PROJ_COPY_MASK)) (nc 65545)

private def nword0BVar (idx : NX) : NX :=
  nor (nshl (nadd idx (nc 2)) (nc 20)) (nc 196608)

private def nword0Sort (uk : NX) : NX :=
  nlet1 (nand (nget OFF_U_DEF uk) (nc 2)) (fun ubit =>
    nadd (nc 1245185) (nshl ubit (nc 18)))

private def nword0Const (hasLpBit : NX) : NX :=
  nadd (nc 1245186) (nshl hasLpBit (nc 18))

private def nput (base : Nat) (x y : NX) : NX :=
  fun i =>
    let a := nadd (nc base) x i
    let b := y a.2.2
    let n := b.2.2
    (a.1 ++ b.1 ++ [.ops [.gepI64 (.tmp n) (.named "st") a.2.1, .storeI64Ptr b.2.1 (.tmp n)]],
     b.2.1, n+1)

private def nread (slot : Nat) : NX := nget slot (nc 0)
private def nset (slot : Nat) (v : NX) : NX := nput slot (nc 0) v

private def nfunction (name : String) (args : List String) (body : NX) : MLIRFunc :=
  let a := body 0
  { name := name
    params := [(Reg.named "st", .ptr)] ++ args.map (fun k => (Reg.named k, MLIRType.i64))
    retTy := .i64
    ops := []
    stmts := a.1
    retVal := a.2.1 }

def ndJsonGlobals : List GlobalStr :=
  [ { sym := "ndLinux", text := "Linux" }
  , { sym := "ndGenerated", text := ndGeneratedMarker }
  , { sym := "ndContextMarker", text := ndContextMarker }
  , { sym := "ndHygiene", text := ndHygieneMarker }
  , { sym := "ndErrorPrefix", text := "[tlean] NDJSON line " }
  , { sym := "ndNoDecl", text := "[tlean] NDJSON contains no checked declaration" }
  , { sym := "ndEnvParStats", text := "TLEAN_PAR_STATS" }
  , { sym := "ndParStatPfx", text := "[tlean-par] queued=" }
  , { sym := "ndParStatAcc", text := " accepted=" }
  , { sym := "ndParStatFb", text := " fallback=" }
  , { sym := "ndParStatFl", text := " flushes=" }
  , { sym := "ndParBail0", text := "[tlean-par] bail: steps=" }
  , { sym := "ndParBail1", text := " fuel=" }
  , { sym := "ndParBail2", text := " ovf=" }
  , { sym := "ndParBail3", text := " infer=" }
  , { sym := "ndParBail4", text := " eq=" }
  , { sym := "ndParBail5", text := " check=" }
  , { sym := "ndParBail6", text := " sort=" }
  , { sym := "ndParBail7", text := " eval=" } ] ++
  ndKeywords.map (fun key => {sym := key, text := key}) ++
    ((["nd30", "nd31", "nd32"].zip ndVersions).map (fun (sym, v) => {sym := sym, text := v}))

/-- Scratch for one NDJSON record. All offsets are words relative to the
    export heap. Byte cursors are relative to the line buffer. -/
private def ndFailed : Nat := 83000000
private def ndEqName : Nat := 83000001
private def ndCursor : Nat := 83000002
private def ndFree : Nat := 83000003
private def ndHeader : Nat := 83000004
private def ndCommitted : Nat := 83000005
private def ndNames : Nat := 83000006
private def ndLevels : Nat := 83000007
private def ndExprs : Nat := 83000008
private def ndTokens : Nat := 83000009
private def ndModern : Nat := 83000010
private def ndNatName : Nat := 83000011
private def ndZeroName : Nat := 83000012
private def ndSuccName : Nat := 83000013
private def ndReflName : Nat := 83000015
private def ndIeDirect : Nat := 83000016
private def ndAuxCommitNext : Nat := 83000017
private def ndCommitLimit : Nat := 83000018
private def ndScopeEmpty : Nat := 83000019
private def ndNextScopeId : Nat := 83000020
private def ndScopeCacheNext : Nat := 83000021
private def ndScopeMask : Nat := 83000022
private def ndScopeCacheBase : Nat := 83000032
def ndLineWord : Nat := 126500000
private def ndTraceProp : Nat := 83600079
def ndParQueuePtr : Nat := 83601000
def ndParQueueLen : Nat := 83601001
def ndParNThreads : Nat := 83601002
def ndParUndeclCnt : Nat := 83601003
def ndParUndeclOverflow : Nat := 83601004
def ndThmQueuePtr : Nat := 83601005
def ndThmQueueLen : Nat := 83601006
def ndParNbePoolPtr : Nat := 83601007
def ndParStatQueued : Nat := 83601008
def ndParStatFallback : Nat := 83601009
def ndParStatFlushes : Nat := 83601010
def ndParStatBailBase : Nat := 83601011
private def PAR_Q_CAP : Nat := 16384
private def THM_Q_CAP : Nat := 65536
private def ndKind : Nat := 83200000
private def ndValue : Nat := 83300000
private def ndEnd : Nat := 83400000
private def ndKey : Nat := 83500000

private def nfail : NX := nseq [nset ndFailed (nc 1), nc 0]
private def nok : NX := nnot (nread ndFailed)
private def nrequire (test : NX) : NX := nbranch test (nc 1) nfail

private def nline (pos : NX) : NX := nb MLIROp.gepI8 (nv "st") (nadd (nc (ndLineWord*8)) pos)
private def nchar (pos : NX) : NX :=
  fun i =>
    let a := nline pos i
    let n := a.2.2
    (a.1 ++ [.ops [.loadI8Ptr (.tmp n) a.2.1, .extui8to64 (.tmp (n+1)) (.tmp n)]],
     Reg.tmp (n+1), n+2)

private def nwrite (pos ch : NX) : NX :=
  fun i =>
    let a := nline pos i
    let b := ch a.2.2
    let n := b.2.2
    (a.1 ++ b.1 ++ [.ops [.trunci64to8 (.tmp n) b.2.1, .storeI8Ptr (.tmp n) a.2.1]],
     b.2.1, n+1)

private def nword (key : String) : NX :=
  fun i => ([.ops [.addrOf (.tmp i) key]], Reg.tmp i, i+1)

private def nmatch (lhs rhs : NX) : NX :=
  fun i =>
    let a := lhs i
    let b := rhs a.2.2
    let n := b.2.2
    (a.1 ++ b.1 ++ [.ops
        [ .callExtern (.tmp n) "strcmp" [a.2.1, b.2.1] [.ptr, .ptr] .i32
        , .extsi32to64 (.tmp (n+1)) (.tmp n) ]], Reg.tmp (n+1), n+2)

private def ndLookup : MLIRFunc :=
  let node := nv "node"
  let pos := nv "pos"
  let limit := nget ndEnd node
  let body := nloop "find" ["go","pos","result"]
    [nlt (ninc node) limit, ninc node, nc 0]
    [ nseq [nbind "matched" (nnot (nmatch (nline (nget ndKey pos)) (nv "key"))),
            nbind "next" (nget ndEnd pos),
            nand (nnot (nv "matched")) (nlt (nv "next") limit)]
    , nv "next", nbranch (nv "matched") pos (nc 0) ] 2
  let a := body 0
  { name := "tlean_nd_find"
    params := [(Reg.named "st", .ptr), (Reg.named "node", .i64), (Reg.named "key", .ptr)]
    retTy := .i64
    ops := []
    stmts := a.1
    retVal := a.2.1 }

private def ndiv (x y : NX) : NX := nb MLIROp.divui64 x y
private def nrem (x y : NX) : NX := nb MLIROp.remui64 x y
private def nplus (x : NX) (n : Nat) : NX := nadd x (nc n)
private def nminus (x : NX) (n : Nat) : NX := nsub x (nc n)
private def ncur : NX := nread ndCursor
private def nbyte : NX := nchar ncur
private def nmove (x : NX) : NX := nset ndCursor x
private def nskip : NX := ncall "tlean_nd_skip" []
private def nadvance : NX := nseq [nmove (ninc ncur), nskip]
private def nspace (x : NX) : NX := nany [nis x 32, nis x 9, nis x 13]
private def ntag (x : NX) (t : Nat) : NX := nis (nget ndKind x) t
private def nval (x : NX) : NX := nget ndValue x
private def nend (x : NX) : NX := nget ndEnd x
private def ntext (x : NX) : NX := nline (nval x)
private def nfield (x : NX) (key : String) : NX :=
  ncall "tlean_nd_find" [x, nword key]

private def ndSkipSpace : MLIRFunc :=
  nfunction "tlean_nd_skip" []
    (nmove (nloop "ws" ["more","p"] [nc 1, ncur]
      [nbind "space" (nspace (nchar (nv "p"))), nadd (nv "p") (nv "space")] 1))

/-- Stop before a digit that would overflow. Only a quoted natural literal
    can continue in the decimal prefix table. Numeric indices must fit. -/
private def ndReadNumber : MLIRFunc :=
  let p := nv "at"
  let v := nv "acc"
  let d := nv "digit"
  nfunction "tlean_nd_number" ["start","literal"]
    (nseq
      [ nbind "first" (nchar (nv "start"))
      , nrequire (nrange (nv "first") 48 58)
      , nrequire (nnot (nand (nis (nv "first") 48) (nrange (nchar (ninc (nv "start"))) 48 58)))
      , nloop "digits" ["go","at","acc"] [nok, nv "start", nc 0]
          [ nseq
              [ nbind "ch" (nchar p), nbind "digit" (nminus (nv "ch") 48)
              , nbind "take" (nrange (nv "ch") 48 58)
              , nmove p
              , nbind "fits" (nor (nlt v (nc 1844674407370955161))
                  (nand (nis v 1844674407370955161) (nlt d (nc 6))))
              , nrequire (nany [nnot (nv "take"),nv "fits",nv "literal"])
              , nbind "advance" (nall [nok,nv "take",nv "fits"]), nv "advance" ]
          , ninc p, nbranch (nv "advance") (nadd (nmul v (nc 10)) d) v ] 2 ])

private def ndHex4 : MLIRFunc :=
  let c := nv "byte"
  let lc := nor c (nc 32)
  let digit := nbranch (nrange c 48 58) (nminus c 48)
    (nbranch (nrange lc 97 103) (nminus lc 87) nfail)
  nfunction "tlean_nd_hex" ["p"]
    (nloop "hex" ["go","i","x"] [nc 1,nc 0,nc 0]
      [ nseq [nbind "byte" (nchar (nadd (nv "p") (nv "i"))), nlt (nv "i") (nc 3)]
      , ninc (nv "i"), nadd (nmul (nv "x") (nc 16)) digit ] 2)

private def ndEscapeCode : MLIRFunc :=
  let c := nv "esc"
  let p := nv "p"
  let u := nv "u"
  let low := nv "low"
  let pair := nseq
    [ nrequire (nand (nis (nchar (nplus p 5)) 92) (nis (nchar (nplus p 6)) 117))
    , nbind "low" (ncall "tlean_nd_hex" [nplus p 7])
    , nrequire (nrange low 56320 57344)
    , nmove (nplus p 11)
    , nadd (nplus (nmul (nminus u 55296) (nc 1024)) 65536) (nminus low 56320) ]
  let unicode := nseq
    [ nbind "u" (ncall "tlean_nd_hex" [ninc p])
    , nmove (nplus p 5)
    , nbranch (nrange u 55296 56320) pair
        (nbranch (nrange u 56320 57344) nfail u) ]
  nfunction "tlean_nd_escape" ["p"]
    (nseq
      [ nbind "esc" (nchar p), nmove (ninc p)
      , nbranch (nany [nis c 34, nis c 47, nis c 92]) c
          (nbranch (nis c 117) unicode
            (nbranch (nis c 98) (nc 8)
              (nbranch (nis c 102) (nc 12)
                (nbranch (nis c 110) (nc 10)
                  (nbranch (nis c 114) (nc 13)
                    (nbranch (nis c 116) (nc 9) nfail)))))) ])

private def ndDecodeUtf8 : MLIRFunc :=
  let p := nv "p"
  let c := nv "c"
  let b := nv "b"
  let part := fun (x : NX) => nrange x 128 192
  let add := fun (v : NX) (x : NX) => nadd (nmul v (nc 64)) (nminus x 128)
  nfunction "tlean_nd_utf8" ["p","c"]
    (nseq
      [ nbind "b" (nchar (ninc p)), nrequire (nand (nrange c 194 245) (part b))
      , nbranch (nlt c (nc 224))
          (nseq [nmove (nplus p 2), add (nminus c 192) b])
          (nseq
            [ nbind "third" (nchar (nplus p 2)), nrequire (part (nv "third"))
            , nbranch (nlt c (nc 240))
                (nseq [nmove (nplus p 3), nbind "t" (add (add (nminus c 224) b) (nv "third")),
                  nrequire (nand (nnot (nlt (nv "t") (nc 2048))) (nnot (nrange (nv "t") 55296 57344))), nv "t"])
                (nseq [nmove (nplus p 4), nbind "f" (nchar (nplus p 3)), nrequire (part (nv "f")),
                  nbind "v" (add (add (add (nminus c 240) b) (nv "third")) (nv "f")),
                  nrequire (nrange (nv "v") 65536 1114112), nv "v"]) ]) ])

private def ndEncodeUtf8 : MLIRFunc :=
  let dst := nv "dst"
  let u := nv "u"
  let cont := fun (i : Nat) (divisor : Nat) =>
    nwrite (nplus dst i) (nplus (nrem (ndiv u (nc divisor)) (nc 64)) 128)
  nfunction "tlean_nd_put_utf8" ["dst","u"]
    (nbranch (nlt u (nc 128))
      (nseq [nwrite dst u, ninc dst])
      (nbranch (nlt u (nc 2048))
        (nseq [nwrite dst (nplus (ndiv u (nc 64)) 192), cont 1 1, nplus dst 2])
        (nbranch (nlt u (nc 65536))
          (nseq [nwrite dst (nplus (ndiv u (nc 4096)) 224), cont 1 64, cont 2 1, nplus dst 3])
          (nseq [nwrite dst (nplus (ndiv u (nc 262144)) 240), cont 1 4096, cont 2 64,
            cont 3 1, nplus dst 4]))))

/-- Unescape into the consumed part of the buffer. A surrogate pair
    produces one scalar. A zero byte cannot represent part of a key. -/
private def ndReadString : MLIRFunc :=
  let c := nv "ch"
  let p := nv "at"
  let dst := nv "dst"
  let ordinary := nseq [nmove (ninc p), nwrite dst c, ninc dst]
  let isField := fun (s : String) => nnot (nmatch (nline (nv "key")) (nword s))
  let zero := nbranch (nand (nlt (nc 0) (nv "key"))
      (nor (isField "strVal") (isField "str")))
    (nseq [nwrite dst (nc ndZeroMarker),ninc dst]) nfail
  let special := nseq
    [ nbind "scalar" (nbranch (nis c 92) (ncall "tlean_nd_escape" [ninc p])
        (ncall "tlean_nd_utf8" [p,c]))
    , nbranch nok (nbranch (nv "scalar")
        (ncall "tlean_nd_put_utf8" [dst,nv "scalar"]) zero) dst ]
  nfunction "tlean_nd_string" ["key"]
    (nseq
      [ nrequire (nis nbyte 34), nbind "start" (ninc ncur), nmove (nv "start")
      , nloop "chars" ["more","dst"] [nok, nv "start"]
          [ nseq [nbind "at" ncur, nbind "ch" (nchar p), nrequire (nnot (nlt c (nc 32))),
              nbind "copy" (nand nok (nnot (nis c 34))), nv "copy"]
          , nbranch (nv "copy") (nbranch (nor (nis c 92) (nnot (nlt c (nc 128)))) special ordinary)
              (nseq [nwrite dst (nc 0), nmove (ninc p), dst]) ] 1
      , nv "start" ])

private def nfixed (codes : List Nat) (tag : Nat) : NX :=
  nseq [nrequire (nall ((codes.zip (List.range codes.length)).map
    (fun (c,i) => nis (nchar (nplus ncur i)) c))),
    nmove (nplus ncur codes.length), nc tag]

private def ndMembers : MLIRFunc :=
  let obj := nv "obj"
  let node := nv "node"
  let close := nv "close"
  let readKey := nseq
    [ nbind "keypos" (ncall "tlean_nd_string" [nc 0])
    , nrequire (nnot (ncall "tlean_nd_find" [node,nline (nv "keypos")]))
    , nskip, nrequire (nis nbyte 58), nadvance, nv "keypos" ]
  let readNext := nseq
    [ nbind "key" (nbranch obj readKey (nc 0))
    , nbranch nok (ncall "tlean_nd_parse" [ninc (nv "depth"),nv "key"]) (nc 0)
    , nput ndEnd node (nread ndFree)
    , nskip, nbind "sep" nbyte
    , nrequire (nor (nis (nv "sep") 44) (neqv (nv "sep") close))
    , nbranch nok nadvance (nc 0)
    , nand nok (nis (nv "sep") 44) ]
  nfunction "tlean_nd_members" ["node","depth","obj"]
    (nseq [nbind "close" (nbranch obj (nc 125) (nc 93)), nadvance,
      nbranch (neqv nbyte close) (nseq [nadvance, nc 0])
        (nloop "items" ["go","count"] [nc 1,nc 0] [readNext, ninc (nv "count")] 1)])

private def ndParse : MLIRFunc :=
  let c := nv "c"
  let node := nv "node"
  let store := fun (k : Nat) (v : NX) => nseq [nput ndKind node (nc k), nput ndValue node v]
  let compound := fun (k : Nat) (obj : Nat) => store k (ncall "tlean_nd_members" [node,nv "depth",nc obj])
  let simple := nbranch (nis c 34) (store 2 (ncall "tlean_nd_string" [nv "key"]))
    (nbranch (nrange c 48 58) (store 1 (ncall "tlean_nd_number" [ncur,nc 0]))
      (nput ndKind node
        (nbranch (nis c 102) (nfixed [102,97,108,115,101] 5)
          (nbranch (nis c 116) (nfixed [116,114,117,101] 6)
            (nbranch (nis c 110) (nfixed [110,117,108,108] 7) nfail)))))
  nfunction "tlean_nd_parse" ["depth","key"]
    (nseq
      [ nbind "node" (nread ndFree)
      , nbranch (nall [nok, nlt node (nc ndNodeBound), nlt (nv "depth") (nc ndDepthBound)])
          (nseq [nset ndFree (ninc node), nput ndEnd node (ninc node),
            nput ndKey node (nv "key"), nput ndValue node (nc 0), nbind "c" nbyte,
            nbranch (nis c 123) (compound 3 1) (nbranch (nis c 91) (compound 4 0) simple), node])
          nfail ])

private def nshape (x : NX) (kind count : Nat) : NX :=
  nand (ntag x kind) (nis (nval x) count)

private def nbool (x : NX) : NX := nrange (nget ndKind x) 5 7
private def nwordIs (x : NX) (s : String) : NX :=
  nbranch (ntag x 2) (nnot (nmatch (ntext x) (nword s))) (nc 0)

private def ndUnsigned : MLIRFunc :=
  let x := nv "x"
  nfunction "tlean_nd_uint" ["x","lower","limit","bias"]
    (nbranch (nall [ntag x 1,nnot (nlt (nval x) (nv "lower")),nlt (nval x) (nv "limit")])
      (nadd (nval x) (nv "bias")) nfail)

private def nref (node : NX) (lo : Nat) (limit : NX) (bias : Nat) : NX :=
  ncall "tlean_nd_uint" [node,nc lo,limit,nc bias]
private def ndAnonUsed : Nat := 83600047

private def ndNextSlot : Nat := 83600076
private def ndPendingCopies : Nat := 83600077

/-- Lookup and allocation both preserve the bidirectional mapping.
    Raw zero is reserved lazily, including for universe parameters. -/
private def ndResolveSlot : MLIRFunc :=
  let raw := nv "raw"
  let prior := nv "prior"
  let fresh := nv "fresh"
  let limit := nbranch (nread ndAnonUsed) (nc ndAnonSlot) (nc ndNameBound)
  let install := nbranch (nlt fresh limit)
    (nseq [nput ndSlotBase raw fresh,nput ndSourceBase fresh raw,
           nset ndNextSlot (ninc fresh),fresh]) nfail
  let named := nseq [nbind "prior" (nget ndSlotBase raw),nbranch prior prior install]
  let anon := nbranch (nlt fresh (nc ndNameBound))
    (nseq [nset ndAnonUsed (nc 1),nc ndAnonSlot]) nfail
  nfunction "tlean_nd_resolve_slot" ["raw"]
    (nseq [nbind "fresh" (nread ndNextSlot),
      nbranch (nall [nok,nlt raw (nc ndSourceBound),nlt (nc 0) fresh])
        (nbranch raw named anon) nfail])

private def ndIntern (raw : NX) : NX := ncall "tlean_nd_resolve_slot" [raw]

private def ndReadSymbol : MLIRFunc :=
  nfunction "tlean_nd_symbol" ["node"]
    (ndIntern (nref (nv "node") 0 (nread ndNames) 0))

private def nname (node : NX) : NX := ncall "tlean_nd_symbol" [node]
private def nbinder (node : NX) : NX := nref node 0 (nread ndNames) 0
private def nlevel (node : NX) : NX := nref node 0 (nread ndLevels) 0
private def nexpr (node : NX) : NX := nref node 0 (nread ndExprs) 1
private def nsmall (node : NX) : NX := nref node 0 (nc ndTokenBound) 0
private def ncount (obj : NX) (key : String) : NX := nsmall (nfield obj key)
private def nty (obj : NX) : NX := nexpr (nfield obj "type")
private def ndecl (obj : NX) : NX := nname (nfield obj "name")

private def neach (label : String) (xs : NX) (body : NX) : NX :=
  let e := nv "element"
  nloop label ["more","element","index"]
    [nand nok (nlt (ninc xs) (nend xs)), ninc xs, nc 0]
    [ nseq [body, nand nok (nlt (nend e) (nend xs))]
    , nend e, ninc (nv "index") ] 2

private def ndPushToken : MLIRFunc :=
  let i := nread ndTokens
  nfunction "tlean_nd_push" ["value"]
    (nbranch (nlt i (nc ndTokenBound))
      (nseq [nput OFF_EXP_TOK i (nv "value"), nset ndTokens (ninc i)]) nfail)

private def npush (v : NX) : NX := ncall "tlean_nd_push" [v]
private def nbegin (xs : List NX) : NX := nseq ([nset ndTokens (nc 0)] ++ xs.map npush)

private def ndMapExpr (slot : NX) : NX :=
  nlet1 slot (fun s => nbranch (nread ndIeDirect) s (nget OFF_EXP_E_MAP s))

/-- Disable direct `ie -> ie + 1` mode by backfilling `OFF_EXP_E_MAP[1..ndExprs]`.
    If `jumpOverAux != 0`, advance `K_COMMIT_NEXT` past the aux committed region
    so primary allocations continue up to `E_COMMIT_CAP`. -/
private def ndDisableDirect : MLIRFunc :=
  let k := nv "k"
  let limit := nv "limit"
  nfunction "tlean_nd_disable_direct" ["jumpOverAux"]
    (nbranch (nread ndIeDirect)
      (nseq
        [ nbind "limit" (nread ndExprs)
        , nloop "backfill" ["go","k"] [nlt (nc 0) limit, nc 1]
            [ nseq [nput OFF_EXP_E_MAP k k, nlt k limit], ninc k ] 1
        , nset ndIeDirect (nc 0)
        , nbranch (nv "jumpOverAux")
            (nseq
              [ nset K_COMMIT_NEXT (nread ndAuxCommitNext)
              , nset ndCommitLimit (nc E_COMMIT_CAP) ])
            (nc 0) ])
      (nc 0))

/-- Compute and store the 64-bit `ExprInfo` word for a committed expression `ke`
    and update `SEEN`/`SHARED` bits on its committed children. Used by the slow
    commit path (`tlean_nd_commit`), aux commits, and direct `mdata` copies. -/
private def ndSetExprInfo : MLIRFunc :=
  let ke := nv "ke"
  let tg := nv "tg"
  let body :=
    nbranch (nand (nlt (nc 0) ke) (nlt ke (nc NBE_INFO_CAP)))
      (nseq
        [ nbind "tg" (nget OFF_E_TAG ke)
        , nbranch (nis tg 3)
            (ninfoApp ke (nget OFF_E_A ke) (nget OFF_E_B ke))
            (nbranch (nor (nis tg 4) (nis tg 5))
              (ninfoBinder ke (nget OFF_E_A ke) (nget OFF_E_B ke))
              (nbranch (nis tg 0)
                (ninfoStore ke (ninfoBVar (nget OFF_E_A ke)))
                (nbranch (nis tg 6)
                  (ninfoLet ke (nget OFF_E_A ke) (nget OFF_E_B ke) (nget OFF_E_C ke))
                  (nbranch (nis tg 9)
                    (ninfoProj ke (nget OFF_E_C ke))
                    (ninfoStore ke (nc 0))))))
        , nc 1 ])
      (nc 0)
  let a := body 0
  { name := "tlean_nd_set_info"
    params := [(Reg.named "st", .ptr), (Reg.named "ke", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (.named "ip_off") K_NBE_INFO_PTR
          , .gepI64 (.named "ip_slot") (.named "st") (.named "ip_off")
          , .loadPtr (.named "einfo") (.named "ip_slot")
          , .nullPtr (.named "ip_null")
          , .ptrNe (.named "ip_ok") (.named "einfo") (.named "ip_null")
          , .constI64 (.named "ip_zero") 0 ]
      , .ifI64 (.named "ip_res") (.named "ip_ok")
          a.1 a.2.1
          [] (.named "ip_zero") ]
    retVal := Reg.named "ip_res" }

/-- Allocate an auxiliary committed expression node (`strVal`/`byteArrayVal`
    expansion or `ndCommitTree` folded header) in `[ndAuxCommitBase .. E_COMMIT_CAP)`
    so `K_COMMIT_NEXT` remains lockstep with `ndExprs + 1` while `ndIeDirect == 1`. -/
private def ndAllocAuxCommit : MLIRFunc :=
  let tag := nv "tag"
  let a := nv "a"
  let b := nv "b"
  let c := nv "c"
  let allocFallback :=
    nbranch (nlt (nread K_COMMIT_NEXT) (nread ndCommitLimit))
      (ncall "tlean_k_alloc_commit_e" [tag, a, b, c])
      (nseq [nset K_ERR (nc 1), nfail])
  nfunction "tlean_nd_alloc_aux_commit" ["tag","a","b","c"]
    (nlet1
      (nbranch (nread ndIeDirect)
        (nseq
          [ nbind "aux" (nread ndAuxCommitNext)
          , nbranch (nlt (nv "aux") (nc E_COMMIT_CAP))
              (nseq
                [ nbind "saved" (nread K_COMMIT_NEXT)
                , nset K_COMMIT_NEXT (nv "aux")
                , nbind "ke" (ncall "tlean_k_alloc_commit_e" [tag, a, b, c])
                , nset ndAuxCommitNext (nread K_COMMIT_NEXT)
                , nset K_COMMIT_NEXT (nv "saved")
                , nv "ke" ])
              (nseq [ncall "tlean_nd_disable_direct" [nc 0], allocFallback]) ])
        allocFallback)
      (fun res =>
        nseq
          [ nbranch (nlt (nc 0) res) (ncall "tlean_nd_set_info" [res]) (nc 0)
          , res ]))

/-- Materialize only the `OFF_EXP_E_MAP` slots referenced by a single
    `tlean_exp_process_line` call while `ndIeDirect == 1`. -/
private def ndMatCommit : MLIRFunc :=
  let tag := nv "tag"
  let pos := nv "pos"
  let exprs := nv "exprs"
  let mat := fun (s : NX) =>
    nlet1 s (fun sv =>
      nbranch (nand (nlt (nc 0) sv) (nnot (nlt exprs sv)))
        (nput OFF_EXP_E_MAP sv sv) (nc 0))
  let tok := fun (idx : Nat) => nget OFF_EXP_TOK (nc idx)
  let matInd :=
    nseq
      [ mat (tok 2)
      , nbind "nctors" (tok 3)
      , nloop "matCtor" ["go","k"] [nlt (nc 0) (nv "nctors"), nc 0]
          [ nseq
              [ mat (nget OFF_EXP_TOK (nplus (nadd (nv "k") (nv "k")) 5))
              , nlt (ninc (nv "k")) (nv "nctors") ]
          , ninc (nv "k") ] 1 ]
  let matRec :=
    nseq
      [ mat (tok 1)
      , nbind "nrules" (tok 6)
      , nloop "matRule" ["go","k"] [nlt (nc 0) (nv "nrules"), nc 0]
          [ nseq
              [ mat (nget OFF_EXP_TOK (nplus (nmul (nv "k") (nc 3)) 9))
              , nlt (ninc (nv "k")) (nv "nrules") ]
          , ninc (nv "k") ] 1 ]
  let matDecl :=
    nbranch (nis tag 4262) (nseq [mat (tok 1), mat (tok 2)])
      (nbranch (nis tag 56) (mat (tok 1))
        (nbranch (nis tag 9668) matInd
          (nbranch (nis tag 18595) matRec (nc 0))))
  let matExpr :=
    nseq
      [ nbranch (nnot (nlt (nread K_COMMIT_NEXT) (nread ndCommitLimit)))
          (ncall "tlean_nd_disable_direct" [nc 1]) (nc 0)
      , nbranch (nread ndIeDirect)
          (nbranch (nis tag 161) (nseq [mat (tok 1), mat (tok 2)])
            (nbranch (nor (nis tag 172) (nis tag 176)) (nseq [mat (tok 3), mat (tok 4)])
              (nbranch (nis tag 186) (nseq [mat (tok 2), mat (tok 3), mat (tok 4)])
                (nbranch (nis tag 170) (mat (tok 3)) (nc 0)))))
          (nrequire (nlt (nread K_COMMIT_NEXT) (nread ndCommitLimit))) ]
  nfunction "tlean_nd_mat_commit" ["tag","pos"]
    (nbranch (nread ndIeDirect)
      (nseq
        [ nbind "exprs" (nread ndExprs)
        , nbranch pos
            (nbranch (nlt tag (nc 200)) matExpr (nc 0))
            matDecl ])
      (nbranch (nand pos (nlt tag (nc 200)))
        (nrequire (nlt (nread K_COMMIT_NEXT) (nread ndCommitLimit)))
        (nc 0)))

/-- This is the only declaration sink. It reuses the original type and
    value checks, returning failure on malformed rows and kernel errors. -/
private def ndCommitTokens : MLIRFunc :=
  nfunction "tlean_nd_commit" ["tag","position","word"]
    (nbranch nok
      (nseq
        [ ncall "tlean_nd_mat_commit" [nv "tag", nv "position"]
        , nbranch nok
            (nseq
              [ nbind "rc" (ncall "tlean_exp_process_line"
                  [nv "tag",nread ndTokens,nc 1,nc 0,nv "position",nv "word"])
              , nrequire (nand (nnot (nv "rc")) (nnot (nread K_ERR)))
              , nbranch (nall [nok, nv "position", nlt (nv "tag") (nc 200)])
                  (nseq
                    [ ncall "tlean_nd_set_info" [nget OFF_EXP_E_MAP (nget OFF_EXP_TOK (nc 0))]
                    , nbranch (nis (nv "tag") 163)
                        (nlet1 (nget OFF_EXP_TOK (nc 1)) (fun (cslot : NX) =>
                          nbranch (nlt cslot (nc C_CAP))
                            (nbranch (nnot (nget OFF_C_DEF cslot))
                              (ncall "tlean_par_note_undecl" [cslot]) (nc 0))
                            (nc 0)))
                        (nc 0) ])
                  (nc 0) ])
            (nc 0) ])
      (nc 0))

private def ncommit (tag pos : Nat) : NX := ncall "tlean_nd_commit" [nc tag,nc pos,nc 0]
private def nrow (tag : Nat) (xs : List NX) : NX := nseq [nbegin xs, ncommit tag 1]
private def nrecord : NX :=
  let count := nread ndExprs
  let cur := nread K_EXPORT_MASK
  let target := nbranch (nlt count (nc 4096)) (nc (ndMemoSmall - 1))
    (nbranch (nlt count (nc 65536)) (nc (ndMemoMedium - 1))
      (nc (WH_STREAM_CAP - 1)))
  nseq [nset ndCommitted (ninc (nread ndCommitted)),
    nlet1 target (fun t =>
      nbranch (nlt cur t) (nset K_EXPORT_MASK t) (nc 0))]

private def ndArray : MLIRFunc :=
  let a := nv "a"
  let e := nv "element"
  nfunction "tlean_nd_array" ["a","levels"]
    (nseq [nrequire (ntag a 4),
      neach "members" a (npush (nbranch (nv "levels") (nlevel e) (nname e)))])

private def nparams (x : NX) : NX := ncall "tlean_nd_array" [nfield x "levelParams",nc 0]

private def ndMetadata : MLIRFunc :=
  let m := nv "m"
  let v := nv "v"
  nfunction "tlean_nd_metadata" ["m"]
    (nseq
      [ nbind "v" (nfield (nfield m "format") "version")
      , nrequire (nall [ntag m 3,ntag (nfield m "format") 3,
          nany [nwordIs v "nd30", nwordIs v "nd31", nwordIs v "nd32"]])
      , nset ndModern (nwordIs v "nd32")
      , nset ndHeader (nc 1), nset ndNextSlot (nc 1), nset ndPendingCopies (nc 0), nset ndNames (nc 1), nset ndLevels (nc 1) ])

/-- Bucket heads are dense. Each chain is strictly decreasing in name ID.
    Compare the complete parent and decoded component after a hash match.
    The surface string pool is unused by an export and holds the bytes. -/
private def ndTextUsed : Nat := 83600000
private def ndNameHead : Nat := ndBucketBase
private def ndNameLink : Nat := ndLinkBase
private def ndNameKey : Nat := ndKeyBase
private def ndStoredByte (pos : NX) : NX := nplus pos ((OFF_STRING_EDGE - ndLineWord) * 8)

private def ndSaveText : MLIRFunc :=
  let ch := nv "ch"
  let dst := nv "dst"
  let step := nseq [nbind "ch" (nchar (nv "src")),
    nrequire (nlt dst (nc (STRING_EDGE_CAP * 8))),
    nbranch nok (nwrite (ndStoredByte dst) ch) (nc 0),
    nand nok (nlt (nc 0) ch)]
  nfunction "tlean_nd_save" ["start"]
    (nseq [nbind "base" (nread ndTextUsed),
      nset ndTextUsed (nloop "copy" ["go","src","dst"] [nc 1,nv "start",nv "base"]
        [step,ninc (nv "src"),ninc dst] 2),
      nv "base"])

private def ndCheckName : MLIRFunc :=
  let id := nv "id"
  let head := nv "head"
  let start := nv "start"
  let parent := nv "parent"
  let key := nv "key"
  let c := nv "ch"
  let pos := nv "at"
  let mix := fun (a : NX) (b : NX) => nadd (nmul a (nc 1000003)) b
  let digest := nloop "bytes" ["step","at","h"] [nc 1,start,nv "seed"]
    [ nseq [nbind "ch" (nchar pos),nlt (nc 0) c]
    , ninc pos, mix (nv "h") c ] 2
  let sameText := nbranch (nlt key (nc ndComponentBase))
    (nnot (nmatch (nline start) (nline (ndStoredByte key)))) (nc 0)
  let sameValue := nbranch start sameText (neqv key (nplus (nv "number") ndComponentBase))
  let step := nseq
    [ nbind "prior" (nget ndNameKey id)
    , nbind "key" (nrem (nv "prior") (nc ndParentStride))
    , nbind "next" (nget ndNameLink id)
    , nrequire (nlt (nv "next") id)
    , nbranch (neqv (ndiv (nv "prior") (nc ndParentStride)) parent)
        (nrequire (nnot sameValue)) (nc 1)
    , nand nok (nlt (nc 0) (nv "next")) ]
  let save := nseq
    [ nbind "value" (nbranch start (ncall "tlean_nd_save" [start])
        (nplus (nv "number") ndComponentBase))
    , nbind "fresh" (nread ndNames)
    , nput ndNameKey (nv "fresh") (nadd (nmul parent (nc ndParentStride)) (nv "value"))
    , nput ndNameLink (nv "fresh") head
    , nput ndNameHead (nv "slot") (nv "fresh") ]
  nfunction "tlean_nd_unique" ["parent","start","number"]
    (nseq
      [ nbind "seed" (mix parent (nc 65537))
      , nbind "raw" (nbranch start digest (mix (nplus (nv "seed") 1) (nv "number")))
      , nbind "slot" (nand (nv "raw") (nc (ndNameBuckets - 1)))
      , nbind "head" (nget ndNameHead (nv "slot"))
      , nloop "probe" ["more","id"] [nlt (nc 0) head,head] [step,nv "next"] 1
      , nbranch nok save (nc 0) ])

/-- An operation name is only a candidate. Validate its closed type and
    its defining equations on fresh variables before installing the ID.
    The open comparisons run with the type and conversion caches disabled. -/
private def ndBoolName : Nat := 83600001
private def ndFalseName : Nat := 83600002
private def ndTrueName : Nat := 83600003
private def ndAddName : Nat := 83600004
private def ndMulName : Nat := 83600005
private def ndPowName : Nat := 83600006
private def ndBeqName : Nat := 83600007
private def ndBleName : Nat := 83600008

/-- Reserved names and installation flags use separate slots. Seeing a
    name or parsing a constant does not register a primitive. -/
private def ndNonempty : Nat := 83600010
private def ndNonemptyIntro : Nat := 83600011
private def ndIff : Nat := 83600012
private def ndIffIntro : Nat := 83600013
private def ndClassical : Nat := 83600014
private def ndChoice : Nat := 83600015
private def ndExt : Nat := 83600016
private def ndQuot : Nat := 83600017
private def ndQuotMk : Nat := 83600018
private def ndQuotLift : Nat := 83600019
private def ndQuotInd : Nat := 83600020
private def ndQuotSound : Nat := 83600021
private def ndHole : Nat := 83600022
private def ndHoleSeen : Nat := 83600023
private def ndNonemptyChecked : Nat := 83600024
private def ndIffChecked : Nat := 83600025

private def ndListName : Nat := 83600026
private def ndNilName : Nat := 83600027
private def ndConsName : Nat := 83600028
private def ndArrayName : Nat := 83600029
private def ndArrayMk : Nat := 83600030
private def ndByteName : Nat := 83600031
private def ndByteMk : Nat := 83600032
private def ndUInt8Name : Nat := 83600033
private def ndUInt8OfNat : Nat := 83600034
private def ndCharName : Nat := 83600035
private def ndCharOfNat : Nat := 83600036
private def ndStringName : Nat := 83600037
private def ndStringOfList : Nat := 83600038
private def ndSubName : Nat := 83600039
private def ndPredName : Nat := 83600040
private def ndDivName : Nat := 83600041
private def ndCoreName : Nat := 83600042
private def ndModName : Nat := 83600043
private def ndDivGo : Nat := 83600044
private def ndCoreGo : Nat := 83600045
private def ndCoreReady : Nat := 83600046
private def ndShlName : Nat := 83600048
private def ndShrName : Nat := 83600049
private def ndLandName : Nat := 83600066
private def ndLorName : Nat := 83600067
private def ndXorName : Nat := 83600068
private def ndBoolEqName : Nat := 83600069
private def ndWFRoot : Nat := 83600070
private def ndWFNat : Nat := 83600071
private def ndWFFix : Nat := 83600072
private def ndWFGo : Nat := 83600073

private def ndSpecialName : MLIRFunc :=
  let parent := nv "parent"
  let root := nnot parent
  let under := fun (slot : Nat) =>
    nand (nlt (nc 0) parent) (neqv parent (nread slot))
  let track := fun (s : String) (slot : Nat) =>
    nbranch (nwordIs (nv "text") s) (nset slot (ndIntern (nv "id"))) (nc 0)
  nfunction "tlean_nd_special_name" ["parent","text","id"]
    (nbranch root (nseq
      [ track "Nonempty" ndNonempty,track "Iff" ndIff,track "Classical" ndClassical
      , track "propext" ndExt,track "Quot" ndQuot,track "sorryAx" ndHole
      , track "WellFounded" ndWFRoot
      , track "String" ndStringName,track "Char" ndCharName,track "List" ndListName
      , track "ByteArray" ndByteName,track "Array" ndArrayName,track "UInt8" ndUInt8Name ])
      (nseq
        [ nbranch (under ndWFRoot) (track "Nat" ndWFNat) (nc 0)
        , nbranch (under ndWFNat) (track "fix" ndWFFix) (nc 0)
        , nbranch (under ndWFFix) (track "go" ndWFGo) (nc 0)
        , nbranch (under ndDivName) (track "go" ndDivGo) (nc 0)
        , nbranch (under ndCoreName) (track "go" ndCoreGo) (nc 0)
        , nbranch (under ndClassical) (track "choice" ndChoice) (nc 0)
        , nbranch (under ndNonempty) (track "intro" ndNonemptyIntro) (nc 0)
        , nbranch (under ndIff) (track "intro" ndIffIntro) (nc 0)
        , nbranch (under ndCharName) (track "ofNat" ndCharOfNat) (nc 0)
        , nbranch (under ndUInt8Name) (track "ofNat" ndUInt8OfNat) (nc 0)
        , nbranch (under ndStringName) (track "ofList" ndStringOfList) (nc 0)
        , nbranch (under ndArrayName) (track "mk" ndArrayMk) (nc 0)
        , nbranch (under ndByteName) (track "mk" ndByteMk) (nc 0)
        , nbranch (under ndListName) (nseq [track "nil" ndNilName,track "cons" ndConsName]) (nc 0)
        , nbranch (under ndQuot) (nseq
            [track "mk" ndQuotMk,track "lift" ndQuotLift,
             track "ind" ndQuotInd,track "sound" ndQuotSound]) (nc 0) ]))

private def ndReadName : MLIRFunc :=
  let root := nv "root"
  let name := nv "name"
  let parent := nv "parent"
  let str := nv "str"
  let text := nv "text"
  let obj := nv "obj"
  let track := fun (s : String) (slot : Nat) =>
    nbranch (nwordIs text s) (nset slot (ndIntern name)) (nc 0)
  let stringName := nseq
    [ nbind "text" (nfield str "str"), nrequire (ntag text 2)
    , nbranch nok (ncall "tlean_nd_unique" [nv "rawParent",nval text,nc 0]) (nc 0)
    , nrow 467 [name,nv "rawParent"]
    , nbranch nok (ncall "tlean_nd_special_name" [parent,text,name]) (nc 0)
    , nbranch (nnot parent)
        (nseq [track "Nat" ndNatName,track "Eq" ndEqName,track "Bool" ndBoolName])
        (nbranch (neqv parent (nread ndNatName))
          (nseq [track "zero" ndZeroName,track "succ" ndSuccName,
            track "add" ndAddName,track "mul" ndMulName,track "pow" ndPowName,
            track "beq" ndBeqName,track "ble" ndBleName,
            track "shiftLeft" ndShlName,track "shiftRight" ndShrName,
            track "land" ndLandName,track "lor" ndLorName,track "xor" ndXorName,
            track "pred" ndPredName,track "sub" ndSubName,
            track "div" ndDivName,track "mod" ndModName,track "modCore" ndCoreName])
          (nbranch (neqv parent (nread ndBoolName))
            (nseq [track "false" ndFalseName,track "true" ndTrueName,track "beq" ndBoolEqName])
            (nbranch (neqv parent (nread ndEqName)) (track "refl" ndReflName) (nc 0)))) ]
  let numName := nseq
    [ nbind "num" (nref (nfield obj "i") 0 (nc 4294967296) 0)
    , ncall "tlean_nd_unique" [nv "rawParent",nc 0,nv "num"], nrow 457 [name,nv "rawParent",nv "num"] ]
  nfunction "tlean_nd_name" ["root"]
    (nseq
      [ nbind "name" (nref (nfield root "in") 1
          (nc ndSourceBound) 0)
      , nrequire (neqv name (nread ndNames))
      , nbind "str" (nfield root "str")
      , nbind "obj" (nbranch str str (nfield root "num"))
      , nrequire (nshape obj 3 2)
      , nbind "rawParent" (nbinder (nfield obj "pre"))
      , nbind "mapped" (nget ndSlotBase (nv "rawParent"))
      , nbind "parent" (nbranch (nv "rawParent")
          (nbranch (nv "mapped") (nv "mapped") (nc ndNameBound)) (nc 0))
      , nbranch nok (nbranch str stringName numName) (nc 0)
      , nset ndNames (ninc name) ])

private def ncase (obj : NX) (pairs : List (String × NX)) : NX :=
  pairs.foldl (fun rest p => nbranch (nfield obj p.1) p.2 rest) nfail

private def ndReadLevel : MLIRFunc :=
  let root := nv "root"
  let id := nv "id"
  let pair := fun (field : String) (tag : Nat) =>
    nseq [nbind "pair" (nfield root field), nrequire (nshape (nv "pair") 4 2),
      nrow tag [id,nlevel (ninc (nv "pair")),nlevel (nend (ninc (nv "pair")))]]
  nfunction "tlean_nd_level" ["root"]
    (nseq
      [ nbind "id" (nref (nfield root "il") 1 (nc ndLevelBound) 0)
      , nrequire (neqv id (nread ndLevels))
      , ncase root
          [ ("succ",nrow 691 [id,nlevel (nfield root "succ")])
          , ("param",nrow 688 [id,nname (nfield root "param")])
          , ("max",pair "max" 685), ("imax",pair "imax" 21805) ]
      , nset ndLevels (ninc id) ])

private def ndReadBinder : MLIRFunc :=
  let x := nv "x"
  let b := nv "info"
  let info := nbranch (nwordIs b "default") (nc 0)
    (nbranch (nwordIs b "implicit") (nc 1)
      (nbranch (nwordIs b "strictImplicit") (nc 2)
        (nbranch (nwordIs b "instImplicit") (nc 3) nfail)))
  nfunction "tlean_nd_binder" ["id","x","op"]
    (nseq
      [ nrequire (nshape x 3 4), nbind "info" (nfield x "binderInfo")
      , nbegin [nv "id",info,nbinder (nfield x "name"),nty x,nexpr (nfield x "body")]
      , ncall "tlean_nd_commit" [nv "op",nc 1,nc 0] ])

private def ndReadExpr : MLIRFunc :=
  let root := nv "root"
  let id := nv "id"
  let src := nv "src"
  let x := nv "x"
  let sub := fun (key : String) (count : Nat) (body : NX) =>
    nseq [nbind "x" (nfield root key),nrequire (nshape x 3 count),body]
  let literal := nseq
    [ nbind "str" (nfield root "natVal"),nrequire (ntag (nv "str") 2)
    , nrequire (nlt (nc 0) (nread K_NAT_CID))
    , nbranch nok
        (nseq [nbind "digits" (nval (nv "str")),
          nbind "num" (ncall "tlean_nd_number" [nv "digits",nc 1]),
          nbranch (nnot nbyte) (nrow 174 [id,nv "num"])
            (nbranch (nand nok (nrange nbyte 48 58))
              (ncall "tlean_nd_wide" [id,nv "digits"]) nfail)]) (nc 0) ]
  nfunction "tlean_nd_expr" ["root"]
    (nseq
      [ nbind "src" (nref (nfield root "ie") 0 (nc ndExprBound) 0)
      , nrequire (neqv src (nread ndExprs)), nbind "id" (ninc src)
      , ncase root
          [ ("mdata", sub "mdata" 2
              (nseq [nrequire (ntag (nfield x "data") 3),
                nbind "prior" (nexpr (nfield x "expr")),
                nbranch (nread ndIeDirect)
                  (nseq
                    [ nbranch (nnot (nlt (nread K_COMMIT_NEXT) (nread ndCommitLimit)))
                        (ncall "tlean_nd_disable_direct" [nc 1]) (nc 0)
                    , nbranch (nread ndIeDirect)
                        (nseq
                          [ nrequire (nall [nlt (nc 0) (nv "prior"), neqv (nread K_COMMIT_NEXT) id])
                          , nbranch nok
                              (nseq
                                [ nbind "mw0" (ngetExprWord 0 (nv "prior"))
                                , nstoreExpr4 id
                                    (nv "mw0")
                                    (ngetExprWord 1 (nv "prior"))
                                    (ngetExprWord 2 (nv "prior"))
                                    (ngetExprWord 3 (nv "prior"))
                                , nbranch (nand (nv "mw0") (nc E_HAS_UPARAM_FLAG))
                                    (nput OFF_E_UMASK id (nget OFF_E_UMASK (nv "prior")))
                                    (nc 0)
                                , ncall "tlean_nd_set_info" [id]
                                , nset K_COMMIT_NEXT (ninc id) ])
                              (nc 0) ])
                        (nseq
                          [ nbind "aliasIdD" (nget OFF_EXP_E_MAP (nv "prior"))
                          , nrequire (nand (nlt (nc 0) (nv "aliasIdD")) (nnot (nget OFF_EXP_E_MAP id)))
                          , nbranch nok (nput OFF_EXP_E_MAP id (nv "aliasIdD")) (nc 0) ]) ])
                  (nseq
                    [ nbind "aliasId" (nget OFF_EXP_E_MAP (nv "prior"))
                    , nrequire (nand (nlt (nc 0) (nv "aliasId")) (nnot (nget OFF_EXP_E_MAP id)))
                    , nbranch nok (nput OFF_EXP_E_MAP id (nv "aliasId")) (nc 0) ])]))
          , ("natVal", literal)
          , ("strVal", ncall "tlean_nd_text" [id,nfield root "strVal",nc 0])
          , ("byteArrayVal", ncall "tlean_nd_text" [id,nfield root "byteArrayVal",nc 1])
          , ("proj", sub "proj" 3 (nrow 170
              [id,nname (nfield x "typeName"),ncount x "idx",nexpr (nfield x "struct")]))
          , ("letE", sub "letE" 5
              (nseq [nrequire (nbool (nfield x "nondep")),
                nrow 186 [id,nbinder (nfield x "name"),nty x,nexpr (nfield x "value"),nexpr (nfield x "body")]]))
          , ("forallE", ncall "tlean_nd_binder" [id,nfield root "forallE",nc 176])
          , ("lam", ncall "tlean_nd_binder" [id,nfield root "lam",nc 172])
          , ("sort", nrow 179 [id,nlevel (nfield root "sort")])
          , ("bvar", nrow 182 [id,nref (nfield root "bvar") 0 (nc streamBinderDepth) 0])
          , ("const", sub "const" 2 (nseq [nrequire (nnot (neqv (ndecl x) (nread ndHole))),
              nbegin [id,ndecl x],
              ncall "tlean_nd_array" [nfield x "us",nc 1], ncommit 163 1]))
          , ("app", sub "app" 2 (nrow 161 [id,nexpr (nfield x "fn"),nexpr (nfield x "arg")])) ]
      , nset ndExprs id ])

private def nsingle (xs value : NX) : NX :=
  nbranch (nshape xs 4 1) (neqv (nname (ninc xs)) value) (nc 0)

/-- The allowed universe names and the DAG visitation cache are private
    to one declaration. The cache keys include the entire kernel index.
    A collision causes recomputation. -/
private def ndScopeId : Nat := 83000014
private def ndAllowed : Nat := 88200000
private def ndVisited : Nat := 90300000
private def ndVisitedLevel : Nat := 92400000
private def ndCtorFields : Nat := 93000000

private def ndContext : MLIRFunc :=
  let params := nv "params"
  let id := nv "id"
  let cnt := nv "cnt"
  let freshScope := nseq
    [ nbind "nsid" (ninc (nread ndNextScopeId))
    , nset ndNextScopeId (nv "nsid")
    , nset ndScopeId (nv "nsid")
    , nv "nsid" ]
  let markOne := fun (p : NX) =>
    nseq
      [ nrequire (nnot (neqv (nget ndAllowed p) (nread ndScopeId)))
      , nput ndAllowed p (nread ndScopeId) ]
  let findCached :=
    nloop "scfind" ["go","slot","hit"] [nc 1, nc 0, nc 0]
      [ nseq
          [ nbind "off" (nmul (nv "slot") (nc 6))
          , nbind "sid" (nget ndScopeCacheBase (nv "off"))
          , nbind "matched" (nall [nlt (nc 0) (nv "sid"),
              neqv (nget ndScopeCacheBase (nplus (nv "off") 1)) cnt,
              neqv (nget ndScopeCacheBase (nplus (nv "off") 2)) (nv "p0"),
              neqv (nget ndScopeCacheBase (nplus (nv "off") 3)) (nv "p1"),
              neqv (nget ndScopeCacheBase (nplus (nv "off") 4)) (nv "p2"),
              neqv (nget ndScopeCacheBase (nplus (nv "off") 5)) (nv "p3")])
          , nand (nnot (nv "matched")) (nlt (ninc (nv "slot")) (nc 16)) ]
      , ninc (nv "slot")
      , nbranch (nv "matched") (nv "sid") (nv "hit") ] 2
  let smallContext :=
    nseq
      [ nbind "e0" (ninc params), nbind "p0" (nname (nv "e0"))
      , nbind "e1" (nbranch (nlt (nc 1) cnt) (nend (nv "e0")) (nc 0))
      , nbind "p1" (nbranch (nlt (nc 1) cnt) (nname (nv "e1")) (nc 0))
      , nbind "e2" (nbranch (nlt (nc 2) cnt) (nend (nv "e1")) (nc 0))
      , nbind "p2" (nbranch (nlt (nc 2) cnt) (nname (nv "e2")) (nc 0))
      , nbind "e3" (nbranch (nlt (nc 3) cnt) (nend (nv "e2")) (nc 0))
      , nbind "p3" (nbranch (nlt (nc 3) cnt) (nname (nv "e3")) (nc 0))
      , nbranch nok
          (nseq
            [ nbind "dm0" (nget OFF_U_PARAM_BIT (nv "p0"))
            , nbind "dm1" (nbranch (nlt (nc 1) cnt) (nor (nv "dm0") (nget OFF_U_PARAM_BIT (nv "p1"))) (nv "dm0"))
            , nbind "dm2" (nbranch (nlt (nc 2) cnt) (nor (nv "dm1") (nget OFF_U_PARAM_BIT (nv "p2"))) (nv "dm1"))
            , nbind "dm3" (nbranch (nlt (nc 3) cnt) (nor (nv "dm2") (nget OFF_U_PARAM_BIT (nv "p3"))) (nv "dm2"))
            , nset ndScopeMask (nand (nv "dm3") (nc UPARAM_VALID_MASK))
            , nbind "hitId" findCached
            , nbranch (nv "hitId")
                (nseq
                  [ nset ndScopeId (nv "hitId")
                  , nput ndAllowed (nv "p0") (nv "hitId")
                  , nbranch (nlt (nc 1) cnt) (nput ndAllowed (nv "p1") (nv "hitId")) (nc 0)
                  , nbranch (nlt (nc 2) cnt) (nput ndAllowed (nv "p2") (nv "hitId")) (nc 0)
                  , nbranch (nlt (nc 3) cnt) (nput ndAllowed (nv "p3") (nv "hitId")) (nc 0) ])
                (nseq
                  [ nbind "newId" freshScope
                  , markOne (nv "p0")
                  , nbranch (nlt (nc 1) cnt) (markOne (nv "p1")) (nc 0)
                  , nbranch (nlt (nc 2) cnt) (markOne (nv "p2")) (nc 0)
                  , nbranch (nlt (nc 3) cnt) (markOne (nv "p3")) (nc 0)
                  , nbranch nok
                      (nseq
                        [ nbind "ev" (nread ndScopeCacheNext)
                        , nbind "eoff" (nmul (nv "ev") (nc 6))
                        , nput ndScopeCacheBase (nv "eoff") (nv "newId")
                        , nput ndScopeCacheBase (nplus (nv "eoff") 1) cnt
                        , nput ndScopeCacheBase (nplus (nv "eoff") 2) (nv "p0")
                        , nput ndScopeCacheBase (nplus (nv "eoff") 3) (nv "p1")
                        , nput ndScopeCacheBase (nplus (nv "eoff") 4) (nv "p2")
                        , nput ndScopeCacheBase (nplus (nv "eoff") 5) (nv "p3")
                        , nset ndScopeCacheNext (nand (ninc (nv "ev")) (nc 15)) ])
                      (nc 0) ]) ])
          (nc 0) ]
  let largeContext :=
    nseq
      [ freshScope
      , nset ndScopeMask (nc 0)
      , neach "declParams" params (nseq
          [ nbind "id" (nname (nv "element"))
          , nrequire (nnot (neqv (nget ndAllowed id) (nread ndScopeId)))
          , nput ndAllowed id (nread ndScopeId)
          , nset ndScopeMask (nor (nread ndScopeMask)
              (nand (nget OFF_U_PARAM_BIT id) (nc UPARAM_VALID_MASK))) ]) ]
  nfunction "tlean_nd_context" ["obj"]
    (nseq
      [ nbind "params" (nfield (nv "obj") "levelParams")
      , nrequire (nand (ntag params 4) (nlt (nval params) (nc ndTokenBound)))
      , nbranch nok
          (nseq
            [ nbind "cnt" (nval params)
            , nbranch (nnot cnt)
                (nseq [nset ndScopeEmpty (nc 1), nset ndScopeMask (nc 0)])
                (nseq
                  [ nset ndScopeEmpty (nc 0)
                  , nbranch (nlt cnt (nc 5)) smallContext largeContext ]) ])
          (nc 0) ])

private def ndVisit (table mask : Nat) (term fuel body : NX) : NX :=
  let slot := nand term (nc mask)
  let key := nadd (nmul (nread ndScopeId) (nc 4294967296)) term
  nbranch (nor (nnot nok) (neqv (nget table slot) key)) (nc 0)
    (nbranch fuel (nseq [body,nbranch nok (nput table slot key) (nc 0)]) nfail)

private def ndScopeLevelSlow : MLIRFunc :=
  let u := nv "u"
  let tag := nv "tag"
  let a := nv "a"
  let slot := nv "slot"
  let key := nv "key"
  let scopeHi := nsub key u
  let down := fun (child : NX) =>
    nlet1 child (fun ch =>
      nbranch (nnot (nand (nget OFF_U_DEF ch) (nc 2))) (nc 0)
        (nlet1 (nget ndVisitedLevel (nand ch (nc 524287))) (fun cv =>
          nbranch (neqv cv ch) (nc 0)
            (nbranch (nand (nlt (nc 0) ch) (neqv cv (nadd scopeHi ch))) (nc 1)
              (ncall "tlean_nd_scope_level" [ch, nminus (nv "fuel") 1])))))
  nfunction "tlean_nd_scope_level_slow" ["u","fuel","slot","key"]
    (nseq
      [ nbind "tag" (nget OFF_U_TAG u)
      , nbind "hp"
          (nbranch (nis tag 4)
            (nseq [nrequire (neqv (nget ndAllowed (nget OFF_U_A u)) (nread ndScopeId)), nc 1])
            (nbranch (nis tag 1)
              (down (nget OFF_U_A u))
              (nbranch (nrange tag 2 4)
                (nseq [nbind "a" (down (nget OFF_U_A u)), nor a (down (nget OFF_U_B u))])
                (nc 0))))
      , nbranch nok (nput ndVisitedLevel slot (nbranch (nv "hp") key u)) (nc 0)
      , nv "hp" ])

private def ndScopeLevel : MLIRFunc :=
  let u := nv "u"
  let slot := nv "slot"
  let cur := nv "cur"
  let key := nv "key"
  nfunction "tlean_nd_scope_level" ["u","fuel"]
    (nbranch (nor (nnot u) (nnot nok)) (nc 0)
      (nbranch (nnot (nand (nget OFF_U_DEF u) (nc 2))) (nc 0)
        (nseq
          [ nbind "slot" (nand u (nc 524287))
          , nbind "cur" (nget ndVisitedLevel slot)
          , nbranch (neqv cur u) (nc 0)
              (nseq
                [ nbind "key" (nadd (nshl (nread ndScopeId) (nc 32)) u)
                , nbranch (neqv cur key) (nc 1)
                    (nbranch (nv "fuel")
                      (ncall "tlean_nd_scope_level_slow" [u, nv "fuel", slot, key])
                      nfail) ]) ])))

private def ndScopeExprSlow : MLIRFunc :=
  let e := nv "e"
  let tag := nv "tag"
  let slot := nv "slot"
  let key := nv "key"
  let cell := nv "cell"
  let scopeHi := nsub key e
  let down := fun (child : NX) =>
    nlet1 child (fun ch =>
      nlet1 (ngetExprWord 0 ch) (fun cw =>
        nbranch (nnot (nand cw (nc E_HAS_UPARAM_FLAG))) (nc 0)
          (nlet1 (nbranch (nlt ch (nc E_COMMIT_CAP)) (nget OFF_E_UMASK ch) (nc 0)) (fun cm =>
            nbranch (nall [nlt (nc 0) cm, nlt cm (nc UPARAM_OVERFLOW_BIT),
                neqv (nand cm (nread ndScopeMask)) cm]) (nc 1)
              (nlet1 (nand ch (nc 2097151)) (fun cslot =>
                nlet1 (nadd scopeHi ch) (fun ckey =>
                  nbranch (nand (nlt (nc 0) ch) (neqv (nget ndVisited cslot) ckey)) (nc 1)
                    (nbranch (nlt (nc 1) (nv "fuel"))
                      (ncall "tlean_nd_scope_slow"
                        [ch, nminus (nv "fuel") 1, cslot, ckey, nand cw (nc E_TAG_MASK)])
                      nfail))))))))
  let level := fun (u : NX) =>
    nlet1 u (fun lu =>
      nbranch (nnot (nand (nget OFF_U_DEF lu) (nc 2))) (nc 0)
        (nlet1 (nget ndVisitedLevel (nand lu (nc 524287))) (fun cv =>
          nbranch (neqv cv lu) (nc 0)
            (nbranch (nand (nlt (nc 0) lu) (neqv cv (nadd scopeHi lu))) (nc 1)
              (ncall "tlean_nd_scope_level" [lu, nc 256])))))
  let us :=
    nseq
      [ nbind "b0" (nget OFF_E_B e)
      , nbranch (nv "b0")
          (nloop "levels" ["active","cell","acc"] [nv "b0",nv "b0",nc 0]
            [ nseq
                [ nbind "lhp" (level (nget OFF_P_VAL cell))
                , nbind "rest" (nget OFF_P_NEXT cell)
                , nbranch nok (nv "rest") (nc 0) ]
            , nv "rest"
            , nor (nv "acc") (nv "lhp") ] 2)
          (nc 0) ]
  nfunction "tlean_nd_scope_slow" ["e","fuel","slot","key","tag"]
    (nseq
      [ nbind "hp"
          (nbranch (nrange tag 3 6)
            (nseq [nbind "h1" (down (nget OFF_E_A e)), nor (nv "h1") (down (nget OFF_E_B e))])
            (nbranch (nis tag 2) us
              (nbranch (nis tag 1) (level (nget OFF_E_A e))
                (nbranch (nis tag 6)
                  (nseq [nbind "h1" (down (nget OFF_E_A e)),
                         nbind "h2" (down (nget OFF_E_B e)),
                         nor (nor (nv "h1") (nv "h2")) (down (nget OFF_E_C e))])
                  (nbranch (nis tag 9) (down (nget OFF_E_C e)) (nc 0))))))
      , nbranch nok (nput ndVisited slot (nbranch (nv "hp") key e)) (nc 0)
      , nv "hp" ])

private def ndScopeExpr : MLIRFunc :=
  let e := nv "e"
  let slot := nv "slot"
  let cur := nv "cur"
  let key := nv "key"
  nfunction "tlean_nd_scope" ["e","fuel"]
    (nbranch (nor (nnot e) (nnot nok)) (nc 0)
      (nlet1 (ngetExprWord 0 e) (fun w0 =>
        nbranch (nnot (nand w0 (nc E_HAS_UPARAM_FLAG))) (nc 0)
          (nbranch (nread ndScopeEmpty) nfail
            (nlet1 (nbranch (nlt e (nc E_COMMIT_CAP)) (nget OFF_E_UMASK e) (nc 0)) (fun em =>
              nbranch (nall [nlt (nc 0) em, nlt em (nc UPARAM_OVERFLOW_BIT),
                  neqv (nand em (nread ndScopeMask)) em])
                (nc 1)
                (nseq
                  [ nbind "slot" (nand e (nc 2097151))
                  , nbind "cur" (nget ndVisited slot)
                  , nbind "key" (nadd (nshl (nread ndScopeId) (nc 32)) e)
                  , nbranch (neqv cur key) (nc 1)
                      (nbranch (nv "fuel")
                        (ncall "tlean_nd_scope_slow" [e, nv "fuel", slot, key, nand w0 (nc E_TAG_MASK)])
                        nfail) ])))))))

private def ncontext (obj : NX) : NX := ncall "tlean_nd_context" [obj]
private def nscoped (slot : NX) : NX := ncall "tlean_nd_scope" [ndMapExpr slot,nc streamScopeDepth]

private def ndSpine : MLIRFunc :=
  let e := nv "e"
  let seen := nv "seen"
  let more := nv "more"
  nfunction "tlean_nd_spine" ["slot","want"]
    (nloop "binders" ["active","e","seen"] [nc 1,ndMapExpr (nv "slot"),nc 0]
      [ nseq [nbind "more" (neqv (nget OFF_E_TAG e) (nv "want")), more]
      , nbranch more (nget OFF_E_B e) (nc 0), nadd seen more ] 2)

private def nspine (slot : NX) (kind : Nat) : NX := ncall "tlean_nd_spine" [slot,nc kind]

/-- Relocated after `OFF_CANON_SORT + CANON_SORT_CAP` (`77,300,068`) and strictly
    before `OFF_CTX_TY` (`77,587,712`), eliminating the prior overlap with
    `OFF_C_NAT_BUILTIN` (`74,100,000 .. 76,197,152`). -/
def ndExactGen : Nat := 77310000
def ndExactLeft : Nat := ndExactGen + ndExactCapacity
def ndExactRight : Nat := ndExactLeft + ndExactCapacity
def ndExactBudget : Nat := ndExactRight + ndExactCapacity

/-- Bump type/substitution/binder epochs in O(1) without rewinding the
    committed arena. Invoked on global builtin, quotient, or mutual-group
    registration so cached reductions cannot survive semantic rule updates. -/
private def ndBumpEpochs : MLIRFunc :=
  let gen := nread K_SU_GEN
  let high := nread K_BINDER_NEXT
  let limit := nc typeMemoBase
  let fresh := nbranch (nlt high limit) (ninc high) limit
  let nextHigh := nbranch (nlt (nv "fresh") limit) (ninc (nv "fresh")) limit
  let advance := nseq
    [ nbind "fresh" fresh
    , nset K_TYPE_EPOCH (nv "fresh")
    , nset K_BINDER_NEXT nextHigh
    , nset K_CTX_EPOCH nextHigh
    , nset K_SU_GEN (ninc gen)
    , nset K_CLO_OVERFLOW (nc 1) ]
  nfunction "tlean_nd_bump_epochs" []
    (nbranch (nall [nlt gen limit, nlt (ninc high) limit, nnot (nread K_ERR)]) advance (nc 0))

/-- Split Committed/Scratch arena release: committed expressions live
    monotonically in `[1 .. E_COMMIT_CAP)` and are never rewound. Scratch
    expressions `[E_SCRATCH_BASE .. E_CAP)` and FVars persist across normal
    declarations until either the scratch watermark (`ND_SCRATCH_HIGH_WATERMARK`)
    or the FVar watermark (`ND_FVAR_HIGH_WATERMARK`) is reached, keeping all 7
    kernel caches warm across thousands of declarations. -/
private def ndReleaseScratch : MLIRFunc :=
  let mark := nv "mark"
  let name := nv "name"
  let stop := nread K_ENEXT
  let fvn := nread K_FVAR_NEXT
  let gen := nread K_SU_GEN
  let ty := nget OFF_C_TY name
  let val := nget OFF_C_VAL name
  let high := nread K_BINDER_NEXT
  let limit := nc typeMemoBase
  let fresh := nbranch (nlt high limit) (ninc high) limit
  let nextHigh := nbranch (nlt (nv "fresh") limit) (ninc (nv "fresh")) limit
  let advance := nseq
    [ nbind "fresh" fresh
    , nset K_TYPE_EPOCH (nv "fresh")
    , nset K_BINDER_NEXT nextHigh
    , nset K_CTX_EPOCH nextHigh
    , nset K_SU_GEN (ninc gen)
    , nset K_FVAR_NEXT (nc 1)
    , nset K_FVAR_DEPTH (nc 0)
    , nset K_ENEXT mark
    , nset K_CLO_OVERFLOW (nc 1) ]
  let overScratch := nnot (nlt stop (nplus mark ND_SCRATCH_HIGH_WATERMARK))
  let overFVar := nnot (nlt fvn (nc ND_FVAR_HIGH_WATERMARK))
  let declRootsOk := nbranch (nrange name 1 C_CAP)
    (nall [nlt (nc 0) ty, nlt ty mark, nlt val mark, nlt (nget OFF_CHECKED_THEOREM name) mark])
    (nc 1)
  let eligible := nall [declRootsOk, nnot (nread K_CTX_LEN), nnot (nread K_FVAR_DEPTH),
    nlt gen limit, nlt (ninc high) limit, nnot (nread K_ERR)]
  nfunction "tlean_nd_release" ["name","mark"]
    (nbranch (nand (nlt (nc 0) mark) (nor overScratch overFVar))
      (nbranch eligible advance (nc 0)) (nc 0))

private def ndTraceRejectDecl : MLIRFunc :=
  let r := Reg.named
  { name := "tlean_trace_reject_decl"
    params :=
      [ (r "st", .ptr), (r "nameId", .i64), (r "declIdx", .i64), (r "mode", .i64)
      , (r "ok", .i64), (r "kerr", .i64), (r "propOk", .i64)
      ]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (r "c0") 0
          , .constI64 (r "c1") 1
          , .constI64 (r "c96") 96
          , .constI64 (r "nl") 10
          , .constI64 (r "cLineOff") (ndLineWord * 8)
          , .gepI8 (r "linePtr") (r "st") (r "cLineOff")
          , .addrOf (r "s0") "str_tr_decl"
          , .callI64 (r "p0") "tlean_trace_put_str" [r "st", r "c0", r "s0"]
          , .callI64 (r "p1") "tlean_trace_put_u64" [r "st", r "p0", r "declIdx"]
          , .addrOf (r "s1") "str_tr_nameid"
          , .callI64 (r "p2") "tlean_trace_put_str" [r "st", r "p1", r "s1"]
          , .callI64 (r "p3") "tlean_trace_put_u64" [r "st", r "p2", r "nameId"]
          , .addrOf (r "s2") "str_tr_mode"
          , .callI64 (r "p4") "tlean_trace_put_str" [r "st", r "p3", r "s2"]
          , .callI64 (r "p5") "tlean_trace_put_u64" [r "st", r "p4", r "mode"]
          , .addrOf (r "s3") "str_tr_ok"
          , .callI64 (r "p6") "tlean_trace_put_str" [r "st", r "p5", r "s3"]
          , .callI64 (r "p7") "tlean_trace_put_u64" [r "st", r "p6", r "ok"]
          , .addrOf (r "s4") "str_tr_kerr"
          , .callI64 (r "p8") "tlean_trace_put_str" [r "st", r "p7", r "s4"]
          , .callI64 (r "p9") "tlean_trace_put_u64" [r "st", r "p8", r "kerr"]
          , .addrOf (r "s5") "str_tr_prop"
          , .callI64 (r "p10") "tlean_trace_put_str" [r "st", r "p9", r "s5"]
          , .callI64 (r "p11") "tlean_trace_put_u64" [r "st", r "p10", r "propOk"]
          , .callI64 (r "p13") "tlean_trace_put_byte" [r "st", r "p11", r "nl"]
          , .callI64 (r "rc") "tlean_trace_flush" [r "st", r "p13"]
          ]
      ]
    retVal := r "c0" }

private def ndReadDecl : MLIRFunc :=
  let x := nv "x"
  let name := nv "name"
  let mode := nv "mode"
  let hints := nv "hints"
  let defOk := nseq
    [ nbind "hints" (nfield x "hints")
    , nall [nshape x 3 7, nwordIs (nfield x "safety") "safe",
        nany [nwordIs hints "opaque", nwordIs hints "abbrev",
          nand (nshape hints 3 1) (ntag (nfield hints "regular") 1)]] ]
  let thmOk := nshape x 3 5
  let opaqueOk := nand (nshape x 3 6) (ntag (nfield x "isUnsafe") 5)
  let checkProp := nseq
    [ nbind "cloSortU" (nread K_CLO_TYPE_SORT_U)
    , nbind "propOk"
        (nbranch (nlt (nv "cloSortU") (nc U_CAP))
          (nand
            (nor (nnot (nv "cloSortU"))
              (ncall "tlean_k_u_is_zero" [nv "cloSortU", nc 256]))
            (nnot (nread K_ERR)))
          (nseq
            [ nbind "typeId" (nget OFF_C_TY name)
            , nbind "sort" (ncall "tlean_k_infer_type" [nv "typeId", nc streamTermDepth])
            , nbind "wh" (nbranch (nis (nget OFF_E_TAG (nv "sort")) 1) (nv "sort")
                (ncall "tlean_k_whnf" [nv "sort", nc 256]))
            , nall [nis (nget OFF_E_TAG (nv "wh")) 1,
                nor (nnot (nget OFF_E_A (nv "wh")))
                  (ncall "tlean_k_u_is_zero" [nget OFF_E_A (nv "wh"), nc 256]),
                nnot (nread K_ERR)] ]))
    , nset ndTraceProp (nv "propOk")
    , nrequire (nv "propOk") ]
  nfunction "tlean_nd_decl" ["x","mode"]
    (nseq
      [ nbind "name" (ndecl x)
      , nrequire (nnot (neqv name (nread ndHole)))
      , nrequire (nbranch (nis mode 0) defOk (nbranch (nis mode 1) thmOk opaqueOk))
      , nrequire (ncall "tlean_nd_decl_group" [nfield x "all",name,x,mode])
      , ncontext x, nscoped (nty x), nscoped (nexpr (nfield x "value"))
      , nbegin [name,nty x,nexpr (nfield x "value")], nparams x
      , nbind "e1k" (ndMapExpr (nget OFF_EXP_TOK (nc 1)))
      , nbind "e2k" (ndMapExpr (nget OFF_EXP_TOK (nc 2)))
      , nbind "canPar"
          (nall [nok, nnot (nread K_TRACE_REJECT), nlt (nc 1) (nread ndParNThreads),
            nnot (nget OFF_C_DEF name), nnot (nget OFF_C_HEIGHT name),
            nlt (nc 0) (nv "e1k"), nlt (nv "e1k") (nc E_COMMIT_CAP),
            nlt (nc 0) (nv "e2k"), nlt (nv "e2k") (nc E_COMMIT_CAP)])
      , nbranch (nv "canPar")
          (nseq
            [ nbind "ntok" (nread ndTokens)
            , nbind "dpool"
                (nloop "paru" ["go","di","dp"] [nlt (nc 3) (nv "ntok"), nv "ntok", nc 0]
                  [ nseq
                      [ nbind "di1" (nminus (nv "di") 1)
                      , nbind "ndp" (ncall "tlean_k_level_cons" [nget OFF_EXP_TOK (nv "di1"), nv "dp"])
                      , nlt (nc 3) (nv "di1") ]
                  , nv "di1", nv "ndp" ] 2)
            , nbranch (nnot (nread K_ERR))
                (nseq
                  [ nput OFF_C_DEF name (nc 2)
                  , nput OFF_C_TY name (nv "e1k")
                  , nput OFF_C_VAL name (nbranch (nis mode 0) (nv "e2k") (nc 0))
                  , nbranch (nand (nis mode 1) (nnot (nread ndModern)))
                      (nput OFF_CHECKED_THEOREM name (nv "e2k")) (nc 0)
                  , nput OFF_C_UPARAMS name (nv "dpool")
                  , nput OFF_C_NPARAMS name (nminus (nv "ntok") 3)
                  , nbranch (nis mode 0)
                      (nseq
                        [ nbind "hNodeP" (nfield x "hints")
                        , nbind "cHeightP"
                            (nbranch (nwordIs (nv "hNodeP") "opaque") (nc 1)
                              (nbranch (nwordIs (nv "hNodeP") "abbrev") (nc HINT_ABBREV_HEIGHT)
                                (nseq
                                  [ nbind "regHP" (nadd (nval (nfield (nv "hNodeP") "regular")) (nc 2))
                                  , nbranch (nlt (nv "regHP") (nc HINT_ABBREV_HEIGHT)) (nv "regHP") (nc (HINT_ABBREV_HEIGHT - 1)) ])))
                        , nput OFF_C_HEIGHT name (nv "cHeightP")
                        , ncall "tlean_nd_register_op" [name] ])
                      (nc 0)
                  , nbranch (nis mode 1)
                      (ncall "tlean_par_enqueue_thm" [name, nv "e1k", nv "e2k"])
                      (ncall "tlean_par_enqueue" [name, nv "e1k", nv "e2k", mode])
                  , nbranch nok nrecord (nc 0) ])
                nfail ])
          (nseq
            [ ncall "tlean_par_flush" []
            , nbranch (nget OFF_C_HEIGHT name) (ncall "tlean_par_flush_thms" []) (nc 0)
            , nbind "priorLetProof" (nread K_LET_PROOF)
            , nset K_LET_PROOF (nis mode 1)
            , nset ndTraceProp (nc 2)
            , ncommit 4262 0
            , nbind "commitOk" nok
            , nset K_LET_PROOF (nv "priorLetProof")
            , nbranch (nand nok (nis mode 0))
                (nseq
                  [ nbind "hNode" (nfield x "hints")
                  , nbind "cHeight"
                      (nbranch (nwordIs (nv "hNode") "opaque") (nc 1)
                        (nbranch (nwordIs (nv "hNode") "abbrev") (nc HINT_ABBREV_HEIGHT)
                          (nseq
                            [ nbind "regH" (nadd (nval (nfield (nv "hNode") "regular")) (nc 2))
                            , nbranch (nlt (nv "regH") (nc HINT_ABBREV_HEIGHT)) (nv "regH") (nc (HINT_ABBREV_HEIGHT - 1)) ])))
                  , nput OFF_C_HEIGHT name (nv "cHeight")
                  , ncall "tlean_nd_register_op" [name] ])
                (nput OFF_C_HEIGHT name (nc 0))
            , nbranch (nand nok (nis mode 1)) checkProp (nc 0)
            , nbranch (nall [nread K_TRACE_REJECT, nany [nnot nok, nlt (nc 0) (nread K_ERR)]])
                (ncall "tlean_trace_reject_decl"
                  [name, nread ndCommitted, mode, nv "commitOk",
                   nadd (nmul (nread K_ERR) (nc 100)) (nread K_ERR_SRC), nread ndTraceProp])
                (nc 0)
            , nbranch (nand nok (nlt (nc 0) mode))
                (nseq [nput OFF_CHECKED_THEOREM name
                    (nbranch (nand (nis mode 1) (nnot (nread ndModern))) (nget OFF_C_VAL name) (nc 0)),
                  nput OFF_C_VAL name (nc 0)]) (nc 0)
            , nbranch nok (nseq [ncall "tlean_nd_release" [name, nc E_SCRATCH_BASE],nrecord]) (nc 0)
            , ncall "tlean_par_clean_undecl" [] ]) ])

private def ndReadCtor : MLIRFunc :=
  let x := nv "x"
  let t := nv "ind"
  let i := nv "ctorIndex"
  let params := nv "params"
  let arg := nv "element"
  nfunction "tlean_nd_ctor" ["x","ind","ctorIndex","list"]
    (nseq
      [ nbind "params" (nfield x "levelParams")
      , nbind "cname" (ndecl x)
      , nrequire (nnot (neqv (nv "cname") (nread ndHole)))
      , nrequire (nall [nshape x 3 8, ntag (nfield x "isUnsafe") 5,
          neqv (ncount x "cidx") i, neqv (nname (nfield x "induct")) (ndecl t),
          neqv (ncount x "numParams") (ncount t "numParams"),
          neqv (nname (ninc (nadd (nv "list") i))) (nv "cname"),
          ntag params 4, neqv (nval params) (nval (nfield t "levelParams"))])
      , nbind "fields" (ncount x "numFields")
      , nrequire (neqv (nspine (nty x) 5) (nadd (ncount t "numParams") (nv "fields")))
      , nput ndCtorFields (nv "cname") (nv "fields"), nscoped (nty x)
      , nrequire (nnot (nget OFF_C_DEF (nv "cname")))
      , nbranch nok (nseq [nput OFF_CTOR_OWNER (nv "cname") (ndecl t),
          nput OFF_CTOR_INDEX (nv "cname") i]) (nc 0)
      , neach "paramsLoop" params
          (nrequire (neqv (nname arg) (nname (ninc (nadd (nfield t "levelParams") (nv "index"))))))
      , npush (nv "cname"), npush (nty x) ])

/-- Only a string component following its owner denotes the primary
    recursor. Check the decoded component, not its interned number. -/
private def ndPrimaryRec : MLIRFunc :=
  let key := nv "key"
  let child := nv "child"
  nfunction "tlean_nd_primary_rec" ["owner","recId"]
    (nseq [nbind "key" (nget ndNameKey (nget ndSourceBase (nv "recId"))),
      nbind "child" (nrem key (nc ndParentStride)),
      nbranch (nand (neqv (ndiv key (nc ndParentStride))
          (nget ndSourceBase (nv "owner")))
          (nlt child (nread ndTextUsed)))
        (nnot (nmatch (nline (ndStoredByte child)) (nword "rec"))) (nc 0)])

private def ndReadRec : MLIRFunc :=
  let x := nv "x"
  let t := nv "ind"
  let rules := nv "rules"
  let r := nv "element"
  let i := nv "index"
  let noRules := nand (nread ndModern) (ntag (nfield t "hasLargeElim") 5)
  let expected := nbranch noRules (nc 0) (nval (nv "list"))
  let shared := nadd (ncount x "numParams") (nadd (ncount x "numMotives") (ncount x "numMinors"))
  let one := nseq
    [ nrequire (nshape r 3 3)
    , nbind "ctor" (nname (nfield r "ctor"))
    , nrequire (neqv (nv "ctor") (nname (ninc (nadd (nv "list") i))))
    , nbind "nf" (ncount r "nfields"), nbind "rhs" (nexpr (nfield r "rhs"))
    , nrequire (neqv (nv "nf") (nget ndCtorFields (nv "ctor")))
    , nrequire (neqv (nspine (nv "rhs") 4) (nadd shared (nv "nf")))
    , nscoped (nv "rhs")
    , nbranch nok (ncall "tlean_nd_single_equation" [x,ndecl t,r,i]) (nc 0)
    , npush (nv "ctor"), npush (nv "nf"), npush (nv "rhs") ]
  let checkRule := nseq
    [ nbind "expr" (ndMapExpr (nexpr (nfield r "rhs")))
    , nbind "inferred" (ncall "tlean_k_infer_type" [nv "expr", nc streamTermDepth])
    , nrequire (nand (nlt (nc 0) (nv "inferred")) (nnot (nread K_ERR))) ]
  nfunction "tlean_nd_rec" ["x","ind","list"]
    (nseq
      [ nbind "rules" (nfield x "rules")
      , nrequire (ncall "tlean_nd_primary_rec" [ndecl t,ndecl x])
      , nrequire (nnot (neqv (ndecl x) (nread ndHole)))
      , nrequire (nall [nshape x 3 11, ntag (nfield x "isUnsafe") 5, nbool (nfield x "k"),
          nsingle (nfield x "all") (ndecl t), ntag rules 4,
          neqv (nval rules) expected, nis (ncount x "numMotives") 1,
          neqv (ncount x "numMinors") (nval (nv "list")), neqv (ncount x "numParams") (ncount t "numParams"),
          neqv (ncount x "numIndices") (ncount t "numIndices")])
      , ncontext x, nscoped (nty x)
      , nrequire (neqv (nspine (nty x) 5) (ninc (nadd shared (ncount x "numIndices"))))
      , nbranch nok (ncall "tlean_nd_features" [t,nv "list",x]) (nc 0)
      , nbegin [ndecl x,nty x,ncount x "numParams",ncount x "numIndices",
          ncount x "numMotives",ncount x "numMinors",nval rules]
      , neach "ruleLoop" rules one, nparams x, ncommit 18595 0
      , neach "checkRules" rules checkRule ])

private def ndReadInd : MLIRFunc :=
  let block := nv "block"
  let t := nv "ind"
  let cs := nv "ctors"
  let names := nv "ids"
  let rs := nv "recs"
  let modern := nall
    [ nshape t 3 (ndInductiveFields true), nbool (nfield t "hasEta")
    , nbool (nfield t "hasLargeElim"), nbool (nfield t "hasProjections")
    , nbool (nfield t "isImpredicative"), nbool (nfield t "isK")
    , neqv (nget ndKind (nfield t "isK")) (nget ndKind (nfield (ninc rs) "k")) ]
  let older := nand (nshape t 3 (ndInductiveFields false)) (nbool (nfield t "isReflexive"))
  let checked := nseq
    [ nset K_COMMITTED_MARK (nc 0)
    , nbind "ind" (ninc (nv "types")), nbind "ids" (nfield t "ctors")
    , nrequire (nnot (neqv (ndecl t) (nread ndHole)))
    , nrequire (nall [nbranch (nread ndModern) modern older,
        ntag (nfield t "isUnsafe") 5, nbool (nfield t "isRec"),
        nis (ncount t "numNested") 0, nsingle (nfield t "all") (ndecl t),
        ntag (nfield t "levelParams") 4, ntag names 4, neqv (nval cs) (nval names)])
    , ncontext t, nscoped (nty t)
    , nbind "arity" (nadd (ncount t "numParams") (ncount t "numIndices"))
    , nrequire (nnot (nlt (nv "arity") (nspine (nty t) 5)))
    , nbegin [ncount t "numParams",ndecl t,nty t,nval cs]
    , neach "ctorLoop" cs (ncall "tlean_nd_ctor" [nv "element",t,nv "index",names])
    , nparams t, ncommit 9668 0
    , nbranch nok (nseq
        [ nbind "terminal" (ncall "tlean_nd_group_tail" [nget OFF_C_TY (ndecl t),nc 5,nv "arity"])
        , nrequire (nis (nget OFF_E_TAG (nv "terminal")) 1) ]) (nc 0)
    , nbranch nok (ncall "tlean_nd_rec" [ninc rs,t,names]) (nc 0)
    , nbranch nok (ncall "tlean_nd_structure" [t,names,ninc rs]) (nc 0)
    , nbranch (nand nok (nor (neqv (ndecl t) (nread ndListName)) (neqv (ndecl t) (nread ndArrayName))))
        (ncall "tlean_nd_positive_container" [t,names]) (nc 0)
    , nbranch nok (ncall "tlean_nd_certify_unary" [nv "types"]) (nc 0)
    , nbranch nok (ncall "tlean_nd_certify_product" [t,names]) (nc 0)
    , nbranch nok (ncall "tlean_nd_certify_choice" [t,names]) (nc 0)
    , nbranch nok (ncall "tlean_nd_certify_tree" [t,names]) (nc 0)
    , nbranch nok (ncall "tlean_nd_certify_map" [t,names]) (nc 0)
    , nbranch nok (ncall "tlean_nd_certify_list_wrapper" [t,names]) (nc 0)
    , nbranch nok (ncall "tlean_nd_certify_uniform" [t,names]) (nc 0)
    , nbranch nok (ncall "tlean_nd_certify_data" [nv "types"]) (nc 0)
    , nbranch (nand nok (nread ndModern)) (ncall "tlean_nd_certify_witness" [t,names]) (nc 0)
    , nbranch (nand nok (neqv (ndecl t) (nread ndNonempty)))
        (ncall "tlean_nd_logical" [t,names,nc 1]) (nc 0)
    , nbranch (nand nok (neqv (ndecl t) (nread ndIff)))
        (ncall "tlean_nd_logical" [t,names,nc 0]) (nc 0)
    , nbranch (nand nok (neqv (ndecl t) (nread ndNatName)))
        (ncall "tlean_nd_nat" [t,names]) (nc 0)
    , nbranch (nand nok (neqv (ndecl t) (nread ndBoolName)))
        (ncall "tlean_nd_bool" [t,names]) (nc 0)
    , nbranch (nand nok (neqv (ndecl t) (nread ndEqName)))
        (ncall "tlean_nd_eq" [t,names,ninc rs]) (nc 0)
    , nset K_COMMITTED_MARK (nc E_SCRATCH_BASE)
    , nbranch nok (nseq [ncall "tlean_nd_release" [nc 0, nc E_SCRATCH_BASE], nrecord]) (nc 0) ]
  nfunction "tlean_nd_ind" ["block"]
    (nseq [ncall "tlean_par_flush" [],
      nbind "types" (nfield block "types"), nbind "ctors" (nfield block "ctors"),
      nbind "recs" (nfield block "recs"),
      nbranch (nand nok (nshape block 3 3))
        (nbranch (nall [nshape (nv "types") 4 1,ntag cs 4,nshape rs 4 1])
          checked (ncall "tlean_nd_group" [nv "types",cs,rs])) nfail,
      ncall "tlean_par_clean_undecl" [],
      nbranch (nall [nread K_TRACE_REJECT, nany [nnot nok, nlt (nc 0) (nread K_ERR)]])
        (ncall "tlean_trace_reject_decl"
          [nc 0, nread ndCommitted, nc 20, nok, nread K_ERR, nc 2])
        (nc 0),
      nok])

private def ndRecord : MLIRFunc :=
  let root := nc 1
  let decls := ncase root
    [ ("axiom",ncall "tlean_nd_primitive" [nfield root "axiom",nc 0])
    , ("quot",ncall "tlean_nd_primitive" [nfield root "quot",nc 1])
    , ("def",ncall "tlean_nd_decl" [nfield root "def",nc 0])
    , ("thm",ncall "tlean_nd_decl" [nfield root "thm",nc 1])
    , ("opaque",ncall "tlean_nd_decl" [nfield root "opaque",nc 2])
    , ("inductive",ncall "tlean_nd_ind" [nfield root "inductive"]) ]
  let terms := ncase root
    [ ("in", ncall "tlean_nd_name" [root])
    , ("il", ncall "tlean_nd_level" [root])
    , ("ie", ncall "tlean_nd_expr" [root]) ]
  nfunction "tlean_nd_record" []
    (nbranch (nread ndHeader)
       (nbranch (nshape root 3 1) decls (nbranch (nshape root 3 2) terms nfail))
       (nbranch (nshape root 3 1) (ncall "tlean_nd_metadata" [nfield root "meta"]) nfail))

/-- Only the exact, unescaped spelling takes the compact path. A miss
    leaves the expression table and declaration environment unchanged.
    All spellings are short ASCII sequences. The length comparison at
    the end rejects both truncation and an unconsumed suffix. -/
private def nfragment (bytes : List Nat) : NX :=
  let step := fun (acc : Nat × NX) (b : Nat) =>
    (acc.1 + 1, nand acc.2 (nis (nchar (nplus ncur acc.1)) b))
  let part := bytes.foldl step (0,nc 1)
  fun i =>
    let ok := part.2 i
    let moved := nmove (nplus ncur part.1) ok.2.2
    (ok.1 ++ moved.1, ok.2.1, moved.2.2)

/-- No compact field is allowed to reach ndCompactLimit. A zero consumes
    only itself. A second digit then fails the next punctuation test. -/
private def ndFastNumber : MLIRFunc :=
  let v := nv "value"
  let p := nv "position"
  let digit := nv "digit"
  let start := nv "first"
  let step := nseq
    [ nbind "digit" (nminus (nchar p) 48)
    , nbind "take" (nand (nlt digit (nc 10)) (nlt v (nc ndCompactLimit)))
    , nbranch (nv "take") (nc 1) (nseq [nmove p,nc 0]) ]
  let more := nloop "number" ["active","position","value"]
    [nc 1,ninc ncur,start]
    [step,ninc p,nbranch (nv "take") (nadd (nmul v (nc 10)) digit) v] 2
  nfunction "tlean_nd_fast_number" []
    (nseq [nbind "first" (nminus nbyte 48),
      nbranch (nlt start (nc 10))
        (nbranch start more (nseq [nmove (ninc ncur),nc 0])) (nc ndCompactLimit)])

private def nindex : NX := ncall "tlean_nd_fast_number" []

/-- Only statically sized rows (two to five tokens) reach this emitter.
    Use the same token positions and commit as the general JSON reader. -/
private def nshortRow (tag : NX) (i : NX) (tail : List NX) : NX :=
  let step := fun (acc : Nat × List NX) (v : NX) =>
    (acc.1 + 1,acc.2 ++ [nput OFF_EXP_TOK (nc acc.1) v])
  let row := (ninc i :: tail).foldl step (0,[])
  nseq (row.2 ++ [nset ndTokens (nc row.1),
    ncall "tlean_nd_commit" [tag,nc 1,nc 0],nset ndExprs (ninc i),nc 1])

private def nvalidIndex (i : NX) : NX :=
  nand (neqv (nread ndExprs) i) (nlt i (nc ndExprBound))

/-- {"app":{"arg":a,"fn":f},"ie":i} -/
private def ndFastApp : MLIRFunc :=
  let i := nv "i"
  let a := nv "arg"
  let f := nv "fn"
  nfunction "tlean_nd_fast_app" ["length"]
    (nseq
      [ nbind "open" (nfragment [123,34,97,112,112,34,58,123,34,97,114,103,34,58]),nbind "arg" nindex
      , nbind "key" (nfragment [44,34,102,110,34,58]),nbind "fn" nindex
      , nbind "last" (nfragment [125,44,34,105,101,34,58]),nbind "i" nindex
      , nbind "end" (nfragment [125])
      , nbranch (nall [nv "open",nv "key",nv "last",nv "end",neqv ncur (nv "length"),
          nvalidIndex i,nlt a i,nlt f i])
          (nshortRow (nc 161) i [ninc f,ninc a]) (nc 0) ])

/-- {"const":{"name":n,"us":[u0,...]},"ie":i} -/
private def ndFastConst : MLIRFunc :=
  let i := nv "i"
  let name := nv "name"
  let tok := nv "tok"
  let u := nv "u"
  let nextLevel := nseq
    [ nbind "needComma" (nlt (nc 2) tok)
    , nbind "commaOk" (nbranch (nv "needComma")
        (nbranch (nis nbyte 44) (nseq [nmove (ninc ncur), nc 1]) (nc 0)) (nc 1))
    , nbind "u" nindex
    , nbind "levelOk" (nall [nv "commaOk", nlt u (nread ndLevels), nlt tok (nc ndTokenBound)])
    , nbranch (nv "levelOk") (nput OFF_EXP_TOK tok u) (nc 0)
    , nbind "more" (nand (nv "levelOk") (nis nbyte 44))
    , nv "more" ]
  nfunction "tlean_nd_fast_const" ["length"]
    (nseq
      [ nbind "open" (nfragment [123,34,99,111,110,115,116,34,58,123,34,110,97,109,101,34,58]),nbind "name" nindex
      , nbind "usOpen" (nfragment [44,34,117,115,34,58,91])
      , nbind "hasUs" (nand (nv "open") (nand (nv "usOpen") (nnot (nis nbyte 93))))
      , nbind "tokEnd" (nloop "levels" ["go","tok"] [nv "hasUs", nc 2]
          [nextLevel, nbranch (nv "levelOk") (ninc tok) (nc 0)] 1)
      , nbind "closeUs" (nfragment [93,125,44,34,105,101,34,58]),nbind "i" nindex
      , nbind "end" (nfragment [125])
      , nbranch (nall [nv "open",nv "usOpen",nlt (nc 0) (nv "tokEnd"),nv "closeUs",nv "end",
          neqv ncur (nv "length"),nvalidIndex i,nlt (nc 0) name,nlt name (nread ndNames)])
          (nseq [nbind "slot" (ndIntern name),
            nbranch (nand nok (nnot (neqv (nv "slot") (nread ndHole))))
              (nseq [nput OFF_EXP_TOK (nc 0) (ninc i),nput OFF_EXP_TOK (nc 1) (nv "slot"),
                nset ndTokens (nv "tokEnd"),ncall "tlean_nd_commit" [nc 163,nc 1,nc 0],
                nset ndExprs (ninc i),nc 1]) (nc 0)]) (nc 0) ])

/-- {"bvar":idx,"ie":i} -/
private def ndFastBVar : MLIRFunc :=
  let i := nv "i"
  let idx := nv "idx"
  nfunction "tlean_nd_fast_bvar" ["length"]
    (nseq
      [ nbind "open" (nfragment [123,34,98,118,97,114,34,58]),nbind "idx" nindex
      , nbind "tail" (nfragment [44,34,105,101,34,58]),nbind "i" nindex
      , nbind "end" (nfragment [125])
      , nbranch (nall [nv "open",nv "tail",nv "end",neqv ncur (nv "length"),
          nvalidIndex i,nlt idx (nc streamBinderDepth)])
          (nshortRow (nc 182) i [idx]) (nc 0) ])

/-- Fast path for {"ie":i,"lam"|"letE"|"proj"|"sort":...}. -/
private def ndFastIe : MLIRFunc :=
  let len := nv "length"
  let i := nv "i"
  let fastLet :=
    let body := nv "body"
    let name := nv "name"
    let ty := nv "ty"
    let val := nv "val"
    nseq
      [ nbind "lopen" (nfragment [108,101,116,69,34,58,123,34,98,111,100,121,34,58]),nbind "body" nindex
      , nbind "ln" (nfragment [44,34,110,97,109,101,34,58]),nbind "name" nindex
      , nbind "lnd" (nfragment [44,34,110,111,110,100,101,112,34,58])
      , nbind "lbool" (nbranch (nis nbyte 102) (nfragment [102,97,108,115,101]) (nfragment [116,114,117,101]))
      , nbind "lt" (nfragment [44,34,116,121,112,101,34,58]),nbind "ty" nindex
      , nbind "lv" (nfragment [44,34,118,97,108,117,101,34,58]),nbind "val" nindex
      , nbind "lend" (nfragment [125,125])
      , nbranch (nall [nv "lopen",nv "ln",nv "lnd",nv "lbool",nv "lt",nv "lv",nv "lend",
          neqv ncur len,nvalidIndex i,nlt name (nread ndNames),nlt ty i,nlt val i,nlt body i])
          (nshortRow (nc 186) i [name,ninc ty,ninc val,ninc body]) (nc 0) ]
  let fastProj :=
    let idx := nv "idx"
    let s := nv "struct"
    let tn := nv "tn"
    nseq
      [ nbind "popen" (nfragment [112,114,111,106,34,58,123,34,105,100,120,34,58]),nbind "idx" nindex
      , nbind "ps" (nfragment [44,34,115,116,114,117,99,116,34,58]),nbind "struct" nindex
      , nbind "ptn" (nfragment [44,34,116,121,112,101,78,97,109,101,34,58]),nbind "tn" nindex
      , nbind "pend" (nfragment [125,125])
      , nbranch (nall [nv "popen",nv "ps",nv "ptn",nv "pend",neqv ncur len,
          nvalidIndex i,nlt idx (nc ndTokenBound),nlt s i,nlt (nc 0) tn,nlt tn (nread ndNames)])
          (nseq [nbind "slot" (ndIntern tn),
            nbranch (nand nok (nnot (neqv (nv "slot") (nread ndHole))))
              (nshortRow (nc 170) i [nv "slot",idx,ninc s]) (nc 0)]) (nc 0) ]
  let fastSort :=
    let u := nv "u"
    nseq
      [ nbind "sopen" (nfragment [115,111,114,116,34,58]),nbind "u" nindex
      , nbind "send" (nfragment [125])
      , nbranch (nall [nv "sopen",nv "send",neqv ncur len,nvalidIndex i,nlt u (nread ndLevels)])
          (nshortRow (nc 179) i [u]) (nc 0) ]
  nfunction "tlean_nd_fast_ie" ["length"]
    (nseq
      [ nbind "open" (nfragment [123,34,105,101,34,58]),nbind "i" nindex
      , nbind "sep" (nfragment [44,34])
      , nbranch (nand (nv "open") (nv "sep"))
          (nbranch (nis nbyte 108)
            (nbranch (nis (nchar (ninc ncur)) 97) (nseq [nmove (nc 0), ncall "tlean_nd_fast_binder" [len,nc 0]]) fastLet)
            (nbranch (nis nbyte 112) fastProj
              (nbranch (nis nbyte 115) fastSort (nc 0))))
          (nc 0) ])

private def nlevelRow (tag : Nat) (id : NX) (tail : List NX) : NX :=
  let step := fun (acc : Nat × List NX) (v : NX) =>
    (acc.1 + 1,acc.2 ++ [nput OFF_EXP_TOK (nc acc.1) v])
  let row := (id :: tail).foldl step (0,[])
  nseq (row.2 ++ [nset ndTokens (nc row.1),
    ncall "tlean_nd_commit" [nc tag,nc 1,nc 0],nset ndLevels (ninc id),nc 1])

/-- Fast path for {"il":id,"succ"|"param"|"max"|"imax":...}. -/
private def ndFastLevel : MLIRFunc :=
  let len := nv "length"
  let id := nv "id"
  let validId := nall [neqv ncur len,neqv id (nread ndLevels),nlt (nc 0) id,nlt id (nc ndLevelBound)]
  let fastSucc :=
    let u := nv "u"
    nseq
      [ nbind "sopen" (nfragment [115,117,99,99,34,58]),nbind "u" nindex
      , nbind "send" (nfragment [125])
      , nbranch (nall [nv "sopen",nv "send",validId,nlt u id])
          (nlevelRow 691 id [u]) (nc 0) ]
  let fastParam :=
    let p := nv "p"
    nseq
      [ nbind "popen" (nfragment [112,97,114,97,109,34,58]),nbind "p" nindex
      , nbind "pend" (nfragment [125])
      , nbranch (nall [nv "popen",nv "pend",validId,nlt (nc 0) p,nlt p (nread ndNames)])
          (nseq [nbind "slot" (ndIntern p),
            nbranch (nand nok (nnot (neqv (nv "slot") (nread ndHole))))
              (nlevelRow 688 id [nv "slot"]) (nc 0)]) (nc 0) ]
  let fastPair := fun (tag : Nat) (pfx : List Nat) =>
    let a := nv "a"
    let b := nv "b"
    nseq
      [ nbind "mopen" (nfragment pfx),nbind "a" nindex
      , nbind "mcomma" (nfragment [44]),nbind "b" nindex
      , nbind "mend" (nfragment [93,125])
      , nbranch (nall [nv "mopen",nv "mcomma",nv "mend",validId,nlt a id,nlt b id])
          (nlevelRow tag id [a,b]) (nc 0) ]
  nfunction "tlean_nd_fast_level" ["length"]
    (nseq
      [ nbind "open" (nfragment [123,34,105,108,34,58]),nbind "id" nindex
      , nbind "sep" (nfragment [44,34])
      , nbranch (nand (nv "open") (nv "sep"))
          (nbranch (nis nbyte 115) fastSucc
            (nbranch (nis nbyte 112) fastParam
              (nbranch (nis nbyte 109) (fastPair 685 [109,97,120,34,58,91])
                (nbranch (nis nbyte 105) (fastPair 21805 [105,109,97,120,34,58,91]) (nc 0)))))
          (nc 0) ])

private def ndFastInfo : MLIRFunc :=
  let token := fun (s : NX) (n : Nat) => nbranch s (nc n) (nc 4)
  let simple := token (nfragment [100,101,102,97,117,108,116]) 0
  let implicitInfo := token (nfragment [105,109,112,108,105,99,105,116]) 1
  let strictInfo := token (nfragment [115,116,114,105,99,116,73,109,112,108,105,99,105,116]) 2
  let instanceInfo := token (nfragment [105,110,115,116,73,109,112,108,105,99,105,116]) 3
  nfunction "tlean_nd_fast_info" []
    (nbranch (nis nbyte 100) simple
      (nbranch (nis nbyte 115) strictInfo
        (nbranch (nis (nchar (ninc ncur)) 109) implicitInfo instanceInfo)))

/-- Both binder layouts have binderInfo, body, name and type in that
    order. The enclosing object puts ie last for a Pi and first for a
    lambda. The general reader accepts any valid permutation. -/
private def ndFastBinder : MLIRFunc :=
  let pi := nv "pi"
  let i := nv "i"
  let info := nv "info"
  let name := nv "name"
  let ty := nv "type"
  let body := nv "body"
  nfunction "tlean_nd_fast_binder" ["length","pi"]
    (nseq
      [ nbind "start" (nbranch pi (nc 1) (nfragment [123,34,105,101,34,58]))
      , nbind "first" (nbranch pi (nc 0) nindex)
      , nbind "open" (nbranch pi (nfragment [123,34,102,111,114,97,108,108,69,34,58,123,34,98,105,110,100,101,114,73,110,102,111,34,58,34])
          (nfragment [44,34,108,97,109,34,58,123,34,98,105,110,100,101,114,73,110,102,111,34,58,34]))
      , nbind "info" (ncall "tlean_nd_fast_info" [])
      , nbind "b" (nfragment [34,44,34,98,111,100,121,34,58]),nbind "body" nindex
      , nbind "n" (nfragment [44,34,110,97,109,101,34,58]),nbind "name" nindex
      , nbind "t" (nfragment [44,34,116,121,112,101,34,58]),nbind "type" nindex
      , nbind "last" (nbranch pi (nfragment [125,44,34,105,101,34,58]) (nfragment [125]))
      , nbind "i" (nbranch pi nindex (nv "first")),nbind "end" (nfragment [125])
      , nbranch (nall [nv "start",nv "open",nv "b",nv "n",nv "t",nv "last",nv "end",
          neqv ncur (nv "length"),nvalidIndex i,nlt info (nc 4),nlt name (nread ndNames),
          nlt ty i,nlt body i])
          (nshortRow (nbranch pi (nc 176) (nc 172)) i [info,name,ninc ty,ninc body]) (nc 0) ])

private def ndFastExpr : MLIRFunc :=
  let len := nv "length"
  let kind := nv "kind"
  let sub := nchar (nc 3)
  nfunction "tlean_nd_fast_expr" ["length"]
    (nseq [nmove (nc 0),nbind "kind" (nchar (nc 2)),
      nbranch (nis kind 97) (ncall "tlean_nd_fast_app" [len])
        (nbranch (nis kind 99) (ncall "tlean_nd_fast_const" [len])
          (nbranch (nis kind 102) (ncall "tlean_nd_fast_binder" [len,nc 1])
            (nbranch (nis kind 98) (ncall "tlean_nd_fast_bvar" [len])
              (nbranch (nis kind 105)
                (nbranch (nis sub 101) (ncall "tlean_nd_fast_ie" [len])
                  (nbranch (nis sub 108) (ncall "tlean_nd_fast_level" [len]) (nc 0)))
                (nc 0))))) ])

private def ndLine : MLIRFunc :=
  let len := nv "len"
  let ordinary := nseq
      [ nmove (nc 0), nset ndFree (nc 1)
      , nput ndKind (nc 0) (nc 0), nput ndValue (nc 0) (nc 0), nput ndEnd (nc 0) (nc 0)
      , nwrite len (nc 0)
      , nskip, ncall "tlean_nd_parse" [nc 0,nc 0], nskip
      , nrequire (neqv ncur len)
      , nbranch nok (ncall "tlean_nd_record" []) (nc 0)
      , nok ]
  let candidate := nand (nread ndHeader) (nnot (nlt len (nc 16)))
  nfunction "tlean_nd_line" ["len"]
    (nseq
      [ nbranch (nbranch candidate (ncall "tlean_nd_fast_expr" [len]) (nc 0)) nok ordinary
      , nbranch (nall [nread K_TRACE_REJECT, nany [nnot nok, nlt (nc 0) (nread K_ERR)]])
          (ncall "tlean_trace_reject_decl"
            [nread ndHeader, nread ndCommitted, nc 30, nok, nread K_ERR, len])
          (nc 0)
      , nok ])

private def ndPuts (str : NX) : NX :=
  fun i =>
    let a := str i
    let n := a.2.2
    (a.1 ++ [.ops [.callExtern (.tmp n) "puts" [a.2.1] [.ptr] .i32,
                    .constI64 (.tmp (n+1)) 1]], Reg.tmp (n+1), n+2)

/-- A rejected row is no longer live. Use its buffer for the line number
    and diagnostic. Even the largest machine word takes at most 20 digits. -/
private def ndReportLine : MLIRFunc :=
  let v := nv "v"
  let i := nv "i"
  let pos := nv "pos"
  let digit := nplus (nrem v (nc 10)) 48
  let first := nloop "decimal" ["v","endAt"] [nv "line",nc 64]
    [ nseq [nwrite (nminus (nv "endAt") 1) digit,ndiv v (nc 10)]
    , nminus (nv "endAt") 1 ] 1
  let copy := fun (k : Nat) =>
    ([MLIRStmt.ops [.addrOf (.tmp k) "ndErrorPrefix",
      .gepI8 (.tmp (k+1)) (.tmp k) (.named "i"), .loadI8Ptr (.tmp (k+2)) (.tmp (k+1)),
      .extui8to64 (.tmp (k+3)) (.tmp (k+2))]], Reg.tmp (k+3), k+4)
  nfunction "tlean_nd_report" ["line"]
    (nseq
      [ nwrite (nc 64) (nc 0), nbind "pos" (nminus first 20)
      , nloop "prefix" ["more","i"] [nc 1,nc 0]
          [nseq [nwrite (nadd pos i) copy,nlt i (nc 19)],ninc i] 1
      , ndPuts (nline pos) ])

/-- Linux can allocate a 2 MiB page on the first write to each column
    of the sparse heap. Ask for base pages on the aligned interior only.
    The hint has no effect on allocation, byte contents or acceptance.
    Before the first line, the line buffer is free for uname's result. -/
private def ndSparsePages : MLIRFunc :=
  let r := Reg.named
  { name := "tlean_nd_sparse"
    params := [(r "st", .ptr)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (r "scratch") ndLineWord
          , .gepI64 (r "buf") (r "st") (r "scratch")
          , .constI64 (r "zero") 0, .constI32 (r "z") 0
          , .callExtern (r "u") "uname" [r "buf"] [.ptr] .i32
          , .cmpi32 (r "ok") .eq (r "u") (r "z") ]
      , .ifI64 (r "hint") (r "ok")
          [ .ops
              [ .addrOf (r "linux") "ndLinux"
              , .callExtern (r "cmp") "strcmp" [r "buf",r "linux"] [.ptr,.ptr] .i32
              , .cmpi32 (r "isLinux") .eq (r "cmp") (r "z") ]
          , .ifI64 (r "status") (r "isLinux")
              [ .ops
                  [ .ptrToI64 (r "addr") (r "st")
                  , .constI64 (r "size") ndPageBlock
                  , .remui64 (r "part") (r "addr") (r "size")
                  , .subi64 (r "skip") (r "size") (r "part")
                  , .gepI8 (r "start") (r "st") (r "skip")
                  , .constI64 (r "bytes") (ndPageBytes (PACKED_HEAP_WORDS * 8))
                  , .constI32 (r "hugePage") 14
                  , .callExtern (r "rc") "madvise" [r "start",r "bytes",r "hugePage"]
                      [.ptr,.i64,.i32] .i32
                  , .extsi32to64 (r "result") (r "rc") ] ]
              (r "result") [] (r "zero") ]
          (r "status") [] (r "zero") ]
    retVal := r "hint" }

def ndBuffer : Nat := 83800000

private def nfunctionBuf (name : String) (args : List String) (body : NX) : MLIRFunc :=
  let a := body 0
  { name := name
    params := [(Reg.named "st", .ptr), (Reg.named "buf", .ptr)] ++ args.map (fun k => (Reg.named k, MLIRType.i64))
    retTy := .i64
    ops := []
    stmts := a.1
    retVal := a.2.1 }

private def nfunctionAos (name : String) (args : List String) (body : NX) : MLIRFunc :=
  let a := body 0
  { name := name
    params := [(Reg.named "st", .ptr), (Reg.named "buf", .ptr), (Reg.named "aos", .ptr), (Reg.named "einfo", .ptr)] ++ args.map (fun k => (Reg.named k, MLIRType.i64))
    retTy := .i64
    ops := []
    stmts := a.1
    retVal := a.2.1 }

private def nbufCall (fn : String) (xs : List NX) : NX :=
  fun i =>
    let a := nargs xs i
    let r := Reg.tmp a.2.2
    (a.1 ++ [.ops [.callI64 r fn ([Reg.named "st", Reg.named "buf"] ++ a.2.1)]], r, a.2.2 + 1)

private def naosCall (fn : String) (xs : List NX) : NX :=
  fun i =>
    let a := nargs xs i
    let r := Reg.tmp a.2.2
    (a.1 ++ [.ops [.callI64 r fn ([Reg.named "st", Reg.named "buf", Reg.named "aos", Reg.named "einfo"] ++ a.2.1)]], r, a.2.2 + 1)

private def ngetAosWord0 (x : NX) : NX :=
  fun i =>
    let rx := x i
    let n := rx.2.2
    (rx.1 ++ [.ops
      [ .constI64 (.tmp n) 2
      , .shli64 (.tmp (n + 1)) rx.2.1 (.tmp n)
      , .gepI64 (.tmp (n + 2)) (.named "aos") (.tmp (n + 1))
      , .loadI64Ptr (.tmp (n + 3)) (.tmp (n + 2))
      ]],
     Reg.tmp (n + 3), n + 4)

private def nstoreAos4 (id w0 w1 w2 w3 : NX) : NX :=
  fun i =>
    let ri := id i
    let r0 := w0 ri.2.2
    let r1 := w1 r0.2.2
    let r2 := w2 r1.2.2
    let r3 := w3 r2.2.2
    let n := r3.2.2
    (ri.1 ++ r0.1 ++ r1.1 ++ r2.1 ++ r3.1 ++ [.ops
      [ .constI64 (.tmp n) 2
      , .shli64 (.tmp (n + 1)) ri.2.1 (.tmp n)
      , .gepI64 (.tmp (n + 2)) (.named "aos") (.tmp (n + 1))
      , .storeI64Ptr r0.2.1 (.tmp (n + 2))
      , .constI64 (.tmp (n + 3)) 1
      , .gepI64 (.tmp (n + 4)) (.tmp (n + 2)) (.tmp (n + 3))
      , .storeI64Ptr r1.2.1 (.tmp (n + 4))
      , .gepI64 (.tmp (n + 5)) (.tmp (n + 2)) (.tmp n)
      , .storeI64Ptr r2.2.1 (.tmp (n + 5))
      , .constI64 (.tmp (n + 6)) 3
      , .gepI64 (.tmp (n + 7)) (.tmp (n + 2)) (.tmp (n + 6))
      , .storeI64Ptr r3.2.1 (.tmp (n + 7))
      ]],
     ri.2.1, n + 8)

private def bchar (pos : NX) : NX :=
  fun i =>
    let a := pos i
    let n := a.2.2
    (a.1 ++ [.ops [.gepI8 (.tmp n) (.named "buf") a.2.1,
                   .loadI8Ptr (.tmp (n+1)) (.tmp n),
                   .extui8to64 (.tmp (n+2)) (.tmp (n+1))]],
     Reg.tmp (n+2), n+3)

private def bload64 (pos : NX) : NX :=
  fun i =>
    let a := pos i
    let n := a.2.2
    (a.1 ++ [.ops [.gepI8 (.tmp n) (.named "buf") a.2.1,
                   .loadI64Unaligned (.tmp (n+1)) (.tmp n)]],
     Reg.tmp (n+1), n+2)

private def ncttz (x : NX) : NX :=
  fun i =>
    let a := x i
    let n := a.2.2
    (a.1 ++ [.ops [.cttzI64 (.tmp n) a.2.1]],
     Reg.tmp n, n+1)

private def packLE : List Nat → Nat
  | [] => 0
  | b :: rest => b + 256 * packLE rest

private def maskLE : List Nat → Nat
  | [] => 0
  | _ :: rest => 255 + 256 * maskLE rest

private def listTakeL (fuel : List Nat) (xs : List Nat) : List Nat :=
  match fuel with
  | [] => []
  | _ :: frest =>
    match xs with
    | [] => []
    | x :: xrest => x :: listTakeL frest xrest

private def listDropL (fuel : List Nat) (xs : List Nat) : List Nat :=
  match fuel with
  | [] => xs
  | _ :: frest =>
    match xs with
    | [] => []
    | _ :: xrest => listDropL frest xrest

private def bmatchWord (pos : NX) (bs : List Nat) : NX :=
  match bs with
  | [] => nc 1
  | b :: rest =>
    match rest with
    | [] => nis (bchar pos) b
    | _ :: _ =>
      let expected := packLE bs
      if bs.length == 8 then
        neqv (bload64 pos) (nc expected)
      else
        neqv (nand (bload64 pos) (nc (maskLE bs))) (nc expected)

private def bmatchSwarGo (base : NX) (off : Nat) (fuel : List Nat) (bs : List Nat) : NX :=
  match fuel with
  | [] => nc 1
  | _ :: frest =>
    if bs.isEmpty then nc 1
    else
      let eight : List Nat := [0, 0, 0, 0, 0, 0, 0, 0]
      let rem := listDropL eight bs
      let p := if off == 0 then base else nplus base off
      if rem.isEmpty then
        bmatchWord p bs
      else
        let head := listTakeL eight bs
        let rem2 := listDropL eight rem
        if rem2.isEmpty then
          let last8 := listDropL rem bs
          let pLast := nplus base (off + rem.length)
          nand (neqv (bload64 p) (nc (packLE head)))
               (neqv (bload64 pLast) (nc (packLE last8)))
        else
          nbranch (neqv (bload64 p) (nc (packLE head)))
            (bmatchSwarGo base (off + 8) frest rem) (nc 0)

private def bmatch (base : NX) (bytes : List Nat) : NX :=
  bmatchSwarGo base 0 (0 :: bytes) bytes

private def bmatchFast (base : NX) (bytes : List Nat) : NX :=
  bmatchSwarGo base 0 (0 :: bytes) bytes

private def npackVal (packed : NX) : NX := nand packed (nc 4294967295)
private def npackPos (packed : NX) : NX := nshr packed (nc 32)

/-- Continuation-passing 4-op XOR-SWAR 1..8-digit decimal parser.
    Uses `u = w ^ 0x30..30` and `nonDig = (u | (u + 0x76..76)) & 0x80..80`,
    which is exact for all 64-bit words and leaves digits `0..9` directly in `u`
    without needing `w & 0x0f..0f`. Zero `(endPos << 32) | val` packing or
    unpacking and zero 9th-digit branch; calls `cont val endPos` on valid
    1..8-digit decimal, or yields `0` on miss. -/
private def bnumSwar8Cont (pos : NX) (cont : NX → NX → NX) : NX :=
  nlet1 pos (fun p =>
    nlet1 (bload64 p) (fun w =>
      nlet1 (nxor w (nc 3472328296227680304)) (fun u =>
        nlet1 (nand (nor u (nadd u (nc 8536140394893047414))) (nc 9259542123273814144)) (fun nonDig =>
          nlet1 (nshr (ncttz nonDig) (nc 3)) (fun k =>
            nbranch (nand (nlt (nc 0) k) (nor (nis k 1) (nlt (nc 0) (nand u (nc 255)))))
              (nlet1 (nshl (nsub (nc 8) k) (nc 3)) (fun sh =>
                nlet1 (nshl u sh) (fun d =>
                  nlet1 (nand (nshr (nmul d (nc 2561)) (nc 8)) (nc 71777214294589695)) (fun p1 =>
                    nlet1 (nand (nshr (nmul p1 (nc 6553601)) (nc 16)) (nc 281470681808895)) (fun p2 =>
                      nlet1 (nshr (nmul p2 (nc 42949672960001)) (nc 32)) (fun val =>
                        cont val (nadd p k)))))))
              (nc 0))))))

/-- 4-op XOR-SWAR branchless 1..8-digit decimal parser with scalar 9th digit on `k == 8`.
    Returns `(endPos << 32) | val`, or `(pos << 32) | ndCompactLimit` on invalid input. -/
private def bnumSwar (pos : NX) : NX :=
  nlet1 pos (fun p =>
    nlet1 (bload64 p) (fun w =>
      nlet1 (nxor w (nc 3472328296227680304)) (fun u =>
        nlet1 (nand (nor u (nadd u (nc 8536140394893047414))) (nc 9259542123273814144)) (fun nonDig =>
          nlet1 (nshr (ncttz nonDig) (nc 3)) (fun k =>
            nbranch (nlt (nc 0) k)
              (nbranch (nand (nlt (nc 1) k) (nnot (nand u (nc 255))))
                (nor (nshl p (nc 32)) (nc ndCompactLimit))
                (nlet1 (nshl (nsub (nc 8) k) (nc 3)) (fun sh =>
                  nlet1 (nshl u sh) (fun d =>
                    nlet1 (nand (nshr (nmul d (nc 2561)) (nc 8)) (nc 71777214294589695)) (fun p1 =>
                      nlet1 (nand (nshr (nmul p1 (nc 6553601)) (nc 16)) (nc 281470681808895)) (fun p2 =>
                        nlet1 (nshr (nmul p2 (nc 42949672960001)) (nc 32)) (fun val8 =>
                          nbranch (nis k 8)
                            (nlet1 (nminus (bchar (nplus p 8)) 48) (fun d8 =>
                              nbranch (nlt d8 (nc 10))
                                (nor (nshl (nplus p 9) (nc 32)) (nadd (nmul val8 (nc 10)) d8))
                                (nor (nshl (nplus p 8) (nc 32)) val8)))
                            (nor (nshl (nadd p k) (nc 32)) val8))))))))
              (nor (nshl p (nc 32)) (nc ndCompactLimit)))))))

private def ndBufNum : MLIRFunc :=
  nfunctionBuf "tlean_nd_buf_num" ["pos"] (bnumSwar (nv "pos"))

private def bnum (pos : NX) : NX := nbufCall "tlean_nd_buf_num" [pos]

private def bnumInline (pos : NX) : NX := bnumSwar pos

/-- Commit a primary expression directly into `aos[i + 1]` in O(1) without
    calling `tlean_k_alloc_commit_e` or touching `OFF_EXP_E_MAP`.
    Caller guarantees `ndIeDirect == 1`, `i == ndExprs`, and `i + 1 < ndCommitLimit`. -/
private def ndDirectStoreExpr (i w0 w1 w2 w3 retPos : NX) : NX :=
  nlet1 (ninc i) (fun (slotI : NX) =>
    nseq
      [ nstoreAos4 slotI w0 w1 w2 w3
      , nset K_COMMIT_NEXT (ninc slotI)
      , nset ndExprs slotI
      , retPos ])

/-- Direct kernel level commit bypassing OFF_EXP_TOK and tlean_exp_process_line. -/
private def ndCommitLevelDirect (id : NX) (tag a b : NX) (retPos : NX) : NX :=
  nbranch (nnot (nget OFF_EXP_U_DEF id))
    (nseq
      [ nbind "ku" (ncall "tlean_k_alloc_u" [tag, a, b])
      , nbranch (nand (nlt (nc 0) (nv "ku")) (nnot (nread K_ERR)))
          (nseq [nput OFF_EXP_U_MAP id (nv "ku"), nput OFF_EXP_U_DEF id (nc 1),
                 nset ndLevels (ninc id), retPos])
          nfail ])
    (nc 0)

/-- Zero-copy leaf fast path for {"app":{"arg":a,"fn":f},"ie":i}\n.
    Uses hoisted `aos` base pointer and direct `ie -> ie + 1` AoS storage with
    zero `OFF_EXP_E_MAP` accesses and zero calls to `tlean_k_alloc_commit_e`. -/
private def ndBufAppBody (pos : NX) : NX :=
  let i := nv "i"
  let a := nv "arg"
  let f := nv "fn"
  nbranch (bmatchFast (nplus pos 3) [112,112,34,58,123,34,97,114,103,34,58])
    (nseq
      [ nbind "pa" (bnum (nplus pos 14))
      , nbind "p1" (npackPos (nv "pa"))
      , nbranch (bmatch (nv "p1") [44,34,102,110,34,58])
          (nseq
            [ nbind "pf" (bnum (nplus (nv "p1") 6))
            , nbind "p2" (npackPos (nv "pf"))
            , nbranch (bmatch (nv "p2") [125,44,34,105,101,34,58])
                (nseq
                  [ nbind "pi" (bnum (nplus (nv "p2") 7))
                  , nbind "p3" (npackPos (nv "pi"))
                  , nbind "arg" (npackVal (nv "pa"))
                  , nbind "fn" (npackVal (nv "pf"))
                  , nbind "i" (npackVal (nv "pi"))
                  , nbranch (nall [bmatch (nv "p3") [125,10], nvalidIndex i,
                      nlt a i, nlt f i, nread ndIeDirect, nlt (ninc i) (nread ndCommitLimit)])
                      (nseq
                        [ nbind "fk" (ninc f)
                        , nbind "ak" (ninc a)
                        , nbind "wf" (ngetAosWord0 (nv "fk"))
                        , nbind "wa" (ngetAosWord0 (nv "ak"))
                        , nbranch (nand (nor (nv "wf") (nv "wa")) (nc E_HAS_UPARAM_FLAG))
                            (nput OFF_E_UMASK (ninc i) (nor (nget OFF_E_UMASK (nv "fk")) (nget OFF_E_UMASK (nv "ak"))))
                            (nc 0)
                        , ninfoApp (ninc i) (nv "fk") (nv "ak")
                        , ndDirectStoreExpr i (nword0App (nv "wf") (nv "wa"))
                            (nv "fk") (nv "ak") (nc 0) (nplus (nv "p3") 2) ])
                      (nc 0) ])
                (nc 0) ])
          (nc 0) ])
    (nc 0)

private def ndBufFastApp : MLIRFunc :=
  nfunctionAos "tlean_nd_buf_app" ["pos"] (ndBufAppBody (nv "pos"))

/-- Parse binderInfo string directly in buf. Returns `(endPos << 32) | info` (info=4 on miss). -/
private def ndBufInfo : MLIRFunc :=
  let pos := nv "pos"
  let c0 := nv "c0"
  let ret := fun (ok : NX) (len : Nat) (code : Nat) =>
    nbranch ok (nor (nshl (nplus pos len) (nc 32)) (nc code)) (nc 4)
  nfunctionBuf "tlean_nd_buf_info" ["pos"]
    (nseq
      [ nbind "c0" (bchar pos)
      , nbranch (nis c0 100)
          (ret (bmatch pos [100,101,102,97,117,108,116]) 7 0)
          (nbranch (nis c0 115)
            (ret (bmatchFast pos [115,116,114,105,99,116,73,109,112,108,105,99,105,116]) 14 2)
            (nbranch (nis (bchar (ninc pos)) 109)
              (ret (bmatch pos [105,109,112,108,105,99,105,116]) 8 1)
              (ret (bmatchFast pos [105,110,115,116,73,109,112,108,105,99,105,116]) 12 3))) ])

private def parseBinderInfoSwar (p : NX) : NX :=
  nlet1 p (fun ip =>
    nlet1 (bload64 ip) (fun w =>
      nbranch (nis (nand w (nc 72057594037927935)) 32770348699510116)
        (nshl (nplus ip 7) (nc 32))
        (nbranch (nis w 8388345085396282729)
          (nor (nshl (nplus ip 8) (nc 32)) (nc 1))
          (nbranch (nand (nis w 7874953393753715827) (bmatch (nplus ip 8) [112,108,105,99,105,116]))
            (nor (nshl (nplus ip 14) (nc 32)) (nc 2))
            (nbranch (nand (nis w 7813865515741572713) (bmatch (nplus ip 8) [105,99,105,116]))
              (nor (nshl (nplus ip 12) (nc 32)) (nc 3))
              (nc 4))))))

/-- Zero-copy leaf fast path for forallE (dedicated, caller already matched `{"forall`). -/
private def ndBufFastBinder : MLIRFunc :=
  let pos := nv "pos"
  let i := nv "i"
  let info := nv "info"
  let name := nv "name"
  let ty := nv "type"
  let body := nv "body"
  let commitForall := fun (fbody : NX) => fun (fname : NX) => fun (fty : NX) => fun (fi : NX) => fun (fp5 : NX) =>
    nbranch (nall [bmatch fp5 [125,10], nvalidIndex fi,
        nlt fname (nread ndNames), nlt fty fi, nlt fbody fi,
        nread ndIeDirect, nlt (ninc fi) (nread ndCommitLimit)])
      (nseq
        [ nbind "tk" (ninc fty)
        , nbind "bk" (ninc fbody)
        , nbind "wt" (ngetAosWord0 (nv "tk"))
        , nbind "wb" (ngetAosWord0 (nv "bk"))
        , nbranch (nand (nor (nv "wt") (nv "wb")) (nc E_HAS_UPARAM_FLAG))
            (nput OFF_E_UMASK (ninc fi)
              (nor (nget OFF_E_UMASK (nv "tk")) (nget OFF_E_UMASK (nv "bk"))))
            (nc 0)
        , ninfoBinder (ninc fi) (nv "tk") (nv "bk")
        , ndDirectStoreExpr fi (nword0Binder (nc 5) (nv "wt") (nv "wb"))
            (nv "tk") (nv "bk") info (nplus fp5 2) ])
      (nc 0)
  let fastForall8 :=
    bnumSwar8Cont (nplus (nv "p1") 9) (fun fbody => fun fp2 =>
      nbranch (bmatch fp2 [44,34,110,97,109,101,34,58])
        (bnumSwar8Cont (nplus fp2 8) (fun fname => fun fp3 =>
          nbranch (bmatch fp3 [44,34,116,121,112,101,34,58])
            (bnumSwar8Cont (nplus fp3 8) (fun fty => fun fp4 =>
              nbranch (bmatch fp4 [125,44,34,105,101,34,58])
                (bnumSwar8Cont (nplus fp4 7) (fun fi => fun fp5 =>
                  commitForall fbody fname fty fi fp5))
                (nc 0)))
            (nc 0)))
        (nc 0))
  let fastForall9 := nseq
    [ nbind "pb" (bnumInline (nplus (nv "p1") 9))
    , nbind "body" (npackVal (nv "pb")), nbind "p2" (npackPos (nv "pb"))
    , nbranch (bmatch (nv "p2") [44,34,110,97,109,101,34,58])
        (nseq
          [ nbind "pn" (bnumInline (nplus (nv "p2") 8))
          , nbind "name" (npackVal (nv "pn")), nbind "p3" (npackPos (nv "pn"))
          , nbranch (bmatch (nv "p3") [44,34,116,121,112,101,34,58])
              (nseq
                [ nbind "pt" (bnumInline (nplus (nv "p3") 8))
                , nbind "type" (npackVal (nv "pt")), nbind "p4" (npackPos (nv "pt"))
                , nbranch (bmatch (nv "p4") [125,44,34,105,101,34,58])
                    (nseq
                      [ nbind "pi1" (bnumInline (nplus (nv "p4") 7))
                      , nbind "i" (npackVal (nv "pi1")), nbind "p5" (npackPos (nv "pi1"))
                      , commitForall body name ty i (nv "p5") ])
                    (nc 0) ])
              (nc 0) ])
        (nc 0) ]
  nfunctionAos "tlean_nd_buf_binder" ["pos","pi"]
    (nbranch (bmatchFast (nplus pos 8) [69,34,58,123,34,98,105,110,100,101,114,73,110,102,111,34,58,34])
      (nseq
        [ nbind "pinfo" (parseBinderInfoSwar (nplus pos 26))
        , nbind "info" (npackVal (nv "pinfo")), nbind "p1" (npackPos (nv "pinfo"))
        , nbranch (nand (nlt info (nc 4)) (bmatchFast (nv "p1") [34,44,34,98,111,100,121,34,58]))
            (nbranch (nlt (nread ndExprs) (nc 100000000)) fastForall8 fastForall9)
            (nc 0) ])
      (nc 0))

/-- Zero-copy fast path for {"const":{"name":n,"us":[u0,...]},"ie":i}\n. -/
private def ndBufFastConst : MLIRFunc :=
  let pos := nv "pos"
  let bytes := nv "bytes"
  let i := nv "i"
  let name := nv "name"
  let tok := nv "tok"
  let p := nv "p"
  let u := nv "u"
  let stepUs := nseq
    [ nbind "room" (nlt (nplus p 32) bytes)
    , nbind "needComma" (nlt (nc 2) tok)
    , nbind "cOk" (nbranch (nv "needComma") (nis (bchar p) 44) (nc 1))
    , nbind "pNum" (nbranch (nv "needComma") (ninc p) p)
    , nbind "pu" (nbranch (nand (nv "room") (nv "cOk")) (bnumInline (nv "pNum")) (nc ndCompactLimit))
    , nbind "u" (npackVal (nv "pu"))
    , nbind "pNext" (npackPos (nv "pu"))
    , nbind "uOk" (nall [nv "room", nv "cOk", nlt u (nread ndLevels), nlt tok (nc ndTokenBound)])
    , nbranch (nv "uOk") (nput OFF_EXP_TOK tok u) (nc 0)
    , nand (nv "uOk") (nis (bchar (nv "pNext")) 44) ]
  let buildPool :=
    nloop "cpool" ["go","idx","pool","hlp","um"] [nlt (nc 2) (nv "tokEnd"), nv "tokEnd", nc 0, nc 0, nc 0]
      [ nseq
          [ nbind "idx1" (nminus (nv "idx") 1)
          , nbind "uid" (nget OFF_EXP_TOK (nv "idx1"))
          , nbind "uk" (nget OFF_EXP_U_MAP (nv "uid"))
          , nbind "ubit" (nand (nget OFF_U_DEF (nv "uk")) (nc 2))
          , nbind "ukum" (nbranch (nv "ubit")
              (nbranch (nlt (nv "uk") (nc U_UMASK_CAP)) (nget OFF_U_UMASK (nv "uk")) (nc UPARAM_OVERFLOW_BIT))
              (nc 0))
          , nbind "npool" (ncall "tlean_k_level_cons" [nv "uk", nv "pool"])
          , nlt (nc 2) (nv "idx1") ]
      , nv "idx1"
      , nv "npool"
      , nor (nv "hlp") (nv "ubit")
      , nor (nv "um") (nv "ukum") ] 2
  nfunctionAos "tlean_nd_buf_const" ["pos","bytes"]
    (nseq
      [ nbind "m0" (bmatchFast (nplus pos 8) [58,123,34,110,97,109,101,34,58])
      , nbranch (nv "m0")
          (nseq
            [ nbind "pn" (bnumInline (nplus pos 17))
            , nbind "name" (npackVal (nv "pn")), nbind "p1" (npackPos (nv "pn"))
            , nbind "m1" (bmatch (nv "p1") [44,34,117,115,34,58,91])
            , nbind "p2" (nplus (nv "p1") 7)
            , nbind "emptyUs" (nand (nv "m1") (nis (bchar (nv "p2")) 93))
            , nbranch (nv "emptyUs")
                (nbranch (nlt (nplus (nv "p2") 32) bytes)
                  (nbranch (bmatch (nv "p2") [93,125,44,34,105,101,34,58])
                    (nseq
                      [ nbind "pi0" (bnumInline (nplus (nv "p2") 8))
                      , nbind "i0" (npackVal (nv "pi0")), nbind "p40" (npackPos (nv "pi0"))
                      , nbranch (nall [bmatch (nv "p40") [125,10],
                          nvalidIndex (nv "i0"), nlt (nc 0) name, nlt name (nread ndNames),
                          nread ndIeDirect, nlt (ninc (nv "i0")) (nread ndCommitLimit)])
                          (nseq
                            [ nbind "slot0" (nlet1 (nget ndSlotBase name) (fun s => nbranch s s (ndIntern name)))
                            , nbranch (nall [nok, nnot (neqv (nv "slot0") (nread ndHole)), nlt (nv "slot0") (nc C_CAP)])
                                (nseq
                                  [ nbind "cdef0" (nget OFF_C_DEF (nv "slot0"))
                                  , nbranch (nnot (nv "cdef0")) (ncall "tlean_par_note_undecl" [nv "slot0"]) (nc 0)
                                  , nbranch (nor (nnot (nv "cdef0")) (nnot (nget OFF_C_NPARAMS (nv "slot0"))))
                                      (ndDirectStoreExpr (nv "i0") (nword0Const (nc 0))
                                          (nv "slot0") (nc 0) (nc 0) (nplus (nv "p40") 2))
                                      nfail ])
                                nfail ])
                          (nc 0) ])
                    (nc 0))
                  (nc 0))
                (nseq
                  [ nbind "tokEnd"
                      (nloop "bus" ["go","p","tok"] [nv "m1", nv "p2", nc 2]
                        [ stepUs
                        , nv "pNext"
                        , nbranch (nv "uOk") (ninc tok) (nc 0) ] 2)
                  , nbind "p3" (fun i => ([], Reg.proj "bus" 1, i))
                  , nbind "m2" (nbranch (nlt (nplus (nv "p3") 32) bytes)
                      (bmatch (nv "p3") [93,125,44,34,105,101,34,58]) (nc 0))
                  , nbranch (nv "m2")
                      (nseq
                        [ nbind "pi" (bnumInline (nplus (nv "p3") 8))
                        , nbind "i" (npackVal (nv "pi")), nbind "p4" (npackPos (nv "pi"))
                        , nbind "endP" (nplus (nv "p4") 2)
                        , nbind "m3" (bmatch (nv "p4") [125,10])
                        , nbranch (nall [nv "m1", nlt (nc 0) (nv "tokEnd"), nv "m3",
                            nvalidIndex i, nlt (nc 0) name, nlt name (nread ndNames),
                            nread ndIeDirect, nlt (ninc i) (nread ndCommitLimit)])
                            (nseq
                              [ nbind "slot" (nlet1 (nget ndSlotBase name) (fun s => nbranch s s (ndIntern name)))
                              , nbranch (nall [nok, nnot (neqv (nv "slot") (nread ndHole)), nlt (nv "slot") (nc C_CAP)])
                                  (nseq
                                    [ nbind "cdef" (nget OFF_C_DEF (nv "slot"))
                                    , nbranch (nnot (nv "cdef")) (ncall "tlean_par_note_undecl" [nv "slot"]) (nc 0)
                                    , nbind "arOk" (nor (nnot (nv "cdef"))
                                        (neqv (nminus (nv "tokEnd") 2) (nget OFF_C_NPARAMS (nv "slot"))))
                                    , nbranch (nv "arOk")
                                        (nseq
                                          [ nbind "pool" buildPool
                                          , nbind "hlp" (fun i => ([], Reg.proj "cpool" 3, i))
                                          , nbind "cum" (fun i => ([], Reg.proj "cpool" 4, i))
                                          , nbranch (nnot (nread K_ERR))
                                              (nseq
                                                [ nbranch (nv "hlp") (nput OFF_E_UMASK (ninc i) (nv "cum")) (nc 0)
                                                , ndDirectStoreExpr i (nword0Const (nv "hlp"))
                                                    (nv "slot") (nv "pool") (nc 0) (nv "endP") ])
                                              nfail ])
                                        nfail ])
                                  nfail ])
                            (nc 0) ])
                      (nc 0) ]) ])
          (nc 0) ])

/-- Zero-copy leaf fast path for {"bvar":idx,"ie":i}\n. -/
private def ndBufFastBVar : MLIRFunc :=
  let pos := nv "pos"
  nfunctionAos "tlean_nd_buf_bvar" ["pos"]
    (nbranch (bmatch pos [123,34,98,118,97,114,34,58])
      (bnumSwar8Cont (nplus pos 8) (fun idx => fun p1 =>
        nbranch (bmatch p1 [44,34,105,101,34,58])
          (bnumSwar8Cont (nplus p1 6) (fun i => fun p2 =>
            nbranch (nall [bmatch p2 [125,10], nvalidIndex i, nlt idx (nc streamBinderDepth),
                nread ndIeDirect, nlt (ninc i) (nread ndCommitLimit)])
              (nseq
                [ ninfoStore (ninc i) (ninfoBVar idx)
                , ndDirectStoreExpr i (nword0BVar idx) idx (nc 0) (nc 0) (nplus p2 2) ])
              (nc 0)))
          (nc 0)))
      (nc 0))

/-- Zero-copy fast path for {"ie":i,"lam"|"letE"|"proj"|"sort":...}\n.
    Caller already matched `{"ie":`. Inlines `lam` continuation directly from `p1`
    using zero-pack `bnumSwar8Cont` for `< 100M` exprs so `{"ie":<i>,"` is never parsed twice. -/
private def ndBufFastIe : MLIRFunc :=
  let pos := nv "pos"
  let i := nv "i"
  let p1 := nv "p1"
  let commitLam := fun (lbody : NX) => fun (lname : NX) => fun (lty : NX) => fun (lp5 : NX) =>
    nbranch (nall [bmatch lp5 [125,125,10], nvalidIndex i,
        nlt lname (nread ndNames), nlt lty i, nlt lbody i,
        nread ndIeDirect, nlt (ninc i) (nread ndCommitLimit)])
      (nseq
        [ nbind "ltk" (ninc lty)
        , nbind "lbk" (ninc lbody)
        , nbind "lwt" (ngetAosWord0 (nv "ltk"))
        , nbind "lwb" (ngetAosWord0 (nv "lbk"))
        , nbranch (nand (nor (nv "lwt") (nv "lwb")) (nc E_HAS_UPARAM_FLAG))
            (nput OFF_E_UMASK (ninc i)
              (nor (nget OFF_E_UMASK (nv "ltk")) (nget OFF_E_UMASK (nv "lbk"))))
            (nc 0)
        , ninfoBinder (ninc i) (nv "ltk") (nv "lbk")
        , ndDirectStoreExpr i (nword0Binder (nc 4) (nv "lwt") (nv "lwb"))
            (nv "ltk") (nv "lbk") (nv "linfo") (nplus lp5 3) ])
      (nc 0)
  let fastLam8 :=
    bnumSwar8Cont (nplus (nv "lp2") 9) (fun lbody => fun lp3 =>
      nbranch (bmatch lp3 [44,34,110,97,109,101,34,58])
        (bnumSwar8Cont (nplus lp3 8) (fun lname => fun lp4 =>
          nbranch (bmatch lp4 [44,34,116,121,112,101,34,58])
            (bnumSwar8Cont (nplus lp4 8) (fun lty => fun lp5 =>
              commitLam lbody lname lty lp5))
            (nc 0)))
        (nc 0))
  let fastLam9 := nseq
    [ nbind "lpb" (bnumInline (nplus (nv "lp2") 9))
    , nbind "lbody" (npackVal (nv "lpb")), nbind "lp3" (npackPos (nv "lpb"))
    , nbranch (bmatch (nv "lp3") [44,34,110,97,109,101,34,58])
        (nseq
          [ nbind "lpn" (bnumInline (nplus (nv "lp3") 8))
          , nbind "lname" (npackVal (nv "lpn")), nbind "lp4" (npackPos (nv "lpn"))
          , nbranch (bmatch (nv "lp4") [44,34,116,121,112,101,34,58])
              (nseq
                [ nbind "lpt" (bnumInline (nplus (nv "lp4") 8))
                , nbind "lty" (npackVal (nv "lpt")), nbind "lp5" (npackPos (nv "lpt"))
                , commitLam (nv "lbody") (nv "lname") (nv "lty") (nv "lp5") ])
              (nc 0) ])
        (nc 0) ]
  let fastLam :=
    nbranch (bmatchFast p1 [108,97,109,34,58,123,34,98,105,110,100,101,114,73,110,102,111,34,58,34])
      (nseq
        [ nbind "lpinfo" (parseBinderInfoSwar (nplus p1 20))
        , nbind "linfo" (npackVal (nv "lpinfo")), nbind "lp2" (npackPos (nv "lpinfo"))
        , nbranch (nand (nlt (nv "linfo") (nc 4)) (bmatchFast (nv "lp2") [34,44,34,98,111,100,121,34,58]))
            (nbranch (nlt i (nc 100000000)) fastLam8 fastLam9)
            (nc 0) ])
      (nc 0)
  let fastLet := nseq
    [ nbind "m0" (bmatchFast p1 [108,101,116,69,34,58,123,34,98,111,100,121,34,58])
    , nbranch (nv "m0")
        (nseq
          [ nbind "pb" (bnumInline (nplus p1 14))
          , nbind "body" (npackVal (nv "pb")), nbind "p2" (npackPos (nv "pb"))
          , nbind "m1" (bmatch (nv "p2") [44,34,110,97,109,101,34,58])
          , nbind "pn" (bnumInline (nplus (nv "p2") 8))
          , nbind "name" (npackVal (nv "pn")), nbind "p3" (npackPos (nv "pn"))
          , nbind "m2" (bmatchFast (nv "p3") [44,34,110,111,110,100,101,112,34,58])
          , nbind "p4" (nplus (nv "p3") 10)
          , nbind "isF" (nis (bchar (nv "p4")) 102)
          , nbind "mBool" (nbranch (nv "isF") (bmatch (nv "p4") [102,97,108,115,101]) (bmatch (nv "p4") [116,114,117,101]))
          , nbind "p5" (nbranch (nv "isF") (nplus (nv "p4") 5) (nplus (nv "p4") 4))
          , nbind "m3" (bmatch (nv "p5") [44,34,116,121,112,101,34,58])
          , nbind "pt" (bnumInline (nplus (nv "p5") 8))
          , nbind "ty" (npackVal (nv "pt")), nbind "p6" (npackPos (nv "pt"))
          , nbind "m4" (bmatchFast (nv "p6") [44,34,118,97,108,117,101,34,58])
          , nbind "pv" (bnumInline (nplus (nv "p6") 9))
          , nbind "val" (npackVal (nv "pv")), nbind "p7" (npackPos (nv "pv"))
          , nbind "m5" (bmatch (nv "p7") [125,125,10])
          , nbranch (nall [nv "m1", nv "m2", nv "mBool", nv "m3", nv "m4", nv "m5",
              nvalidIndex i, nlt (nv "name") (nread ndNames), nlt (nv "ty") i, nlt (nv "val") i, nlt (nv "body") i,
              nread ndIeDirect, nlt (ninc i) (nread ndCommitLimit)])
              (nseq
                [ nbind "tk" (ninc (nv "ty"))
                , nbind "vk" (ninc (nv "val"))
                , nbind "bk" (ninc (nv "body"))
                , nbind "wt" (ngetAosWord0 (nv "tk"))
                , nbind "wv" (ngetAosWord0 (nv "vk"))
                , nbind "wb" (ngetAosWord0 (nv "bk"))
                , nbranch (nand (nor (nor (nv "wt") (nv "wv")) (nv "wb")) (nc E_HAS_UPARAM_FLAG))
                    (nput OFF_E_UMASK (ninc i)
                      (nor (nor (nget OFF_E_UMASK (nv "tk")) (nget OFF_E_UMASK (nv "vk")))
                           (nget OFF_E_UMASK (nv "bk"))))
                    (nc 0)
                , ninfoLet (ninc i) (nv "tk") (nv "vk") (nv "bk")
                , ndDirectStoreExpr i (nword0Let (nv "wt") (nv "wv") (nv "wb"))
                    (nv "tk") (nv "vk") (nv "bk") (nplus (nv "p7") 3) ])
              (nc 0) ])
        (nc 0) ]
  let fastProj := nseq
    [ nbind "m0" (bmatchFast p1 [112,114,111,106,34,58,123,34,105,100,120,34,58])
    , nbranch (nv "m0")
        (nseq
          [ nbind "px" (bnumInline (nplus p1 13))
          , nbind "idx" (npackVal (nv "px")), nbind "p2" (npackPos (nv "px"))
          , nbind "m1" (bmatchFast (nv "p2") [44,34,115,116,114,117,99,116,34,58])
          , nbind "ps" (bnumInline (nplus (nv "p2") 10))
          , nbind "s" (npackVal (nv "ps")), nbind "p3" (npackPos (nv "ps"))
          , nbind "m2" (bmatchFast (nv "p3") [44,34,116,121,112,101,78,97,109,101,34,58])
          , nbind "ptn" (bnumInline (nplus (nv "p3") 12))
          , nbind "tn" (npackVal (nv "ptn")), nbind "p4" (npackPos (nv "ptn"))
          , nbind "m3" (bmatch (nv "p4") [125,125,10])
          , nbranch (nall [nv "m1", nv "m2", nv "m3",
              nvalidIndex i, nlt (nv "idx") (nc ndTokenBound), nlt (nv "s") i,
              nlt (nc 0) (nv "tn"), nlt (nv "tn") (nread ndNames),
              nread ndIeDirect, nlt (ninc i) (nread ndCommitLimit)])
              (nseq
                [ nbind "sk" (ninc (nv "s"))
                , nbind "slot" (nlet1 (nget ndSlotBase (nv "tn")) (fun ps => nbranch ps ps (ndIntern (nv "tn"))))
                , nbranch (nall [nok, nnot (neqv (nv "slot") (nread ndHole)),
                    nlt (nv "slot") (nc C_CAP)])
                    (nseq
                      [ nbind "ws" (ngetAosWord0 (nv "sk"))
                      , nbranch (nand (nv "ws") (nc E_HAS_UPARAM_FLAG))
                          (nput OFF_E_UMASK (ninc i) (nget OFF_E_UMASK (nv "sk")))
                          (nc 0)
                      , ninfoProj (ninc i) (nv "sk")
                      , ndDirectStoreExpr i (nword0Proj (nv "ws"))
                          (nv "slot") (nv "idx") (nv "sk") (nplus (nv "p4") 3) ])
                    nfail ])
              (nc 0) ])
        (nc 0) ]
  let fastSort := nseq
    [ nbind "m0" (bmatch p1 [115,111,114,116,34,58])
    , nbind "pu" (bnumInline (nplus p1 6))
    , nbind "u" (npackVal (nv "pu")), nbind "p2" (npackPos (nv "pu"))
    , nbind "m1" (bmatch (nv "p2") [125,10])
    , nbranch (nall [nv "m0", nv "m1", nvalidIndex i, nlt (nv "u") (nread ndLevels),
        nread ndIeDirect, nlt (ninc i) (nread ndCommitLimit)])
        (nbranch (nget OFF_EXP_U_DEF (nv "u"))
          (nseq
            [ nbind "uk" (nget OFF_EXP_U_MAP (nv "u"))
            , nbranch (nand (nget OFF_U_DEF (nv "uk")) (nc 2))
                (nput OFF_E_UMASK (ninc i)
                  (nbranch (nlt (nv "uk") (nc U_UMASK_CAP)) (nget OFF_U_UMASK (nv "uk")) (nc UPARAM_OVERFLOW_BIT)))
                (nc 0)
            , ndDirectStoreExpr i (nword0Sort (nv "uk")) (nv "uk") (nc 0) (nc 0) (nplus (nv "p2") 2) ])
          (nc 0))
        (nc 0) ]
  nfunctionAos "tlean_nd_buf_ie" ["pos"]
    (nseq
      [ nbind "pi" (bnumInline (nplus pos 6))
      , nbind "i" (npackVal (nv "pi")), nbind "p0" (npackPos (nv "pi"))
      , nbind "mSep" (bmatch (nv "p0") [44,34])
      , nbind "p1" (nplus (nv "p0") 2)
      , nbranch (nv "mSep")
          (nseq
            [ nbind "c" (bchar p1)
            , nbranch (nis (nv "c") 108)
                (nbranch (nis (bchar (ninc p1)) 97)
                  fastLam
                  fastLet)
                (nbranch (nis (nv "c") 112) fastProj
                  (nbranch (nis (nv "c") 115) fastSort (nc 0))) ])
          (nc 0) ])

/-- Zero-copy fast path for {"il":id,"succ"|"param"|"max"|"imax":...}\n. -/
private def ndBufFastLevel : MLIRFunc :=
  let pos := nv "pos"
  let id := nv "id"
  let p1 := nv "p1"
  let validId := nall [neqv id (nread ndLevels), nlt (nc 0) id, nlt id (nc ndLevelBound)]
  let fastSucc := nseq
    [ nbind "m0" (bmatch p1 [115,117,99,99,34,58])
    , nbind "pu" (bnumInline (nplus p1 6))
    , nbind "u" (npackVal (nv "pu")), nbind "p2" (npackPos (nv "pu"))
    , nbind "m1" (bmatch (nv "p2") [125,10])
    , nbranch (nall [nv "m0", nv "m1", validId, nlt (nv "u") id, nget OFF_EXP_U_DEF (nv "u")])
        (ndCommitLevelDirect id (nc 1) (nget OFF_EXP_U_MAP (nv "u")) (nc 0) (nplus (nv "p2") 2))
        (nc 0) ]
  let fastParam := nseq
    [ nbind "m0" (bmatch p1 [112,97,114,97,109,34,58])
    , nbind "pp" (bnumInline (nplus p1 7))
    , nbind "p" (npackVal (nv "pp")), nbind "p2" (npackPos (nv "pp"))
    , nbind "m1" (bmatch (nv "p2") [125,10])
    , nbranch (nall [nv "m0", nv "m1", validId, nlt (nc 0) (nv "p"), nlt (nv "p") (nread ndNames),
        nnot (nget OFF_EXP_U_DEF id)])
        (nseq
          [ nbind "slot" (ndIntern (nv "p"))
          , nbranch (nand nok (nnot (neqv (nv "slot") (nread ndHole))))
              (ndCommitLevelDirect id (nc 4) (nv "slot") (nc 0) (nplus (nv "p2") 2))
              nfail ])
        (nc 0) ]
  let fastPair := fun (tag : Nat) (pfx : List Nat) => nseq
    [ nbind "m0" (bmatch p1 pfx)
    , nbind "pa" (bnumInline (nplus p1 pfx.length))
    , nbind "a" (npackVal (nv "pa")), nbind "p2" (npackPos (nv "pa"))
    , nbind "mc" (nis (bchar (nv "p2")) 44)
    , nbind "pb" (bnumInline (ninc (nv "p2")))
    , nbind "b" (npackVal (nv "pb")), nbind "p3" (npackPos (nv "pb"))
    , nbind "m1" (bmatch (nv "p3") [93,125,10])
    , nbranch (nall [nv "m0", nv "mc", nv "m1", validId, nlt (nv "a") id, nlt (nv "b") id,
        nget OFF_EXP_U_DEF (nv "a"), nget OFF_EXP_U_DEF (nv "b")])
        (ndCommitLevelDirect id (nc tag) (nget OFF_EXP_U_MAP (nv "a")) (nget OFF_EXP_U_MAP (nv "b")) (nplus (nv "p3") 3))
        (nc 0) ]
  nfunctionBuf "tlean_nd_buf_level" ["pos"]
    (nseq
      [ nbind "mh" (bmatch pos [123,34,105,108,34,58])
      , nbranch (nv "mh")
          (nseq
            [ nbind "pid" (bnumInline (nplus pos 6))
            , nbind "id" (npackVal (nv "pid")), nbind "p0" (npackPos (nv "pid"))
            , nbind "mSep" (bmatch (nv "p0") [44,34])
            , nbind "p1" (nplus (nv "p0") 2)
            , nbranch (nv "mSep")
                (nseq
                  [ nbind "c" (bchar p1)
                  , nbranch (nis (nv "c") 115) fastSucc
                      (nbranch (nis (nv "c") 112) fastParam
                        (nbranch (nis (nv "c") 109) (fastPair 2 [109,97,120,34,58,91])
                          (nbranch (nis (nv "c") 105) (fastPair 3 [105,109,97,120,34,58,91]) (nc 0)))) ])
                (nc 0) ])
          (nc 0) ])

/-- Zero-copy fast path for {"in":id,"str":{"pre":p,"str":"ascii"}}\n and {"in":id,"num":{"pre":p,"i":n}}\n.
    Falls back to the general parser for root names (pre=0), special parent namespaces, escapes, or UTF-8. -/
private def ndBufFastIn : MLIRFunc :=
  let pos := nv "pos"
  let bytes := nv "bytes"
  let id := nv "id"
  let p1 := nv "p1"
  let rawParent := nv "rawParent"
  let mapped := nv "mapped"
  let isSpecialParent : NX :=
    nbranch mapped
      (nany
        [ neqv mapped (nread ndNatName), neqv mapped (nread ndBoolName), neqv mapped (nread ndEqName)
        , neqv mapped (nread ndWFRoot), neqv mapped (nread ndWFNat), neqv mapped (nread ndWFFix)
        , neqv mapped (nread ndDivName), neqv mapped (nread ndCoreName), neqv mapped (nread ndClassical)
        , neqv mapped (nread ndNonempty), neqv mapped (nread ndIff), neqv mapped (nread ndCharName)
        , neqv mapped (nread ndUInt8Name), neqv mapped (nread ndStringName), neqv mapped (nread ndArrayName)
        , neqv mapped (nread ndByteName), neqv mapped (nread ndListName), neqv mapped (nread ndQuot) ])
      (nc 0)
  let mix := fun (a : NX) (b : NX) => nadd (nmul a (nc 1000003)) b
  let scanStr := nseq
    [ nbind "ch" (bchar (nv "sp"))
    , nbind "okCh" (nall [nnot (nis (nv "ch") 34), nlt (nv "sp") (nv "maxSp"),
        nlt (nminus (nv "ch") 32) (nc 96), nnot (nis (nv "ch") 92)])
    , nv "okCh" ]
  let cmpStr :=
    nloop "bncmp" ["go","k","eq"] [nc 1, nc 0, nc 1]
      [ nseq
          [ nbind "done" (neqv (nv "k") (nv "strLen"))
          , nbind "sb" (nchar (ndStoredByte (nadd (nv "key") (nv "k"))))
          , nbind "same" (nbranch (nv "done") (nnot (nv "sb")) (neqv (bchar (nadd (nv "strStart") (nv "k"))) (nv "sb")))
          , nand (nnot (nv "done")) (nv "same") ]
      , ninc (nv "k")
      , nand (nv "eq") (nv "same") ] 2
  let probeStep := nseq
    [ nbind "prior" (nget ndNameKey (nv "cid"))
    , nbind "key" (nrem (nv "prior") (nc ndParentStride))
    , nbind "next" (nget ndNameLink (nv "cid"))
    , nrequire (nlt (nv "next") (nv "cid"))
    , nbranch (nand (neqv (ndiv (nv "prior") (nc ndParentStride)) rawParent)
        (nlt (nv "key") (nc ndComponentBase)))
        (nrequire (nnot cmpStr)) (nc 1)
    , nand nok (nlt (nc 0) (nv "next")) ]
  let copyStr :=
    nseq
      [ nbind "k8"
          (nloop "bncpy8" ["go","k"] [nnot (nlt (nv "strLen") (nc 8)), nc 0]
            [ nlet1 (bload64 (nadd (nv "strStart") (nv "k"))) (fun (cw : NX) =>
                nlet1 (nadd (nv "base") (nv "k")) (fun (dst : NX) =>
                  nseq
                    [ nwrite (ndStoredByte dst) (nand cw (nc 255))
                    , nwrite (ndStoredByte (nplus dst 1)) (nand (nshr cw (nc 8)) (nc 255))
                    , nwrite (ndStoredByte (nplus dst 2)) (nand (nshr cw (nc 16)) (nc 255))
                    , nwrite (ndStoredByte (nplus dst 3)) (nand (nshr cw (nc 24)) (nc 255))
                    , nwrite (ndStoredByte (nplus dst 4)) (nand (nshr cw (nc 32)) (nc 255))
                    , nwrite (ndStoredByte (nplus dst 5)) (nand (nshr cw (nc 40)) (nc 255))
                    , nwrite (ndStoredByte (nplus dst 6)) (nand (nshr cw (nc 48)) (nc 255))
                    , nwrite (ndStoredByte (nplus dst 7)) (nshr cw (nc 56))
                    , nnot (nlt (nv "strLen") (nplus (nv "k") 16)) ]))
            , nplus (nv "k") 8 ] 1)
      , nloop "bncpy" ["go","k"] [nlt (nv "k8") (nv "strLen"), nv "k8"]
          [ nseq
              [ nwrite (ndStoredByte (nadd (nv "base") (nv "k"))) (bchar (nadd (nv "strStart") (nv "k")))
              , nlt (ninc (nv "k")) (nv "strLen") ]
          , ninc (nv "k") ] 1 ]
  let fastStr :=
    nbranch (bmatch p1 [115,116,114,34,58,123,34,112,114,101,34,58])
      (bnumSwar8Cont (nplus p1 12) (fun rpVal => fun p2Val =>
        nseq
          [ nbind "rawParent" rpVal
          , nbind "strStart" (nplus p2Val 8)
          , nbranch (nand (bmatch p2Val [44,34,115,116,114,34,58,34]) (nlt rawParent id))
              (nseq
                [ nbind "seed" (mix rawParent (nc 65537))
                , nbind "maxSp" (nsub bytes (nc 16))
                , nbind "rawH"
                    (nloop "bnscan" ["go","sp","h"] [nc 1, nv "strStart", nv "seed"]
                      [ scanStr
                      , nbranch (nv "okCh") (ninc (nv "sp")) (nv "sp")
                      , nbranch (nv "okCh") (mix (nv "h") (nv "ch")) (nv "h") ] 2)
                , nbind "pEnd" (fun i => ([], Reg.proj "bnscan" 1, i))
                , nbind "retPos" (nplus (nv "pEnd") 4)
                , nbranch (nand (nlt (nv "retPos") bytes) (bmatch (nv "pEnd") [34,125,125,10]))
                    (nseq
                      [ nbind "strLen" (nsub (nv "pEnd") (nv "strStart"))
                      , nbind "nonSpecial"
                          (nbranch (nlt (nc 0) rawParent)
                            (nbranch (nlt (nc 10) (nv "strLen")) (nc 1)
                              (nseq [nbind "mapped" (nget ndSlotBase rawParent), nnot isSpecialParent]))
                            (nlt (nc 11) (nv "strLen")))
                      , nbranch (nv "nonSpecial")
                          (nseq
                            [ nbind "finalH" (nmul (nv "rawH") (nc 1000003))
                            , nbind "slot" (nand (nv "finalH") (nc (ndNameBuckets - 1)))
                            , nbind "head" (nget ndNameHead (nv "slot"))
                            , nloop "bnprobe" ["more","cid"] [nlt (nc 0) (nv "head"), nv "head"]
                                [ probeStep, nv "next" ] 1
                            , nbranch nok
                                (nseq
                                  [ nbind "base" (nread ndTextUsed)
                                  , nrequire (nlt (nadd (nv "base") (nv "strLen")) (nc (STRING_EDGE_CAP * 8)))
                                  , nbranch nok
                                      (nseq
                                        [ copyStr
                                        , nwrite (ndStoredByte (nadd (nv "base") (nv "strLen"))) (nc 0)
                                        , nset ndTextUsed (ninc (nadd (nv "base") (nv "strLen")))
                                        , nput ndNameKey id (nadd (nmul rawParent (nc ndParentStride)) (nv "base"))
                                        , nput ndNameLink id (nv "head")
                                        , nput ndNameHead (nv "slot") id
                                        , nset ndNames (ninc id)
                                        , nv "retPos" ])
                                      (nc 0) ])
                                (nc 0) ])
                          (nc 0) ])
                    (nc 0) ])
              (nc 0) ]))
      (nc 0)
  let numProbeStep := nseq
    [ nbind "nprior" (nget ndNameKey (nv "ncid"))
    , nbind "nnext" (nget ndNameLink (nv "ncid"))
    , nrequire (nlt (nv "nnext") (nv "ncid"))
    , nrequire (nnot (neqv (nv "nprior") (nv "npacked")))
    , nand nok (nlt (nc 0) (nv "nnext")) ]
  let fastNum :=
    nbranch (bmatch p1 [110,117,109,34,58,123,34,112,114,101,34,58])
      (bnumSwar8Cont (nplus p1 12) (fun rpVal => fun p2Val =>
        nbranch (bmatch p2Val [44,34,105,34,58])
          (bnumSwar8Cont (nplus p2Val 5) (fun numVal => fun p3Val =>
            nseq
              [ nbind "retPos" (nplus p3Val 3)
              , nbranch (nall [nlt (nv "retPos") bytes, bmatch p3Val [125,125,10],
                  nlt rpVal id, nlt numVal (nc ndCompactLimit)])
                  (nseq
                    [ nbind "npacked" (nadd (nmul rpVal (nc ndParentStride)) (nplus numVal ndComponentBase))
                    , nbind "nrawH" (mix (ninc (mix rpVal (nc 65537))) numVal)
                    , nbind "nslot" (nand (nv "nrawH") (nc (ndNameBuckets - 1)))
                    , nbind "nhead" (nget ndNameHead (nv "nslot"))
                    , nloop "bnump" ["more","ncid"] [nlt (nc 0) (nv "nhead"), nv "nhead"]
                        [ numProbeStep, nv "nnext" ] 1
                    , nbranch nok
                        (nseq
                          [ nput ndNameKey id (nv "npacked")
                          , nput ndNameLink id (nv "nhead")
                          , nput ndNameHead (nv "nslot") id
                          , nset ndNames (ninc id)
                          , nv "retPos" ])
                        (nc 0) ])
                  (nc 0) ]))
          (nc 0)))
      (nc 0)
  nfunctionBuf "tlean_nd_buf_in" ["pos","bytes"]
    (bnumSwar8Cont (nplus pos 6) (fun idVal => fun p0Val =>
      nseq
        [ nbind "id" idVal
        , nbind "mSep" (bmatch p0Val [44,34])
        , nbind "p1" (nplus p0Val 2)
        , nbranch (nall [nv "mSep", neqv id (nread ndNames), nlt (nc 0) id, nlt id (nc ndSourceBound)])
            (nseq
              [ nbind "c" (bchar p1)
              , nbranch (nis (nv "c") 115) fastStr
                  (nbranch (nis (nv "c") 110) fastNum (nc 0)) ])
            (nc 0) ]))

/-- Top-level zero-copy NDJSON burst dispatcher directly over ndBuffer / mmap slice.
    Hoists `aos` pointer across the entire burst, uses SWAR 64-bit word dispatch
    and SWAR literal/decimal parsing, runs a register-cached inner streak for
    consecutive `app` lines (~77% of rows) with ASCII `ie` prediction (4-op check
    on 99% of `app` rows) and deferred `ndExprs` / `K_COMMIT_NEXT` flush, and
    returns `(rows << 32) | finalPos`. -/
private def ndBufFastDispatch : MLIRFunc :=
  let p := nv "bp"
  let bytes := nv "bytes"
  let storeAppNode := fun (aarg : NX) => fun (afn : NX) => fun (retP : NX) =>
    nseq
      [ nbind "afk" (ninc afn)
      , nbind "aak" (ninc aarg)
      , nbind "awf" (ngetAosWord0 (nv "afk"))
      , nbind "awa" (ngetAosWord0 (nv "aak"))
      , nbranch (nand (nor (nv "awf") (nv "awa")) (nc E_HAS_UPARAM_FLAG))
          (nput OFF_E_UMASK (ninc (nv "ai"))
            (nor (nget OFF_E_UMASK (nv "afk")) (nget OFF_E_UMASK (nv "aak"))))
          (nc 0)
      , ninfoApp (ninc (nv "ai")) (nv "afk") (nv "aak")
      , nstoreAos4 (ninc (nv "ai"))
          (nword0App (nv "awf") (nv "awa"))
          (nv "afk") (nv "aak") (nc 0)
      , retP ]
  let appCommit := fun (aarg : NX) => fun (afn : NX) => fun (aie : NX) => fun (ap3 : NX) =>
    nbranch (nall [bmatch ap3 [125,10], neqv aie (nv "ai"),
        nlt aarg (nv "ai"), nlt afn (nv "ai")])
      (storeAppNode aarg afn (nplus ap3 2))
      (nc 0)
  let appStreak8 :=
    nseq
      [ nbind "lim8" (nsub bytes (nc 192))
      , nbind "endP8"
          (nloop "appRun8" ["ago","ap","ai","ieAsc","ieMask","ieLen","ieStep","ieRem"]
            [nc 1, p, nv "curI0", nc 0, nc 0, nc 0, nc 0, nc 0]
            [ nseq
                [ nbind "am0" (bmatchFast (nv "ap") [123,34,97,112,112,34,58,123,34,97,114,103,34,58])
                , nbind "aInfo"
                    (nbranch (nv "am0")
                      (bnumSwar8Cont (nplus (nv "ap") 14) (fun aarg => fun ap1 =>
                        nbranch (bmatch ap1 [44,34,102,110,34,58])
                          (bnumSwar8Cont (nplus ap1 6) (fun afn => fun ap2 =>
                            nbranch (nall [bmatch ap2 [125,44,34,105,101,34,58],
                                nlt aarg (nv "ai"), nlt afn (nv "ai")])
                              (nlet1 (nplus ap2 7) (fun pIe =>
                                nlet1
                                  (nbranch (nv "ieRem")
                                    (nbranch (nand (neqv (nand (bload64 pIe) (nv "ieMask")) (nv "ieAsc"))
                                        (bmatch (nadd pIe (nv "ieLen")) [125,10]))
                                      (nv "ieLen") (nc 0))
                                    (bnumSwar8Cont pIe (fun aie => fun ap3 =>
                                      nbranch (nand (neqv aie (nv "ai")) (bmatch ap3 [125,10]))
                                        (nsub ap3 pIe) (nc 0))))
                                  (fun dLen =>
                                    nbranch dLen
                                      (nseq
                                        [ storeAppNode aarg afn (nc 1)
                                        , nor (nshl dLen (nc 32)) (nadd pIe dLen) ])
                                      (nc 0))))
                              (nc 0)))
                          (nc 0)))
                      (nc 0))
                , nbind "dLen" (npackPos (nv "aInfo"))
                , nbind "ap3v" (npackVal (nv "aInfo"))
                , nbind "aok" (nlt (nc 0) (nv "dLen"))
                , nbind "anext" (nbranch (nv "aok") (nplus (nv "ap3v") 2) (nv "ap"))
                , nbind "needSeed" (nand (nv "aok") (nnot (nv "ieRem")))
                , nbind "nMask"
                    (nbranch (nv "needSeed")
                      (nshr (nc 18446744073709551615) (nshl (nsub (nc 8) (nv "dLen")) (nc 3)))
                      (nv "ieMask"))
                , nbind "seedLsh"
                    (nbranch (nv "needSeed") (nshl (nminus (nv "dLen") 1) (nc 3)) (nc 0))
                , nbind "nStep"
                    (nbranch (nv "needSeed") (nshl (nc 1) (nv "seedLsh")) (nv "ieStep"))
                , nbind "seedW"
                    (nbranch (nv "needSeed")
                      (nand (bload64 (nsub (nv "ap3v") (nv "dLen"))) (nv "nMask")) (nc 0))
                , nbind "nAsc"
                    (nbranch (nv "needSeed")
                      (nadd (nv "seedW") (nv "nStep"))
                      (nadd (nv "ieAsc") (nv "ieStep")))
                , nbind "nRem"
                    (nbranch (nv "needSeed")
                      (nsub (nc 57) (nand (nshr (nv "seedW") (nv "seedLsh")) (nc 255)))
                      (nminus (nv "ieRem") 1))
                , nall [nv "aok", nlt (nv "anext") (nv "lim8"),
                    nlt (ninc (nv "ai")) (nc 100000000)] ]
            , nv "anext"
            , nadd (nv "ai") (nv "aok")
            , nv "nAsc"
            , nv "nMask"
            , nv "dLen"
            , nv "nStep"
            , nv "nRem" ] 1)
      , nbind "endI8" (fun i => ([], Reg.proj "appRun8" 2, i))
      , nbind "doneApps8" (nsub (nv "endI8") (nv "curI0"))
      , nbranch (nlt (nc 0) (nv "doneApps8"))
          (nseq
            [ nset K_COMMIT_NEXT (ninc (nv "endI8"))
            , nset ndExprs (nv "endI8")
            , nor (nshl (nv "doneApps8") (nc 32)) (nv "endP8") ])
          (nc 0) ]
  let appStreak9 :=
    nseq
      [ nbind "endP"
          (nloop "appRun" ["ago","ap","ai"] [nc 1, p, nv "curI0"]
            [ nseq
                [ nbind "am0" (bmatchFast (nv "ap") [123,34,97,112,112,34,58,123,34,97,114,103,34,58])
                , nbind "anext"
                    (nbranch (nv "am0")
                      (nseq
                        [ nbind "apa" (bnumInline (nplus (nv "ap") 14))
                        , nbind "ap1" (npackPos (nv "apa"))
                        , nbranch (bmatch (nv "ap1") [44,34,102,110,34,58])
                            (nseq
                              [ nbind "apf" (bnumInline (nplus (nv "ap1") 6))
                              , nbind "ap2" (npackPos (nv "apf"))
                              , nbranch (bmatch (nv "ap2") [125,44,34,105,101,34,58])
                                  (nseq
                                    [ nbind "api" (bnumInline (nplus (nv "ap2") 7))
                                    , nbind "ap3" (npackPos (nv "api"))
                                    , nbind "aarg" (npackVal (nv "apa"))
                                    , nbind "afn" (npackVal (nv "apf"))
                                    , nbind "aie" (npackVal (nv "api"))
                                    , nbranch (nlt (ninc (nv "ai")) (nc ndAuxCommitBase))
                                        (appCommit (nv "aarg") (nv "afn") (nv "aie") (nv "ap3"))
                                        (nc 0) ])
                                  (nc 0) ])
                            (nc 0) ])
                      (nc 0))
                , nbind "aok" (nlt (nc 0) (nv "anext"))
                , nand (nv "aok") (nlt (nplus (nv "anext") 192) bytes) ]
            , nbranch (nv "aok") (nv "anext") (nv "ap")
            , nadd (nv "ai") (nv "aok") ] 1)
      , nbind "endI" (fun i => ([], Reg.proj "appRun" 2, i))
      , nbind "doneApps" (nsub (nv "endI") (nv "curI0"))
      , nbranch (nlt (nc 0) (nv "doneApps"))
          (nseq
            [ nset K_COMMIT_NEXT (ninc (nv "endI"))
            , nset ndExprs (nv "endI")
            , nor (nshl (nv "doneApps") (nc 32)) (nv "endP") ])
          (nc 0) ]
  let appStreak :=
    nbranch (nread ndIeDirect)
      (nseq
        [ nbind "curI0" (nread ndExprs)
        , nbranch (nlt (nv "curI0") (nc 100000000)) appStreak8 appStreak9 ])
      (nc 0)
  let inlineForall : NX :=
    nbranch (nlt (nread ndExprs) (nc 100000000))
      (nbranch (bmatchFast (nplus p 8) [69,34,58,123,34,98,105,110,100,101,114,73,110,102,111,34,58,34])
        (nlet1 (parseBinderInfoSwar (nplus p 26)) (fun (fpinfo : NX) =>
          nlet1 (npackVal fpinfo) (fun (finfo : NX) =>
            nlet1 (npackPos fpinfo) (fun (fp1 : NX) =>
              nbranch (nand (nlt finfo (nc 4)) (bmatchFast fp1 [34,44,34,98,111,100,121,34,58]))
                (bnumSwar8Cont (nplus fp1 9) (fun (fbody : NX) => fun (fp2 : NX) =>
                  nbranch (bmatch fp2 [44,34,110,97,109,101,34,58])
                    (bnumSwar8Cont (nplus fp2 8) (fun (fname : NX) => fun (fp3 : NX) =>
                      nbranch (bmatch fp3 [44,34,116,121,112,101,34,58])
                        (bnumSwar8Cont (nplus fp3 8) (fun (fty : NX) => fun (fp4 : NX) =>
                          nbranch (bmatch fp4 [125,44,34,105,101,34,58])
                            (bnumSwar8Cont (nplus fp4 7) (fun (fi : NX) => fun (fp5 : NX) =>
                              nbranch (nall [bmatch fp5 [125,10], nvalidIndex fi,
                                  nlt fname (nread ndNames), nlt fty fi, nlt fbody fi,
                                  nread ndIeDirect, nlt (ninc fi) (nread ndCommitLimit)])
                                (nlet1 (ninc fty) (fun (ftk : NX) =>
                                  nlet1 (ninc fbody) (fun (fbk : NX) =>
                                    nlet1 (ngetAosWord0 ftk) (fun (fwt : NX) =>
                                      nlet1 (ngetAosWord0 fbk) (fun (fwb : NX) =>
                                        nseq
                                          [ nbranch (nand (nor fwt fwb) (nc E_HAS_UPARAM_FLAG))
                                              (nput OFF_E_UMASK (ninc fi)
                                                (nor (nget OFF_E_UMASK ftk) (nget OFF_E_UMASK fbk)))
                                              (nc 0)
                                          , ninfoBinder (ninc fi) ftk fbk
                                          , ndDirectStoreExpr fi (nword0Binder (nc 5) fwt fwb)
                                              ftk fbk finfo (nplus fp5 2) ])))))
                                (nc 0)))
                            (nc 0)))
                        (nc 0)))
                    (nc 0)))
                (nc 0)))))
        (nc 0))
      (naosCall "tlean_nd_buf_binder" [p, nc 1])
  let inlineIe : NX :=
    nbranch (nlt (nread ndExprs) (nc 100000000))
      (bnumSwar8Cont (nplus p 6) (fun (li : NX) => fun (lp0 : NX) =>
        nbranch (bmatch lp0 [44,34,108,97,109,34,58,123])
          (nbranch (bmatchFast (nplus lp0 8) [34,98,105,110,100,101,114,73,110,102,111,34,58,34])
            (nlet1 (parseBinderInfoSwar (nplus lp0 22)) (fun (lpinfo : NX) =>
              nlet1 (npackVal lpinfo) (fun (linfo : NX) =>
                nlet1 (npackPos lpinfo) (fun (lp2 : NX) =>
                  nbranch (nand (nlt linfo (nc 4)) (bmatchFast lp2 [34,44,34,98,111,100,121,34,58]))
                    (bnumSwar8Cont (nplus lp2 9) (fun (lbody : NX) => fun (lp3 : NX) =>
                      nbranch (bmatch lp3 [44,34,110,97,109,101,34,58])
                        (bnumSwar8Cont (nplus lp3 8) (fun (lname : NX) => fun (lp4 : NX) =>
                          nbranch (bmatch lp4 [44,34,116,121,112,101,34,58])
                            (bnumSwar8Cont (nplus lp4 8) (fun (lty : NX) => fun (lp5 : NX) =>
                              nbranch (nall [bmatch lp5 [125,125,10], nvalidIndex li,
                                  nlt lname (nread ndNames), nlt lty li, nlt lbody li,
                                  nread ndIeDirect, nlt (ninc li) (nread ndCommitLimit)])
                                (nlet1 (ninc lty) (fun (ltk : NX) =>
                                  nlet1 (ninc lbody) (fun (lbk : NX) =>
                                    nlet1 (ngetAosWord0 ltk) (fun (lwt : NX) =>
                                      nlet1 (ngetAosWord0 lbk) (fun (lwb : NX) =>
                                        nseq
                                          [ nbranch (nand (nor lwt lwb) (nc E_HAS_UPARAM_FLAG))
                                              (nput OFF_E_UMASK (ninc li)
                                                (nor (nget OFF_E_UMASK ltk) (nget OFF_E_UMASK lbk)))
                                              (nc 0)
                                          , ninfoBinder (ninc li) ltk lbk
                                          , ndDirectStoreExpr li (nword0Binder (nc 4) lwt lwb)
                                              ltk lbk linfo (nplus lp5 3) ])))))
                                (nc 0)))
                            (nc 0)))
                        (nc 0)))
                    (nc 0)))))
            (nc 0))
          (naosCall "tlean_nd_buf_ie" [p])))
      (naosCall "tlean_nd_buf_ie" [p])
  let inlineBVar : NX :=
    bnumSwar8Cont (nplus p 8) (fun (bvIdx : NX) => fun (bvP1 : NX) =>
      nbranch (bmatch bvP1 [44,34,105,101,34,58])
        (bnumSwar8Cont (nplus bvP1 6) (fun (bvI : NX) => fun (bvP2 : NX) =>
          nbranch (nall [bmatch bvP2 [125,10], nvalidIndex bvI, nlt bvIdx (nc streamBinderDepth),
              nread ndIeDirect, nlt (ninc bvI) (nread ndCommitLimit)])
            (nseq
              [ ninfoStore (ninc bvI) (ninfoBVar bvIdx)
              , ndDirectStoreExpr bvI (nword0BVar bvIdx) bvIdx (nc 0) (nc 0) (nplus bvP2 2) ])
            (nc 0)))
        (nc 0))
  let nonApp (w0 : NX) : NX :=
    nlet1 (nand w0 (nc 281474976710655)) (fun w6 =>
      nlet1
        (nbranch (nis w6 63919404687995) inlineIe
          (nbranch (nis w0 7812726597704098427) inlineForall
            (nbranch (nis w6 63919555682939) (nbufCall "tlean_nd_buf_in" [p, bytes])
              (nbranch (nis w0 2482736212740350587) (naosCall "tlean_nd_buf_const" [p, bytes])
                (nbranch (nis w6 63919522128507) (nbufCall "tlean_nd_buf_level" [p])
                  (nbranch (nis w0 4189036366331519611) inlineBVar (nc 0)))))))
        (fun nxt =>
          nbranch (nand nok (nlt (nc 0) nxt)) (nor (nc 4294967296) nxt) (nc 0)))
  let oneBurst :=
    nlet1 (bload64 p) (fun w0 =>
      nbranch (nis w0 8879447481631449723) appStreak (nonApp w0))
  nfunctionAos "tlean_nd_fast_buf" ["pos","bytes"]
    (nseq
      [ nbind "rows"
          (nloop "fburst" ["fgo","bp","frows"]
            [nlt (nplus (nv "pos") 192) bytes, nv "pos", nc 0]
            [ nseq
                [ nbind "fpack" oneBurst
                , nbind "fdelta" (npackPos (nv "fpack"))
                , nbind "fnxt" (npackVal (nv "fpack"))
                , nbind "fok" (nlt (nc 0) (nv "fdelta"))
                , nand (nv "fok") (nlt (nplus (nv "fnxt") 192) bytes) ]
            , nbranch (nv "fok") (nv "fnxt") p
            , nadd (nv "frows") (nv "fdelta") ] 2)
      , nor (nshl (nv "rows") (nc 32)) (fun i => ([], Reg.proj "fburst" 1, i)) ])

private def ndRefill : NX :=
  fun i =>
    ([MLIRStmt.ops
       [ .constI64 (.tmp i) ndBuffer
       , .gepI64 (.tmp (i+1)) (.named "st") (.tmp i)
       , .constI64 (.tmp (i+2)) 1
       , .constI64 (.tmp (i+3)) ndReadBlock
       , .callExtern (.tmp (i+4)) "fread"
           [.tmp (i+1),.tmp (i+2),.tmp (i+3),.named "fp"] [.ptr,.i64,.i64,.ptr] .i64 ]],
     Reg.tmp (i+4), i+5)

private def ndBufferedByte (pos : NX) : NX :=
  fun i =>
    let a := nb MLIROp.gepI8 (nv "st") (nadd (nc (ndBuffer * 8)) pos) i
    let n := a.2.2
    (a.1 ++ [.ops [.loadI8Ptr (.tmp n) a.2.1, .extui8to64 (.tmp (n+1)) (.tmp n)]],
     Reg.tmp (n+1), n+2)

/-- The block and line buffer are disjoint. Use byte-aligned loads and
    stores at arbitrary offsets and leave the last byte of each block
    for the ordinary reader. A newline always takes the scalar path. -/
private def ndReadBatch : MLIRFunc :=
  let cells : List (String × Nat) :=
    [("oct0",0),("oct1",1),("oct2",2),("oct3",3),
     ("oct4",4),("oct5",5),("oct6",6),("oct7",7)]
  let room := fun (i : NX) =>
    nand (nlt (nplus (nadd (nv "atByte") i) ndBatchWidth) (nv "available"))
      (nlt (nplus (nadd (nv "filled") i) ndBatchWidth) (nc (ndLineBound + 1)))
  let fetch := cells.map (fun cell =>
    nbind cell.1 (ndBufferedByte (nplus (nv "source") cell.2)))
  let stop := nany (cells.map (fun cell => nis (nv cell.1) 10))
  let save := cells.map (fun cell => nwrite (nplus (nv "dest") cell.2) (nv cell.1))
  let copy := nseq (save ++ [nplus (nv "done") ndBatchWidth])
  let step := nseq
    [ nbind "source" (nadd (nv "atByte") (nv "done"))
    , nbind "dest" (nadd (nv "filled") (nv "done"))
    , nseq fetch
    , nbind "stop" stop
    , nbind "count" (nbranch (nv "stop") (nv "done") copy)
    , nand (nnot (nv "stop")) (room (nv "count")) ]
  nfunction "tlean_nd_batch" ["atByte","available","filled"]
    (nloop "chunk" ["more","done"] [room (nc 0),nc 0] [step,nv "count"] 1)

private def ndReadBatchPtr : MLIRFunc :=
  let cells : List (String × Nat) :=
    [("oct0",0),("oct1",1),("oct2",2),("oct3",3),
     ("oct4",4),("oct5",5),("oct6",6),("oct7",7)]
  let room := fun (i : NX) =>
    nand (nlt (nplus (nadd (nv "atByte") i) ndBatchWidth) (nv "available"))
      (nlt (nplus (nadd (nv "filled") i) ndBatchWidth) (nc (ndLineBound + 1)))
  let fetch := cells.map (fun cell =>
    nbind cell.1 (bchar (nplus (nv "source") cell.2)))
  let stop := nany (cells.map (fun cell => nis (nv cell.1) 10))
  let save := cells.map (fun cell => nwrite (nplus (nv "dest") cell.2) (nv cell.1))
  let copy := nseq (save ++ [nplus (nv "done") ndBatchWidth])
  let step := nseq
    [ nbind "source" (nadd (nv "atByte") (nv "done"))
    , nbind "dest" (nadd (nv "filled") (nv "done"))
    , nseq fetch
    , nbind "stop" stop
    , nbind "count" (nbranch (nv "stop") (nv "done") copy)
    , nand (nnot (nv "stop")) (room (nv "count")) ]
  nfunctionBuf "tlean_nd_batch_ptr" ["atByte","available","filled"]
    (nloop "chunk" ["more","done"] [room (nc 0),nc 0] [step,nv "count"] 1)

/-- Zero-copy `mmap` stream reader. Feeds up to 1 GiB (`1073741824 < 2^30`) sliding
    windows directly into `tlean_nd_fast_buf` so 32-bit packed offsets never overflow
    even on >4 GiB files, while keeping a 192-byte tail guard before the end of the
    mapped file so 8-byte unaligned SWAR loads never read past the mapping. -/
private def ndReadStreamMmap : MLIRFunc :=
  let ch := nv "ch"
  let len := nv "len"
  let endLine := nv "endLine"
  let eof := nv "eof"
  let fileSize := nv "fileSize"
  let fpos := nv "fpos"
  let line := nbranch (nand eof (nnot len)) (nc 1) (ncall "tlean_nd_line" [len])
  let append := nbranch (nlt len (nc ndLineBound)) (nwrite len ch) nfail
  let step := nseq
    [ nbind "eof" (nis ch 18446744073709551615)
    , nbind "endLine" (nor eof (nis ch 10))
    , nbranch endLine line append
    , nbind "again" (nand nok (nnot eof)) ]
  let callFastMmap : NX :=
    fun i =>
      let p := fpos i
      let rem := (nsub fileSize fpos) p.2.2
      let n := rem.2.2
      (p.1 ++ rem.1 ++ [.ops
        [ .constI64 (.tmp n) 1073741824
        , .cmpi64 (.tmp (n + 1)) .ult rem.2.1 (.tmp n)
        , .selectI64 (.tmp (n + 2)) (.tmp (n + 1)) rem.2.1 (.tmp n)
        , .gepI8 (.tmp (n + 3)) (.named "buf") p.2.1
        , .constI64 (.tmp (n + 4)) OFF_E_AOS
        , .gepI64 (.tmp (n + 5)) (.named "st") (.tmp (n + 4))
        , .constI64 (.tmp (n + 6)) K_NBE_INFO_PTR
        , .gepI64 (.tmp (n + 7)) (.named "st") (.tmp (n + 6))
        , .loadPtr (.tmp (n + 8)) (.tmp (n + 7))
        , .constI64 (.tmp (n + 9)) 0
        , .callI64 (.tmp (n + 10)) "tlean_nd_fast_buf"
            [.named "st", .tmp (n + 3), .tmp (n + 5), .tmp (n + 8), .tmp (n + 9), .tmp (n + 2)] ]],
       Reg.tmp (n + 10), n + 11)
  let fastBurst :=
    nbranch (nall [nv "again", endLine, nread ndHeader, nlt (nplus fpos 192) fileSize])
      callFastMmap (nc 0)
  let next := nseq
    [ step
    , nbind "fastPack" fastBurst
    , nbind "consumed" (npackVal (nv "fastPack"))
    , nbind "fastRows" (npackPos (nv "fastPack"))
    , nbind "start" (nadd fpos (nv "consumed"))
    , nbind "again2" (nand (nv "again") nok)
    , nbind "filled" (nbranch endLine (nc 0) (ninc len))
    , nbind "bulk" (nbranch (nall [nv "again2", nor endLine (nis (nv "filled") 1)])
        (nbufCall "tlean_nd_batch_ptr" [nv "start", fileSize, nv "filled"]) (nc 0))
    , nbind "at" (nadd (nv "start") (nv "bulk"))
    , nv "again2" ]
  let get :=
    nbranch (nlt (nv "at") fileSize) (bchar (nv "at")) (nc 18446744073709551615)
  nfunctionBuf "tlean_nd_stream_mmap" ["curPos","fileSize"]
    (nloop "mlines" ["more","ch","len","row","fpos"]
      [nc 1, nc 123, nc 0, nc 1, nv "curPos"]
      [ next
      , nbranch (nv "again2") get (nc 0)
      , nadd (nv "filled") (nv "bulk")
      , nadd (nadd (nv "row") (nand endLine (nv "again"))) (nv "fastRows")
      , ninc (nv "at") ] 3)

private def ndReadStreamFread : MLIRFunc :=
  let ch := nv "ch"
  let len := nv "len"
  let endLine := nv "endLine"
  let eof := nv "eof"
  let line := nbranch (nand eof (nnot len)) (nc 1) (ncall "tlean_nd_line" [len])
  let append := nbranch (nlt len (nc ndLineBound)) (nwrite len ch) nfail
  let step := nseq
    [ nbind "eof" (nis ch 18446744073709551615)
    , nbind "endLine" (nor eof (nis ch 10))
    , nbranch endLine line append
    , nbind "again" (nand nok (nnot eof)) ]
  let read := fun (i : Nat) =>
    ([MLIRStmt.ops [.callI64 (.tmp i) "tlean_exp_get" [.named "fp",.named "use_stdin"]]],Reg.tmp i,i+1)
  let file := nnot (nv "use_stdin")
  let callFastBuf : NX :=
    fun i =>
      let p := nv "start0" i
      let b := nv "bytes" p.2.2
      let n := b.2.2
      (p.1 ++ b.1 ++ [.ops
        [ .constI64 (.tmp n) ndBuffer
        , .gepI64 (.tmp (n+1)) (.named "st") (.tmp n)
        , .constI64 (.tmp (n+2)) OFF_E_AOS
        , .gepI64 (.tmp (n+3)) (.named "st") (.tmp (n+2))
        , .constI64 (.tmp (n+4)) K_NBE_INFO_PTR
        , .gepI64 (.tmp (n+5)) (.named "st") (.tmp (n+4))
        , .loadPtr (.tmp (n+6)) (.tmp (n+5))
        , .callI64 (.tmp (n+7)) "tlean_nd_fast_buf" [.named "st", .tmp (n+1), .tmp (n+3), .tmp (n+6), p.2.1, b.2.1] ]],
       Reg.tmp (n+7), n+8)
  let fastBurst :=
    nbranch (nall [nv "again", file, endLine, nread ndHeader, nlt (nplus (nv "start0") 192) (nv "bytes")])
      callFastBuf (nv "start0")
  let next := nseq
    [ step
    , nbind "refill" (nall [nv "again",file,neqv (nv "pos") (nv "available")])
    , nbind "bytes" (nbranch (nv "refill") ndRefill (nv "available"))
    , nbind "start0" (nbranch (nv "refill") (nc 0) (nv "pos"))
    , nbind "fastPack" fastBurst
    , nbind "start" (npackVal (nv "fastPack"))
    , nbind "fastRows" (npackPos (nv "fastPack"))
    , nbind "again2" (nand (nv "again") nok)
    , nbind "filled" (nbranch endLine (nc 0) (ninc len))
    , nbind "bulk" (nbranch (nall [nv "again2",file,nor (nv "refill") endLine])
        (ncall "tlean_nd_batch" [nv "start",nv "bytes",nv "filled"]) (nc 0))
    , nbind "at" (nadd (nv "start") (nv "bulk"))
    , nv "again2" ]
  let get := nbranch file
    (nbranch (nlt (nv "at") (nv "bytes")) (ndBufferedByte (nv "at")) (nc 18446744073709551615))
    read
  let body :=
    nloop "lines" ["more","ch","len","row","pos","available"]
      [nc 1,nc 123,nc 0,nc 1,nc 0,nc 0]
      [next,nbranch (nv "again2") get (nc 0),nadd (nv "filled") (nv "bulk"),
       nadd (nadd (nv "row") (nand endLine (nv "again"))) (nv "fastRows"),ninc (nv "at"),nv "bytes"] 3
  let a := body 0
  { name := "tlean_nd_stream_fread"
    params := [(Reg.named "st", .ptr), (Reg.named "fp", .ptr), (Reg.named "use_stdin", .i64)]
    retTy := .i64
    ops := []
    stmts := a.1
    retVal := a.2.1 }

private def ndRunStream : NX :=
  fun i =>
    let fb : List MLIRStmt :=
      [ .ops [ .callI64 (.tmp (i + 25)) "tlean_nd_stream_fread" [.named "st", .named "fp", .named "use_stdin"] ] ]
    let fbReg := Reg.tmp (i + 25)
    let mmapRun : List MLIRStmt :=
      [ .ops
          [ .callExtern (.tmp (i + 37)) "madvise" [.tmp (i + 15), .tmp (i + 8), .tmp (i + 7)] [.ptr, .i64, .i32] .i32
          , .callI64 (.tmp (i + 20)) "tlean_nd_stream_mmap" [.named "st", .tmp (i + 15), .tmp (i + 3), .tmp (i + 8)]
          , .callExtern (.tmp (i + 21)) "munmap" [.tmp (i + 15), .tmp (i + 8)] [.ptr, .i64] .i32 ] ]
    let stmts : List MLIRStmt :=
      [ .ops
          [ .constI64 (.tmp i) 0
          , .cmpi64 (.tmp (i + 1)) .eq (.named "use_stdin") (.tmp i) ]
      , .ifI64 (.tmp (i + 26)) (.tmp (i + 1))
          [ .ops
              [ .constI64 (.tmp (i + 2)) 9223372036854775808
              , .callExtern (.tmp (i + 3)) "ftell" [.named "fp"] [.ptr] .i64
              , .cmpi64 (.tmp (i + 4)) .ugt (.tmp (i + 3)) (.tmp i)
              , .cmpi64 (.tmp (i + 5)) .ult (.tmp (i + 3)) (.tmp (i + 2))
              , .andi1 (.tmp (i + 6)) (.tmp (i + 4)) (.tmp (i + 5)) ]
          , .ifI64 (.tmp (i + 24)) (.tmp (i + 6))
              [ .ops
                  [ .constI32 (.tmp (i + 7)) 2
                  , .callExtern (.tmp (i + 27)) "fseek" [.named "fp", .tmp i, .tmp (i + 7)] [.ptr, .i64, .i32] .i32
                  , .constI32 (.tmp (i + 28)) 0
                  , .cmpi32 (.tmp (i + 29)) .eq (.tmp (i + 27)) (.tmp (i + 28)) ]
              , .ifI64 (.tmp (i + 23)) (.tmp (i + 29))
                  [ .ops
                      [ .callExtern (.tmp (i + 8)) "ftell" [.named "fp"] [.ptr] .i64
                      , .callExtern (.tmp (i + 9)) "fseek" [.named "fp", .tmp (i + 3), .tmp (i + 28)] [.ptr, .i64, .i32] .i32
                      , .cmpi32 (.tmp (i + 10)) .eq (.tmp (i + 9)) (.tmp (i + 28))
                      , .cmpi64 (.tmp (i + 11)) .ult (.tmp (i + 3)) (.tmp (i + 8))
                      , .cmpi64 (.tmp (i + 12)) .ult (.tmp (i + 8)) (.tmp (i + 2))
                      , .andi1 (.tmp (i + 13)) (.tmp (i + 10)) (.tmp (i + 11))
                      , .andi1 (.tmp (i + 14)) (.tmp (i + 13)) (.tmp (i + 12))
                      , .callExtern (.tmp (i + 30)) "fileno" [.named "fp"] [.ptr] .i32
                      , .cmpi32 (.tmp (i + 31)) .slt (.tmp (i + 30)) (.tmp (i + 28)) ]
                  , .ifI64 (.tmp (i + 22)) (.tmp (i + 31))
                      fb fbReg
                      [ .ifI64 (.tmp (i + 32)) (.tmp (i + 14))
                          [ .ops
                              [ .nullPtr (.tmp (i + 33))
                              , .constI32 (.tmp (i + 34)) 1
                              , .callExtern (.tmp (i + 15)) "mmap"
                                  [.tmp (i + 33), .tmp (i + 8), .tmp (i + 34), .tmp (i + 7), .tmp (i + 30), .tmp i]
                                  [.ptr, .i64, .i32, .i32, .i32, .i64] .ptr
                              , .ptrToI64 (.tmp (i + 16)) (.tmp (i + 15))
                              , .constI64 (.tmp (i + 17)) 18446744073709551615
                              , .cmpi64 (.tmp (i + 18)) .ugt (.tmp (i + 16)) (.tmp i)
                              , .cmpi64 (.tmp (i + 19)) .ult (.tmp (i + 16)) (.tmp (i + 17))
                              , .andi1 (.tmp (i + 35)) (.tmp (i + 18)) (.tmp (i + 19)) ]
                          , .ifI64 (.tmp (i + 36)) (.tmp (i + 35))
                              mmapRun (.tmp (i + 20))
                              fb fbReg ]
                          (.tmp (i + 36))
                          fb fbReg ]
                      (.tmp (i + 32)) ]
                  (.tmp (i + 22))
                  fb fbReg ]
              (.tmp (i + 23))
              fb fbReg ]
          (.tmp (i + 24))
          fb fbReg ]
    (stmts, Reg.tmp (i + 26), i + 38)

private def ndAllocInfoBuf : NX :=
  fun i =>
    ([ .ops
        [ .constI64 (.tmp i) NBE_INFO_CAP
        , .constI64 (.tmp (i + 1)) 8
        , .callExtern (.tmp (i + 2)) "calloc" [.tmp i, .tmp (i + 1)] [.i64, .i64] .ptr
        , .constI64 (.tmp (i + 3)) K_NBE_INFO_PTR
        , .gepI64 (.tmp (i + 4)) (.named "st") (.tmp (i + 3))
        , .storePtr (.tmp (i + 2)) (.tmp (i + 4))
        , .nullPtr (.tmp (i + 5))
        , .ptrNe (.tmp (i + 6)) (.tmp (i + 2)) (.tmp (i + 5))
        , .constI64 (.tmp (i + 7)) 1
        , .constI64 (.tmp (i + 8)) 0
        , .selectI64 (.tmp (i + 9)) (.tmp (i + 6)) (.tmp (i + 7)) (.tmp (i + 8)) ] ],
     Reg.tmp (i + 9), i + 10)

private def ndFreeInfoBuf : NX :=
  fun i =>
    ([ .ops
        [ .constI64 (.tmp i) K_NBE_INFO_PTR
        , .gepI64 (.tmp (i + 1)) (.named "st") (.tmp i)
        , .loadPtr (.tmp (i + 2)) (.tmp (i + 1))
        , .nullPtr (.tmp (i + 3))
        , .ptrNe (.tmp (i + 4)) (.tmp (i + 2)) (.tmp (i + 3))
        , .constI64 (.tmp (i + 5)) 0 ]
     , .ifI64 (.tmp (i + 6)) (.tmp (i + 4))
        [ .ops
            [ .callVoidExtern "free" [.tmp (i + 2)] [.ptr]
            , .storePtr (.tmp (i + 3)) (.tmp (i + 1)) ] ]
        (.tmp (i + 5))
        [] (.tmp (i + 5)) ],
     Reg.tmp (i + 6), i + 7)

private def ndParNoteUndeclFn : MLIRFunc :=
  let slot := nv "slot"
  nfunction "tlean_par_note_undecl" ["slot"]
    (nbranch (nlt slot (nc C_CAP))
      (nseq [nput OFF_C_HEIGHT slot (nc 1), nc 1])
      (nc 1))

private def ndParCleanUndeclFn : MLIRFunc :=
  nfunction "tlean_par_clean_undecl" [] (nc 1)

/-- Portable CPU core count on Linux (`sysconf(84)`) and macOS (`sysconf(58)`),
    clamped to `[1, 16]`. -/
private def ndParNThreadsFn : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_par_nthreads"
    params := [(R "st", .ptr)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI32 (R "sc_lin") 84
          , .constI32 (R "sc_mac") 58
          , .constI64 (R "c1") 1
          , .constI64 (R "c16") 16
          , .callExtern (R "n_lin") "sysconf" [R "sc_lin"] [.i32] .i64
          , .cmpi64 (R "lin_bad") .slt (R "n_lin") (R "c1")
          ]
      , .ifI64 (R "n_raw") (R "lin_bad")
          [ .ops [ .callExtern (R "n_mac") "sysconf" [R "sc_mac"] [.i32] .i64 ] ]
          (R "n_mac")
          []
          (R "n_lin")
      , .ops
          [ .cmpi64 (R "too_lo") .slt (R "n_raw") (R "c1")
          , .selectI64 (R "n_lo") (R "too_lo") (R "c1") (R "n_raw")
          , .cmpi64 (R "too_hi") .ugt (R "n_lo") (R "c16")
          , .selectI64 (R "n_clamped") (R "too_hi") (R "c16") (R "n_lo")
          ]
      ]
    retVal := R "n_clamped" }

/-- Sequential fallback checker for a single queued declaration `(cid, e1k, e2k, mode)`. -/
private def ndParCheckOneFbFn : MLIRFunc :=
  let cid := nv "cid"
  let e1k := nv "e1k"
  let e2k := nv "e2k"
  let mode := nv "mode"
  let checkPropFb :=
    nseq
      [ nbind "cloSortU" (nread K_CLO_TYPE_SORT_U)
      , nbranch (nlt (nv "cloSortU") (nc U_CAP))
          (nand
            (nor (nnot (nv "cloSortU"))
              (ncall "tlean_k_u_is_zero" [nv "cloSortU", nc 256]))
            (nnot (nread K_ERR)))
          (nseq
            [ nbind "sort" (ncall "tlean_k_infer_type" [e1k, nc streamTermDepth])
            , nbind "wh" (nbranch (nis (nget OFF_E_TAG (nv "sort")) 1) (nv "sort")
                (ncall "tlean_k_whnf" [nv "sort", nc 256]))
            , nall [nis (nget OFF_E_TAG (nv "wh")) 1,
                nor (nnot (nget OFF_E_A (nv "wh")))
                  (ncall "tlean_k_u_is_zero" [nget OFF_E_A (nv "wh"), nc 256]),
                nnot (nread K_ERR)] ]) ]
  nfunction "tlean_par_check_one_fb" ["cid","e1k","e2k","mode"]
    (nseq
      [ nbind "priorLP" (nread K_LET_PROOF)
      , nset K_LET_PROOF (nis mode 1)
      , ncall "tlean_k_clo_reset" []
      , nbind "bok" (ncall "tlean_k_check_def_bidir" [e1k, e2k, nc streamTermDepth, nc 256])
      , nset K_LET_PROOF (nv "priorLP")
      , nbind "pok" (nbranch (nand (nv "bok") (nnot (nread K_ERR)))
          (nbranch (nis mode 1) checkPropFb (nc 1)) (nc 0))
      , ncall "tlean_nd_release" [cid, nc E_SCRATCH_BASE]
      , nv "pok" ])

/-- Zero-lock strided pthread worker: lazily initializes or reuses private
    `1`-graded linear `nbeState` from `pool[tid]`, checks `i = tid, tid + W, ...`
    read-only against `st` via `tlean_nbe_check_def_local`, and records fallback
    indices into its private `fbBuf`. -/
private def ndParWorkerFn : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_par_worker"
    params := [(R "arg", .ptr)]
    retTy := .ptr
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c9") 9
          , .constI64 (R "c14") 14
          , .constI64 (R "fuel") 4096
          , .nullPtr (R "pnull")
          , .loadPtr (R "st") (R "arg")
          , .gepI64 (R "p_q") (R "arg") (R "c1")
          , .loadPtr (R "q") (R "p_q")
          , .gepI64 (R "p_tid") (R "arg") (R "c2")
          , .loadI64Ptr (R "tid") (R "p_tid")
          , .gepI64 (R "p_w") (R "arg") (R "c3")
          , .loadI64Ptr (R "w") (R "p_w")
          , .gepI64 (R "p_cnt") (R "arg") (R "c4")
          , .loadI64Ptr (R "cnt") (R "p_cnt")
          , .gepI64 (R "p_fb") (R "arg") (R "c5")
          , .loadPtr (R "fb") (R "p_fb")
          , .constI64 (R "off_pool") ndParNbePoolPtr
          , .gepI64 (R "sp") (R "st") (R "off_pool")
          , .loadPtr (R "pool") (R "sp")
          , .gepPtr (R "pslot") (R "pool") (R "tid")
          , .loadPtr (R "nbe0") (R "pslot")
          , .ptrEq (R "need_init") (R "nbe0") (R "pnull")
          ]
      , .ifI64 (R "init_r") (R "need_init")
          [ .ops
              [ .callExtern (R "nbe_new") "tlean_nbe_init_local" [R "st"] [.ptr] .ptr
              , .storePtr (R "nbe_new") (R "pslot")
              ]
          ]
          (R "c0")
          []
          (R "c0")
      , .ops
          [ .loadPtr (R "nbe") (R "pslot")
          , .ptrNe (R "nbe_ok") (R "nbe") (R "pnull")
          ]
      , .ifI64 (R "w_done") (R "nbe_ok")
          [ .whileStmts "pw" [R "tid", R "c0"]
              [R "wi", R "wfb"]
              [ .cmpi64 (R "wgo") .ult (R "wi") (R "cnt") ]
              (R "wgo")
              [R "bi", R "bfb"]
              [ .ops
                  [ .shli64 (R "base") (R "bi") (R "c2")
                  , .addi64 (R "o1") (R "base") (R "c1")
                  , .addi64 (R "o2") (R "base") (R "c2")
                  , .addi64 (R "o3") (R "base") (R "c3")
                  , .gepI64 (R "pe1") (R "q") (R "o1")
                  , .loadI64Ptr (R "e1k") (R "pe1")
                  , .gepI64 (R "pe2") (R "q") (R "o2")
                  , .loadI64Ptr (R "e2k") (R "pe2")
                  , .gepI64 (R "pm") (R "q") (R "o3")
                  , .loadI64Ptr (R "mode") (R "pm")
                  , .callI64 (R "res") "tlean_nbe_check_def_local" [R "st", R "nbe", R "e1k", R "e2k", R "fuel"]
                  , .cmpi64 (R "is_thm") .eq (R "mode") (R "c1")
                  , .cmpi64 (R "res_prop") .eq (R "res") (R "c2")
                  , .cmpi64 (R "res_pos") .ugt (R "res") (R "c0")
                  , .selectI64 (R "acc_i") (R "is_thm") (R "c1") (R "c0")
                  , .cmpi64 (R "need_prop") .eq (R "acc_i") (R "c1")
                  ]
              , .ifI64 (R "nfb") (R "need_prop")
                  [ .ifI64 (R "nfb_p") (R "res_prop")
                      []
                      (R "bfb")
                      [ .ops
                          [ .gepI64 (R "fslot_p") (R "fb") (R "bfb")
                          , .storeI64Ptr (R "bi") (R "fslot_p")
                          , .addi64 (R "bfb1_p") (R "bfb") (R "c1")
                          , .cmpi64 (R "p_is_np") .eq (R "res") (R "c1")
                          ]
                      , .ifI64 (R "bp_r") (R "p_is_np")
                          [ .ops
                              [ .gepI64 (R "bs_np") (R "arg") (R "c14")
                              , .loadI64Ptr (R "bv_np") (R "bs_np")
                              , .addi64 (R "bv_np1") (R "bv_np") (R "c1")
                              , .storeI64Ptr (R "bv_np1") (R "bs_np")
                              ]
                          ]
                          (R "c0")
                          [ .ops
                              [ .callI64 (R "bc_p") "tlean_nbe_last_bail" [R "nbe"]
                              , .cmpi64 (R "bc_p_lo") .ugt (R "bc_p") (R "c0")
                              , .cmpi64 (R "bc_p_hi") .ult (R "bc_p") (R "c9")
                              , .andi1 (R "bc_p_ok") (R "bc_p_lo") (R "bc_p_hi")
                              ]
                          , .ifI64 (R "bpi_r") (R "bc_p_ok")
                              [ .ops
                                  [ .addi64 (R "bi_p") (R "bc_p") (R "c7")
                                  , .gepI64 (R "bs_p") (R "arg") (R "bi_p")
                                  , .loadI64Ptr (R "bv_p") (R "bs_p")
                                  , .addi64 (R "bv_p1") (R "bv_p") (R "c1")
                                  , .storeI64Ptr (R "bv_p1") (R "bs_p")
                                  ]
                              ]
                              (R "c0")
                              []
                              (R "c0")
                          ]
                          (R "bpi_r")
                      ]
                      (R "bfb1_p")
                  ]
                  (R "nfb_p")
                  [ .ifI64 (R "nfb_d") (R "res_pos")
                      []
                      (R "bfb")
                      [ .ops
                          [ .gepI64 (R "fslot_d") (R "fb") (R "bfb")
                          , .storeI64Ptr (R "bi") (R "fslot_d")
                          , .addi64 (R "bfb1_d") (R "bfb") (R "c1")
                          , .callI64 (R "bc_d") "tlean_nbe_last_bail" [R "nbe"]
                          , .cmpi64 (R "bc_d_lo") .ugt (R "bc_d") (R "c0")
                          , .cmpi64 (R "bc_d_hi") .ult (R "bc_d") (R "c9")
                          , .andi1 (R "bc_d_ok") (R "bc_d_lo") (R "bc_d_hi")
                          ]
                      , .ifI64 (R "bdi_r") (R "bc_d_ok")
                          [ .ops
                              [ .addi64 (R "bi_d") (R "bc_d") (R "c7")
                              , .gepI64 (R "bs_d") (R "arg") (R "bi_d")
                              , .loadI64Ptr (R "bv_d") (R "bs_d")
                              , .addi64 (R "bv_d1") (R "bv_d") (R "c1")
                              , .storeI64Ptr (R "bv_d1") (R "bs_d")
                              ]
                          ]
                          (R "c0")
                          []
                          (R "c0")
                      ]
                      (R "bfb1_d")
                  ]
                  (R "nfb_d")
              , .ops [ .addi64 (R "ni") (R "bi") (R "w") ]
              ]
              [R "ni", R "nfb"]
          , .ops
              [ .gepI64 (R "p_fbc") (R "arg") (R "c6")
              , .storeI64Ptr (.proj "pw" 1) (R "p_fbc")
              ]
          ]
          (R "c0")
          [ .ops
              [ .gepI64 (R "p_oom") (R "arg") (R "c7")
              , .storeI64Ptr (R "c1") (R "p_oom")
              ]
          ]
          (R "c1")
      ]
    retVal := R "pnull" }

/-- Flush `cnt` queued declarations in queue `q`: uses `W` zero-lock strided
    pthreads (with reusable per-worker `nbeState` pool) when `cnt >= 8 && W >= 2`,
    falling back to sequential `tlean_par_check_one_fb` only on items not accepted
    by `FlatNbE`. -/
private def ndParFlushQueueFn : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_par_flush_queue"
    params := [(R "st", .ptr), (R "q", .ptr), (R "cnt", .i64), (R "minPar", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI32 (R "rc0") 0
          , .constI64 (R "fuel") 4096
          , .nullPtr (R "pnull")
          , .constI64 (R "off_w") ndParNThreads
          , .gepI64 (R "sw") (R "st") (R "off_w")
          , .loadI64Ptr (R "w0") (R "sw")
          , .cmpi64 (R "w_gt") .ugt (R "w0") (R "cnt")
          , .selectI64 (R "w") (R "w_gt") (R "cnt") (R "w0")
          , .cmpi64 (R "has_work") .ugt (R "cnt") (R "c0")
          , .ptrNe (R "q_ok") (R "q") (R "pnull")
          , .andi1 (R "do_work") (R "has_work") (R "q_ok")
          ]
      , .ifI64 (R "flush_ok") (R "do_work")
          [ .ops
              [ .constI64 (R "off_sq") ndParStatQueued
              , .gepI64 (R "p_sq") (R "st") (R "off_sq")
              , .loadI64Ptr (R "old_sq") (R "p_sq")
              , .addi64 (R "new_sq") (R "old_sq") (R "cnt")
              , .storeI64Ptr (R "new_sq") (R "p_sq")
              , .constI64 (R "off_sfl") ndParStatFlushes
              , .gepI64 (R "p_sfl") (R "st") (R "off_sfl")
              , .loadI64Ptr (R "old_sfl") (R "p_sfl")
              , .addi64 (R "new_sfl") (R "old_sfl") (R "c1")
              , .storeI64Ptr (R "new_sfl") (R "p_sfl")
              , .cmpi64 (R "ge16") .ult (R "cnt") (R "minPar")
              , .cmpi64 (R "ge2w") .ugt (R "w") (R "c1")
              , .selectI64 (R "par_ok_i") (R "ge16") (R "c0") (R "c1")
              , .cmpi64 (R "par_ge") .eq (R "par_ok_i") (R "c1")
              , .andi1 (R "use_par") (R "par_ge") (R "ge2w")
              ]
          , .ifI64 (R "all_ok") (R "use_par")
              [ .ops
                  [ .callExtern (R "thrs") "calloc" [R "w", R "c8"] [.i64, .i64] .ptr
                  , .constI64 (R "c16_w") 16
                  , .mulI64 (R "wctx_words") (R "w") (R "c16_w")
                  , .callExtern (R "wctxs") "calloc" [R "wctx_words", R "c8"] [.i64, .i64] .ptr
                  , .constI64 (R "c16_attr") 16
                  , .constI64 (R "stk8m") 8388608
                  , .callExtern (R "pattr") "calloc" [R "c16_attr", R "c8"] [.i64, .i64] .ptr
                  , .callExtern (R "ai_rc") "pthread_attr_init" [R "pattr"] [.ptr] .i32
                  , .callExtern (R "as_rc") "pthread_attr_setstacksize" [R "pattr", R "stk8m"] [.ptr, .i64] .i32
                  , .divui64 (R "fb_q") (R "cnt") (R "w")
                  , .addi64 (R "fb_cap") (R "fb_q") (R "c2")
                  , .funcPtr (R "wfn") "tlean_par_worker"
                  ]
              , .whileStmts "spw" [R "c0"]
                  [R "si"]
                  [ .cmpi64 (R "sgo") .ult (R "si") (R "w") ]
                  (R "sgo")
                  [R "tid"]
                  [ .ops
                      [ .mulI64 (R "wbase") (R "tid") (R "c16_w")
                      , .gepI64 (R "ctx") (R "wctxs") (R "wbase")
                      , .callExtern (R "fb") "calloc" [R "fb_cap", R "c8"] [.i64, .i64] .ptr
                      , .storePtr (R "st") (R "ctx")
                      , .gepI64 (R "c_q") (R "ctx") (R "c1")
                      , .storePtr (R "q") (R "c_q")
                      , .gepI64 (R "c_tid") (R "ctx") (R "c2")
                      , .storeI64Ptr (R "tid") (R "c_tid")
                      , .gepI64 (R "c_w") (R "ctx") (R "c3")
                      , .storeI64Ptr (R "w") (R "c_w")
                      , .gepI64 (R "c_cnt") (R "ctx") (R "c4")
                      , .storeI64Ptr (R "cnt") (R "c_cnt")
                      , .gepI64 (R "c_fb") (R "ctx") (R "c5")
                      , .storePtr (R "fb") (R "c_fb")
                      , .gepI64 (R "c_oom") (R "ctx") (R "c7")
                      , .ptrEq (R "fb_null") (R "fb") (R "pnull")
                      , .cmpi64 (R "is_bg") .ugt (R "tid") (R "c0")
                      ]
                  , .ifI64 (R "sp_res") (R "fb_null")
                      [ .ops [ .storeI64Ptr (R "c2") (R "c_oom") ] ]
                      (R "c0")
                      [ .ifI64 (R "bg_res") (R "is_bg")
                          [ .ops
                              [ .gepI64 (R "thr_slot") (R "thrs") (R "tid")
                              , .callExtern (R "prc") "pthread_create"
                                  [R "thr_slot", R "pattr", R "wfn", R "ctx"]
                                  [.ptr, .ptr, .ptr, .ptr] .i32
                              , .cmpi32 (R "p_fail") .eq (R "prc") (R "rc0")
                              ]
                          , .ifI64 (R "pf_r") (R "p_fail")
                              []
                              (R "c0")
                              [ .ops [ .storeI64Ptr (R "c2") (R "c_oom") ] ]
                              (R "c1")
                          ]
                          (R "pf_r")
                          []
                          (R "c0")
                      ]
                      (R "bg_res")
                  , .ops [ .addi64 (R "ntid") (R "tid") (R "c1") ]
                  ]
                  [R "ntid"]
              , .ops [ .callExtern (R "w0_ret") "tlean_par_worker" [R "wctxs"] [.ptr] .ptr ]
              , .whileStmts "jnw" [R "c1"]
                  [R "ji"]
                  [ .cmpi64 (R "jgo") .ult (R "ji") (R "w") ]
                  (R "jgo")
                  [R "jtid"]
                  [ .ops
                      [ .mulI64 (R "jbase") (R "jtid") (R "c16_w")
                      , .gepI64 (R "jctx") (R "wctxs") (R "jbase")
                      , .gepI64 (R "j_oom") (R "jctx") (R "c7")
                      , .loadI64Ptr (R "oom_v") (R "j_oom")
                      , .cmpi64 (R "was_spawned") .ult (R "oom_v") (R "c2")
                      ]
                  , .ifI64 (R "jn_r") (R "was_spawned")
                      [ .ops
                          [ .gepI64 (R "jthr_p") (R "thrs") (R "jtid")
                          , .loadI64Ptr (R "jthr") (R "jthr_p")
                          , .callExtern (R "jrc") "pthread_join" [R "jthr", R "pnull"] [.i64, .ptr] .i32
                          ]
                      ]
                      (R "c0")
                      []
                      (R "c0")
                  , .ops [ .addi64 (R "njtid") (R "jtid") (R "c1") ]
                  ]
                  [R "njtid"]
              , .whileStmts "fbw" [R "c0", R "c1"]
                  [R "fi", R "fok"]
                  [ .cmpi64 (R "fgo") .ult (R "fi") (R "w") ]
                  (R "fgo")
                  [R "ftid", R "cur_ok"]
                  [ .ops
                      [ .mulI64 (R "fbase") (R "ftid") (R "c16_w")
                      , .gepI64 (R "fctx") (R "wctxs") (R "fbase")
                      , .gepI64 (R "f_fb") (R "fctx") (R "c5")
                      , .loadPtr (R "ffb") (R "f_fb")
                      , .gepI64 (R "f_fbc") (R "fctx") (R "c6")
                      , .loadI64Ptr (R "ffbc") (R "f_fbc")
                      , .gepI64 (R "f_oom") (R "fctx") (R "c7")
                      , .loadI64Ptr (R "foom") (R "f_oom")
                      , .cmpi64 (R "had_oom") .ugt (R "foom") (R "c0")
                      ]
                  , .whileStmts "agb" [R "c0"]
                      [R "abi"]
                      [ .cmpi64 (R "ago") .ult (R "abi") (R "c8") ]
                      (R "ago")
                      [R "bk"]
                      [ .ops
                          [ .addi64 (R "wb_off") (R "bk") (R "c8")
                          , .gepI64 (R "p_wb") (R "fctx") (R "wb_off")
                          , .loadI64Ptr (R "wb_v") (R "p_wb")
                          , .constI64 (R "st_bb") ndParStatBailBase
                          , .addi64 (R "st_bi") (R "st_bb") (R "bk")
                          , .gepI64 (R "p_sb") (R "st") (R "st_bi")
                          , .loadI64Ptr (R "sb_old") (R "p_sb")
                          , .addi64 (R "sb_new") (R "sb_old") (R "wb_v")
                          , .storeI64Ptr (R "sb_new") (R "p_sb")
                          , .addi64 (R "nbk") (R "bk") (R "c1")
                          ]
                      ]
                      [R "nbk"]
                  , .ifI64 (R "next_ok") (R "had_oom")
                      [ .whileStmts "fboom" [R "ftid", R "cur_ok"]
                          [R "oi", R "ook"]
                          [ .cmpi64 (R "ol") .ult (R "oi") (R "cnt")
                          , .cmpi64 (R "oo") .eq (R "ook") (R "c1")
                          , .andi1 (R "ogo") (R "ol") (R "oo")
                          ]
                          (R "ogo")
                          [R "bi", R "bok"]
                          [ .ops
                              [ .shli64 (R "qb") (R "bi") (R "c2")
                              , .gepI64 (R "p0") (R "q") (R "qb")
                              , .loadI64Ptr (R "ocid") (R "p0")
                              , .addi64 (R "qb1") (R "qb") (R "c1")
                              , .gepI64 (R "p1") (R "q") (R "qb1")
                              , .loadI64Ptr (R "oe1") (R "p1")
                              , .addi64 (R "qb2") (R "qb") (R "c2")
                              , .gepI64 (R "p2") (R "q") (R "qb2")
                              , .loadI64Ptr (R "oe2") (R "p2")
                              , .addi64 (R "qb3") (R "qb") (R "c3")
                              , .gepI64 (R "p3") (R "q") (R "qb3")
                              , .loadI64Ptr (R "om") (R "p3")
                              , .callI64 (R "ores") "tlean_par_check_one_fb" [R "st", R "ocid", R "oe1", R "oe2", R "om"]
                              , .addi64 (R "nbi") (R "bi") (R "w")
                              ]
                          ]
                          [R "nbi", R "ores"]
                      ]
                      (.proj "fboom" 1)
                      [ .ops
                          [ .constI64 (R "off_sfb") ndParStatFallback
                          , .gepI64 (R "p_sfb") (R "st") (R "off_sfb")
                          , .loadI64Ptr (R "old_sfb") (R "p_sfb")
                          , .addi64 (R "new_sfb") (R "old_sfb") (R "ffbc")
                          , .storeI64Ptr (R "new_sfb") (R "p_sfb")
                          ]
                      , .whileStmts "fblist" [R "c0", R "cur_ok"]
                          [R "li", R "lok"]
                          [ .cmpi64 (R "ll") .ult (R "li") (R "ffbc")
                          , .cmpi64 (R "lo") .eq (R "lok") (R "c1")
                          , .andi1 (R "lgo") (R "ll") (R "lo")
                          ]
                          (R "lgo")
                          [R "ki", R "kok"]
                          [ .ops
                              [ .gepI64 (R "pk") (R "ffb") (R "ki")
                              , .loadI64Ptr (R "idx") (R "pk")
                              , .shli64 (R "qb") (R "idx") (R "c2")
                              , .gepI64 (R "p0") (R "q") (R "qb")
                              , .loadI64Ptr (R "fcid") (R "p0")
                              , .addi64 (R "qb1") (R "qb") (R "c1")
                              , .gepI64 (R "p1") (R "q") (R "qb1")
                              , .loadI64Ptr (R "fe1") (R "p1")
                              , .addi64 (R "qb2") (R "qb") (R "c2")
                              , .gepI64 (R "p2") (R "q") (R "qb2")
                              , .loadI64Ptr (R "fe2") (R "p2")
                              , .addi64 (R "qb3") (R "qb") (R "c3")
                              , .gepI64 (R "p3") (R "q") (R "qb3")
                              , .loadI64Ptr (R "fm") (R "p3")
                              , .callI64 (R "fres") "tlean_par_check_one_fb" [R "st", R "fcid", R "fe1", R "fe2", R "fm"]
                              , .addi64 (R "nki") (R "ki") (R "c1")
                              ]
                          ]
                          [R "nki", R "fres"]
                      ]
                      (.proj "fblist" 1)
                  , .ops [ .ptrNe (R "fb_nn") (R "ffb") (R "pnull") ]
                  , .ifI64 (R "fr_fb") (R "fb_nn")
                      [ .ops [ .callVoidExtern "free" [R "ffb"] [.ptr] ] ]
                      (R "c0")
                      []
                      (R "c0")
                  , .ops [ .addi64 (R "nftid") (R "ftid") (R "c1") ]
                  ]
                  [R "nftid", R "next_ok"]
              , .ops
                  [ .callExtern (R "ad_rc") "pthread_attr_destroy" [R "pattr"] [.ptr] .i32
                  , .callVoidExtern "free" [R "pattr"] [.ptr]
                  , .callVoidExtern "free" [R "wctxs"] [.ptr]
                  , .callVoidExtern "free" [R "thrs"] [.ptr]
                  ]
              ]
              (.proj "fbw" 1)
              [ .whileStmts "seqw" [R "c0", R "c1"]
                  [R "qi", R "qok"]
                  [ .cmpi64 (R "ql") .ult (R "qi") (R "cnt")
                  , .cmpi64 (R "qo") .eq (R "qok") (R "c1")
                  , .andi1 (R "qgo") (R "ql") (R "qo")
                  ]
                  (R "qgo")
                  [R "si2", R "sok2"]
                  [ .ops
                      [ .shli64 (R "qb") (R "si2") (R "c2")
                      , .gepI64 (R "p0") (R "q") (R "qb")
                      , .loadI64Ptr (R "scid") (R "p0")
                      , .addi64 (R "qb1") (R "qb") (R "c1")
                      , .gepI64 (R "p1") (R "q") (R "qb1")
                      , .loadI64Ptr (R "se1") (R "p1")
                      , .addi64 (R "qb2") (R "qb") (R "c2")
                      , .gepI64 (R "p2") (R "q") (R "qb2")
                      , .loadI64Ptr (R "se2") (R "p2")
                      , .addi64 (R "qb3") (R "qb") (R "c3")
                      , .gepI64 (R "p3") (R "q") (R "qb3")
                      , .loadI64Ptr (R "sm") (R "p3")
                      , .callI64 (R "nbe_r") "tlean_nbe_check_def" [R "st", R "se1", R "se2", R "fuel"]
                      , .cmpi64 (R "nbe_acc") .eq (R "nbe_r") (R "c1")
                      , .cmpi64 (R "sm_thm") .eq (R "sm") (R "c1")
                      , .constI64 (R "off_su") K_CLO_TYPE_SORT_U
                      , .gepI64 (R "p_su") (R "st") (R "off_su")
                      , .loadI64Ptr (R "su_v") (R "p_su")
                      , .cmpi64 (R "su_z") .eq (R "su_v") (R "c0")
                      , .selectI64 (R "need_z") (R "sm_thm") (R "c1") (R "c0")
                      , .cmpi64 (R "is_t") .eq (R "need_z") (R "c1")
                      ]
                  , .ifI64 (R "s_acc") (R "nbe_acc")
                      [ .ifI64 (R "s_prop") (R "is_t")
                          [ .ifI64 (R "sp_ok") (R "su_z")
                              []
                              (R "c1")
                              [ .ops
                                  [ .constI64 (R "off_sfb1") ndParStatFallback
                                  , .gepI64 (R "p_sfb1") (R "st") (R "off_sfb1")
                                  , .loadI64Ptr (R "old_sfb1") (R "p_sfb1")
                                  , .addi64 (R "new_sfb1") (R "old_sfb1") (R "c1")
                                  , .storeI64Ptr (R "new_sfb1") (R "p_sfb1")
                                  , .callI64 (R "sp_fb") "tlean_par_check_one_fb" [R "st", R "scid", R "se1", R "se2", R "sm"]
                                  ] ]
                              (R "sp_fb")
                          ]
                          (R "sp_ok")
                          []
                          (R "c1")
                      ]
                      (R "s_prop")
                      [ .ops
                          [ .constI64 (R "off_sfb2") ndParStatFallback
                          , .gepI64 (R "p_sfb2") (R "st") (R "off_sfb2")
                          , .loadI64Ptr (R "old_sfb2") (R "p_sfb2")
                          , .addi64 (R "new_sfb2") (R "old_sfb2") (R "c1")
                          , .storeI64Ptr (R "new_sfb2") (R "p_sfb2")
                          , .callI64 (R "s_fb") "tlean_par_check_one_fb" [R "st", R "scid", R "se1", R "se2", R "sm"]
                          ] ]
                      (R "s_fb")
                  , .ops [ .addi64 (R "nsi2") (R "si2") (R "c1") ]
                  ]
                  [R "nsi2", R "s_acc"]
              ]
              (.proj "seqw" 1)
          , .ops [ .cmpi64 (R "failed") .eq (R "all_ok") (R "c0") ]
          , .ifI64 (R "fin") (R "failed")
              [ .ops
                  [ .constI64 (R "off_fail") ndFailed
                  , .gepI64 (R "p_fail") (R "st") (R "off_fail")
                  , .storeI64Ptr (R "c1") (R "p_fail")
                  ]
              ]
              (R "c0")
              []
              (R "c1")
          ]
          (R "fin")
          []
          (R "c1")
      ]
    retVal := R "flush_ok" }

private def ndParFlushFn : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_par_flush"
    params := [(R "st", .ptr)]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .constI64 (R "min64") 64
      , .constI64 (R "off_q") ndParQueuePtr
      , .gepI64 (R "sq") (R "st") (R "off_q")
      , .loadPtr (R "q") (R "sq")
      , .constI64 (R "off_len") ndParQueueLen
      , .gepI64 (R "slen") (R "st") (R "off_len")
      , .loadI64Ptr (R "cnt") (R "slen")
      , .storeI64Ptr (R "c0") (R "slen")
      , .callI64 (R "rc") "tlean_par_flush_queue" [R "st", R "q", R "cnt", R "min64"]
      ]
    retVal := R "rc" }

private def ndParFlushThmsFn : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_par_flush_thms"
    params := [(R "st", .ptr)]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .constI64 (R "min8") 8
      , .constI64 (R "off_q") ndThmQueuePtr
      , .gepI64 (R "sq") (R "st") (R "off_q")
      , .loadPtr (R "q") (R "sq")
      , .constI64 (R "off_len") ndThmQueueLen
      , .gepI64 (R "slen") (R "st") (R "off_len")
      , .loadI64Ptr (R "cnt") (R "slen")
      , .storeI64Ptr (R "c0") (R "slen")
      , .callI64 (R "rc") "tlean_par_flush_queue" [R "st", R "q", R "cnt", R "min8"]
      ]
    retVal := R "rc" }

private def ndParEnqueueThmFn : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_par_enqueue_thm"
    params := [(R "st", .ptr), (R "cid", .i64), (R "e1k", .i64), (R "e2k", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "cap") THM_Q_CAP
          , .constI64 (R "off_q") ndThmQueuePtr
          , .gepI64 (R "sq") (R "st") (R "off_q")
          , .loadPtr (R "q") (R "sq")
          , .constI64 (R "off_len") ndThmQueueLen
          , .gepI64 (R "slen") (R "st") (R "off_len")
          , .loadI64Ptr (R "len") (R "slen")
          , .shli64 (R "base") (R "len") (R "c2")
          , .gepI64 (R "p0") (R "q") (R "base")
          , .storeI64Ptr (R "cid") (R "p0")
          , .addi64 (R "b1") (R "base") (R "c1")
          , .gepI64 (R "p1") (R "q") (R "b1")
          , .storeI64Ptr (R "e1k") (R "p1")
          , .addi64 (R "b2") (R "base") (R "c2")
          , .gepI64 (R "p2") (R "q") (R "b2")
          , .storeI64Ptr (R "e2k") (R "p2")
          , .addi64 (R "b3") (R "base") (R "c3")
          , .gepI64 (R "p3") (R "q") (R "b3")
          , .storeI64Ptr (R "c1") (R "p3")
          , .addi64 (R "nlen") (R "len") (R "c1")
          , .storeI64Ptr (R "nlen") (R "slen")
          , .cmpi64 (R "full") .ugt (R "nlen") (R "cap")
          , .cmpi64 (R "at_cap") .eq (R "nlen") (R "cap")
          , .ori1 (R "need_fl") (R "full") (R "at_cap")
          ]
      , .ifI64 (R "res") (R "need_fl")
          [ .ops [ .callI64 (R "fl") "tlean_par_flush_thms" [R "st"] ] ]
          (R "fl")
          []
          (R "c1")
      ]
    retVal := R "res" }

private def ndParEnqueueFn : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_par_enqueue"
    params := [(R "st", .ptr), (R "cid", .i64), (R "e1k", .i64), (R "e2k", .i64), (R "mode", .i64)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "cap") PAR_Q_CAP
          , .constI64 (R "off_q") ndParQueuePtr
          , .gepI64 (R "sq") (R "st") (R "off_q")
          , .loadPtr (R "q") (R "sq")
          , .constI64 (R "off_len") ndParQueueLen
          , .gepI64 (R "slen") (R "st") (R "off_len")
          , .loadI64Ptr (R "len") (R "slen")
          , .shli64 (R "base") (R "len") (R "c2")
          , .gepI64 (R "p0") (R "q") (R "base")
          , .storeI64Ptr (R "cid") (R "p0")
          , .addi64 (R "b1") (R "base") (R "c1")
          , .gepI64 (R "p1") (R "q") (R "b1")
          , .storeI64Ptr (R "e1k") (R "p1")
          , .addi64 (R "b2") (R "base") (R "c2")
          , .gepI64 (R "p2") (R "q") (R "b2")
          , .storeI64Ptr (R "e2k") (R "p2")
          , .addi64 (R "b3") (R "base") (R "c3")
          , .gepI64 (R "p3") (R "q") (R "b3")
          , .storeI64Ptr (R "mode") (R "p3")
          , .addi64 (R "nlen") (R "len") (R "c1")
          , .storeI64Ptr (R "nlen") (R "slen")
          , .cmpi64 (R "full") .ugt (R "nlen") (R "cap")
          , .cmpi64 (R "at_cap") .eq (R "nlen") (R "cap")
          , .ori1 (R "need_fl") (R "full") (R "at_cap")
          ]
      , .ifI64 (R "res") (R "need_fl")
          [ .ops [ .callI64 (R "fl") "tlean_par_flush" [R "st"] ] ]
          (R "fl")
          []
          (R "c1")
      ]
    retVal := R "res" }

private def ndAllocParQueue : NX :=
  fun i =>
    ([ .ops
        [ .constI64 (.tmp i) (PAR_Q_CAP * 4)
        , .constI64 (.tmp (i + 1)) 8
        , .callExtern (.tmp (i + 2)) "calloc" [.tmp i, .tmp (i + 1)] [.i64, .i64] .ptr
        , .constI64 (.tmp (i + 3)) ndParQueuePtr
        , .gepI64 (.tmp (i + 4)) (.named "st") (.tmp (i + 3))
        , .storePtr (.tmp (i + 2)) (.tmp (i + 4))
        , .constI64 (.tmp (i + 5)) (THM_Q_CAP * 4)
        , .callExtern (.tmp (i + 6)) "calloc" [.tmp (i + 5), .tmp (i + 1)] [.i64, .i64] .ptr
        , .constI64 (.tmp (i + 7)) ndThmQueuePtr
        , .gepI64 (.tmp (i + 8)) (.named "st") (.tmp (i + 7))
        , .storePtr (.tmp (i + 6)) (.tmp (i + 8))
        , .constI64 (.tmp (i + 9)) 16
        , .callExtern (.tmp (i + 10)) "calloc" [.tmp (i + 9), .tmp (i + 1)] [.i64, .i64] .ptr
        , .constI64 (.tmp (i + 11)) ndParNbePoolPtr
        , .gepI64 (.tmp (i + 12)) (.named "st") (.tmp (i + 11))
        , .storePtr (.tmp (i + 10)) (.tmp (i + 12))
        , .nullPtr (.tmp (i + 13))
        , .ptrNe (.tmp (i + 14)) (.tmp (i + 2)) (.tmp (i + 13))
        , .ptrNe (.tmp (i + 15)) (.tmp (i + 6)) (.tmp (i + 13))
        , .ptrNe (.tmp (i + 16)) (.tmp (i + 10)) (.tmp (i + 13))
        , .andi1 (.tmp (i + 17)) (.tmp (i + 14)) (.tmp (i + 15))
        , .andi1 (.tmp (i + 18)) (.tmp (i + 17)) (.tmp (i + 16))
        , .constI64 (.tmp (i + 19)) 1
        , .constI64 (.tmp (i + 20)) 0
        , .selectI64 (.tmp (i + 21)) (.tmp (i + 18)) (.tmp (i + 19)) (.tmp (i + 20)) ] ],
     Reg.tmp (i + 21), i + 22)

private def ndParFreeResourcesFn : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_par_free_resources"
    params := [(R "st", .ptr)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c16") 16
          , .nullPtr (R "pnull")
          , .constI64 (R "off_pool") ndParNbePoolPtr
          , .gepI64 (R "sp") (R "st") (R "off_pool")
          , .loadPtr (R "pool") (R "sp")
          , .ptrNe (R "pool_ok") (R "pool") (R "pnull")
          ]
      , .ifI64 (R "fp_r") (R "pool_ok")
          [ .whileStmts "fpw" [R "c0"]
              [R "fi"]
              [ .cmpi64 (R "fgo") .ult (R "fi") (R "c16") ]
              (R "fgo")
              [R "idx"]
              [ .ops
                  [ .gepPtr (R "slot") (R "pool") (R "idx")
                  , .loadPtr (R "nbe") (R "slot")
                  , .ptrNe (R "nbe_ok") (R "nbe") (R "pnull")
                  ]
              , .ifI64 (R "fn_r") (R "nbe_ok")
                  [ .ops [ .callI64 (R "fr") "tlean_nbe_free_local" [R "nbe"] ] ]
                  (R "c0")
                  []
                  (R "c0")
              , .ops [ .addi64 (R "nidx") (R "idx") (R "c1") ]
              ]
              [R "nidx"]
          , .ops
              [ .callVoidExtern "free" [R "pool"] [.ptr]
              , .storePtr (R "pnull") (R "sp")
              ]
          ]
          (R "c0")
          []
          (R "c0")
      , .ops
          [ .constI64 (R "off_q") ndParQueuePtr
          , .gepI64 (R "sq") (R "st") (R "off_q")
          , .loadPtr (R "q") (R "sq")
          , .ptrNe (R "q_ok") (R "q") (R "pnull")
          ]
      , .ifI64 (R "fq_r") (R "q_ok")
          [ .ops
              [ .callVoidExtern "free" [R "q"] [.ptr]
              , .storePtr (R "pnull") (R "sq")
              ]
          ]
          (R "c0")
          []
          (R "c0")
      , .ops
          [ .constI64 (R "off_tq") ndThmQueuePtr
          , .gepI64 (R "stq") (R "st") (R "off_tq")
          , .loadPtr (R "tq") (R "stq")
          , .ptrNe (R "tq_ok") (R "tq") (R "pnull")
          ]
      , .ifI64 (R "ftq_r") (R "tq_ok")
          [ .ops
              [ .callVoidExtern "free" [R "tq"] [.ptr]
              , .storePtr (R "pnull") (R "stq")
              ]
          ]
          (R "c0")
          []
          (R "c0")
      ]
    retVal := R "c0" }

private def ndParReportStatsFn : MLIRFunc :=
  let R := Reg.named
  { name := "tlean_par_report_stats"
    params := [(R "st", .ptr)]
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "nl") 10
          , .addrOf (R "env_k") "ndEnvParStats"
          , .callExtern (R "env_v") "getenv" [R "env_k"] [.ptr] .ptr
          , .nullPtr (R "pnull")
          , .ptrNe (R "do_rep") (R "env_v") (R "pnull")
          ]
      , .ifI64 (R "rep_r") (R "do_rep")
          [ .ops
              [ .constI64 (R "off_q") ndParStatQueued
              , .gepI64 (R "p_q") (R "st") (R "off_q")
              , .loadI64Ptr (R "vq") (R "p_q")
              , .constI64 (R "off_fb") ndParStatFallback
              , .gepI64 (R "p_fb") (R "st") (R "off_fb")
              , .loadI64Ptr (R "vfb") (R "p_fb")
              , .constI64 (R "off_fl") ndParStatFlushes
              , .gepI64 (R "p_fl") (R "st") (R "off_fl")
              , .loadI64Ptr (R "vfl") (R "p_fl")
              , .cmpi64 (R "q_ge") .ult (R "vq") (R "vfb")
              , .subi64 (R "vacc0") (R "vq") (R "vfb")
              , .selectI64 (R "vacc") (R "q_ge") (R "c0") (R "vacc0")
              , .addrOf (R "s0") "ndParStatPfx"
              , .callI64 (R "o1") "tlean_trace_put_str" [R "st", R "c0", R "s0"]
              , .callI64 (R "o2") "tlean_trace_put_u64" [R "st", R "o1", R "vq"]
              , .addrOf (R "s1") "ndParStatAcc"
              , .callI64 (R "o3") "tlean_trace_put_str" [R "st", R "o2", R "s1"]
              , .callI64 (R "o4") "tlean_trace_put_u64" [R "st", R "o3", R "vacc"]
              , .addrOf (R "s2") "ndParStatFb"
              , .callI64 (R "o5") "tlean_trace_put_str" [R "st", R "o4", R "s2"]
              , .callI64 (R "o6") "tlean_trace_put_u64" [R "st", R "o5", R "vfb"]
              , .addrOf (R "s3") "ndParStatFl"
              , .callI64 (R "o7") "tlean_trace_put_str" [R "st", R "o6", R "s3"]
              , .callI64 (R "o8") "tlean_trace_put_u64" [R "st", R "o7", R "vfl"]
              , .callI64 (R "o9") "tlean_trace_put_byte" [R "st", R "o8", R "nl"]
              , .callI64 (R "o10") "tlean_trace_flush" [R "st", R "o9"]
              , .constI64 (R "off_b0") ndParStatBailBase
              , .gepI64 (R "p_b0") (R "st") (R "off_b0")
              , .loadI64Ptr (R "vb0") (R "p_b0")
              , .constI64 (R "off_b1") (ndParStatBailBase + 1)
              , .gepI64 (R "p_b1") (R "st") (R "off_b1")
              , .loadI64Ptr (R "vb1") (R "p_b1")
              , .constI64 (R "off_b2") (ndParStatBailBase + 2)
              , .gepI64 (R "p_b2") (R "st") (R "off_b2")
              , .loadI64Ptr (R "vb2") (R "p_b2")
              , .constI64 (R "off_b3") (ndParStatBailBase + 3)
              , .gepI64 (R "p_b3") (R "st") (R "off_b3")
              , .loadI64Ptr (R "vb3") (R "p_b3")
              , .constI64 (R "off_b4") (ndParStatBailBase + 4)
              , .gepI64 (R "p_b4") (R "st") (R "off_b4")
              , .loadI64Ptr (R "vb4") (R "p_b4")
              , .constI64 (R "off_b5") (ndParStatBailBase + 5)
              , .gepI64 (R "p_b5") (R "st") (R "off_b5")
              , .loadI64Ptr (R "vb5") (R "p_b5")
              , .constI64 (R "off_b6") (ndParStatBailBase + 6)
              , .gepI64 (R "p_b6") (R "st") (R "off_b6")
              , .loadI64Ptr (R "vb6") (R "p_b6")
              , .constI64 (R "off_b7") (ndParStatBailBase + 7)
              , .gepI64 (R "p_b7") (R "st") (R "off_b7")
              , .loadI64Ptr (R "vb7") (R "p_b7")
              , .addrOf (R "bs0") "ndParBail0"
              , .callI64 (R "bo1") "tlean_trace_put_str" [R "st", R "c0", R "bs0"]
              , .callI64 (R "bo2") "tlean_trace_put_u64" [R "st", R "bo1", R "vb0"]
              , .addrOf (R "bs1") "ndParBail1"
              , .callI64 (R "bo3") "tlean_trace_put_str" [R "st", R "bo2", R "bs1"]
              , .callI64 (R "bo4") "tlean_trace_put_u64" [R "st", R "bo3", R "vb1"]
              , .addrOf (R "bs2") "ndParBail2"
              , .callI64 (R "bo5") "tlean_trace_put_str" [R "st", R "bo4", R "bs2"]
              , .callI64 (R "bo6") "tlean_trace_put_u64" [R "st", R "bo5", R "vb2"]
              , .addrOf (R "bs3") "ndParBail3"
              , .callI64 (R "bo7") "tlean_trace_put_str" [R "st", R "bo6", R "bs3"]
              , .callI64 (R "bo8") "tlean_trace_put_u64" [R "st", R "bo7", R "vb3"]
              , .addrOf (R "bs4") "ndParBail4"
              , .callI64 (R "bo9") "tlean_trace_put_str" [R "st", R "bo8", R "bs4"]
              , .callI64 (R "bo10") "tlean_trace_put_u64" [R "st", R "bo9", R "vb4"]
              , .addrOf (R "bs5") "ndParBail5"
              , .callI64 (R "bo11") "tlean_trace_put_str" [R "st", R "bo10", R "bs5"]
              , .callI64 (R "bo12") "tlean_trace_put_u64" [R "st", R "bo11", R "vb5"]
              , .addrOf (R "bs6") "ndParBail6"
              , .callI64 (R "bo13") "tlean_trace_put_str" [R "st", R "bo12", R "bs6"]
              , .callI64 (R "bo14") "tlean_trace_put_u64" [R "st", R "bo13", R "vb6"]
              , .addrOf (R "bs7") "ndParBail7"
              , .callI64 (R "bo15") "tlean_trace_put_str" [R "st", R "bo14", R "bs7"]
              , .callI64 (R "bo16") "tlean_trace_put_u64" [R "st", R "bo15", R "vb7"]
              , .callI64 (R "bo17") "tlean_trace_put_byte" [R "st", R "bo16", R "nl"]
              , .callI64 (R "bo18") "tlean_trace_flush" [R "st", R "bo17"]
              ]
          ]
          (R "c0")
          []
          (R "c0")
      ]
    retVal := R "c0" }

private def ndFreeParQueue : NX := ncall "tlean_par_free_resources" []

private def ndReadStream : MLIRFunc :=
  let body := nseq
    [ ncall "tlean_nd_sparse" []
    , nset K_EXPORT_MASK (nc (ndMemoSmall - 1))
    , nset K_COMMIT_NEXT (nc 1)
    , nset K_ENEXT (nc E_SCRATCH_BASE)
    , nset K_COMMITTED_MARK (nc E_SCRATCH_BASE)
    , nset ndIeDirect (nc 1)
    , nset ndAuxCommitNext (nc ndAuxCommitBase)
    , nset ndCommitLimit (nc ndAuxCommitBase)
    , nset ndScopeEmpty (nc 0)
    , nset ndNextScopeId (nc 0)
    , nset ndScopeCacheNext (nc 0)
    , nset ndParQueueLen (nc 0)
    , nset ndThmQueueLen (nc 0)
    , nset ndParStatQueued (nc 0)
    , nset ndParStatFallback (nc 0)
    , nset ndParStatFlushes (nc 0)
    , nset ndParStatBailBase (nc 0)
    , nset (ndParStatBailBase + 1) (nc 0)
    , nset (ndParStatBailBase + 2) (nc 0)
    , nset (ndParStatBailBase + 3) (nc 0)
    , nset (ndParStatBailBase + 4) (nc 0)
    , nset (ndParStatBailBase + 5) (nc 0)
    , nset (ndParStatBailBase + 6) (nc 0)
    , nset (ndParStatBailBase + 7) (nc 0)
    , nset ndParUndeclCnt (nc 0)
    , nset ndParUndeclOverflow (nc 0)
    , nset ndParNThreads (ncall "tlean_par_nthreads" [])
    , nrequire ndAllocParQueue
    , nrequire ndAllocInfoBuf
    , nrequire (ncall "tlean_nbe_init" [])
    , nbind "atLine" (nbranch nok ndRunStream (nc 0))
    , nbranch nok (ncall "tlean_par_flush" []) (nc 0)
    , nbranch nok (ncall "tlean_par_flush_thms" []) (nc 0)
    , ncall "tlean_par_report_stats" []
    , nbranch (nand nok (nlt (nc 0) (nread ndPendingCopies)))
        (nrequire (ncall "tlean_nd_resolve_copies" [])) (nc 0)
    , nbind "streamRc"
        (nbranch nok
          (nbranch (nand (nread ndHeader) (nlt (nc 0) (nread ndCommitted)))
            (nc 0) (ndPuts (nword "ndNoDecl")))
          (ncall "tlean_nd_report" [nv "atLine"]))
    , ncall "tlean_nbe_free" []
    , ndFreeInfoBuf
    , ndFreeParQueue
    , nv "streamRc" ]
  let a := body 0
  { name := "tlean_nd_stream"
    params := [(Reg.named "st", .ptr), (Reg.named "fp", .ptr), (Reg.named "use_stdin", .i64)]
    retTy := .i64
    ops := []
    stmts := a.1
    retVal := a.2.1 }

/-- Bind literal reduction to the admitted Nat signature. A matching name
    alone cannot enable the kernel's primitive reduction rules. -/
private def ndCheckNat : MLIRFunc :=
  let t := nv "ind"
  let ids := nv "ids"
  let nat := nread ndNatName
  let zero := nread ndZeroName
  let succ := nread ndSuccName
  let sort := nv "sort"
  let arrow := nv "arrow"
  let isNat := fun (e : NX) => nall
    [nis (nget OFF_E_TAG e) 2, neqv (nget OFF_E_A e) nat, nnot (nget OFF_E_B e)]
  let typeOne := nbranch (nis (nget OFF_E_TAG sort) 1)
    (nseq [nbind "level" (nget OFF_E_A sort),
      nand (nis (nget OFF_U_TAG (nv "level")) 1) (nnot (nget OFF_U_A (nv "level")))]) (nc 0)
  let unary := nbranch (nis (nget OFF_E_TAG arrow) 5)
    (nand (isNat (nget OFF_E_A arrow)) (isNat (nget OFF_E_B arrow))) (nc 0)
  nfunction "tlean_nd_nat" ["ind","ids"]
    (nseq
      [ nrequire (nall [nshape ids 4 2, nshape (nfield t "levelParams") 4 0,
          nis (ncount t "numParams") 0, nis (ncount t "numIndices") 0,
          ntag (nfield t "isRec") 6])
      , nbranch nok
          (nseq [nbind "sort" (nget OFF_C_TY nat), nbind "arrow" (nget OFF_C_TY succ),
            nrequire (nall [neqv (nname (ninc ids)) zero, neqv (nname (nplus ids 2)) succ,
              typeOne, isNat (nget OFF_C_TY zero), unary])]) (nc 0)
      , nbranch nok
          (nseq [nset K_NAT_CID nat,nset K_NAT_ZERO_CID zero,nset K_NAT_SUCC_CID succ,
                 ncall "tlean_nd_bump_epochs" []]) (nc 0) ])

/-- Project an expression field only after matching the expected tag.
    The failure branch never interprets a literal or an index as a node. -/
private def ndExprChild : MLIRFunc :=
  let e := nv "e"
  nfunction "tlean_nd_child" ["e","expected","right"]
    (nbranch (neqv (nget OFF_E_TAG e) (nv "expected"))
      (nbranch (nv "right") (nget OFF_E_B e) (nget OFF_E_A e)) nfail)

/-- Match ndEqType and ndReflType after the kernel accepts the inductive
    and recursor. Keep K_EQ_REFL_CID unset on any mismatch. -/
private def ndCheckEq : MLIRFunc :=
  let t := nv "ind"
  let ids := nv "ids"
  let eq := nread ndEqName
  let refl := nread ndReflName
  let params := nfield t "levelParams"
  let left := fun (e : NX) (tag : Nat) => ncall "tlean_nd_child" [e,nc tag,nc 0]
  let right := fun (e : NX) (tag : Nat) => ncall "tlean_nd_child" [e,nc tag,nc 1]
  let param := fun (l : NX) => nand (nis (nget OFF_U_TAG l) 4) (neqv (nget OFF_U_A l) (nv "u"))
  let binders := fun (e : NX) => nall
    [param (left (left e 5) 1), nnot (left (left (right e 5) 5) 0)]
  let tailTy := nv "tailTy"
  let rr := nv "result"
  let head := nv "head"
  let levels := nv "levels"
  let check := nseq
    [ nbind "u" (nname (ninc params)), nbind "eqTy" (nget OFF_C_TY eq)
    , nbind "reflTy" (nget OFF_C_TY refl)
    , nrequire (nall [neqv (nname (ninc ids)) refl, nnot (nget ndCtorFields refl),
        binders (nv "eqTy"), binders (nv "reflTy")])
    , nbind "tailTy" (right (right (nv "eqTy") 5) 5)
    , nrequire (nand (nis (left (left tailTy 5) 0) 1) (nnot (left (right tailTy 5) 1)))
    , nbind "result" (right (right (nv "reflTy") 5) 5)
    , nbind "head" (left (left (left rr 3) 3) 3)
    , nbind "levels" (right head 2)
    , nrequire (nall [neqv (left head 2) eq, param (nget OFF_P_VAL levels),
        nnot (nget OFF_P_NEXT levels), nis (left (right (left (left rr 3) 3) 3) 0) 1,
        nnot (left (right (left rr 3) 3) 0), nnot (left (right rr 3) 0)]) ]
  nfunction "tlean_nd_eq" ["ind","ids","recursor"]
    (nseq
      [ nrequire (nall [nshape ids 4 1, nshape params 4 1, nlt (nc 0) refl,
          nis (ncount t "numParams") 2, nis (ncount t "numIndices") 1,
          ntag (nfield t "isRec") 5, ntag (nfield (nv "recursor") "k") 6])
      , nbranch nok check (nc 0)
      , nbranch nok (nseq [nset K_EQ_REFL_CID refl, ncall "tlean_nd_bump_epochs" []]) (nc 0) ])

/-- Use an immutable table of exact (parent, digit) edges. A hash
    selects only the initial probe, never the equality decision. -/
private def ndDigitTable : Nat := 95100000

private def ndDigitStep : MLIRFunc :=
  let slot := nv "slot"
  let key := nv "key"
  let old := nv "old"
  let mask := nc (ndDecimalSlots - 1)
  let first := nand (ndiv (nmul key (nc 2654435761)) (nc 8192)) mask
  let step := nseq
    [ nbind "old" (nget ndDigitTable slot)
    , nbranch old (nc 0) (nput ndDigitTable slot key)
    , nbind "miss" (nand (nlt (nc 0) old) (nnot (neqv old key)))
    , nrequire (nor (nnot (nv "miss")) (nlt (nc 1) (nv "left")))
    , nand nok (nv "miss") ]
  nfunction "tlean_nd_digit_step" ["parent","digit"]
    (nseq
      [ nbind "key" (ninc (nadd (nmul (nv "parent") (nc 10)) (nv "digit")))
      , nbind "slotId" (nloop "edge" ["more","slot","left"] [nc 1,first,nc 4096]
          [step,nbranch (nv "miss") (nand (ninc slot) mask) slot,nminus (nv "left") 1] 1)
      , nbranch nok (ninc (nv "slotId")) (nc 0) ])

/-- The literal already exceeded the word range. Re-read all digits,
    then allocate a separate tag so the word reducer cannot use this ID. -/
private def ndWideLiteral : MLIRFunc :=
  let start := nv "start"
  let id := nv "id"
  let p := nv "p"
  let c := nv "ch"
  let step := nseq
    [ nbind "ch" (nchar p)
    , nrequire (nor (nnot c) (nand (nrange c 48 58) (nlt (nsub p start) (nc ndDecimalDigits))))
    , nbind "more" (nand nok (nlt (nc 0) c)), nv "more" ]
  let intern := nloop "intern" ["go","p","parent"] [nc 1,start,nc 0]
    [ step, ninc p, nbranch (nv "more")
        (ncall "tlean_nd_digit_step" [nv "parent",nminus c 48]) (nv "parent") ] 2
  let install := nseq
    [ nbranch (nand (nread ndIeDirect) (nnot (nlt (nread K_COMMIT_NEXT) (nread ndCommitLimit))))
        (ncall "tlean_nd_disable_direct" [nc 1]) (nc 0)
    , nrequire (nlt (nread K_COMMIT_NEXT) (nread ndCommitLimit))
    , nbind "expr0" (nbranch nok (ncall "tlean_k_pack_literal" [nv "number"]) (nc 0))
    , nbind "expr" (nbranch (nall [nok, nlt (nc 0) (nv "expr0"), nnot (nread K_ERR)])
        (ncall "tlean_k_alloc_commit_e" [nget OFF_E_TAG (nv "expr0"), nget OFF_E_A (nv "expr0"), nc 0, nc 0])
        (nc 0))
    , nrequire (nand (nlt (nc 0) (nv "expr")) (nnot (nread K_ERR)))
    , nbranch nok
        (nbranch (nread ndIeDirect)
          (nrequire (neqv (nv "expr") id))
          (nput OFF_EXP_E_MAP id (nv "expr")))
        (nc 0) ]
  nfunction "tlean_nd_wide" ["id","start"]
    (nseq
      [ nbind "number" intern
      , nrequire (nall [nlt (nc 0) (nv "number"),
          nor (nread ndIeDirect) (nnot (nget OFF_EXP_E_MAP id)),
          nlt (nc 0) (nread K_NAT_CID)])
      , nbranch nok install (nc 0) ])

private def kNode (tag : Nat) (a b : NX) : NX :=
  ncall "tlean_k_alloc_e" [nc tag,a,b,nc 0]
private def kBvar (i : Nat) : NX := kNode 0 (nc i) (nc 0)
private def kWord (n : NX) : NX := kNode 7 n (nc 0)
private def kConst (id : NX) : NX := kNode 2 id (nc 0)
private def kApp (f x : NX) : NX := kNode 3 f x
private def kApp2 (f x y : NX) : NX := kApp (kApp f x) y
private def kSame (lhs rhs : NX) : NX := ncall "tlean_k_is_def_eq" [lhs,rhs,nc 512]
private def kIsMono (e id : NX) : NX := nall
  [nis (nget OFF_E_TAG e) 2,neqv (nget OFF_E_A e) id,nnot (nget OFF_E_B e)]

private def ndCheckBool : MLIRFunc :=
  let t := nv "ind"
  let ids := nv "ids"
  let b := nread ndBoolName
  let f := nread ndFalseName
  let y := nread ndTrueName
  let level := nv "level"
  nfunction "tlean_nd_bool" ["ind","ids"]
    (nseq
      [ nrequire (nall [nshape ids 4 2,nshape (nfield t "levelParams") 4 0,
          nis (ncount t "numParams") 0,nis (ncount t "numIndices") 0,
          ntag (nfield t "isRec") 5])
      , nbranch nok (nseq
          [ nbind "level" (ncall "tlean_nd_child" [nget OFF_C_TY b,nc 1,nc 0])
          , nrequire (nall [nis (nget OFF_U_TAG level) 1,nnot (nget OFF_U_A level),
              neqv (nname (ninc ids)) f,neqv (nname (nplus ids 2)) y,
              kIsMono (nget OFF_C_TY f) b,kIsMono (nget OFF_C_TY y) b]) ]) (nc 0)
      , nbranch nok (nseq [nset K_BOOL_FALSE_CID f,nset K_BOOL_TRUE_CID y,
                           ncall "tlean_nd_bump_epochs" []]) (nc 0) ])

private def ndNatCandidate : MLIRFunc :=
  let name := nv "name"
  let choose := fun (next : NX) (item : Nat × Nat) =>
    nbranch (neqv name (nread item.1)) (nc item.2) next
  let candidates := [(ndAddName,K_NAT_ADD_CID),(ndMulName,K_NAT_MUL_CID),
    (ndPowName,K_NAT_POW_CID),(ndSubName,K_NAT_SUB_CID),(ndBeqName,K_NAT_BEQ_CID),(ndBleName,K_NAT_BLE_CID),
    (ndShlName,K_NAT_SHL_CID),(ndShrName,K_NAT_SHR_CID),
    (ndLandName,K_NAT_LAND_CID),(ndLorName,K_NAT_LOR_CID),(ndXorName,K_NAT_XOR_CID)]
  nfunction "tlean_nd_nat_candidate" ["name"] (candidates.foldl choose (nc 0))

private def ndOpType : MLIRFunc :=
  let nat := nread K_NAT_CID
  let ty := nv "ty"
  let body := nv "body"
  let compare := nv "compare"
  let dom := fun (p : NX) => kIsMono (nget OFF_E_A p) nat
  nfunction "tlean_nd_op_type" ["name","compare"]
    (nseq [nbind "ty" (nget OFF_C_TY (nv "name")),
      nbranch (nall [nlt (nc 0) nat,nis (nget OFF_E_TAG ty) 5,
          nnot (nget OFF_C_NPARAMS (nv "name")),
          nor (nnot compare) (nlt (nc 0) (nread K_BOOL_TRUE_CID))])
        (nseq [nbind "body" (nget OFF_E_B ty),
          nbranch (nis (nget OFF_E_TAG body) 5)
            (nall [dom ty,dom body,kIsMono (nget OFF_E_B body)
              (nbranch compare (nread ndBoolName) nat)]) (nc 0)]) (nc 0)])

private def ndOpEquations : MLIRFunc :=
  let slot := nv "slot"
  let f := nv "function"
  let x := nv "x"
  let y := nv "y"
  let zero := nv "zero"
  let sx := nv "sx"
  let sy := nv "sy"
  let prev := nv "prev"
  let succ := nv "succ"
  let tt := nv "yes"
  let ff := nv "no"
  let compare := nseq
    [ nbind "sx" (kApp succ x)
    , nbind "yes" (kConst (nread K_BOOL_TRUE_CID))
    , nbind "no" (kConst (nread K_BOOL_FALSE_CID))
    , nall [kSame (kApp2 f zero zero) tt,
        kSame (kApp2 f zero sy) (nbranch (nis slot K_NAT_BLE_CID) tt ff),
        kSame (kApp2 f sx zero) ff,kSame (kApp2 f sx sy) prev] ]
  let subtraction :=
    let predId := nread ndPredName
    let ty := nget OFF_C_TY predId
    let nat := nread K_NAT_CID
    let pred := kConst predId
    let valid := nall [nlt (nc 0) predId,nis (nget OFF_C_DEF predId) 2,
      nlt (nc 0) (nget OFF_C_VAL predId),nnot (nget OFF_C_NPARAMS predId),
      nis (nget OFF_E_TAG ty) 5,kIsMono (nget OFF_E_A ty) nat,kIsMono (nget OFF_E_B ty) nat]
    nbranch valid
      (nall [kSame (kApp pred zero) zero,kSame (kApp pred sy) y,
        kSame (kApp2 f x zero) x,kSame (kApp2 f x sy) (kApp pred prev)]) (nc 0)
  let left := nis slot K_NAT_SHL_CID
  let shift := nor left (nis slot K_NAT_SHR_CID)
  let shifted :=
    let two := kWord (nc 2)
    let step := nbranch left
      (kApp2 f (kApp2 (kConst (nread K_NAT_MUL_CID)) two x) y)
      (kApp2 (kConst (nread K_NAT_DIV_CID)) prev two)
    nand (kSame (kApp2 f x zero) x) (kSame (kApp2 f x sy) step)
  let add := nis slot K_NAT_ADD_CID
  let mul := nis slot K_NAT_MUL_CID
  let arithmetic := nseq
    [ nbind "base" (nbranch add x (nbranch mul zero (kWord (nc 1))))
    , nbind "step" (nbranch add (kApp succ prev)
        (kApp2 (kConst (nbranch mul (nread K_NAT_ADD_CID) (nread K_NAT_MUL_CID))) prev x))
    , nand (kSame (kApp2 f x zero) (nv "base")) (kSame (kApp2 f x sy) (nv "step")) ]
  nfunction "tlean_nd_equations" ["name","slot","compare"]
    (nseq
      [ nbind "nat" (kConst (nread K_NAT_CID))
      , nbind "old" (nread K_NO_TY_CACHE)
      , nrequire (nnot (nread K_CTX_LEN)), nset K_NO_TY_CACHE (nc 1)
      , nput OFF_CTX_TY (nc 0) (nv "nat"), nput OFF_CTX_TY (nc 1) (nv "nat")
      , nset K_CTX_LEN (nc 2)
      , nbind "x" (kBvar 1), nbind "y" (kBvar 0)
      , nbind "zero" (kConst (nread K_NAT_ZERO_CID))
      , nbind "succ" (kConst (nread K_NAT_SUCC_CID))
      , nbind "sy" (kApp succ y), nbind "function" (kConst (nv "name"))
      , nbind "prev" (kApp2 f x y)
      , nbind "verified" (nbranch (nv "compare") compare
          (nbranch (nis slot K_NAT_SUB_CID) subtraction (nbranch shift shifted arithmetic)))
      , nset K_CTX_LEN (nc 0), nset K_NO_TY_CACHE (nv "old")
      , nrequire (nnot (nread K_ERR)), nand nok (nv "verified") ])

private def ndRegisterOp : MLIRFunc :=
  let name := nv "name"
  let slot := nv "slot"
  let compare := nv "compare"
  let usesMul := nor (nis slot K_NAT_POW_CID) (nis slot K_NAT_SHL_CID)
  let dependency := nbranch usesMul (nread K_NAT_MUL_CID)
    (nbranch (nis slot K_NAT_SHR_CID) (nread K_NAT_DIV_CID)
      (nbranch (nis slot K_NAT_MUL_CID) (nread K_NAT_ADD_CID) (nc 1)))
  nfunction "tlean_nd_register_op" ["name"]
    (nseq [nbind "slot" (ncall "tlean_nd_nat_candidate" [name]),
      nbranch slot
        (nseq [nbind "compare" (nor (nis slot K_NAT_BEQ_CID) (nis slot K_NAT_BLE_CID)),
          nbranch (nand (nlt (nc 0) dependency) (ncall "tlean_nd_op_type" [name,compare]))
            (nbranch (nbranch (nrange slot K_NAT_LAND_CID (K_NAT_XOR_CID+1))
                (ncall "tlean_nd_bit_check" [name,slot]) (ncall "tlean_nd_equations" [name,slot,compare]))
              (nseq [nput 0 slot name, ncall "tlean_nd_bump_epochs" []]) (nc 0)) (nc 0)])
        (nbranch (nany [neqv name (nread ndDivName),neqv name (nread ndCoreName),
            neqv name (nread ndModName)]) (ncall "tlean_nd_division" [name]) (nc 0))])

/-- Bounded decimal work space belongs to a single reduction. Both
    operands have finished WHNF before this space is used. Buffers store
    their length followed by little-endian digits. The product buffer has
    space for twice the input digit limit before normalization. -/
private def kDigitsA : Nat := 83610000
private def kDigitsB : Nat := 83620000
private def kDigitsC : Nat := 83630000
def kDigitsD : Nat := 83640000

private def kLen (base : NX) : NX := nget 0 base
private def kRead (base i : NX) : NX := nget 0 (nadd base i)
private def kWrite (base i v : NX) : NX := nput 0 (nadd base i) v
private def kFinish (base len : NX) : NX := nseq [nput 0 base len,base]
private def kSingle (base digit : NX) : NX := nseq [kWrite base (nc 1) digit,kFinish base (nc 1)]
private def kDigit (base i : NX) : NX :=
  nbranch (nlt (kLen base) i) (nc 0) (kRead base i)

private def kWideDigits : MLIRFunc :=
  let dst := nv "dst"
  let v := nv "value"
  let index := nv "i"
  let link := nloop "decodeWide" ["more","i","id"] [nc 1,nc 0,v]
    [ nseq
        [ nrequire (nall [nlt index (nc ndDecimalDigits),nrange (nv "id") 1 (ndDecimalSlots+1)])
        , nbind "edge" (nbranch nok (nget ndDigitTable (nminus (nv "id") 1)) (nc 0))
        , nrequire (nlt (nc 0) (nv "edge")),nbind "raw" (nminus (nv "edge") 1)
        , nbind "parent" (ndiv (nv "raw") (nc 10))
        , nbranch nok (kWrite dst (ninc index) (nrem (nv "raw") (nc 10))) (nc 0)
        , nand nok (nlt (nc 0) (nv "parent")) ]
    , ninc index,nv "parent" ] 1
  nfunction "tlean_k_wide_digits" ["value","dst"] (kFinish dst link)

private def kWideExpand : MLIRFunc :=
  let e := nv "e"
  let dst := nv "dst"
  let v := nv "value"
  let index := nv "i"
  let word := nloop "decodeWord" ["run","i","word"] [nc 1,nc 0,v]
    [ nseq [nbind "next" (ndiv (nv "word") (nc 10)),
        kWrite dst (ninc index) (nrem (nv "word") (nc 10)),nlt (nc 0) (nv "next")]
    , ninc index,nv "next" ] 1
  nfunction "tlean_k_wide_expand" ["e","dst"]
    (nseq [nbind "value" (nget OFF_E_A e),
      nbranch (nis (nget OFF_E_TAG e) 7) (kFinish dst word)
        (ncall "tlean_k_wide_digits" [v,dst])])

private def kWideEncode : MLIRFunc :=
  let a := nv "a"
  let i := nv "i"
  let fits := nv "fits"
  let acc := nv "acc"
  let digit := nv "digit"
  let more := nlt (nc 1) i
  let step := nseq
    [ nbind "digit" (kRead a i)
    , nbind "fits" (nor (nlt acc (nc 1844674407370955161))
        (nand (nis acc 1844674407370955161) (nlt digit (nc 6))))
    , nand fits more ]
  let read := nloop "value" ["go","i","acc"] [nc 1,kLen a,nc 0]
    [step,nbranch fits (nminus i 1) i,nadd (nmul acc (nc 10)) digit] 1
  let intern := nloop "intern" ["run","j","prev"] [nc 1,kLen a,nc 0]
    [nand nok (nlt (nc 1) (nv "j")),nminus (nv "j") 1,
     ncall "tlean_nd_digit_step" [nv "prev",kRead a (nv "j")]] 2
  nfunction "tlean_k_wide_encode" ["a"]
    (nseq
      [ nrequire (nrange (kLen a) 1 (ndDecimalDigits+1))
      , nbranch nok (nseq [nbind "remaining" read,
          nbranch (nv "remaining")
            (nbranch (nlt (nc magDigitCap) (kLen a))
              (ncall "tlean_k_pack_decimal" [a])
              (nseq [nbind "code" intern,
                nbranch nok (kNode wideNatTag (nv "code") (nc 0)) (nc 0)]))
            (kWord (fun i => ([],Reg.proj "value" 2,i)))]) (nc 0) ])

private def kWideAdd : MLIRFunc :=
  let a := nv "a"
  let b := nv "b"
  let out := nv "out"
  let i := nv "i"
  let sum := nv "sum"
  let step := nseq
    [ nbind "sum" (nadd (nadd (kDigit a i) (kDigit b i)) (nv "carry"))
    , kWrite out i (nrem sum (nc 10))
    , nor (nlt i (nv "limit")) (nlt (nc 9) sum) ]
  nfunction "tlean_k_wide_add" ["a","b","out"]
    (nseq [nbind "limit" (nbranch (nlt (kLen a) (kLen b)) (kLen b) (kLen a)),
      nbind "next" (nloop "digits" ["go","i","carry"] [nc 1,nc 1,nc 0]
        [step,ninc i,ndiv sum (nc 10)] 1),
      kFinish out (nminus (nv "next") 1)])

private def kWideCmp : MLIRFunc :=
  let a := nv "a"
  let b := nv "b"
  let i := nv "i"
  let x := nv "x"
  let y := nv "y"
  let cmp := nloop "digits" ["go","i","result"] [nc 1,kLen a,nc 0]
    [ nseq [nbind "x" (kRead a i),nbind "y" (kRead b i),nand (neqv x y) (nlt (nc 1) i)]
    , nminus i 1,nbranch (neqv x y) (nc 0) (nbranch (nlt x y) (nc 1) (nc 2)) ] 2
  nfunction "tlean_k_wide_cmp" ["a","b"]
    (nbranch (neqv (kLen a) (kLen b)) cmp (nbranch (nlt (kLen a) (kLen b)) (nc 1) (nc 2)))

private def kWideMul : MLIRFunc :=
  let a := nv "a"
  let b := nv "b"
  let out := nv "out"
  let i := nv "i"
  let j := nv "j"
  let col := nv "column"
  let total := nv "total"
  let limit := nv "limit"
  let zero := fun (x : NX) => nand (nis (kLen x) 1) (nnot (kRead x (nc 1)))
  let clear := nloop "clear" ["more","pos"] [nc 1,nc 1]
    [nseq [kWrite out (nv "pos") (nc 0),nlt (nv "pos") limit],ninc (nv "pos")] 1
  let column := nseq
    [ nbind "column" (nminus (nadd i j) 1)
    , nbind "total" (nadd (nmul (nv "x") (kRead b j))
        (nadd (kRead out col) (nv "carry")))
    , kWrite out col (nrem total (nc 10)), nlt j (kLen b) ]
  let row := nseq
    [ nbind "x" (kRead a i)
    , nbind "last" (nloop "inner" ["go","j","carry"] [nc 1,nc 1,nc 0]
        [column,ninc j,ndiv total (nc 10)] 2)
    , kWrite out (nadd i (kLen b)) (nv "last"),nlt i (kLen a) ]
  let product := nseq
    [ nbind "limit" (nadd (kLen a) (kLen b))
    , clear,nloop "multiply" ["run","i"] [nc 1,nc 1] [row,ninc i] 1
    , nbind "size" (nbranch (kRead out limit) limit (nminus limit 1))
    , nrequire (nlt (nv "size") (nc (ndDecimalDigits+1))),kFinish out (nv "size") ]
  nfunction "tlean_k_wide_mul" ["a","b","out"]
    (nbranch (nor (zero a) (zero b)) (kSingle out (nc 0)) product)

private def kWidePow : MLIRFunc :=
  let n := nv "n"
  let acc := nv "acc"
  let work := nv "work"
  let run := nloop "power" ["go","left","acc","work"]
    [nlt (nc 0) n,n,kSingle (nc kDigitsC) (nc 1),nc kDigitsD]
    [ nseq [ncall "tlean_k_wide_mul" [acc,nv "a",work],nand nok (nlt (nc 1) (nv "left"))]
    , nminus (nv "left") 1,work,acc ] 2
  nfunction "tlean_k_wide_pow" ["a","n"]
    (nseq [nrequire (nlt n (nc (ndDecimalDigits * 4 + 1))),nbranch nok run (nc 0)])

/-- Little-endian decimal subtraction. The output can alias the larger
    operand. The high index keeps at least the units digit of zero. -/
private def kWideSub : MLIRFunc :=
  let a := nv "a"
  let b := nv "b"
  let out := nv "out"
  let i := nv "i"
  let digit := nv "digit"
  let step := nseq
    [ nbind "amount" (nsub (nplus (kRead a i) 10) (nadd (kDigit b i) (nv "borrow")))
    , nbind "digit" (nrem (nv "amount") (nc 10))
    , kWrite out i digit,nlt i (nv "limit") ]
  let sub := nseq
    [ nbind "limit" (kLen a)
    , nbind "len" (nloop "subtract" ["go","i","borrow","high"] [nc 1,nc 1,nc 0,nc 1]
        [step,ninc i,nlt (nv "amount") (nc 10),nbranch digit i (nv "high")] 3)
    , nrequire (nnot (fun i => ([],Reg.proj "subtract" 2,i))),kFinish out (nv "len") ]
  nfunction "tlean_k_wide_sub" ["a","b","out"]
    (nbranch (nis (ncall "tlean_k_wide_cmp" [a,b]) 1) (kSingle out (nc 0)) sub)

private def kNumericZero (x : NX) : NX := nand (nis (kLen x) 1) (nnot (kRead x (nc 1)))

/-- Extend the remainder and extract the next quotient digit. Before
    the extension the remainder is smaller than the divisor, so the
    loop must finish in at most nine subtractions. -/
private def kQuotDigit : MLIRFunc :=
  let r := nv "r"
  let d := nv "d"
  let digit := nv "digit"
  let j := nv "j"
  let shift := nloop "move" ["moving","j"] [nc 1,kLen r]
    [ nseq [kWrite r (ninc j) (kRead r j),nlt (nc 1) j],nminus j 1 ] 1
  let cmp := nnot (nis (ncall "tlean_k_wide_cmp" [r,d]) 1)
  let count := nv "count"
  let divide := nloop "quotient" ["go","count"] [cmp,nc 0]
    [ nseq [ncall "tlean_k_wide_sub" [r,d,r],nand (nlt count (nc 8)) cmp]
    , ninc count ] 1
  nfunction "tlean_k_div_digit" ["r","digit","d"]
    (nseq [nbranch (kNumericZero r) (nc 0)
        (nseq [shift,kFinish r (ninc (kLen r))]),
      kWrite r (nc 1) digit,nbind "q" divide,nrequire (nnot cmp),nv "q"])

private def kWideDivMod : MLIRFunc :=
  let a := nv "a"
  let b := nv "b"
  let quotient := nv "want"
  let c := nc kDigitsC
  let r := nc kDigitsD
  let i := nv "i"
  let q := nv "q"
  let high := nv "high"
  let step := nseq
    [ nbind "q" (ncall "tlean_k_div_digit" [r,kRead a i,b])
    , kWrite c i q,nand nok (nlt (nc 1) i) ]
  let divide := nseq
    [ kSingle r (nc 0)
    , nbind "top" (nloop "divide" ["go","i","high"] [nc 1,kLen a,nc 0]
        [step,nminus i 1,nbranch (nor high (nnot q)) high i] 2)
    , nbranch quotient (kFinish c (nbranch (nv "top") (nv "top") (nc 1))) r ]
  nfunction "tlean_k_wide_divmod" ["a","b","want"]
    (nbranch (kNumericZero b) (nbranch quotient (kSingle c (nc 0)) a) divide)

/-- Compute the remainder of an already recognized power. Stop after
    at most one bit per input word bit. A divisor below or equal to
    2^32 keeps both products strictly below the 64-bit word limit. -/
private def kResidue : MLIRFunc :=
  let e := nv "e"
  let d := nv "d"
  let r := nv "r"
  let a := nv "a"
  let half := ndiv e (nc 2)
  let mul := fun (x : NX) => nrem (nmul x a) d
  let step := nloop "residue" ["run","r","a","e"]
    [nv "exponent",nrem (nc 1) d,nrem (nv "base") d,nv "exponent"]
    [half,nbranch (nrem e (nc 2)) (mul r) r,mul a,half] 1
  nfunction "tlean_k_residue" ["base","exponent","d"]
    (nbranch (nrange d 1 4294967297) (kWord step) (nc 0))

/-- Require checked equations for both operations. Hold the power
    constant while reducing wrappers around the dividend. -/
private def kPowerRemainder : MLIRFunc :=
  let power := nv "power"
  let x := nv "x"
  let y := nv "y"
  let m := nv "m"
  let q := nv "q"
  let h := nv "h"
  let d := nv "d"
  let fuel := nv "fuel"
  let wh := fun (t : NX) => ncall "tlean_k_whnf" [t,fuel]
  let apply := nseq
    [ nbind "x" (wh (nget OFF_E_B q)),nbind "y" (wh (nget OFF_E_B m))
    , nbranch (nand (nis (nget OFF_E_TAG x) 7) (nis (nget OFF_E_TAG y) 7))
        (ncall "tlean_k_residue" [nget OFF_E_A x,nget OFF_E_A y,d]) (nc 0) ]
  let inspect := nseq
    [ nbind "m" (ncall "tlean_k_seek" [nv "dividend",fuel,power])
    , nbind "q" (nbranch (nis (nget OFF_E_TAG m) 3) (nget OFF_E_A m) (nc 0))
    , nbind "h" (nbranch (nis (nget OFF_E_TAG q) 3) (nget OFF_E_A q) (nc 0))
    , nbranch (nand (nis (nget OFF_E_TAG h) 2) (neqv (nget OFF_E_A h) power)) apply (nc 0) ]
  let start := nseq
    [ nbind "divisor" (wh (nv "denominator"))
    , nbind "d" (nget OFF_E_A (nv "divisor"))
    , nbranch (nand (nis (nget OFF_E_TAG (nv "divisor")) 7) (nrange d 1 4294967297))
        inspect (nc 0) ]
  nfunction "tlean_k_power_remainder" ["dividend","denominator","fuel"]
    (nseq [nbind "power" (nread K_NAT_POW_CID),
      nbranch (nall [nlt (nc 0) (nread K_EXPORT_MASK),nlt (nc 0) power,
        nlt (nc 0) (nread K_NAT_MOD_CID),nlt (nc 0) fuel]) start (nc 0)])

/-- Each nonzero code extends an immutable chain with the exclusive
    end of a run and its exact base-2^32 digit. Probing compares both
    stored words. Insertion is the only write to a vacant slot. -/
private def kMagStep : MLIRFunc :=
  let slot := nv "slot"
  let key := nv "key"
  let prior := nv "prior"
  let old := nv "old"
  let mask := nc (limbRunSlots - 1)
  let fold := nb MLIROp.xori64 (nmul prior (nc 2246822519))
    (nb MLIROp.xori64 (nv "digit") (nmul (nv "stop") (nc 3266489917)))
  let first := nand (ndiv (nmul fold (nc 2654435761)) (nc 4294967296)) mask
  let insert := nseq [nput OFF_MAG_PARENT slot prior,nput OFF_MAG_KEY slot key,nc 0]
  let step := nseq
    [ nbind "old" (nget OFF_MAG_KEY slot)
    , nbind "miss" (nbranch old (nnot (nand (neqv key old)
        (neqv prior (nget OFF_MAG_PARENT slot)))) insert)
    , nrequire (nor (nnot (nv "miss")) (nlt (nc 1) (nv "left")))
    , nand nok (nv "miss") ]
  let probe := nloop "find" ["more","slot","left"] [nok,first,nc 4096]
    [step,nbranch (nv "miss") (nand (ninc slot) mask) slot,nminus (nv "left") 1] 1
  nfunction "tlean_k_mag_step" ["prior","stop","digit"]
    (nseq
      [ nrequire (nall [nrange (nv "stop") 1 (limbLimit+1),
          nlt (nv "digit") (nc limbRadix),nlt prior (nc (limbRunSlots+1))])
      , nbind "key" (nadd (nmul (nv "stop") (nc limbRadix)) (nv "digit"))
      , nbind "at" probe,nbranch nok (ninc (nv "at")) (nc 0) ])

/-- Strip only high zero columns. Keep one column even for zero. -/
private def kMagTrim : MLIRFunc :=
  let index := nv "i"
  let nonzero := nlt (nc 0) (kRead (nv "buf") index)
  let trim := nloop "trim" ["run","i"] [nc 1,nv "count"]
    [ nseq [nbind "keep" (nor (nis index 1) nonzero),nnot (nv "keep")]
    , nbranch (nv "keep") index (nminus index 1) ] 1
  nfunction "tlean_k_mag_trim" ["buf","count"]
    (nseq [nrequire (nrange (nv "count") 1 (limbLimit+1)),
      nbranch nok (kFinish (nv "buf") trim) (nc 0)])

/-- A block of scratch columns can be initialized to a single digit. -/
private def kMagFill : MLIRFunc :=
  let i := nv "i"
  let fill := nloop "fill" ["go","i"] [nlt (nv "start") (nv "stop"),nv "start"]
    [nseq [kWrite (nv "buf") (ninc i) (nv "digit"),nlt (ninc i) (nv "stop")],ninc i] 1
  nfunction "tlean_k_mag_fill" ["buf","start","stop","digit"] fill

/-- Horner conversion for bounded decimal input and for results small
    enough to have a canonical decimal code. A multiply-add fits one
    word. The last carry can occupy more than one destination digit. -/
private def kMagRebase : MLIRFunc :=
  let src := nv "src"
  let dst := nv "dst"
  let radix := nv "radix"
  let i := nv "i"
  let j := nv "j"
  let carry := nv "carry"
  let cur := nv "cur"
  let emit := nseq
    [ nbind "cur" (nadd (nmul (kDigit dst (ninc j)) (nv "scale")) carry)
    , nrequire (nlt j (nv "limit"))
    , nbranch nok (kWrite dst (ninc j) (nrem cur radix)) (nc 0)
    , nbind "next" (ndiv cur radix)
    , nand nok (nor (nlt (ninc j) (kLen dst)) (nlt (nc 0) (nv "next"))) ]
  let adjust := nloop "adjust" ["go","j","carry"] [nc 1,nc 0,kRead src i]
    [emit,ninc j,nv "next"] 1
  let update := nseq [nbind "length" adjust,kFinish dst (nv "length"),nand nok (nlt (nc 1) i)]
  let scan := nloop "scan" ["more","i"] [nok,kLen src] [update,nminus i 1] 1
  nfunction "tlean_k_mag_rebase" ["src","dst","scale","radix","limit"]
    (nseq [kSingle dst (nc 0),scan,nbranch nok dst (nc 0)])

/-- Decode each run in reverse, keeping every write within its
    strictly decreasing endpoint. The last endpoint is the length. -/
private def kMagRead : MLIRFunc :=
  let dst := nv "dst"
  let id := nv "id"
  let endOf := fun (e : NX) => ndiv (nget OFF_MAG_KEY (nminus e 1)) (nc limbRadix)
  let key := nv "key"
  let p := nv "parent"
  let stop := nv "stop"
  let start := nv "start"
  let step := nseq
    [ nbind "key" (nget OFF_MAG_KEY (nminus id 1))
    , nbind "parent" (nget OFF_MAG_PARENT (nminus id 1))
    , nbind "stop" (ndiv key (nc limbRadix))
    , nrequire (nlt p (nc (limbRunSlots+1)))
    , nbind "start" (nbranch (nand nok (nlt (nc 0) p)) (endOf p) (nc 0))
    , nrequire (nall [nlt start stop,nlt stop (nc (limbLimit+1)),
        nor (nnot p) (nlt (nc 0) start)])
    , nbranch nok (ncall "tlean_k_mag_fill" [dst,start,stop,nrem key (nc limbRadix)]) (nc 0)
    , nand nok (nlt (nc 0) p) ]
  let runs := nloop "runs" ["run","id"] [nc 1,nv "code"] [step,p] 1
  nfunction "tlean_k_mag_read" ["code","dst"]
    (nseq [nrequire (nrange (nv "code") 1 (limbRunSlots+1)),
      nbranch nok (nseq [runs,nbranch nok (kFinish dst (endOf (nv "code"))) (nc 0)]) (nc 0)])

/-- Choose the representation from the normalized digits alone.
    Stop counting once later columns cannot change the decision. -/
private def kPackChoice : MLIRFunc :=
  let x := nv "x"
  let i := nv "i"
  let len := nv "len"
  let dense := fun (n : NX) => nlt len (nmul n (nc 8))
  let step := nseq
    [ nbind "diff" (nnot (neqv (kRead x (nminus i 1)) (kRead x i)))
    , nbind "total" (nadd (nv "runs") (nv "diff"))
    , nand (nlt i len) (nnot (dense (nv "total"))) ]
  let count := nloop "measure" ["more","i","runs"] [nlt (nc 1) len,nc 2,nc 1]
    [step,ninc i,nv "total"] 2
  nfunction "tlean_k_pack_choice" ["x"]
    (nseq [nbind "len" (kLen x),nbind "count" count,dense (nv "count")])

private def kPackCount (x : NX) : NX := ndiv (ninc (kLen x)) (nc 2)
private def kPackPair (x i : NX) : NX :=
  let even := nmul i (nc 2)
  nadd (kRead x (nminus even 1)) (nmul (kDigit x even) (nc limbRadix))

private def kPackBase (id : NX) : NX := nplus (nminus id 1) OFF_MAG_PACK_DATA

/-- Compare the length first and then every pair, including the
    padded final pair. The hash never establishes equality. -/
private def kPackEqual : MLIRFunc :=
  let x := nv "x"
  let id := nv "id"
  let i := nv "i"
  let pos := nv "pos"
  let step := nseq
    [ nbind "same" (neqv (kRead pos i) (kPackPair x i))
    , nand (nv "same") (nlt i (kPackCount x)) ]
  let cmp := nloop "words" ["go","i","equal"] [nc 1,nc 1,nc 0]
    [step,ninc i,nv "same"] 2
  let compare := nseq
    [ nrequire (nnot (nlt (nread MAG_PACK_USED) (nadd id (kPackCount x))))
    , nbranch nok cmp (nc 0) ]
  nfunction "tlean_k_pack_equal" ["x","id"]
    (nseq [nrequire (nnot (nlt (nread MAG_PACK_USED) id)),
      nbind "pos" (kPackBase id),nbranch nok
        (nbranch (neqv (kLen pos) (kLen x)) compare (nc 0)) (nc 0)])

/-- Reserve all words before a write. Install the index entry after
    writing the length, the packed payload and the new frontier. -/
private def kPackPublish : MLIRFunc :=
  let x := nv "x"
  let i := nv "i"
  let id := nv "id"
  let pos := nv "pos"
  let size := nv "size"
  let step := nseq [kWrite pos i (kPackPair x i),nlt i size]
  let copy := nloop "copy" ["go","i"] [nc 1,nc 1] [step,ninc i] 1
  let publish := nseq
    [ nbind "pos" (kPackBase id),kFinish pos (kLen x),copy
    , nset MAG_PACK_USED (nv "endPos")
    , nput OFF_MAG_PACK_INDEX (nv "slot") id,id ]
  nfunction "tlean_k_pack_publish" ["x","slot"]
    (nseq [nbind "id" (ninc (nread MAG_PACK_USED)),nbind "size" (kPackCount x),
      nbind "endPos" (nadd id size),nrequire (nlt (nv "endPos") (nc (magPayloadWords+1))),
      nbranch nok publish (nc 0)])

private def kPackIntern : MLIRFunc :=
  let x := nv "x"
  let i := nv "i"
  let h := nv "h"
  let slot := nv "slot"
  let id := nv "id"
  let mask := nc (magIndexSlots-1)
  let mix := nb MLIROp.xori64 (nmul h (nc 1099511628211)) (kPackPair x i)
  let hash := nloop "hash" ["go","i","h"] [nc 1,nc 1,kLen x]
    [nlt i (kPackCount x),ninc i,mix] 2
  let first := nand mask (ndiv (nmul (nv "hashVal") (nc 11400714819323198485)) (nc 4294967296))
  let trySlot := nseq
    [ nbind "id" (nget OFF_MAG_PACK_INDEX slot)
    , nbind "accepted" (nbranch id
        (nbranch (ncall "tlean_k_pack_equal" [x,id]) id (nc 0))
        (ncall "tlean_k_pack_publish" [x,slot]))
    , nrequire (nor (nlt (nc 0) (nv "accepted")) (nlt (nc 1) (nv "left")))
    , nand nok (nnot (nv "accepted")) ]
  let resolve := nloop "find" ["run","slot","left","answer"] [nok,first,nc 4096,nc 0]
    [trySlot,nand mask (ninc slot),nminus (nv "left") 1,nv "accepted"] 3
  nfunction "tlean_k_pack_intern" ["x"]
    (nseq [nbind "hashVal" hash,nbind "found" resolve,
      nbranch nok (nplus (nv "found") limbRunSlots) (nc 0)])

/-- Decode only published addresses. Odd lengths ignore the canonical
    zero padding in the final word. -/
private def kPackRead : MLIRFunc :=
  let id := nv "id"
  let dst := nv "dst"
  let pos := nv "pos"
  let len := nv "len"
  let i := nv "i"
  let even := nv "even"
  let pair := nv "pair"
  let step := nseq
    [ nbind "pair" (kRead pos i)
    , nbind "even" (nmul i (nc 2))
    , kWrite dst (nminus even 1) (nrem pair (nc limbRadix))
    , nbranch (nlt len even) (nc 0) (kWrite dst even (ndiv pair (nc limbRadix)))
    , nlt even len ]
  let read := nloop "copy" ["go","i"] [nc 1,nc 1] [step,ninc i] 1
  let check := nseq
    [ nbind "pos" (kPackBase id),nbind "len" (kLen pos)
    , nrequire (nrange len 1 (limbLimit+1))
    , nrequire (nnot (nlt (nread MAG_PACK_USED) (nadd id (kPackCount pos))))
    , nbranch nok (nseq [read,kFinish dst len]) (nc 0) ]
  nfunction "tlean_k_pack_read" ["id","dst"]
    (nseq [nrequire (nall [nlt (nc 0) id,nnot (nlt (nread MAG_PACK_USED) id),
        nlt (nread MAG_PACK_USED) (nc (magPayloadWords+1))]),
      nbranch nok check (nc 0)])

/-- Raw inputs and computed decimals must cross the same canonical
    boundary. Above 38 digits, convert exactly once before interning. -/
private def kPackDecimal : MLIRFunc :=
  let x := nv "x"
  let dst := nc MAG_D
  nfunction "tlean_k_pack_decimal" ["x"]
    (nseq [ncall "tlean_k_mag_rebase" [x,dst,nc 10,nc limbRadix,nc 426],
      nbranch nok (ncall "tlean_k_mag_close" [dst]) (nc 0)])

private def kPackLiteral : MLIRFunc :=
  let id := nv "id"
  let decimal := nc kDigitsD
  nfunction "tlean_k_pack_literal" ["id"]
    (nseq [ncall "tlean_k_wide_digits" [id,decimal],
      nbranch nok (nbranch (nlt (kLen decimal) (nc (magDigitCap+1)))
        (kNode wideNatTag id (nc 0)) (ncall "tlean_k_pack_decimal" [decimal])) (nc 0)])

private def kMagLarge (x : NX) : NX :=
  nand (nis (nget OFF_E_TAG x) wideNatTag) (nlt (nc ndDecimalSlots) (nget OFF_E_A x))

private def kMagOpen : MLIRFunc :=
  let e := nv "e"
  let dst := nv "dst"
  let v := nv "v"
  let word := nseq
    [ kWrite dst (nc 1) (nrem v (nc limbRadix))
    , nbranch (nlt v (nc limbRadix)) (kFinish dst (nc 1))
        (nseq [kWrite dst (nc 2) (ndiv v (nc limbRadix)),kFinish dst (nc 2)]) ]
  let decimal := nseq
    [ ncall "tlean_k_wide_expand" [e,nc kDigitsD]
    , ncall "tlean_k_mag_rebase" [nc kDigitsD,dst,nc 10,nc limbRadix,nc 426] ]
  nfunction "tlean_k_mag_open" ["e","dst"]
    (nseq [nbind "v" (nget OFF_E_A e),nbranch (nis (nget OFF_E_TAG e) 7) word
      (nbranch (kMagLarge e)
        (nbranch (nlt (nc (ndDecimalSlots+limbRunSlots)) v)
          (ncall "tlean_k_pack_read" [nminus v (ndDecimalSlots+limbRunSlots),dst])
          (ncall "tlean_k_mag_read" [nminus v ndDecimalSlots,dst])) decimal)])

/-- A normalized column vector has exactly one encoding. Preserve the
    word and decimal representations over their entire original ranges. -/
private def kMagClose : MLIRFunc :=
  let src := nv "src"
  let i := nv "i"
  let digit := nv "digit"
  let stop := nv "stop"
  let push := nseq
    [ nbind "digit" (kRead src i)
    , nbind "stop" (nor (neqv i (kLen src)) (nnot (neqv digit (kDigit src (ninc i)))))
    , nbind "next" (nbranch stop (ncall "tlean_k_mag_step" [nv "parent",i,digit]) (nv "parent"))
    , nand nok (nlt i (kLen src)) ]
  let runs := nloop "runs" ["run","i","parent"] [nok,nc 1,nc 0]
    [push,ninc i,nv "next"] 2
  let storage := nbranch (ncall "tlean_k_pack_choice" [src])
    (ncall "tlean_k_pack_intern" [src]) runs
  let encoded := nseq [nbind "code" storage,nbranch nok
    (kNode wideNatTag (nplus (nv "code") ndDecimalSlots) (nc 0)) (nc 0)]
  let decimal := nseq
    [ ncall "tlean_k_mag_rebase" [src,nc kDigitsD,nc limbRadix,nc 10,nc 4104]
    , nlt (kLen (nc kDigitsD)) (nc (magDigitCap+1)) ]
  let word := kWord (nadd (kRead src (nc 1)) (nmul (kDigit src (nc 2)) (nc limbRadix)))
  nfunction "tlean_k_mag_close" ["src"]
    (nseq [nrequire (nrange (kLen src) 1 (limbLimit+1)),
      nbranch nok (nbranch (nlt (kLen src) (nc 3)) word
        (nseq [nbind "useDec" (nbranch (nlt (kLen src) (nc 5)) decimal (nc 0)),
          nbranch nok (nbranch (nv "useDec") (ncall "tlean_k_wide_encode" [nc kDigitsD])
            encoded) (nc 0)])) (nc 0)])

/-- Signed choice is encoded by the initial carry and by complementing
    the right columns. A negative natural subtraction saturates at zero. -/
private def kMagLinear : MLIRFunc :=
  let x := nv "x"
  let y := nv "y"
  let dst := nv "dst"
  let sub := nv "sub"
  let i := nv "i"
  let len := nv "length"
  let carry := nv "carry"
  let radix := nc limbRadix
  let col := nseq
    [ nbind "rhs" (kDigit y i)
    , nbind "addend" (nbranch sub (nsub (nc (limbRadix-1)) (nv "rhs")) (nv "rhs"))
    , nbind "total" (nadd (nadd (kDigit x i) (nv "addend")) carry)
    , kWrite dst i (nrem (nv "total") radix)
    , nlt i len ]
  let sum := nloop "linear" ["more","i","carry"] [nc 1,nc 1,sub]
    [col,ninc i,ndiv (nv "total") radix] 2
  let extend := nseq [nrequire (nlt len (nc limbLimit)),
    nbranch nok (kWrite dst (ninc len) (nc 1)) (nc 0),ninc len]
  let finish := nseq
    [ nbind "extra" (nand (nnot sub) (nv "last"))
    , nbind "used" (nbranch (nv "extra") extend len)
    , nbranch nok (ncall "tlean_k_mag_trim" [dst,nv "used"]) (nc 0) ]
  nfunction "tlean_k_mag_linear" ["x","y","dst","sub"]
    (nseq [nbind "length" (nbranch (nlt (kLen x) (kLen y)) (kLen y) (kLen x)),
      nbind "last" sum,nbranch (nand sub (nnot (nv "last"))) (kSingle dst (nc 0)) finish])

/-- Add a whole shifted row of partial products. Each intermediate
    sum is at most (2^32-1)^2 + 2*(2^32-1). The final carry goes
    into the untouched column following the row. -/
private def kMagRow : MLIRFunc :=
  let src := nv "src"
  let dst := nv "dst"
  let i := nv "i"
  let offset := nv "offset"
  let atCol := nadd i offset
  let col := nseq
    [ nbind "prod" (nmul (kRead src i) (nv "scale"))
    , nbind "sum" (nadd (nv "prod") (nadd (kRead dst atCol) (nv "carry")))
    , kWrite dst atCol (nrem (nv "sum") (nc limbRadix)),nlt i (kLen src) ]
  let row := nloop "row" ["more","i","carry"] [nc 1,nc 1,nc 0]
    [col,ninc i,ndiv (nv "sum") (nc limbRadix)] 2
  nfunction "tlean_k_mag_row" ["src","dst","scale","offset"]
    (nseq [nbind "last" row,kWrite dst (ninc (nadd (kLen src) offset)) (nv "last")])

/-- Accumulate positive and negative rows independently. An all-ones
    column followed by another all-ones column needs no interior row.
    Scratch P and N are distinct from all operands and the destination. -/
private def kMagMul : MLIRFunc :=
  let a := nv "a"
  let b := nv "b"
  let p := nc MAG_P
  let q := nc MAG_N
  let i := nv "i"
  let x := nv "x"
  let size := nv "size"
  let add := fun (dst : NX) (k : NX) =>
    ncall "tlean_k_mag_row" [b,dst,k,nminus i 1]
  let step := nseq
    [ nbind "x" (nadd (kDigit a i) (nv "carry"))
    , nbind "small" (nlt x (nc (limbRadix-1)))
    , nbranch (nv "small") (nbranch x (add p x) (nc 0))
        (nbranch (nis x (limbRadix-1)) (add q (nc 1)) (nc 0))
    , nlt i (ninc (kLen a)) ]
  let rows := nloop "rows" ["more","i","carry"] [nc 1,nc 1,nc 0]
    [step,ninc i,nnot (nv "small")] 2
  let zero := fun (dst : NX) =>
    nseq [ncall "tlean_k_mag_fill" [dst,nc 0,size,nc 0],kFinish dst size]
  let work := nseq
    [ zero p,zero q,rows
    , ncall "tlean_k_mag_linear" [p,q,nv "dst",nc 1] ]
  nfunction "tlean_k_mag_mul" ["a","b","dst"]
    (nseq [nbind "size" (ninc (nadd (kLen a) (kLen b))),
      nrequire (nlt size (nc (limbLimit+1))),nbranch nok work (nc 0)])

/-- Write a shift as a whole-column offset and a residual factor in
    1..2^31. A right shift beyond the complete magnitude gives zero. -/
private def kMagShiftInto : MLIRFunc :=
  let x := nv "x"
  let out := nv "out"
  let n := nv "amount"
  let left := nv "left"
  let skip := nv "skip"
  let factor := nv "factor"
  let split := nv "split"
  let i := nv "i"
  let j := nv "j"
  let size := nv "size"
  let up := nseq
    [ nbind "j" (nsub i skip)
    , nbind "prior" (nbranch (nlt (nc 1) j) (kDigit x (nminus j 1)) (nc 0))
    , nadd (nrem (nmul (kDigit x j) factor) (nc limbRadix)) (ndiv (nv "prior") split) ]
  let down := nseq
    [ nbind "from" (nadd i skip)
    , nadd (ndiv (kDigit x (nv "from")) factor)
        (nmul (nrem (kDigit x (ninc (nv "from"))) factor) split) ]
  let step := nseq
    [ kWrite out i (nbranch left (nbranch (nlt skip i) up (nc 0)) down)
    , nlt i size ]
  let scan := nloop "shift" ["more","i"] [nc 1,nc 1] [step,ninc i] 1
  let write := nseq
    [ nbind "grow" (nnot (nlt (kRead x (kLen x)) split))
    , nbind "size" (nbranch left (nadd (nadd (kLen x) skip) (nv "grow")) (nsub (kLen x) skip))
    , nrequire (nlt size (nc (limbLimit+1)))
    , nbranch nok (nseq [scan,ncall "tlean_k_mag_trim" [out,size]]) (nc 0) ]
  nfunction "tlean_k_mag_shift_into" ["x","out","amount","left"]
    (nseq
      [ nbind "skip" (ndiv n (nc 32))
      , nbind "factor" (nb MLIROp.shli64 (nc 1) (nrem n (nc 32)))
      , nbind "split" (ndiv (nc limbRadix) factor)
      , nbranch nok (nbranch (nor left (nlt skip (kLen x))) write (kSingle out (nc 0))) (nc 0) ])

private def kMagShift : MLIRFunc :=
  let x := nc MAG_A
  let out := nc MAG_C
  nfunction "tlean_k_mag_shift" ["value","amount","left"]
    (nseq [ncall "tlean_k_mag_open" [nv "value",x],
      nbranch nok (ncall "tlean_k_mag_shift_into" [x,out,nv "amount",nv "left"]) (nc 0),
      nbranch nok (ncall "tlean_k_mag_close" [out]) (nc 0)])

/-- A and C alternate as base buffers. B and D alternate as
    accumulator buffers. Each multiply reads the old base, including
    the multiply on the last set bit. P and N belong to kMagMul. -/
private def kMagPow : MLIRFunc :=
  let n := nv "n"
  let base := nv "base"
  let acc := nv "acc"
  let fresh := nv "fresh"
  let dst := nv "dst"
  let left := nv "left"
  let odd := nv "odd"
  let more := nv "more"
  let step := nseq
    [ nbind "odd" (nrem left (nc 2))
    , nbind "more" (nlt (nc 1) left)
    , nbranch odd (ncall "tlean_k_mag_mul" [acc,base,dst]) (nc 0)
    , nbranch (nand nok more) (ncall "tlean_k_mag_mul" [base,base,fresh]) (nc 0)
    , nand nok more ]
  let power := nloop "power" ["go","left","base","acc","fresh","dst"]
    [ nlt (nc 0) n,n,nc MAG_A,kSingle (nc MAG_B) (nc 1),nc MAG_C,nc MAG_D ]
    [ step,ndiv left (nc 2),nbranch more fresh base,nbranch odd dst acc,
      nbranch more base fresh,nbranch odd acc dst ] 3
  nfunction "tlean_k_mag_pow" ["n"]
    (nseq [nrequire (nlt n (nc limbPowerBound)),nbranch nok power (nc 0)])

/-- One word divisor. Accumulate the remainder from high to low.
    The distance to the divisor bounds the live doubling branch. -/
private def kMagWordMod : MLIRFunc :=
  let a := nc MAG_A
  let c := nc MAG_C
  let d := nv "d"
  let i := nv "i"
  let j := nv "j"
  let r := nv "r"
  let gap := nv "gap"
  let digit := kRead a (ninc (ndiv j (nc 32)))
  let step := nseq
    [ nbind "j" (nminus i 1)
    , nbind "bit" (nand (nb MLIROp.shrui64 digit (nrem j (nc 32))) (nc 1))
    , nbind "gap" (nsub d r)
    , nbind "twice" (nbranch (nlt r gap) (nadd r r) (nsub r gap))
    , nbind "sum" (nadd (nv "twice") (nv "bit"))
    , nlt (nc 0) j ]
  let scan := nloop "remainder" ["go","i","r"]
    [nc 1,nmul (kLen a) (nc 32),nc 0]
    [step,j,nbranch (neqv (nv "sum") d) (nc 0) (nv "sum")] 2
  let v := nv "v"
  nfunction "tlean_k_mag_word_mod" ["d"]
    (nseq [nbind "v" scan,kWrite c (nc 1) (nrem v (nc limbRadix)),
      nbranch (nlt v (nc limbRadix)) (kFinish c (nc 1))
        (nseq [kWrite c (nc 2) (ndiv v (nc limbRadix)),kFinish c (nc 2)])])

/-- Only called on nonzero, trimmed columns. -/
private def kMagBits : MLIRFunc :=
  let a := nv "a"
  let top := nv "top"
  let bits := nloop "bits" ["go","top","bits"]
    [nc 1,kRead a (kLen a),nc 0]
    [nlt (nc 1) top,ndiv top (nc 2),ninc (nv "bits")] 2
  nfunction "tlean_k_mag_bits" ["a"]
    (nadd (nmul (nminus (kLen a) 1) (nc 32)) bits)

/-- Subtract the largest shifted divisor that fits. The new remainder
    is smaller than this shift, so a quotient bit is written at most
    once. Only A and P exchange roles. B, C and D stay fixed. -/
private def kMagDivide : MLIRFunc :=
  let a := nc MAG_A
  let b := nc MAG_B
  let c := nc MAG_C
  let d := nc MAG_D
  let r := nv "r"
  let dst := nv "dst"
  let gap := nv "gap"
  let count := nv "count"
  let i := nv "i"
  let cmp := fun (x : NX) (y : NX) => nis (ncall "tlean_k_wide_cmp" [x,y]) 1
  let align := fun (k : NX) => ncall "tlean_k_mag_shift_into" [b,d,k,nc 1]
  let adjust := nseq
    [ nrequire (nlt (nc 0) gap)
    , nbranch nok (align (nminus gap 1)) (nc 0),nminus gap 1 ]
  let take := nseq
    [ nbind "i" (ninc (ndiv count (nc 32)))
    , nbind "bit" (nb MLIROp.shli64 (nc 1) (nrem count (nc 32)))
    , kWrite c i (nadd (kRead c i) (nv "bit"))
    , ncall "tlean_k_mag_linear" [r,d,dst,nc 1]
    , nand nok (nnot (cmp dst b)) ]
  let step := nseq
    [ nbind "gap" (nsub (ncall "tlean_k_mag_bits" [r]) (nv "width"))
    , align gap
    , nbind "count" (nbranch (nbranch nok (cmp r d) (nc 0)) adjust gap)
    , nbranch nok take (nc 0) ]
  let loop := nloop "div" ["run","r","dst"] [nnot (cmp a b),a,nc MAG_P]
    [step,dst,r] 1
  nfunction "tlean_k_mag_divide" ["quotient"]
    (nseq [nbind "width" (ncall "tlean_k_mag_bits" [b]),
      nbind "length" (kLen a),ncall "tlean_k_mag_fill" [c,nc 0,nv "length",nc 0],
      nbind "residue" loop,nbranch nok (nbranch (nv "quotient")
        (ncall "tlean_k_mag_trim" [c,nv "length"]) (nv "residue")) (nc 0)])

/-- For a one-limb divisor (also 2^32), both the previous remainder
    and next digit fit into one word. The quotient has at most as many
    columns as the input. A single scan also gives the remainder. -/
private def kMagShort : MLIRFunc :=
  let a := nc MAG_A
  let c := nc MAG_C
  let d := nv "d"
  let i := nv "i"
  let value := nv "value"
  let step := nseq
    [ nbind "value" (nadd (nmul (nv "r") (nc limbRadix)) (kRead a i))
    , kWrite c i (ndiv value d)
    , nlt (nc 1) i ]
  let scan := nloop "short" ["go","i","r"] [nc 1,kLen a,nc 0]
    [step,nminus i 1,nrem value d] 2
  nfunction "tlean_k_mag_short" ["d","quotient"]
    (nseq [nbind "last" scan,nbranch (nv "quotient")
      (ncall "tlean_k_mag_trim" [c,kLen a]) (kSingle c (nv "last"))])

private def kMagDivMod : MLIRFunc :=
  let a := nc MAG_A
  let c := nc MAG_C
  let y := nv "y"
  let word := nis (nget OFF_E_TAG y) 7
  let value := nget OFF_E_A y
  let div := nv "quotient"
  let zero := kSingle c (nc 0)
  let other := nbranch (nand word (nnot div))
    (ncall "tlean_k_mag_word_mod" [value]) (ncall "tlean_k_mag_divide" [div])
  nfunction "tlean_k_mag_divmod" ["y","quotient"]
    (nbranch (nand word (nnot value)) (nbranch div zero a)
      (nbranch (nand word (nis value 1)) (nbranch div a zero)
        (nbranch (nand word (nlt value (nc (limbRadix+1))))
          (ncall "tlean_k_mag_short" [value,div]) other)))

private def kMagOp : MLIRFunc :=
  let op := nv "op"
  let x := nv "x"
  let y := nv "y"
  let isOp := fun (slot : Nat) => neqv op (nread slot)
  let a := nc MAG_A
  let b := nc MAG_B
  let c := nc MAG_C
  let compare := nseq
    [ nbind "order" (ncall "tlean_k_wide_cmp" [a,b])
    , nbind "test" (nbranch (isOp K_NAT_BEQ_CID) (nnot (nv "order")) (nlt (nv "order") (nc 2)))
    , kConst (nbranch (nv "test") (nread K_BOOL_TRUE_CID) (nread K_BOOL_FALSE_CID)) ]
  let linear := ncall "tlean_k_mag_linear" [a,b,c,isOp K_NAT_SUB_CID]
  let word := nis (nget OFF_E_TAG y) 7
  let exponent := nget OFF_E_A y
  let tiny := nand (nis (kLen a) 1) (nlt (kRead a (nc 1)) (nc 2))
  let power := nbranch (isOp K_NAT_POW_CID)
    (nbranch (nand word (nnot exponent)) (kSingle c (nc 1))
      (nbranch tiny a (nbranch word (ncall "tlean_k_mag_pow" [exponent]) (nc 0)))) (nc 0)
  let divide := nbranch (nor (isOp K_NAT_DIV_CID) (isOp K_NAT_MOD_CID))
    (ncall "tlean_k_mag_divmod" [y,isOp K_NAT_DIV_CID]) power
  let compute := nbranch (isOp K_NAT_MUL_CID) (ncall "tlean_k_mag_mul" [a,b,c])
    (nbranch (nany [nnot y,isOp K_NAT_ADD_CID,isOp K_NAT_SUB_CID]) linear divide)
  let arithmetic := nseq [nbind "out" compute,
    nbranch (nand nok (nlt (nc 0) (nv "out")))
      (ncall "tlean_k_mag_close" [nv "out"]) (nc 0)]
  nfunction "tlean_k_mag_op" ["op","x","y"]
    (nseq [ncall "tlean_k_mag_open" [x,a]
      , nbranch y (ncall "tlean_k_mag_open" [y,b]) (kSingle b (nc 1))
      , nbranch nok (nbranch (nor (isOp K_NAT_BEQ_CID) (isOp K_NAT_BLE_CID))
          compare arithmetic) (nc 0) ])

private def kMagMajor : MLIRFunc :=
  let a := nc MAG_A
  let b := nc MAG_B
  let c := nc MAG_C
  nfunction "tlean_k_mag_major" ["major","succ"]
    (nseq [ncall "tlean_k_mag_open" [nv "major",a],kSingle b (nc 1),
      nbranch nok (ncall "tlean_k_mag_linear" [a,b,c,nc 1]) (nc 0),
      nbranch nok (kApp (kConst (nv "succ")) (ncall "tlean_k_mag_close" [c])) (nc 0)])

/-- A checked wide literal has no word representation. Recover a
    constructor major only at recursor demand. -/
private def kWideMajor : MLIRFunc :=
  let a := nc kDigitsA
  let b := nc kDigitsB
  let c := nc kDigitsC
  let succ := nv "succ"
  let expand := nseq
    [ ncall "tlean_k_wide_expand" [nv "major",a],kSingle b (nc 1)
    , nbind "pred" (ncall "tlean_k_wide_sub" [a,b,c])
    , nbranch (nand nok (nlt (nc 0) (nv "pred")))
        (kApp (kConst succ) (ncall "tlean_k_wide_encode" [nv "pred"])) (nv "major") ]
  nfunction "tlean_k_wide_major" ["major"]
    (nseq [nbind "succ" (nread K_NAT_SUCC_CID),
      nbranch (nlt (nc 0) succ)
        (nbranch (kMagLarge (nv "major")) (ncall "tlean_k_mag_major" [nv "major",succ])
          expand) (nv "major")])

/-- Run only after word reduction fails. Do not interpret a table ID as
    a word or an open term as a literal. The zero RHS denotes successor. -/
private def kWideOp : MLIRFunc :=
  let op := nv "op"
  let x := nv "x"
  let y := nv "y"
  let isOp := fun (slot : Nat) => neqv op (nread slot)
  let literal := fun (arg : NX) =>
    nor (nis (nget OFF_E_TAG arg) 7) (nis (nget OFF_E_TAG arg) wideNatTag)
  let succ := nand (nnot y) (isOp K_NAT_SUCC_CID)
  let a := nc kDigitsA
  let b := nc kDigitsB
  let c := nc kDigitsC
  let compare := nseq
    [ nbind "order" (ncall "tlean_k_wide_cmp" [a,b])
    , nbind "test" (nbranch (isOp K_NAT_BEQ_CID) (nnot (nv "order")) (nlt (nv "order") (nc 2)))
    , kConst (nbranch (nv "test") (nread K_BOOL_TRUE_CID) (nread K_BOOL_FALSE_CID)) ]
  let tiny := fun (buf : NX) (bound : Nat) =>
    nand (nis (kLen buf) 1) (nlt (kRead buf (nc 1)) (nc bound))
  let power := nbranch (isOp K_NAT_POW_CID)
    (nbranch (tiny b 1) (kSingle c (nc 1))
      (nbranch (tiny a 2) a (nbranch (nis (nget OFF_E_TAG y) 7)
        (ncall "tlean_k_wide_pow" [a,nget OFF_E_A y]) (nc 0)))) (nc 0)
  let difference := nbranch (isOp K_NAT_SUB_CID) (ncall "tlean_k_wide_sub" [a,b,c])
    (nbranch (nor (isOp K_NAT_DIV_CID) (isOp K_NAT_MOD_CID))
      (ncall "tlean_k_wide_divmod" [a,b,isOp K_NAT_DIV_CID]) power)
  let compute := nbranch (nor succ (isOp K_NAT_ADD_CID))
    (ncall "tlean_k_wide_add" [a,b,c])
    (nbranch (isOp K_NAT_MUL_CID) (ncall "tlean_k_wide_mul" [a,b,c]) difference)
  let arithmetic := nseq [nbind "out" compute,
    nbranch (nand nok (nlt (nc 0) (nv "out")))
      (ncall "tlean_k_wide_encode" [nv "out"]) (nc 0)]
  let wide := nseq
    [ ncall "tlean_k_wide_expand" [x,a]
    , nbranch succ (kSingle b (nc 1)) (ncall "tlean_k_wide_expand" [y,b])
    , nbranch nok (nbranch (nor (isOp K_NAT_BEQ_CID) (isOp K_NAT_BLE_CID))
        compare arithmetic) (nc 0) ]
  nfunction "tlean_k_wide_op" ["op","x","y"]
    (nbranch (nread K_EXPORT_MASK)
      (nbranch (nall [nok,nlt (nc 0) op,literal x,nor succ (literal y)])
        (nbranch (nany [kMagLarge x,kMagLarge y,
            nall [isOp K_NAT_POW_CID,nis (nget OFF_E_TAG y) 7,
              nor (nis (nget OFF_E_TAG x) wideNatTag) (nlt (nc 128) (nget OFF_E_A y))],
            nand (nany [isOp K_NAT_MUL_CID,isOp K_NAT_ADD_CID,succ])
              (nor (nis (nget OFF_E_TAG x) wideNatTag) (nis (nget OFF_E_TAG y) wideNatTag))])
          (ncall "tlean_k_mag_op" [op,x,y]) wide) (nc 0))
      (nc 0))

/-- Both arguments reach a literal before either scratch input is
    opened. Missing high columns denote zero for all three tables. -/
private def kBitOp : MLIRFunc :=
  let op := nv "op"
  let x := nv "x"
  let y := nv "y"
  let a := nc MAG_A
  let b := nc MAG_B
  let c := nc MAG_C
  let i := nv "i"
  let len := nv "len"
  let useAnd := nv "useAnd"
  let useOr := nv "useOr"
  let word := fun (e : NX) => nis (nget OFF_E_TAG e) 7
  let literal := fun (e : NX) => nor (word e) (nis (nget OFF_E_TAG e) wideNatTag)
  let opAt := fun (l : NX) (r : NX) =>
    nbranch useAnd (nand l r) (nbranch useOr (nor l r) (nb MLIROp.xori64 l r))
  let step := nseq
    [ nbind "u" (kDigit a i),nbind "v" (kDigit b i)
    , kWrite c i (opAt (nv "u") (nv "v")),nlt i len ]
  let scan := nloop "bits" ["go","i"] [nc 1,nc 1] [step,ninc i] 1
  let wide := nseq
    [ ncall "tlean_k_mag_open" [x,a],ncall "tlean_k_mag_open" [y,b]
    , nbind "len" (nbranch (nlt (kLen a) (kLen b)) (kLen b) (kLen a))
    , nbranch nok (nseq [scan,ncall "tlean_k_mag_trim" [c,len],
        ncall "tlean_k_mag_close" [c]]) (nc 0) ]
  let value := nbranch (nand (word x) (word y))
    (kWord (opAt (nget OFF_E_A x) (nget OFF_E_A y))) wide
  nfunction "tlean_k_bit_op" ["op","lhs","rhs","fuel"]
    (nseq [nbind "useAnd" (neqv op (nread K_NAT_LAND_CID)),
      nbind "useOr" (neqv op (nread K_NAT_LOR_CID)),
      nbind "x" (ncall "tlean_k_whnf" [nv "lhs",nv "fuel"]),
      nbind "y" (ncall "tlean_k_whnf" [nv "rhs",nv "fuel"]),
      nbranch (nall [nok,nlt (nc 0) op,nany [useAnd,useOr,neqv op (nread K_NAT_XOR_CID)],
          literal x,literal y]) value (nc 0)])

def kShiftLimit : Nat := 13607

/-- Normalize both arguments before entering the scratch columns.
    A shift count past the representable width cannot materialize a
    nonzero left shift. A right shift of that size is always zero. -/
private def kShift : MLIRFunc :=
  let left := nv "left"
  let fuel := nv "fuel"
  let x := nv "x"
  let y := nv "y"
  let v := nv "v"
  let n := nv "n"
  let word := fun (e : NX) => nis (nget OFF_E_TAG e) 7
  let literal := fun (e : NX) => nor (word e) (nis (nget OFF_E_TAG e) wideNatTag)
  let wh := fun (e : NX) => ncall "tlean_k_whnf" [e,fuel]
  let huge := nor (nnot (word y)) (nnot (nlt n (nc (limbLimit * 32))))
  let big := ncall "tlean_k_mag_shift" [x,n,left]
  let width := nloop "width" ["run","i","z"] [nlt (nc 0) n,n,nc 1]
    [nlt (nc 1) (nv "i"),nminus (nv "i") 1,nmul (nv "z") (nc 2)] 2
  let d := nv "d"
  let small := nseq
    [ nbind "d" width
    , nbranch left (nbranch (nlt (ndiv (nc 18446744073709551615) d) v)
        big (kWord (nmul v d))) (kWord (ndiv v d)) ]
  let value := nseq
    [ nbind "v" (nget OFF_E_A x),nbind "n" (nget OFF_E_A y)
    , nbranch (nand (word x) (nnot v)) x
        (nbranch huge (nbranch left (nv "original") (kWord (nc 0)))
          (nbranch (word x) (nbranch (nlt n (nc 64)) small
            (nbranch left big (kWord (nc 0)))) big)) ]
  nfunction "tlean_k_shift" ["original","lhs","rhs","left","fuel"]
    (nseq [nbind "x" (wh (nv "lhs")),nbind "y" (wh (nv "rhs")),
      nbranch (nand (literal x) (literal y)) value (nc 0)])

private def kPi (dom body : NX) : NX := kNode 5 dom body
private def kSort (level : NX) : NX := kNode 1 level (nc 0)
private def kNamedU (slot : Nat) (level : NX) : NX :=
  kNode 2 (nread slot) (ncall "tlean_k_level_cons" [level,nc 0])
private def kParam (params : NX) (i : Nat) : NX :=
  ncall "tlean_k_rebuild_level" [nc 4,nname (nplus params i),nc 0]
private def kProp : NX := kSort (nc 0)
private def kOne : NX := ncall "tlean_k_rebuild_level" [nc 1,nc 0,nc 0]

/-- Match signature syntax without delta reduction, proof irrelevance
    or eta. Compare every universe argument. Ignore binder names and annotations. -/

private def ndExactMemo (test : NX) : NX :=
  let x := nv "x"
  let y := nv "y"
  let fuel := nv "fuel"
  let gen := nv "generation"
  let slot := nv "slot"
  let hash := nadd (nadd (nmul x (nc 1777)) (nmul y (nc 31))) fuel
  let record := nseq
    [ nput ndExactLeft slot x,nput ndExactRight slot y
    , nput ndExactBudget slot fuel,nput ndExactGen slot gen,nc 1 ]
  let miss := nseq [nbind "equal" test,
    nbranch (nand (nv "equal") (nv "usable")) record (nv "equal")]
  nseq [nbind "generation" (nread K_SU_GEN),
    nbind "slot" (nand hash (nc (ndExactCapacity - 1))),
    nbind "usable" (nrange gen 1 typeMemoBase),
    nbranch (nall [nv "usable",neqv gen (nget ndExactGen slot),neqv x (nget ndExactLeft slot),
      neqv y (nget ndExactRight slot),neqv fuel (nget ndExactBudget slot)]) (nc 1) miss]

private def ndExactType : MLIRFunc :=
  let x := nv "x"
  let y := nv "y"
  let tag := nv "tag"
  let xl := nv "xl"
  let yl := nv "yl"
  let xr := nv "xr"
  let yr := nv "yr"
  let levels := fun (a : NX) (b : NX) => ncall "tlean_k_u_eq_rec" [a,b,nc 8]
  let sameUs := ncall "tlean_nd_same_levels" [xr,yr]
  let recur := fun (a : NX) (b : NX) => ncall "tlean_nd_exact" [a,b,nminus (nv "fuel") 1]
  let letFields := nbranch (recur xl yl)
    (nbranch (recur xr yr) (recur (nget OFF_E_C x) (nget OFF_E_C y)) (nc 0)) (nc 0)
  let projFields := nbranch (nand (neqv xl yl) (neqv xr yr))
    (recur (nget OFF_E_C x) (nget OFF_E_C y)) (nc 0)
  let atomTag := nany [nis tag 7,nis tag wideNatTag,nis tag E_FVAR_TAG]
  let litEq := ncall "tlean_k_literal_eq" [xr,yr,nget OFF_E_C x,nget OFF_E_C y]
  let same := nseq
    [ nbind "xl" (nget OFF_E_A x),nbind "yl" (nget OFF_E_A y)
    , nbind "xr" (nget OFF_E_B x),nbind "yr" (nget OFF_E_B y)
    , nbranch (nis tag 0) (neqv xl yl)
        (nbranch (nis tag 1) (levels xl yl)
          (nbranch (nis tag 2) (nand (neqv xl yl) sameUs)
            (nbranch (nrange tag 3 6)
              (nbranch (recur xl yl) (recur xr yr) (nc 0))
              (nbranch (nis tag 6) letFields
                (nbranch (nis tag 9) projFields
                  (nbranch atomTag (neqv xl yl)
                    (nbranch (nis tag 8) litEq (nc 0)))))))) ]
  nfunction "tlean_nd_exact" ["x","y","fuel"]
    (nseq [nbind "tag" (nget OFF_E_TAG x),
      nbranch (nall [nlt (nc 0) (nv "fuel"),nlt (nc 0) x,nlt (nc 0) y,
         neqv tag (nget OFF_E_TAG y)]) (nbranch (neqv x y) (nc 1) (ndExactMemo same)) (nc 0)])

private def nExact (ty expected : NX) : NX :=
  ncall "tlean_nd_exact" [ty,expected,nc 48]

private def ndCheckLogicalInd : MLIRFunc :=
  let t := nv "ind"
  let ids := nv "ids"
  let params := nv "params"
  let nonempty := nv "nonempty"
  let ctor := nv "intro"
  let ty := nget OFF_C_TY (ndecl t)
  let body := nget OFF_C_TY ctor
  let prod := nseq
    [ nrequire (nall [nshape params 4 0,nis (ncount t "numParams") 2,
        nExact ty (kPi kProp (kPi kProp kProp)),
        nExact body (ndIffIntroShape kPi kApp kBvar kProp (kConst (nread ndIff)))])
    , nbranch nok (nset ndIffChecked (nc 1)) (nc 0) ]
  let witness := nseq
    [ nrequire (nand (nshape params 4 1) (nis (ncount t "numParams") 1))
    , nbranch nok (nseq [nbind "u" (kParam params 1),
        nrequire (nExact ty (kPi (kSort (nv "u")) kProp)),
        nrequire (nExact body (ndNonemptyIntroShape kPi kApp kBvar
          (kSort (nv "u")) (kNamedU ndNonempty (nv "u"))))]) (nc 0)
    , nbranch nok (nset ndNonemptyChecked (nc 1)) (nc 0) ]
  nfunction "tlean_nd_logical" ["ind","ids","nonempty"]
    (nseq [nbind "params" (nfield t "levelParams"),
      nbind "intro" (nbranch nonempty (nread ndNonemptyIntro) (nread ndIffIntro)),
      nrequire (nall [nshape ids 4 1,nis (ncount t "numIndices") 0,
        ntag (nfield t "isRec") 5,neqv (nname (ninc ids)) ctor]),
      nbranch nok (nbranch nonempty witness prod) (nc 0)])

/-- Each accepted public axiom has one closed signature and specific
    previously checked dependencies. An unused placeholder is checked
    separately and never entered into the kernel environment. -/
private def kQuotLevel (u : NX) : NX :=
  nbranch (nread ndModern) (ncall "tlean_k_rebuild_level" [nc 2,kOne,u]) u

private def ndAxiomType : MLIRFunc :=
  let name := nv "name"
  let params := nv "params"
  let ty := nv "ty"
  let u := nv "u"
  let isName := fun (slot : Nat) => neqv name (nread slot)
  let ext := nall
    [ nshape params 4 0,nread ndIffChecked,nlt (nc 0) (nread K_EQ_REFL_CID)
    , nExact ty (ndPropExtShape kPi kApp kBvar kProp (kConst (nread ndIff)) (kNamedU ndEqName kOne)) ]
  let choice := nand (nread ndNonemptyChecked)
    (nExact ty (ndChoiceShape kPi kApp kBvar (kSort u) (kNamedU ndNonempty u)))
  let sound := nall
    [ nlt (nc 0) (nread K_QUOT_MK_CID),nlt (nc 0) (nread K_EQ_REFL_CID)
    , nExact ty (ndQuotSoundShape kPi kApp kBvar (kSort u) kProp
        (kNamedU ndQuot u) (kNamedU ndQuotMk u) (kNamedU ndEqName (kQuotLevel u))) ]
  let hole := nall
    [ nlt (nc 0) (nread K_BOOL_TRUE_CID),nnot (nread ndHoleSeen)
    , nExact ty (ndHoleShape kPi kBvar (kSort u) (kConst (nread ndBoolName))) ]
  let one := nseq
    [ nbind "u" (kParam params 1)
    , nbranch (isName ndChoice) choice
        (nbranch (isName ndQuotSound) sound (nbranch (isName ndHole) hole (nc 0))) ]
  nfunction "tlean_nd_axiom_type" ["name","params","ty"]
    (nbranch (isName ndExt) ext (nbranch (nshape params 4 1) one (nc 0)))

private def ndQuotType : MLIRFunc :=
  let name := nv "name"
  let params := nv "params"
  let ty := nv "ty"
  let kind := nv "kind"
  let u := nv "u"
  let v := nv "v"
  let su := kSort u
  let q := kNamedU ndQuot u
  let flag := fun (slot : Nat) (label : String) =>
    nand (neqv name (nread slot)) (nwordIs kind label)
  let defined := nlt (nc 0) (nread K_QUOT_CID)
  let mk := nlt (nc 0) (nread K_QUOT_MK_CID)
  let root := nand (nnot (nread K_QUOT_INIT)) (nExact ty (ndQuotFor kPi kBvar su kProp (kSort (kQuotLevel u))))
  let ctor := nand defined (nExact ty (ndQuotCtorShape kPi kApp kBvar su kProp q))
  let lift := nseq
    [ nbind "v" (kParam params 2),nall [defined,nlt (nc 0) (nread K_EQ_REFL_CID),
        nExact ty (ndQuotLiftShape kPi kApp kBvar su kProp (kSort v) q (kNamedU ndEqName v))] ]
  let ind := nand mk (nExact ty (ndQuotIndShape kPi kApp kBvar su kProp q (kNamedU ndQuotMk u)))
  nfunction "tlean_nd_quot_type" ["name","params","ty","kind"]
    (nseq
      [ nbind "u" (kParam params 1)
      , nbranch (nshape params 4 1)
          (nbranch (flag ndQuot "type") root (nbranch (flag ndQuotMk "ctor") ctor
            (nbranch (flag ndQuotInd "ind") ind (nc 0))))
          (nbranch (nand (nshape params 4 2) (flag ndQuotLift "lift")) lift (nc 0)) ])

/-- Reconstruct a closed reflexivity witness. Slot zero is disjoint
    from every NDJSON expression slot. Release it even on failure.
    Only the ordinary declaration checker can install the proof. -/
private def ndProveBool : MLIRFunc :=
  let obj := nv "obj"
  let name := nv "name"
  let ty := nv "ty"
  let eq := nread ndEqName
  let refl := nread K_EQ_REFL_CID
  let bool := nread ndBoolName
  let yes := nread K_BOOL_TRUE_CID
  let boolean := kConst bool
  let truth := kConst yes
  let base := kApp (kNamedU ndEqName kOne) boolean
  let proof := kApp2 (kNamedU K_EQ_REFL_CID kOne) boolean truth
  let lhs := nget OFF_E_A ty
  let shape := nbranch (nis (nget OFF_E_TAG ty) 3)
    (nbranch (nis (nget OFF_E_TAG lhs) 3)
      (nand (nExact (nget OFF_E_A lhs) base) (nExact (nget OFF_E_B ty) truth))
      (nc 0)) (nc 0)
  let ready := nall [nrange eq 1 C_CAP,nrange refl 1 C_CAP,neqv refl (nread ndReflName),
    nrange bool 1 C_CAP,nrange yes 1 C_CAP]
  let reserved := nany [neqv name (nread ndHole),neqv name (nread ndExt),
    neqv name (nread ndChoice),neqv name (nread ndQuotSound)]
  let eligible := nall [ntag (nfield obj "isUnsafe") 5,nnot reserved,
    nshape (nfield obj "levelParams") 4 0,ready,nnot (nget OFF_EXP_E_MAP (nc 0)),nok]
  let verify := nseq
    [ nbind "prior" (nread K_LET_PROOF)
    , nput OFF_EXP_E_MAP (nc 0) (nv "proof")
    , nbegin [name,nty obj,nc 0],nset K_LET_PROOF (nc 1)
    , ncommit 4262 0
    , nset K_LET_PROOF (nv "prior"),nput OFF_EXP_E_MAP (nc 0) (nc 0)
    , nbranch nok (nseq [nput OFF_C_VAL name (nc 0),nrecord]) (nc 0) ]
  let prove := nseq
    [ nbind "proof" proof
    , nbranch (nall [nlt (nc 0) (nv "proof"),nnot (nread K_ERR),nok]) verify nfail ]
  nfunction "tlean_nd_prove_bool" ["obj","name","ty"]
    (nbranch eligible (nbranch shape prove nfail) nfail)

private def ndReadPrimitive : MLIRFunc :=
  let obj := nv "obj"
  let name := nv "name"
  let isQuot := nv "isQuot"
  let params := nv "params"
  let ty := nv "ty"
  let validate := nbranch isQuot
    (ncall "tlean_nd_quot_type" [name,params,ty,nfield obj "kind"])
    (nand (ntag (nfield obj "isUnsafe") 5) (ncall "tlean_nd_axiom_type" [name,params,ty]))
  let remember := nbranch (neqv name (nread ndQuot))
    (nseq [nrequire (ncall "tlean_k_init_quot" []),nset K_QUOT_CID name])
    (nbranch (neqv name (nread ndQuotMk)) (nset K_QUOT_MK_CID name)
      (nbranch (neqv name (nread ndQuotLift)) (nset K_QUOT_LIFT_CID name)
        (nset K_QUOT_IND_CID name)))
  let install := nseq
    [ nbegin [name,nty obj],nparams obj,ncommit 56 0
    , nbranch (nand nok isQuot) (nseq [remember, ncall "tlean_nd_bump_epochs" []]) (nc 0)
    , nbranch nok (nseq [ncall "tlean_nd_release" [nc 0, nc E_SCRATCH_BASE], nrecord]) (nc 0) ]
  let quarantine := nseq
    [ nbind "sort" (ncall "tlean_k_infer_type" [ty,nc 256])
    , nbind "wh" (ncall "tlean_k_whnf" [nv "sort",nc 256])
    , nrequire (nall [nis (nget OFF_E_TAG (nv "wh")) 1,nnot (nread K_ERR)])
    , nbranch nok (nset ndHoleSeen (nc 1)) (nc 0) ]
  nfunction "tlean_nd_primitive" ["obj","isQuot"]
    (nseq
      [ ncall "tlean_par_flush" []
      , nrequire (nshape obj 3 4),nbind "name" (ndecl obj),ncontext obj,nscoped (nty obj)
      , nbind "params" (nfield obj "levelParams")
      , nbind "ty" (ndMapExpr (nty obj))
      , nrequire (nnot (nget OFF_C_DEF name))
      , nbind "primitive" (nbranch nok validate (nc 0))
      , nrequire (nnot (nread K_ERR))
      , nbranch nok (nbranch (nv "primitive")
          (nbranch (neqv name (nread ndHole)) quarantine install)
          (nbranch isQuot nfail (ncall "tlean_nd_prove_bool" [obj,name,ty]))) (nc 0)
      , ncall "tlean_par_clean_undecl" []
      , nbranch (nall [nread K_TRACE_REJECT, nany [nnot nok, nlt (nc 0) (nread K_ERR)]])
          (ncall "tlean_trace_reject_decl"
            [name, nread ndCommitted, nadd (nc 10) (nv "isQuot"), nok, nread K_ERR, nc 2])
          (nc 0)
      , nok ])

/-- Confirm that none of the constructor domains mentions the type.
    Run this check in a new traversal generation after checking the block.
    A single recursive constructor is insufficient evidence for eta. -/
private def ndNoSelf : MLIRFunc :=
  let e := nv "e"
  let owner := nv "owner"
  let fuel := nv "fuel"
  let t := nv "tag"
  let a := nv "a"
  let down := fun (expr : NX) => ncall "tlean_nd_no_self" [expr,owner,nminus fuel 1]
  let check := nseq
    [ nbind "tag" (nget OFF_E_TAG e),nbind "a" (nget OFF_E_A e)
    , nbranch (nor (nis t 2) (nis t 9)) (nrequire (nnot (neqv a owner))) (nc 0)
    , nbranch (nrange t 3 7) (nseq [down a,down (nget OFF_E_B e)]) (nc 0)
    , nbranch (nor (nis t 6) (nis t 9)) (down (nget OFF_E_C e)) (nc 0) ]
  nfunction "tlean_nd_no_self" ["e","owner","fuel"]
    (ndVisit ndVisited 2097151 e fuel check)

private def ndRegisterStructure : MLIRFunc :=
  let t := nv "ind"
  let owner := nv "owner"
  let ids := nv "ids"
  let recId := ndecl (nv "recInfo")
  let ctor := nv "ctor"
  let e := nv "e"
  let step := nseq
    [ ncall "tlean_nd_no_self" [nget OFF_E_A e,owner,nc 256]
    , nbind "body" (nget OFF_E_B e),nand nok (nis (nget OFF_E_TAG (nv "body")) 5) ]
  let enable := nseq
    [ nbind "ctor" (nname (ninc ids)),nbind "ty" (nget OFF_C_TY ctor)
    , nset ndScopeEmpty (nc 0)
    , nbind "stSid" (ninc (nread ndNextScopeId))
    , nset ndNextScopeId (nv "stSid")
    , nset ndScopeId (nv "stSid")
    , nloop "domains" ["more","e"] [nis (nget OFF_E_TAG (nv "ty")) 5,nv "ty"]
        [step,nv "body"] 1
    , nbranch nok
        (nseq [nput OFF_C_CTORS owner ctor,nput OFF_C_CTORS recId owner]) (nc 0) ]
  nfunction "tlean_nd_structure" ["ind","ids","recInfo"]
    (nseq [nbind "owner" (ndecl t),
      nbranch (nall [nshape ids 4 1,nis (ncount t "numIndices") 0,ntag (nfield t "isRec") 5,
          nis (nget OFF_C_STRUCT owner) 1,
          nbranch (nread ndModern) (ntag (nfield t "hasEta") 6) (nnot (nget OFF_C_ISPROP owner))])
        enable (nc 0),
      nbranch (nand nok (ntag (nfield (nv "recInfo") "k") 6))
        (nput OFF_C_CTORS recId (nadd (nc C_CAP) (nname (ninc ids)))) (nc 0)])

/-- Use the constructor registered for a checked, non-recursive, unindexed
    structure. The number of parameters must match the type application. -/
private def kEmptyStructure : MLIRFunc :=
  let ty := nv "ty"
  let fuel := nv "fuel"
  let body := nv "body"
  let step := nseq
    [ nbind "parent" (nget OFF_E_A body),nis (nget OFF_E_TAG (nv "parent")) 3 ]
  let head := nv "head"
  let owner := nv "owner"
  let ctor := nv "ctor"
  let checked := nseq
    [ nbind "ctor" (nget OFF_C_CTORS owner)
    , nbranch (nall [nrange ctor 1 C_CAP,nis (nget OFF_C_DEF owner) 3,
          nis (nget OFF_C_STRUCT owner) 1,neqv (nget OFF_C_IND_NP owner) (nv "argc")])
        (nbranch (nread ndModern)
          (ncall "tlean_k_unique_family" [owner,ctor,nv "argc",head,nv "root",nminus fuel 1])
          (nall [nnot (nget OFF_C_ISPROP owner),nnot (nget OFF_C_SFIELDS owner),
            nnot (nget ndCtorFields ctor)])) (nc 0) ]
  let arrow := nseq
    [ nbind "saved" (nread K_CTX_LEN)
    , nbind "ok" (nbranch (ncall "tlean_k_open_binder" [nget OFF_E_A head])
        (ncall "tlean_k_empty_structure" [nget OFF_E_B head,nminus fuel 1]) (nc 0))
    , nset K_CTX_LEN (nv "saved"),nv "ok" ]
  let inspect := nseq
    [ nbind "root" (ncall "tlean_k_whnf" [ty,fuel])
    , nbind "head" (nloop "peel" ["more","body","count"]
        [nis (nget OFF_E_TAG (nv "root")) 3,nv "root",nc 0]
        [step,nv "parent",ninc (nv "count")] 1)
    , nbind "argc" (fun i => ([],Reg.proj "peel" 2,i))
    , nbind "owner" (nget OFF_E_A head)
    , nbranch (nand (nis (nget OFF_E_TAG head) 2) (nrange owner 1 C_CAP)) checked
        (nbranch (nall [nread ndModern,nnot (nv "argc"),nis (nget OFF_E_TAG head) 5])
          arrow (nc 0)) ]
  nfunction "tlean_k_empty_structure" ["ty","fuel"]
    (nbranch (nand (nlt (nc 0) (nread K_EXPORT_MASK)) (nlt (nc 1) fuel)) inspect (nc 0))

private def kHeadNode : MLIRFunc :=
  let e := nv "e"
  nfunction "tlean_k_head_node" ["expr"]
    (nloop "head" ["go","e"] [nis (nget OFF_E_TAG (nv "expr")) 3,nv "expr"]
      [nseq [nbind "fn" (nget OFF_E_A e),nis (nget OFF_E_TAG (nv "fn")) 3],nv "fn"] 1)

/-- A pending group has no published rule. For a published group,
    use only an owner with a previously verified eta constructor. -/
private def kAuxiliaryEta : MLIRFunc :=
  let rule := nv "rule"
  let ctor := nv "ctor"
  let owner := nv "owner"
  let ready := nall [nis (nget OFF_C_DEF ctor) 4,nis (nget OFF_C_DEF owner) 3,
    nis (nget OFF_C_STRUCT owner) 1,neqv (nget OFF_C_CTORS owner) ctor,
    neqv (ninc (nget OFF_C_IND_NP owner)) (nv "stored")]
  let inspect := nseq
    [ nbind "owner" (nget OFF_CTOR_OWNER ctor)
    , nbranch (nrange owner 1 C_CAP) (nbranch ready owner (nc 0)) (nc 0) ]
  nfunction "tlean_k_auxiliary_eta" ["rid","stored"]
    (nseq [nbind "rule" (nget OFF_C_REC_RULES (nv "rid")),
      nbranch (nrange rule 1 P_CAP)
        (nseq [nbind "ctor" (nget OFF_P_VAL rule),
          nbranch (nrange ctor 1 C_CAP) inspect (nc 0)]) (nc 0)])

private def kAuxiliaryPrefix : MLIRFunc :=
  let ty := nv "ty"
  let count := nv "count"
  let ctor := nv "ctor"
  let owner := nv "owner"
  let descend := nseq
    [ nbind "left" (ncall "tlean_k_auxiliary_prefix"
        [nget OFF_E_A ty,owner,ctor,nminus count 1])
    , nbranch (nv "left") (kApp (nv "left") (nget OFF_E_B ty)) (nc 0) ]
  let base := nbranch (nand (nis (nget OFF_E_TAG ty) 2) (neqv (nget OFF_E_A ty) owner))
    (kNode 2 ctor (nget OFF_E_B ty)) (nc 0)
  nfunction "tlean_k_auxiliary_prefix" ["ty","owner","ctor","count"]
    (nbranch count (nbranch (nis (nget OFF_E_TAG ty) 3) descend (nc 0)) base)

/-- Record missing type evidence before returning an unchanged major.
    This keeps a shallow trial from settling a later, deeper one. -/
private def kMarkMissingType : NX :=
  nlet1 (nread K_WH_TRIPS) (fun trips =>
    nbranch (nlt trips (nc typeMemoBase))
      (nset K_WH_TRIPS (ninc trips)) (nc 0))

/-- Open the checked head below exactly the supplied applications.
    Zero delegates to the already computed weak head of the major. -/
private def kTheoremSpine : MLIRFunc :=
  let e := nv "e"
  let fuel := nv "fuel"
  let tag := nget OFF_E_TAG e
  let a := nget OFF_E_A e
  let b := nget OFF_E_B e
  let body := nv "body"
  let args := nseq
    [ nbind "fn" (ncall "tlean_k_theorem_spine" [a,nminus fuel 1])
    , nbranch (nv "fn") (kApp (nv "fn") b) (nc 0) ]
  let constant := nseq
    [ nbind "body" (nget OFF_CHECKED_THEOREM a)
    , nbranch (nall [nis (nget OFF_C_DEF a) 2,nnot (nget OFF_C_VAL a),nlt (nc 0) body,
        neqv (ncall "tlean_k_pool_len" [b]) (nget OFF_C_NPARAMS a)])
        (ncall "tlean_k_e_subst_u" [body,nget OFF_C_UPARAMS a,b,nc streamTermDepth]) (nc 0) ]
  nfunction "tlean_k_theorem_spine" ["e","fuel"]
    (nbranch fuel (nbranch (nis tag 3) args
      (nbranch (nand (nis tag 2) (nrange a 1 C_CAP)) constant (nc 0))) (nc 0))

/-- Legacy proof bodies are needed when a recursor actually demands
    the constructor fields. They remain folded during ordinary conversion. -/
private def kTheoremMajor : MLIRFunc :=
  let rid := nv "rid"
  let major := nv "major"
  let fuel := nv "fuel"
  let rule := nget OFF_C_REC_RULES rid
  let ctor := nv "ctor"
  let owner := nv "ind"
  let expand := nseq
    [ nbind "opened" (ncall "tlean_k_theorem_spine" [major,fuel])
    , nbranch (nv "opened") (ncall "tlean_k_whnf" [nv "opened",nminus fuel 1]) major ]
  let check := nseq
    [ nbind "ind" (nget OFF_CTOR_OWNER ctor)
    , nbranch (nall [nis (nget OFF_C_DEF ctor) 4,nrange owner 1 C_CAP,
        nlt (nc 0) (nget ndCtorFields ctor)])
        (nbranch (nis (nget OFF_C_ISPROP owner) 1) expand major) major ]
  nfunction "tlean_k_theorem_major" ["rid","major","fuel"]
    (nbranch (nall [nnot (nread ndModern),
        nis (nget OFF_C_REC_NMIN rid) 1,nrange rule 1 P_CAP])
      (nbranch (nlt (nc 1) fuel)
        (nseq [nbind "ctor" (nget OFF_P_VAL rule),
          nbranch (nrange ctor 1 C_CAP) check major])
        (nseq [kMarkMissingType,major])) major)

/-- Apply the original constructor to the parameters and to projections
    of the neutral major. The ordinary checked iota rule consumes the result.
    Existing constructors and terms of any other type are left alone. -/
private def kStructMajor : MLIRFunc :=
  let owner := nv "owner"
  let ctor := nv "ctor"
  let major := nv "major"
  let np := nv "np"
  let args := nv "args"
  let fuel := nv "fuel"
  let h := nv "head"
  let f := nv "fields"
  let stored := nv "stored"
  let ordinary := nloop "params" ["more","i","out","rest"]
    [nlt (nc 0) np,nc 0,kNode 2 ctor (nget OFF_E_B h),args]
    [ nlt (ninc (nv "i")) np,ninc (nv "i"),
      kApp (nv "out") (nget OFF_P_VAL (nv "rest")),nget OFF_P_NEXT (nv "rest") ] 2
  let params := nbranch stored (ncall "tlean_k_auxiliary_prefix"
    [nv "wh",owner,ctor,nminus stored 1]) ordinary
  let proj := ncall "tlean_k_alloc_e" [nc 9,owner,nv "j",major]
  let project := nseq
    [ nbind "fields" (nget ndCtorFields ctor)
    , nloop "project" ["again","j","acc"] [nlt (nc 0) f,nc 0,nv "rebuilt"]
        [nlt (ninc (nv "j")) f,ninc (nv "j"),kApp (nv "acc") proj] 2 ]
  let expand := nseq [nbind "rebuilt" params,nbranch (nv "rebuilt") project major]
  let neutral := nseq
    [ nbind "ty" (ncall "tlean_k_infer_type" [major,nminus fuel 1])
    , nbranch (nv "ty") (nc 0) kMarkMissingType
    , nbind "wh" (ncall "tlean_k_whnf" [nv "ty",nminus fuel 1])
    , nbind "head" (ncall "tlean_k_head_node" [nv "wh"])
    , nbranch (nand (nis (nget OFF_E_TAG h) 2) (neqv (nget OFF_E_A h) owner)) expand major ]
  let known := nseq
    [ nbind "ctor" (nget OFF_C_CTORS owner)
    , nbranch (neqv (ncall "tlean_k_app_head" [major]) ctor) major neutral ]
  nfunction "tlean_k_struct_major" ["rid","np","args","major","fuel"]
    (nseq [nbind "stored" (nget OFF_REC_MAJOR_PARAMS (nv "rid")),
      nbind "owner" (nbranch stored (ncall "tlean_k_auxiliary_eta" [nv "rid",stored])
        (nget OFF_C_CTORS (nv "rid"))),
      nbranch (nis (nget OFF_E_TAG major) wideNatTag) (ncall "tlean_k_wide_major" [major])
        (nbranch (nand (nlt (nc 0) owner) (nlt (nc 0) major))
          (nbranch (nlt (nc 1) fuel)
            (nbranch (nlt owner (nc C_CAP)) known
              (ncall "tlean_k_proof_major" [nminus owner C_CAP,np,args,major,nminus fuel 1]))
            (nseq [kMarkMissingType,major]))
          (ncall "tlean_k_theorem_major" [nv "rid",major,fuel]))])


/-- A meeting point can expose addition via a type class projection.
    Keep the common term folded. Require exact monomorphic primitive
    applications after exposure, then compare only the two offsets. -/
private def kOffsetApart : MLIRFunc :=
  let lhs := nv "lhs"
  let rhs := nv "rhs"
  let add := nv "add"
  let fn := fun (e : NX) => nget OFF_E_A e
  let arg := fun (e : NX) => nget OFF_E_B e
  let base := fun (e : NX) => arg (fn e)
  let tag := fun (e : NX) (t : Nat) => nis (nget OFF_E_TAG e) t
  let binary := fun (e : NX) => nbranch (tag e 3) (tag (fn e) 3) (nc 0)
  let valid := fun (e : NX) => nbranch (binary e) (kIsMono (fn (fn e)) add) (nc 0)
  let x := nv "x"
  let y := nv "y"
  let a := nv "a"
  let b := nv "b"
  let offsets := nseq
    [ nbind "a" (ncall "tlean_k_whnf" [arg x,nc 256])
    , nbranch (tag a 7) (nseq [nbind "b" (ncall "tlean_k_whnf" [arg y,nc 256]),
        nall [tag b 7,nnot (neqv (fn a) (fn b)),nnot (nread K_ERR)]]) (nc 0) ]
  let compare := nseq
    [ nbind "x" (ncall "tlean_k_seek" [lhs,nc 96,add])
    , nbranch (valid x) (nseq [nbind "y" (ncall "tlean_k_seek" [rhs,nc 96,add]),
        nbranch (valid y) (nbranch (neqv (base x) (base y)) offsets (nc 0)) (nc 0)]) (nc 0) ]
  nfunction "tlean_k_offset_apart" ["lhs","rhs"]
    (nseq [nbind "add" (nread K_NAT_ADD_CID),
      nbranch (nall [nlt (nc 0) add,binary lhs,binary rhs])
        (nbranch (nall [neqv (base lhs) (base rhs),tag (base lhs) 2,
          nnot (neqv (arg lhs) (arg rhs))]) compare (nc 0)) (nc 0)])

/-- Try a targeted reduction of one complete application. Only a
    successful recursive conversion can close the original comparison. -/
private def kMeet : MLIRFunc :=
  let s := nv "source"
  let t := nv "target"
  let older := nv "older"
  let newer := nv "newer"
  let fuel := nv "fuel"
  let trial := fun (out : String) (x : NX) (y : NX) (goal : NX) => nseq
    [ nbind out (ncall "tlean_k_seek" [x,nc 96,goal])
    , nbranch (neqv (ncall "tlean_k_app_head" [nv out]) goal)
        (nbranch (ncall "tlean_k_offset_apart" [nv out,y]) (nc 2)
          (ncall "tlean_k_is_def_eq" [nv out,y,fuel])) (nc 0) ]
  let primitive := nany [neqv newer (nread K_NAT_ADD_CID),neqv newer (nread K_NAT_MUL_CID),
    neqv newer (nread K_NAT_SUB_CID),neqv newer (nread K_NAT_DIV_CID),
    neqv newer (nread K_NAT_MOD_CID),neqv newer (nread K_NAT_POW_CID),
    neqv newer (nread K_NAT_BEQ_CID),neqv newer (nread K_NAT_BLE_CID),
    neqv newer (nread K_NAT_SHL_CID),neqv newer (nread K_NAT_SHR_CID)]
  let run := nbranch primitive
    (nseq [nbind "backResult" (trial "back" t s newer),
      nbranch (nv "backResult") (nv "backResult") (trial "forward" s t older)])
    (nseq [nbind "leftResult" (trial "left" s t older),
      nbranch (nv "leftResult") (nv "leftResult") (trial "right" t s newer)])
  let fallback := fun (res : String) (x : NX) (y : NX) (goal : NX) => nseq
    [ nbind res (ncall "tlean_k_seek_rec" [x,nc 96,nc C_CAP])
    , nbranch (nis (nget OFF_E_TAG (nv res)) 2)
        (ncall "tlean_k_frozen" [nv res,y,fuel])
        (nbranch (nand (nis (nget OFF_E_TAG (nv res)) 3)
            (neqv (ncall "tlean_k_app_head" [nv res]) goal))
          (ncall "tlean_k_is_def_eq" [nv res,y,fuel]) (nc 0)) ]
  let branch := fun (res : String) (x : NX) (y : NX) (goal : NX) (recId : NX) =>
    nbranch (ncall "tlean_k_wrapper_trial" [y,goal,recId,x,fuel]) (nc 1)
      (fallback res x y goal)
  let recFirst := nbranch (nand (nis (nget OFF_C_DEF newer) 5) (nis (nget OFF_C_DEF older) 2))
    (branch "earlier" s t older newer)
    (nbranch (nand (nis (nget OFF_C_DEF older) 5) (nis (nget OFF_C_DEF newer) 2))
      (branch "later" t s newer older) (nc 0))
  let bothBodies := nand (nlt (nc 0) (nget OFF_C_VAL newer))
    (nlt (nc 0) (nget OFF_C_VAL older))
  let proof := nbranch (ncall "tlean_k_proof_pair" [s,t,fuel]) (nc 1)
    (nbranch bothBodies run (nc 0))
  nfunction "tlean_k_meet" ["source","target","newer","older","fuel"]
    (nbranch (nlt (nc 1) fuel)
      (nbranch (nand (nis (nget OFF_C_DEF newer) 2) (nis (nget OFF_C_DEF older) 2))
        proof recFirst) (nc 0))

/-- Hold a bare transparent constant while looking for it on the other
    side. Compare every universe argument before accepting the match. -/
private def kFrozen : MLIRFunc :=
  let lhs := nv "lhs"
  let rhs := nv "rhs"
  let left := nis (nget OFF_E_TAG lhs) 2
  let goal := nv "goal"
  let found := nv "found"
  let trial := nseq
    [ nbind "found" (ncall "tlean_k_seek" [nv "other",nc 96,goal])
    , nbranch (nand (nis (nget OFF_E_TAG found) 2) (neqv (nget OFF_E_A found) goal))
        (ncall "tlean_nd_same_levels" [nget OFF_E_B (nv "held"),nget OFF_E_B found]) (nc 0) ]
  let findHeld := nseq
    [ nbind "held" (nbranch left lhs rhs)
    , nbind "other" (nbranch left rhs lhs)
    , nbind "goal" (nget OFF_E_A (nv "held"))
    , nbranch (nand (nrange goal 1 C_CAP) (nrange (nget OFF_E_TAG (nv "other")) 3 10))
        (nbranch (nand (nis (nget OFF_C_DEF goal) 2) (nlt (nc 0) (nget OFF_C_VAL goal)))
          trial (nc 0)) (nc 0) ]
  let app := nis (nget OFF_E_TAG lhs) 3
  let goalId := nv "goalId"
  let trialApp := nseq
    [ nbind "exposed" (ncall "tlean_k_seek" [nv "binding",nc 96,goalId])
    , nbranch (neqv (ncall "tlean_k_app_head" [nv "exposed"]) goalId)
        (ncall "tlean_k_is_def_eq" [nv "exposed",nv "application",nminus (nv "fuel") 1]) (nc 0) ]
  let findApp := nseq
    [ nbind "application" (nbranch app lhs rhs)
    , nbind "binding" (nbranch app rhs lhs)
    , nbind "kind" (nget OFF_E_TAG (nv "binding"))
    , nbranch (nand (nis (nv "kind") 6)
        (nis (nget OFF_E_TAG (nget OFF_E_A (nv "application"))) 4))
        (ncall "tlean_k_beta_pair" [nv "application",nv "binding",nminus (nv "fuel") 1])
        (nbranch (nor (nis (nv "kind") 9) (nis (nv "kind") 6))
          (nseq [nbind "goalId" (ncall "tlean_k_app_head" [nv "application"]),
            nbranch (nrange goalId 1 C_CAP) trialApp (nc 0)]) (nc 0)) ]
  nfunction "tlean_k_frozen" ["lhs","rhs","fuel"]
    (nbranch (nlt (nc 1) (nv "fuel"))
      (nbranch (nor left (nis (nget OFF_E_TAG rhs) 2)) findHeld
        (nbranch (nor app (nis (nget OFF_E_TAG rhs) 3)) findApp (nc 0))) (nc 0))

/-- Align explicit arguments with the definition's lambda binders.
    A projection of the last bound variable can discard other fields.
    Deferring congruence always leaves a full conversion check. -/
private def kPreferBody : MLIRFunc :=
  let fn := nv "fn"
  let cid := nv "cid"
  let val := nv "value"
  let tag := fun (e : NX) (k : Nat) => nis (nget OFF_E_TAG e) k
  let parent := nget OFF_E_A (nv "cur")
  let code := nv "code"
  let remaining := nloop "params" ["more","cur","code"] [tag fn 3,fn,val]
    [tag parent 3,parent,nbranch (tag code 4) (nget OFF_E_B code) (nc 0)] 2
  let body := nv "body"
  let target := nget OFF_E_C body
  let x := nv "leftArg"
  let y := nv "rightArg"
  let head := nv "producer"
  let argX := nget OFF_E_B x
  let argY := nget OFF_E_B y
  let related := nbranch (nand (tag argX 3) (tag argY 3))
    (nseq [nbind "inputHead" (ncall "tlean_k_app_head" [argX]),
      nand (nlt (nc 0) (nv "inputHead"))
        (neqv (nv "inputHead") (ncall "tlean_k_app_head" [argY]))]) (nc 0)
  let different := nseq
    [ nbind "producer" (ncall "tlean_k_app_head" [x])
    , nbranch (neqv head (ncall "tlean_k_app_head" [y]))
        (nbranch (nall [nnot (neqv x y),tag x 3,tag y 3,nlt (nc 0) head,
            nis (nget OFF_C_DEF head) 2,nlt (nc 0) (nget OFF_C_VAL head)])
          (nall [tag (nget OFF_E_A x) 3,tag (nget OFF_E_A y) 3,
            nnot (neqv (nget OFF_E_A x) (nget OFF_E_A y)),nnot related]) (nc 0)) (nc 1) ]
  let projection := nbranch (tag body 9)
    (nall [tag target 0,nis (nget OFF_E_A target) 0,different]) (nc 0)
  let closed := nis (ndiv (nget OFF_E_DEF body) (nc 16)) 1
  let inspect := nseq
    [ nbind "binder" remaining
    , nbranch (tag (nv "binder") 4)
        (nseq [nbind "body" (nget OFF_E_B (nv "binder")),nor closed projection]) (nc 0) ]
  let trial := nseq
    [ nbind "value" (nget OFF_C_VAL cid)
    , nbranch (nand (nis (nget OFF_C_DEF cid) 2) (nlt (nc 0) val)) inspect (nc 0) ]
  nfunction "tlean_k_prefer_body" ["fn","leftArg","rightArg"]
    (nseq [nbind "cid" (ncall "tlean_k_app_head" [fn]),
      nbranch (nrange cid 1 C_CAP) trial (nc 0)])

/-- Expose two actual applications of the registered natural addition
    and a nested addition on the left. The common base is never forced.
    The offset comparison uses three reduced word literals. -/
private def kOffsetPair : MLIRFunc :=
  let lhs := nv "lhs"
  let rhs := nv "rhs"
  let add := nv "add"
  let tag := fun (e : NX) (t : Nat) => nis (nget OFF_E_TAG e) t
  let fn := fun (e : NX) => nget OFF_E_A e
  let arg := fun (e : NX) => nget OFF_E_B e
  let base := fun (e : NX) => arg (fn e)
  let nested := fun (x : NX) (y : NX) =>
    nbranch (tag x 3) (nbranch (tag (fn x) 3) (neqv (base x) y) (nc 0)) (nc 0)
  let expose := fun (x : NX) => ncall "tlean_k_seek" [x,nc 64,add]
  let valid := fun (e : NX) => nbranch (tag e 3)
    (nbranch (tag (fn e) 3) (kIsMono (fn (fn e)) add) (nc 0)) (nc 0)
  let word := fun (e : NX) => ncall "tlean_k_whnf" [arg e,nc 96]
  let x := nv "x"
  let y := nv "y"
  let inner := nv "inner"
  let a := nv "a"
  let b := nv "b"
  let c := nv "c"
  let compare := nseq
    [ nbind "a" (word inner), nbind "b" (word x), nbind "c" (word y)
    , nall [tag a 7,tag b 7,tag c 7,
        nnot (nlt (nsub (nc 18446744073709551615) (fn b)) (fn a)),
        neqv (nadd (fn a) (fn b)) (fn c)] ]
  let checkBase := nseq
    [ nbind "inner" (expose (base x))
    , nbranch (valid inner)
        (nbranch (neqv (base inner) (base y)) compare (nc 0)) (nc 0) ]
  let align := nseq
    [ nbind "x" (expose (nbranch (nv "left") lhs rhs))
    , nbranch (valid x) (nseq [nbind "y" (expose (nbranch (nv "left") rhs lhs)),
        nbranch (valid y) checkBase (nc 0)]) (nc 0) ]
  let attempt := nseq
    [ nbind "left" (nested (base lhs) (base rhs))
    , nbranch (nor (nv "left") (nested (base rhs) (base lhs))) align (nc 0) ]
  nfunction "tlean_k_offset_pair" ["lhs","rhs"]
    (nseq [nbind "add" (nread K_NAT_ADD_CID),
      nbranch (nall [nlt (nc 0) add,tag (fn lhs) 3,tag (fn rhs) 3]) attempt (nc 0)])

/-- Probe two whole applications before visiting a potentially unused
branch. Reduction failure, zero or different nodes all defer to the
usual congruence and conversion checks. -/
private def kBranchTrial : MLIRFunc :=
  let left := nv "left"
  let right := nv "right"
  let id := nv "head"
  let lambda := fun (x : NX) => nis (nget OFF_E_TAG (nget OFF_E_B x)) 4
  let run := nseq
    [ nbind "a" (ncall "tlean_k_whnf" [left,nc branchProbeFuel])
    , nbind "b" (ncall "tlean_k_whnf" [right,nc branchProbeFuel])
    , nall [nnot (nread K_ERR),nlt (nc 0) (nv "a"),neqv (nv "a") (nv "b")] ]
  nfunction "tlean_k_branch_trial" ["head","left","right"]
    (nbranch (nall [nlt (nc 0) (nread K_EXPORT_MASK),nlt (nc 0) id,
      nis (nget OFF_C_DEF id) 2,lambda left,lambda right]) run (nc 0))

/-- Only apply congruence to the arguments of a proper prefix.
    On a miss, conversion can normalize the complete application. -/
private def kPrefix : MLIRFunc :=
  let fuel := nv "fuel"
  let x := nv "lhs"
  let y := nv "rhs"
  let less := nminus fuel 1
  let pair := fun (tag : Nat) =>
    nand (nis (nget OFF_E_TAG x) tag) (nis (nget OFF_E_TAG y) tag)
  let matchedPrefix := ncall "tlean_k_prefix" [nget OFF_E_A x,nget OFF_E_A y,less]
  let argument := ncall "tlean_k_is_def_eq" [nget OFF_E_B x,nget OFF_E_B y,fuel]
  nfunction "tlean_k_prefix" ["lhs","rhs","fuel"]
    (nbranch fuel (nbranch (pair 3) (nbranch matchedPrefix argument (nc 0))
      (nbranch (pair 2) (ncall "tlean_k_is_def_eq" [x,y,fuel]) (nc 0))) (nc 0))

/-- A pass must either change the root or increase the available depth.
    An unchanged closed root can receive one deeper attempt after a budget event. -/
private def kConversionHead : MLIRFunc :=
  let count := nv "passes"
  let root := nv "root"
  let limit := nv "limit"
  let next := nv "reduced"
  let advance := nseq
    [ nbind "before" (nread K_WH_TRIPS)
    , nbind "reduced" (ncall "tlean_k_whnf" [root,limit])
    , nbind "increase" (nall [neqv root next,nlt limit (nc 8192),
        nis (ndiv (nget OFF_E_DEF root) (nc 16)) 1,
        nnot (nrem (ndiv (nget OFF_E_DEF root) (nc 4)) (nc 2))])
    , nbranch (nall [nlt (nv "before") (nread K_WH_TRIPS),
        nor (nnot (neqv root next)) (nv "increase"),
        nlt (nc 0) next,nnot (nread K_ERR)]) (nminus count 1) (nc 0) ]
  nfunction "tlean_k_conversion_head" ["input","budget"]
    (nloop "passesLoop" ["passes","root","limit"]
      [nbranch (nread K_LET_TRIAL) (nc 1) (nbranch (nread K_EXPORT_MASK) (nc 64) (nc 1)),
       nv "input",nbranch (nread K_LET_TRIAL) (nc letHeadDepth) (nv "budget")]
      [advance,next,nbranch (nv "increase") (nc 8192) limit] 1)

/-- Contract an immediate lambda before unfolding an unrelated head. -/
private def kBetaPair : MLIRFunc :=
  let left := nis (nget OFF_E_TAG (nget OFF_E_A (nv "e1"))) 4
  let right := nis (nget OFF_E_TAG (nget OFF_E_A (nv "e2"))) 4
  let action := fun (x : NX) (y : NX) =>
    ncall "tlean_k_is_def_eq"
      [ncall "tlean_k_e_inst" [nget OFF_E_B (nget OFF_E_A x),nget OFF_E_B x,nc 0,nc streamTermDepth],
       y,nv "fuel"]
  nfunction "tlean_k_beta_pair" ["e1","e2","fuel"]
    (nbranch left (action (nv "e1") (nv "e2"))
      (nbranch right (action (nv "e2") (nv "e1")) (nc 0)))


private def ndLowerNibble (c : NX) : NX :=
  nbranch (nrange c 48 58) (nminus c 48)
    (nbranch (nrange c 97 103) (nminus c 87) nfail)

/-- Decode one scalar or one pair of hex digits per iteration. A pool
    node holds the previous tail, so the second pass visits the values
    in reverse order. The parser has already checked the UTF-8 bytes. -/
private def ndLiteralValues : MLIRFunc :=
  let p := nv "p"
  let c := nv "ch"
  let byte := nseq
    [ nbind "hi" (ndLowerNibble c), nbind "lo" (ndLowerNibble (nchar (ninc p)))
    , nmove (nplus p 2), nadd (nmul (nv "hi") (nc 16)) (nv "lo") ]
  let unicode := nbranch (nis c ndZeroMarker) (nseq [nmove (ninc p),nc 0])
    (nbranch (nlt c (nc 128)) (nseq [nmove (ninc p),c])
      (ncall "tlean_nd_utf8" [p,c]))
  let step := nseq
    [ nbind "p" ncur,nbind "ch" (nchar p)
    , nbind "point" (nbranch (nv "bytes") byte unicode)
    , nbind "pair" (ncall "tlean_k_pool_cons" [nv "point",nv "prev"])
    , nrequire (nand (nlt (nc 0) (nv "pair")) (nnot (nread K_ERR)))
    , nand nok (nlt (nc 0) nbyte) ]
  nfunction "tlean_nd_values" ["start","bytes"]
    (nseq [nbind "saved" ncur,nmove (nv "start"),
      nbind "values" (nloop "scan" ["more","prev"] [nlt (nc 0) nbyte,nc 0]
        [step,nv "pair"] 1),
      nmove (nv "saved"),nv "values"])

/-- Reconstruct the ordinary Lean term for a literal from the checked
    declarations in this file. The term passes the same type checker as
    a user-written application, including when the list is empty. -/
private def ndReadText : MLIRFunc :=
  let bytes := nv "bytes"
  let id := nv "id"
  let node := nv "node"
  let atKind := fun (slot : Nat) (kind : Nat) => nis (nget OFF_C_DEF (nread slot)) kind
  let math := nall [atKind ndNatName 3,atKind ndListName 3,atKind ndConsName 4,atKind ndNilName 4]
  let text := nall [atKind ndCharName 3,atKind ndCharOfNat 2,
    atKind ndStringName 3,atKind ndStringOfList 2]
  let array := nall [nread ndModern,atKind ndUInt8Name 3,atKind ndUInt8OfNat 2,
    atKind ndArrayName 3,atKind ndArrayMk 4,atKind ndByteName 3,atKind ndByteMk 4]
  let ptr := nv "ptr"
  let elem := nv "elem"
  let list := nv "list"
  let wrap := nv "wrap"
  let next := nget OFF_P_NEXT ptr
  let cNode := fun (tag : Nat) (a : NX) (b : NX) =>
    nlet1 a (fun va =>
      nlet1 b (fun vb =>
        nbranch (nread ndIeDirect)
          (nlet1 (nread ndAuxCommitNext) (fun aux =>
            nbranch (nlt aux (nc E_COMMIT_CAP))
              (nseq
                [ nstoreExpr4 aux (nc (1245184 + tag)) va vb (nc 0)
                , nset ndAuxCommitNext (ninc aux)
                , aux ])
              (ncall "tlean_nd_alloc_aux_commit" [nc tag, va, vb, nc 0])))
          (ncall "tlean_nd_alloc_aux_commit" [nc tag, va, vb, nc 0])))
  let cWord := fun (n : NX) => cNode 7 n (nc 0)
  let cConst := fun (cid : NX) => cNode 2 cid (nc 0)
  let cApp := fun (f : NX) (x : NX) => cNode 3 f x
  let cApp2 := fun (f : NX) (x : NX) (y : NX) => cApp (cApp f x) y
  let cNamedU := fun (slot : Nat) (level : NX) =>
    cNode 2 (nread slot) (ncall "tlean_k_level_cons" [level, nc 0])
  let cons := cApp2 (nv "cons") (cApp (nv "convert") (cWord (nget OFF_P_VAL ptr))) (nv "tail")
  let check := fun (term : NX) => nrequire (nall [nlt (nc 0) term,
    nlt (nc 0) (ncall "tlean_k_infer_type" [term,nc ndLiteralFuel]),nnot (nread K_ERR)])
  let advance := nseq [nbind "cell" cons,check (nv "cell"),nand nok (nlt (nc 0) next)]
  let build := nseq
    [ nbind "elem" (cConst (nbranch bytes (nread ndUInt8Name) (nread ndCharName)))
    , nbind "convert" (cConst (nbranch bytes (nread ndUInt8OfNat) (nread ndCharOfNat)))
    , nbind "nil" (cApp (cNamedU ndNilName (nc 0)) elem)
    , nbind "cons" (cApp (cNamedU ndConsName (nc 0)) elem)
    , check (nv "nil")
    , nbind "list" (nloop "rebuild" ["go","ptr","tail"]
        [nand nok (nlt (nc 0) (nv "values")),nv "values",nv "nil"]
        [advance,next,nv "cell"] 2)
    , nbind "wrap" (nbranch nok (nbranch bytes
        (cApp (cConst (nread ndByteMk)) (cApp2 (cNamedU ndArrayMk (nc 0)) elem list))
        (cApp (cConst (nread ndStringOfList)) list)) (nc 0))
    , nbind "type" (nbranch nok (ncall "tlean_k_infer_type" [wrap,nc ndLiteralFuel]) (nc 0))
    , nrequire (nall [nlt (nc 0) wrap,nnot (nread K_ERR),nlt (nc 0) (nv "type"),
        kIsMono (nv "type") (nbranch bytes (nread ndByteName) (nread ndStringName))])
    , nbranch nok
        (nseq
          [ nbranch (nand (nread ndIeDirect) (nnot (nlt (nread K_COMMIT_NEXT) (nread ndCommitLimit))))
              (ncall "tlean_nd_disable_direct" [nc 1]) (nc 0)
          , nrequire (nlt (nread K_COMMIT_NEXT) (nread ndCommitLimit))
          , nbind "literal" (nbranch nok (ncall "tlean_k_alloc_commit_e"
                [nc 8,wrap,nget OFF_E_A (nv "type"),nv "values"]) (nc 0))
          , nrequire (nand (nlt (nc 0) (nv "literal")) (nnot (nread K_ERR)))
          , nbranch nok
              (nbranch (nread ndIeDirect)
                (nrequire (neqv (nv "literal") id))
                (nput OFF_EXP_E_MAP id (nv "literal")))
              (nc 0) ])
        (nc 0) ]
  nfunction "tlean_nd_text" ["id","node","bytes"]
    (nseq [nrequire (nall [ntag node 2,nor (nread ndIeDirect) (nnot (nget OFF_EXP_E_MAP id)),
        math,nbranch bytes array text]),
      nbranch nok (nseq [nbind "values" (ncall "tlean_nd_values" [nval node,bytes]),
        nbranch nok build (nc 0)]) (nc 0)])


private def kSameLiteral : MLIRFunc :=
  let x := nv "x"
  let y := nv "y"
  let nx := nget OFF_P_NEXT x
  let ny := nget OFF_P_NEXT y
  let equal := nseq
    [ nbind "matchValue" (nand (nlt (nc 0) y) (neqv (nget OFF_P_VAL x) (nget OFF_P_VAL y)))
    , nand (nv "matchValue") (nlt (nc 0) nx) ]
  let loop := nloop "pairs" ["more","x","y","ok"]
    [nlt (nc 0) (nv "p"),nv "p",nv "q",nnot (nv "q")]
    [equal,nx,ny,nand (nv "matchValue") (nnot ny)] 3
  nfunction "tlean_k_literal_eq" ["typeA","typeB","p","q"]
    (nbranch (neqv (nv "typeA") (nv "typeB")) loop (nc 0))


/- A block keeps its type headers and rules private until the last
   equation has been checked. Tables are indexed by motive position. -/
private def gFirst : Nat := 83600050
private def gParams : Nat := 83600051
private def gLevels : Nat := 83600052
private def gMotives : Nat := 83600053
private def gMinors : Nat := 83600054
private def gShared : Nat := 83600055
private def gDirect : Nat := 83600056
private def gLocal : Nat := 83600057
private def gTotal : Nat := 83600058
private def gSum : Nat := 83600059
private def gUParams : Nat := 83600060
private def gPredicate : Nat := 83600061
private def gImp : Nat := 83600062
def gRec : Nat := 83650000
private def gRelation : Nat := 83600074
private def gRelationSeen : Nat := 83600075
private def gIndices : Nat := 83656000
private def gOwner : Nat := 83651000
private def gStart : Nat := 83652000
private def gFamilies : Nat := 83653000
private def gBlockIds : Nat := 83654000
private def gPosition : Nat := 83655000

private def gChild (e : NX) (tag right : Nat) : NX :=
  ncall "tlean_nd_child" [e,nc tag,nc right]
private def gVar (x : NX) : NX := kNode 0 x (nc 0)
private def gIsVar (e i : NX) : NX := nand (nis (nget OFF_E_TAG e) 0) (neqv (nget OFF_E_A e) i)
private def gRef (node : NX) : NX := ndMapExpr (nexpr node)
private def gType (x : NX) : NX := ndMapExpr (nty x)
private def gAt (array i : NX) : NX := ninc (nadd array i)
private def gActive : NX := nlt (nc 0) (nread K_GROUP)
private def gLift (e n : NX) : NX := ncall "tlean_k_e_lift" [e,nc 0,n,nc streamTermDepth]
private def gSame (x y : NX) : NX := ncall "tlean_nd_exact" [x,y,nc 256]
private def gGetHead (x : NX) : NX := ncall "tlean_k_app_head" [x]
private def gInfer (x : NX) : NX := ncall "tlean_k_infer_type" [x,nc 512]
private def gChecked (x : NX) : NX := nand (nlt (nc 0) x) (nnot (nread K_ERR))

/-- Rebuild only the outer Pi telescope. A stuck head, exhausted
    budget or allocation failure yields no candidate. -/
private def kExposeInductive : MLIRFunc :=
  let e := nv "e"
  let h := nv "h"
  let fuel := nv "fuel"
  let next := nseq
    [ nbind "body" (ncall "tlean_k_expose_inductive" [nget OFF_E_B h,nminus fuel 1])
    , nbranch (gChecked (nv "body")) (kPi (nget OFF_E_A h) (nv "body")) (nc 0) ]
  let openHead := nseq
    [ nbind "h" (ncall "tlean_k_whnf" [e,nc 512])
    , nbranch (gChecked h)
        (nbranch (nis (nget OFF_E_TAG h) 1) h
          (nbranch (nis (nget OFF_E_TAG h) 5) next (nc 0))) (nc 0) ]
  nfunction "tlean_k_expose_inductive" ["e","fuel"]
    (nbranch fuel openHead (nc 0))

/-- Deep-copy a scratch expression DAG (`>= E_SCRATCH_BASE`) into the monotonic
    Committed arena (`[1 .. E_COMMIT_CAP)`) before installing it into `OFF_C_TY`
    for folded-header inductives. Committed subterms (`< E_SCRATCH_BASE`) are
    shared directly in O(1). Rejects `E_FVAR` nodes (fail-closed). -/
private def ndCommitTree : MLIRFunc :=
  let e := nv "e"
  let fuel := nv "fuel"
  let tg := nv "tg"
  let a := nv "a"
  let b := nv "b"
  let c := nv "c"
  let f1 := nminus fuel 1
  let recCall := fun (ch : NX) => ncall "tlean_nd_commit_tree" [ch, f1]
  let copy := nseq
    [ nbind "tg" (nget OFF_E_TAG e)
    , nbind "a" (nget OFF_E_A e)
    , nbind "b" (nget OFF_E_B e)
    , nbind "c" (nget OFF_E_C e)
    , nbranch (nrange tg 3 6)
        (nseq [nbind "ca" (recCall a), nbind "cb" (recCall b),
          nbranch (nand (nlt (nc 0) (nv "ca")) (nlt (nc 0) (nv "cb")))
            (ncall "tlean_nd_alloc_aux_commit" [tg, nv "ca", nv "cb", c]) (nc 0)])
        (nbranch (nis tg 6)
          (nseq [nbind "ca" (recCall a), nbind "cb" (recCall b), nbind "cc" (recCall c),
            nbranch (nall [nlt (nc 0) (nv "ca"), nlt (nc 0) (nv "cb"), nlt (nc 0) (nv "cc")])
              (ncall "tlean_nd_alloc_aux_commit" [tg, nv "ca", nv "cb", nv "cc"]) (nc 0)])
          (nbranch (nis tg 9)
            (nseq [nbind "cc" (recCall c),
              nbranch (nlt (nc 0) (nv "cc"))
                (ncall "tlean_nd_alloc_aux_commit" [tg, a, b, nv "cc"]) (nc 0)])
            (nbranch (nis tg 8)
              (nseq [nbind "ca" (recCall a),
                nbranch (nlt (nc 0) (nv "ca"))
                  (ncall "tlean_nd_alloc_aux_commit" [tg, nv "ca", b, c]) (nc 0)])
              (nbranch (nis tg E_FVAR_TAG) (nc 0)
                (ncall "tlean_nd_alloc_aux_commit" [tg, a, b, c]))))) ]
  nfunction "tlean_nd_commit_tree" ["e","fuel"]
    (nbranch (nor (nlt e (nc E_SCRATCH_BASE)) (nnot (nlt e (nc E_CAP)))) e
      (nbranch fuel copy (nc 0)))

/-- The original type has already passed inference. A folded header
    must expose a sort, type-check again and convert to the original.
    The export's expression map continues to hold the original term.
    Commit any newly synthesized scratch header into the Committed arena so
    subsequent scratch watermark resets cannot overwrite `OFF_C_TY[indCid]`. -/
private def kInductiveView : MLIRFunc :=
  let ty := nv "ty"
  let term := nv "term"
  let cand := nv "candidate"
  let scan := nloop "plain" ["go","term"] [nc 1,ty]
    [nseq [nbind "pi" (nis (nget OFF_E_TAG term) 5),nv "pi"],
      nbranch (nv "pi") (nget OFF_E_B term) term] 1
  let check := nseq
    [ nbind "inferred" (ncall "tlean_k_infer_type" [cand,nc streamTermDepth])
    , nbind "sort" (ncall "tlean_k_whnf" [nv "inferred",nc 32])
    , nbranch (nall [gChecked (nv "inferred"),gChecked (nv "sort"),
        nis (nget OFF_E_TAG (nv "sort")) 1])
        (nbranch (ncall "tlean_k_is_def_eq" [ty,cand,nc streamTermDepth])
          (nbranch (gChecked cand) (ncall "tlean_nd_commit_tree" [cand, nc streamTermDepth]) (nc 0)) (nc 0)) (nc 0) ]
  let expand := nseq
    [ nbind "candidate" (ncall "tlean_k_expose_inductive" [ty,nc inductiveViewSteps])
    , nbranch (gChecked cand) check (nc 0) ]
  let ordinary := nbranch (nis (nget OFF_E_TAG scan) 1) ty expand
  nfunction "tlean_k_inductive_view" ["ty"]
    (nbranch (nand (nlt (nc 0) (nread K_EXPORT_MASK)) (nnot gActive)) ordinary ty)

private def kGroupMember : MLIRFunc :=
  let id := nv "id"
  let kind := nget OFF_C_DEF id
  nfunction "tlean_k_group_member" ["id"]
    (nbranch (nrange id 1 C_CAP)
      (nall [gActive,neqv (nget OFF_IND_GROUP id) (nread K_GROUP),
        nor (nis kind 3) (nis kind 6)]) (nc 0))

private def gSmallNested : NX := nand (nread gPredicate) (nis (nread gDirect) 1)
private def gIndexed : NX := nand gSmallNested (nis (nread gParams) 1)
private def gIndexDomain : Nat := 83600063
private def gCarrier : Nat := 83600064
private def gHasWitness : Nat := 83600065

/-- All persistent operation selectors must be separate from temporary
    inductive group state. The final element bounds this register area. -/
def ndBitControls : List Nat :=
  [ndAnonUsed,ndShlName,ndShrName,gFirst,gParams,gLevels,gMotives,gMinors,gShared,gDirect,gLocal,
   gTotal,gSum,gUParams,gPredicate,gImp,gIndexDomain,gCarrier,gHasWitness,ndLandName,
   ndLorName,ndXorName,ndBoolEqName,ndWFRoot,ndWFNat,ndWFFix,ndWFGo,
    gRelation,gRelationSeen,ndNextSlot,ndPendingCopies,kDigitsA]

/-- A product in a data family exposes only its final argument.
    The prefix, including the first parameter, retains the ordinary
    negative argument check. -/
private def gProduct (owner : NX) : NX :=
  nall [nnot (nread gPredicate),nis (nget OFF_C_DEF owner) 3,
    nis (nget OFF_IND_POSITIVE owner) ndProductCert,nis (nget OFF_C_IND_NP owner) 2]

private def gChoice (owner : NX) : NX :=
  nall [nnot (nread gPredicate),nis (nget OFF_C_DEF owner) 3,
    nis (nget OFF_IND_POSITIVE owner) ndChoiceCert,nis (nget OFF_C_IND_NP owner) 3]

private def gDataMark (owner : NX) (mark arity : Nat) : NX :=
  nall [nnot (nread gPredicate),nis (nget OFF_C_DEF owner) 3,
    nis (nget OFF_IND_POSITIVE owner) mark,nis (nget OFF_C_IND_NP owner) arity]

private def gUnaryHead (id : NX) : NX :=
  nor (nand (nis (nget OFF_C_DEF id) 3) (nis (nget OFF_IND_POSITIVE id) 1))
    (nany [gDataMark id ndSingleListCert 1,gDataMark id ndUniformCert 1,
      gDataMark id ndUnaryDataCert 1])

private def gBinaryHead (owner : NX) : NX :=
  nany [gProduct owner,gDataMark owner ndPairListCert 2,gDataMark owner ndBinaryDataCert 2]

private def kNestedArg : MLIRFunc :=
  let fn := nv "fn"
  let id := nv "id"
  let owner := nv "owner"
  let choice := nbranch (nis (nget OFF_E_TAG id) 3)
    (nbranch (nis (nget OFF_E_TAG owner) 2)
      (nseq [nbind "cid" (nget OFF_E_A owner),
        nbranch (nrange (nv "cid") 1 C_CAP)
          (nbranch (gChoice (nv "cid")) (nc 2)
            (nbranch (gDataMark (nv "cid") ndMapCert 3) (nc 6) (nc 1))) (nc 1)]) (nc 1)) (nc 1)
  let binary := nseq
    [ nbind "owner" (nget OFF_E_A id)
    , nbranch (nand (nis (nget OFF_E_TAG id) 2) (nrange owner 1 C_CAP))
        (nbranch (gBinaryHead owner) (nbranch (gDataMark owner ndBinaryDataCert 2) (nc 7) (nc 2))
          (nbranch (nall [gIndexed,nis (nget OFF_C_DEF owner) 3,nis (nget OFF_IND_POSITIVE owner) 2])
            (nc 5) (nc 1))) choice ]
  nfunction "tlean_k_nested_arg" ["fn"]
    (nseq [nbind "id" (nget OFF_E_A fn),
      nbranch (nall [gActive,nis (nget OFF_E_TAG fn) 2,nrange id 1 C_CAP])
        (nbranch (gUnaryHead id)
          (nc 2) (nc 1))
        (nbranch (nand gActive (nis (nget OFF_E_TAG fn) 3)) binary (nc 1))])

/-- Certify a strictly positive dependent witness by type and
    constructor. No name is privileged. A value of two is distinct
    from the certificate for a unary container. -/
private def ndCertifyWitness : MLIRFunc :=
  let t := nv "ind"
  let ids := nv "ids"
  let id := ndecl t
  let ls := nfield t "levelParams"
  let u := nv "level"
  let a := kSort u
  let p := kPi (kBvar 0) kProp
  let head := kNode 2 id (ncall "tlean_k_pool_cons" [u,nc 0])
  let result := kApp2 head (kBvar 3) (kBvar 2)
  let intro := kPi a (kPi p (kPi (kBvar 1) (kPi (kApp (kBvar 1) (kBvar 0)) result)))
  let eligible := nall [nshape ids 4 1,nshape ls 4 1,nis (ncount t "numParams") 2,
    nis (ncount t "numIndices") 0,ntag (nfield t "isRec") 5,
    ntag (nfield t "isImpredicative") 6,ntag (nfield t "hasLargeElim") 5]
  nfunction "tlean_nd_certify_witness" ["ind","ids"]
    (nbranch eligible (nseq
      [ nbind "level" (kParam ls 1)
      , nbind "ctor" (nname (ninc ids))
      , nbranch (nall [gSame (gType t) (kPi a (kPi p kProp)),
          nis (nget ndCtorFields (nv "ctor")) 2, gSame (nget OFF_C_TY (nv "ctor")) intro])
          (nput OFF_IND_POSITIVE id (nc 2)) (nc 0) ]) (nc 0))

/-- Certify a nonrecursive binary product by its complete signature.
    The constructor binds one value of each parameter in order. -/
private def ndCertifyProduct : MLIRFunc :=
  let t := nv "ind"
  let id := ndecl t
  let ids := nv "ids"
  let ls := nfield t "levelParams"
  let u := nv "u"
  let v := nv "v"
  let su := nv "su"
  let sv := nv "sv"
  let params := fun (body : NX) => kPi (kSort su) (kPi (kSort sv) body)
  let ty := params (kSort (ncall "tlean_k_rebuild_level" [nc 2,su,sv]))
  let us := ncall "tlean_k_pool_cons" [u,ncall "tlean_k_pool_cons" [v,nc 0]]
  let result := kApp2 (kNode 2 id us) (kBvar 3) (kBvar 2)
  let ctor := params (kPi (kBvar 1) (kPi (kBvar 1) result))
  let eligible := nall [nshape ids 4 1,nshape ls 4 2,nis (ncount t "numParams") 2,
    nis (ncount t "numIndices") 0,ntag (nfield t "isRec") 5]
  nfunction "tlean_nd_certify_product" ["ind","ids"]
    (nbranch eligible (nseq
      [ nbind "u" (kParam ls 1),nbind "v" (kParam ls 2)
      , nbind "su" (ncall "tlean_k_rebuild_level" [nc 1,u,nc 0])
      , nbind "sv" (ncall "tlean_k_rebuild_level" [nc 1,v,nc 0])
      , nbind "ctor" (nname (ninc ids))
      , nbranch (nall [nis (nget ndCtorFields (nv "ctor")) 2,
          nExact (gType t) ty,nExact (nget OFF_C_TY (nv "ctor")) ctor,
          nnot (nread K_ERR),nok])
          (nput OFF_IND_POSITIVE id (nc ndProductCert)) (nc 0) ]) (nc 0))

/-- Check the full signature, including constructor order, universe
    arguments and each result spine, before publishing the mark. -/
private def ndCertifyChoice : MLIRFunc :=
  let t := nv "ind"
  let id := ndecl t
  let ids := nv "ids"
  let ls := nfield t "levelParams"
  let u := nv "u"
  let v := nv "v"
  let w := nv "w"
  let su := nv "su"
  let sv := nv "sv"
  let sw := nv "sw"
  let params := fun (body : NX) => kPi (kSort su) (kPi (kSort sv) (kPi (kSort sw) body))
  let uv := ncall "tlean_k_rebuild_level" [nc 2,su,sv]
  let ty := params (kSort (ncall "tlean_k_rebuild_level" [nc 2,uv,sw]))
  let us := ncall "tlean_k_pool_cons" [u,ncall "tlean_k_pool_cons" [v,
    ncall "tlean_k_pool_cons" [w,nc 0]]]
  let result := fun (n : Nat) =>
    kApp (kApp2 (nv "head") (kBvar (n+2)) (kBvar (n+1))) (kBvar n)
  let pair := params (kPi (kBvar 2) (kPi (kBvar 2) (result 2)))
  let single := params (kPi (kBvar 0) (result 1))
  let empty := params (result 0)
  let eligible := nall [nshape ids 4 3,nshape ls 4 3,nis (ncount t "numParams") 3,
    nis (ncount t "numIndices") 0,ntag (nfield t "isRec") 5]
  nfunction "tlean_nd_certify_choice" ["ind","ids"]
    (nbranch eligible (nseq
      [ nbind "u" (kParam ls 1),nbind "v" (kParam ls 2),nbind "w" (kParam ls 3)
      , nbind "su" (ncall "tlean_k_rebuild_level" [nc 1,u,nc 0])
      , nbind "sv" (ncall "tlean_k_rebuild_level" [nc 1,v,nc 0])
      , nbind "sw" (ncall "tlean_k_rebuild_level" [nc 1,w,nc 0])
      , nbind "head" (kNode 2 id us)
      , nbind "pair" (nname (ninc ids)),nbind "single" (nname (nplus ids 2))
      , nbind "empty" (nname (nplus ids 3))
      , nbranch (nall [nis (nget ndCtorFields (nv "pair")) 2,
          nis (nget ndCtorFields (nv "single")) 1,nis (nget ndCtorFields (nv "empty")) 0,
          nExact (gType t) ty,nExact (nget OFF_C_TY (nv "pair")) pair,
          nExact (nget OFF_C_TY (nv "single")) single,nExact (nget OFF_C_TY (nv "empty")) empty,
          nnot (nread K_ERR),nok])
          (nput OFF_IND_POSITIVE id (nc ndChoiceCert)) (nc 0) ]) (nc 0))

private def nProbeChild (e : NX) (tag field : Nat) : NX :=
  nbranch (nis (nget OFF_E_TAG e) tag) (nget field e) (nc 0)

/-- A key-dependent binary tree has two uniform recursive subtrees,
    one key and one value at that key. The leaf carries no fields. -/
private def ndCertifyTree : MLIRFunc :=
  let t := nv "ind"
  let id := ndecl t
  let ids := nv "ids"
  let ls := nfield t "levelParams"
  let u := nv "u"
  let v := nv "v"
  let su := nv "su"
  let sv := nv "sv"
  let params := fun (body : NX) => kPi (kSort su) (kPi (kPi (kBvar 0) (kSort sv)) body)
  let ty := params (kSort (ncall "tlean_k_rebuild_level" [nc 2,su,sv]))
  let us := ncall "tlean_k_pool_cons" [u,ncall "tlean_k_pool_cons" [v,nc 0]]
  let self := fun (n : Nat) => kApp2 (nv "head") (kBvar (n+1)) (kBvar n)
  let inner := params (kPi (kConst (nread K_NAT_CID)) (kPi (kBvar 2)
    (kPi (kApp (kBvar 2) (kBvar 0)) (kPi (self 3) (kPi (self 4) (self 5))))))
  let leaf := params (self 0)
  let eligible := nall [nshape ls 4 2,nis (ncount t "numParams") 2,
    nis (ncount t "numIndices") 0,nshape ids 4 2,ntag (nfield t "isRec") 6,
    nrange (nread K_NAT_CID) 1 C_CAP]
  nfunction "tlean_nd_certify_tree" ["ind","ids"]
    (nbranch eligible (nseq
      [ nbind "u" (kParam ls 1),nbind "v" (kParam ls 2)
      , nbind "su" (ncall "tlean_k_rebuild_level" [nc 1,u,nc 0])
      , nbind "sv" (ncall "tlean_k_rebuild_level" [nc 1,v,nc 0])
      , nbind "head" (kNode 2 id us)
      , nbind "inner" (nname (ninc ids)),nbind "leaf" (nname (nplus ids 2))
      , nbranch (nall [nis (nget ndCtorFields (nv "inner")) 5,nis (nget ndCtorFields (nv "leaf")) 0,
          nExact (gType t) ty,nExact (nget OFF_C_TY (nv "inner")) inner,
          nExact (nget OFF_C_TY (nv "leaf")) leaf,nnot (nread K_ERR),nok])
          (nput OFF_IND_POSITIVE id (nc ndTreeCert)) (nc 0) ]) (nc 0))

private def ndMapOrder : MLIRFunc :=
  let cmp := nv "cmp"
  let arrow := nv "arrow"
  let result := nv "result"
  let decorated := nis (nget OFF_E_TAG cmp) 3
  let wrapper := nProbeChild cmp 3 OFF_E_A
  let script := nProbeChild cmp 3 OFF_E_B
  let closed := fun (x : NX) => nis (nget OFF_E_TAG x) 2
  nfunction "tlean_nd_map_order" ["cmp"]
    (nseq [nbind "wrapper" wrapper,
      nbind "arrow" (nbranch decorated (nProbeChild (nv "wrapper") 3 OFF_E_B) cmp),
      nbind "result" (nProbeChild (nProbeChild arrow 5 OFF_E_B) 5 OFF_E_B),
      nall [nExact arrow (kPi (kBvar 1) (kPi (kBvar 2) result)),closed result,
        nor (nnot decorated) (nand (closed (nProbeChild (nv "wrapper") 3 OFF_E_A)) (closed script))]])

/-- First check the wrapper around a certified tree. The outer map must
    in turn use the checked wrapper at a constant value family. -/
private def ndCertifyMap : MLIRFunc :=
  let t := nv "ind"
  let id := ndecl t
  let ids := nv "ids"
  let ls := nfield t "levelParams"
  let u := nv "u"
  let v := nv "v"
  let su := nv "su"
  let sv := nv "sv"
  let ty := nv "ty"
  let cmp := nv "cmp"
  let inner := nv "inner"
  let us := nv "us"
  let params := fun (value : NX) (body : NX) => kPi (kSort su) (kPi value (kPi cmp body))
  let top := kSort (ncall "tlean_k_rebuild_level" [nc 2,su,sv])
  let result := kApp (kApp2 (kNode 2 id us) (kBvar 3) (kBvar 2)) (kBvar 1)
  let certify := fun (value : NX) (field : NX) (mark : Nat) =>
    nbranch (nall [nExact (gType t) (params value top),
      nExact ty (params value (kPi field result)),nnot (nread K_ERR),nok])
      (nput OFF_IND_POSITIVE id (nc mark)) (nc 0)
  let indexed := certify (kPi (kBvar 0) (kSort sv))
    (kApp2 (kNode 2 inner us) (kBvar 2) (kBvar 1)) ndIndexedTreeCert
  let fixed := certify (kSort sv)
    (kApp (kApp2 (kNode 2 inner us) (kBvar 2) (kNode 4 (kBvar 2) (kBvar 2))) (kBvar 0)) ndMapCert
  let prior := fun (tag : Nat) (arity : Nat) => nall [nis (nget OFF_C_DEF inner) 3,
    nis (nget OFF_IND_POSITIVE inner) tag,nis (nget OFF_C_IND_NP inner) arity]
  let check := nseq
    [ nbind "u" (kParam ls 1),nbind "v" (kParam ls 2)
    , nbind "su" (ncall "tlean_k_rebuild_level" [nc 1,u,nc 0])
    , nbind "sv" (ncall "tlean_k_rebuild_level" [nc 1,v,nc 0])
    , nbind "us" (ncall "tlean_k_pool_cons" [u,ncall "tlean_k_pool_cons" [v,nc 0]])
    , nbranch (prior ndTreeCert 2) indexed (nbranch (prior ndIndexedTreeCert 3) fixed (nc 0)) ]
  let inspect := nseq
    [ nbind "ty" (nget OFF_C_TY (nv "ctor"))
    , nbind "third" (nProbeChild (nProbeChild ty 5 OFF_E_B) 5 OFF_E_B)
    , nbind "cmp" (nProbeChild (nv "third") 5 OFF_E_A)
    , nbind "inner" (gGetHead (nProbeChild (nProbeChild (nv "third") 5 OFF_E_B) 5 OFF_E_A))
    , nbranch (nand (nrange inner 1 C_CAP) (ncall "tlean_nd_map_order" [cmp])) check (nc 0) ]
  let eligible := nall [nshape ls 4 2,nis (ncount t "numParams") 3,nis (ncount t "numIndices") 0,
    nshape ids 4 1,ntag (nfield t "isRec") 5]
  nfunction "tlean_nd_certify_map" ["ind","ids"]
    (nbranch eligible (nseq [nbind "ctor" (nname (ninc ids)),
      nbranch (nis (nget ndCtorFields (nv "ctor")) 1) inspect (nc 0)]) (nc 0))

/-- Split the prefix once, charging the same fuel as an application.
    The caller checks the final argument with its own polarity. -/
private def kMapOccurrence : MLIRFunc :=
  let fn := nv "fn"
  let fuel := nv "fuel"
  let check := fun (field : Nat) (mode : Nat) => ncall "tlean_k_has_neg_occ"
    [nv "indCid",nget field fn,nc mode,nminus fuel 1]
  nfunction "tlean_k_map_occurrence" ["indCid","fn","fuel"]
    (nbranch (nand (nlt (nc 0) fuel) (nis (nget OFF_E_TAG fn) 3))
      (nor (check OFF_E_A 1) (check OFF_E_B 2)) (nc 1))

/-- A wrapper is eligible only after its inductive declaration and
    recursor, its list and any product payload are fully checked. -/
private def ndCertifyListWrapper : MLIRFunc :=
  let t := nv "ind"
  let id := ndecl t
  let ids := nv "ids"
  let ls := nfield t "levelParams"
  let u := nv "u"
  let v := nv "v"
  let su := nv "su"
  let sv := nv "sv"
  let ty := nv "ty"
  let list := nread ndListName
  let checked := fun (family : NX) (ctor : NX) (mark : Nat) =>
    nbranch (nall [nExact (gType t) family,nExact ty ctor,nnot (nread K_ERR),nok])
      (nput OFF_IND_POSITIVE id (nc mark)) (nc 0)
  let one := kSort su
  let single := kPi one (kPi (kApp (kNamedU ndListName u) (kBvar 0))
    (kApp (kNode 2 id (ncall "tlean_k_pool_cons" [u,nc 0])) (kBvar 1)))
  let pair := nv "pair"
  let piTwo := fun (x : NX) => kPi one (kPi (kSort sv) x)
  let family := piTwo (kSort (ncall "tlean_k_rebuild_level" [nc 2,su,sv]))
  let us := ncall "tlean_k_pool_cons" [u,ncall "tlean_k_pool_cons" [v,nc 0]]
  let payload := kApp2 (kNode 2 pair us) (kBvar 1) (kBvar 0)
  let field := kApp (kNamedU ndListName (ncall "tlean_k_rebuild_level" [nc 2,u,v])) payload
  let binary := piTwo (kPi field (kApp2 (kNode 2 id us) (kBvar 2) (kBvar 1)))
  let ctorBody := nProbeChild (nProbeChild ty 5 OFF_E_B) 5 OFF_E_B
  let arg := nProbeChild (nProbeChild ctorBody 5 OFF_E_A) 3 OFF_E_B
  let checkPair := nseq
    [ nbind "pair" (gGetHead arg)
    , nbranch (nrange pair 1 C_CAP)
        (nbranch (nall [nis (nget OFF_C_DEF pair) 3,nis (nget OFF_IND_POSITIVE pair) ndProductCert,
            nis (nget OFF_C_IND_NP pair) 2])
          (nseq [nbind "v" (kParam ls 2),
            nbind "sv" (ncall "tlean_k_rebuild_level" [nc 1,v,nc 0]),
            checked family binary ndPairListCert]) (nc 0)) (nc 0) ]
  let inspect := nseq
    [ nbind "u" (kParam ls 1),nbind "su" (ncall "tlean_k_rebuild_level" [nc 1,u,nc 0])
    , nbind "ty" (nget OFF_C_TY (nv "ctor"))
    , nbranch (nshape ls 4 1) (checked (kPi one one) single ndSingleListCert) checkPair ]
  let eligible := nall [nshape ids 4 1,nor (nshape ls 4 1) (nshape ls 4 2),
    neqv (ncount t "numParams") (nval ls),nis (ncount t "numIndices") 0,
    ntag (nfield t "isRec") 5,nrange list 1 C_CAP,
    nis (nget OFF_C_DEF list) 3,nis (nget OFF_IND_POSITIVE list) 1,nis (nget OFF_C_NPARAMS list) 1,
    nnot (nget OFF_IND_POSITIVE id)]
  nfunction "tlean_nd_certify_list_wrapper" ["ind","ids"]
    (nbranch eligible (nseq [nbind "ctor" (nname (ninc ids)),
      nbranch (nis (nget ndCtorFields (nv "ctor")) 1) inspect (nc 0)]) (nc 0))

private def ndPositiveContainer : MLIRFunc :=
  let t := nv "ind"
  let ids := nv "ids"
  let id := ndecl t
  let ls := nfield t "levelParams"
  let u := nv "u"
  let s := kSort (ncall "tlean_k_rebuild_level" [nc 1,u,nc 0])
  let list := kNamedU ndListName u
  let listOf := fun (i : Nat) => kApp list (kBvar i)
  let nil := kPi s (listOf 0)
  let cons := kPi s (kPi (kBvar 0) (kPi (listOf 1) (listOf 2)))
  let array := kPi s (kPi (listOf 0) (kApp (kNamedU ndArrayName u) (kBvar 1)))
  let listOk := nbranch (nshape ids 4 2)
    (nall [neqv (nname (ninc ids)) (nread ndNilName),
      neqv (nname (nplus ids 2)) (nread ndConsName),
      nExact (nget OFF_C_TY (nread ndNilName)) nil,
      nExact (nget OFF_C_TY (nread ndConsName)) cons]) (nc 0)
  let arrayOk := nall [nsingle ids (nread ndArrayMk),
    nis (nget OFF_IND_POSITIVE (nread ndListName)) 1,
    nExact (nget OFF_C_TY (nread ndArrayMk)) array]
  let eligible := nall [nshape ls 4 1,nis (ncount t "numParams") 1,nis (ncount t "numIndices") 0]
  nfunction "tlean_nd_positive_container" ["ind","ids"]
    (nbranch eligible
      (nseq [nbind "u" (kParam ls 1),
        nbind "positive" (nand (nExact (gType t) (kPi s s))
          (nbranch (neqv id (nread ndListName)) listOk arrayOk)),
        nput OFF_IND_POSITIVE id (nv "positive")]) (nc 0))

/-- Read the numeric scope and the two hygiene markers backwards.
    Every parent precedes its child in the checked name dictionary. -/
private def ndGeneratedPath : MLIRFunc :=
  let parent := fun (id : NX) => ndiv (nget ndNameKey id) (nc ndParentStride)
  let component := fun (id : NX) => nrem (nget ndNameKey id) (nc ndParentStride)
  let word := fun (id : NX) (s : String) =>
    let pos := component id
    nbranch (nlt pos (nread ndTextUsed))
      (nnot (nmatch (nline (ndStoredByte pos)) (nword s))) (nc 0)
  let number := fun (id : NX) => nnot (nlt (component id) (nc ndComponentBase))
  let cur := nv "cur"
  let next := nv "next"
  let step := nseq
    [ nbind "next" (parent cur)
    , nbind "valid" (nall [nlt (nc 0) next,nlt next cur,
        nlt (component cur) (nread ndTextUsed)])
    , nbind "marker" (word cur "ndGenerated")
    , nand (nv "valid") (nnot (nv "marker")) ]
  let modules := nloop "modules" ["more","cur","size","found"]
    [nc 1,nv "path",nc 0,nc 0]
    [step,next,ninc (nv "size"),nbranch
      (nall [nv "valid",nv "marker",nlt (nc 0) (nv "size")]) next (nc 0)] 3
  nfunction "tlean_nd_generated_path" ["target"]
    (nseq [nbind "hyg" (parent (nv "target")),
      nbind "ctx" (parent (nv "hyg")),nbind "serial" (parent (nv "ctx")),
      nbind "path" (parent (nv "serial")),
      nbranch (nall [nlt (nc 0) (nv "path"),
        number (nv "target"),word (nv "hyg") "ndHygiene",word (nv "ctx") "ndContextMarker",
        number (nv "serial")]) modules (nc 0)])

/-- Unresolved names confer no kernel authority. The two list cells
    contain only the original slot, the checked copy slot and a link. -/
private def ndQueueDefinition : MLIRFunc :=
  let original := nv "original"
  let copy := nv "copy"
  let enqueue := nseq
    [ nbind "second" (ncall "tlean_k_pool_cons" [copy,nread ndPendingCopies])
    , nbind "first" (ncall "tlean_k_pool_cons" [original,nv "second"])
    , nbranch (nall [nlt (nc 0) (nv "second"),nlt (nv "second") (nv "first"),
        nnot (nread K_ERR)]) (nseq [nset ndPendingCopies (nv "first"),nc 1]) (nc 0) ]
  nfunction "tlean_nd_queue_definition" ["original","copy"]
    (nbranch (nall [nnot (nget OFF_C_DEF original),
      neqv (ncall "tlean_nd_generated_path" [nget ndSourceBase copy]) (nget ndSourceBase original)])
      enqueue (nc 0))

private def ndResolveDefinition : MLIRFunc :=
  let a := nv "original"
  let b := nv "copy"
  let x := nv "x"
  let y := nv "y"
  let both := fun (p : NX) (q : NX) => nand (nlt (nc 0) p) (nlt (nc 0) q)
  let step := nseq
    [ nbind "equal" (neqv (nget OFF_P_VAL x) (nget OFF_P_VAL y))
    , nand (nv "equal") (both (nget OFF_P_NEXT x) (nget OFF_P_NEXT y)) ]
  let left := nget OFF_C_UPARAMS a
  let right := nget OFF_C_UPARAMS b
  let same := nloop "levels" ["more","x","y","valid"] [both left right,left,right,nc 1]
    [step,nget OFF_P_NEXT x,nget OFF_P_NEXT y,nv "equal"] 3
  let levels := nseq
    [ nbind "matchLevels" same
    , nall [nv "matchLevels",nnot (fun i => ([],Reg.proj "levels" 1,i)),
        nnot (fun i => ([],Reg.proj "levels" 2,i))] ]
  let fields := nall [nis (nget OFF_C_DEF a) 2,nis (nget OFF_C_DEF b) 2,
    both (nget OFF_C_TY a) (nget OFF_C_VAL a),neqv (nget OFF_C_TY a) (nget OFF_C_TY b),
    neqv (nget OFF_C_VAL a) (nget OFF_C_VAL b),neqv (nget OFF_C_NPARAMS a) (nget OFF_C_NPARAMS b)]
  nfunction "tlean_nd_resolve_definition" ["original","copy"]
    (nbranch fields levels (nc 0))

private def ndResolveCopies : MLIRFunc :=
  let first := nv "first"
  let second := nv "second"
  let next := nv "next"
  let step := nseq
    [ nbind "second" (nget OFF_P_NEXT first)
    , nbind "next" (nget OFF_P_NEXT second)
    , nbind "valid" (nbranch (nand (nlt next second) (nlt second first))
        (ncall "tlean_nd_resolve_definition" [nget OFF_P_VAL first,nget OFF_P_VAL second]) (nc 0))
    , nand (nv "valid") (nlt (nc 0) next) ]
  nfunction "tlean_nd_resolve_copies" []
    (nloop "copies" ["more","first","ok"] [nread ndPendingCopies,nread ndPendingCopies,nc 1]
      [step,next,nv "valid"] 2)

/-- Read an already checked, transparent field accessor without
    reducing the unverified application. The caller checks the
    resulting projection's owner, field index and bound variable. -/
private def ndRecAccessor : MLIRFunc :=
  let term := nv "term"
  let params := nv "params"
  let cur := nv "cur"
  let seen := nv "seen"
  let head := nv "head"
  let fn := nv "fn"
  let tag := fun (x : NX) (k : Nat) => nis (nget OFF_E_TAG x) k
  let bound := fun (x : NX) (i : NX) => nand (tag x 0) (neqv (nget OFF_E_A x) i)
  let one := nseq
    [ nbind "matched" (nbranch (tag cur 3)
        (bound (nget OFF_E_B cur) (nplus seen 3)) (nc 0))
    , nand (nv "matched") (nlt (ninc seen) params) ]
  let spine := nloop "arguments" ["more","cur","seen","ok"]
    [params,nget OFF_E_A term,nc 0,nc 1]
    [one,nget OFF_E_A cur,ninc seen,nv "matched"] 3
  let body := nv "body"
  let left := nv "left"
  let step := nseq [nbind "lam" (tag body 4),nand (nv "lam") (nlt (nc 1) left)]
  let strip := nloop "lambdas" ["again","left","body","good"]
    [nc 1,ninc params,nget OFF_C_VAL fn,nc 0]
    [step,nminus left 1,nget OFF_E_B body,nv "lam"] 3
  let readValue := nseq
    [ nbind "complete" strip
    , nbranch (nv "complete") (fun i => ([],Reg.proj "lambdas" 2,i)) (nc 0) ]
  let transparent := nseq
    [ nbind "fn" (nget OFF_E_A head)
    , nbranch (nand (nis (nget OFF_C_DEF fn) 2) (nlt (nc 0) (nget OFF_C_VAL fn)))
        readValue (nc 0) ]
  let inspect := nseq
    [ nbind "matchedArgs" spine,nbind "head" (fun i => ([],Reg.proj "arguments" 1,i))
    , nbranch (nv "matchedArgs") (nbranch (tag head 2) transparent (nc 0)) (nc 0) ]
  nfunction "tlean_nd_rec_accessor" ["term","params"]
    (nbranch (tag term 3)
      (nbranch (bound (nget OFF_E_B term) (nc 0)) inspect (nc 0)) term)

/-- A compiled structure eliminator takes its parameters, motive,
    minor and major. Its body applies the minor to each projection
    of the major in field order. -/
private def ndRecCopyValue : MLIRFunc :=
  let owner := nv "owner"
  let term := nv "term"
  let ty := nv "ty"
  let left := nv "left"
  let tag := fun (e : NX) (k : Nat) => nis (nget OFF_E_TAG e) k
  let binding := nseq
    [ nbind "okBinder" (nall [tag term 4,tag ty 5,neqv (nget OFF_E_A term) (nget OFF_E_A ty)])
    , nand (nv "okBinder") (nlt (nc 1) left) ]
  let telescope := nloop "telescope" ["more","left","term","ty","ok"]
    [nc 1,nplus (nget OFF_C_IND_NP owner) 3,nv "value",nv "type",nc 0]
    [binding,nminus left 1,nget OFF_E_B term,nget OFF_E_B ty,nv "okBinder"] 4
  let cur := nv "cur"
  let count := nv "count"
  let arg := nv "arg"
  let major := nv "major"
  let field := nseq
    [ nbind "major" (nget OFF_E_C arg)
    , nall [neqv (nget OFF_E_A arg) owner,neqv (nget OFF_E_B arg) (nminus count 1),
        tag major 0,nis (nget OFF_E_A major) 0] ]
  let check := nseq
    [ nbind "arg" (ncall "tlean_nd_rec_accessor" [nget OFF_E_B cur,nget OFF_C_IND_NP owner])
    , nbranch (tag arg 9) field (nc 0) ]
  let step := nseq
    [ nbind "okField" (nbranch (tag cur 3) check (nc 0))
    , nand (nv "okField") (nlt (nc 1) count) ]
  let fields := nloop "fields" ["run","count","cur","valid"]
    [nv "nf",nv "nf",fun i => ([],Reg.proj "telescope" 2,i),nc 1]
    [step,nminus count 1,nget OFF_E_A cur,nv "okField"] 3
  let minor := nv "minor"
  let body := nseq
    [ nbind "nf" (ncall "tlean_k_pool_len" [nget OFF_C_SFIELDS owner])
    , nbind "okFields" fields
    , nbind "minor" (fun i => ([],Reg.proj "fields" 2,i))
    , nbranch (nv "okFields") (nand (tag minor 0) (nis (nget OFF_E_A minor) 1)) (nc 0) ]
  nfunction "tlean_nd_rec_copy_value" ["owner","value","type"]
    (nseq [nbind "bound" telescope,nbranch (nv "bound") body (nc 0)])

/-- A primary recursor gets its owner only after structure registration. -/
private def ndRecCopySource : MLIRFunc :=
  let owner := nv "owner"
  let id := nv "recId"
  let ready := nall [nis (nget OFF_C_STRUCT owner) 1,nis (nget OFF_C_DEF id) 5,
    neqv (nget OFF_C_CTORS id) owner,nlt (nc 0) (nget OFF_C_REC_RULES id),
    ncall "tlean_nd_primary_rec" [owner,id]]
  nfunction "tlean_nd_rec_copy_source" ["owner","base"]
    (nseq [nbind "recId" (nget ndSlotBase (nv "base")),
      nbranch (nrange id 1 C_CAP) (nbranch ready id (nc 0)) (nc 0)])

/-- Check an existing original now. If it follows the copy, require
    the same comparison at the end of the stream. -/
private def ndDefinitionCopy : MLIRFunc :=
  let group := nv "group"
  let x := nv "decl"
  let old := nv "old"
  let name := nv "name"
  let ps := nfield x "levelParams"
  let p := nv "param"
  let cell := nv "cell"
  let step := nseq
    [ nbind "valid" (nall [nlt (nc 0) cell,neqv (nname p) (nget OFF_P_VAL cell),nok])
    , nand (nv "valid") (nlt (nend p) (nend ps)) ]
  let params := nloop "params" ["more","param","cell","good"]
    [nval ps,ninc ps,nget OFF_C_UPARAMS old,nc 1]
    [step,nend p,nget OFF_P_NEXT cell,nv "valid"] 3
  let same := nseq
    [ nbind "ty" (ndMapExpr (nty x))
    , nbind "value" (ndMapExpr (nexpr (nfield x "value")))
    , nbranch (nall [nlt (nc 0) (nv "ty"),nlt (nc 0) (nv "value"),
        neqv (nv "ty") (nget OFF_C_TY old),ntag ps 4,neqv (nval ps) (nget OFF_C_NPARAMS old),
        neqv (nv "base") (nget ndSourceBase old),nok])
        (nbranch (nbranch (nv "isStruct")
            (ncall "tlean_nd_rec_copy_value" [group,nv "value",nv "ty"])
            (neqv (nv "value") (nget OFF_C_VAL old)))
          (nseq [nbind "allParams" params,nall [nv "allParams",nnot (fun i => ([],Reg.proj "params" 2,i)),nok]])
          (nc 0)) (nc 0) ]
  let known := nseq
    [ nbind "base" (ncall "tlean_nd_generated_path" [nget ndSourceBase name])
    , nbind "isStruct" (nis (nget OFF_C_DEF group) 3)
    , nbind "old" (nbranch (nv "isStruct")
        (ncall "tlean_nd_rec_copy_source" [group,nv "base"]) group)
    , nbranch (nall [nlt (nc 0) old,nlt (nc 0) (nv "base")]) same (nc 0) ]
  nfunction "tlean_nd_definition_copy" ["decl","group","name","mode"]
    (nbranch (nall [nis (nv "mode") 0,nrange group 1 C_CAP,nrange name 1 C_CAP,
      nnot (neqv group name),nok])
      (nbranch (nrange (nget OFF_C_DEF group) 2 4) known
        (ncall "tlean_nd_queue_definition" [group,name])) (nc 0))

/-- Validate the all-list of an ordinary declaration. Names that occur
    only in this metadata confer no authority to reference a term. -/
private def ndDeclarationGroup : MLIRFunc :=
  let xs := nv "xs"
  let i := nv "element"
  let name := nv "name"
  let fresh := ninc (nread ndNextScopeId)
  let single := nseq [nbind "old" (nname (ninc xs)),
    nbranch (neqv (nv "old") name) (nc 1)
      (ncall "tlean_nd_definition_copy" [nv "decl",nv "old",name,nv "mode"])]
  nfunction "tlean_nd_decl_group" ["xs","name","decl","mode"]
    (nbranch (nshape xs 4 1) single
      (nseq [nrequire (nand (ntag xs 4) (nrange (nval xs) 2 ndTokenBound)),
        nset ndScopeEmpty (nc 0),
        nbind "dgSid" fresh, nset ndNextScopeId (nv "dgSid"), nset ndScopeId (nv "dgSid"),
        neach "members" xs (nseq [nbind "id" (nname i),
          nrequire (nnot (neqv (nget ndAllowed (nv "id")) (nread ndScopeId))),
          nput ndAllowed (nv "id") (nread ndScopeId)]),
        nand nok (neqv (nget ndAllowed name) (nread ndScopeId))]))

private def ndGroupNames : MLIRFunc :=
  let xs := nv "xs"
  nfunction "tlean_nd_group_names" ["xs"]
    (nseq [nrequire (nand (ntag xs 4) (neqv (nval xs) (nread gDirect))),
      neach "groupIds" xs (nrequire (neqv (nname (nv "element")) (nget gBlockIds (nv "index")))),
      nok])

private def ndGroupLevels : MLIRFunc :=
  let xs := nv "xs"
  let shift := nv "shift"
  let index := nv "index"
  let ls := nread gLevels
  nfunction "tlean_nd_group_levels" ["xs","shift"]
    (nseq [nrequire (nand (ntag xs 4) (neqv (nval xs) (nadd (nval ls) shift))),
      neach "groupParams" ls (nrequire (neqv (nname (nv "element"))
        (nname (gAt xs (nadd index shift))))),nok])

private def ndGroupTail : MLIRFunc :=
  let term := nv "term"
  let step := nseq [nrequire (neqv (nget OFF_E_TAG term) (nv "tag")),
    nand nok (nlt (nc 1) (nv "remaining"))]
  nfunction "tlean_nd_group_tail" ["expr","tag","n"]
    (nloop "telescope" ["run","term","remaining"] [nv "n",nv "expr",nv "n"]
      [step,nget OFF_E_B term,nminus (nv "remaining") 1] 1)

private def gTail (expr n : NX) : NX :=
  ncall "tlean_nd_group_tail" [expr,nc 5,n]


/-- With zeroOnly set, find a parameter that can affect zeroness.
    Otherwise find the first undecided impredicative maximum. -/
private def kGuard : MLIRFunc :=
  let u := nv "u"
  let mode := nv "zeroOnly"
  let fuel := nv "fuel"
  let tag := nv "tag"
  let descend := fun (base : Nat) (which : NX) =>
    ncall "tlean_k_u_guard" [nget base u,which,nminus fuel 1]
  let pair := nseq
    [ nbind "left" (descend OFF_U_A mode)
    , nbranch (nv "left") (nv "left") (descend OFF_U_B mode) ]
  let find := nseq
    [ nbind "tag" (nget OFF_U_TAG u)
    , nbranch (nis tag 3) (descend OFF_U_B (nc 1))
        (nbranch (nis tag 2) pair
          (nbranch mode (nbranch (nis tag 4) u (nc 0))
            (nbranch (nis tag 1) (descend OFF_U_A mode) (nc 0)))) ]
  nfunction "tlean_k_u_guard" ["u","zeroOnly","fuel"]
    (nbranch (nand (nlt (nc 0) fuel) (nlt (nc 0) u)) find (nc 0))

/-- Substitution is all-or-nothing. A truncated branch must never be
    mistaken for the specialization of a whole level. -/
private def kAssignLevel : MLIRFunc :=
  let u := nv "u"
  let p := nv "p"
  let r := nv "r"
  let fuel := nv "fuel"
  let tag := nv "tag"
  let a := nv "a"
  let descend := fun (arg : NX) => ncall "tlean_k_u_assign" [arg,p,r,nminus fuel 1]
  let node := ncall "tlean_k_rebuild_level" [tag,descend a,
    nbranch (nis tag 1) (nc 0) (descend (nget OFF_U_B u))]
  let walk := nseq
    [ nbind "tag" (nget OFF_U_TAG u),nbind "a" (nget OFF_U_A u)
    , nbranch (nis tag 4) (nbranch (neqv a p) r u) node ]
  nfunction "tlean_k_u_assign" ["u","p","r","fuel"]
    (nbranch u (nbranch fuel walk (nseq [nset K_ERR_SRC (nc 8), nset K_ERR (nc 1),nc 0])) (nc 0))

private def kConversionLE : MLIRFunc :=
  nfunction "tlean_k_u_cases_le" ["x","y","depth"]
    (ncall "tlean_k_u_by_cases" [nv "x",nv "y",
      nbranch (nread K_EXPORT_MASK) (nbranch (nread ndModern) (nv "depth") (nc 0)) (nc 0)])

private def kCasesLE : MLIRFunc :=
  let a := nv "a"
  let b := nv "b"
  let depth := nv "depth"
  let guardNode := nv "guardNode"
  let p := nv "p"
  let selectGuard := fun (u : NX) => ncall "tlean_k_u_guard" [u,nc 0,nc 256]
  let specialize := fun (u : NX) (r : NX) => ncall "tlean_k_u_norm"
    [ncall "tlean_k_u_assign" [u,p,r,nc 512],nc 256]
  let compare := fun (r : NX) => ncall "tlean_k_u_by_cases"
    [specialize a r,specialize b r,nminus depth 1]
  let positive := nseq
    [ nbind "replacement" (ncall "tlean_k_rebuild_level" [nc 1,guardNode,nc 0])
    , compare (nv "replacement") ]
  let both := nseq
    [ nbind "p" (nget OFF_U_A guardNode)
    , nbind "ok" (nbranch (compare (nc 0)) positive (nc 0))
    , nand (nv "ok") (nnot (nread K_ERR)) ]
  let split := nseq
    [ nbind "left" (selectGuard a)
    , nbind "guardNode" (nbranch (nv "left") (nv "left") (selectGuard b))
    , nbranch guardNode both (nc 0) ]
  nfunction "tlean_k_u_by_cases" ["a","b","depth"]
    (nbranch (ncall "tlean_k_u_bounded_by" [a,b,nc 256]) (nc 1)
      (nbranch depth split (nc 0)))

/-- Only a direct index, never a subterm inside one, exposes a field. -/
private def ndDirectIndex : MLIRFunc :=
  let e := nv "e"
  let left := nv "left"
  let step := nseq
    [ nbind "hit" (gIsVar (gChild e 3 1) (nv "field"))
    , nall [nok,nnot (nv "hit"),nlt (nc 1) left] ]
  nfunction "tlean_nd_direct_index" ["result","indices","field"]
    (nloop "scan" ["active","e","left","found"]
      [nv "indices",nv "result",nv "indices",nc 0]
      [step,gChild e 3 0,nminus left 1,nv "hit"] 3)

/-- Validate the complete constructor result, including its parameter
    spine and level arguments. The indices cannot mention the family. -/
private def ndConstructorResult : MLIRFunc :=
  let e := nv "e"
  let ni := nv "ni"
  let owner := nv "owner"
  let step := nseq
    [ nrequire (nnot (ncall "tlean_k_start_occ" [owner,gChild e 3 1,nc 1,nc 512]))
    , nand nok (nlt (nc 1) (nv "left")) ]
  let skip := nloop "indices" ["active","e","left"] [ni,nv "result",ni]
    [step,gChild e 3 0,nminus (nv "left") 1] 1
  nfunction "tlean_nd_constructor_result" ["owner","result","np","ni","nf"]
    (nseq [nbind "base" skip,
      nbind "head" (ncall "tlean_nd_bound_spine" [nv "base",nv "nf",nv "np"]),
      nrequire (neqv (gChild (nv "head") 2 0) owner),
      nrequire (ncall "tlean_nd_group_universes" [nv "head",nc 0])])

/-- Local binder slots are used only with conversion and inference memo
    reuse disabled. The caller restores the prior empty context. -/
private def ndLocalBind (index : NX) (dom : NX) : NX :=
  nseq [nput OFF_CTX_TY index dom,nset K_CTX_LEN (ninc index)]

private def ndFieldLevels : MLIRFunc :=
  let i := nv "i"
  let t := nv "ty"
  let dom := nv "dom"
  let parent := nv "parent"
  let length := nv "len"
  let np := nv "np"
  let ni := nv "ni"
  let nf := nv "nf"
  let upper := nv "upper"
  let result := nv "result"
  let u := nv "u"
  let parameter := nseq
    [ nbind "expected" (gChild parent 5 0)
    , nrequire (nbranch (gSame dom (nv "expected")) (nc 1) (kSame dom (nv "expected"))) ]
  let field := nseq
    [ nbind "sort" (ncall "tlean_k_whnf" [gInfer dom,nc 512])
    , nbind "u" (gChild (nv "sort") 1 0)
    , nrequire (nor (nv "imp") (ncall "tlean_k_u_by_cases"
        [ncall "tlean_k_u_norm" [u,nc 256],upper,nc guardLimit]))
    , nbranch (nv "legacy")
        (nrequire (nor (ncall "tlean_k_u_is_zero" [u,nc 256])
          (ncall "tlean_nd_direct_index" [result,ni,nsub length (ninc i)]))) (nc 0)
    , nrequire (nnot (nread K_ERR)) ]
  let step := nseq
    [ nbind "dom" (gChild t 5 0)
    , nbranch (nlt i np) parameter field
    , nrequire (neqv (nread K_CTX_LEN) i)
    , nrequire (ncall "tlean_k_open_binder" [dom])
    , nand nok (nlt (ninc i) length) ]
  let check := nloop "fields" ["more","i","ty","parent"]
    [length,nc 0,nv "initial",nv "type"]
    [step,ninc i,gChild t 5 1,nbranch (nlt i np) (gChild parent 5 1) parent] 2
  nfunction "tlean_nd_field_levels" ["owner","type","ctor","np","ni","upper","imp","legacy"]
    (nseq
      [ nbind "initial" (nget OFF_C_TY (nv "ctor")),nbind "nf" (nget ndCtorFields (nv "ctor"))
      , nbind "len" (nadd np nf),nbind "result" (gTail (nv "initial") length)
      , nrequire (nlt length (nc CTX_CAP))
      , nbranch nok (ncall "tlean_nd_constructor_result" [nv "owner",result,np,ni,nf]) (nc 0)
      , nrequire (nnot (nread K_CTX_LEN))
      , nbranch nok check (nc 0),nset K_CTX_LEN (nc 0)
      , nrequire (nnot (nread K_ERR)) ])

/-- In 3.2 a positive feature bit is a request. Validate each request
    against the result sort and the actual constructors. -/
private def ndFeatures : MLIRFunc :=
  let t := nv "ind"
  let r := nv "recInfo"
  let ids := nv "ids"
  let owner := ndecl t
  let ni := nv "ni"
  let np := nv "np"
  let levels := nfield r "levelParams"
  let one := nv "one"
  let prop := nv "prop"
  let imp := nv "imp"
  let k := nv "k"
  let eta := nv "eta"
  let proj := nv "proj"
  let large := nv "large"
  let level := nv "level"
  let requested := nseq
    [ nbind "imp" (ntag (nfield t "isImpredicative") 6)
    , nbind "eta" (ntag (nfield t "hasEta") 6)
    , nbind "proj" (ntag (nfield t "hasProjections") 6)
    , nrequire (nor (nnot imp) prop)
    , nrequire (nor (nnot proj) (nall [one,nnot imp,nnot ni]))
    , nrequire (nor (nnot eta) (nand proj (ntag (nfield t "isRec") 5)))
    , nrequire (nor (nnot large)
        (nand (nnot imp) (nor (nv "positive") (nor (nnot (nval ids)) (nand one (nor eta k))))))
    , nbranch (nnot proj) (nput OFF_C_STRUCT owner (nc 0)) (nc 0) ]
  let old := nseq
    [ nrequire (nor (nnot large) (nor (nv "positive") (nlt (nval ids) (nc 2))))
    , nbranch ni (nput OFF_C_STRUCT owner (nc 0)) (nc 0) ]
  nfunction "tlean_nd_features" ["ind","ids","recInfo"]
    (nseq
      [ nbind "np" (ncount t "numParams"),nbind "ni" (ncount t "numIndices")
      , nbind "one" (nshape ids 4 1)
      , nbind "level" (gChild (gTail (nget OFF_C_TY owner) (nadd np ni)) 1 0)
      , nbind "prop" (ncall "tlean_k_u_is_zero" [level,nc 256])
      , nbind "positive" (ncall "tlean_k_u_bounded_by" [kOne,
          ncall "tlean_k_u_norm" [level,nc 256],nc 256])
      , nbind "k" (ntag (nfield r "k") 6)
      , nrequire (nor (nnot k) (nbranch (nand one prop)
          (nnot (nget ndCtorFields (nname (ninc ids)))) (nc 0)))
      , nset gLevels (nfield t "levelParams")
      , nbind "large" (nbranch (nread ndModern) (ntag (nfield t "hasLargeElim") 6)
          (neqv (nval levels) (ninc (nval (nread gLevels)))))
      , nrequire (ncall "tlean_nd_group_levels" [levels,large])
      , nbranch (nread ndModern) requested old
      , nbind "upper" (ncall "tlean_k_u_norm" [level,nc 256])
      , nbind "skipBound" (nbranch (nread ndModern) (ntag (nfield t "isImpredicative") 6) prop)
      , nbind "legacyLarge" (nall [nnot (nread ndModern),large,nnot (nv "positive")])
      , neach "ctorSorts" ids (ncall "tlean_nd_field_levels"
          [owner,nget OFF_C_TY owner,nname (nv "element"),np,ni,nv "upper",nv "skipBound",nv "legacyLarge"])
      , nbind "motive" (gChild (gTail (gType r) np) 5 0)
      , nrequire (gSame (gTail (nv "motive") (ninc ni))
          (nbranch large (kSort (kParam levels 1)) kProp))
      , nrequire (nnot (nread K_ERR)) ])

/-- Apply a contiguous range of bound variables in binder order. -/
private def ndRelationVarsLower : MLIRFunc :=
  let n := nv "left"
  let low := nv "low"
  nfunction "tlean_nd_relation_vars" ["base","low","count"]
    (nloop "vars" ["more","acc","left"] [nv "count",nv "base",nv "count"]
      [nlt (nc 1) n,kApp (nv "acc") (gVar (nadd low (nminus n 1))),nminus n 1] 1)

private def gRelVars (base low count : NX) : NX :=
  ncall "tlean_nd_relation_vars" [base,low,count]

private def gRelMove (e cut gap : NX) : NX :=
  nbranch gap (ncall "tlean_k_e_lift" [e,cut,gap,nc streamTermDepth]) e

/-- Build a relation family, constructor, or recursor constant applied to the
    block's universe parameters (prepending gUParams when prependU && !gPredicate). -/
private def ndRelConstLower : MLIRFunc :=
  let ls := nread gLevels
  let n := nv "left"
  let u := ncall "tlean_k_rebuild_level" [nc 4,nname (gAt ls (nminus n 1)),nc 0]
  let base := nloop "levels" ["more","acc","left"] [nval ls,nc 0,nval ls]
    [nlt (nc 1) n,ncall "tlean_k_pool_cons" [u,nv "acc"],nminus n 1] 1
  let pool := nbranch (nand (nv "prependU") (nnot (nread gPredicate)))
    (ncall "tlean_k_pool_cons"
      [ncall "tlean_k_rebuild_level" [nc 4,nread gUParams,nc 0],nv "base"])
    (nv "base")
  nfunction "tlean_nd_rel_const" ["cid","prependU"]
    (nseq [nbind "base" base,kNode 2 (nv "cid") pool])

private def gRelConst (cid prependU : NX) : NX :=
  ncall "tlean_nd_rel_const" [cid,prependU]

private def gRelFamily (owner gap n : NX) : NX :=
  gRelVars (gRelVars (gRelConst owner (nc 0)) (nadd gap n) (nread gParams)) (nc 0) n

/-- Compare parameters at the same depth or indices after moving the
    parameter references under the additional recursor binders. -/
private def ndRelationPrefixLower : MLIRFunc :=
  let ty := nv "ty"
  let e := nv "e"
  let step := nseq
    [ nrequire (gSame (gRelMove (gChild ty 5 0) (nv "cut") (nv "gap")) (gChild e 5 0))
    , nand nok (nlt (nc 1) (nv "left")) ]
  nfunction "tlean_nd_relation_prefix" ["type","expr","count","gap"]
    (nloop "indices" ["more","ty","e","left","cut"]
      [nv "count",nv "type",nv "expr",nv "count",nc 0]
      [step,gChild ty 5 1,gChild e 5 1,nminus (nv "left") 1,ninc (nv "cut")] 2)

/-- Match the owner, shared parameters and number of indices. Each
    index is already in the new scope and must be free of the block. -/
private def ndRelationAtLower : MLIRFunc :=
  let e := nv "e"
  let owner := nv "owner"
  let n := nv "count"
  let low := nv "low"
  let step := nseq
    [ nbind "arg" (gChild e 3 1)
    , nrequire (nnot (ncall "tlean_k_start_occ" [owner,nv "arg",nc 1,nc 512]))
    , nbind "fn" (ncall "tlean_nd_relation_at"
        [gChild e 3 0,owner,nminus n 1,nv "base",low])
    , nbranch nok (kApp (nv "fn") (nv "arg")) (nc 0) ]
  nfunction "tlean_nd_relation_at" ["e","owner","count","base","low"]
    (nbranch nok (nbranch n step
      (nbranch (gSame e (gRelVars (gRelConst owner (nc 0)) low (nread gParams))) (nv "base") nfail)) (nc 0))

private def gRelAt (e pos base low : NX) : NX :=
  ncall "tlean_nd_relation_at" [e,nget gOwner pos,nget gIndices pos,base,low]

private def ndRelationSlot : MLIRFunc :=
  let i := nv "i"
  let scan := nloop "scan" ["run","i","slot"] [nc 1,nc 0,nread gDirect]
    [nlt (ninc i) (nread gDirect),ninc i,
      nbranch (neqv (nget gOwner i) (nv "owner")) i (nv "slot")] 2
  nfunction "tlean_nd_relation_slot" ["owner"]
    (nseq [nbind "pos" scan,
      nbranch (nlt (nv "pos") (nread gDirect)) (nv "pos") nfail])

private def ndRelationFamilies : MLIRFunc :=
  let pos := nv "index"
  let t := nv "element"
  let owner := ndecl t
  let n := nv "indices"
  let step := nseq
    [ nbind "indices" (ncount t "numIndices")
    , nbind "type" (ncall "tlean_nd_relation_prefix" [nread gFirst,gType t,nread gParams,nc 0])
    , nbind "motive" (gChild (gTail (nread gFirst) (nadd (nread gParams) pos)) 5 0)
    , nbind "rest" (ncall "tlean_nd_relation_prefix" [nv "type",nv "motive",n,pos])
    , nbind "family" (gRelFamily owner pos n)
    , nrequire (gSame (nv "rest") (kPi (nv "family")
        (nbranch (nread gPredicate) kProp (kSort (ncall "tlean_k_rebuild_level" [nc 4,nread gUParams,nc 0])))))
    , nput gOwner pos owner,nput gStart pos (nread gSum),nput gIndices pos n
    , nput gFamilies pos (nv "family"),nput gRec pos (nc 0)
    , nset gSum (nadd (nread gSum) (nget OFF_C_NUMCTORS owner)) ]
  nfunction "tlean_nd_relation_families" ["types"]
    (nseq [nset gSum (nc 0),neach "owners" (nv "types") step,
      nrequire (nand (neqv (nread gSum) (nread gMinors)) (nnot (nread K_ERR)))])

private def ndRelationSignature : MLIRFunc :=
  let n := nv "indices"
  let body := nv "body"
  let pos := nv "pos"
  let id := nv "id"
  let owner := nv "owner"
  let gap := nsub (nread gShared) (nread gParams)
  let check := nseq
    [ nbind "body" (ncall "tlean_nd_relation_prefix"
        [gTail (nget OFF_C_TY owner) (nread gParams),nv "tail",n,gap])
    , nrequire (nall [neqv (nget gIndices pos) n,nnot (nget gRec pos),
        ncall "tlean_nd_primary_rec" [owner,id],nnot (nget OFF_C_DEF id),
        nnot (neqv id (nread ndHole)),gSame (gChild body 5 0) (gRelFamily owner gap n),
        gSame (gChild body 5 1) (gRelVars (gVar (nsub (nadd gap n) pos))
          (nc 0) (ninc n))])
    , nbind "inferred" (gInfer (gType (nv "recursor")))
    , nrequire (gChecked (nv "inferred"))
    , nbranch nok (nseq [nput gRec pos id,nput gPosition (nv "ordinal") pos]) (nc 0) ]
  nfunction "tlean_nd_relation_signature" ["recursor","ordinal","tail","indices"]
    (nseq [nbind "id" (ndecl (nv "recursor")),
      nbind "owner" (gGetHead (gChild (gTail (nv "tail") n) 5 0)),
      nbind "pos" (ncall "tlean_nd_relation_slot" [owner]),nbranch nok check (nc 0)])

private def ndGroupHeader : MLIRFunc :=
  let t := nv "ind"
  let id := ndecl t
  let names := nfield t "ctors"
  let modern := nall [nshape t 3 (ndInductiveFields true),ntag (nfield t "hasEta") 5,
    nbranch (nread gPredicate)
      (nall [ntag (nfield t "hasLargeElim") 5,nbool (nfield t "isImpredicative"),
        neqv (nget ndKind (nfield t "isImpredicative")) (nread gImp),
        nbranch (nor gSmallNested (nread gRelation)) (ntag (nfield t "isRec") 6)
          (ntag (nfield t "isRec") 5)])
      (nand (ntag (nfield t "hasLargeElim") 6) (ntag (nfield t "isImpredicative") 5)),
    nbool (nfield t "hasProjections"),ntag (nfield t "isK") 5,
    nor (ntag (nfield t "hasProjections") 5)
      (nand (ntag (nfield t "isImpredicative") 5) (nshape names 4 1))]
  let older := nand (nshape t 3 (ndInductiveFields false)) (nbool (nfield t "isReflexive"))
  let ni := ncount t "numIndices"
  let relation := nall [ntag (nfield t "isRec") 6,nlt ni (nc 32),nlt (nadd (nread gParams) ni) (nc 33),
    nbranch (nread ndModern)
      (nbranch (nread gPredicate)
        (nall [ntag (nfield t "isImpredicative") 6,ntag (nfield t "hasLargeElim") 5,
          ntag (nfield t "hasProjections") 5])
        (nand (ntag (nfield t "isImpredicative") 5) (ntag (nfield t "hasLargeElim") 6))) (nc 1)]
  let ty := nv "ty"
  let tail := nv "tail"
  nfunction "tlean_nd_group_header" ["ind"]
    (nseq
      [ nrequire (nall [nbranch (nread ndModern) modern older,
          ntag (nfield t "isUnsafe") 5,nbool (nfield t "isRec"),ntag names 4,
          nnot (neqv id (nread ndHole)),nnot (nget OFF_C_DEF id),
          neqv (ncount t "numParams") (nread gParams),nbranch (nread gRelation) relation (neqv ni gIndexed),
          neqv (nadd (ncount t "numNested") (nread gDirect)) (nread gMotives)])
      , ncontext t, nscoped (nty t)
      , nrequire (ncall "tlean_nd_group_names" [nfield t "all"])
      , nrequire (ncall "tlean_nd_group_levels" [nfield t "levelParams",nc 0])
      , nbind "ty" (gType t), nbind "tail" (gTail ty (nadd (nread gParams) ni))
      , nbranch gIndexed (nrequire (nand (nis (nread gImp) 6) (ntag (nfield t "hasProjections") 5))) (nc 0)
      , nrequire (nis (nget OFF_E_TAG tail) 1)
      , nbranch nok (nseq [nrequire (nbranch (nread gPredicate)
          (nor (gSame tail kProp) (nall [gSmallNested,nis (nread gImp) 5,gSame tail (kSort kOne)]))
          (nis (nget OFF_U_TAG (nget OFF_E_A tail)) 1)),
          nbind "inferred" (gInfer ty),nrequire (gChecked (nv "inferred"))]) (nc 0) ])

/-- The initial header check has an empty constructor list. Only the
    same group and type may complete the temporary entry of kind six. -/
private def ndGroupForward : MLIRFunc :=
  let t := nv "ind"
  let id := ndecl t
  nfunction "tlean_nd_group_forward" ["ind"]
    (nseq [nrequire (nnot (nget OFF_C_DEF id)),
      nbegin [nread gParams,id,nty t,nc 0],nparams t,ncommit 9668 0,
      nrequire (nis (nget OFF_C_DEF id) 3),
      nbranch nok (nseq [nput OFF_IND_GROUP id (nread K_GROUP),nput OFF_C_DEF id (nc 6)]) (nc 0)])

private def ndGroupCtors : MLIRFunc :=
  let t := nv "ind"
  let names := nv "ids"
  let x := nv "element"
  let i := nread gLocal
  let member := nseq
    [ nrequire (nlt i (nval names))
    , nbranch nok (ncall "tlean_nd_ctor" [x,t,i,names]) (nc 0)
    , nbranch (nall [nok,nread gPredicate,nnot gIndexed,nnot (nread gRelation)]) (nrequire (nand
        (nor gSmallNested (nnot (ncount x "numFields")))
        (gSame (gTail (gType x) (ncount x "numFields")) (kConst (ndecl t))))) (nc 0)
    , nset gLocal (ninc i), nset gTotal (ninc (nread gTotal)) ]
  nfunction "tlean_nd_group_ctors" ["ind","ctors"]
    (nseq
      [ nbind "ids" (nfield t "ctors"),nset gLocal (nc 0),ncontext t
      , nbegin [nread gParams,ndecl t,nty t,nval names]
      , neach "constructors" (nv "ctors")
          (nbranch (neqv (nname (nfield x "induct")) (ndecl t)) member (nc 0))
      , nrequire (neqv i (nval names)), nparams t, ncommit 9668 0
      , nrequire (nis (nget OFF_C_DEF (ndecl t)) 3)
      , nbranch nok (nbranch (nand (nread ndModern) (ntag (nfield t "hasProjections") 5))
          (nput OFF_C_STRUCT (ndecl t) (nc 0))
          (nrequire (neqv (nget OFF_C_STRUCT (ndecl t)) (nshape names 4 1)))) (nc 0) ])

/-- Traverse the level arguments of a direct motive head or recursive
    call. Only the latter also has the result universe. -/
private def ndGroupUniverses : MLIRFunc :=
  let list := nv "list"
  let u := nv "u"
  let i := nv "i"
  let shift := nv "result"
  let expected := nbranch (nlt i shift) (nread gUParams)
    (nname (gAt (nread gLevels) (nsub i shift)))
  let count := nadd (nval (nread gLevels)) shift
  let step := nseq
    [ nbind "u" (nget OFF_P_VAL list)
    , nrequire (nall [nlt (nc 0) list,nis (nget OFF_U_TAG u) 4,
        neqv (nget OFF_U_A u) expected])
    , nand nok (nlt (ninc i) count) ]
  nfunction "tlean_nd_group_universes" ["head","result"]
    (nnot (nloop "levels" ["more","list","i"] [count,gChild (nv "head") 2 1,nc 0]
      [step,nget OFF_P_NEXT list,ninc i] 1))

/-- Collect every motive and the initial variable position for its
    minor premises from the shared telescope. A nested owner is a
    previously checked positive container. -/
private def ndGroupFamilies : MLIRFunc :=
  let i := nv "i"
  let ptr := nv "ptr"
  let owner := nv "owner"
  let family := nv "family"
  let motive := nv "motive"
  let direct := nlt i (nread gDirect)
  let primary := nseq
    [ nbind "head" (ncall "tlean_nd_bound_spine" [family,i,nread gParams])
    , nand (neqv owner (nget gBlockIds i)) (ncall "tlean_nd_group_universes" [nv "head",nc 0]) ]
  let parent := nget OFF_E_A family
  let unary := nall [gUnaryHead owner,nis (nget OFF_C_IND_NP owner) 1,
    nis (nget OFF_E_TAG parent) 2,
    nbranch gSmallNested (nand (nnot (nget OFF_C_NPARAMS owner))
      (gSame family (kApp (kConst owner) (kConst (nread K_GROUP))))) (nc 1)]
  let two := nor (gBinaryHead owner) (gDataMark owner ndTreeCert 2)
  let product := nbranch (nand two (nis (nget OFF_E_TAG parent) 3))
    (nis (nget OFF_E_TAG (nget OFF_E_A parent)) 2) (nc 0)
  let inner := nget OFF_E_A parent
  let three := nany [gChoice owner,gDataMark owner ndIndexedTreeCert 3,gDataMark owner ndMapCert 3]
  let choice := nbranch (nand three (nis (nget OFF_E_TAG parent) 3))
    (nbranch (nis (nget OFF_E_TAG inner) 3)
      (nis (nget OFF_E_TAG (nget OFF_E_A inner)) 2) (nc 0)) (nc 0)
  let nested := nbranch (nis (nget OFF_E_TAG family) 3) (nany [unary,product,choice]) (nc 0)
  let step := nseq
    [ nrequire (nis (nget OFF_E_TAG ptr) 5)
    , nbind "motive" (gChild ptr 5 0),nrequire (nis (nget OFF_E_TAG motive) 5)
    , nbind "family" (gChild motive 5 0),nbind "owner" (gGetHead family)
    , nrequire (nall [nis (nget OFF_C_DEF owner) 3,
        gSame (gChild motive 5 1) (nbranch (nread gPredicate) kProp
          (kSort (ncall "tlean_k_rebuild_level" [nc 4,nread gUParams,nc 0]))),
        nbranch direct primary nested])
    , nput gOwner i owner,nput gRec i (nc 0),nput gPosition i (nc 0)
    , nput gStart i (nread gSum)
    , nset gSum (nadd (nread gSum) (nget OFF_C_NUMCTORS owner))
    , nbranch nok (nput gFamilies i (gLift family (nsub (nread gShared) (nadd (nread gParams) i)))) (nc 0)
    , nand nok (nlt (ninc i) (nread gMotives)) ]
  nfunction "tlean_nd_group_families" ["recType"]
    (nseq [nset gSum (nc 0),
      nloop "motives" ["run","i","ptr"] [nc 1,nc 0,gTail (nv "recType") (nread gParams)]
        [step,ninc i,nget OFF_E_B ptr] 1,
      nrequire (nand (neqv (nread gSum) (nread gMinors)) (nnot (nread K_ERR)))])

/-- A small eliminator has no equations to witness its minor domains.
    Walk the declared constructors in family order and check every
    domain against its motive application before admitting any recursor. -/
private def ndPredicateMinors : MLIRFunc :=
  let pos := nv "pos"
  let minor := nv "minor"
  let depth := nadd (nread gMotives) (nadd (nget gStart pos) (nv "index"))
  let check := nseq
    [ nbind "depth" depth
    , nbind "minor" (gChild (gTail (nread gFirst) (nv "depth")) 5 0)
    , nrequire (gSame minor (kApp (gVar (nsub (nv "depth") (ninc pos)))
        (kConst (nname (nv "element"))))) ]
  nfunction "tlean_nd_predicate_minors" ["ind","pos"]
    (neach "minorTypes" (nfield (nv "ind") "ctors") check)

/-- The shared parameter, motive and minor domains agree in every
    recursor and each rule. The rule uses lambdas in place of Pis. -/
private def ndGroupPrefix : MLIRFunc :=
  let l := nv "l"
  let r := nv "r"
  let count := nv "count"
  let step := nseq
    [ nrequire (nall [nis (nget OFF_E_TAG l) 5,neqv (nget OFF_E_TAG r) (nv "tag"),
        gSame (gChild l 5 0) (ncall "tlean_nd_child" [r,nv "tag",nc 0])])
    , nand nok (nlt (nc 1) count) ]
  nfunction "tlean_nd_group_prefix" ["expr","tag"]
    (nloop "prefix" ["active","l","r","count"]
      [nread gShared,nread gFirst,nv "expr",nread gShared]
      [step,nget OFF_E_B l,nget OFF_E_B r,nminus count 1] 2)

private def gIndexedBody (depth : NX) : NX :=
  kApp2 (kConst (nread K_GROUP)) (gVar depth) (kBvar 0)
private def gIndexedPred (depth : NX) : NX :=
  kNode 4 (nread gIndexDomain) (gIndexedBody depth)
private def gWitnessAt (depth : NX) : NX :=
  kApp (nread gCarrier) (gIndexedPred depth)

/-- Both motives and the previously certified carrier are part of
    the shared telescope. The index type must be closed. -/
private def ndWitnessFamilies : MLIRFunc :=
  let first := nread gFirst
  let ty := nget OFF_C_TY (nread K_GROUP)
  let dom := nread gIndexDomain
  let carrier := nread gCarrier
  let owner := nv "owner"
  let direct := kPi dom (kPi (gIndexedBody (nc 1)) kProp)
  let aux := kPi (gWitnessAt (nc 2)) kProp
  let check := nseq
    [ nrequire (nall [nis (nget OFF_C_DEF owner) 3,nis (nget OFF_IND_POSITIVE owner) 2,
        nis (nget OFF_C_IND_NP owner) 2,nis (nget OFF_C_NUMCTORS owner) 1,
        nis (nget OFF_E_TAG (gChild carrier 3 0)) 2, gSame (gChild carrier 3 1) dom,
        gSame direct (nv "direct"), gSame aux (nv "aux")])
    , nput gRec (nc 0) (nc 0),nput gRec (nc 1) (nc 0)
    , nput gOwner (nc 0) (nread K_GROUP),nput gOwner (nc 1) owner ]
  nfunction "tlean_nd_witness_families" []
    (nseq
      [ nrequire (neqv (ninc (nread gTotal)) (nread gMinors))
      , nrequire (gSame (gChild first 5 0) (gChild ty 5 0))
      , nset gIndexDomain (gChild (gChild ty 5 1) 5 0), nset gHasWitness (nc 0)
      , nrequire (nis (ndiv (nget OFF_E_DEF dom) (nc 16)) 1)
      , nbind "direct" (gChild (gChild first 5 1) 5 0)
      , nbind "aux" (gChild (gTail first (nc 2)) 5 0)
      , nset gCarrier (gChild (gChild (nv "aux") 5 0) 3 0)
      , nbind "owner" (gGetHead carrier)
      , nbranch (nand nok (nrange owner 1 C_CAP)) check nfail ])

/-- The direct tail binds an index and a proof, the auxiliary tail
    binds just the witness. In both cases the final application
    selects the right motive in the shared context. -/
private def ndCheckWitnessTail : MLIRFunc :=
  let d := nread gShared
  let direct := kPi (nread gIndexDomain) (kPi (gIndexedBody d)
    (kApp2 (gVar d) (kBvar 1) (kBvar 0)))
  let aux := kPi (gWitnessAt d) (kApp (gVar (nminus d 2)) (kBvar 0))
  nfunction "tlean_nd_witness_tail" ["expr","indices","rid"]
    (nall [gSame (nv "expr") (nbranch (nv "indices") direct aux),
      neqv (nv "indices") (ncall "tlean_nd_primary_rec" [nread K_GROUP,nv "rid"])])

private def ndGroupSignature : MLIRFunc :=
  let r := nv "recursor"
  let tail := nv "tail"
  let result := nv "result"
  let ref := nv "motive"
  let index := nv "index"
  let pos := nv "pos"
  let n := nread gMinors
  let size := nadd (nread gMotives) n
  let count := ncount r "numIndices"
  let save := fun (which : NX) => nseq
    [ nbind "pos" which
    , nrequire (nall [nnot (nget gRec pos), nbranch gIndexed
        (ncall "tlean_nd_witness_tail" [tail,count,ndecl r])
        (gSame (nget OFF_E_A tail) (nget gFamilies pos)),
        nnot (nget OFF_C_DEF (ndecl r)), nnot (neqv (ndecl r) (nread ndHole))])
    , nbind "inferred" (gInfer (gType r)),nrequire (gChecked (nv "inferred"))
    , nbranch nok (nseq [nput gRec pos (ndecl r),nput gPosition (nv "ordinal") pos]) (nc 0) ]
  nfunction "tlean_nd_group_signature" ["recursor","ordinal"]
    (nseq
      [ nrequire (nall [nshape r 3 11,ntag (nfield r "isUnsafe") 5,ntag (nfield r "k") 5,
          ntag (nfield r "rules") 4,neqv (ncount r "numParams") (nread gParams),
          nbranch (nread gRelation) (nlt count (nc 32)) (nlt count (ninc gIndexed)),
          neqv (ncount r "numMotives") (nread gMotives),
          neqv (ncount r "numMinors") n])
      , ncontext r,nscoped (nty r),nrequire (ncall "tlean_nd_group_names" [nfield r "all"])
      , nrequire (ncall "tlean_nd_group_levels" [nfield r "levelParams",nnot (nread gPredicate)])
      , nbranch (nread gPredicate) (nc 0)
          (nrequire (neqv (nname (ninc (nfield r "levelParams"))) (nread gUParams)))
      , nbind "tail" (ncall "tlean_nd_group_prefix" [gType r,nc 5])
      , nrequire (nis (nget OFF_E_TAG tail) 5)
      , nbranch nok (nbranch (nread gRelation)
          (ncall "tlean_nd_relation_signature" [r,nv "ordinal",tail,count])
          (nbranch gIndexed (save (nsub (nc 1) count)) (nseq
            [ nbind "result" (gChild tail 5 1),nrequire (nis (nget OFF_E_TAG result) 3)
            , nbind "motive" (nget OFF_E_A result),nbind "index" (nget OFF_E_A ref)
            , nrequire (nall [nis (nget OFF_E_TAG ref) 0,gIsVar (nget OFF_E_B result) (nc 0),
                nlt n index,nnot (nlt size index)])
            , nbranch nok (save (nsub size index)) (nc 0) ]))) (nc 0) ])

private def ndGroupRegister : MLIRFunc :=
  let r := nv "recursor"
  let rules := nv "rules"
  let owner := nv "owner"
  let x := nv "element"
  let ctor := nv "ctor"
  let nf := nv "nf"
  let rhs := nv "rhs"
  let one := nseq
    [ nrequire (nshape x 3 3),nbind "ctor" (nname (nfield x "ctor"))
    , nbind "nf" (ncount x "nfields"),nbind "rhs" (nexpr (nfield x "rhs"))
    , nrequire (nall [nis (nget OFF_C_DEF ctor) 4,neqv (nget OFF_CTOR_OWNER ctor) owner,
        neqv (nget OFF_CTOR_INDEX ctor) (nv "index"),neqv nf (nget ndCtorFields ctor),
        nlt (nadd (nread gShared) nf) (nbranch (nread gRelation) (nc 256) (nc 128)),
        neqv (nspine rhs 4) (nadd (nread gShared) nf)])
    , nscoped rhs,npush ctor,npush nf,npush rhs ]
  nfunction "tlean_nd_group_register" ["recursor","pos"]
    (nseq [nbind "owner" (nget gOwner (nv "pos")),nbind "rules" (nfield r "rules"),
      nrequire (neqv (nval rules) (nbranch (nand (nread ndModern) (nread gPredicate))
        (nc 0) (nget OFF_C_NUMCTORS owner))),
      ncontext r,
      nbegin [ndecl r,nty r,nread gParams,ncount r "numIndices",nread gMotives,nread gMinors,nval rules],
      neach "equations" rules one,nparams r,ncommit 18595 0,
      nrequire (nall [nis (nget OFF_C_DEF (ndecl r)) 5,nnot (nget OFF_C_REC_RULES (ndecl r))]),
      nbranch nok (nseq [nput OFF_C_ISPROP (ndecl r) (nread K_GROUP),
        nput OFF_REC_MAJOR_PARAMS (ndecl r) (ninc (nget OFF_C_IND_NP owner))]) (nc 0)])

/-- Peel a descending sequence of variable arguments from the right. -/
private def ndBoundSpine : MLIRFunc :=
  let e := nv "e"
  let step := nseq
    [ nrequire (gIsVar (gChild e 3 1) (nv "low"))
    , nand nok (nlt (nc 1) (nv "remaining")) ]
  nfunction "tlean_nd_bound_spine" ["expr","first","n"]
    (nloop "spine" ["run","e","low","remaining"]
      [nv "n",nv "expr",nv "first",nv "n"]
      [step,gChild e 3 0,ninc (nv "low"),nminus (nv "remaining") 1] 1)

/-- Earlier projections of the same typed loop carry its other outputs. -/
private def loopValue (label : String) (index : Nat) : NX :=
  fun i => ([],Reg.proj label index,i)

/-- In a recursor spine the next argument is the major only after
    all the parameters, motives, minors and indices. Inspect both
    spines together. An incomplete match retains function-first order. -/
private def kMajorFirst : MLIRFunc :=
  let id := nv "owner"
  let l := nv "l"
  let r := nv "r"
  let count := nv "count"
  let arity := nadd (nadd (nadd (nget OFF_C_REC_NP id) (nget OFF_C_REC_NMOT id))
    (nget OFF_C_REC_NMIN id)) (nget OFF_C_REC_NIDX id)
  let step := nseq
    [ nbind "pair" (nand (nis (nget OFF_E_TAG l) 3) (nis (nget OFF_E_TAG r) 3))
    , nand (nv "pair") (nlt (nc 1) count) ]
  let result := nloop "arguments" ["more","l","r","count"]
    [arity,nv "lhs",nv "rhs",arity]
    [step,nbranch (nv "pair") (nget OFF_E_A l) (nc 0),
      nbranch (nv "pair") (nget OFF_E_A r) (nc 0),nminus count 1] 1
  let inspect := nseq
    [ nbind "left" result, nbind "right" (loopValue "arguments" 2)
    , nall [nis (nget OFF_E_TAG (nv "left")) 2,nis (nget OFF_E_TAG (nv "right")) 2,
        neqv (nget OFF_E_A (nv "left")) id,neqv (nget OFF_E_A (nv "right")) id] ]
  nfunction "tlean_k_major_first" ["owner","lhs","rhs"]
    (nbranch (nis (nget OFF_C_DEF id) 5) inspect (nc 0))

/-- When a projection returns a function, a prefix can already contain
    an argument to that function. Compare the whole computation first.
    Returning zero here only declines speculative congruence. -/
private def kProjectedPrefix : MLIRFunc :=
  let owner := nv "owner"
  let lhs := nv "lhs"
  let fn := nv "fn"
  let cur := nv "cur"
  let app := fun (x : NX) => nis (nget OFF_E_TAG x) 3
  let lam := fun (x : NX) => nis (nget OFF_E_TAG x) 4
  let next := nget OFF_E_B fn
  let parent := nget OFF_E_A cur
  let piE := fun (x : NX) => nis (nget OFF_E_TAG x) 5
  let ty := nv "ty"
  let scan := nloop "binders" ["more","cur","fn","ty"] [nc 1,lhs,nv "value",nget OFF_C_TY owner]
    [nall [app parent,lam next,piE ty],parent,next,
      nbranch (piE ty) (nget OFF_E_B ty) (nc 0)] 2
  let field := loopValue "binders" 3
  let rest := nget OFF_E_B field
  let result := nget OFF_E_B rest
  let prop := nbranch (nis (nget OFF_E_TAG result) 1)
    (ncall "tlean_k_u_is_zero" [nget OFF_E_A result,nc 32]) (nc 0)
  let mode := nbranch (piE field)
    (nbranch (piE rest)
      (nbranch prop (nc 2) (nbranch (nis (nget OFF_E_TAG result) 0) (nc 3) (nc 0))) (nc 0)) (nc 0)
  let higher := nbranch (piE field)
    (nor (piE (nget OFF_E_A field))
      (nbranch (piE rest) (app (nget OFF_E_B rest)) (nc 0))) (nc 0)
  let body := nv "body"
  let target := nget OFF_E_C body
  let inspect := nseq
    [ nbind "body" scan
    , nbranch (nand (nis (nget OFF_E_TAG body) 9) (app (loopValue "binders" 1)))
        (nbranch (gIsVar target (nc 0)) (nseq [nbind "flag" mode,nbranch (nv "flag") (nv "flag") higher]) (nc 0)) (nc 0) ]
  let prefer := nseq
    [ nbind "value" (nget OFF_C_VAL owner)
    , nbranch (nall [nis (nget OFF_C_DEF owner) 2,lam (nv "value"),app lhs]) inspect (nc 0) ]
  let x := nv "x"
  let y := nv "y"
  let large := fun (e : NX) => nnot (ncall "tlean_k_delta_budget" [e,nc 160])
  let localVar := fun (e : NX) => nis (nget OFF_E_TAG e) 0
  let defs := nseq
    [ nbind "headX" (gGetHead x),nbind "headY" (gGetHead y)
    , nall [nnot (neqv (nv "headX") (nv "headY")),
        nlt (nc 0) (nv "headX"),nlt (nc 0) (nv "headY"),
        nis (nget OFF_C_DEF (nv "headX")) 2,nis (nget OFF_C_DEF (nv "headY")) 2,
        nlt (nc 0) (nget OFF_C_VAL (nv "headX")),nlt (nc 0) (nget OFF_C_VAL (nv "headY"))] ]
  let includesArg := fun (term : NX) (arg : NX) =>
    let prior := nget OFF_E_A term
    nbranch (app prior) (neqv (nget OFF_E_B prior) arg) (nc 0)
  let related := nbranch (nor (includesArg x y) (includesArg y x)) defs (nc 0)
  let same := nseq
    [ nbind "producer" (gGetHead x)
    , nbranch (nrange (nv "producer") 1 C_CAP)
        (nall [neqv (nv "producer") (gGetHead y),nis (nget OFF_C_DEF (nv "producer")) 2,
          nlt (nc 0) (nget OFF_C_VAL (nv "producer"))]) (nc 0) ]
  let cost := nbranch (large x) (nbranch (large y) (nc 1) related)
    (nbranch related (large y) (nc 0))
  let pair := nbranch (nbranch (neqv (nv "pointX") (nv "pointY")) same (nc 0)) (nc 0) cost
  let choices := nbranch (app x)
    (nbranch (app y) pair
      (nbranch (localVar y) (large x) (nc 0)))
    (nbranch (nand (localVar x) (app y)) (large y) (nc 0))
  let left := nget OFF_E_A lhs
  let right := nget OFF_E_A (nv "rhs")
  let separate := nbranch (nand (app left) (app right))
    (nnot (neqv (nget OFF_E_B left) (nget OFF_E_B right))) (nc 0)
  let parallel := fun (l : NX) (r : NX) =>
    let a := nget OFF_E_A l
    let b := nget OFF_E_A r
    let matchEnds := nbranch (nand (app a) (app b))
      (nall [neqv (nget OFF_E_B a) (nget OFF_E_B b),
        neqv (nget OFF_E_B l) (nget OFF_E_B r),
        nlt (nc 0) (gGetHead l),neqv (gGetHead l) (gGetHead r)]) (nc 0)
    nbranch (neqv l r) (nc 1) (nbranch (nand (app l) (app r)) matchEnds (nc 0))
  let heavy := nseq
    [ nbind "x" (nget OFF_E_B lhs),nbind "y" (nget OFF_E_B (nv "rhs"))
    , nbranch (nis (nv "mode") 3)
        (nbranch separate (nand (parallel x y) (parallel (nv "pointX") (nv "pointY"))) (nc 0))
        (nbranch (neqv x y) (nc 0)
          (nbranch (nis (nv "mode") 2) (nand (app x) (app y)) choices)) ]
  let postpone := nseq [nbind "mode" prefer,
    nbranch (nand (nlt (nc 0) (nv "mode")) (app (nv "rhs"))) heavy (nc 0)]
  nfunction "tlean_k_projected_prefix" ["owner","lhs","rhs","fuel","pointX","pointY"]
    (nbranch postpone (nc 0) (ncall "tlean_k_prefix" [lhs,nv "rhs",nv "fuel"]))

/-- Check one constructor of a unary container. A supplied head
    permits only copies of the parameter. Monomorphic groups can
    also store a peer applied to that parameter. -/
private def ndUnaryCtor : MLIRFunc :=
  let owner := nv "owner"
  let ty := nget OFF_C_TY (nv "ctor")
  let e := nv "e"
  let field := nv "field"
  let i := nv "i"
  let nf := nget ndCtorFields (nv "ctor")
  let fn := nv "fn"
  let member := nget OFF_E_A fn
  let app := nseq [nbind "fn" (nget OFF_E_A field),
    nall [nis (nget OFF_E_TAG fn) 2,nnot (nget OFF_E_B fn),
      nor (neqv member owner) (ncall "tlean_k_group_member" [member]),
      gIsVar (nget OFF_E_B field) i]]
  let step := nseq
    [ nbind "field" (nget OFF_E_A e)
    , nbind "matchField" (nand (nis (nget OFF_E_TAG e) 5)
        (nbranch (nand (nnot (nv "uniform")) (nis (nget OFF_E_TAG field) 3)) app (gIsVar field i)))
    , nand (nv "matchField") (nlt (ninc i) nf) ]
  let checked := nloop "fields" ["more","e","i","valid"] [nf,nget OFF_E_B ty,nc 0,nc 1]
    [step,nget OFF_E_B e,ninc i,nv "matchField"] 3
  let head := nbranch (nv "uniform") (nv "uniform") (kConst owner)
  nfunction "tlean_nd_unary_ctor" ["owner","ctor","sort","uniform"]
    (nseq [nbind "allFields" checked,
      nall [nv "allFields",nis (nget OFF_E_TAG ty) 5,gSame (nget OFF_E_A ty) (nv "sort"),
        gSame (loopValue "fields" 1) (kApp head (gVar nf))]])

private def ndDataFieldCheck : MLIRFunc :=
  let owner := nv "owner"
  let head := nv "head"
  let arity := nv "arity"
  let e := nv "field"
  let depth := nv "depth"
  let fuel := nv "fuel"
  let a := nv "a"
  let b := nv "b"
  let id := nv "id"
  let tag := nv "tag"
  let recurse := fun (i : NX) =>
    ncall "tlean_nd_data_field" [owner,head,arity,b,i,nminus fuel 1]
  let unary := nseq
    [ nbind "mark" (nget OFF_IND_POSITIVE id)
    , nbranch (nall [nis (nget OFF_C_DEF id) 3,nis (nget OFF_C_IND_NP id) 1,
        nany [nis (nv "mark") 1,nis (nv "mark") ndSingleListCert,
          nis (nv "mark") ndUniformCert,nis (nv "mark") ndUnaryDataCert]])
        (recurse depth) (nc 0) ]
  let self := nall [nis arity 1,nExact a head,nExact b (gVar depth)]
  let app := nbranch (nrange id 1 C_CAP) (nbranch (neqv id owner) self unary) (nc 0)
  let closed := nand (nis (nget OFF_E_TAG a) 2) (nnot (neqv id owner))
  let inspect := nseq
    [ nbind "a" (nget OFF_E_A e),nbind "b" (nget OFF_E_B e)
    , nbind "id" (nget OFF_E_A a)
    , nbranch (nis tag 5) (nbranch closed (recurse (ninc depth)) (nc 0))
        (nbranch (nis (nget OFF_E_TAG a) 2) app (nc 0)) ]
  let index := nget OFF_E_A e
  let parameter := nor (neqv index depth) (nand (nis arity 2) (neqv index (ninc depth)))
  nfunction "tlean_nd_data_field" ["owner","head","arity","field","depth","fuel"]
    (nbranch (nand (nlt (nc 0) fuel) (gChecked e))
      (nseq [nbind "tag" (nget OFF_E_TAG e),
        nbranch (nis tag 0) parameter (nbranch (nis tag 2) (nnot (neqv index owner))
          (nbranch (nor (nis tag 3) (nis tag 5)) inspect (nc 0)))]) (nc 0))

private def ndDataCtorCheck : MLIRFunc :=
  let owner := nv "owner"
  let head := nv "head"
  let arity := nv "arity"
  let ty := nget OFF_C_TY (nv "ctor")
  let nf := nget ndCtorFields (nv "ctor")
  let e := nv "e"
  let i := nv "i"
  let two := nis arity 2
  let tail := nProbeChild ty 5 OFF_E_B
  let first := nbranch two (nProbeChild tail 5 OFF_E_B) tail
  let prefixOK := nand (nExact (nProbeChild ty 5 OFF_E_A) (nv "first"))
    (nbranch two (nExact (nProbeChild tail 5 OFF_E_A) (nv "second")) (nc 1))
  let step := nseq
    [ nbind "validField" (nbranch (nis (nget OFF_E_TAG e) 5)
        (ncall "tlean_nd_data_field" [owner,head,arity,nget OFF_E_A e,i,nc 48]) (nc 0))
    , nand (nv "validField") (nlt (ninc i) nf) ]
  let fields := nloop "fields" ["more","e","i","ok"] [nf,first,nc 0,nc 1]
    [step,nget OFF_E_B e,ninc i,nv "validField"] 3
  let expected := kApp (nbranch two (kApp head (gVar (ninc nf))) head) (gVar nf)
  nfunction "tlean_nd_data_ctor" ["owner","head","arity","ctor","first","second"]
    (nbranch prefixOK (nseq [nbind "valid" fields,
      nand (nv "valid") (nExact (loopValue "fields" 1) expected)]) (nc 0))

/-- A single checked data family may compose certified unary payloads.
    Inspect every constructor before publishing any new certificate. -/
private def ndCertifyData : MLIRFunc :=
  let ts := nv "types"
  let t := ninc ts
  let id := ndecl t
  let arity := nv "arity"
  let two := nis arity 2
  let ids := nv "ids"
  let ls := nfield t "levelParams"
  let mono := nshape ls 4 0
  let u := nv "u"
  let v := nv "v"
  let su := nv "su"
  let sv := nv "sv"
  let first := nv "first"
  let second := nv "second"
  let head := nv "head"
  let i := nv "i"
  let step := nseq
    [ nbind "matches" (ncall "tlean_nd_data_ctor"
        [id,head,arity,nname (gAt ids i),first,second])
    , nand (nv "matches") (nlt (ninc i) (nval ids)) ]
  let check := nloop "ctors" ["more","i","ok"] [nval ids,nc 0,nc 1]
    [step,ninc i,nv "matches"] 2
  let mark := nbranch two (nc ndBinaryDataCert) (nc ndUnaryDataCert)
  let us := nbranch mono (nc 0) (ncall "tlean_k_pool_cons" [u,
    nbranch two (ncall "tlean_k_pool_cons" [v,nc 0]) (nc 0)])
  let out := nbranch (nor mono (nnot two)) su (ncall "tlean_k_rebuild_level" [nc 2,su,sv])
  let ty := kPi first (nbranch two (kPi second (kSort out)) (kSort out))
  let inspect := nseq
    [ nbind "ids" (nfield t "ctors")
    , nbind "u" (nbranch mono (nc 0) (kParam ls 1))
    , nbind "v" (nbranch (nor mono (nnot two)) (nc 0) (kParam ls 2))
    , nbind "su" (ncall "tlean_k_rebuild_level" [nc 1,u,nc 0])
    , nbind "sv" (ncall "tlean_k_rebuild_level" [nc 1,v,nc 0])
    , nbind "first" (kSort su),nbind "second" (kSort sv)
    , nbind "head" (kNode 2 id us)
    , nbranch (nall [gChecked head,nExact (gType t) ty])
        (nbranch (nall [check,nok,nnot (nread K_ERR)])
          (nput OFF_IND_POSITIVE id mark) (nc 0)) (nc 0) ]
  let eligible := nall [nor (nis arity 1) two,nor mono (neqv (nval ls) arity),
    nnot (ncount t "numIndices"),nnot (nget OFF_IND_POSITIVE id)]
  nfunction "tlean_nd_certify_data" ["types"]
    (nbranch (nshape ts 4 1) (nseq [nbind "arity" (ncount t "numParams"),
      nbranch eligible inspect (nc 0)]) (nc 0))

/-- Check a single polymorphic family independently of the
    monomorphic mutual block rule. No peer applications are allowed. -/
private def ndCertifyUniform : MLIRFunc :=
  let t := nv "ind"
  let ids := nv "ids"
  let id := ndecl t
  let ls := nfield t "levelParams"
  let i := nv "i"
  let u := nv "u"
  let sort := nv "sort"
  let step := nseq
    [ nbind "matches" (ncall "tlean_nd_unary_ctor"
        [id,nname (gAt ids i),sort,nv "head"])
    , nand (nv "matches") (nlt (ninc i) (nval ids)) ]
  let check := nloop "ctors" ["more","i","ok"] [nval ids,nc 0,nc 1]
    [step,ninc i,nv "matches"] 2
  let eligible := nall [nshape ls 4 1,nis (ncount t "numParams") 1,
    nnot (ncount t "numIndices"),nnot (ncount t "numNested"),
    ntag (nfield t "isRec") 5,nnot (nget OFF_IND_POSITIVE id)]
  let inspect := nseq
    [ nbind "u" (kParam ls 1)
    , nbind "sort" (kSort (ncall "tlean_k_rebuild_level" [nc 1,u,nc 0]))
    , nbind "head" (kNode 2 id (ncall "tlean_k_pool_cons" [u,nc 0]))
    , nbranch (nall [gChecked (nv "head"),nExact (gType t) (kPi sort sort)])
        (nbranch (nall [check,nok,nnot (nread K_ERR)])
          (nput OFF_IND_POSITIVE id (nc ndUniformCert)) (nc 0)) (nc 0) ]
  nfunction "tlean_nd_certify_uniform" ["ind","ids"]
    (nbranch eligible inspect (nc 0))

/-- Only the simple, nonindexed, monomorphic shape Sort u -> Sort u
    is eligible here. Empty types satisfy the field check vacuously. -/
private def ndUnaryType : MLIRFunc :=
  let t := nv "ind"
  let ty := gType t
  let ids := nv "ids"
  let i := nv "i"
  let arg := nget OFF_E_A ty
  let step := nseq
    [ nbind "matches" (ncall "tlean_nd_unary_ctor" [ndecl t,nname (gAt ids i),arg,nc 0])
    , nand (nv "matches") (nlt (ninc i) (nval ids)) ]
  let check := nloop "ctors" ["more","i","ok"] [nval ids,nc 0,nc 1]
    [step,ninc i,nv "matches"] 2
  let shape := nall [nshape (nfield t "levelParams") 4 0,nis (ncount t "numParams") 1,
    nnot (ncount t "numIndices"),nnot (ncount t "numNested"),nis (nget OFF_E_TAG ty) 5]
  nfunction "tlean_nd_unary_type" ["ind"]
    (nbranch shape (nseq [nbind "ids" (nfield t "ctors"),
      nbranch (nand (nis (nget OFF_E_TAG arg) 1) (gSame arg (nget OFF_E_B ty))) check (nc 0)]) (nc 0))

/-- Failure to certify a block leaves it usable as ordinary data.
    Do not publish a certificate for any peer before the last check. -/
private def ndCertifyUnary : MLIRFunc :=
  let ts := nv "types"
  let t := nv "t"
  let step := nseq
    [ nbind "eligible" (ncall "tlean_nd_unary_type" [t])
    , nand (nv "eligible") (nlt (nend t) (nend ts)) ]
  let valid := nloop "members" ["more","t","ok"] [nc 1,ninc ts,nc 0]
    [step,nend t,nv "eligible"] 2
  nfunction "tlean_nd_certify_unary" ["types"]
    (nbranch valid (neach "certify" ts (nput OFF_IND_POSITIVE (ndecl (nv "element")) (nc 1))) (nc 0))

/-- The recursive hypothesis must call another recursor in the same
    group on a field, with the shared parameters and premises intact. -/
private def ndRecursiveArg : MLIRFunc :=
  let e := nv "expr"
  let field := nv "field"
  let head := nv "head"
  let id := nv "id"
  let nf := nv "fields"
  let call := nv "call"
  let size := nv "size"
  let tail := nget OFF_E_B (nv "p")
  let peel := nloop "locals" ["more","p","n"] [nis (nget OFF_E_TAG e) 4,e,nc 0]
    [nis (nget OFF_E_TAG tail) 4,tail,ninc (nv "n")] 1
  let check := nseq
    [ nbind "binder" (ncall "tlean_nd_group_tail"
        [nv "lambdas",nc 4,nsub nf (ninc field)])
    , nbind "domain" (gLift (gChild (nv "binder") 4 0) (ninc field))
    , ncall "tlean_nd_check_recursive_field" [nv "domain",e,field,nf,id,nc 0,nc 1] ]
  nfunction "tlean_nd_recursive_arg" ["expr","fields","bound","lambdas"]
    (nseq [nbind "call" peel,nbind "size" (loopValue "locals" 2),
      nbind "major" (ncall "tlean_nd_bound_spine" [gChild call 3 1,nc 0,size]),
      nbind "index" (gChild (nv "major") 0 0),
      nrequire (nnot (nlt (nv "index") size)),nbind "field" (nsub (nv "index") size),
      nrequire (nand (nlt field nf) (nnot (nlt field (nv "bound")))),
      nbind "head" (ncall "tlean_nd_bound_spine" [gChild call 3 0,nadd nf size,nread gShared]),
      nbind "id" (gChild head 2 0),
      nrequire (nall [nis (nget OFF_C_DEF id) 5,neqv (nget OFF_C_ISPROP id) (nread K_GROUP),
        ncall "tlean_nd_group_universes" [head,nc 1]]),
      nbranch (nand nok (nlt (nc 0) size)) check (nc 0),
      field])

private def ndMinorBody : MLIRFunc :=
  let body := nv "body"
  let nf := nv "nf"
  let e := nv "e"
  let i := nv "i"
  let count := nloop "count" ["run","cur","i"]
    [nis (nget OFF_E_TAG body) 3,body,nc 0]
    [nis (nget OFF_E_TAG (nget OFF_E_A (nv "cur"))) 3,nget OFF_E_A (nv "cur"),ninc i] 2
  let step := nseq
    [ nbind "field" (ncall "tlean_nd_recursive_arg" [gChild e 3 1,nf,nv "bound",nv "lambdas"])
    , nand nok (nlt (nc 1) (nv "remaining")) ]
  let args := nloop "args" ["more","e","bound","remaining"]
    [nv "extra",body,nc 0,nv "extra"]
    [step,gChild e 3 0,ninc (nv "field"),nminus (nv "remaining") 1] 1
  nfunction "tlean_nd_minor_body" ["body","nf","minor","lambdas"]
    (nseq [nbind "argc" count,nbind "extra" (nsub (nv "argc") nf),
      nrequire (nnot (nlt nf (nv "extra"))),
      nbranch nok (nseq [nbind "applied" args,
        nrequire (gIsVar (ncall "tlean_nd_bound_spine" [nv "applied",nc 0,nf])
          (nv "minor"))]) (nc 0)])

/-- Replace the family head by one of its constructors. Preserve all
    type arguments and the universe instantiation of the major. -/
private def ndCtorAt : MLIRFunc :=
  let e := nv "e"
  let c := nv "ctor"
  let fuel := nv "fuel"
  nfunction "tlean_nd_ctor_at" ["e","ctor","fuel"]
    (nbranch (nand nok (nlt (nc 0) fuel))
      (nbranch (nis (nget OFF_E_TAG e) 3)
        (kApp (ncall "tlean_nd_ctor_at" [nget OFF_E_A e,c,nminus fuel 1]) (nget OFF_E_B e))
        (kNode 2 c (gChild e 2 1))) nfail)

private def ndRuleExpected : MLIRFunc :=
  let e := nv "e"
  let n := nv "n"
  nfunction "tlean_nd_rule_expected" ["e","n","out"]
    (nbranch n
      (nbranch (nis (nget OFF_E_TAG e) 4)
        (kPi (nget OFF_E_A e)
          (ncall "tlean_nd_rule_expected" [nget OFF_E_B e,nminus n 1,nv "out"])) nfail)
      (nv "out"))

/-- Close a positive recursive field over its local arguments. No
    recursive reference is permitted in the domain of any binder. -/
private def ndRelationWrap : MLIRFunc :=
  let e := nv "e"
  let n := nv "left"
  let next := nseq
    [ nbind "domain" (gChild e 5 0)
    , nrequire (nnot (ncall "tlean_k_start_occ" [nread K_GROUP,nv "domain",nc 1,nc 512]))
    , nbind "sub" (ncall "tlean_nd_relation_wrap" [gChild e 5 1,nminus n 1,nv "rule",
        nv "slot",nv "base",nv "low",nv "major"])
    , nbranch (nv "rule") (kNode 4 (nv "domain") (nv "sub")) (kPi (nv "domain") (nv "sub")) ]
  let result := kApp (gRelAt e (nv "slot") (nv "base") (nv "low")) (nv "major")
  nfunction "tlean_nd_relation_wrap" ["e","left","rule","slot","base","low","major"]
    (nbranch nok (nbranch n next result) (nc 0))

/-- Walk a constructor and the corresponding minor or equation together.
    Shift shared parameters under the new telescope. Reconstruct each
    indexed hypothesis or recursive call in field order, including all
    arguments of a function field. Compare the complete result. -/
private def ndRelationClauseLower : MLIRFunc :=
  let pos := nv "pos"
  let ctor := nv "ctor"
  let rhs := nv "rhs"
  let rule := nv "rule"
  let ordinal := nv "ordinal"
  let nf := nv "nf"
  let shared := nread gShared
  let depth := nv "depth"
  let start := nv "start"
  let field := nv "field"
  let ty := nv "ty"
  let cursor := nv "cursor"
  let acc := nv "acc"
  let prior := nv "prior"
  let dom := nv "dom"
  let slot := nv "slot"
  let np := nread gParams
  let gap := nsub depth np
  let locals := nv "locals"
  let term := nv "term"
  let count := nv "count"
  let peel := nloop "peel" ["run","term","count"] [nc 1,dom,nc 0]
    [ nseq [nbind "pi" (nand (nis (nget OFF_E_TAG term) 5) (nlt count (nc 32))),nv "pi"]
    , nbranch (nv "pi") (nget OFF_E_B term) term,nadd count (nv "pi") ] 1
  let motive := fun (which : NX) (extra : NX) =>
    gVar (nsub (nadd (nadd gap nf) extra) (ninc which))
  let bound := nadd (nsub nf field) prior
  let recHead := gRelConst (nget gRec slot) (nc 1)
  let funHead := nbranch rule
    (gRelVars recHead (nadd nf locals) shared) (motive slot (nadd prior locals))
  let major := gRelVars (gVar (nadd (nminus bound 1) locals)) (nc 0) locals
  let seen := nread gRelationSeen
  let low := nadd (nadd gap nf) (nadd prior locals)
  let direct := nseq
    [ nrequire (nlt locals (nc 32))
    , nset gRelationSeen (nbranch locals (nc 2) (nbranch seen seen (nc 1)))
    , nbind "slot" (ncall "tlean_nd_relation_slot" [nv "head"])
    , nbind "arg" (ncall "tlean_nd_relation_wrap" [gLift dom bound,locals,rule,slot,funHead,low,major])
    , nbranch rule (kApp acc (nv "arg"))
        (nseq [nrequire (gSame (gChild acc 5 0) (nv "arg")),gChild acc 5 1]) ]
  let other := nseq
    [ nrequire (nnot (ncall "tlean_k_start_occ" [nread K_GROUP,dom,nc 1,nc 512])),acc ]
  let step := nseq
    [ nbind "dom" (gRelMove (gChild ty 5 0) field gap)
    , nrequire (gSame dom (ncall "tlean_nd_child" [cursor,nv "tag",nc 0]))
    , nbind "head" (gGetHead peel),nbind "locals" (loopValue "peel" 2)
    , nbind "member" (ncall "tlean_k_group_member" [nv "head"])
    , nbind "updated" (nbranch (nv "member") direct other)
    , nand nok (nlt (ninc field) nf) ]
  let fields := nloop "fields" ["more","ty","cursor","acc","field","prior"]
    [nf,nv "ctorType",start,nv "initial",nc 0,nc 0]
    [step,gChild ty 5 1,nget OFF_E_B cursor,nv "updated",ninc field,
     nadd prior (nand (nv "member") (nnot rule))] 3
  let extra := nv "extra"
  let offset := nadd (nadd gap nf) extra
  let target := gLift (gRelMove (loopValue "fields" 1) nf gap) extra
  let expected := kApp (gRelAt target pos (motive pos extra) offset)
    (gRelVars (gRelVars (gRelConst ctor (nc 0)) offset np) extra nf)
  let check := nseq
    [ nrequire (gSame (loopValue "fields" 2) (nv "out"))
    , nbind "expected" (ncall "tlean_nd_rule_expected" [rhs,nadd shared nf,nv "result"])
    , nbind "sort" (gInfer (nv "expected"))
    , nrequire (nand (gChecked (nv "sort")) (nis (nget OFF_E_TAG (nv "sort")) 1))
    , nbind "inferred" (gInfer rhs)
    , nrequire (nand (gChecked (nv "inferred")) (gSame (nv "inferred") (nv "expected"))) ]
  let minor := nsub (nadd nf (nread gMinors)) (ninc ordinal)
  let run := nseq
    [ nbind "depth" (nbranch rule shared (nadd np (nadd (nread gMotives) ordinal)))
    , nbind "ctorType" (ncall "tlean_nd_relation_prefix" [nread gFirst,nget OFF_C_TY ctor,np,nc 0])
    , nbind "tag" (nbranch rule (nc 4) (nc 5))
    , nbind "start" (nbranch rule (ncall "tlean_nd_group_prefix" [rhs,nc 4])
        (gChild (gTail (nread gFirst) depth) 5 0))
    , nbind "initial" (nbranch rule (gRelVars (gVar minor) (nc 0) nf) (gTail start nf))
    , nbind "out" fields,nbind "extra" (loopValue "fields" 5)
    , nbind "result" expected
    , nbranch nok (nbranch rule check (nrequire (gSame (nv "out") (nv "result")))) (nc 0) ]
  nfunction "tlean_nd_relation_clause" ["pos","ctor","local","rhs"]
    (nseq [nbind "nf" (nget ndCtorFields ctor),nbind "rule" (nlt (nc 0) rhs),
      nbind "ordinal" (nadd (nget gStart pos) (nv "local")),
      nrequire (nall [nis (nget OFF_C_DEF ctor) 4,neqv (nget OFF_CTOR_OWNER ctor) (nget gOwner pos),
        neqv (nget OFF_CTOR_INDEX ctor) (nv "local"),nlt ordinal (nread gMinors),
        nlt (nadd shared (nadd nf nf)) (nc 256)]),
      nbranch nok run (nc 0)])

private def ndRelationMinors : MLIRFunc :=
  nfunction "tlean_nd_relation_minors" ["ind","pos"]
    (neach "minorTypes" (nfield (nv "ind") "ctors")
      (ncall "tlean_nd_relation_clause" [nv "pos",nname (nv "element"),nv "index",nc 0]))

private def ndGroupEquation : MLIRFunc :=
  let pos := nv "pos"
  let r := nv "rule"
  let nf := nv "nf"
  let rhs := nv "rhs"
  let n := nread gMinors
  let shared := nread gShared
  let count := nadd shared nf
  let minor := nsub (nadd nf n) (ninc (nadd (nget gStart pos) (nv "ordinal")))
  let motive := nsub (nadd nf (nadd n (nread gMotives))) (ninc pos)
  let rem := nv "rem"
  let ctor := nloop "fields" ["active","rem","acc"] [nf,nf,nv "base"]
    [nlt (nc 1) rem,nminus rem 1,kApp (nv "acc") (gVar (nminus rem 1))] 2
  let equation := nseq
    [ nbind "major" (gLift (nget gFamilies pos) nf)
    , nbind "base" (ncall "tlean_nd_ctor_at" [nv "major",nname (nfield r "ctor"),nc 128])
    , nbind "result" (kApp (gVar motive) ctor)
    , nbind "expected" (ncall "tlean_nd_rule_expected" [rhs,count,nv "result"])
    , nbind "sort" (gInfer (nv "expected"))
    , nrequire (nall [gChecked (nv "sort"),nis (nget OFF_E_TAG (nv "sort")) 1])
    , nbind "inferred" (gInfer rhs)
    , nrequire (nand (gChecked (nv "inferred")) (gSame (nv "inferred") (nv "expected"))) ]
  nfunction "tlean_nd_group_equation" ["pos","rule","ordinal"]
    (nseq [nbind "nf" (ncount r "nfields"),nbind "rhs" (gRef (nfield r "rhs")),
      nbind "prefix" (ncall "tlean_nd_group_prefix" [rhs,nc 4]),
      nbind "body" (ncall "tlean_nd_group_tail" [nv "prefix",nc 4,nf]),
      nbranch nok (ncall "tlean_nd_minor_body" [nv "body",nf,minor,nv "prefix"]) (nc 0),
      nbranch nok equation (nc 0)])

private def ndGroupRules : MLIRFunc :=
  nfunction "tlean_nd_group_rules" ["recursor","pos"]
    (neach "validate" (nfield (nv "recursor") "rules")
      (nbranch (nread gRelation)
        (ncall "tlean_nd_relation_clause" [nv "pos",nname (nfield (nv "element") "ctor"),
          nv "index",gRef (nfield (nv "element") "rhs")])
        (ncall "tlean_nd_group_equation" [nv "pos",nv "element",nv "index"])))


/-- The domain of a recursive field must be one of the complete
    closed families in this block. Return the position plus one, or
    zero if there is no exact match. -/
private def ndSmallFamily : MLIRFunc :=
  let i := nv "i"
  let step := nseq
    [ nbind "matched" (gSame (nv "domain") (nget gFamilies i))
    , nand (nnot (nv "matched")) (nlt (ninc i) (nread gMotives)) ]
  nfunction "tlean_nd_small_family" ["domain"]
    (nloop "choices" ["more","i","pos"] [nc 1,nc 0,nc 0]
      [step,ninc i,nbranch (nv "matched") (ninc i) (nc 0)] 2)

/-- Check each field and its corresponding recursive premise against
    the instantiated constructor. The i-th hypothesis is under all
    fields and the i previous hypotheses. -/
private def ndSmallFields : MLIRFunc :=
  let i := nv "i"
  let ty := nv "ty"
  let minor := nv "minor"
  let hyp := nv "hyp"
  let nf := nv "nf"
  let close := nget gFamilies (nv "pos")
  let initial := nget OFF_C_TY (nv "ctor")
  let opened := nbranch (nv "pos")
    (ncall "tlean_k_e_inst" [gChild initial 5 1,gChild close 3 1,nc 0,nc streamTermDepth])
    initial
  let step := nseq
    [ nbind "domain" (gChild ty 5 0)
    , nbind "index" (ncall "tlean_nd_small_family" [nv "domain"])
    , nrequire (nall [nlt (nc 0) (nv "index"),gSame (nv "domain") (gChild minor 5 0)])
    , nbind "motive" (nsub (nadd (nadd (nv "depth") nf) i) (nv "index"))
    , nbind "premise" (gChild hyp 5 0)
    , nrequire (nall [gIsVar (gChild (nv "premise") 3 0) (nv "motive"),
        gIsVar (gChild (nv "premise") 3 1) (nminus nf 1)])
    , nand nok (nlt (ninc i) nf) ]
  let result := nloop "domains" ["more","i","ty","minor","hyp"]
    [nf,nc 0,opened,nv "start",gTail (nv "start") nf]
    [step,ninc i,gChild ty 5 1,gChild minor 5 1,gChild hyp 5 1] 2
  nfunction "tlean_nd_small_fields" ["pos","ctor","nf","depth","start"]
    (nseq [nbind "target" result,nrequire (gSame (nv "target") close)])

/-- Read the constructor from the minor result. Its owner and
    ordinal must match the checked constructor list. All fields and
    recursive hypotheses are mandatory, even without iota rules. -/
private def ndSmallMinor : MLIRFunc :=
  let pos := nv "pos"
  let nf := nv "nf"
  let depth := nv "depth"
  let minor := nv "minor"
  let e := nv "e"
  let id := nv "ctor"
  let body := nloop "strip" ["more","e","seen"]
    [nis (nget OFF_E_TAG minor) 5,minor,nc 0]
    [nand (nis (nget OFF_E_TAG (nget OFF_E_B e)) 5) (nlt (nv "seen") (nc 126)),
      nget OFF_E_B e,ninc (nv "seen")] 1
  let check := nseq
    [ nbind "nf" (nget ndCtorFields id)
    , nbind "binders" (nadd nf nf)
    , nrequire (nall [nis (nget OFF_C_DEF id) 4,neqv (nget OFF_CTOR_OWNER id) (nget gOwner pos),
        neqv (nget OFF_CTOR_INDEX id) (nv "ordinal"),
        neqv (loopValue "strip" 2) (nv "binders"),
        nlt (nadd (nread gShared) (nv "binders")) (nc 128)])
    , nbind "function" (gChild (nv "body") 3 0)
    , nrequire (gIsVar (nv "function") (nsub (nadd depth (nv "binders")) (ninc pos)))
    , nbranch nok (nseq
        [ nbind "base" (ncall "tlean_nd_bound_spine" [nv "major",nf,nf])
        , nbind "expected" (ncall "tlean_nd_ctor_at" [nget gFamilies pos,id,nc 128])
        , nrequire (gSame (nv "base") (nv "expected"))
        , nbranch nok (ncall "tlean_nd_small_fields" [pos,id,nf,depth,minor]) (nc 0) ]) (nc 0) ]
  nfunction "tlean_nd_small_minor" ["pos","ordinal"]
    (nseq
      [ nbind "depth" (nadd (nread gMotives) (nadd (nget gStart pos) (nv "ordinal")))
      , nbind "minor" (gChild (gTail (nread gFirst) depth) 5 0)
      , nbind "body" body,nbind "major" (gChild (nv "body") 3 1)
      , nbind "ctor" (gGetHead (nv "major"))
      , nbranch (nand nok (nrange id 1 C_CAP)) check nfail ])

private def ndSmallMinors : MLIRFunc :=
  let pos := nv "pos"
  let i := nv "i"
  let count := nv "count"
  let step := nseq [ncall "tlean_nd_small_minor" [pos,i],nand nok (nlt (ninc i) count)]
  nfunction "tlean_nd_small_minors" ["pos"]
    (nseq [nbind "count" (nget OFF_C_NUMCTORS (nget gOwner pos)),
      nloop "minors" ["more","i"] [count,nc 0] [step,ninc i] 1])

/-- Check one direct minor. Every recursive field is a witness
    over the same index type. Every result index is closed and is
    reused in the corresponding motive application. -/
private def ndIndexedMinor : MLIRFunc :=
  let ctor := nv "ctor"
  let initial := nget OFF_C_TY ctor
  let d := nv "depth"
  let nf := nv "nf"
  let i := nv "i"
  let ty := nv "ty"
  let m := nv "minor"
  let h := nv "hyp"
  let premise := kApp (gVar (nminus (nadd (nadd d nf) i) 3)) (gVar (nminus nf 1))
  let step := nseq
    [ nrequire (gSame (gChild ty 5 0) (gWitnessAt (ninc i)))
    , nrequire (gSame (gChild m 5 0) (gWitnessAt (nadd d i)))
    , nrequire (gSame (gChild h 5 0) premise)
    , nand nok (nlt (ninc i) nf) ]
  let ctorTail := nloop "fields" ["more","i","ty","minor","hyp"]
    [nf,nc 0,gChild initial 5 1,nv "start",gTail (nv "start") nf]
    [step,ninc i,gChild ty 5 1,gChild m 5 1,gChild h 5 1] 2
  let endDepth := nadd d (nadd nf nf)
  let index := nv "targetIndex"
  let check := nseq
    [ nbranch nf (nset gHasWitness (nc 1)) (nc 0)
    , nbind "start" (gChild (gTail (nread gFirst) d) 5 0)
    , nbind "target" ctorTail,nbind "result" (loopValue "fields" 4)
    , nbind "targetIndex" (gChild (nv "target") 3 1)
    , nrequire (nall [nis (ndiv (nget OFF_E_DEF index) (nc 16)) 1,
        gSame (gChild (nv "target") 3 0) (kApp (kConst (nread K_GROUP)) (gVar nf)),
        gSame (gChild (nv "result") 3 0) (kApp (gVar (nminus endDepth 2)) index)])
    , nbind "major" (gChild (nv "result") 3 1)
    , nbind "base" (ncall "tlean_nd_bound_spine" [nv "major",nf,nf])
    , nrequire (gSame (nv "base") (kApp (kConst ctor) (gVar (nminus endDepth 1)))) ]
  nfunction "tlean_nd_indexed_minor" ["ctor","ordinal"]
    (nseq
      [ nbind "depth" (nplus (nv "ordinal") 3),nbind "nf" (nget ndCtorFields ctor)
      , nrequire (nall [nis (nget OFF_C_DEF ctor) 4,neqv (nget OFF_CTOR_OWNER ctor) (nread K_GROUP),
          neqv (nget OFF_CTOR_INDEX ctor) (nv "ordinal"),nlt endDepth (nc 128),
          gSame (gChild initial 5 0) (gChild (nread gFirst) 5 0)])
      , nbranch nok check (nc 0) ])

/-- The witness minor binds an index, the proof at that index and
    the induction hypothesis for that proof. Its result reconstructs
    the original witness using the certified owner's constructor. -/
private def ndCheckWitnessMinor : MLIRFunc :=
  let d := nv "depth"
  let dom := nread gIndexDomain
  let owner := nget gOwner (nc 1)
  let id := nv "ctor"
  let proof := kApp (gIndexedPred (ninc d)) (kBvar 0)
  let premise := kApp2 (gVar d) (kBvar 1) (kBvar 0)
  let intro := ncall "tlean_nd_ctor_at" [nread gCarrier,id,nc 3]
  let major := kApp2 (kApp intro (gIndexedPred (nplus d 3))) (kBvar 2) (kBvar 1)
  let expected := kPi dom (kPi proof (kPi premise (kApp (gVar d) major)))
  let check := nseq
    [ nrequire (nall [nis (nget OFF_C_DEF id) 4,neqv (nget OFF_CTOR_OWNER id) owner,
        nis (nget OFF_CTOR_INDEX id) 0,nis (nget ndCtorFields id) 2])
    , nrequire (gSame (nv "minor") expected) ]
  nfunction "tlean_nd_witness_minor" []
    (nseq
      [ nrequire (nread gHasWitness), nbind "depth" (nminus (nread gShared) 1)
      , nbind "minor" (gChild (gTail (nread gFirst) d) 5 0)
      , nbind "ctor" (gGetHead (gChild (gTail (nv "minor") (nc 3)) 3 1))
      , nbranch (nand nok (nrange id 1 C_CAP)) check nfail ])

private def ndReadGroup : MLIRFunc :=
  let ts := nv "types"
  let cs := nv "ctors"
  let rs := nv "recs"
  let t := ninc ts
  let r := ninc rs
  let x := nv "element"
  let i := nv "index"
  let pos := nget gPosition i
  let publish := nseq
    [ nbind "rid" (ndecl x)
    , nput OFF_C_REC_RULES (nv "rid") (nget OFF_REC_PENDING (nv "rid"))
    , nput OFF_REC_PENDING (nv "rid") (nc 0)
    , nput OFF_C_ISPROP (nv "rid") (nc 0) ]
  let relSameLevels := nand (ntag (nfield r "levelParams") 4)
    (neqv (nval (nfield r "levelParams")) (nval (nread gLevels)))
  let check := nseq
    [ nset gDirect (nval ts),nset gLevels (nfield t "levelParams")
    , nset gMotives (nval rs),nset gMinors (ncount r "numMinors")
    , nset gParams (ncount t "numParams"),nset gFirst (gType r)
    , nset gShared (nadd (nread gParams) (nadd (nread gMotives) (nread gMinors)))
    , nset gRelation (nall [ntag (nfield t "isRec") 6,nlt (nc 1) (nread gDirect),
        neqv (nread gDirect) (nread gMotives),nlt (nread gParams) (nc 32),
        ntag (nread gLevels) 4,nor relSameLevels
          (nall [nnot (nval (nread gLevels)),nlt (nc 0) (ncount t "numIndices"),
            nshape (nfield r "levelParams") 4 1])])
    , nset gRelationSeen (nc 0)
    , nset gPredicate (nbranch (nread ndModern) (ntag (nfield t "hasLargeElim") 5)
        (nand (nread gRelation) relSameLevels))
    , nset gImp (nbranch (nand (nread ndModern) (nread gPredicate))
        (nget ndKind (nfield t "isImpredicative")) (nc 0))
    , nbranch (nread gRelation) (nrequire (neqv (nread gPredicate) relSameLevels)) (nc 0)
    , nset gUParams (nbranch (nread gPredicate) (nc 0) (nname (ninc (nfield r "levelParams"))))
    , nbranch (nread gPredicate) (nrequire (nand (nor (nread gRelation) (nnot (nval (nread gLevels))))
        (nbranch gIndexed (nis (nread gMotives) 2)
          (nand (nor (nread gRelation) (nnot (nread gParams)))
            (nor (nis (nread gDirect) 1) (neqv (nread gDirect) (nread gMotives))))))) (nc 0)
    , nrequire (nall [nlt (nread gShared) (nc 127),ntag (nread gLevels) 4,
        nlt (nval (nread gLevels)) (nc 128),nnot gActive])
    , neach "collect" ts (nput gBlockIds i (ndecl x))
    , neach "headers" ts (ncall "tlean_nd_group_header" [x])
    , nset K_COMMITTED_MARK (nc 0)
    , nset K_GROUP (ndecl t),nset gTotal (nc 0)
    , neach "forward" ts (ncall "tlean_nd_group_forward" [x])
    , neach "install" ts (ncall "tlean_nd_group_ctors" [x,cs])
    , nrequire (neqv (nval cs) (nread gTotal))
    , nbranch nok (nbranch (nread gRelation) (ncall "tlean_nd_relation_families" [ts])
        (nbranch gIndexed (ncall "tlean_nd_witness_families" [])
          (ncall "tlean_nd_group_families" [nread gFirst]))) (nc 0)
    , nbranch (nor (nread gRelation) (nand (nread gPredicate) (nnot gSmallNested)))
        (nbranch (nread gRelation)
          (nseq [neach "relMinors" ts (ncall "tlean_nd_relation_minors" [x,i]),
            nrequire (nlt (nc 0) (nread gRelationSeen)),
            nbranch (nread ndModern) (nc 0)
              (neach "relFlags" ts (nrequire (neqv (ntag (nfield x "isReflexive") 6)
                (nis (nread gRelationSeen) 2))))])
          (neach "minorFamilies" ts (ncall "tlean_nd_predicate_minors" [x,i]))) (nc 0)
    , neach "signatures" rs (ncall "tlean_nd_group_signature" [x,i])
    , nbranch (nand nok gSmallNested)
        (nbranch gIndexed (nseq
            [neach "directMinors" cs (ncall "tlean_nd_indexed_minor" [ndecl x,i]),
             nbranch nok (ncall "tlean_nd_witness_minor" []) (nc 0)])
          (neach "nestedMinors" rs (ncall "tlean_nd_small_minors" [pos]))) (nc 0)
    , neach "stage" rs (ncall "tlean_nd_group_register" [x,pos])
    , neach "checkRules" rs (ncall "tlean_nd_group_rules" [x,pos])
    , nrequire (nnot (nread K_ERR))
    , neach "publish" rs publish
    , nbranch nok (ncall "tlean_nd_certify_unary" [ts]) (nc 0)
    , nbranch nok (ncall "tlean_nd_certify_data" [ts]) (nc 0)
    , nset K_GROUP (nc 0)
    , nset K_COMMITTED_MARK (nc E_SCRATCH_BASE)
    , nbranch nok (nseq [ncall "tlean_nd_bump_epochs" [], ncall "tlean_nd_release" [nc 0, nc E_SCRATCH_BASE], nrecord]) (nc 0) ]
  nfunction "tlean_nd_group" ["types","ctors","recs"]
    (nbranch (nall [ntag ts 4,ntag cs 4,ntag rs 4,nrange (nval ts) 1 128,
       nrange (nval rs) 2 128,nlt (nval cs) (nc 128),nnot (nlt (nval rs) (nval ts))])
      check nfail)

private def ndSameLevels : MLIRFunc :=
  let x := nv "x"
  let y := nv "y"
  let nx := nget OFF_P_NEXT x
  let ny := nget OFF_P_NEXT y
  let step := nseq
    [ nbind "matched" (nand (nlt (nc 0) y) (ncall "tlean_k_u_eq_rec"
        [nget OFF_P_VAL x,nget OFF_P_VAL y,nc 128]))
    , nand (nv "matched") (nlt (nc 0) nx) ]
  nfunction "tlean_nd_same_levels" ["left","right"]
    (nloop "parallel" ["more","x","y","ok"] [nv "left",nv "left",nv "right",nnot (nv "right")]
      [step,nx,ny,nand (nv "matched") (nnot ny)] 3)


/-- Match the local telescope of a recursive field and the arguments
    of the recursive call. Its indices must come from the field type. -/
private def ndCheckRecursiveField : MLIRFunc :=
  let ty := nv "ty"
  let term := nv "term"
  let idx := nv "idx"
  let count := nv "count"
  let n := nv "n"
  let size := nv "size"
  let ix := nv "indices"
  let more := nseq
    [ nrequire (gSame (gChild ty 5 0) (gChild term 4 0))
    , nand nok (nis (nget OFF_E_TAG (gChild ty 5 1)) 5) ]
  let peel := nloop "peel" ["loop","ty","term","n"]
    [nis (nget OFF_E_TAG (nv "domain")) 5,nv "domain",nv "arg",nc 0]
    [more,gChild ty 5 1,gChild term 4 1,ninc n] 2
  let step := nseq
    [ nrequire (gSame (gChild idx 3 1) (gChild (nv "app") 3 1))
    , nand nok (nlt (nc 1) count) ]
  let parameters := nloop "ix" ["more","idx","app","count"]
    [ix,ncall "tlean_k_whnf" [loopValue "peel" 1,nc 128],gChild (nv "call") 3 0,ix]
    [step,gChild idx 3 0,gChild (nv "app") 3 0,nminus count 1] 2
  nfunction "tlean_nd_check_recursive_field" ["domain","arg","field","nf","rid","indices","shift"]
    (nseq [nbind "call" peel,nbind "size" (loopValue "peel" 3),
      nbind "major" (ncall "tlean_nd_bound_spine" [gChild (nv "call") 3 1,nc 0,size]),
      nrequire (gIsVar (nv "major") (nadd (nv "field") size)),
      nbind "params" parameters,
      nbind "head" (ncall "tlean_nd_bound_spine"
        [nv "params",nadd (nv "nf") size,nread gShared]),
      nrequire (neqv (gChild (nv "head") 2 0) (nv "rid")),
      nrequire (ncall "tlean_nd_group_universes" [nv "head",nv "shift"])])

/-- Peel local arguments, then expose transparent aliases of the result family. -/
private def ndFieldResult : MLIRFunc :=
  let ty := nv "ty"
  let result := nloop "strip" ["more","ty"] [nis (nget OFF_E_TAG (nv "domain")) 5,nv "domain"]
      [nis (nget OFF_E_TAG (nget OFF_E_B ty)) 5,nget OFF_E_B ty] 1
  nfunction "tlean_nd_field_result" ["domain"]
    (ncall "tlean_k_whnf" [result,nc 128])

/-- The minor premise receives all fields in declaration order, then
    exactly the hypotheses for the recursive fields. Peel from the right. -/
private def ndSingleEquation : MLIRFunc :=
  let recInfo := nv "recInfo"
  let owner := nv "owner"
  let rule := nv "rule"
  let nf := nv "nf"
  let np := nv "np"
  let minors := nv "minors"
  let ctor := nv "ctor"
  let field := nv "field"
  let earlier := nv "earlier"
  let current := nv "current"
  let actual := nv "actual"
  let rhs := gRef (nfield rule "rhs")
  let next := nseq
    [ nbind "earlier" (nsub nf (ninc field))
    , nbind "binder" (gTail (nv "domains") earlier)
    , nbind "expected" (ncall "tlean_k_e_lift" [gChild (nv "binder") 5 0,earlier,ninc minors,nc streamTermDepth])
    , nbind "lambda" (ncall "tlean_nd_group_tail" [nv "lambdas",nc 4,earlier])
    , nbind "actual" (gChild (nv "lambda") 4 0)
    , nrequire (nbranch (gSame actual (nv "expected")) (nc 1)
        (gSame (ncall "tlean_k_whnf" [actual,nc 128]) (ncall "tlean_k_whnf" [nv "expected",nc 128])))
    , nbind "result" (ncall "tlean_nd_field_result" [actual])
    , nbind "recursive" (neqv (gGetHead (nv "result")) owner)
    , nbranch (nand nok (nv "recursive"))
        (ncall "tlean_nd_check_recursive_field"
          [gLift actual (ninc field),gChild current 3 1,field,nf,ndecl recInfo,ncount recInfo "numIndices",nc 0]) (nc 0)
    , nand nok (nlt (ninc field) nf) ]
  let data := nloop "hyps" ["more","field","current"] [nf,nc 0,nv "body"]
    [next,ninc field,nbranch (nv "recursive") (gChild current 3 0) current] 2
  nfunction "tlean_nd_single_equation" ["recInfo","owner","rule","ordinal"]
    (nseq [nbind "nf" (ncount rule "nfields"),nbind "ctor" (nname (nfield rule "ctor")),
      nbind "np" (ncount recInfo "numParams"),nbind "minors" (ncount recInfo "numMinors"),
      nrequire (nlt (nv "ordinal") minors),
      nset gLevels (nfield recInfo "levelParams"),nset gFirst (gType recInfo),
      nset gShared (ninc (nadd np minors)),
      nbind "domains" (gTail (nget OFF_C_TY ctor) np),
      nbind "lambdas" (ncall "tlean_nd_group_prefix" [rhs,nc 4]),
      nbind "body" (ncall "tlean_nd_group_tail" [nv "lambdas",nc 4,nf]),
      nbind "fields" data,
      nbind "minor" (ncall "tlean_nd_bound_spine" [nv "fields",nc 0,nf]),
      nrequire (gIsVar (nv "minor") (nsub (nadd nf minors) (ninc (nv "ordinal")))),
      nrequire (nnot (nread K_ERR))])

private def kDropArgs : MLIRFunc :=
  let e := nv "e"
  let n := nv "n"
  nfunction "tlean_k_drop_args" ["app","skip"]
    (nloop "drop" ["more","e","n"] [nv "skip",nv "app",nv "skip"]
      [nlt (nc 1) n,nget OFF_E_A e,nminus n 1] 1)

/-- Lower Expr.lookupArgument. Count is at most 32 and the application
    supplied to this walk has at least that many argument nodes. -/
private def kSpineVariable : MLIRFunc :=
  let index := nv "index"
  let depth := nv "depth"
  let count := nv "count"
  let arg := nv "arg"
  let outside := ncall "tlean_k_rebuild" [nc 0,nsub index count,nc 0,nc 0]
  let bound := nseq
    [ nbind "entry" (ncall "tlean_k_drop_args" [nv "root",nsub index depth])
    , nbind "arg" (nget OFF_E_B (nv "entry"))
    , nbranch depth (ncall "tlean_k_e_lift" [arg,nc 0,depth,nv "fuel"]) arg ]
  nfunction "tlean_k_spine_var" ["expr","index","root","depth","count","fuel"]
    (nbranch (nlt index depth) (nv "expr")
      (nbranch (nlt (nsub index depth) count) bound outside))

/-- Helper: read-only check whether `x` is a closed no-uparam term, an in-range `BVar`,
    or a 1..2-arg `App` whose leaves are all closed no-uparam or in-range `BVar`s.
    Returns `1` if eligible (zero allocations), `0` otherwise. -/
private def kCanSmallChild (x dBase count : NX) : NX :=
  let leafOk := fun (z : NX) =>
    nlet1 z (fun zv =>
      nbranch (nlt (nminus zv 1) (nc (E_CAP - 1)))
        (nlet1 (ngetExprWord 0 zv) (fun zw0 =>
          nbranch (nand zw0 (nc E_HAS_UPARAM_FLAG)) (nc 0)
            (nbranch (nis (nshr zw0 (nc E_SCOPE_SHIFT)) 1) (nc 1)
              (nbranch (nnot (nand zw0 (nc E_TAG_MASK)))
                (nlet1 (nget OFF_E_A zv) (fun zidx =>
                  nand (nlt zidx count) (nlt (nadd dBase zidx) (nc WORK_CAP))))
                (nc 0)))))
        (nc 0))
  nlet1 x (fun xv =>
    nbranch (leafOk xv) (nc 1)
      (nbranch (nand (nlt (nminus xv 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG xv) 3))
        (nbranch (leafOk (nget OFF_E_B xv))
          (nlet1 (nget OFF_E_A xv) (fun xf =>
            nbranch (leafOk xf) (nc 1)
              (nbranch (nand (nlt (nminus xf 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG xf) 3))
                (nand (leafOk (nget OFF_E_B xf)) (leafOk (nget OFF_E_A xf)))
                (nc 0))))
          (nc 0))
        (nc 0)))

/-- Linear-budget check whether `BVar depth` occurs free in `expr`.
    Returns remaining node budget (`> 0` = definitely absent; `0` = occurs or
    budget exhausted / conservative fallback). Prunes `scopeCode <= depth + 1`
    in O(1) without spending budget, peels `App` and `Pi` telescopes iteratively,
    and threads remaining budget across all children so DAGs are strictly O(budget).
    Results for `cod` are memoized in epoch-tagged L2-resident `OFF_BVAR0_CACHE`. -/
private def kHasBVar0Fn : MLIRFunc :=
  let expr := nv "expr"
  let depth := nv "depth"
  let budget := nv "budget"
  let appStep := nseq
    [ nbind "hb1" (ncall "tlean_k_has_bvar0" [nget OFF_E_B (nv "acur"), depth, nv "abud"])
    , nbind "afn" (nget OFF_E_A (nv "acur"))
    , nbind "afnOk" (nall [nlt (nc 1) (nv "hb1"), nlt (nminus (nv "afn") 1) (nc (E_CAP - 1)),
        nlt (nv "ast") (nc 63)])
    , nbind "afnW0" (nbranch (nv "afnOk") (ngetExprWord 0 (nv "afn")) (nc 0))
    , nbind "afnPrune" (nnot (nlt (ninc depth) (nshr (nv "afnW0") (nc E_SCOPE_SHIFT))))
    , nbind "afnIsApp" (nall [nv "afnOk", nnot (nv "afnPrune"), nis (nand (nv "afnW0") (nc E_TAG_MASK)) 3])
    , nbind "nabud" (nbranch (nv "afnIsApp") (nminus (nv "hb1") 1) (nv "hb1"))
    , nv "afnIsApp" ]
  let piStep := nseq
    [ nbind "hp1" (ncall "tlean_k_has_bvar0" [nget OFF_E_A (nv "pcur"), nv "pdep", nv "pbud"])
    , nbind "pbod" (nget OFF_E_B (nv "pcur"))
    , nbind "pdep1" (ninc (nv "pdep"))
    , nbind "pbOk" (nall [nlt (nc 1) (nv "hp1"), nlt (nminus (nv "pbod") 1) (nc (E_CAP - 1)),
        nlt (nv "pst") (nc 127)])
    , nbind "pbW0" (nbranch (nv "pbOk") (ngetExprWord 0 (nv "pbod")) (nc 0))
    , nbind "pbPrune" (nnot (nlt (ninc (nv "pdep1")) (nshr (nv "pbW0") (nc E_SCOPE_SHIFT))))
    , nbind "pbIsPi" (nall [nv "pbOk", nnot (nv "pbPrune"), nis (nand (nv "pbW0") (nc E_TAG_MASK)) 5])
    , nbind "npbud" (nbranch (nv "pbIsPi") (nminus (nv "hp1") 1) (nv "hp1"))
    , nv "pbIsPi" ]
  nfunction "tlean_k_has_bvar0" ["expr", "depth", "budget"]
    (nbranch (nall [nlt (nc 0) budget, nlt (nminus expr 1) (nc (E_CAP - 1))])
      (nlet1 (ngetExprWord 0 expr) (fun (w0 : NX) =>
        nlet1 (nshr w0 (nc E_SCOPE_SHIFT)) (fun (sc : NX) =>
          nbranch (nnot (nlt (ninc depth) sc)) budget
            (nlet1 (nand w0 (nc E_TAG_MASK)) (fun (tg : NX) =>
              nbranch (nnot tg)
                (nbranch (neqv (nget OFF_E_A expr) depth) (nc 0) budget)
                (nlet1 (nminus budget 1) (fun (b1 : NX) =>
                  nbranch (nis tg 3)
                    (nseq
                      [ nbind "remA" (nloop "hbv_app" ["ago", "acur", "abud", "ast"]
                          [nc 1, expr, b1, nc 0]
                          [appStep, nv "afn", nv "nabud", ninc (nv "ast")] 2)
                      , nbranch (nlt (nc 0) (nv "remA"))
                          (ncall "tlean_k_has_bvar0" [loopValue "hbv_app" 1, depth, nv "remA"])
                          (nc 0) ])
                    (nbranch (nis tg 5)
                      (nseq
                        [ nbind "remP" (nloop "hbv_pi" ["pgo", "pcur", "pdep", "pbud", "pst"]
                            [nc 1, expr, depth, b1, nc 0]
                            [piStep, nv "pbod", nv "pdep1", nv "npbud", ninc (nv "pst")] 3)
                        , nbranch (nlt (nc 0) (nv "remP"))
                            (ncall "tlean_k_has_bvar0" [loopValue "hbv_pi" 1, loopValue "hbv_pi" 2, nv "remP"])
                            (nc 0) ])
                      (nbranch (nis tg 4)
                        (nlet1 (ncall "tlean_k_has_bvar0" [nget OFF_E_A expr, depth, b1]) (fun (rb : NX) =>
                          nbranch (nlt (nc 0) rb)
                            (ncall "tlean_k_has_bvar0" [nget OFF_E_B expr, ninc depth, rb])
                            (nc 0)))
                        (nbranch (nis tg 6)
                          (nlet1 (ncall "tlean_k_has_bvar0" [nget OFF_E_A expr, depth, b1]) (fun (rb1 : NX) =>
                            nbranch (nlt (nc 0) rb1)
                              (nlet1 (ncall "tlean_k_has_bvar0" [nget OFF_E_B expr, depth, rb1]) (fun (rb2 : NX) =>
                                nbranch (nlt (nc 0) rb2)
                                  (ncall "tlean_k_has_bvar0" [nget OFF_E_C expr, ninc depth, rb2])
                                  (nc 0)))
                              (nc 0)))
                          (nbranch (nis tg 9)
                            (ncall "tlean_k_has_bvar0" [nget OFF_E_C expr, depth, b1])
                            budget)))))))))))
      (nc 0))

/-- Materialize a bit-63 tagged lazy raw spine arg at `OFF_WORK_D[slot]` using the
    active FVar frame `(K_CUR_FV_BASE, K_CUR_FV_CNT)` and cache the canonical result
    back in-place. -/
private def kMaterializeSpineArgFn : MLIRFunc :=
  let slot := nv "slot"
  nfunction "tlean_k_materialize_spine_arg" ["slot"]
    (nlet1 (nget OFF_WORK_D slot) (fun (raw : NX) =>
      nbranch (nlt (nc THUNK_MAX_CANON) raw)
        (nlet1 (nand raw (nc THUNK_MAX_CANON)) (fun (expr : NX) =>
          nlet1 (ncall "tlean_k_open_frame"
              [expr, nread K_CUR_FV_BASE, nread K_CUR_FV_CNT, nread K_CUR_FV_MKEY]) (fun (opened : NX) =>
            nseq [nput OFF_WORK_D slot opened, opened])))
        raw))

/-- Read canonical `ExprId` from `OFF_WORK_D[slot]`, materializing a bit-63 tagged
    lazy raw spine arg on first read with 1 predicted-not-taken branch in the canonical case. -/
private def kLoadWorkD (slot : NX) : NX :=
  nlet1 slot (fun (sl : NX) =>
    nlet1 (nget OFF_WORK_D sl) (fun (raw : NX) =>
      nbranch (nlt (nc THUNK_MAX_CANON) raw)
        (ncall "tlean_k_materialize_spine_arg" [sl])
        raw))

/-- Materialize a child already verified by `kCanSmallChild`. -/
private def kBuildSmallChild (x dBase : NX) : NX :=
  let leafGet := fun (z : NX) =>
    nlet1 z (fun (zv : NX) =>
      nlet1 (ngetExprWord 0 zv) (fun (zw0 : NX) =>
        nbranch (nis (nshr zw0 (nc E_SCOPE_SHIFT)) 1) zv
          (nbranch (nnot (nand zw0 (nc E_TAG_MASK)))
            (kLoadWorkD (nadd dBase (nget OFF_E_A zv)))
            (nc 0))))
  nlet1 x (fun xv =>
    nlet1 (leafGet xv) (fun rv =>
      nbranch (nlt (nc 0) rv) rv
        (nlet1 (leafGet (nget OFF_E_B xv)) (fun ba =>
          nlet1 (nget OFF_E_A xv) (fun xf =>
            nlet1 (leafGet xf) (fun bf =>
              nbranch (nlt (nc 0) bf)
                (ncall "tlean_k_rebuild" [nc 3, bf, ba, nc 0])
                (nlet1 (ncall "tlean_k_rebuild"
                    [nc 3, leafGet (nget OFF_E_A xf), leafGet (nget OFF_E_B xf), nc 0]) (fun t1 =>
                  nbranch (nlt (nc 0) t1)
                    (ncall "tlean_k_rebuild" [nc 3, t1, ba, nc 0]) (nc 0)))))))))

/-- Helper MLIR function: materialize a read-only-verified leaf or 1..2-arg `App` child
    under `OFF_WORK_D[dBase ..)`. -/
private def kDischargeChildFn : MLIRFunc :=
  nfunction "tlean_k_discharge_child" ["x", "dBase"]
    (kBuildSmallChild (nv "x") (nv "dBase"))

/-- Batch-instantiate `count` arguments stored in `OFF_WORK_D[dBase .. dBase + count - 1]`
    (where `OFF_WORK_D[dBase + j]` corresponds to `bvar j`) into `expr` at depth 0.
    Caller guarantees `count > 0`, `1 <= expr < E_CAP`, and `w0 == word0(expr)` with `scopeCode != 1`.
    Uses O(1) bare-BVar fast path, zero-copy 1..4-arg `App` spine fast path (supporting both
    leaf and 1..2-arg `App` children, verified read-only before any `tlean_k_rebuild` call so
    misses waste zero allocations), single-arg `tlean_k_e_inst` for `count == 1 || scopeCode == 2`,
    direct 2-arg copy for `count == 2 || scopeCode == 3`, and effective count `min(count, sc - 1)`
    when `sc > 3`. -/
private def kDischargeWorkFn : MLIRFunc :=
  let expr := nv "expr"
  let dBase := nv "dBase"
  let count := nv "count"
  let w0 := nv "w0"
  let sc := nv "sc"
  let tg := nv "tg"
  let idx := nv "idx"
  let eff := nv "eff"
  let leafResolve := fun (x : NX) =>
    nlet1 x (fun xv =>
      nbranch (nlt (nminus xv 1) (nc (E_CAP - 1)))
        (nlet1 (ngetExprWord 0 xv) (fun xw0 =>
          nbranch (nis (nshr xw0 (nc E_SCOPE_SHIFT)) 1) xv
            (nbranch (nnot (nand xw0 (nc E_TAG_MASK)))
              (nlet1 (nget OFF_E_A xv) (fun xidx =>
                nbranch (nand (nlt xidx count) (nlt (nadd dBase xidx) (nc WORK_CAP)))
                  (kLoadWorkD (nadd dBase xidx)) (nc 0)))
              (nc 0))))
        (nc 0))
  let childOk := fun (x : NX) => kCanSmallChild x dBase count
  let childBuild := fun (x : NX) =>
    nlet1 x (fun xv =>
      nlet1 (leafResolve xv) (fun rv =>
        nbranch (nlt (nc 0) rv) rv
          (ncall "tlean_k_discharge_child" [xv, dBase])))
  let smallAppFast :=
    nlet1 (nget OFF_E_B expr) (fun rawA0 =>
      nbranch (childOk rawA0)
        (nlet1 (nget OFF_E_A expr) (fun f0 =>
          nlet1 (leafResolve f0) (fun r0 =>
            nbranch (nlt (nc 0) r0)
              (nlet1 (childBuild rawA0) (fun a0 =>
                nbranch (nlt (nc 0) a0) (ncall "tlean_k_rebuild" [nc 3, r0, a0, nc 0]) (nc 0)))
              (nbranch (nand (nlt (nminus f0 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f0) 3))
                (nlet1 (nget OFF_E_B f0) (fun rawA1 =>
                  nbranch (childOk rawA1)
                    (nlet1 (nget OFF_E_A f0) (fun f1 =>
                      nlet1 (leafResolve f1) (fun r1 =>
                        nbranch (nlt (nc 0) r1)
                          (nlet1 (childBuild rawA1) (fun a1 =>
                            nlet1 (nbranch (nlt (nc 0) a1) (ncall "tlean_k_rebuild" [nc 3, r1, a1, nc 0]) (nc 0)) (fun t1 =>
                              nbranch (nlt (nc 0) t1)
                                (nlet1 (nbranch (neqv rawA0 rawA1) a1 (childBuild rawA0)) (fun a0 =>
                                  nbranch (nlt (nc 0) a0) (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                                (nc 0))))
                          (nbranch (nand (nlt (nminus f1 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f1) 3))
                            (nlet1 (nget OFF_E_B f1) (fun rawA2 =>
                              nbranch (childOk rawA2)
                                (nlet1 (nget OFF_E_A f1) (fun f2 =>
                                  nlet1 (leafResolve f2) (fun r2 =>
                                    nbranch (nlt (nc 0) r2)
                                      (nlet1 (childBuild rawA2) (fun a2 =>
                                        nlet1 (nbranch (nlt (nc 0) a2) (ncall "tlean_k_rebuild" [nc 3, r2, a2, nc 0]) (nc 0)) (fun t2 =>
                                          nbranch (nlt (nc 0) t2)
                                            (nlet1 (nbranch (neqv rawA1 rawA2) a2 (childBuild rawA1)) (fun a1 =>
                                              nlet1 (nbranch (nlt (nc 0) a1) (ncall "tlean_k_rebuild" [nc 3, t2, a1, nc 0]) (nc 0)) (fun t1 =>
                                                nbranch (nlt (nc 0) t1)
                                                  (nlet1 (nbranch (neqv rawA0 rawA1) a1 (nbranch (neqv rawA0 rawA2) a2 (childBuild rawA0))) (fun a0 =>
                                                    nbranch (nlt (nc 0) a0) (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                                                  (nc 0))))
                                            (nc 0))))
                                      (nbranch (nand (nlt (nminus f2 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f2) 3))
                                        (nlet1 (nget OFF_E_B f2) (fun rawA3 =>
                                          nbranch (childOk rawA3)
                                            (nlet1 (leafResolve (nget OFF_E_A f2)) (fun r3 =>
                                              nbranch (nlt (nc 0) r3)
                                                (nlet1 (childBuild rawA3) (fun a3 =>
                                                  nlet1 (nbranch (nlt (nc 0) a3) (ncall "tlean_k_rebuild" [nc 3, r3, a3, nc 0]) (nc 0)) (fun t3 =>
                                                    nbranch (nlt (nc 0) t3)
                                                      (nlet1 (nbranch (neqv rawA2 rawA3) a3 (childBuild rawA2)) (fun a2 =>
                                                        nlet1 (nbranch (nlt (nc 0) a2) (ncall "tlean_k_rebuild" [nc 3, t3, a2, nc 0]) (nc 0)) (fun t2 =>
                                                          nbranch (nlt (nc 0) t2)
                                                            (nlet1 (nbranch (neqv rawA1 rawA2) a2 (nbranch (neqv rawA1 rawA3) a3 (childBuild rawA1))) (fun a1 =>
                                                              nlet1 (nbranch (nlt (nc 0) a1) (ncall "tlean_k_rebuild" [nc 3, t2, a1, nc 0]) (nc 0)) (fun t1 =>
                                                                nbranch (nlt (nc 0) t1)
                                                                  (nlet1 (nbranch (neqv rawA0 rawA1) a1 (nbranch (neqv rawA0 rawA2) a2 (nbranch (neqv rawA0 rawA3) a3 (childBuild rawA0)))) (fun a0 =>
                                                                    nbranch (nlt (nc 0) a0) (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                                                                  (nc 0))))
                                                            (nc 0))))
                                                      (nc 0))))
                                                (nc 0)))
                                            (nc 0)))
                                        (nc 0)))))
                                (nc 0)))
                            (nc 0)))))
                    (nc 0)))
                (nc 0)))))
        (nc 0))
  let copyTwo := nseq
    [ nbind "ct0" (nlet1 (nget OFF_WORK_D dBase) (fun (dv : NX) =>
        nbranch (nlt (nc THUNK_MAX_CANON) dv) (nc 0) dv))
    , nbind "ct1" (nlet1 (nget OFF_WORK_D (ninc dBase)) (fun (dv : NX) =>
        nbranch (nlt (nc THUNK_MAX_CANON) dv) (nc 0) dv))
    , nput OFF_WORK_A (nc 1) (nv "ct0")
    , nput OFF_WORK_A (nc 0) (nv "ct1")
    , ncall "tlean_k_e_many_work" [expr, nc 2, nc 0, nc streamTermDepth, nc 0] ]
  let copyLoop := nseq
    [ nbind "cm1" (nminus eff 1)
    , nloop "copyWork" ["go", "j"] [nc 1, nc 0]
        [ nseq
            [ nlet1 (nget OFF_WORK_D (nadd dBase (nv "j"))) (fun (dv : NX) =>
                nput OFF_WORK_A (nsub (nv "cm1") (nv "j"))
                  (nbranch (nlt (nc THUNK_MAX_CANON) dv) (nc 0) dv))
            , nlt (ninc (nv "j")) eff ]
        , ninc (nv "j") ] 1
    , ncall "tlean_k_e_many_work" [expr, eff, nc 0, nc streamTermDepth, nc 0] ]
  let bvarCase := nseq
    [ nbind "idx" (nget OFF_E_A expr)
    , nbranch (nlt idx count)
        (kLoadWorkD (nadd dBase idx))
        (ncall "tlean_k_rebuild" [nc 0, nsub idx count, nc 0, nc 0]) ]
  let slowBody := nseq
    [ nbranch (nor (nis count 2) (nis sc 3)) copyTwo
        (nseq
          [ nbind "eff" (nbranch (nand (nlt (nc 3) sc) (nlt (nminus sc 1) count))
              (nminus sc 1) count)
          , copyLoop ]) ]
  nfunction "tlean_k_discharge_work" ["expr", "dBase", "count", "w0"]
    (nseq
      [ nbind "tg" (nand w0 (nc E_TAG_MASK))
      , nbranch (nnot tg) bvarCase
          (nseq
            [ nbind "sc" (nshr w0 (nc E_SCOPE_SHIFT))
            , nbranch (nor (nis count 1) (nis sc 2))
                (ncall "tlean_k_e_inst" [expr, kLoadWorkD dBase, nc 0, nc streamTermDepth])
                (nbranch (nis tg 3)
                  (nlet1 smallAppFast (fun sf =>
                    nbranch (nlt (nc 0) sf) sf
                      (nbranch (nnot (nread K_ERR)) slowBody (nc 0))))
                  slowBody) ]) ])

private def kDischargeWork (expr dBase count : NX) : NX :=
  nlet1 expr (fun e =>
    nlet1 count (fun cnt =>
      nbranch cnt
        (nbranch (nlt (nminus e 1) (nc (E_CAP - 1)))
          (nlet1 (ngetExprWord 0 e) (fun w0 =>
            nbranch (nis (nshr w0 (nc E_SCOPE_SHIFT)) 1) e
              (nbranch (nnot (nand w0 (nc E_TAG_MASK)))
                (nlet1 (nget OFF_E_A e) (fun idx =>
                  nbranch (nlt idx cnt)
                    (kLoadWorkD (nadd dBase idx))
                    (ncall "tlean_k_rebuild" [nc 0, nsub idx cnt, nc 0, nc 0])))
                (ncall "tlean_k_discharge_work" [e, dBase, cnt, w0]))))
          e)
        e))

/-- One-shot spine discharge directly from an application chain into `OFF_WORK_A`
    + `tlean_k_e_many_work` (avoiding `tlean_k_e_many` / `tlean_k_spine_var`). -/
private def kDischargeAppFn : MLIRFunc :=
  let expr := nv "expr"
  let root := nv "root"
  let count := nv "count"
  let w0 := nv "w0"
  let sc := nv "sc"
  let tg := nv "tg"
  let idx := nv "idx"
  let bvarCase := nseq
    [ nbind "idx" (nget OFF_E_A expr)
    , nbranch (nlt idx count)
        (nget OFF_E_B (ncall "tlean_k_drop_args" [root, idx]))
        (ncall "tlean_k_rebuild" [nc 0, nsub idx count, nc 0, nc 0]) ]
  let copyAndMany := nbranch (nlt count (nc (WORK_CAP + 1)))
    (nseq
      [ nbind "cm1" (nminus count 1)
      , nloop "copyApp" ["go", "cur", "j"] [nc 1, root, nc 0]
          [ nseq
              [ nput OFF_WORK_A (nsub (nv "cm1") (nv "j")) (nget OFF_E_B (nv "cur"))
              , nlt (ninc (nv "j")) count ]
          , nget OFF_E_A (nv "cur")
          , ninc (nv "j") ] 2
      , ncall "tlean_k_e_many_work" [expr, count, nc 0, nc streamTermDepth, nc 0] ])
    (ncall "tlean_k_e_many" [expr, root, nc 0, nc streamTermDepth, count])
  let active := nseq
    [ nbind "w0" (ngetExprWord 0 expr)
    , nbind "sc" (nshr w0 (nc E_SCOPE_SHIFT))
    , nbranch (nis sc 1) expr
        (nseq
          [ nbind "tg" (nand w0 (nc E_TAG_MASK))
          , nbranch (nnot tg) bvarCase
              (nbranch (nor (nis count 1) (nis sc 2))
                (ncall "tlean_k_e_inst" [expr, nget OFF_E_B root, nc 0, nc streamTermDepth])
                copyAndMany) ]) ]
  nfunction "tlean_k_discharge_app" ["expr", "root", "count"]
    (nbranch (nand (nlt (nc 0) count) (nlt (nminus expr 1) (nc (E_CAP - 1))))
      active expr)

private def kDischarge (expr root count : NX) : NX :=
  nlet1 expr (fun e =>
    nlet1 count (fun cnt =>
      nbranch cnt
        (nbranch (nlt (nminus e 1) (nc (E_CAP - 1)))
          (nlet1 (ngetExprWord 0 e) (fun w0 =>
            nbranch (nis (nshr w0 (nc E_SCOPE_SHIFT)) 1) e
              (ncall "tlean_k_discharge_app" [e, root, cnt])))
          e)
        e))

/-- Field uniqueness is checked in declaration order, introducing each
    local only after its domain has been checked. -/
private def kUniqueFields : MLIRFunc :=
  let ty := nv "ty"
  let n := nv "n"
  let fuel := nv "fuel"
  let d := nv "d"
  let sort := nv "sort"
  let less := nminus fuel 1
  let proofDomain := nseq
    [ nbind "sort" (ncall "tlean_k_whnf" [ncall "tlean_k_infer_type_fast" [d,less],less])
    , nbranch (nand (nlt (nc 0) sort) (nis (nget OFF_E_TAG sort) 1))
        (ncall "tlean_k_u_is_zero" [nget OFF_E_A sort,nc 128]) (nc 0) ]
  let next := nseq
    [ nbind "saved" (nread K_CTX_LEN)
    , nbind "ok" (nbranch (ncall "tlean_k_open_binder" [d])
        (ncall "tlean_k_unique_fields" [nget OFF_E_B ty,nminus n 1,fuel]) (nc 0))
    , nset K_CTX_LEN (nv "saved"),nv "ok" ]
  let field := nseq
    [ nbind "d" (nget OFF_E_A ty)
    , nbind "unique" (nbranch proofDomain (nc 1) (ncall "tlean_k_empty_structure" [d,less]))
    , nbranch (nv "unique") (nbranch (nis n 1) (nc 1) next) (nc 0) ]
  nfunction "tlean_k_unique_fields" ["ty","n","fuel"]
    (nbranch n (nbranch (nand (nlt (nc 1) fuel) (nis (nget OFF_E_TAG ty) 5)) field (nc 0)) (nc 1))

/-- A recursor and an inductive cannot share a declaration ID. Only
    a closed non-polymorphic family can cache a positive result here. -/
private def kUniqueFamily : MLIRFunc :=
  let owner := nv "owner"
  let ctor := nv "ctor"
  let argc := nv "argc"
  let closed := nv "closed"
  let known := nget OFF_C_REC_RULES owner
  let inspect := nseq
    [ nbind "raw" (nget OFF_C_TY ctor)
    , nbind "body" (gTail (nv "raw") argc)
    , nbind "type" (ncall "tlean_k_e_subst_u"
        [nv "body",nget OFF_C_UPARAMS ctor,nget OFF_E_B (nv "head"),nc streamTermDepth])
    , nbind "fields" (kDischarge (nv "type") (nv "root") argc)
    , nbind "ok" (ncall "tlean_k_unique_fields"
        [nv "fields",nget ndCtorFields ctor,nv "fuel"])
    , nbranch (nall [closed,nv "ok",nnot (nread K_ERR)])
        (nput OFF_C_REC_RULES owner (nc 1)) (nc 0)
    , nv "ok" ]
  nfunction "tlean_k_unique_family" ["owner","ctor","argc","head","root","fuel"]
    (nseq [nbind "closed" (nand (nnot argc) (nnot (nget OFF_C_NPARAMS owner))),
      nbranch (nand closed (nis known 1)) (nc 1) inspect])

/-- Recover the proposition of a checked operand. A missing type,
failed recovery or nonzero universe cannot supply proof evidence. -/
private def kPropositionOf : MLIRFunc :=
  let ty := nv "ty"
  let fuel := nv "fuel"
  let sort := nv "sort"
  let level := nbranch (ncall "tlean_k_u_is_zero" [nget OFF_E_A sort,nc 32]) ty (nc 0)
  let inspect := nseq
    [ nbind "sort" (ncall "tlean_k_whnf" [nv "raw",nc 64])
    , nbranch (nand (gChecked sort) (nis (nget OFF_E_TAG sort) 1)) level (nc 0) ]
  let classify := nseq
    [ nbind "raw" (ncall "tlean_k_infer_type_fast" [ty,fuel])
    , nbranch (gChecked (nv "raw")) inspect (nc 0) ]
  nfunction "tlean_k_proposition_of" ["operand","fuel"]
    (nseq [nbind "ty" (ncall "tlean_k_infer_type_fast" [nv "operand",fuel]),
      nbranch (gChecked ty) classify (nc 0)])

/-- Try the ordinary proof rule even if one of the heads is opaque.
A failed trial always returns to the usual search. -/
private def kProofPair : MLIRFunc :=
  let fuel := nv "fuel"
  let left := nv "left"
  let right := nv "right"
  let compare := nseq
    [ nbind "same" (ncall "tlean_k_is_def_eq" [left,right,fuel])
    , nand (nv "same") (nnot (nread K_ERR)) ]
  let other := nseq
    [ nbind "right" (ncall "tlean_k_proposition_of" [nv "y",fuel])
    , nbranch (gChecked right) compare (nc 0) ]
  nfunction "tlean_k_proof_pair" ["x","y","fuel"]
    (nseq [nbind "left" (ncall "tlean_k_proposition_of" [nv "x",fuel]),
      nbranch (gChecked left) other (nc 0)])

/-- Before comparing constructor fields, try proof irrelevance when
    both heads name the same constructor of a proposition. A miss
    still tries offset arithmetic and then ordinary conversion. -/
private def kApplicationTrial : MLIRFunc :=
  let id := nv "ctor"
  let owner := nv "owner"
  let x := nv "x"
  let y := nv "y"
  let inspect := nseq
    [ nbind "owner" (nget OFF_CTOR_OWNER id)
    , nbranch (nrange owner 1 C_CAP) (nis (nget OFF_C_ISPROP owner) 1) (nc 0) ]
  let carries := fun (term : NX) (other : NX) =>
    let middle := nget OFF_E_A term
    let inner := nget OFF_E_A middle
    let app := fun (e : NX) => nis (nget OFF_E_TAG e) 3
    nbranch (app term)
      (nbranch (app middle)
        (nbranch (app inner) (neqv (nget OFF_E_B inner) other) (nc 0)) (nc 0)) (nc 0)
  let transport := nbranch (nis (nget OFF_C_DEF id) 2)
    (nbranch (carries x y) (nc 1) (carries y x)) (nc 0)
  let candidate := nbranch (neqv id (nv "other"))
    (nbranch (nis (nget OFF_C_DEF id) 4) inspect transport) (nc 0)
  let proof := nbranch candidate (ncall "tlean_k_proof_pair" [x,y,nv "fuel"]) (nc 0)
  nfunction "tlean_k_application_trial" ["ctor","other","x","y","fuel"]
    (nbranch proof (nc 1) (ncall "tlean_k_offset_pair" [x,y]))

/-- A K reduction needs the full type of the instantiated constructor
    to agree with the major's type, including every index. -/
private def kProofMajor : MLIRFunc :=
  let owner := nv "owner"
  let ctor := nv "ctor"
  let major := nv "major"
  let np := nv "np"
  let fuel := nv "fuel"
  let params := nloop "params" ["more","i","out","rest"]
    [np,nc 0,kNode 2 ctor (nget OFF_E_B (nv "head")),nv "args"]
    [ nlt (ninc (nv "i")) np,ninc (nv "i"),
      kApp (nv "out") (nget OFF_P_VAL (nv "rest")),nget OFF_P_NEXT (nv "rest") ] 2
  let missing := nseq [kMarkMissingType,major]
  let compare := nseq
    [ nbind "proof" params
    , nbind "target" (ncall "tlean_k_infer_type" [nv "proof",fuel])
    , nbranch (nv "target")
        (nlet1 (nread K_DEQ_EXHAUST) (fun dex0 =>
          nbranch (nand (nnot (nread K_ERR))
            (ncall "tlean_k_is_def_eq" [nv "type",nv "target",fuel])) (nv "proof")
            (nbranch (nlt dex0 (nread K_DEQ_EXHAUST)) missing major)))
        missing ]
  let evidence := nseq
    [ nbind "result" (ncall "tlean_k_whnf" [nv "type",fuel])
    , nbind "head" (ncall "tlean_k_head_node" [nv "result"])
    , nbranch (nall [gChecked (nv "type"),nis (nget OFF_E_TAG (nv "head")) 2,
        neqv (nget OFF_E_A (nv "head")) owner]) compare major ]
  let inspect := nseq
    [ nbind "type" (ncall "tlean_k_infer_type_fast" [major,fuel])
    , nbranch (nv "type") evidence missing ]
  nfunction "tlean_k_proof_major" ["ctor","np","args","major","fuel"]
    (nseq [nbind "owner" (nget OFF_CTOR_OWNER ctor),
      nbranch (nall [nis (nget OFF_C_DEF ctor) 4,
        nis (nget OFF_C_ISPROP owner) 1,nnot (nget ndCtorFields ctor),
        nnot (neqv (gGetHead major) ctor)])
        (nbranch (nlt (nc 1) fuel) inspect missing) major])

/-- Enter only the missing arguments, then require an actual iota
    reduction or the constructor projection comparisons. -/
private def kUnderEta : MLIRFunc :=
  let x := nv "x"
  let y := nv "y"
  let remaining := nv "remaining"
  let recursor := nv "recursor"
  let fuel := nv "fuel"
  let f := nminus fuel 1
  let recCheck := nseq
    [ nbind "red" (ncall "tlean_k_reduce_rec" [x,f])
    , nbranch (nand (nlt (nc 0) (nv "red")) (nnot (neqv x (nv "red"))))
        (ncall "tlean_k_is_def_eq" [nv "red",y,f]) (nc 0) ]
  let done := nbranch recursor recCheck (ncall "tlean_k_try_struct_eta" [x,y,f])
  let app := fun (e : NX) => kApp (gLift e (nc 1)) (kBvar 0)
  let enter := nseq
    [ nbind "saved" (nread K_CTX_LEN)
    , nbind "binder" (ncall "tlean_k_whnf" [nv "ty",f])
    , nbind "ok" (nbranch (nis (nget OFF_E_TAG (nv "binder")) 5)
        (nbranch (ncall "tlean_k_open_binder" [nget OFF_E_A (nv "binder")])
          (ncall "tlean_k_under_eta" [app x,app y,nget OFF_E_B (nv "binder"),
            nminus remaining 1,recursor,f]) (nc 0)) (nc 0))
    , nset K_CTX_LEN (nv "saved"),nv "ok" ]
  nfunction "tlean_k_under_eta" ["x","y","ty","remaining","recursor","fuel"]
    (nbranch (nlt (nc 1) fuel) (nbranch remaining enter done) (nc 0))

private def kEtaCandidate : MLIRFunc :=
  let x := nv "x"
  let y := nv "y"
  let fuel := nv "fuel"
  let id := nv "id"
  let owner := nv "owner"
  let e := nv "e"
  let count := nv "count"
  let total := nv "total"
  let recursor := nv "recursor"
  let next := nget OFF_E_A e
  let head := nloop "args" ["more","e","size"] [nis (nget OFF_E_TAG x) 3,x,nc 0]
    [nis (nget OFF_E_TAG next) 3,next,ninc (nv "size")] 1
  let ctorCount := nseq
    [ nbind "owner" (nget OFF_CTOR_OWNER id)
    , nbind "yh" (nloop "yargs" ["ymore","ye"] [nis (nget OFF_E_TAG y) 3, y]
        [nis (nget OFF_E_TAG (nget OFF_E_A (nv "ye"))) 3, nget OFF_E_A (nv "ye")] 1)
    , nbind "sameCtor" (nand (nis (nget OFF_E_TAG (nv "yh")) 2) (neqv (nget OFF_E_A (nv "yh")) id))
    , nbranch (nall [neqv (nget OFF_C_CTORS owner) id, nnot (nget OFF_C_ISPROP owner), nnot (nv "sameCtor")])
        (nadd (nget OFF_C_IND_NP owner) (nget ndCtorFields id)) (nc 0) ]
  let recCount := nbranch (nget OFF_C_CTORS id)
    (ninc (nadd (nadd (nget OFF_C_REC_NP id) (nget OFF_C_REC_NIDX id))
      (nadd (nget OFF_C_REC_NMOT id) (nget OFF_C_REC_NMIN id)))) (nc 0)
  let tryEta := nseq
    [ nbind "lhs" (ncall "tlean_k_infer_type_fast" [x,fuel])
    , nbind "rhs" (ncall "tlean_k_infer_type_fast" [y,fuel])
    , nbranch (nall [gChecked (nv "lhs"),gChecked (nv "rhs"),
        ncall "tlean_k_is_def_eq" [nv "lhs",nv "rhs",nminus fuel 1]])
        (ncall "tlean_k_under_eta" [x,y,nv "lhs",nsub total count,recursor,nminus fuel 1]) (nc 0) ]
  let inspect := nseq
    [ nbind "kind" (nget OFF_C_DEF id)
    , nbind "recursor" (nis (nv "kind") 5)
    , nbind "total" (nbranch recursor recCount
        (nbranch (nis (nv "kind") 4) ctorCount (nc 0)))
    , nbranch (nlt count total) tryEta (nc 0) ]
  nfunction "tlean_k_eta_candidate" ["x","y","fuel"]
    (nseq [nbind "head" head,nbind "count" (loopValue "args" 2),
      nbind "id" (nget OFF_E_A (nv "head")),
      nbranch (nand (nis (nget OFF_E_TAG (nv "head")) 2) (nrange id 1 C_CAP)) inspect (nc 0)])

private def kMissingEta : MLIRFunc :=
  let x := nv "x"
  let y := nv "y"
  let f := nminus (nv "fuel") 1
  nfunction "tlean_k_missing_eta" ["x","y","fuel"]
    (nbranch (nand (nread ndModern) (nlt (nc 2) (nv "fuel")))
      (nbranch (ncall "tlean_k_eta_candidate" [x,y,f]) (nc 1)
        (ncall "tlean_k_eta_candidate" [y,x,f])) (nc 0))

private def kMatchInst256 (actual dom dBase cnt : NX) : NX :=
  ncall "tlean_k_match_inst" [actual, dom, dBase, cnt]

/-- Zero-recursion iterative `App`-spine structural matcher at depth 0:
    verifies `actual == instantiate(dom, OFF_WORK_D[dBase .. dBase + cnt))`
    when both roots are `App` (`tag = 3`), checking each argument inline for
    closed terms and bare `BVar`s and delegating nested compound arguments to
    `tlean_k_match_inst`. Returns `1` on exact structural match, `0` otherwise. -/
private def kMatchInstApp : MLIRFunc :=
  let ca := nv "ca"
  let cd := nv "cd"
  let dBase := nv "dBase"
  let cnt := nv "cnt"
  let steps := nv "steps"
  let checkArg :=
    nlet1 (nget OFF_E_B ca) (fun aa =>
      nlet1 (nget OFF_E_B cd) (fun da =>
        nbranch (nand (nlt (nminus aa 1) (nc (E_CAP - 1))) (nlt (nminus da 1) (nc (E_CAP - 1))))
          (nlet1 (ngetExprWord 0 da) (fun daw0 =>
            nbranch (nis (nshr daw0 (nc E_SCOPE_SHIFT)) 1)
              (nbranch (neqv aa da) (nc 1)
                (nbranch (neqv (nget OFF_E_TAG aa) (nand daw0 (nc E_TAG_MASK)))
                  (kMatchInst256 aa da dBase (nc 0)) (nc 0)))
              (nbranch (nnot (nand daw0 (nc E_TAG_MASK)))
                (nlet1 (nget OFF_E_A da) (fun didx =>
                  nbranch (nlt didx cnt)
                    (nlet1 (nadd dBase didx) (fun slot =>
                      nbranch (nlt slot (nc WORK_CAP))
                        (nlet1 (kLoadWorkD slot) (fun sarg =>
                          nbranch (neqv aa sarg) (nc 1)
                            (nbranch (nlt (nminus sarg 1) (nc (E_CAP - 1)))
                              (kMatchInst256 aa sarg dBase (nc 0)) (nc 0))))
                        (nc 0)))
                    (nand (nnot (nget OFF_E_TAG aa))
                      (neqv (nget OFF_E_A aa) (nsub didx cnt)))))
                (nbranch (neqv (nget OFF_E_TAG aa) (nand daw0 (nc E_TAG_MASK)))
                  (kMatchInst256 aa da dBase cnt) (nc 0)))))
          (nc 0)))
  let checkHead := fun (nf : NX) (df : NX) (dfw0 : NX) (dftg : NX) =>
    nbranch (nis dftg 2)
      (nall [nis (nget OFF_E_TAG nf) 2,
          neqv (nget OFF_E_A nf) (nget OFF_E_A df),
          neqv (nget OFF_E_B nf) (nget OFF_E_B df)])
      (nbranch (nnot dftg)
        (nlet1 (nget OFF_E_A df) (fun hidx =>
          nbranch (nlt hidx cnt)
            (nlet1 (nadd dBase hidx) (fun hslot =>
              nbranch (nlt hslot (nc WORK_CAP))
                (nlet1 (kLoadWorkD hslot) (fun harg =>
                  nbranch (neqv nf harg) (nc 1)
                    (nbranch (nlt (nminus harg 1) (nc (E_CAP - 1)))
                      (kMatchInst256 nf harg dBase (nc 0)) (nc 0))))
                (nc 0)))
            (nand (nnot (nget OFF_E_TAG nf))
              (neqv (nget OFF_E_A nf) (nsub hidx cnt)))))
        (nbranch (nand (neqv nf df) (nis (nshr dfw0 (nc E_SCOPE_SHIFT)) 1)) (nc 1)
          (kMatchInst256 nf df dBase cnt)))
  let step := nseq
    [ nbind "argOk" checkArg
    , nbind "nf" (nbranch (nv "argOk") (nget OFF_E_A ca) (nc 0))
    , nbind "df" (nbranch (nv "argOk") (nget OFF_E_A cd) (nc 0))
    , nbind "fnValid" (nall [nv "argOk", nlt (nminus (nv "nf") 1) (nc (E_CAP - 1)),
        nlt (nminus (nv "df") 1) (nc (E_CAP - 1))])
    , nbind "dfw0" (nbranch (nv "fnValid") (ngetExprWord 0 (nv "df")) (nc 0))
    , nbind "dftg" (nand (nv "dfw0") (nc E_TAG_MASK))
    , nbind "bothApp" (nall [nv "fnValid", nis (nv "dftg") 3, nis (nget OFF_E_TAG (nv "nf")) 3])
    , nbind "sameClosed" (nall [nv "bothApp", neqv (nv "nf") (nv "df"),
        nis (nshr (nv "dfw0") (nc E_SCOPE_SHIFT)) 1])
    , nbind "cont" (nall [nv "bothApp", nnot (nv "sameClosed"), nlt steps (nc 63)])
    , nbind "resOk"
        (nbranch (nv "cont") (nc 1)
          (nbranch (nv "sameClosed") (nc 1)
            (nbranch (nand (nv "fnValid") (nnot (nis (nv "dftg") 3)))
              (checkHead (nv "nf") (nv "df") (nv "dfw0") (nv "dftg"))
              (nc 0))))
    , nv "cont" ]
  nfunction "tlean_k_match_inst_app" ["actual", "dom", "dBase", "cnt"]
    (nloop "mapp" ["go", "ca", "cd", "ok", "steps"]
      [nc 1, nv "actual", nv "dom", nc 1, nc 0]
      [step, nv "nf", nv "df", nv "resOk", ninc steps] 3)

/-- Inline single-level universe substitution for `Level.param` (1st/2nd/3rd param)
    and level-param-free levels, falling back to `tlean_k_u_subst`. -/
private def kSubstLevelFast (u upList hdLv : NX) : NX :=
  nlet1 u (fun uv =>
    nlet1 (nlt uv (nc U_CAP)) (fun uIn =>
      nbranch (nand uIn (nnot (nand (nget OFF_U_DEF uv) (nc 2))))
        uv
        (nbranch (nall [uIn, nis (nget OFF_U_TAG uv) 4,
            nlt (nc 0) upList, nlt (nc 0) hdLv,
            nlt upList (nc P_CAP), nlt hdLv (nc P_CAP)])
          (nlet1 (nget OFF_U_A uv) (fun pnm =>
            nbranch (neqv (nget OFF_P_VAL upList) pnm)
              (nget OFF_P_VAL hdLv)
              (nlet1 (nget OFF_P_NEXT upList) (fun up1 =>
                nlet1 (nget OFF_P_NEXT hdLv) (fun lv1 =>
                  nbranch (nall [nlt (nc 0) up1, nlt (nc 0) lv1,
                      nlt up1 (nc P_CAP), nlt lv1 (nc P_CAP)])
                    (nbranch (neqv (nget OFF_P_VAL up1) pnm)
                      (nget OFF_P_VAL lv1)
                      (nlet1 (nget OFF_P_NEXT up1) (fun up2 =>
                        nlet1 (nget OFF_P_NEXT lv1) (fun lv2 =>
                          nbranch (nall [nlt (nc 0) up2, nlt (nc 0) lv2,
                              nlt up2 (nc P_CAP), nlt lv2 (nc P_CAP),
                              neqv (nget OFF_P_VAL up2) pnm])
                            (nget OFF_P_VAL lv2)
                            (ncall "tlean_k_u_subst" [uv, upList, hdLv, nc 32])))))
                    (ncall "tlean_k_u_subst" [uv, upList, hdLv, nc 32]))))))
          (ncall "tlean_k_u_subst" [uv, upList, hdLv, nc 32]))))

/-- Exact zero-norm level match `au == subst(du, upList, hdLv)` (strips 1 matching `succ`
    and resolves 1st/2nd/3rd `Level.param` inline). Never calls `tlean_k_u_eq`/`tlean_k_u_norm`
    so mismatches bail in O(1). -/
private def kMatchLevelUExact (au du upList hdLv : NX) : NX :=
  nlet1 au (fun av0 =>
    nlet1 du (fun dv0 =>
      nlet1 (nall [nlt av0 (nc U_CAP), nlt dv0 (nc U_CAP),
          nis (nget OFF_U_TAG av0) 1, nis (nget OFF_U_TAG dv0) 1]) (fun bothSucc =>
        nlet1 (nbranch bothSucc (nget OFF_U_A av0) av0) (fun av =>
          nlet1 (nbranch bothSucc (nget OFF_U_A dv0) dv0) (fun dv =>
            nlet1 (kSubstLevelFast dv upList hdLv) (fun sv =>
              nand (nnot (nread K_ERR)) (neqv av sv)))))))

/-- Verify two universe level pool lists `al` and `dl` have equal length and
    match elementwise under `u_subst(dl[i], upList, hdLv) == al[i]`. -/
private def kMatchInstULevels : MLIRFunc :=
  let al := nv "al"
  let dl := nv "dl"
  let upList := nv "upList"
  let hdLv := nv "hdLv"
  let ca := nv "ca"
  let cd := nv "cd"
  let step := nseq
    [ nbind "inB" (nand (nlt ca (nc P_CAP)) (nlt cd (nc P_CAP)))
    , nbind "elOk" (nbranch (nv "inB")
        (kMatchLevelUExact (nget OFF_P_VAL ca) (nget OFF_P_VAL cd) upList hdLv)
        (nc 0))
    , nbind "na" (nbranch (nv "elOk") (nget OFF_P_NEXT ca) (nc 0))
    , nbind "nd" (nbranch (nv "elOk") (nget OFF_P_NEXT cd) (nc 0))
    , nbind "bothMore" (nall [nv "elOk", nlt (nc 0) (nv "na"), nlt (nc 0) (nv "nd")])
    , nbind "endOk" (nall [nv "elOk", nnot (nv "na"), nnot (nv "nd"), nnot (nread K_ERR)])
    , nbind "resOk" (nor (nv "bothMore") (nv "endOk"))
    , nv "bothMore" ]
  nfunction "tlean_k_match_inst_u_levels" ["al", "dl", "upList", "hdLv"]
    (nbranch (nand (nnot al) (nnot dl)) (nc 1)
      (nbranch (nand (nlt (nc 0) al) (nlt (nc 0) dl))
        (nloop "mlvl" ["go", "ca", "cd", "ok"] [nc 1, al, dl, nc 1]
          [step, nv "na", nv "nd", nv "resOk"] 3)
        (nc 0)))

/-- Inline 1-level `Const` universe list matcher (avoids calling `tlean_k_match_inst_u_levels`
    on 1-param constants like `Eq.{u}`, `LE.{u}`, `Ring.{u}`, `Set.{u}`). -/
private def kMatchConstULevelsFast (aLv dLv upList hdLv : NX) : NX :=
  nlet1 aLv (fun al =>
    nlet1 dLv (fun dl =>
      nbranch (nand (nnot al) (nnot dl)) (nc 1)
        (nbranch (nall [nlt (nc 0) al, nlt (nc 0) dl, nlt al (nc P_CAP), nlt dl (nc P_CAP),
            nnot (nget OFF_P_NEXT al), nnot (nget OFF_P_NEXT dl)])
          (kMatchLevelUExact (nget OFF_P_VAL al) (nget OFF_P_VAL dl) upList hdLv)
          (ncall "tlean_k_match_inst_u_levels" [al, dl, upList, hdLv]))))

/-- Zero-allocation structural + universe matcher: verifies
    `actual ==_struct inst_at(depth, subst_u(dom, upList, hdLv), OFF_WORK_D[dBase .. dBase + cnt))`
    within linear node budget `budget`. Delegates any level-param-free subtree
    immediately to `tlean_k_match_inst_rec`. Returns remaining budget `> 0` on match, `0` on miss. -/
private def kHasUParam (w0 : NX) : NX :=
  nlt (nc 0) (nand w0 (nc E_HAS_UPARAM_FLAG))

private def kMatchInstURec : MLIRFunc :=
  let actual := nv "actual"
  let dom := nv "dom"
  let dBase := nv "dBase"
  let cnt := nv "cnt"
  let upList := nv "upList"
  let hdLv := nv "hdLv"
  let depth := nv "depth"
  let budget := nv "budget"
  let dw0 := nv "dw0"
  let dtg := nv "dtg"
  let b1 := nv "b1"
  let dep1 := nv "dep1"
  let body := nseq
    [ nbind "dw0" (ngetExprWord 0 dom)
    , nbind "hasLp" (nand (nlt (nc 0) upList) (kHasUParam dw0))
    , nbranch (nnot (nv "hasLp"))
        (ncall "tlean_k_match_inst_rec" [actual, dom, dBase, cnt, depth, budget])
        (nseq
          [ nbind "dtg" (nand dw0 (nc E_TAG_MASK))
          , nbind "atg" (nget OFF_E_TAG actual)
          , nbranch (neqv (nv "atg") dtg)
              (nseq
                [ nbind "b1" (nminus budget 1)
                , nbind "dep1" (ninc depth)
                , nbranch (nis dtg 3)
                    (nlet1 (ncall "tlean_k_match_inst_u_rec"
                        [nget OFF_E_A actual, nget OFF_E_A dom, dBase, cnt, upList, hdLv, depth, b1])
                      (fun mfn =>
                        nbranch (nlt (nc 0) mfn)
                          (ncall "tlean_k_match_inst_u_rec"
                            [nget OFF_E_B actual, nget OFF_E_B dom, dBase, cnt, upList, hdLv, depth, mfn])
                          (nc 0)))
                    (nbranch (nis dtg 2)
                      (nbranch (neqv (nget OFF_E_A actual) (nget OFF_E_A dom))
                        (nbranch (kMatchConstULevelsFast
                            (nget OFF_E_B actual) (nget OFF_E_B dom) upList hdLv)
                          budget (nc 0))
                        (nc 0))
                      (nbranch (nis dtg 1)
                        (nbranch (kMatchLevelUExact (nget OFF_E_A actual) (nget OFF_E_A dom) upList hdLv)
                          budget (nc 0))
                        (nbranch (nor (nis dtg 4) (nis dtg 5))
                          (nlet1 (ncall "tlean_k_match_inst_u_rec"
                              [nget OFF_E_A actual, nget OFF_E_A dom, dBase, cnt, upList, hdLv, depth, b1])
                            (fun mdom =>
                              nbranch (nlt (nc 0) mdom)
                                (ncall "tlean_k_match_inst_u_rec"
                                  [nget OFF_E_B actual, nget OFF_E_B dom, dBase, cnt, upList, hdLv, dep1, mdom])
                                (nc 0)))
                          (nbranch (nis dtg 9)
                            (nbranch (nand (neqv (nget OFF_E_A actual) (nget OFF_E_A dom))
                                (neqv (nget OFF_E_B actual) (nget OFF_E_B dom)))
                              (ncall "tlean_k_match_inst_u_rec"
                                [nget OFF_E_C actual, nget OFF_E_C dom, dBase, cnt, upList, hdLv, depth, b1])
                              (nc 0))
                            (nbranch (nis dtg 6)
                              (nlet1 (ncall "tlean_k_match_inst_u_rec"
                                  [nget OFF_E_A actual, nget OFF_E_A dom, dBase, cnt, upList, hdLv, depth, b1])
                                (fun mty =>
                                  nbranch (nlt (nc 0) mty)
                                    (nlet1 (ncall "tlean_k_match_inst_u_rec"
                                        [nget OFF_E_B actual, nget OFF_E_B dom, dBase, cnt, upList, hdLv, depth, mty])
                                      (fun mval =>
                                        nbranch (nlt (nc 0) mval)
                                          (ncall "tlean_k_match_inst_u_rec"
                                            [nget OFF_E_C actual, nget OFF_E_C dom, dBase, cnt, upList, hdLv, dep1, mval])
                                          (nc 0)))
                                    (nc 0)))
                              (nc 0)))))) ])
              (nc 0) ]) ]
  nfunction "tlean_k_match_inst_u_rec" ["actual", "dom", "dBase", "cnt", "upList", "hdLv", "depth", "budget"]
    (nbranch (nall [nlt (nminus actual 1) (nc (E_CAP - 1)),
        nlt (nminus dom 1) (nc (E_CAP - 1)), nlt (nc 0) budget])
      body (nc 0))

private def kMatchInstU : MLIRFunc :=
  nfunction "tlean_k_match_inst_u" ["actual", "dom", "dBase", "cnt", "upList", "hdLv"]
    (nlt (nc 0) (ncall "tlean_k_match_inst_u_rec"
      [nv "actual", nv "dom", nv "dBase", nv "cnt", nv "upList", nv "hdLv", nc 0, nc 256]))

/-- Zero-recursion iterative `App`-spine matcher under universe substitution `(upList, hdLv)`.
    Matches each spine argument inline for closed/BVar/Sort terms and matches the
    head `Const`'s universe list via `tlean_k_match_inst_u_levels` without allocating Exprs. -/
private def kMatchInstUApp : MLIRFunc :=
  let ca := nv "ca"
  let cd := nv "cd"
  let dBase := nv "dBase"
  let cnt := nv "cnt"
  let upList := nv "upList"
  let hdLv := nv "hdLv"
  let steps := nv "steps"
  let checkArg :=
    nlet1 (nget OFF_E_B ca) (fun aa =>
      nlet1 (nget OFF_E_B cd) (fun da =>
        nbranch (nand (nlt (nminus aa 1) (nc (E_CAP - 1))) (nlt (nminus da 1) (nc (E_CAP - 1))))
          (nlet1 (ngetExprWord 0 da) (fun daw0 =>
            nbranch (nnot (nand daw0 (nc E_HAS_UPARAM_FLAG)))
              (nbranch (nis (nshr daw0 (nc E_SCOPE_SHIFT)) 1)
                (nbranch (neqv aa da) (nc 1)
                  (nbranch (neqv (nget OFF_E_TAG aa) (nand daw0 (nc E_TAG_MASK)))
                    (kMatchInst256 aa da dBase (nc 0)) (nc 0)))
                (nbranch (nnot (nand daw0 (nc E_TAG_MASK)))
                  (nlet1 (nget OFF_E_A da) (fun didx =>
                    nbranch (nlt didx cnt)
                      (nlet1 (nadd dBase didx) (fun slot =>
                        nbranch (nlt slot (nc WORK_CAP))
                          (nlet1 (kLoadWorkD slot) (fun sarg =>
                            nbranch (neqv aa sarg) (nc 1)
                              (nbranch (nlt (nminus sarg 1) (nc (E_CAP - 1)))
                                (kMatchInst256 aa sarg dBase (nc 0)) (nc 0))))
                          (nc 0)))
                      (nand (nnot (nget OFF_E_TAG aa))
                        (neqv (nget OFF_E_A aa) (nsub didx cnt)))))
                  (nbranch (neqv (nget OFF_E_TAG aa) (nand daw0 (nc E_TAG_MASK)))
                    (kMatchInst256 aa da dBase cnt) (nc 0))))
              (nlet1 (nand daw0 (nc E_TAG_MASK)) (fun datg =>
                nbranch (neqv (nget OFF_E_TAG aa) datg)
                  (nbranch (nis datg 1)
                    (kMatchLevelUExact (nget OFF_E_A aa) (nget OFF_E_A da) upList hdLv)
                    (nbranch (nis datg 2)
                      (nbranch (neqv (nget OFF_E_A aa) (nget OFF_E_A da))
                        (kMatchConstULevelsFast (nget OFF_E_B aa) (nget OFF_E_B da) upList hdLv)
                        (nc 0))
                      (ncall "tlean_k_match_inst_u" [aa, da, dBase, cnt, upList, hdLv])))
                  (nc 0)))))
          (nc 0)))
  let checkHead := fun (nf : NX) (df : NX) (dfw0 : NX) (dftg : NX) =>
    nbranch (nis dftg 2)
      (nbranch (nand (nis (nget OFF_E_TAG nf) 2) (neqv (nget OFF_E_A nf) (nget OFF_E_A df)))
        (nbranch (nand dfw0 (nc E_HAS_UPARAM_FLAG))
          (kMatchConstULevelsFast (nget OFF_E_B nf) (nget OFF_E_B df) upList hdLv)
          (neqv (nget OFF_E_B nf) (nget OFF_E_B df)))
        (nc 0))
      (nbranch (nnot dftg)
        (nlet1 (nget OFF_E_A df) (fun hidx =>
          nbranch (nlt hidx cnt)
            (nlet1 (nadd dBase hidx) (fun hslot =>
              nbranch (nlt hslot (nc WORK_CAP))
                (nlet1 (kLoadWorkD hslot) (fun harg =>
                  nbranch (neqv nf harg) (nc 1)
                    (nbranch (nlt (nminus harg 1) (nc (E_CAP - 1)))
                      (kMatchInst256 nf harg dBase (nc 0)) (nc 0))))
                (nc 0)))
            (nand (nnot (nget OFF_E_TAG nf))
              (neqv (nget OFF_E_A nf) (nsub hidx cnt)))))
        (nbranch (nall [neqv nf df, nis (nshr dfw0 (nc E_SCOPE_SHIFT)) 1,
            nnot (nand dfw0 (nc E_HAS_UPARAM_FLAG))]) (nc 1)
          (ncall "tlean_k_match_inst_u" [nf, df, dBase, cnt, upList, hdLv])))
  let step := nseq
    [ nbind "argOk" checkArg
    , nbind "nf" (nbranch (nv "argOk") (nget OFF_E_A ca) (nc 0))
    , nbind "df" (nbranch (nv "argOk") (nget OFF_E_A cd) (nc 0))
    , nbind "fnValid" (nall [nv "argOk", nlt (nminus (nv "nf") 1) (nc (E_CAP - 1)),
        nlt (nminus (nv "df") 1) (nc (E_CAP - 1))])
    , nbind "dfw0" (nbranch (nv "fnValid") (ngetExprWord 0 (nv "df")) (nc 0))
    , nbind "dftg" (nand (nv "dfw0") (nc E_TAG_MASK))
    , nbind "bothApp" (nall [nv "fnValid", nis (nv "dftg") 3, nis (nget OFF_E_TAG (nv "nf")) 3])
    , nbind "sameClosed" (nall [nv "bothApp", neqv (nv "nf") (nv "df"),
        nis (nshr (nv "dfw0") (nc E_SCOPE_SHIFT)) 1,
        nnot (nand (nv "dfw0") (nc E_HAS_UPARAM_FLAG))])
    , nbind "cont" (nall [nv "bothApp", nnot (nv "sameClosed"), nlt steps (nc 63)])
    , nbind "resOk"
        (nbranch (nv "cont") (nc 1)
          (nbranch (nv "sameClosed") (nc 1)
            (nbranch (nand (nv "fnValid") (nnot (nis (nv "dftg") 3)))
              (checkHead (nv "nf") (nv "df") (nv "dfw0") (nv "dftg"))
              (nc 0))))
    , nv "cont" ]
  nfunction "tlean_k_match_inst_u_app" ["actual", "dom", "dBase", "cnt", "upList", "hdLv"]
    (nloop "mappu" ["go", "ca", "cd", "ok", "steps"]
      [nc 1, nv "actual", nv "dom", nc 1, nc 0]
      [step, nv "nf", nv "df", nv "resOk", ninc steps] 3)

/-- Fused single-pass `inst(subst_u(expr, upList, hdLv), OFF_WORK_D[dBase .. dBase + count))`
    for 1..4-arg polymorphic `App` codomains (e.g. `Eq.{u} α (f a) (f b)`, `LE.le.{u} α inst a b`,
    `HEq.{u} α a β b`, `Prod.{u,v} α β`, `Subtype.{u} α p`). Substitutes ONLY the `Const` head's
    universe levels (reusing `hdLv` directly on 1-param identity!) and rebuilds the 1..4 `App`s
    bottom-up with zero garbage intermediate `App` nodes and zero `e_subst_u`/`e_many_work` calls.
    Returns `0` (with zero wasted allocations) on miss so caller falls back cleanly. -/
private def kDischargeFusedAppFn : MLIRFunc :=
  let expr := nv "expr"
  let dBase := nv "dBase"
  let count := nv "count"
  let upList := nv "upList"
  let hdLv := nv "hdLv"
  let leafNoUOk := fun (x : NX) =>
    nlet1 x (fun (xv : NX) =>
      nbranch (nlt (nminus xv 1) (nc (E_CAP - 1)))
        (nlet1 (ngetExprWord 0 xv) (fun (xw0 : NX) =>
          nbranch (nand xw0 (nc E_HAS_UPARAM_FLAG)) (nc 0)
            (nbranch (nis (nshr xw0 (nc E_SCOPE_SHIFT)) 1) (nc 1)
              (nbranch (nnot (nand xw0 (nc E_TAG_MASK)))
                (nlet1 (nget OFF_E_A xv) (fun (xidx : NX) =>
                  nand (nlt xidx count) (nlt (nadd dBase xidx) (nc WORK_CAP))))
                (nc 0)))))
        (nc 0))
  let leafNoU := fun (x : NX) =>
    nlet1 x (fun (xv : NX) =>
      nbranch (nlt (nminus xv 1) (nc (E_CAP - 1)))
        (nlet1 (ngetExprWord 0 xv) (fun (xw0 : NX) =>
          nbranch (nand xw0 (nc E_HAS_UPARAM_FLAG)) (nc 0)
            (nbranch (nis (nshr xw0 (nc E_SCOPE_SHIFT)) 1) xv
              (nbranch (nnot (nand xw0 (nc E_TAG_MASK)))
                (nlet1 (nget OFF_E_A xv) (fun (xidx : NX) =>
                  nbranch (nand (nlt xidx count) (nlt (nadd dBase xidx) (nc WORK_CAP)))
                    (kLoadWorkD (nadd dBase xidx)) (nc 0)))
                (nc 0)))))
        (nc 0))
  let headOk := fun (h : NX) =>
    nlet1 h (fun (hv : NX) =>
      nbranch (leafNoUOk hv) (nc 1)
        (nand (nlt (nminus hv 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG hv) 2)))
  let headBuild := fun (h : NX) =>
    nlet1 h (fun hv =>
      nlet1 (leafNoU hv) (fun rl =>
        nbranch (nlt (nc 0) rl) rl
          (nlet1 (nget OFF_E_B hv) (fun cLv =>
            nbranch (nnot cLv) hv
              (nbranch (nand (nlt cLv (nc P_CAP)) (nnot (nget OFF_P_NEXT cLv)))
                (nlet1 (nget OFF_P_VAL cLv) (fun cpv =>
                  nlet1 (kSubstLevelFast cpv upList hdLv) (fun sv =>
                    nbranch (nnot (nread K_ERR))
                      (nbranch (neqv sv cpv) hv
                        (nlet1
                          (nbranch (nall [nlt (nc 0) hdLv, nlt hdLv (nc P_CAP),
                              nnot (nget OFF_P_NEXT hdLv), neqv (nget OFF_P_VAL hdLv) sv])
                            hdLv
                            (ncall "tlean_k_level_cons" [sv, nc 0]))
                          (fun nlv =>
                            nbranch (nlt (nc 0) nlv)
                              (ncall "tlean_k_rebuild" [nc 2, nget OFF_E_A hv, nlv, nc 0])
                              (nc 0))))
                      (nc 0))))
                (ncall "tlean_k_e_subst_u" [hv, upList, hdLv, nc streamTermDepth]))))))
  let childOk := fun (x : NX) => kCanSmallChild x dBase count
  let childBuild := fun (x : NX) =>
    nlet1 x (fun xv =>
      nlet1 (leafNoU xv) (fun rv =>
        nbranch (nlt (nc 0) rv) rv
          (ncall "tlean_k_discharge_child" [xv, dBase])))
  nfunction "tlean_k_discharge_fused_app" ["expr", "dBase", "count", "upList", "hdLv"]
    (nlet1 (nget OFF_E_B expr) (fun rawA0 =>
      nbranch (childOk rawA0)
        (nlet1 (nget OFF_E_A expr) (fun f0 =>
          nbranch (headOk f0)
            (nlet1 (headBuild f0) (fun r0 =>
              nbranch (nlt (nc 0) r0)
                (nlet1 (childBuild rawA0) (fun a0 =>
                  nbranch (nlt (nc 0) a0) (ncall "tlean_k_rebuild" [nc 3, r0, a0, nc 0]) (nc 0)))
                (nc 0)))
            (nbranch (nand (nlt (nminus f0 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f0) 3))
              (nlet1 (nget OFF_E_B f0) (fun rawA1 =>
                nbranch (childOk rawA1)
                  (nlet1 (nget OFF_E_A f0) (fun f1 =>
                    nbranch (headOk f1)
                      (nlet1 (headBuild f1) (fun r1 =>
                        nbranch (nlt (nc 0) r1)
                          (nlet1 (childBuild rawA1) (fun a1 =>
                            nlet1 (nbranch (nlt (nc 0) a1) (ncall "tlean_k_rebuild" [nc 3, r1, a1, nc 0]) (nc 0)) (fun t1 =>
                              nbranch (nlt (nc 0) t1)
                                (nlet1 (nbranch (neqv rawA0 rawA1) a1 (childBuild rawA0)) (fun a0 =>
                                  nbranch (nlt (nc 0) a0) (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                                (nc 0))))
                          (nc 0)))
                      (nbranch (nand (nlt (nminus f1 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f1) 3))
                        (nlet1 (nget OFF_E_B f1) (fun rawA2 =>
                          nbranch (childOk rawA2)
                            (nlet1 (nget OFF_E_A f1) (fun f2 =>
                              nbranch (headOk f2)
                                (nlet1 (headBuild f2) (fun r2 =>
                                  nbranch (nlt (nc 0) r2)
                                    (nlet1 (childBuild rawA2) (fun a2 =>
                                      nlet1 (nbranch (nlt (nc 0) a2) (ncall "tlean_k_rebuild" [nc 3, r2, a2, nc 0]) (nc 0)) (fun t2 =>
                                        nbranch (nlt (nc 0) t2)
                                          (nlet1 (nbranch (neqv rawA1 rawA2) a2 (childBuild rawA1)) (fun a1 =>
                                            nlet1 (nbranch (nlt (nc 0) a1) (ncall "tlean_k_rebuild" [nc 3, t2, a1, nc 0]) (nc 0)) (fun t1 =>
                                              nbranch (nlt (nc 0) t1)
                                                (nlet1 (nbranch (neqv rawA0 rawA1) a1 (nbranch (neqv rawA0 rawA2) a2 (childBuild rawA0))) (fun a0 =>
                                                  nbranch (nlt (nc 0) a0) (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                                                (nc 0))))
                                          (nc 0))))
                                    (nc 0)))
                                (nbranch (nand (nlt (nminus f2 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f2) 3))
                                  (nlet1 (nget OFF_E_B f2) (fun rawA3 =>
                                    nbranch (childOk rawA3)
                                      (nlet1 (nget OFF_E_A f2) (fun f3 =>
                                        nbranch (headOk f3)
                                          (nlet1 (headBuild f3) (fun r3 =>
                                            nbranch (nlt (nc 0) r3)
                                              (nlet1 (childBuild rawA3) (fun a3 =>
                                                nlet1 (nbranch (nlt (nc 0) a3) (ncall "tlean_k_rebuild" [nc 3, r3, a3, nc 0]) (nc 0)) (fun t3 =>
                                                  nbranch (nlt (nc 0) t3)
                                                    (nlet1 (nbranch (neqv rawA2 rawA3) a3 (childBuild rawA2)) (fun a2 =>
                                                      nlet1 (nbranch (nlt (nc 0) a2) (ncall "tlean_k_rebuild" [nc 3, t3, a2, nc 0]) (nc 0)) (fun t2 =>
                                                        nbranch (nlt (nc 0) t2)
                                                          (nlet1 (nbranch (neqv rawA1 rawA2) a2 (nbranch (neqv rawA1 rawA3) a3 (childBuild rawA1))) (fun a1 =>
                                                            nlet1 (nbranch (nlt (nc 0) a1) (ncall "tlean_k_rebuild" [nc 3, t2, a1, nc 0]) (nc 0)) (fun t1 =>
                                                              nbranch (nlt (nc 0) t1)
                                                                (nlet1 (nbranch (neqv rawA0 rawA1) a1 (nbranch (neqv rawA0 rawA2) a2 (nbranch (neqv rawA0 rawA3) a3 (childBuild rawA0)))) (fun a0 =>
                                                                  nbranch (nlt (nc 0) a0) (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                                                                (nc 0))))
                                                          (nc 0))))
                                                    (nc 0))))
                                              (nc 0)))
                                          (nc 0)))
                                      (nc 0)))
                                  (nc 0))))
                            (nc 0)))
                        (nc 0))))
                  (nc 0)))
              (nc 0))))
        (nc 0)))

/-- Outlined fused polymorphic discharge: derives `(upList, hdLv)` from `uHead`
    (`Const(hdCid, hdLv)`), runs `tlean_k_discharge_fused_app` for 1..4-arg polymorphic
    `App`s (`cnt > 1 && sc > 2`), otherwise `tlean_k_e_subst_u` + `kDischargeWork`.
    Taking a single `uHead` register eliminates 2 live registers from `_tlean_k_infer_spine`
    and `_tlean_k_recover_spine`, keeping stack frames compact under `ulimit -s 8192`. -/
private def kDischargeFusedUWorkFn : MLIRFunc :=
  let ev := nv "ev"
  let dBase := nv "dBase"
  let c := nv "c"
  let uHead := nv "uHead"
  let ew0 := nv "ew0"
  nfunction "tlean_k_discharge_fused_u" ["ev", "dBase", "c", "uHead", "ew0"]
    (nlet1 (nget OFF_C_UPARAMS (nget OFF_E_A uHead)) (fun upList =>
      nlet1 (nget OFF_E_B uHead) (fun hdLv =>
        nbranch (nall [nlt (nc 1) c, nlt (nc 2) (nshr ew0 (nc E_SCOPE_SHIFT)),
            nis (nand ew0 (nc E_TAG_MASK)) 3])
          (nlet1 (ncall "tlean_k_discharge_fused_app" [ev, dBase, c, upList, hdLv]) (fun fused =>
            nbranch (nlt (nc 0) fused) fused
              (nbranch (nnot (nread K_ERR))
                (nlet1 (ncall "tlean_k_e_subst_u" [ev, upList, hdLv, nc streamTermDepth]) (fun resU =>
                  nbranch (nand (nlt (nc 0) resU) (nnot (nread K_ERR)))
                    (kDischargeWork resU dBase c) (nc 0)))
                (nc 0))))
          (nlet1 (ncall "tlean_k_e_subst_u" [ev, upList, hdLv, nc streamTermDepth]) (fun resU =>
            nbranch (nand (nlt (nc 0) resU) (nnot (nread K_ERR)))
              (kDischargeWork resU dBase c) (nc 0))))))

/-- Fused `inst(subst_u(e, uHead), OFF_WORK_D[dBase .. dBase + cnt))`:
    skips `e_subst_u` when `uHead == 0` or `hasLevelParam == 0` (direct `kDischargeWork`),
    and delegates polymorphic `hasLevelParam != 0` cases to `tlean_k_discharge_fused_u`. -/
private def kDischargeFused (e dBase cnt uHead : NX) : NX :=
  nlet1 e (fun ev =>
    nlet1 cnt (fun c =>
      nbranch (nand (nlt (nc 0) uHead) (nlt (nminus ev 1) (nc (E_CAP - 1))))
        (nlet1 (ngetExprWord 0 ev) (fun ew0 =>
          nbranch (nand ew0 (nc E_HAS_UPARAM_FLAG))
            (ncall "tlean_k_discharge_fused_u" [ev, dBase, c, uHead, ew0])
            (kDischargeWork ev dBase c)))
        (kDischargeWork ev dBase c)))

/-- Outlined polymorphic domain check `actual ==_def inst(subst_u(dom, uHead), ...)`
    taking single `uHead` register to keep `_tlean_k_infer_spine` stack frame <= 0xd0. -/
private def kCheckArgDomUFn : MLIRFunc :=
  let act := nv "act"
  let dm := nv "dm"
  let dBase := nv "dBase"
  let binders := nv "binders"
  let uHead := nv "uHead"
  let budget := nv "budget"
  let dw0 := nv "dw0"
  nfunction "tlean_k_check_arg_dom_u" ["act", "dm", "dBase", "binders", "uHead", "budget", "dw0"]
    (nlet1 (nget OFF_C_UPARAMS (nget OFF_E_A uHead)) (fun upList =>
      nlet1 (nget OFF_E_B uHead) (fun hdLv =>
        nlet1 (nand dw0 (nc E_TAG_MASK)) (fun dtg =>
          nlet1
            (nbranch (neqv (nget OFF_E_TAG act) dtg)
              (nbranch (nis dtg 1)
                (kMatchLevelUExact (nget OFF_E_A act) (nget OFF_E_A dm) upList hdLv)
                (nbranch (nis dtg 3)
                  (ncall "tlean_k_match_inst_u_app" [act, dm, dBase, binders, upList, hdLv])
                  (nbranch (nis dtg 2)
                    (nbranch (neqv (nget OFF_E_A act) (nget OFF_E_A dm))
                      (kMatchConstULevelsFast (nget OFF_E_B act) (nget OFF_E_B dm) upList hdLv)
                      (nc 0))
                    (ncall "tlean_k_match_inst_u" [act, dm, dBase, binders, upList, hdLv]))))
              (nc 0))
            (fun matchedU =>
              nbranch matchedU (nc 1)
                (nlet1 (ncall "tlean_k_discharge_fused_u" [dm, dBase, binders, uHead, dw0]) (fun domainU =>
                  nbranch (nand (nlt (nc 0) domainU) (nnot (nread K_ERR)))
                    (nbranch (neqv act domainU) (nc 1)
                      (ncall "tlean_k_is_def_eq" [act, domainU, budget]))
                    (nc 0))))))))

/-- Helper: check `actual ==_def inst(subst_u(dom, uHead), OFF_WORK_D[dBase .. dBase + binders))`
    zero-alloc first, falling back to `kDischargeFused` + `tlean_k_is_def_eq`. -/
private def kCheckArgAgainstDom (actual dom dBase binders curUHead budget : NX) : NX :=
  nlet1 actual (fun act =>
    nlet1 dom (fun dm =>
      nbranch (nlt (nminus dm 1) (nc (E_CAP - 1)))
        (nlet1 (ngetExprWord 0 dm) (fun dw0 =>
          nbranch (nand (nlt (nc 0) curUHead) (kHasUParam dw0))
            (ncall "tlean_k_check_arg_dom_u" [act, dm, dBase, binders, curUHead, budget, dw0])
            (nbranch binders
              (nbranch (nis (nshr dw0 (nc E_SCOPE_SHIFT)) 1)
                (nbranch (neqv act dm) (nc 1)
                  (ncall "tlean_k_is_def_eq" [act, dm, budget]))
                (nlet1 (nand dw0 (nc E_TAG_MASK)) (fun dtg =>
                  nbranch (nnot dtg)
                    (nlet1 (nget OFF_E_A dm) (fun idx =>
                      nbranch (nlt idx binders)
                        (nlet1 (kLoadWorkD (nadd dBase idx)) (fun (arg : NX) =>
                          nbranch (neqv act arg) (nc 1)
                            (nbranch (nlt (nc 0) arg)
                              (ncall "tlean_k_is_def_eq" [act, arg, budget]) (nc 0))))
                        (nlet1 (ncall "tlean_k_rebuild" [nc 0, nsub idx binders, nc 0, nc 0]) (fun sh =>
                          nbranch (nlt (nc 0) sh)
                            (ncall "tlean_k_is_def_eq" [act, sh, budget]) (nc 0)))))
                    (nlet1
                      (nbranch (neqv (nget OFF_E_TAG act) dtg)
                        (nbranch (nis dtg 3)
                          (ncall "tlean_k_match_inst_app" [act, dm, dBase, binders])
                          (kMatchInst256 act dm dBase binders))
                        (nc 0))
                      (fun matched =>
                        nbranch matched (nc 1)
                          (nlet1 (kDischargeWork dm dBase binders) (fun domain =>
                            nbranch (nlt (nc 0) domain)
                              (ncall "tlean_k_is_def_eq" [act, domain, budget]) (nc 0))))))))
              (nbranch (neqv act dm) (nc 1)
                (ncall "tlean_k_is_def_eq" [act, dm, budget])))))
        (nbranch (neqv act dm) (nc 1)
          (nbranch (nlt (nc 0) dm)
            (ncall "tlean_k_is_def_eq" [act, dm, budget]) (nc 0)))))

/-- O(1) `OFF_E_TY_CACHE` lookup for a `Const` head (`closedTerm == 1`, `hasFVar == 0`).
    Valid even when `K_CTX_LEN > 0` because closed `Const` entries always use `stamp == 1`
    (committed permanent) or `stamp == K_TYPE_EPOCH` (current scratch epoch). -/
private def kLookupConstTyCache (head : NX) : NX :=
  nlet1 head (fun h =>
    nlet1 (nread K_ENEXT) (fun lim =>
      nlet1 (nread K_TYPE_EPOCH) (fun ep =>
        nbranch (nall [nnot (nread K_NO_TY_CACHE), nlt ep (nc typeMemoBase),
            nlt h (nc E_CAP), nlt h lim])
          (nlet1 (nget OFF_E_TY_CACHE h) (fun w =>
            nlet1 (nshr w (nc 32)) (fun st =>
              nlet1 (nand w (nc 4294967295)) (fun v =>
                nbranch (nall [nlt (nc 0) v, nlt v lim,
                    nor (nis st 1) (neqv st ep)])
                  v (nc 0)))))
          (nc 0))))

/-- Inline 1-param fast path for `tlean_k_is_id_usubst`. -/
private def kIsIdUSubstFast (hdNp upList hdLv : NX) : NX :=
  nbranch (nis hdNp 1)
    (nbranch (nand (nlt upList (nc P_CAP)) (nlt hdLv (nc P_CAP)))
      (nlet1 (nget OFF_P_VAL hdLv) (fun lv0 =>
        nall [nlt lv0 (nc U_CAP), nis (nget OFF_U_TAG lv0) 4,
          neqv (nget OFF_U_A lv0) (nget OFF_P_VAL upList)]))
      (nc 0))
    (ncall "tlean_k_is_id_usubst" [upList, hdLv])

/-- Check whether `head` is a declared `Const` (monomorphic OR polymorphic with
    matching universe-level arity) eligible for zero-alloc Pi-telescope peeling. -/
private def kHeadFastOk (hdIsCst hdCid hdLv hdNp : NX) : NX :=
  let hdLenOk := nbranch (nnot hdLv)
    (nnot hdNp)
    (nand (nlt (nc 0) hdNp)
      (nbranch (nis hdNp 1)
        (nand (nlt hdLv (nc P_CAP)) (nnot (nget OFF_P_NEXT hdLv)))
        (neqv (ncall "tlean_k_pool_len" [hdLv]) hdNp)))
  nall [hdIsCst, nlt hdCid (nc C_CAP), nlt (nc 0) (nget OFF_C_DEF hdCid), hdLenOk]

/-- Cold `sp0 >= WORK_CAP` 31-arg fallback for `tlean_k_infer_spine` and `tlean_k_check_spine`. -/
private def kInferSpineFallback : MLIRFunc :=
  let app := nv "app"
  let fuel := nv "fuel"
  let budget := nv "budget"
  let fallbackParent := nget OFF_E_A (nv "fcur")
  let fallbackGather := nloop "funroll" ["fmore","fcur","fseen"] [nc 1,app,nc 0]
    [ nall [nis (nget OFF_E_TAG fallbackParent) 3, nlt (nv "fseen") (nc 31),
        nlt (nplus (nv "fseen") 2) fuel], fallbackParent, ninc (nv "fseen") ] 1
  let frem := nv "frem"
  let fty := nv "fty"
  let fpend := nv "fpend"
  let fprior := nv "fprior"
  let fvis := nv "fvis"
  let fbnd := nv "fbnd"
  let farr := nv "farr"
  let fexpose := ncall "tlean_k_whnf" [kDischarge fty fprior fpend, nc 128]
  let fargCheck := nseq
    [ nbind "fdom" (kDischarge (nget OFF_E_A farr) fprior fbnd)
    , nbranch (nlt (nc 0) (nv "fdom"))
        (ncall "tlean_k_is_def_eq" [nv "fact", nv "fdom", budget]) (nc 0) ]
  let fstep := nseq
    [ nbind "fent" (ncall "tlean_k_drop_args" [app, nminus frem 1])
    , nbind "fprior" (nget OFF_E_A (nv "fent"))
    , nbind "fact" (ncall "tlean_k_infer_type" [nget OFF_E_B (nv "fent"), budget])
    , nbind "fvis" (nis (nget OFF_E_TAG fty) 5)
    , nbind "fbnd" (nbranch fvis fpend (nc 0))
    , nbind "farr" (nbranch fvis fty fexpose)
    , nbind "fmatch" (nbranch (nall [nlt (nc 0) (nv "fact"), nis (nget OFF_E_TAG farr) 5,
        nnot (nread K_ERR)]) fargCheck (nc 0))
    , nand (nv "fmatch") (nlt (nc 1) frem) ]
  let fcheck := nloop "fargs" ["fchk","fty","fpend","frem"]
    [nv "finit", nv "finit", nc 0, nv "fsize"]
    [fstep, nbranch (nv "fmatch") (nget OFF_E_B farr) (nc 0), ninc fbnd, nminus frem 1] 1
  nfunction "tlean_k_infer_spine_fallback" ["app","fuel","budget"]
    (nseq
      [ nbind "fhead" fallbackGather
      , nbind "fsize" (loopValue "funroll" 2)
      , nbind "finit" (ncall "tlean_k_infer_type" [nv "fhead", nsub fuel (nv "fsize")])
      , nbind "fres" fcheck
      , nbranch (nand (nlt (nc 0) (nv "fres")) (nnot (nread K_ERR)))
          (kDischarge (nv "fres") app (loopValue "fargs" 2)) (nc 0) ])

/-- Outlined bidirectional arg checker for closed `Lam`/`LetE` arguments in
    `tlean_k_infer_spine` and `tlean_k_check_spine`. Probes `OFF_E_TY_CACHE[arg]`
    first so already-checked DAG-shared `Lam`s skip `kDischargeFused(dom)` and
    match via zero-alloc `kCheckArgAgainstDom`. -/
private def kCheckClosedArgFn : MLIRFunc :=
  let arg := nv "arg"
  let dom := nv "dom"
  let dBase := nv "dBase"
  let binders := nv "binders"
  let curU := nv "curU"
  let budget := nv "budget"
  let probeClosed :=
    nlet1 (nread K_ENEXT) (fun (lim : NX) =>
      nlet1 (nread K_TYPE_EPOCH) (fun (ep : NX) =>
        nbranch (nall [nnot (nread K_NO_TY_CACHE), nlt arg lim, nlt ep (nc typeMemoBase)])
          (nlet1 (nget OFF_E_TY_CACHE arg) (fun (mw : NX) =>
            nlet1 (nshr mw (nc 32)) (fun (st : NX) =>
              nlet1 (nand mw (nc 4294967295)) (fun (mv : NX) =>
                nbranch (nall [nlt (nc 0) mv, nlt mv lim,
                    nor (neqv st ep) (nand (nis st 1) (nnot (nand (ngetExprWord 0 arg) (nc E_HAS_FVAR_FLAG))))])
                  mv (nc 0)))))
          (nc 0)))
  nfunction "tlean_k_check_closed_arg" ["arg", "dom", "dBase", "binders", "curU", "budget"]
    (nlet1 probeClosed (fun (cached : NX) =>
      nbranch (nlt (nc 0) cached)
        (kCheckArgAgainstDom cached dom dBase binders curU budget)
        (nlet1 (nbranch (nand (nnot binders) (nnot curU)) dom
            (kDischargeFused dom dBase binders curU)) (fun (expDom : NX) =>
          nbranch (nand (nlt (nc 0) expDom) (nnot (nread K_ERR)))
            (ncall "tlean_k_check_open" [arg, expDom, nread K_FV_FRAME_SP, nc 0, nc 0, budget])
            (nc 0)))))

/-- Inline O(1) type resolution for closed spine arguments (`FVar`, monomorphic
    `Const`, or `OFF_E_TY_CACHE` hit) using already-loaded `aw0`/`atg` before
    falling back to `tlean_k_infer_type`. -/
private def kResolveClosedArgFast (arg argInB aw0 atg budget : NX) : NX :=
  nbranch (nand argInB (nlt (nc 0) budget))
    (nbranch (nis atg E_FVAR_TAG)
      (nget OFF_FVAR_TY (nget OFF_E_A arg))
      (nlet1
        (nbranch (nis atg 2)
          (nlet1 (nget OFF_E_A arg) (fun (cid : NX) =>
            nbranch (nand (nnot (nget OFF_E_B arg)) (nlt cid (nc C_CAP)))
              (nbranch (nnot (nget OFF_C_NPARAMS cid)) (nget OFF_C_TY cid) (nc 0))
              (nc 0)))
          (nc 0))
        (fun (monoTy : NX) =>
          nbranch (nlt (nc 0) monoTy) monoTy
            (nlet1 (nread K_ENEXT) (fun (lim : NX) =>
              nlet1 (nread K_TYPE_EPOCH) (fun (ep : NX) =>
                nlet1
                  (nbranch (nall [nnot (nread K_NO_TY_CACHE), nlt arg lim, nlt ep (nc typeMemoBase)])
                    (nlet1 (nget OFF_E_TY_CACHE arg) (fun (mw : NX) =>
                      nlet1 (nshr mw (nc 32)) (fun (st : NX) =>
                        nlet1 (nand mw (nc 4294967295)) (fun (mv : NX) =>
                          nbranch (nall [nlt (nc 0) mv, nlt mv lim,
                              nor (neqv st ep) (nand (nis st 1) (nnot (nand aw0 (nc E_HAS_FVAR_FLAG))))])
                            mv (nc 0)))))
                    (nc 0))
                  (fun (hit : NX) =>
                    nbranch (nlt (nc 0) hit) hit
                      (ncall "tlean_k_infer_type" [arg, budget]))))))))
    (ncall "tlean_k_infer_type" [arg, budget])

/-- Collect a suffix of an application once into `OFF_WORK_D[sp0 .. sp0 + size)`
    and check it from left to right in O(size). Peels both monomorphic and
    polymorphic `Const` Pi telescopes lazily without upfront `e_subst_u`,
    matching domains zero-alloc via `tlean_k_match_inst_u` / `tlean_k_match_inst_u_app`,
    checking `Lam`/`LetE` arguments bidirectionally without abstraction/re-opening,
    and materializing only the final remaining codomain. Restores `K_SPINE_SP` on every exit. -/
private def kInferSpine : MLIRFunc :=
  let app := nv "app"
  let fuel := nv "fuel"
  let sp0 := nv "sp0"
  let size := nv "size"
  let budget := nv "budget"
  let rem := nv "remaining"
  let ty := nv "type"
  let pending := nv "pending"
  let uact := nv "uact"
  let visible := nv "visible"
  let binders := nv "binders"
  let curU := nv "curU"
  let arrow := nv "arrow"
  let maxSeenExpr :=
    nlet1 (nbranch (nlt (nc 2) fuel) (nminus fuel 2) (nc 0)) (fun (fLim : NX) =>
      nlet1 (nsub (nc (WORK_CAP - 1)) sp0) (fun (wLim : NX) =>
        nlet1 (nbranch (nlt fLim wLim) fLim wLim) (fun (lim0 : NX) =>
          nbranch (nlt lim0 (nc 127)) lim0 (nc 127))))
  let gather := nloop "unroll" ["more","current","seen"] [nc 1,app,nc 0]
    [ nseq
        [ nput OFF_WORK_D (nadd sp0 (nv "seen")) (nget OFF_E_B (nv "current"))
        , nbind "parent" (nget OFF_E_A (nv "current"))
        , nand (nis (nget OFF_E_TAG (nv "parent")) 3) (nlt (nv "seen") (nv "maxSeen")) ]
    , nv "parent", ninc (nv "seen") ] 1
  let expose :=
    nlet1 (kDischargeFused ty (nadd sp0 rem) pending uact) (fun (tyD : NX) =>
      nbranch (nand (nlt (nc 0) tyD) (nnot (nread K_ERR)))
        (ncall "tlean_k_whnf" [tyD, nc 128])
        (nc 0))
  let step := nseq
    [ nbind "visible" (nis (nget OFF_E_TAG ty) 5)
    , nbind "binders" (nbranch visible pending (nc 0))
    , nbind "curU" (nbranch visible uact (nc 0))
    , nbind "arrow" (nbranch visible ty expose)
    , nbind "arg" (nget OFF_WORK_D (nadd sp0 (nminus rem 1)))
    , nbind "match"
        (nbranch (nand (nor visible (nis (nget OFF_E_TAG arrow) 5)) (nnot (nread K_ERR)))
          (nlet1 (nlt (nminus (nv "arg") 1) (nc (E_CAP - 1))) (fun (argInB : NX) =>
            nlet1 (nbranch argInB (ngetExprWord 0 (nv "arg")) (nc 0)) (fun (aw0 : NX) =>
              nlet1 (nand aw0 (nc E_TAG_MASK)) (fun (atg : NX) =>
                nbranch (nall [nnot (nread K_CTX_LEN), argInB, nor (nis atg 4) (nis atg 6)])
                  (ncall "tlean_k_check_closed_arg"
                    [nv "arg", nget OFF_E_A arrow, nadd sp0 rem, binders, curU, budget])
                  (nlet1 (kResolveClosedArgFast (nv "arg") argInB aw0 atg budget) (fun (actual : NX) =>
                    nbranch (nand (nlt (nc 0) actual) (nnot (nread K_ERR)))
                      (kCheckArgAgainstDom actual (nget OFF_E_A arrow) (nadd sp0 rem)
                        binders curU budget)
                      (nc 0)))))))
          (nc 0))
    , nand (nv "match") (nlt (nc 1) rem) ]
  let check := nloop "arguments" ["checking","type","pending","remaining","uact"]
    [nv "initial",nv "initial",nc 0,size,nv "initU"]
    [step,nbranch (nv "match") (nget OFF_E_B arrow) (nc 0),ninc binders,nminus rem 1,curU] 1
  let fastPath := nseq
    [ nbind "maxSeen" maxSeenExpr
    , nbind "head" gather
    , nbind "size" (loopValue "unroll" 2)
    , nset K_SPINE_SP (nadd sp0 size)
    , nbind "hdTag" (nget OFF_E_TAG (nv "head"))
    , nbind "hdIsCst" (nis (nv "hdTag") 2)
    , nbind "hdCid" (nbranch (nv "hdIsCst") (nget OFF_E_A (nv "head")) (nc 0))
    , nbind "hdLv" (nbranch (nv "hdIsCst") (nget OFF_E_B (nv "head")) (nc 0))
    , nbind "hdNp" (nbranch (nand (nv "hdIsCst") (nlt (nv "hdCid") (nc C_CAP)))
        (nget OFF_C_NPARAMS (nv "hdCid")) (nc 0))
    , nbind "hdDef" (nbranch (nand (nv "hdIsCst") (nlt (nv "hdCid") (nc C_CAP)))
        (nget OFF_C_DEF (nv "hdCid")) (nc 0))
    , nbind "hdFastOk" (kHeadFastOk (nv "hdIsCst") (nv "hdCid") (nv "hdLv") (nv "hdNp"))
    , nbind "hdCached" (nbranch (nand (nv "hdFastOk") (nlt (nc 0) (nv "hdLv")))
        (kLookupConstTyCache (nv "head")) (nc 0))
    , nbind "hdUseRaw" (nand (nv "hdFastOk")
        (nor (nnot (nv "hdLv")) (nand (nnot (nis (nv "hdDef") 4)) (nnot (nis (nv "hdDef") 6)))))
    , nbind "upList" (nbranch (nand (nv "hdFastOk") (nlt (nc 0) (nv "hdLv")))
        (nget OFF_C_UPARAMS (nv "hdCid")) (nc 0))
    , nbind "initial"
        (nbranch (nlt (nc 0) (nv "hdCached")) (nv "hdCached")
          (nbranch (nv "hdUseRaw") (nget OFF_C_TY (nv "hdCid"))
            (nbranch (nand (nis (nv "hdTag") E_FVAR_TAG) (nlt size fuel))
              (nget OFF_FVAR_TY (nget OFF_E_A (nv "head")))
              (ncall "tlean_k_infer_type" [nv "head", nsub fuel size]))))
    , nbind "initU"
        (nbranch (nall [nnot (nv "hdCached"), nv "hdUseRaw", nlt (nc 0) (nv "hdLv"),
            nlt (nc 0) (nv "upList"), nlt (nminus (nv "initial") 1) (nc (E_CAP - 1))])
          (nbranch (nand (ngetExprWord 0 (nv "initial")) (nc E_HAS_UPARAM_FLAG))
            (nbranch (kIsIdUSubstFast (nv "hdNp") (nv "upList") (nv "hdLv")) (nc 0) (nv "head"))
            (nc 0))
          (nc 0))
    , nbind "result" check
    , nbind "final"
        (nbranch (nand (nlt (nc 0) (nv "result")) (nnot (nread K_ERR)))
          (kDischargeFused (nv "result") sp0 (loopValue "arguments" 2)
            (loopValue "arguments" 4))
          (nc 0))
    , nset K_SPINE_SP sp0
    , nv "final" ]
  nfunction "tlean_k_infer_spine" ["app","fuel"]
    (nseq
      [ nbind "sp0" (nread K_SPINE_SP)
      , nbind "budget" (nminus fuel 1)
      , nbranch (nlt sp0 (nc WORK_CAP)) fastPath
          (ncall "tlean_k_infer_spine_fallback" [app, fuel, budget]) ])

/-- Bidirectional checking spine for `app : expected`: checks all arguments along
    the Pi telescope identically to `tlean_k_infer_spine`, then matches the
    remaining codomain directly against `expected` without materializing it via
    `e_subst_u` + `kDischargeWork` whenever structural matching succeeds. -/
private def kCheckSpine : MLIRFunc :=
  let app := nv "app"
  let expected := nv "expected"
  let fuel := nv "fuel"
  let sp0 := nv "sp0"
  let size := nv "size"
  let budget := nv "budget"
  let rem := nv "remaining"
  let ty := nv "type"
  let pending := nv "pending"
  let uact := nv "uact"
  let visible := nv "visible"
  let binders := nv "binders"
  let curU := nv "curU"
  let arrow := nv "arrow"
  let maxSeenExpr :=
    nlet1 (nbranch (nlt (nc 2) fuel) (nminus fuel 2) (nc 0)) (fun fLim =>
      nlet1 (nsub (nc (WORK_CAP - 1)) sp0) (fun wLim =>
        nlet1 (nbranch (nlt fLim wLim) fLim wLim) (fun lim0 =>
          nbranch (nlt lim0 (nc 127)) lim0 (nc 127))))
  let gather := nloop "cunroll" ["more","current","seen"] [nc 1,app,nc 0]
    [ nseq
        [ nput OFF_WORK_D (nadd sp0 (nv "seen")) (nget OFF_E_B (nv "current"))
        , nbind "parent" (nget OFF_E_A (nv "current"))
        , nand (nis (nget OFF_E_TAG (nv "parent")) 3) (nlt (nv "seen") (nv "maxSeen")) ]
    , nv "parent", ninc (nv "seen") ] 1
  let expose :=
    nlet1 (kDischargeFused ty (nadd sp0 rem) pending uact) (fun (tyD : NX) =>
      nbranch (nand (nlt (nc 0) tyD) (nnot (nread K_ERR)))
        (ncall "tlean_k_whnf" [tyD, nc 128])
        (nc 0))
  let step := nseq
    [ nbind "visible" (nis (nget OFF_E_TAG ty) 5)
    , nbind "binders" (nbranch visible pending (nc 0))
    , nbind "curU" (nbranch visible uact (nc 0))
    , nbind "arrow" (nbranch visible ty expose)
    , nbind "arg" (nget OFF_WORK_D (nadd sp0 (nminus rem 1)))
    , nbind "match"
        (nbranch (nand (nor visible (nis (nget OFF_E_TAG arrow) 5)) (nnot (nread K_ERR)))
          (nlet1 (nlt (nminus (nv "arg") 1) (nc (E_CAP - 1))) (fun (argInB : NX) =>
            nlet1 (nbranch argInB (ngetExprWord 0 (nv "arg")) (nc 0)) (fun (aw0 : NX) =>
              nlet1 (nand aw0 (nc E_TAG_MASK)) (fun (atg : NX) =>
                nbranch (nall [nnot (nread K_CTX_LEN), argInB, nor (nis atg 4) (nis atg 6)])
                  (ncall "tlean_k_check_closed_arg"
                    [nv "arg", nget OFF_E_A arrow, nadd sp0 rem, binders, curU, budget])
                  (nlet1 (kResolveClosedArgFast (nv "arg") argInB aw0 atg budget) (fun (actual : NX) =>
                    nbranch (nand (nlt (nc 0) actual) (nnot (nread K_ERR)))
                      (kCheckArgAgainstDom actual (nget OFF_E_A arrow) (nadd sp0 rem)
                        binders curU budget)
                      (nc 0)))))))
          (nc 0))
    , nand (nv "match") (nlt (nc 1) rem) ]
  let check := nloop "cargs" ["checking","type","pending","remaining","uact"]
    [nv "initial",nv "initial",nc 0,size,nv "initU"]
    [step,nbranch (nv "match") (nget OFF_E_B arrow) (nc 0),ninc binders,nminus rem 1,curU] 1
  let fastPath := nseq
    [ nbind "maxSeen" maxSeenExpr
    , nbind "head" gather
    , nbind "size" (loopValue "cunroll" 2)
    , nset K_SPINE_SP (nadd sp0 size)
    , nbind "hdTag" (nget OFF_E_TAG (nv "head"))
    , nbind "hdIsCst" (nis (nv "hdTag") 2)
    , nbind "hdCid" (nbranch (nv "hdIsCst") (nget OFF_E_A (nv "head")) (nc 0))
    , nbind "hdLv" (nbranch (nv "hdIsCst") (nget OFF_E_B (nv "head")) (nc 0))
    , nbind "hdNp" (nbranch (nand (nv "hdIsCst") (nlt (nv "hdCid") (nc C_CAP)))
        (nget OFF_C_NPARAMS (nv "hdCid")) (nc 0))
    , nbind "hdDef" (nbranch (nand (nv "hdIsCst") (nlt (nv "hdCid") (nc C_CAP)))
        (nget OFF_C_DEF (nv "hdCid")) (nc 0))
    , nbind "hdFastOk" (kHeadFastOk (nv "hdIsCst") (nv "hdCid") (nv "hdLv") (nv "hdNp"))
    , nbind "hdCached" (nbranch (nand (nv "hdFastOk") (nlt (nc 0) (nv "hdLv")))
        (kLookupConstTyCache (nv "head")) (nc 0))
    , nbind "hdUseRaw" (nand (nv "hdFastOk")
        (nor (nnot (nv "hdLv")) (nand (nnot (nis (nv "hdDef") 4)) (nnot (nis (nv "hdDef") 6)))))
    , nbind "upList" (nbranch (nand (nv "hdFastOk") (nlt (nc 0) (nv "hdLv")))
        (nget OFF_C_UPARAMS (nv "hdCid")) (nc 0))
    , nbind "initial"
        (nbranch (nlt (nc 0) (nv "hdCached")) (nv "hdCached")
          (nbranch (nv "hdUseRaw") (nget OFF_C_TY (nv "hdCid"))
            (nbranch (nand (nis (nv "hdTag") E_FVAR_TAG) (nlt size fuel))
              (nget OFF_FVAR_TY (nget OFF_E_A (nv "head")))
              (ncall "tlean_k_infer_type" [nv "head", nsub fuel size]))))
    , nbind "initU"
        (nbranch (nall [nnot (nv "hdCached"), nv "hdUseRaw", nlt (nc 0) (nv "hdLv"),
            nlt (nc 0) (nv "upList"), nlt (nminus (nv "initial") 1) (nc (E_CAP - 1))])
          (nbranch (nand (ngetExprWord 0 (nv "initial")) (nc E_HAS_UPARAM_FLAG))
            (nbranch (kIsIdUSubstFast (nv "hdNp") (nv "upList") (nv "hdLv")) (nc 0) (nv "head"))
            (nc 0))
          (nc 0))
    , nbind "result" check
    , nbind "okFinal"
        (nbranch (nand (nlt (nc 0) (nv "result")) (nnot (nread K_ERR)))
          (kCheckArgAgainstDom expected (nv "result") sp0 (loopValue "cargs" 2)
            (loopValue "cargs" 4) fuel)
          (nc 0))
    , nset K_SPINE_SP sp0
    , nand (nv "okFinal") (nnot (nread K_ERR)) ]
  let fallback := nseq
    [ nbind "dv" (nbranch (nlt (nc 2) fuel)
        (ncall "tlean_k_infer_spine_fallback" [app, fuel, budget])
        (ncall "tlean_k_infer_type" [app, fuel]))
    , nbranch (nand (nlt (nc 0) (nv "dv")) (nnot (nread K_ERR)))
        (nbranch (neqv (nv "dv") expected) (nc 1)
          (ncall "tlean_k_is_def_eq" [nv "dv", expected, fuel]))
        (nc 0) ]
  nfunction "tlean_k_check_spine" ["app","expected","fuel"]
    (nseq
      [ nbind "sp0" (nread K_SPINE_SP)
      , nbind "budget" (nminus fuel 1)
      , nbranch (nand (nlt sp0 (nc WORK_CAP)) (nlt (nc 2) fuel)) fastPath fallback ])

/-- Open expression `expr` under outer-to-inner FVar frame `OFF_WORK_D[fvBase .. fvBase + fvCnt)`
    (where `BVar k` maps to `OFF_WORK_D[fvBase + fvCnt - 1 - k]`).
    Uses O(1) closed & bare-`BVar` fast paths plus read-only-verified zero-copy 1..4-arg
    `App` spine fast path (skipping `OFF_WORK_A` copy, `OFF_MANY_MEMO`, and `tlean_k_e_many_work`
    for `Eq`, `LE.le`, `And`, `Or`, `List`, `Prod`, etc.). Falls back to `tlean_k_e_inst` or
    `tlean_k_e_many_work` with memo key `mk`. -/
private def kOpenFvFn : MLIRFunc :=
  let expr := nv "expr"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let mk := nv "mk"
  let leafResolve := fun (x : NX) =>
    nlet1 x (fun xv =>
      nbranch (nlt (nminus xv 1) (nc (E_CAP - 1)))
        (nlet1 (ngetExprWord 0 xv) (fun xw0 =>
          nbranch (nis (nshr xw0 (nc E_SCOPE_SHIFT)) 1) xv
            (nbranch (nnot (nand xw0 (nc E_TAG_MASK)))
              (nlet1 (nget OFF_E_A xv) (fun xidx =>
                nbranch (nlt xidx fvCnt)
                  (nget OFF_WORK_D (nadd fvBase (nsub (nminus fvCnt 1) xidx)))
                  (nc 0)))
              (nc 0))))
        (nc 0))
  let smallAppFast :=
    nlet1 (leafResolve (nget OFF_E_B expr)) (fun a0 =>
      nbranch (nlt (nc 0) a0)
        (nlet1 (nget OFF_E_A expr) (fun f0 =>
          nlet1 (leafResolve f0) (fun r0 =>
            nbranch (nlt (nc 0) r0)
              (ncall "tlean_k_rebuild" [nc 3, r0, a0, nc 0])
              (nbranch (nand (nlt (nminus f0 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f0) 3))
                (nlet1 (leafResolve (nget OFF_E_B f0)) (fun a1 =>
                  nbranch (nlt (nc 0) a1)
                    (nlet1 (nget OFF_E_A f0) (fun f1 =>
                      nlet1 (leafResolve f1) (fun r1 =>
                        nbranch (nlt (nc 0) r1)
                          (nlet1 (ncall "tlean_k_rebuild" [nc 3, r1, a1, nc 0]) (fun t1 =>
                            nbranch (nlt (nc 0) t1) (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                          (nbranch (nand (nlt (nminus f1 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f1) 3))
                            (nlet1 (leafResolve (nget OFF_E_B f1)) (fun a2 =>
                              nbranch (nlt (nc 0) a2)
                                (nlet1 (nget OFF_E_A f1) (fun f2 =>
                                  nlet1 (leafResolve f2) (fun r2 =>
                                    nbranch (nlt (nc 0) r2)
                                      (nlet1 (ncall "tlean_k_rebuild" [nc 3, r2, a2, nc 0]) (fun t2 =>
                                        nbranch (nlt (nc 0) t2)
                                          (nlet1 (ncall "tlean_k_rebuild" [nc 3, t2, a1, nc 0]) (fun t1 =>
                                            nbranch (nlt (nc 0) t1)
                                              (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                                          (nc 0)))
                                      (nbranch (nand (nlt (nminus f2 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f2) 3))
                                        (nlet1 (leafResolve (nget OFF_E_B f2)) (fun a3 =>
                                          nbranch (nlt (nc 0) a3)
                                            (nlet1 (leafResolve (nget OFF_E_A f2)) (fun r3 =>
                                              nbranch (nlt (nc 0) r3)
                                                (nlet1 (ncall "tlean_k_rebuild" [nc 3, r3, a3, nc 0]) (fun t3 =>
                                                  nbranch (nlt (nc 0) t3)
                                                    (nlet1 (ncall "tlean_k_rebuild" [nc 3, t3, a2, nc 0]) (fun t2 =>
                                                      nbranch (nlt (nc 0) t2)
                                                        (nlet1 (ncall "tlean_k_rebuild" [nc 3, t2, a1, nc 0]) (fun t1 =>
                                                          nbranch (nlt (nc 0) t1)
                                                            (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                                                        (nc 0)))
                                                    (nc 0)))
                                                (nc 0)))
                                            (nc 0)))
                                        (nc 0)))))
                                (nc 0)))
                            (nc 0)))))
                    (nc 0)))
                (nc 0)))))
        (nc 0))
  let slowBody := fun (sc : NX) =>
    nbranch (nor (nis fvCnt 1) (nis sc 2))
      (ncall "tlean_k_e_inst" [expr, nget OFF_WORK_D (nadd fvBase (nminus fvCnt 1)), nc 0, nc streamScopeDepth])
      (nseq
        [ nloop "ofv_cp" ["cm","ci"] [nc 1, nc 0]
            [ nseq [nput OFF_WORK_A (nv "ci") (nget OFF_WORK_D (nadd fvBase (nv "ci"))),
                    nlt (ninc (nv "ci")) fvCnt]
            , ninc (nv "ci") ] 1
        , ncall "tlean_k_e_many_work" [expr, fvCnt, nc 0, nc streamScopeDepth, mk] ])
  nfunction "tlean_k_open_fv" ["expr", "fvBase", "fvCnt", "mk"]
    (nbranch (nand (nlt (nc 0) fvCnt) (nlt (nminus expr 1) (nc (E_CAP - 1))))
      (nlet1 (ngetExprWord 0 expr) (fun ew0 =>
        nlet1 (nshr ew0 (nc E_SCOPE_SHIFT)) (fun sc =>
          nbranch (nis sc 1) expr
            (nlet1 (nand ew0 (nc E_TAG_MASK)) (fun tg =>
              nbranch (nnot tg)
                (nlet1 (nget OFF_E_A expr) (fun idx =>
                  nbranch (nlt idx fvCnt)
                    (nget OFF_WORK_D (nadd fvBase (nsub (nminus fvCnt 1) idx)))
                    (ncall "tlean_k_rebuild" [nc 0, nsub idx fvCnt, nc 0, nc 0])))
                (nbranch (nis tg 3)
                  (nlet1 smallAppFast (fun sf =>
                    nbranch (nlt (nc 0) sf) sf
                      (nbranch (nnot (nread K_ERR)) (slowBody sc) (nc 0))))
                  (slowBody sc)))))))
      expr)

/-- Open expression `expr` under outer-to-inner FVar frame `OFF_FV_FRAME[fvBase .. fvBase + fvCnt)`
    (where `BVar k` maps to `OFF_FV_FRAME[fvBase + fvCnt - 1 - k]`).
    Uses O(1) closed & bare-`BVar` fast paths plus read-only-verified zero-copy 1..4-arg
    `App` spine fast path before falling back to `tlean_k_e_inst` or `tlean_k_e_many_work`. -/
private def kOpenFrameFn : MLIRFunc :=
  let expr := nv "expr"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let mk := nv "mk"
  let leafResolve := fun (x : NX) =>
    nlet1 x (fun (xv : NX) =>
      nbranch (nlt (nminus xv 1) (nc (E_CAP - 1)))
        (nlet1 (ngetExprWord 0 xv) (fun (xw0 : NX) =>
          nbranch (nis (nshr xw0 (nc E_SCOPE_SHIFT)) 1) xv
            (nbranch (nnot (nand xw0 (nc E_TAG_MASK)))
              (nlet1 (nget OFF_E_A xv) (fun (xidx : NX) =>
                nbranch (nlt xidx fvCnt)
                  (nget OFF_FV_FRAME (nadd fvBase (nsub (nminus fvCnt 1) xidx)))
                  (nc 0)))
              (nc 0))))
        (nc 0))
  let smallAppFast :=
    nlet1 (leafResolve (nget OFF_E_B expr)) (fun (a0 : NX) =>
      nbranch (nlt (nc 0) a0)
        (nlet1 (nget OFF_E_A expr) (fun (f0 : NX) =>
          nlet1 (leafResolve f0) (fun (r0 : NX) =>
            nbranch (nlt (nc 0) r0)
              (ncall "tlean_k_rebuild" [nc 3, r0, a0, nc 0])
              (nbranch (nand (nlt (nminus f0 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f0) 3))
                (nlet1 (leafResolve (nget OFF_E_B f0)) (fun (a1 : NX) =>
                  nbranch (nlt (nc 0) a1)
                    (nlet1 (nget OFF_E_A f0) (fun (f1 : NX) =>
                      nlet1 (leafResolve f1) (fun (r1 : NX) =>
                        nbranch (nlt (nc 0) r1)
                          (nlet1 (ncall "tlean_k_rebuild" [nc 3, r1, a1, nc 0]) (fun (t1 : NX) =>
                            nbranch (nlt (nc 0) t1) (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                          (nbranch (nand (nlt (nminus f1 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f1) 3))
                            (nlet1 (leafResolve (nget OFF_E_B f1)) (fun (a2 : NX) =>
                              nbranch (nlt (nc 0) a2)
                                (nlet1 (nget OFF_E_A f1) (fun (f2 : NX) =>
                                  nlet1 (leafResolve f2) (fun (r2 : NX) =>
                                    nbranch (nlt (nc 0) r2)
                                      (nlet1 (ncall "tlean_k_rebuild" [nc 3, r2, a2, nc 0]) (fun (t2 : NX) =>
                                        nbranch (nlt (nc 0) t2)
                                          (nlet1 (ncall "tlean_k_rebuild" [nc 3, t2, a1, nc 0]) (fun (t1 : NX) =>
                                            nbranch (nlt (nc 0) t1)
                                              (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                                          (nc 0)))
                                      (nbranch (nand (nlt (nminus f2 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG f2) 3))
                                        (nlet1 (leafResolve (nget OFF_E_B f2)) (fun (a3 : NX) =>
                                          nbranch (nlt (nc 0) a3)
                                            (nlet1 (leafResolve (nget OFF_E_A f2)) (fun (r3 : NX) =>
                                              nbranch (nlt (nc 0) r3)
                                                (nlet1 (ncall "tlean_k_rebuild" [nc 3, r3, a3, nc 0]) (fun (t3 : NX) =>
                                                  nbranch (nlt (nc 0) t3)
                                                    (nlet1 (ncall "tlean_k_rebuild" [nc 3, t3, a2, nc 0]) (fun (t2 : NX) =>
                                                      nbranch (nlt (nc 0) t2)
                                                        (nlet1 (ncall "tlean_k_rebuild" [nc 3, t2, a1, nc 0]) (fun (t1 : NX) =>
                                                          nbranch (nlt (nc 0) t1)
                                                            (ncall "tlean_k_rebuild" [nc 3, t1, a0, nc 0]) (nc 0)))
                                                        (nc 0)))
                                                    (nc 0)))
                                                (nc 0)))
                                            (nc 0)))
                                        (nc 0)))))
                                (nc 0)))
                            (nc 0)))))
                    (nc 0)))
                (nc 0)))))
        (nc 0))
  let probeManyRoot :=
    nbranch (nlt (nc 0) mk)
      (nlet1 (nmul expr (nc 2654435761)) (fun (h0 : NX) =>
        nlet1 (nshl (nand (nxor h0 (nshr h0 (nc 16))) (nc MANY_MEMO_BUCKET_MASK)) (nc 2)) (fun (sl : NX) =>
          nlet1 (nget OFF_MANY_MEMO sl) (fun (w0 : NX) =>
            nlet1 (nget OFF_MANY_MEMO (ninc sl)) (fun (k0 : NX) =>
              nbranch (nand (neqv k0 mk) (neqv (nand w0 (nc 0xFF0000000FFFFFFF)) expr))
                (nand (nshr w0 (nc 28)) (nc 0x0FFFFFFF))
                (nlet1 (nget OFF_MANY_MEMO (nadd sl (nc 2))) (fun (w1 : NX) =>
                  nlet1 (nget OFF_MANY_MEMO (nadd sl (nc 3))) (fun (k1 : NX) =>
                    nbranch (nand (neqv k1 mk) (neqv (nand w1 (nc 0xFF0000000FFFFFFF)) expr))
                      (nand (nshr w1 (nc 28)) (nc 0x0FFFFFFF))
                      (nc 0)))))))))
      (nc 0)
  let slowBody := fun (sc : NX) =>
    nbranch (nor (nis fvCnt 1) (nis sc 2))
      (ncall "tlean_k_e_inst" [expr, nget OFF_FV_FRAME (nadd fvBase (nminus fvCnt 1)), nc 0, nc streamScopeDepth])
      (nlet1 probeManyRoot (fun (hit : NX) =>
        nbranch (nlt (nc 0) hit) hit
          (nlet1 (nbranch (nand (nlt (nc 2) sc) (nlt (nminus sc 1) fvCnt)) (nminus sc 1) fvCnt) (fun (eff : NX) =>
            nlet1 (nadd fvBase (nsub fvCnt eff)) (fun (srcBase : NX) =>
              nseq
                [ nloop "ofr_cp" ["cm","ci"] [nc 1, nc 0]
                    [ nseq [nput OFF_WORK_A (nv "ci") (nget OFF_FV_FRAME (nadd srcBase (nv "ci"))),
                            nlt (ninc (nv "ci")) eff]
                    , ninc (nv "ci") ] 1
                , ncall "tlean_k_e_many_work" [expr, eff, nc 0, nc streamScopeDepth, mk] ])))))
  nfunction "tlean_k_open_frame" ["expr", "fvBase", "fvCnt", "mk"]
    (nbranch (nand (nlt (nc 0) fvCnt) (nlt (nminus expr 1) (nc (E_CAP - 1))))
      (nlet1 (ngetExprWord 0 expr) (fun (ew0 : NX) =>
        nlet1 (nshr ew0 (nc E_SCOPE_SHIFT)) (fun (sc : NX) =>
          nbranch (nis sc 1) expr
            (nlet1 (nand ew0 (nc E_TAG_MASK)) (fun (tg : NX) =>
              nbranch (nnot tg)
                (nlet1 (nget OFF_E_A expr) (fun (idx : NX) =>
                  nbranch (nlt idx fvCnt)
                    (nget OFF_FV_FRAME (nadd fvBase (nsub (nminus fvCnt 1) idx)))
                    (ncall "tlean_k_rebuild" [nc 0, nsub idx fvCnt, nc 0, nc 0])))
                (nbranch (nis tg 3)
                  (nlet1 smallAppFast (fun (sf : NX) =>
                    nbranch (nlt (nc 0) sf) sf
                      (nbranch (nnot (nread K_ERR)) (slowBody sc) (nc 0))))
                  (slowBody sc)))))))
      expr)

/-- Positive-only raw `App` congruence peel + `tlean_k_open_fv` body comparison
    for `tlean_k_deq_binder_fv` (with FVars stored in `OFF_WORK_D[dBase .. dBase + cnt)`).
    Strips identical `fn` or `arg` subterms before opening; falls back to full `b1`/`b2`
    opening on mismatch so conversion remains 100% sound and complete. -/
private def kDeqOpenBodiesFn : MLIRFunc :=
  let b1 := nv "b1"
  let b2 := nv "b2"
  let dBase := nv "dBase"
  let cnt := nv "cnt"
  let fuel := nv "fuel"
  let openPair := fun (e1 : NX) (e2 : NX) =>
    nlet1 e1 (fun (x1 : NX) =>
      nlet1 e2 (fun (x2 : NX) =>
        nbranch (neqv x1 x2) (nc 1)
          (nlet1 (nbranch (nlt (nminus x1 1) (nc (E_CAP - 1)))
              (nshr (ngetExprWord 0 x1) (nc E_SCOPE_SHIFT)) (nc 1)) (fun (sc1 : NX) =>
            nlet1 (nbranch (nlt (nminus x2 1) (nc (E_CAP - 1)))
                (nshr (ngetExprWord 0 x2) (nc E_SCOPE_SHIFT)) (nc 1)) (fun (sc2 : NX) =>
              nlet1 (nbranch (nall [nlt (nc 1) cnt, nlt (nc 2) sc1, nlt (nc 2) sc2])
                  (nlet1 (ninc (nread K_MANY_ID)) (fun (dm1 : NX) =>
                    nseq [nset K_MANY_ID dm1, nadd (nc 4611686018427387904) dm1]))
                  (nc 0)) (fun (mk : NX) =>
                nlet1 (ncall "tlean_k_open_fv" [x1, dBase, cnt, mk]) (fun (ox1 : NX) =>
                  nlet1 (ncall "tlean_k_open_fv" [x2, dBase, cnt, mk]) (fun (ox2 : NX) =>
                    nbranch (neqv ox1 ox2) (nc 1)
                      (ncall "tlean_k_is_def_eq" [ox1, ox2, fuel])))))))))
  let peelStep := nseq
    [ nbind "f1" (nget OFF_E_A (nv "px1"))
    , nbind "a1" (nget OFF_E_B (nv "px1"))
    , nbind "f2" (nget OFF_E_A (nv "px2"))
    , nbind "a2" (nget OFF_E_B (nv "px2"))
    , nbind "sameF" (neqv (nv "f1") (nv "f2"))
    , nbind "sameA" (nand (nnot (nv "sameF")) (neqv (nv "a1") (nv "a2")))
    , nbind "stepped" (nor (nv "sameF") (nv "sameA"))
    , nbind "nx1" (nbranch (nv "sameF") (nv "a1") (nbranch (nv "sameA") (nv "f1") (nv "px1")))
    , nbind "nx2" (nbranch (nv "sameF") (nv "a2") (nbranch (nv "sameA") (nv "f2") (nv "px2")))
    , nbind "canMore" (nall [nv "stepped", nlt (nv "psteps") (nc 63),
        nnot (neqv (nv "nx1") (nv "nx2")),
        nlt (nminus (nv "nx1") 1) (nc (E_CAP - 1)),
        nlt (nminus (nv "nx2") 1) (nc (E_CAP - 1)),
        nis (nget OFF_E_TAG (nv "nx1")) 3,
        nis (nget OFF_E_TAG (nv "nx2")) 3])
    , nv "canMore" ]
  let canPeel := nall [nlt (nminus b1 1) (nc (E_CAP - 1)), nlt (nminus b2 1) (nc (E_CAP - 1)),
      nis (nget OFF_E_TAG b1) 3, nis (nget OFF_E_TAG b2) 3]
  nfunction "tlean_k_deq_open_bodies" ["b1", "b2", "dBase", "cnt", "fuel"]
    (nbranch (neqv b1 b2) (nc 1)
      (nbranch canPeel
        (nseq
          [ nbind "peelRes"
              (nloop "dpeel" ["pgo", "px1", "px2", "psteps", "pdid"]
                [nc 1, b1, b2, nc 0, nc 0]
                [peelStep, nv "nx1", nv "nx2", ninc (nv "psteps"), nor (nv "pdid") (nv "stepped")] 4)
          , nbranch (nv "peelRes")
              (nlet1 (openPair (loopValue "dpeel" 1) (loopValue "dpeel" 2)) (fun (fastEq : NX) =>
                nbranch (nis fastEq 1) (nc 1) (openPair b1 b2)))
              (openPair b1 b2) ])
        (openPair b1 b2)))

/-- Allocate a fresh unique epoch strictly greater than `K_TYPE_EPOCH` and `K_CTX_EPOCH`
    for 1-load direct-array `OFF_E_TY_CACHE[e]` memoization under an active FVar frame. -/
private def kBumpOpenEpoch : NX :=
  nlet1 (nread K_BINDER_NEXT) (fun (bn : NX) =>
    nlet1 (ninc bn) (fun (bn1 : NX) =>
      nbranch (nlt bn1 (nc typeMemoBase))
        (nseq [nset K_BINDER_NEXT bn1, bn1])
        (nc 0)))

/-- Allocate a shared `OFF_MANY_MEMO` key for an active FVar frame with `cnt > 1`
    (returns `0` when `cnt <= 1`, since 1-FVar openings use `OFF_EI_E`). -/
private def kBumpFrameMkey (cnt : NX) : NX :=
  nbranch (nlt (nc 1) cnt)
    (nlet1 (ninc (nread K_MANY_ID)) (fun (mid : NX) =>
      nseq [nset K_MANY_ID mid, nadd (nc 4611686018427387904) mid]))
    (nc 0)

/-- Outlined argument checker for zero-copy open spines (`tlean_k_infer_open_spine`
    and `tlean_k_check_open_spine`). Takes `argIdx` (`sp0 + rem - 1`) and `arrow`
    (`Pi(dom, cod)`):
    1. Canonical `FVar` (`tag == 11`) or monomorphic `Const` (`tag == 2, lv == 0`):
       2-load type lookup directly to `kCheckArgAgainstDom`.
    2. Canonical closed/already-opened args: `OFF_E_TY_CACHE` -> bidirectional
       `Lam`/`LetE` or `tlean_k_infer_type`.
    3. Lazy open compound args (`bit 63 == 1`):
       - Checks `cod` dependency via 1-load `OFF_BVAR0_CACHE` (backed by exact
         iterative-`Pi` `tlean_k_has_bvar0(cod, 0, 64)`).
       - If dependent (`1`): opens ONCE via `tlean_k_open_frame(..., K_CUR_FV_MKEY)`
         into `OFF_WORK_D[argIdx]` so all nested scopes share `K_TYPE_EPOCH` `OFF_E_TY_CACHE`.
       - If non-dependent (`0`, e.g. proofs, `casesOn`/`match`/`dite` branches): NEVER
         opened or materialized; checked zero-copy via `tlean_k_check_lam_open` /
         `tlean_k_check_let_open` / `tlean_k_check_open_spine` / `tlean_k_infer_open`. -/
private def kCheckOpenArgFn : MLIRFunc :=
  let argIdx := nv "argIdx"
  let arrow := nv "arrow"
  let binders := nv "binders"
  let curU := nv "curU"
  let openEp := nv "openEp"
  let budget := nv "budget"
  let dBase := ninc argIdx
  -- Returns inferred `actualTy` (`1..E_CAP-1`), `THUNK_BIT` if already checked
  -- bidirectionally (`ok == 1`), or `0` on failure. Single `kCheckArgAgainstDom`
  -- tail call keeps `_tlean_k_check_open_arg` ~2.5 KB instead of 12+ KB.
  let resolveCanon := fun (dom : NX) (ce : NX) =>
    nlet1 ce (fun (cExpr : NX) =>
      nlet1 (nlt (nminus cExpr 1) (nc (E_CAP - 1))) (fun (cInB : NX) =>
        nlet1 (nbranch cInB (ngetExprWord 0 cExpr) (nc 0)) (fun (cw0 : NX) =>
          nlet1 (nand cw0 (nc E_TAG_MASK)) (fun (ctg : NX) =>
            nbranch (nand cInB (nis ctg E_FVAR_TAG))
              (nget OFF_FVAR_TY (nget OFF_E_A cExpr))
              (nlet1
                (nbranch (nand cInB (nis ctg 2))
                  (nlet1 (nget OFF_E_A cExpr) (fun (cid : NX) =>
                    nbranch (nand (nnot (nget OFF_E_B cExpr)) (nlt cid (nc C_CAP)))
                      (nbranch (nnot (nget OFF_C_NPARAMS cid)) (nget OFF_C_TY cid) (nc 0))
                      (nc 0)))
                  (nc 0))
                (fun (monoTy : NX) =>
                  nbranch (nlt (nc 0) monoTy) monoTy
                    (nlet1 (nread K_ENEXT) (fun (lim : NX) =>
                      nlet1 (nread K_TYPE_EPOCH) (fun (ep : NX) =>
                        nlet1
                          (nbranch (nall [cInB, nnot (nread K_NO_TY_CACHE), nlt cExpr lim, nlt ep (nc typeMemoBase)])
                            (nlet1 (nget OFF_E_TY_CACHE cExpr) (fun (mw : NX) =>
                              nlet1 (nshr mw (nc 32)) (fun (st : NX) =>
                                nlet1 (nand mw (nc 4294967295)) (fun (mv : NX) =>
                                  nbranch (nall [nlt (nc 0) mv, nlt mv lim,
                                      nany [neqv st ep,
                                        nand (nis st 1) (nnot (nand cw0 (nc E_HAS_FVAR_FLAG))),
                                        nand (nlt (nc 0) openEp) (neqv st openEp)]])
                                    mv (nc 0)))))
                            (nc 0))
                          (fun (hit : NX) =>
                            nbranch (nlt (nc 0) hit) hit
                              (nbranch (nand cInB (nor (nis ctg 4) (nis ctg 6)))
                                (nlet1 (nbranch (nand (nnot binders) (nnot curU)) dom
                                    (kDischargeFused dom dBase binders curU)) (fun (expDom : NX) =>
                                  nbranch (nand (nlt (nc 0) expDom) (nnot (nread K_ERR)))
                                    (nbranch (ncall "tlean_k_check_open" [cExpr, expDom, nread K_FV_FRAME_SP, nc 0, openEp, budget])
                                      (nc THUNK_BIT) (nc 0))
                                    (nc 0)))
                                (ncall "tlean_k_infer_type" [cExpr, budget]))))))))))))
  let resolveNonDepRaw := fun (dom : NX) (rawE : NX) =>
    nlet1 rawE (fun (re : NX) =>
      nlet1 (nread K_ENEXT) (fun (lim : NX) =>
        nlet1 (nall [nlt (nc 0) openEp, nlt openEp (nc typeMemoBase),
            nnot (nread K_NO_TY_CACHE), nlt re lim]) (fun (canM : NX) =>
          nlet1
            (nbranch canM
              (nlet1 (nget OFF_E_TY_CACHE re) (fun (mw : NX) =>
                nlet1 (nand mw (nc 4294967295)) (fun (mv : NX) =>
                  nbranch (nall [neqv (nshr mw (nc 32)) openEp, nlt (nc 0) mv, nlt mv lim])
                    mv (nc 0))))
              (nc 0))
            (fun (hit : NX) =>
              nbranch (nlt (nc 0) hit) hit
                (nlet1 (nget OFF_E_TAG re) (fun (rtg : NX) =>
                  nlet1 (nall [nnot curU, nlt (nminus dom 1) (nc (E_CAP - 1)),
                      nis (nshr (ngetExprWord 0 dom) (nc E_SCOPE_SHIFT)) 1]) (fun (domCl : NX) =>
                    nbranch (nor (nis rtg 4) (nis rtg 6))
                      (nlet1 (nbranch (nand (nnot binders) (nnot curU)) dom
                          (kDischargeFused dom dBase binders curU)) (fun (expDom : NX) =>
                        nbranch (nand (nlt (nc 0) expDom) (nnot (nread K_ERR)))
                          (nlet1
                            (nbranch (nis rtg 4)
                              (ncall "tlean_k_check_lam_open" [re, expDom, nread K_CUR_FV_BASE, nread K_CUR_FV_CNT, budget])
                              (ncall "tlean_k_check_let_open" [re, expDom, nread K_CUR_FV_BASE, nread K_CUR_FV_CNT, openEp, budget]))
                            (fun (ok : NX) =>
                              nbranch (nis ok 1)
                                (nseq
                                  [ nbranch (nall [canM, nlt expDom (nread K_ENEXT), nnot (nread K_ERR)])
                                      (nput OFF_E_TY_CACHE re (nor (nshl openEp (nc 32)) expDom)) (nc 0)
                                  , nc THUNK_BIT ])
                                (nc 0)))
                          (nc 0)))
                      (nbranch (nall [nis rtg 3, domCl, nlt (nc 2) budget,
                          nlt (nread K_SPINE_SP) (nc WORK_CAP),
                          nlt (nminus (nget OFF_E_A re) 1) (nc (E_CAP - 1)),
                          nis (nget OFF_E_TAG (nget OFF_E_A re)) 3])
                        (nlet1 (ncall "tlean_k_check_open_spine"
                            [re, nread K_CUR_FV_BASE, nread K_CUR_FV_CNT, openEp, dom, budget]) (fun (ok : NX) =>
                          nbranch (nis ok 1)
                            (nseq
                              [ nbranch (nall [canM, nlt dom (nread K_ENEXT), nnot (nread K_ERR)])
                                  (nput OFF_E_TY_CACHE re (nor (nshl openEp (nc 32)) dom)) (nc 0)
                              , nc THUNK_BIT ])
                            (nc 0)))
                        (ncall "tlean_k_infer_open"
                            [re, nread K_CUR_FV_BASE, nread K_CUR_FV_CNT, openEp, budget])))))))))
  let hasBVar0Cached := fun (cod : NX) =>
    nlet1 cod (fun (c : NX) =>
      nbranch (nlt (nminus c 1) (nc (E_CAP - 1)))
        (nlet1 (ninfoLoadOrOver c) (fun (iw : NX) =>
          nbranch (nand iw (nc 1)) (nc 1)
            (nbranch (nnot (nand iw (nc INFO_OVER))) (nc 0)
              (nbranch (nis (nshr (ngetExprWord 0 c) (nc E_SCOPE_SHIFT)) 1)
                (nc 0)
                (nlet1 (nbranch (nlt c (nc E_SCRATCH_BASE)) (nc 1) (nadd (nread K_TYPE_EPOCH) (nc 2))) (fun (btag : NX) =>
                  nlet1 (nor (nshl btag (nc 31)) c) (fun (bkey : NX) =>
                    nlet1 (nand (nxor c (nshr c (nc 15))) (nc BVAR0_CACHE_MASK)) (fun (bsl : NX) =>
                      nlet1 (nget OFF_BVAR0_CACHE bsl) (fun (be : NX) =>
                        nbranch (neqv (nshr be (nc 1)) bkey)
                          (nand be (nc 1))
                          (nlet1 (nnot (ncall "tlean_k_has_bvar0" [c, nc 0, nc 6])) (fun (ans : NX) =>
                            nseq [nput OFF_BVAR0_CACHE bsl (nor (nshl bkey (nc 1)) ans), ans])))))))))))
        (nc 1))
  nfunction "tlean_k_check_open_arg" ["argIdx", "arrow", "binders", "curU", "openEp", "budget"]
    (nlet1 (nget OFF_E_A arrow) (fun (dom : NX) =>
      nlet1 (nget OFF_WORK_D argIdx) (fun (argSlot : NX) =>
        nlet1
          (nbranch (nlt (nc THUNK_MAX_CANON) argSlot)
            (nlet1 (nand argSlot (nc THUNK_MAX_CANON)) (fun (rawE : NX) =>
              nbranch (hasBVar0Cached (nget OFF_E_B arrow))
                (nlet1 (ncall "tlean_k_open_frame"
                    [rawE, nread K_CUR_FV_BASE, nread K_CUR_FV_CNT, nread K_CUR_FV_MKEY]) (fun (opened : NX) =>
                  nbranch (nand (nlt (nc 0) opened) (nnot (nread K_ERR)))
                    (nseq [nput OFF_WORK_D argIdx opened, resolveCanon dom opened])
                    (nc 0)))
                (resolveNonDepRaw dom rawE)))
            (resolveCanon dom argSlot))
          (fun (actual : NX) =>
            nbranch (neqv actual (nc THUNK_BIT)) (nc 1)
              (nbranch (nand (nlt (nc 0) actual) (nnot (nread K_ERR)))
                (kCheckArgAgainstDom actual dom dBase binders curU budget)
                (nc 0))))))

/-- Shared zero-copy open-spine checker/inferrer under active FVar frame
    `OFF_FV_FRAME[fvBase .. fvBase + fvCnt)` with `OFF_E_TY_CACHE` epoch `openEp`.
    Stores closed and bare-`BVar` args canonically in `OFF_WORK_D`, and tags open
    compound args with `THUNK_BIT` (bit 63) so unused/non-dependent proof arguments
    are NEVER copied or `rebuild`-interned. -/
private def kOpenSpineCore (isCheck : Bool) : MLIRFunc :=
  let rawV := nv "rawV"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let openEp := nv "openEp"
  let expected := nv "expected"
  let fuel := nv "fuel"
  let sp0 := nv "sp0"
  let size := nv "size"
  let budget := nv "budget"
  let rem := nv "remaining"
  let ty := nv "type"
  let pending := nv "pending"
  let uact := nv "uact"
  let visible := nv "visible"
  let binders := nv "binders"
  let curU := nv "curU"
  let arrow := nv "arrow"
  let maxSeenExpr :=
    nlet1 (nbranch (nlt (nc 2) fuel) (nminus fuel 2) (nc 0)) (fun (fLim : NX) =>
      nlet1 (nsub (nc (WORK_CAP - 1)) sp0) (fun (wLim : NX) =>
        nlet1 (nbranch (nlt fLim wLim) fLim wLim) (fun (lim0 : NX) =>
          nbranch (nlt lim0 (nc 127)) lim0 (nc 127))))
  let tagArg := fun (rawA : NX) =>
    nlet1 rawA (fun (av : NX) =>
      nbranch (nlt (nminus av 1) (nc (E_CAP - 1)))
        (nlet1 (ngetExprWord 0 av) (fun (aw0 : NX) =>
          nbranch (nis (nshr aw0 (nc E_SCOPE_SHIFT)) 1) av
            (nbranch (nnot (nand aw0 (nc E_TAG_MASK)))
              (nlet1 (nget OFF_E_A av) (fun (aidx : NX) =>
                nbranch (nlt aidx fvCnt)
                  (nget OFF_FV_FRAME (nadd fvBase (nsub (nminus fvCnt 1) aidx)))
                  (nor av (nc THUNK_BIT))))
              (nor av (nc THUNK_BIT)))))
        av)
  let gather := nloop "ounroll" ["more","current","seen"] [nc 1,rawV,nc 0]
    [ nseq
        [ nput OFF_WORK_D (nadd sp0 (nv "seen")) (tagArg (nget OFF_E_B (nv "current")))
        , nbind "parent" (nget OFF_E_A (nv "current"))
        , nand (nis (nget OFF_E_TAG (nv "parent")) 3) (nlt (nv "seen") (nv "maxSeen")) ]
    , nv "parent", ninc (nv "seen") ] 1
  let expose :=
    nlet1 (kDischargeFused ty (nadd sp0 rem) pending uact) (fun (tyD : NX) =>
      nbranch (nand (nlt (nc 0) tyD) (nnot (nread K_ERR)))
        (ncall "tlean_k_whnf" [tyD, nc 128])
        (nc 0))
  let step := nseq
    [ nbind "visible" (nis (nget OFF_E_TAG ty) 5)
    , nbind "binders" (nbranch visible pending (nc 0))
    , nbind "curU" (nbranch visible uact (nc 0))
    , nbind "arrow" (nbranch visible ty expose)
    , nbind "match"
        (nbranch (nand (nor visible (nis (nget OFF_E_TAG arrow) 5)) (nnot (nread K_ERR)))
          (ncall "tlean_k_check_open_arg"
            [nadd sp0 (nminus rem 1), arrow, binders, curU, openEp, budget])
          (nc 0))
    , nand (nv "match") (nlt (nc 1) rem) ]
  let check := nloop "oargs" ["checking","type","pending","remaining","uact"]
    [nv "initial",nv "initial",nc 0,size,nv "initU"]
    [step,nbranch (nv "match") (nget OFF_E_B arrow) (nc 0),ninc binders,nminus rem 1,curU] 1
  let resolveHead :=
    nlet1 (nv "rawHead") (fun (rh : NX) =>
      nbranch (nlt (nminus rh 1) (nc (E_CAP - 1)))
        (nlet1 (ngetExprWord 0 rh) (fun (rw0 : NX) =>
          nbranch (nis (nshr rw0 (nc E_SCOPE_SHIFT)) 1) rh
            (nbranch (nnot (nand rw0 (nc E_TAG_MASK)))
              (nlet1 (nget OFF_E_A rh) (fun (ridx : NX) =>
                nbranch (nlt ridx fvCnt)
                  (nget OFF_FV_FRAME (nadd fvBase (nsub (nminus fvCnt 1) ridx)))
                  (nc 0)))
              (nc 0))))
        (nc 0))
  let finalExpr :=
    if isCheck then
      nbranch (nand (nlt (nc 0) (nv "result")) (nnot (nread K_ERR)))
        (kCheckArgAgainstDom expected (nv "result") sp0 (loopValue "oargs" 2)
          (loopValue "oargs" 4) fuel)
        (nc 0)
    else
      nbranch (nand (nlt (nc 0) (nv "result")) (nnot (nread K_ERR)))
        (kDischargeFused (nv "result") sp0 (loopValue "oargs" 2)
          (loopValue "oargs" 4))
        (nc 0)
  let fastPath := nseq
    [ nbind "oldCurB" (nread K_CUR_FV_BASE)
    , nbind "oldCurC" (nread K_CUR_FV_CNT)
    , nset K_CUR_FV_BASE fvBase
    , nset K_CUR_FV_CNT fvCnt
    , nbind "maxSeen" maxSeenExpr
    , nbind "rawHead" gather
    , nbind "size" (loopValue "ounroll" 2)
    , nset K_SPINE_SP (nadd sp0 size)
    , nbind "head" resolveHead
    , nbind "hdIsCst" (nand (nlt (nc 0) (nv "head")) (nis (nget OFF_E_TAG (nv "head")) 2))
    , nbind "hdCid" (nbranch (nv "hdIsCst") (nget OFF_E_A (nv "head")) (nc 0))
    , nbind "hdLv" (nbranch (nv "hdIsCst") (nget OFF_E_B (nv "head")) (nc 0))
    , nbind "hdNp" (nbranch (nand (nv "hdIsCst") (nlt (nv "hdCid") (nc C_CAP)))
        (nget OFF_C_NPARAMS (nv "hdCid")) (nc 0))
    , nbind "hdDef" (nbranch (nand (nv "hdIsCst") (nlt (nv "hdCid") (nc C_CAP)))
        (nget OFF_C_DEF (nv "hdCid")) (nc 0))
    , nbind "hdFastOk" (kHeadFastOk (nv "hdIsCst") (nv "hdCid") (nv "hdLv") (nv "hdNp"))
    , nbind "hdCached" (nbranch (nand (nv "hdFastOk") (nlt (nc 0) (nv "hdLv")))
        (kLookupConstTyCache (nv "head")) (nc 0))
    , nbind "hdUseRaw" (nand (nv "hdFastOk")
        (nor (nnot (nv "hdLv")) (nand (nnot (nis (nv "hdDef") 4)) (nnot (nis (nv "hdDef") 6)))))
    , nbind "upList" (nbranch (nand (nv "hdFastOk") (nlt (nc 0) (nv "hdLv")))
        (nget OFF_C_UPARAMS (nv "hdCid")) (nc 0))
    , nbind "initial"
        (nbranch (nlt (nc 0) (nv "hdCached")) (nv "hdCached")
          (nbranch (nv "hdUseRaw") (nget OFF_C_TY (nv "hdCid"))
            (nbranch (nlt (nc 0) (nv "head"))
              (nbranch (nis (nget OFF_E_TAG (nv "head")) E_FVAR_TAG)
                (nget OFF_FVAR_TY (nget OFF_E_A (nv "head")))
                (ncall "tlean_k_infer_type" [nv "head", nsub fuel size]))
              (ncall "tlean_k_infer_open" [nv "rawHead", fvBase, fvCnt, openEp, nsub fuel size]))))
    , nbind "initU"
        (nbranch (nall [nnot (nv "hdCached"), nv "hdUseRaw", nlt (nc 0) (nv "hdLv"),
            nlt (nc 0) (nv "upList"), nlt (nminus (nv "initial") 1) (nc (E_CAP - 1))])
          (nbranch (nand (ngetExprWord 0 (nv "initial")) (nc E_HAS_UPARAM_FLAG))
            (nbranch (kIsIdUSubstFast (nv "hdNp") (nv "upList") (nv "hdLv")) (nc 0) (nv "head"))
            (nc 0))
          (nc 0))
    , nbind "result" check
    , nbind "outVal" finalExpr
    , nset K_SPINE_SP sp0
    , nset K_CUR_FV_BASE (nv "oldCurB")
    , nset K_CUR_FV_CNT (nv "oldCurC")
    , if isCheck then nand (nv "outVal") (nnot (nread K_ERR)) else nv "outVal" ]
  if isCheck then
    nfunction "tlean_k_check_open_spine" ["rawV","fvBase","fvCnt","openEp","expected","fuel"]
      (nseq
        [ nbind "sp0" (nread K_SPINE_SP)
        , nbind "budget" (nminus fuel 1)
        , nbranch (nand (nlt sp0 (nc WORK_CAP)) (nlt (nc 2) fuel)) fastPath (nc 0) ])
  else
    nfunction "tlean_k_infer_open_spine" ["rawV","fvBase","fvCnt","openEp","fuel"]
      (nseq
        [ nbind "sp0" (nread K_SPINE_SP)
        , nbind "budget" (nminus fuel 1)
        , nbranch (nand (nlt sp0 (nc WORK_CAP)) (nlt (nc 2) fuel)) fastPath (nc 0) ])

private def kCheckOpenSpine : MLIRFunc := kOpenSpineCore true
private def kInferOpenSpine : MLIRFunc := kOpenSpineCore false

/-- Zero-copy `Lam` telescope type inference under `OFF_FV_FRAME[fvBase .. fvBase + fvCnt)`.
    Works for both top-level (`fvCnt == 0`, called from `tlean_k_infer_lam_fv`) and nested
    `Lam`s (`fvCnt > 0`, called from `tlean_k_infer_open`). Pushes new FVars contiguously onto
    `OFF_FV_FRAME[fvBase + fvCnt ..)` without ever copying or rebuilding the `Lam` body. -/
private def kInferLamOpenFn : MLIRFunc :=
  let e := nv "e"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let fuel := nv "fuel"
  let sp0 := nv "sp0"
  let fd0 := nv "fd0"
  let canStep := fun (cur : NX) (cnt : NX) (f : NX) =>
    nall
      [ nlt (nc 1) f
      , nlt (nminus cur 1) (nc (E_CAP - 1))
      , nis (nget OFF_E_TAG cur) 4
      , nlt (nadd (nadd fvBase fvCnt) cnt) (nc FV_FRAME_CAP)
      , nlt (nadd fvCnt cnt) (nc WORK_CAP)
      , nlt (nadd sp0 (nshl (ninc cnt) (nc 1))) (nc WORK_CAP) ]
  let peelStep := nseq
    [ nbind "domRaw" (nget OFF_E_A (nv "lcur"))
    , nbind "totCnt" (nadd fvCnt (nv "lcnt"))
    , nbind "domOpen" (nbranch (nlt (nc 0) (nv "totCnt"))
        (ncall "tlean_k_open_frame" [nv "domRaw", fvBase, nv "totCnt",
          nbranch (nnot (nv "lcnt")) (nv "oldCurMk") (nc 0)])
        (nv "domRaw"))
    , nbind "dTy" (ncall "tlean_k_infer_type" [nv "domOpen", nminus (nv "lf") 1])
    , nbind "dWh" (nbranch (nand (nlt (nc 0) (nv "dTy")) (nis (nget OFF_E_TAG (nv "dTy")) 1))
        (nv "dTy")
        (nbranch (nlt (nc 0) (nv "dTy")) (ncall "tlean_k_whnf" [nv "dTy", nc 128]) (nc 0)))
    , nbind "dOk" (nall [nlt (nc 0) (nv "dTy"), nis (nget OFF_E_TAG (nv "dWh")) 1, nnot (nread K_ERR)])
    , nbind "fv" (nbranch (nv "dOk") (ncall "tlean_k_mint_fvar" [nv "domOpen", nc 0]) (nc 0))
    , nbind "stepOk" (nand (nv "dOk") (nlt (nc 0) (nv "fv")))
    , nbind "lcnt1" (ninc (nv "lcnt"))
    , nbranch (nv "stepOk")
        (nseq
          [ nput OFF_FV_FRAME (nadd (nadd fvBase fvCnt) (nv "lcnt")) (nv "fv")
          , nput OFF_WORK_D (nadd sp0 (nshl (nv "lcnt") (nc 1))) (nv "lcur")
          , nput OFF_WORK_D (ninc (nadd sp0 (nshl (nv "lcnt") (nc 1)))) (nv "domOpen")
          , nset K_FV_FRAME_SP (nadd (nadd fvBase fvCnt) (nv "lcnt1"))
          , nset K_SPINE_SP (nadd sp0 (nshl (nv "lcnt1") (nc 1)))
          , nset K_FVAR_DEPTH (nadd fd0 (nv "lcnt1")) ])
        (nc 0)
    , nbind "ncur" (nbranch (nv "stepOk") (nget OFF_E_B (nv "lcur")) (nv "lcur"))
    , nbind "ncnt" (nbranch (nv "stepOk") (nv "lcnt1") (nv "lcnt"))
    , nbind "nf" (nbranch (nv "stepOk") (nminus (nv "lf") 1) (nv "lf"))
    , nand (nv "stepOk") (canStep (nv "ncur") (nv "ncnt") (nv "nf")) ]
  let absInner := fun (lbl : String) (vM : String) (vI : String) (expr : NX) (k : NX) =>
    nlet1 expr (fun (ev : NX) =>
      nlet1 k (fun (kv : NX) =>
        nbranch (nnot (nand (ngetExprWord 0 ev) (nc E_HAS_FVAR_FLAG))) ev
          (nbranch (nis kv 1)
            (ncall "tlean_k_abstract1" [ev, nget OFF_FV_FRAME (nadd fvBase fvCnt), nc 0, nc streamScopeDepth])
            (nseq
              [ nloop lbl [vM, vI] [nc 1, nc 0]
                  [ nseq [nput OFF_WORK_A (nv vI) (nget OFF_FV_FRAME (nadd (nadd fvBase fvCnt) (nv vI))),
                          nlt (ninc (nv vI)) kv]
                  , ninc (nv vI) ] 1
              , ncall "tlean_k_abstract_many" [ev, kv, nc 0, nc streamScopeDepth, nc 0] ]))))
  let rebStep := nseq
    [ nbind "ridx" (nminus (nv "ri") 1)
    , nbind "rslot" (nadd sp0 (nshl (nv "ridx") (nc 1)))
    , nbind "lnode" (nget OFF_WORK_D (nv "rslot"))
    , nbind "rdom" (nget OFF_E_A (nv "lnode"))
    , nbind "rbi" (nget OFF_E_C (nv "lnode"))
    , nbind "rdomSc" (nshr (ngetExprWord 0 (nv "rdom")) (nc E_SCOPE_SHIFT))
    , nbind "piDom"
        (nbranch (nor (nnot fvCnt) (nnot (nlt (ninc (nv "ridx")) (nv "rdomSc"))))
          (nv "rdom")
          (nbranch (nnot (nv "ridx"))
            (nget OFF_WORK_D (ninc (nv "rslot")))
            (absInner "ilo_cp_d" "cmd" "cid" (nget OFF_WORK_D (ninc (nv "rslot"))) (nv "ridx"))))
    , nbind "nacc" (ncall "tlean_k_rebuild" [nc 5, nv "piDom", nv "racc", nv "rbi"])
    , nlt (nc 0) (nv "ridx") ]
  nfunction "tlean_k_infer_lam_open" ["e", "fvBase", "fvCnt", "fuel"]
    (nseq
      [ nbind "sp0" (nread K_SPINE_SP)
      , nbind "fd0" (nread K_FVAR_DEPTH)
      , nbind "oldCurB" (nread K_CUR_FV_BASE)
      , nbind "oldCurC" (nread K_CUR_FV_CNT)
      , nbind "oldCurMk" (nread K_CUR_FV_MKEY)
      , nbind "peelOk"
          (nloop "ilo_peel" ["go", "lcur", "lcnt", "lok", "lf"]
            [canStep e (nc 0) fuel, e, nc 0, nc 1, fuel]
            [peelStep, nv "ncur", nv "ncnt", nv "stepOk", nv "nf"] 3)
      , nbind "endBody" (loopValue "ilo_peel" 1)
      , nbind "endCnt" (loopValue "ilo_peel" 2)
      , nbind "endF" (loopValue "ilo_peel" 4)
      , nbind "res"
          (nbranch (nall [nv "peelOk", nlt (nc 0) (nv "endCnt"), nnot (nread K_ERR)])
            (nseq
              [ nbind "totCnt" (nadd fvCnt (nv "endCnt"))
              , nbind "frameMk" (kBumpFrameMkey (nv "totCnt"))
              , nset K_CUR_FV_BASE fvBase
              , nset K_CUR_FV_CNT (nv "totCnt")
              , nset K_CUR_FV_MKEY (nv "frameMk")
              , nbind "innerEp" kBumpOpenEpoch
              , nbind "tbod" (ncall "tlean_k_infer_open" [nv "endBody", fvBase, nv "totCnt", nv "innerEp", nv "endF"])
              , nset K_FVAR_DEPTH fd0
              , nset K_FV_FRAME_SP (nadd fvBase fvCnt)
              , nset K_CUR_FV_BASE (nv "oldCurB")
              , nset K_CUR_FV_CNT (nv "oldCurC")
              , nset K_CUR_FV_MKEY (nv "oldCurMk")
              , nbranch (nand (nlt (nc 0) (nv "tbod")) (nnot (nread K_ERR)))
                  (nseq
                    [ nbind "tbodAbs" (absInner "ilo_cp_b" "cmb" "cib" (nv "tbod") (nv "endCnt"))
                    , nloop "ilo_reb" ["rgo", "ri", "racc"]
                        [nc 1, nv "endCnt", nv "tbodAbs"]
                        [rebStep, nv "ridx", nv "nacc"] 2 ])
                  (nc 0) ])
            (nc 0))
      , nset K_FVAR_DEPTH fd0
      , nset K_FV_FRAME_SP (nadd fvBase fvCnt)
      , nset K_CUR_FV_BASE (nv "oldCurB")
      , nset K_CUR_FV_CNT (nv "oldCurC")
      , nset K_CUR_FV_MKEY (nv "oldCurMk")
      , nset K_SPINE_SP sp0
      , nv "res" ])

/-- Zero-copy `Pi` telescope type inference under `OFF_FV_FRAME[fvBase .. fvBase + fvCnt)`. -/
private def kInferPiOpenFn : MLIRFunc :=
  let e := nv "e"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let fuel := nv "fuel"
  let sp0 := nv "sp0"
  let fd0 := nv "fd0"
  let canStep := fun (cur : NX) (cnt : NX) (f : NX) =>
    nall
      [ nlt (nc 1) f
      , nlt (nminus cur 1) (nc (E_CAP - 1))
      , nis (nget OFF_E_TAG cur) 5
      , nlt (nadd (nadd fvBase fvCnt) cnt) (nc FV_FRAME_CAP)
      , nlt (nadd fvCnt cnt) (nc WORK_CAP)
      , nlt (nadd sp0 (ninc cnt)) (nc WORK_CAP) ]
  let peelStep := nseq
    [ nbind "domRaw" (nget OFF_E_A (nv "pcur"))
    , nbind "totCnt" (nadd fvCnt (nv "pcnt"))
    , nbind "domOpen" (nbranch (nlt (nc 0) (nv "totCnt"))
        (ncall "tlean_k_open_frame" [nv "domRaw", fvBase, nv "totCnt",
          nbranch (nnot (nv "pcnt")) (nv "oldCurMk") (nc 0)])
        (nv "domRaw"))
    , nbind "dTy" (ncall "tlean_k_infer_type" [nv "domOpen", nminus (nv "pf") 1])
    , nbind "dWh" (nbranch (nand (nlt (nc 0) (nv "dTy")) (nis (nget OFF_E_TAG (nv "dTy")) 1))
        (nv "dTy")
        (nbranch (nlt (nc 0) (nv "dTy")) (ncall "tlean_k_whnf" [nv "dTy", nc 128]) (nc 0)))
    , nbind "dOk" (nall [nlt (nc 0) (nv "dTy"), nis (nget OFF_E_TAG (nv "dWh")) 1, nnot (nread K_ERR)])
    , nbind "fv" (nbranch (nv "dOk") (ncall "tlean_k_mint_fvar" [nv "domOpen", nc 0]) (nc 0))
    , nbind "stepOk" (nand (nv "dOk") (nlt (nc 0) (nv "fv")))
    , nbind "pcnt1" (ninc (nv "pcnt"))
    , nbranch (nv "stepOk")
        (nseq
          [ nput OFF_FV_FRAME (nadd (nadd fvBase fvCnt) (nv "pcnt")) (nv "fv")
          , nput OFF_WORK_D (nadd sp0 (nv "pcnt")) (nget OFF_E_A (nv "dWh"))
          , nset K_FV_FRAME_SP (nadd (nadd fvBase fvCnt) (nv "pcnt1"))
          , nset K_SPINE_SP (nadd sp0 (nv "pcnt1"))
          , nset K_FVAR_DEPTH (nadd fd0 (nv "pcnt1")) ])
        (nc 0)
    , nbind "ncur" (nbranch (nv "stepOk") (nget OFF_E_B (nv "pcur")) (nv "pcur"))
    , nbind "ncnt" (nbranch (nv "stepOk") (nv "pcnt1") (nv "pcnt"))
    , nbind "nf" (nbranch (nv "stepOk") (nminus (nv "pf") 1) (nv "pf"))
    , nand (nv "stepOk") (canStep (nv "ncur") (nv "ncnt") (nv "nf")) ]
  let foldStep := nseq
    [ nbind "fi1" (nminus (nv "fi") 1)
    , nbind "ui" (nget OFF_WORK_D (nadd sp0 (nv "fi1")))
    , nbind "nu" (ncall "tlean_k_pi_level" [nv "ui", nv "uacc"])
    , nlt (nc 0) (nv "fi1") ]
  nfunction "tlean_k_infer_pi_open" ["e", "fvBase", "fvCnt", "fuel"]
    (nseq
      [ nbind "sp0" (nread K_SPINE_SP)
      , nbind "fd0" (nread K_FVAR_DEPTH)
      , nbind "oldCurB" (nread K_CUR_FV_BASE)
      , nbind "oldCurC" (nread K_CUR_FV_CNT)
      , nbind "oldCurMk" (nread K_CUR_FV_MKEY)
      , nbind "peelOk"
          (nloop "ipo_peel" ["go", "pcur", "pcnt", "pok", "pf"]
            [canStep e (nc 0) fuel, e, nc 0, nc 1, fuel]
            [peelStep, nv "ncur", nv "ncnt", nv "stepOk", nv "nf"] 3)
      , nbind "endBody" (loopValue "ipo_peel" 1)
      , nbind "endCnt" (loopValue "ipo_peel" 2)
      , nbind "endF" (loopValue "ipo_peel" 4)
      , nbind "res"
          (nbranch (nall [nv "peelOk", nlt (nc 0) (nv "endCnt"), nnot (nread K_ERR)])
            (nseq
              [ nbind "totCnt" (nadd fvCnt (nv "endCnt"))
              , nbind "frameMk" (kBumpFrameMkey (nv "totCnt"))
              , nset K_CUR_FV_BASE fvBase
              , nset K_CUR_FV_CNT (nv "totCnt")
              , nset K_CUR_FV_MKEY (nv "frameMk")
              , nbind "innerEp" kBumpOpenEpoch
              , nbind "pbod" (ncall "tlean_k_infer_open" [nv "endBody", fvBase, nv "totCnt", nv "innerEp", nv "endF"])
              , nbind "pbodW" (nbranch (nand (nlt (nc 0) (nv "pbod")) (nis (nget OFF_E_TAG (nv "pbod")) 1))
                  (nv "pbod")
                  (nbranch (nlt (nc 0) (nv "pbod")) (ncall "tlean_k_whnf" [nv "pbod", nc 128]) (nc 0)))
              , nset K_FVAR_DEPTH fd0
              , nset K_FV_FRAME_SP (nadd fvBase fvCnt)
              , nset K_CUR_FV_BASE (nv "oldCurB")
              , nset K_CUR_FV_CNT (nv "oldCurC")
              , nset K_CUR_FV_MKEY (nv "oldCurMk")
              , nbranch (nall [nlt (nc 0) (nv "pbod"), nis (nget OFF_E_TAG (nv "pbodW")) 1, nnot (nread K_ERR)])
                  (nseq
                    [ nbind "uFin"
                        (nloop "ipo_lvl" ["fgo", "fi", "uacc"]
                          [nc 1, nv "endCnt", nget OFF_E_A (nv "pbodW")]
                          [foldStep, nv "fi1", nv "nu"] 2)
                    , ncall "tlean_k_rebuild" [nc 1, nv "uFin", nc 0, nc 0] ])
                  (nc 0) ])
            (nc 0))
      , nset K_FVAR_DEPTH fd0
      , nset K_FV_FRAME_SP (nadd fvBase fvCnt)
      , nset K_CUR_FV_BASE (nv "oldCurB")
      , nset K_CUR_FV_CNT (nv "oldCurC")
      , nset K_CUR_FV_MKEY (nv "oldCurMk")
      , nset K_SPINE_SP sp0
      , nv "res" ])

/-- Zero-copy `LetE` body type inference for top-level `lowerInferLetFv` (`fvCnt == 0`). -/
private def kInferLetBodyOpenFn : MLIRFunc :=
  let body := nv "body"
  let fvLet := nv "fvLet"
  let valOpen := nv "valOpen"
  let fuel := nv "fuel"
  nfunction "tlean_k_infer_let_body_open" ["body", "fvLet", "valOpen", "fuel"]
    (nseq
      [ nbind "fvBase" (nread K_FV_FRAME_SP)
      , nbind "fd0" (nread K_FVAR_DEPTH)
      , nbind "oldCurB" (nread K_CUR_FV_BASE)
      , nbind "oldCurC" (nread K_CUR_FV_CNT)
      , nbind "oldCurMk" (nread K_CUR_FV_MKEY)
      , nbranch (nlt (nv "fvBase") (nc FV_FRAME_CAP))
          (nseq
            [ nput OFF_FV_FRAME (nv "fvBase") fvLet
            , nset K_FV_FRAME_SP (ninc (nv "fvBase"))
            , nset K_FVAR_DEPTH (ninc (nv "fd0"))
            , nset K_CUR_FV_BASE (nv "fvBase")
            , nset K_CUR_FV_CNT (nc 1)
            , nset K_CUR_FV_MKEY (nc 0)
            , nbind "innerEp" kBumpOpenEpoch
            , nbind "tbod" (ncall "tlean_k_infer_open" [body, nv "fvBase", nc 1, nv "innerEp", fuel])
            , nset K_FV_FRAME_SP (nv "fvBase")
            , nset K_FVAR_DEPTH (nv "fd0")
            , nset K_CUR_FV_BASE (nv "oldCurB")
            , nset K_CUR_FV_CNT (nv "oldCurC")
            , nset K_CUR_FV_MKEY (nv "oldCurMk")
            , nbranch (nand (nlt (nc 0) (nv "tbod")) (nnot (nread K_ERR)))
                (nbranch (nnot (nand (ngetExprWord 0 (nv "tbod")) (nc E_HAS_FVAR_FLAG)))
                  (nv "tbod")
                  (nlet1 (ncall "tlean_k_abstract1" [nv "tbod", fvLet, nc 0, nc streamScopeDepth]) (fun (absT : NX) =>
                    ncall "tlean_k_e_inst" [absT, valOpen, nc 0, nc streamScopeDepth])))
                (nc 0) ])
          (nc 0) ])

/-- Outlined zero-copy `LetE` type inference under `OFF_FV_FRAME[fvBase .. fvBase + fvCnt)`. -/
private def kInferLetOpenFn : MLIRFunc :=
  let e := nv "e"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let openEp := nv "openEp"
  let fuel := nv "fuel"
  nfunction "tlean_k_infer_let_open" ["e", "fvBase", "fvCnt", "openEp", "fuel"]
    (nseq
      [ nbind "f1" (nminus fuel 1)
      , nbind "a" (nget OFF_E_A e)
      , nbind "b" (nget OFF_E_B e)
      , nbind "c" (nget OFF_E_C e)
      , nbind "curMk" (nread K_CUR_FV_MKEY)
      , nbind "tyOpen" (ncall "tlean_k_open_frame" [nv "a", fvBase, fvCnt, nv "curMk"])
      , nbind "lty" (ncall "tlean_k_infer_type" [nv "tyOpen", nv "f1"])
      , nbind "ltyw" (nbranch (nand (nlt (nc 0) (nv "lty")) (nis (nget OFF_E_TAG (nv "lty")) 1))
          (nv "lty")
          (nbranch (nlt (nc 0) (nv "lty")) (ncall "tlean_k_whnf" [nv "lty", nc 128]) (nc 0)))
      , nbind "tyOk" (nall [nlt (nc 0) (nv "lty"), nis (nget OFF_E_TAG (nv "ltyw")) 1, nnot (nread K_ERR)])
      , nbind "valOpen" (nbranch (nv "tyOk")
          (ncall "tlean_k_open_frame" [nv "b", fvBase, fvCnt, nv "curMk"]) (nc 0))
      , nbind "valOk" (nbranch (nand (nlt (nc 0) (nv "valOpen")) (nnot (nread K_ERR)))
          (ncall "tlean_k_check_open" [nv "valOpen", nv "tyOpen", nread K_FV_FRAME_SP, nc 0, openEp, nv "f1"])
          (nc 0))
      , nbranch (nall [nv "valOk", nnot (nread K_ERR),
          nlt (nadd fvBase fvCnt) (nc FV_FRAME_CAP), nlt fvCnt (nc WORK_CAP)])
          (nseq
            [ nbind "fv" (ncall "tlean_k_mint_fvar" [nv "tyOpen", nv "valOpen"])
            , nbranch (nlt (nc 0) (nv "fv"))
                (nseq
                  [ nbind "fd0" (nread K_FVAR_DEPTH)
                  , nbind "oldCurB" (nread K_CUR_FV_BASE)
                  , nbind "oldCurC" (nread K_CUR_FV_CNT)
                  , nbind "cnt1" (ninc fvCnt)
                  , nbind "frameMk" (kBumpFrameMkey (nv "cnt1"))
                  , nput OFF_FV_FRAME (nadd fvBase fvCnt) (nv "fv")
                  , nset K_FV_FRAME_SP (nadd fvBase (nv "cnt1"))
                  , nset K_FVAR_DEPTH (ninc (nv "fd0"))
                  , nset K_CUR_FV_BASE fvBase
                  , nset K_CUR_FV_CNT (nv "cnt1")
                  , nset K_CUR_FV_MKEY (nv "frameMk")
                  , nbind "innerEp" kBumpOpenEpoch
                  , nbind "tbod" (ncall "tlean_k_infer_open" [nv "c", fvBase, nv "cnt1", nv "innerEp", nv "f1"])
                  , nset K_FV_FRAME_SP (nadd fvBase fvCnt)
                  , nset K_FVAR_DEPTH (nv "fd0")
                  , nset K_CUR_FV_BASE (nv "oldCurB")
                  , nset K_CUR_FV_CNT (nv "oldCurC")
                  , nset K_CUR_FV_MKEY (nv "curMk")
                  , nbranch (nand (nlt (nc 0) (nv "tbod")) (nnot (nread K_ERR)))
                      (nbranch (nnot (nand (ngetExprWord 0 (nv "tbod")) (nc E_HAS_FVAR_FLAG)))
                        (nv "tbod")
                        (nlet1 (ncall "tlean_k_abstract1" [nv "tbod", nv "fv", nc 0, nc streamScopeDepth]) (fun (absT : NX) =>
                          ncall "tlean_k_e_inst" [absT, nv "valOpen", nc 0, nc streamScopeDepth])))
                      (nc 0) ])
                (nc 0) ])
          (nc 0) ])

/-- Outlined zero-copy `Proj` type inference under `OFF_FV_FRAME[fvBase .. fvBase + fvCnt)`.
    Never materializes the projected struct `c` unless the field type is dependent (`b > 0`
    and `scopeCode(pinstRes) > 1`). -/
private def kInferProjOpenFn : MLIRFunc :=
  let e := nv "e"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let openEp := nv "openEp"
  let fuel := nv "fuel"
  let pspStep := nseq
    [ nput OFF_WORK_A (nv "pcnt") (nget OFF_E_B (nv "pcur"))
    , nbind "pfn" (nget OFF_E_A (nv "pcur"))
    , nbind "pcnt1" (ninc (nv "pcnt"))
    , nand (nis (nget OFF_E_TAG (nv "pfn")) 3) (nlt (nv "pcnt1") (nc projectionParamCapacity)) ]
  let pinstStep := nseq
    [ nbind "kidx" (nminus (nv "pi") 1)
    , nbind "parg" (nget OFF_WORK_A (nv "kidx"))
    , nbind "npfty" (ncall "tlean_k_e_inst" [nv "pfty", nv "parg", nadd (nv "b") (nv "kidx"), nc streamTermDepth])
    , nlt (nc 0) (nv "kidx") ]
  let pjinstStep := nseq
    [ nbind "pji" (nsub (nminus (nv "b") 1) (nv "pj"))
    , nbind "pje" (ncall "tlean_k_rebuild" [nc 9, nv "a", nv "pj", nv "cOpen"])
    , nbind "npjfty" (ncall "tlean_k_e_inst" [nv "pjfty", nv "pje", nv "pji", nc streamTermDepth])
    , nlt (ninc (nv "pj")) (nv "b") ]
  nfunction "tlean_k_infer_proj_open" ["e", "fvBase", "fvCnt", "openEp", "fuel"]
    (nseq
      [ nbind "f1" (nminus fuel 1)
      , nbind "a" (nget OFF_E_A e)
      , nbind "b" (nget OFF_E_B e)
      , nbind "c" (nget OFF_E_C e)
      , nbind "ts" (ncall "tlean_k_infer_open" [nv "c", fvBase, fvCnt, openEp, nv "f1"])
      , nbranch (nall [nlt (nc 0) (nv "ts"), nlt (nv "a") (nc C_CAP), nnot (nread K_ERR)])
          (nseq
            [ nbind "tsw" (ncall "tlean_k_whnf" [nv "ts", nc 128])
            , nbind "hd" (nloop "opsp" ["go", "pcur", "pcnt"]
                [nand (nlt (nminus (nv "tsw") 1) (nc (E_CAP - 1))) (nis (nget OFF_E_TAG (nv "tsw")) 3),
                 nv "tsw", nc 0]
                [pspStep, nv "pfn", nv "pcnt1"] 1)
            , nbind "pcntFin" (loopValue "opsp" 2)
            , nbind "isSt" (nget OFF_C_STRUCT (nv "a"))
            , nbind "sflds" (nget OFF_C_SFIELDS (nv "a"))
            , nbind "sprop" (nget OFF_C_ISPROP (nv "a"))
            , nbind "indNp" (nget OFF_C_IND_NP (nv "a"))
            , nbind "uparms" (nget OFF_C_UPARAMS (nv "a"))
            , nbind "nflds" (ncall "tlean_k_pool_len" [nv "sflds"])
            , nbind "fty" (ncall "tlean_k_pool_nth" [nv "sflds", nv "b"])
            , nbind "pjOk" (nall [nis (nv "isSt") 1, nlt (nv "b") (nv "nflds"), nlt (nc 0) (nv "fty"),
                nlt (nminus (nv "hd") 1) (nc (E_CAP - 1)), nis (nget OFF_E_TAG (nv "hd")) 2,
                neqv (nget OFF_E_A (nv "hd")) (nv "a"), neqv (nv "pcntFin") (nv "indNp")])
            , nbranch (nv "pjOk")
                (nseq
                  [ nbind "ftySub" (ncall "tlean_k_e_subst_u"
                      [nv "fty", nv "uparms", nget OFF_E_B (nv "hd"), nc streamTermDepth])
                  , nbind "afterP" (nloop "opinst" ["go", "pi", "pfty"]
                      [nlt (nc 0) (nv "pcntFin"), nv "pcntFin", nv "ftySub"]
                      [pinstStep, nv "kidx", nv "npfty"] 2)
                  , nbind "needDepFld" (nall [nlt (nc 0) (nv "b"),
                      nlt (nminus (nv "afterP") 1) (nc (E_CAP - 1)),
                      nnot (nis (nshr (ngetExprWord 0 (nv "afterP")) (nc E_SCOPE_SHIFT)) 1)])
                  , nbind "afterJ"
                      (nbranch (nv "needDepFld")
                        (nseq
                          [ nbind "cOpen" (ncall "tlean_k_open_frame" [nv "c", fvBase, fvCnt, nread K_CUR_FV_MKEY])
                          , nloop "opjinst" ["go", "pj", "pjfty"]
                              [nc 1, nc 0, nv "afterP"]
                              [pjinstStep, ninc (nv "pj"), nv "npjfty"] 2 ])
                        (nv "afterP"))
                  , nbranch (nnot (nv "sprop")) (nv "afterJ")
                      (nseq
                        [ nbind "ftys" (ncall "tlean_k_infer_type" [nv "afterJ", nv "f1"])
                        , nbind "ftysw" (nbranch (nand (nlt (nc 0) (nv "ftys")) (nis (nget OFF_E_TAG (nv "ftys")) 1))
                            (nv "ftys")
                            (nbranch (nlt (nc 0) (nv "ftys")) (ncall "tlean_k_whnf" [nv "ftys", nc 128]) (nc 0)))
                        , nbranch (nall [nlt (nc 0) (nv "ftys"), nis (nget OFF_E_TAG (nv "ftysw")) 1,
                            nis (ncall "tlean_k_u_is_zero" [nget OFF_E_A (nv "ftysw"), nc 32]) 1])
                            (nv "afterJ") (nc 0) ]) ])
                (nc 0) ])
          (nc 0) ])

/-- Zero-copy type inference for raw un-opened expression `e` under active FVar frame
    `OFF_FV_FRAME[fvBase .. fvBase + fvCnt)` with 1-load direct-array `OFF_E_TY_CACHE[e]`
    memoization under `openEp`. Closed subterms (`scopeCode == 1`) bypass the frame and
    hit `K_TYPE_EPOCH`/`stamp == 1`; `BVar` resolves to `OFF_FVAR_TY` in O(1). -/
private def kInferOpenFn : MLIRFunc :=
  let e := nv "e"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let openEp := nv "openEp"
  let fuel := nv "fuel"
  let closedHitOrInfer :=
    nlet1 (nread K_ENEXT) (fun (lim : NX) =>
      nlet1 (nread K_TYPE_EPOCH) (fun (ep : NX) =>
        nlet1
          (nbranch (nall [nnot (nread K_NO_TY_CACHE), nlt e lim, nlt ep (nc typeMemoBase)])
            (nlet1 (nget OFF_E_TY_CACHE e) (fun (w : NX) =>
              nlet1 (nshr w (nc 32)) (fun (st : NX) =>
                nlet1 (nand w (nc 4294967295)) (fun (v : NX) =>
                  nbranch (nall [nlt (nc 0) v, nlt v lim,
                      nor (neqv st ep) (nand (nis st 1) (nnot (nand (nv "w0") (nc E_HAS_FVAR_FLAG))))])
                    v (nc 0)))))
            (nc 0))
          (fun (hit : NX) =>
            nbranch (nlt (nc 0) hit) hit (ncall "tlean_k_infer_type" [e, fuel]))))
  let openDispatch :=
    nseq
      [ nbind "f1" (nminus fuel 1)
      , nbranch (nis (nv "tg") 3)
          (nlet1 (nget OFF_E_A e) (fun (a : NX) =>
            nbranch (nall [nlt (nc 0) (nread K_EXPORT_MASK), nlt (nc 2) fuel,
                nlt (nminus a 1) (nc (E_CAP - 1)), nis (nget OFF_E_TAG a) 3])
              (nbranch (nlt (nread K_SPINE_SP) (nc WORK_CAP))
                (ncall "tlean_k_infer_open_spine" [e, fvBase, fvCnt, openEp, fuel])
                (nlet1 (ncall "tlean_k_open_frame" [e, fvBase, fvCnt, nread K_CUR_FV_MKEY]) (fun (oe : NX) =>
                  nbranch (nand (nlt (nc 0) oe) (nnot (nread K_ERR)))
                    (ncall "tlean_k_infer_spine" [oe, fuel]) (nc 0))))
              (nseq
                [ nbind "b" (nget OFF_E_B e)
                , nbind "tf" (ncall "tlean_k_infer_open" [a, fvBase, fvCnt, openEp, nv "f1"])
                , nbind "tfw" (nbranch (nand (nlt (nc 0) (nv "tf")) (nis (nget OFF_E_TAG (nv "tf")) 5))
                    (nv "tf")
                    (nbranch (nlt (nc 0) (nv "tf")) (ncall "tlean_k_whnf" [nv "tf", nc 128]) (nc 0)))
                , nbranch (nall [nlt (nc 0) (nv "tf"), nis (nget OFF_E_TAG (nv "tfw")) 5, nnot (nread K_ERR)])
                    (nseq
                      [ nbind "fdom" (nget OFF_E_A (nv "tfw"))
                      , nbind "fcod" (nget OFF_E_B (nv "tfw"))
                      , nbind "argOk" (ncall "tlean_k_check_open" [nv "b", nv "fdom", fvBase, fvCnt, openEp, nv "f1"])
                      , nbranch (nand (nis (nv "argOk") 1) (nnot (nread K_ERR)))
                          (nbranch (nis (nshr (ngetExprWord 0 (nv "fcod")) (nc E_SCOPE_SHIFT)) 1)
                            (nv "fcod")
                            (nlet1 (ncall "tlean_k_open_frame" [nv "b", fvBase, fvCnt, nread K_CUR_FV_MKEY]) (fun (bOpen : NX) =>
                              ncall "tlean_k_e_inst" [nv "fcod", bOpen, nc 0, nc streamTermDepth])))
                          (nc 0) ])
                    (nc 0) ])))
          (nbranch (nis (nv "tg") 4)
            (ncall "tlean_k_infer_lam_open" [e, fvBase, fvCnt, fuel])
            (nbranch (nis (nv "tg") 5)
              (ncall "tlean_k_infer_pi_open" [e, fvBase, fvCnt, fuel])
              (nbranch (nis (nv "tg") 6)
                (ncall "tlean_k_infer_let_open" [e, fvBase, fvCnt, openEp, fuel])
                (nbranch (nis (nv "tg") 9)
                  (ncall "tlean_k_infer_proj_open" [e, fvBase, fvCnt, openEp, fuel])
                  (nc 0))))) ]
  nfunction "tlean_k_infer_open" ["e", "fvBase", "fvCnt", "openEp", "fuel"]
    (nbranch (nall [nlt (nc 0) fuel, nlt (nminus e 1) (nc (E_CAP - 1)), nnot (nread K_ERR)])
      (nbranch (nnot fvCnt) (ncall "tlean_k_infer_type" [e, fuel])
        (nseq
          [ nbind "w0" (ngetExprWord 0 e)
          , nbind "sc" (nshr (nv "w0") (nc E_SCOPE_SHIFT))
          , nbranch (nis (nv "sc") 1) closedHitOrInfer
              (nseq
                [ nbind "tg" (nand (nv "w0") (nc E_TAG_MASK))
                , nbranch (nnot (nv "tg"))
                    (nlet1 (nget OFF_E_A e) (fun (idx : NX) =>
                      nbranch (nlt idx fvCnt)
                        (nlet1 (nget OFF_FV_FRAME (nadd fvBase (nsub (nminus fvCnt 1) idx))) (fun (fv : NX) =>
                          nget OFF_FVAR_TY (nget OFF_E_A fv)))
                        (nc 0)))
                    (nseq
                      [ nbind "lim" (nread K_ENEXT)
                      , nbind "canMemo" (nall [nlt (nc 0) openEp, nlt openEp (nc typeMemoBase),
                          nnot (nread K_NO_TY_CACHE), nlt e (nv "lim")])
                      , nbind "memoHit"
                          (nbranch (nv "canMemo")
                            (nlet1 (nget OFF_E_TY_CACHE e) (fun (mw : NX) =>
                              nlet1 (nand mw (nc 4294967295)) (fun (mv : NX) =>
                                nbranch (nall [neqv (nshr mw (nc 32)) openEp, nlt (nc 0) mv, nlt mv (nv "lim")])
                                  mv (nc 0))))
                            (nc 0))
                      , nbranch (nlt (nc 0) (nv "memoHit")) (nv "memoHit")
                          (nseq
                            [ nbind "res" openDispatch
                            , nbranch (nall [nv "canMemo", nlt (nc 0) (nv "res"),
                                nlt (nv "res") (nread K_ENEXT), nnot (nread K_ERR)])
                                (nput OFF_E_TY_CACHE e (nor (nshl openEp (nc 32)) (nv "res")))
                                (nc 0)
                            , nv "res" ]) ]) ]) ]))
      (nc 0))

/-- Bidirectional zero-copy `Lam` telescope checker against an expected `Pi` type:
    peels matching `Lam`/`Pi` binders onto `OFF_FV_FRAME[fvBase + fvCnt ..)` and
    checks the body directly without `e_many_work`, `abstract_many`, `rebuild(Pi)`,
    or `deq_binder_fv`. -/
private def kCheckLamOpenFn : MLIRFunc :=
  let rawE := nv "rawE"
  let expected := nv "expected"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let fuel := nv "fuel"
  let fd0 := nv "fd0"
  let canStep := fun (cv : NX) (ct : NX) (j : NX) (f : NX) =>
    nall
      [ nlt (nc 1) f
      , nlt (nminus cv 1) (nc (E_CAP - 1))
      , nlt (nminus ct 1) (nc (E_CAP - 1))
      , nis (nget OFF_E_TAG cv) 4
      , nis (nget OFF_E_TAG ct) 5
      , nlt (nadd (nadd fvBase fvCnt) j) (nc FV_FRAME_CAP)
      , nlt (nadd fvCnt j) (nc WORK_CAP) ]
  let peelStep := nseq
    [ nbind "vDomRaw" (nget OFF_E_A (nv "cv"))
    , nbind "eDomRaw" (nget OFF_E_A (nv "ct"))
    , nbind "totCnt" (nadd fvCnt (nv "cj"))
    , nbind "vDomOpen" (nbranch (nlt (nc 0) (nv "totCnt"))
        (ncall "tlean_k_open_frame" [nv "vDomRaw", fvBase, nv "totCnt",
          nbranch (nnot (nv "cj")) (nv "oldCurMk") (nc 0)])
        (nv "vDomRaw"))
    , nbind "eDomOpen" (nbranch (nlt (nc 0) (nv "cj"))
        (ncall "tlean_k_open_frame" [nv "eDomRaw", nadd fvBase fvCnt, nv "cj", nc 0])
        (nv "eDomRaw"))
    , nbind "domEq"
        (nbranch (nall [nlt (nc 0) (nv "vDomOpen"), neqv (nv "vDomOpen") (nv "eDomOpen"), nnot (nread K_ERR)])
          (nc 1)
          (nseq
            [ nbind "dTy" (ncall "tlean_k_infer_type" [nv "vDomOpen", nminus (nv "cf") 1])
            , nbind "dWh" (nbranch (nand (nlt (nc 0) (nv "dTy")) (nis (nget OFF_E_TAG (nv "dTy")) 1))
                (nv "dTy")
                (nbranch (nlt (nc 0) (nv "dTy")) (ncall "tlean_k_whnf" [nv "dTy", nc 128]) (nc 0)))
            , nbind "sortOk" (nall [nlt (nc 0) (nv "dTy"), nis (nget OFF_E_TAG (nv "dWh")) 1, nnot (nread K_ERR)])
            , nbranch (nv "sortOk")
                (ncall "tlean_k_is_def_eq" [nv "vDomOpen", nv "eDomOpen", nminus (nv "cf") 1])
                (nc 0) ]))
    , nbind "fv" (nbranch (nand (nis (nv "domEq") 1) (nnot (nread K_ERR)))
        (ncall "tlean_k_mint_fvar" [nv "vDomOpen", nc 0]) (nc 0))
    , nbind "stepOk" (nand (nlt (nc 0) (nv "fv")) (nnot (nread K_ERR)))
    , nbind "cj1" (ninc (nv "cj"))
    , nbranch (nv "stepOk")
        (nseq
          [ nput OFF_FV_FRAME (nadd (nadd fvBase fvCnt) (nv "cj")) (nv "fv")
          , nset K_FV_FRAME_SP (nadd (nadd fvBase fvCnt) (nv "cj1"))
          , nset K_FVAR_DEPTH (nadd fd0 (nv "cj1")) ])
        (nc 0)
    , nbind "ncv" (nbranch (nv "stepOk") (nget OFF_E_B (nv "cv")) (nv "cv"))
    , nbind "nct" (nbranch (nv "stepOk") (nget OFF_E_B (nv "ct")) (nv "ct"))
    , nbind "ncj" (nbranch (nv "stepOk") (nv "cj1") (nv "cj"))
    , nbind "ncf" (nbranch (nv "stepOk") (nminus (nv "cf") 1) (nv "cf"))
    , nand (nv "stepOk") (canStep (nv "ncv") (nv "nct") (nv "ncj") (nv "ncf")) ]
  nfunction "tlean_k_check_lam_open" ["rawE", "expected", "fvBase", "fvCnt", "fuel"]
    (nseq
      [ nbind "expW" (nbranch (nand (nlt (nminus expected 1) (nc (E_CAP - 1)))
            (nis (nget OFF_E_TAG expected) 5))
          expected
          (ncall "tlean_k_whnf" [expected, nc 128]))
      , nbranch (nall [nlt (nminus (nv "expW") 1) (nc (E_CAP - 1)),
            nis (nget OFF_E_TAG (nv "expW")) 5, nnot (nread K_ERR)])
          (nseq
            [ nbind "fd0" (nread K_FVAR_DEPTH)
            , nbind "oldCurB" (nread K_CUR_FV_BASE)
            , nbind "oldCurC" (nread K_CUR_FV_CNT)
            , nbind "oldCurMk" (nread K_CUR_FV_MKEY)
            , nbind "peelOk"
                (nloop "clo_peel" ["go", "cv", "ct", "cj", "cok", "cf"]
                  [canStep rawE (nv "expW") (nc 0) fuel, rawE, nv "expW", nc 0, nc 1, fuel]
                  [peelStep, nv "ncv", nv "nct", nv "ncj", nv "stepOk", nv "ncf"] 4)
            , nbind "endV" (loopValue "clo_peel" 1)
            , nbind "endT" (loopValue "clo_peel" 2)
            , nbind "endJ" (loopValue "clo_peel" 3)
            , nbind "endF" (loopValue "clo_peel" 5)
            , nbind "res"
                (nbranch (nall [nv "peelOk", nlt (nc 0) (nv "endJ"), nnot (nread K_ERR)])
                  (nseq
                    [ nbind "endExp" (ncall "tlean_k_open_frame"
                        [nv "endT", nadd fvBase fvCnt, nv "endJ", nc 0])
                    , nbind "totCnt" (nadd fvCnt (nv "endJ"))
                    , nbind "frameMk" (kBumpFrameMkey (nv "totCnt"))
                    , nset K_CUR_FV_BASE fvBase
                    , nset K_CUR_FV_CNT (nv "totCnt")
                    , nset K_CUR_FV_MKEY (nv "frameMk")
                    , nbind "innerEp" kBumpOpenEpoch
                    , nbranch (nand (nlt (nc 0) (nv "endExp")) (nnot (nread K_ERR)))
                        (ncall "tlean_k_check_open"
                          [nv "endV", nv "endExp", fvBase, nv "totCnt", nv "innerEp", nv "endF"])
                        (nc 0) ])
                  (nc 0))
            , nset K_FVAR_DEPTH fd0
            , nset K_FV_FRAME_SP (nadd fvBase fvCnt)
            , nset K_CUR_FV_BASE (nv "oldCurB")
            , nset K_CUR_FV_CNT (nv "oldCurC")
            , nset K_CUR_FV_MKEY (nv "oldCurMk")
            , nv "res" ])
          (nc 0) ])

/-- Outlined bidirectional zero-copy `LetE` checker against `expected`.
    Checks `val : tyOpen`, pushes let-FVar onto `OFF_FV_FRAME`, and checks `body : expected`
    directly without opening `body` or abstracting/instantiating the inferred type. -/
private def kCheckLetOpenFn : MLIRFunc :=
  let rawE := nv "rawE"
  let expected := nv "expected"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let openEp := nv "openEp"
  let fuel := nv "fuel"
  nfunction "tlean_k_check_let_open" ["rawE", "expected", "fvBase", "fvCnt", "openEp", "fuel"]
    (nseq
      [ nbind "f1" (nminus fuel 1)
      , nbind "a" (nget OFF_E_A rawE)
      , nbind "b" (nget OFF_E_B rawE)
      , nbind "c" (nget OFF_E_C rawE)
      , nbind "curMk" (nread K_CUR_FV_MKEY)
      , nbind "tyOpen" (nbranch (nlt (nc 0) fvCnt)
          (ncall "tlean_k_open_frame" [nv "a", fvBase, fvCnt, nv "curMk"]) (nv "a"))
      , nbind "lty" (ncall "tlean_k_infer_type" [nv "tyOpen", nv "f1"])
      , nbind "ltyw" (nbranch (nand (nlt (nc 0) (nv "lty")) (nis (nget OFF_E_TAG (nv "lty")) 1))
          (nv "lty")
          (nbranch (nlt (nc 0) (nv "lty")) (ncall "tlean_k_whnf" [nv "lty", nc 128]) (nc 0)))
      , nbind "tyOk" (nall [nlt (nc 0) (nv "lty"), nis (nget OFF_E_TAG (nv "ltyw")) 1, nnot (nread K_ERR)])
      , nbind "valOpen" (nbranch (nv "tyOk")
          (nbranch (nlt (nc 0) fvCnt)
            (ncall "tlean_k_open_frame" [nv "b", fvBase, fvCnt, nv "curMk"]) (nv "b"))
          (nc 0))
      , nbind "valOk" (nbranch (nand (nlt (nc 0) (nv "valOpen")) (nnot (nread K_ERR)))
          (ncall "tlean_k_check_open" [nv "valOpen", nv "tyOpen", nread K_FV_FRAME_SP, nc 0, openEp, nv "f1"])
          (nc 0))
      , nbranch (nall [nv "valOk", nnot (nread K_ERR),
          nlt (nadd fvBase fvCnt) (nc FV_FRAME_CAP), nlt fvCnt (nc WORK_CAP)])
          (nseq
            [ nbind "fv" (ncall "tlean_k_mint_fvar" [nv "tyOpen", nv "valOpen"])
            , nbranch (nlt (nc 0) (nv "fv"))
                (nseq
                  [ nbind "fd0" (nread K_FVAR_DEPTH)
                  , nbind "oldCurB" (nread K_CUR_FV_BASE)
                  , nbind "oldCurC" (nread K_CUR_FV_CNT)
                  , nbind "cnt1" (ninc fvCnt)
                  , nbind "frameMk" (kBumpFrameMkey (nv "cnt1"))
                  , nput OFF_FV_FRAME (nadd fvBase fvCnt) (nv "fv")
                  , nset K_FV_FRAME_SP (nadd fvBase (nv "cnt1"))
                  , nset K_FVAR_DEPTH (ninc (nv "fd0"))
                  , nset K_CUR_FV_BASE fvBase
                  , nset K_CUR_FV_CNT (nv "cnt1")
                  , nset K_CUR_FV_MKEY (nv "frameMk")
                  , nbind "innerEp" kBumpOpenEpoch
                  , nbind "res" (ncall "tlean_k_check_open"
                      [nv "c", expected, fvBase, nv "cnt1", nv "innerEp", nv "f1"])
                  , nset K_FV_FRAME_SP (nadd fvBase fvCnt)
                  , nset K_FVAR_DEPTH (nv "fd0")
                  , nset K_CUR_FV_BASE (nv "oldCurB")
                  , nset K_CUR_FV_CNT (nv "oldCurC")
                  , nset K_CUR_FV_MKEY (nv "curMk")
                  , nv "res" ])
                (nc 0) ])
          (nc 0) ])

/-- Bidirectional zero-copy type checker: verifies `rawE : expected` under active FVar
    frame `OFF_FV_FRAME[fvBase .. fvBase + fvCnt)` with `OFF_E_TY_CACHE` epoch `openEp`.
    Handles `Lam` and `LetE` telescopes bidirectionally (zero open, zero abstract, zero
    `deq_binder_fv`) and `App` spines lazily via `tlean_k_check_open_spine` / `tlean_k_check_spine`. -/
private def kCheckOpenFn : MLIRFunc :=
  let rawE := nv "rawE"
  let expected := nv "expected"
  let fvBase := nv "fvBase"
  let fvCnt := nv "fvCnt"
  let openEp := nv "openEp"
  let fuel := nv "fuel"
  let checkTypeMatch := fun (dv : NX) =>
    nlet1 dv (fun (tyV : NX) =>
      nbranch (nand (nlt (nc 0) tyV) (nnot (nread K_ERR)))
        (nbranch (neqv tyV expected) (nc 1)
          (ncall "tlean_k_is_def_eq" [tyV, expected, fuel]))
        (nc 0))
  nfunction "tlean_k_check_open" ["rawE", "expected", "fvBase", "fvCnt", "openEp", "fuel"]
    (nbranch (nall [nlt (nc 0) fuel, nlt (nminus rawE 1) (nc (E_CAP - 1)),
        nlt (nc 0) expected, nnot (nread K_ERR)])
      (nseq
        [ nbind "w0" (ngetExprWord 0 rawE)
        , nbind "sc" (nshr (nv "w0") (nc E_SCOPE_SHIFT))
        , nbind "tg" (nand (nv "w0") (nc E_TAG_MASK))
        , nbind "isClosed" (nor (nis (nv "sc") 1) (nnot fvCnt))
        , nbind "lim" (nread K_ENEXT)
        , nbind "ep" (nread K_TYPE_EPOCH)
        , nbind "canMemoOpen" (nall [nnot (nv "isClosed"), nlt (nc 0) openEp,
            nlt openEp (nc typeMemoBase), nnot (nread K_NO_TY_CACHE), nlt rawE (nv "lim")])
        , nbind "cachedTy"
            (nbranch (nv "isClosed")
              (nbranch (nall [nnot (nread K_NO_TY_CACHE), nlt rawE (nv "lim"), nlt (nv "ep") (nc typeMemoBase)])
                (nlet1 (nget OFF_E_TY_CACHE rawE) (fun (mw : NX) =>
                  nlet1 (nshr mw (nc 32)) (fun (st : NX) =>
                    nlet1 (nand mw (nc 4294967295)) (fun (mv : NX) =>
                      nbranch (nall [nlt (nc 0) mv, nlt mv (nv "lim"),
                          nany [neqv st (nv "ep"),
                            nand (nis st 1) (nnot (nand (nv "w0") (nc E_HAS_FVAR_FLAG))),
                            nand (nlt (nc 0) openEp) (neqv st openEp)]])
                        mv (nc 0)))))
                (nc 0))
              (nbranch (nv "canMemoOpen")
                (nlet1 (nget OFF_E_TY_CACHE rawE) (fun (mw : NX) =>
                  nlet1 (nand mw (nc 4294967295)) (fun (mv : NX) =>
                    nbranch (nall [neqv (nshr mw (nc 32)) openEp, nlt (nc 0) mv, nlt mv (nv "lim")])
                      mv (nc 0))))
                (nc 0)))
        , nbranch (nlt (nc 0) (nv "cachedTy"))
            (checkTypeMatch (nv "cachedTy"))
            (nseq
              [ nbind "res"
                  (nbranch (nis (nv "tg") 4)
                    (ncall "tlean_k_check_lam_open" [rawE, expected, fvBase, fvCnt, fuel])
                    (nbranch (nis (nv "tg") 6)
                      (ncall "tlean_k_check_let_open" [rawE, expected, fvBase, fvCnt, openEp, fuel])
                      (nbranch (nall [nis (nv "tg") 3, nlt (nc 0) (nread K_EXPORT_MASK),
                          nlt (nc 2) fuel,
                          nlt (nminus (nget OFF_E_A rawE) 1) (nc (E_CAP - 1)),
                          nis (nget OFF_E_TAG (nget OFF_E_A rawE)) 3])
                        (nbranch (nv "isClosed")
                          (ncall "tlean_k_check_spine" [rawE, expected, fuel])
                          (nbranch (nlt (nread K_SPINE_SP) (nc WORK_CAP))
                            (ncall "tlean_k_check_open_spine" [rawE, fvBase, fvCnt, openEp, expected, fuel])
                            (nlet1 (ncall "tlean_k_open_frame" [rawE, fvBase, fvCnt, nread K_CUR_FV_MKEY]) (fun (oe : NX) =>
                              nbranch (nand (nlt (nc 0) oe) (nnot (nread K_ERR)))
                                (ncall "tlean_k_check_spine" [oe, expected, fuel]) (nc 0)))))
                        (checkTypeMatch
                          (nbranch (nv "isClosed")
                            (ncall "tlean_k_infer_type" [rawE, fuel])
                            (ncall "tlean_k_infer_open" [rawE, fvBase, fvCnt, openEp, fuel]))))))
              , nbranch (nall [nis (nv "res") 1, nnot (nread K_NO_TY_CACHE),
                  nlt rawE (nv "lim"), nlt expected (nread K_ENEXT), nnot (nread K_ERR)])
                  (nbranch (nv "canMemoOpen")
                    (nput OFF_E_TY_CACHE rawE (nor (nshl openEp (nc 32)) expected))
                    (nbranch (nv "isClosed")
                      (nbranch (nall [nlt (nv "ep") (nc typeMemoBase),
                          nlt (nminus expected 1) (nc (E_CAP - 1)),
                          nor (nlt (nc 0) (nand (nv "w0") (nc E_HAS_FVAR_FLAG)))
                            (nnot (nand (ngetExprWord 0 expected) (nc E_HAS_FVAR_FLAG)))])
                        (nput OFF_E_TY_CACHE rawE (nor (nshl (nv "ep") (nc 32)) expected))
                        (nbranch (nand (nlt (nc 0) openEp) (nlt openEp (nc typeMemoBase)))
                          (nput OFF_E_TY_CACHE rawE (nor (nshl openEp (nc 32)) expected))
                          (nc 0)))
                      (nc 0)))
                  (nc 0)
              , nv "res" ]) ])
      (nc 0))

/-- Cold `sp0 >= WORK_CAP` 31-arg fallback for `tlean_k_recover_spine`. -/
private def kRecoverSpineFallback : MLIRFunc :=
  let app := nv "app"
  let fuel := nv "fuel"
  let fallbackParent := nget OFF_E_A (nv "fcur")
  let fallbackGather := nloop "funroll" ["fmore","fcur","fseen"] [nc 1,app,nc 0]
    [ nall [nis (nget OFF_E_TAG fallbackParent) 3, nlt (nv "fseen") (nc 31),
        nlt (nplus (nv "fseen") 2) fuel], fallbackParent, ninc (nv "fseen") ] 1
  let frem := nv "frem"
  let fty := nv "fty"
  let fpend := nv "fpend"
  let fvis := nv "fvis"
  let farr := nv "farr"
  let fval := nv "fval"
  let fprior := ncall "tlean_k_drop_args" [app, frem]
  let fexpose := ncall "tlean_k_whnf" [kDischarge fty fprior fpend, nc 128]
  let fstep := nseq
    [ nbind "fvis" (nis (nget OFF_E_TAG fty) 5)
    , nbind "farr" (nbranch fvis fty fexpose)
    , nbind "fval" (nis (nget OFF_E_TAG farr) 5)
    , nand fval (nlt (nc 1) frem) ]
  let frecover := nloop "frec" ["fchk","fty","fpend","frem"]
    [nv "finit", nv "finit", nc 0, nv "fsize"]
    [fstep, nbranch fval (nget OFF_E_B farr) (nc 0),
      nbranch fvis (ninc fpend) (nc 1), nminus frem 1] 1
  nfunction "tlean_k_recover_spine_fallback" ["app","fuel"]
    (nseq
      [ nbind "fhead" fallbackGather
      , nbind "fsize" (loopValue "funroll" 2)
      , nbind "finit" (ncall "tlean_k_infer_type_fast" [nv "fhead", nsub fuel (nv "fsize")])
      , nbind "fres" frecover
      , nbranch (nand (nlt (nc 0) (nv "fres")) (nnot (nread K_ERR)))
          (kDischarge (nv "fres") app (loopValue "frec" 2)) (nc 0) ])

/-- Recover the type of a term that is already typed. Collects the spine once
    into `OFF_WORK_D[sp0 .. sp0 + size)`, peels polymorphic `Const` Pi telescopes
    without upfront `e_subst_u`, and discharges only the final codomain. -/
private def kRecoverSpine : MLIRFunc :=
  let app := nv "app"
  let fuel := nv "fuel"
  let sp0 := nv "sp0"
  let size := nv "size"
  let rem := nv "remaining"
  let ty := nv "type"
  let pending := nv "pending"
  let uact := nv "uact"
  let visible := nv "visible"
  let arrow := nv "arrow"
  let valid := nv "valid"
  let maxSeenExpr :=
    nlet1 (nbranch (nlt (nc 2) fuel) (nminus fuel 2) (nc 0)) (fun fLim =>
      nlet1 (nsub (nc (WORK_CAP - 1)) sp0) (fun wLim =>
        nlet1 (nbranch (nlt fLim wLim) fLim wLim) (fun lim0 =>
          nbranch (nlt lim0 (nc 127)) lim0 (nc 127))))
  let gather := nloop "unroll" ["more","current","seen"] [nc 1,app,nc 0]
    [ nseq
        [ nput OFF_WORK_D (nadd sp0 (nv "seen")) (nget OFF_E_B (nv "current"))
        , nbind "parent" (nget OFF_E_A (nv "current"))
        , nand (nis (nget OFF_E_TAG (nv "parent")) 3) (nlt (nv "seen") (nv "maxSeen")) ]
    , nv "parent", ninc (nv "seen") ] 1
  let expose :=
    nlet1 (kDischargeFused ty (nadd sp0 rem) pending uact) (fun tyD =>
      nbranch (nand (nlt (nc 0) tyD) (nnot (nread K_ERR)))
        (ncall "tlean_k_whnf" [tyD, nc 128])
        (nc 0))
  let step := nseq
    [ nbind "visible" (nis (nget OFF_E_TAG ty) 5)
    , nbind "arrow" (nbranch visible ty expose)
    , nbind "valid" (nbranch visible (nc 1) (nis (nget OFF_E_TAG arrow) 5))
    , nand valid (nlt (nc 1) rem) ]
  let recover := nloop "recover" ["checking","type","pending","remaining","uact"]
    [nv "initial",nv "initial",nc 0,size,nv "initU"]
    [step,nbranch valid (nget OFF_E_B arrow) (nc 0),
      nbranch visible (ninc pending) (nc 1),nminus rem 1,
      nbranch visible uact (nc 0)] 1
  let fastPath := nseq
    [ nbind "maxSeen" maxSeenExpr
    , nbind "head" gather
    , nbind "size" (loopValue "unroll" 2)
    , nset K_SPINE_SP (nadd sp0 size)
    , nbind "hdIsCst" (nis (nget OFF_E_TAG (nv "head")) 2)
    , nbind "hdCid" (nbranch (nv "hdIsCst") (nget OFF_E_A (nv "head")) (nc 0))
    , nbind "hdLv" (nbranch (nv "hdIsCst") (nget OFF_E_B (nv "head")) (nc 0))
    , nbind "hdNp" (nbranch (nand (nv "hdIsCst") (nlt (nv "hdCid") (nc C_CAP)))
        (nget OFF_C_NPARAMS (nv "hdCid")) (nc 0))
    , nbind "hdDef" (nbranch (nand (nv "hdIsCst") (nlt (nv "hdCid") (nc C_CAP)))
        (nget OFF_C_DEF (nv "hdCid")) (nc 0))
    , nbind "hdFastOk" (kHeadFastOk (nv "hdIsCst") (nv "hdCid") (nv "hdLv") (nv "hdNp"))
    , nbind "hdCached" (nbranch (nand (nv "hdFastOk") (nlt (nc 0) (nv "hdLv")))
        (kLookupConstTyCache (nv "head")) (nc 0))
    , nbind "hdUseRaw" (nand (nv "hdFastOk")
        (nor (nnot (nv "hdLv")) (nand (nnot (nis (nv "hdDef") 4)) (nnot (nis (nv "hdDef") 6)))))
    , nbind "upList" (nbranch (nv "hdFastOk") (nget OFF_C_UPARAMS (nv "hdCid")) (nc 0))
    , nbind "initial"
        (nbranch (nlt (nc 0) (nv "hdCached")) (nv "hdCached")
          (nbranch (nv "hdUseRaw") (nget OFF_C_TY (nv "hdCid"))
            (ncall "tlean_k_infer_type_fast" [nv "head", nsub fuel size])))
    , nbind "initU"
        (nbranch (nall [nnot (nv "hdCached"), nv "hdUseRaw", nlt (nc 0) (nv "hdLv"),
            nlt (nc 0) (nv "upList"), nlt (nminus (nv "initial") 1) (nc (E_CAP - 1))])
          (nbranch (nand (ngetExprWord 0 (nv "initial")) (nc E_HAS_UPARAM_FLAG))
            (nbranch (kIsIdUSubstFast (nv "hdNp") (nv "upList") (nv "hdLv")) (nc 0) (nv "head"))
            (nc 0))
          (nc 0))
    , nbind "result" recover
    , nbind "final"
        (nbranch (nand (nlt (nc 0) (nv "result")) (nnot (nread K_ERR)))
          (kDischargeFused (nv "result") sp0 (loopValue "recover" 2)
            (loopValue "recover" 4))
          (nc 0))
    , nset K_SPINE_SP sp0
    , nv "final" ]
  nfunction "tlean_k_recover_spine" ["app","fuel"]
    (nseq
      [ nbind "sp0" (nread K_SPINE_SP)
      , nbranch (nlt sp0 (nc WORK_CAP)) fastPath
          (ncall "tlean_k_recover_spine_fallback" [app, fuel]) ])

/-- Match a symbolic reduction with fresh head, tail and predecessor.
    The worker, projection and constructor prefix are all fixed.
    Comparing IDs only makes this test more conservative. -/
private def kTailTrial : MLIRFunc :=
  let tag := fun (e : NX) (t : Nat) => nis (nget OFF_E_TAG e) t
  let fn := fun (e : NX) => nget OFF_E_A e
  let arg := fun (e : NX) => nget OFF_E_B e
  let worker := nv "worker"
  let ctor := nv "ctor"
  let proj := nv "proj"
  let closed := fun (e : NX) => nis (ndiv (nget OFF_E_DEF e) (nc 16)) 1
  let variableAt := fun (e : NX) (i : Nat) => nand (tag e 0) (nis (fn e) i)
  let trial := kApp (ncall "tlean_k_rebuild"
    [nc 9,fn proj,arg proj,kApp worker (kApp2 ctor (kBvar 2) (kBvar 1))])
    (kApp (kConst (nread K_NAT_SUCC_CID)) (kBvar 0))
  let out := nv "out"
  let p := nv "p"
  let u := nv "u"
  let residual := nseq
    [ nbind "u" (nget OFF_E_C p)
    , nbranch (tag u 3) (nand (neqv (fn u) worker) (variableAt (arg u) 1)) (nc 0) ]
  let check := nseq
    [ nbind "p" (fn out)
    , nbranch (nall [tag p 9,neqv (fn p) (fn proj),neqv (arg p) (arg proj),
        variableAt (arg out) 0]) residual (nc 0) ]
  let verify := nseq
    [ nbind "before" (nread K_WH_TRIPS)
    , nbind "out" (ncall "tlean_k_whnf" [trial,nc 96])
    , nbranch (nall [nok,neqv (nv "before") (nread K_WH_TRIPS),tag out 3]) check (nc 0) ]
  nfunction "tlean_k_tail_trial" ["proj","worker","ctor"]
    (nbranch (nall [closed worker,closed ctor,nlt (nc 0) (nread K_NAT_SUCC_CID)])
      verify (nc 0))

/-- After a successful open trial, peel one matching cell per unit of
    index. Stop at the first different prefix. The remaining application
    still has to reduce by the ordinary kernel rules. -/
private def kTailRun : MLIRFunc :=
  let tag := fun (e : NX) (t : Nat) => nis (nget OFF_E_TAG e) t
  let fn := fun (e : NX) => nget OFF_E_A e
  let arg := fun (e : NX) => nget OFF_E_B e
  let proj := nv "proj"
  let index := nv "index"
  let root := nv "root"
  let first := nv "first"
  let worker := nv "worker"
  let ctor := nv "ctor"
  let cell := nv "cell"
  let rest := nv "rest"
  let count := nv "count"
  let shape := fun (e : NX) => nbranch (tag e 3) (tag (fn e) 3) (nc 0)
  let advance := nseq
    [ nbind "rest" (arg cell)
    , nbranch (nand (nlt (nc 1) count) (shape rest)) (neqv (fn (fn rest)) ctor) (nc 0) ]
  let walk := nloop "consume" ["go","cell","count"] [nc 1,first,fn index]
    [advance,rest,nminus count 1] 1
  let finish := nseq
    [ nbind "target" (kApp worker (nv "last"))
    , nbind "projection" (ncall "tlean_k_rebuild" [nc 9,fn proj,arg proj,nv "target"])
    , nbind "folded" (kApp (nv "projection") (kWord (loopValue "consume" 2)))
    , nbranch (nv "held")
        (ncall "tlean_k_seek" [nv "folded",nminus (nv "fuel") 1,nv "held"])
        (ncall "tlean_k_whnf" [nv "folded",nminus (nv "fuel") 1]) ]
  let check := nseq
    [ nbind "last" walk
    , nbranch (nlt (nc 7) (nsub (fn index) (loopValue "consume" 2)))
        (nbranch (ncall "tlean_k_tail_trial" [proj,worker,ctor]) finish (nc 0)) (nc 0) ]
  let trial := nseq
    [ nbind "worker" (fn root),nbind "ctor" (fn (fn first))
    , nbind "cid" (ncall "tlean_k_app_head" [ctor])
    , nbranch (nrange (nv "cid") 1 C_CAP)
        (nbranch (nis (nget OFF_C_DEF (nv "cid")) 4) check (nc 0)) (nc 0) ]
  let inspect := nseq [nbind "first" (arg root),nbranch (shape first) trial (nc 0)]
  nfunction "tlean_k_tail_run" ["proj","index","fuel","held"]
    (nseq [nbind "root" (nget OFF_E_C proj),
      nbranch (nall [tag root 3,tag index 7,nlt (nc 7) (fn index)]) inspect (nc 0)])

/-- Consume only the lambda prefix, then replay any outer arguments
    in their original order in O(size) via `OFF_WORK_D`. -/
private def kSpineBeta : MLIRFunc :=
  let app := nv "app"
  let fn := nv "fn"
  let size := nv "size"
  let sp0 := nv "sp0"
  let arg := nv "arg"
  let rem := nv "rem"
  let rest := nv "rest"
  let left := nv "left"
  let peel := nloop "peel" ["go","arg","rem"] [nc 1,fn,size]
    [ nseq [nbind "body" (nget OFF_E_B arg),
        nand (nlt (nc 1) rem) (nis (nget OFF_E_TAG (nv "body")) 4)]
    , nv "body",nminus rem 1 ] 1
  let fastPath := nseq
    [ nloop "collectBeta" ["go","cur","j"] [size,app,nc 0]
        [ nseq
            [ nput OFF_WORK_D (nadd sp0 (nv "j")) (nget OFF_E_B (nv "cur"))
            , nlt (ninc (nv "j")) size ]
        , nget OFF_E_A (nv "cur")
        , ninc (nv "j") ] 2
    , nset K_SPINE_SP (nadd sp0 size)
    , nbind "tail" peel
    , nbind "rest" (loopValue "peel" 2)
    , nbind "term" (kDischargeWork (nv "tail") (nadd sp0 rest) (nsub size rest))
    , nbind "out"
        (nbranch nok
          (nloop "replayFast" ["again","acc","left"] [rest,nv "term",rest]
            [nlt (nc 1) left,
             kApp (nv "acc") (nget OFF_WORK_D (nadd sp0 (nminus left 1))),
             nminus left 1] 1)
          (nc 0))
    , nset K_SPINE_SP sp0
    , nv "out" ]
  let drop := fun (i : NX) => ncall "tlean_k_drop_args" [app,i]
  let slowPeel := nloop "peelSlow" ["go","argS","remS"] [nc 1,fn,size]
    [ nseq [nbind "bodyS" (nget OFF_E_B (nv "argS")),
        nand (nlt (nc 1) (nv "remS")) (nis (nget OFF_E_TAG (nv "bodyS")) 4)]
    , nv "bodyS",nminus (nv "remS") 1 ] 1
  let slowPath := nseq
    [ nbind "tailS" slowPeel
    , nbind "restS" (loopValue "peelSlow" 2)
    , nbind "termS" (kDischarge (nv "tailS") (drop (nv "restS")) (nsub size (nv "restS")))
    , nbranch nok
        (nloop "replaySlow" ["againS","accS","leftS"] [nv "restS",nv "termS",nv "restS"]
          [nlt (nc 1) (nv "leftS"),
           kApp (nv "accS") (nget OFF_E_B (drop (nminus (nv "leftS") 1))),
           nminus (nv "leftS") 1] 1)
        (nc 0) ]
  nfunction "tlean_k_spine_beta" ["app","fn","size"]
    (nseq
      [ nbind "sp0" (nread K_SPINE_SP)
      , nbranch (nand (nlt (nc 0) size) (nlt (nadd sp0 size) (nc (WORK_CAP + 1))))
          fastPath slowPath ])

private def kGatherHead (app : NX) : NX :=
  let parent := nget OFF_E_A (nv "cur")
  nloop "find" ["more","cur","seen"] [nc 1,app,nc 0]
    [nand (nis (nget OFF_E_TAG parent) 3) (nlt (nv "seen") (nc 31)),
     parent,ninc (nv "seen")] 1

/-- Expose a lambda at the head of two to 32 applications. Reuse the
    checked substitution order, then compare the entire result. -/
private def kBetaSpineTrial : MLIRFunc :=
  let app := nv "app"
  let fn := nv "fn"
  let size := nv "size"
  let reduced := nv "reduced"
  let compare := nseq
    [ nbind "reduced" (ncall "tlean_k_spine_beta" [app,fn,size])
    , nbranch (nall [nlt (nc 0) reduced,nnot (neqv reduced app),nnot (nread K_ERR)])
        (ncall "tlean_k_is_def_eq" [reduced,nv "other",nv "fuel"]) (nc 0) ]
  nfunction "tlean_k_beta_spine_trial" ["app","other","fuel"]
    (nseq [nbind "fn" (kGatherHead app),nbind "size" (loopValue "find" 2),
      nbranch (nall [nis (nget OFF_E_TAG fn) 4,nlt (nc 1) size,nlt size (nc 33)])
        compare (nc 0)])

/-- Preserve an operand that has no eligible lambda. The caller
    requires progress and successful allocation before comparison. -/
private def kTwinOperand : MLIRFunc :=
  let app := nv "app"
  let fn := nv "fn"
  let size := nv "size"
  nfunction "tlean_k_twin_operand" ["app"]
    (nseq [nbind "fn" (kGatherHead app),nbind "size" (loopValue "find" 2),
      nbranch (nall [nis (nget OFF_E_TAG fn) 4,nlt (nc 1) size,nlt size (nc 33)])
        (ncall "tlean_k_spine_beta" [app,fn,size]) app])

private def kTwinSpine : MLIRFunc :=
  let x := nv "x"
  let y := nv "y"
  let lhs := nv "lhs"
  let rhs := nv "rhs"
  let changed := nnot (nand (neqv x lhs) (neqv y rhs))
  let valid := nall [nlt (nc 0) x,nlt (nc 0) y,nnot (nread K_ERR)]
  nfunction "tlean_k_twin_spine" ["lhs","rhs","fuel"]
    (nseq [nbind "x" (ncall "tlean_k_twin_operand" [lhs]),
      nbind "y" (ncall "tlean_k_twin_operand" [rhs]),
      nbranch (nand changed valid)
        (ncall "tlean_k_is_def_eq" [x,y,nv "fuel"]) (nc 0)])

/-- Only open a small transparent definition whose unapplied body calls the
    other recursor directly. Keep every argument, including an open major. -/
private def kWrapperTrial : MLIRFunc :=
  let app := nv "app"
  let id := nv "wrapper"
  let goal := nv "recursor"
  let fn := nv "fn"
  let size := nv "size"
  let value := nv "value"
  let body := nget OFF_E_B (nv "cursor")
  let peel := nloop "peel" ["go","cursor","left"] [nc 1,value,size]
    [nand (nlt (nc 1) (nv "left")) (nis (nget OFF_E_TAG body) 4),body,
      nminus (nv "left") 1] 1
  let params := nget OFF_C_UPARAMS id
  let levels := nget OFF_E_B fn
  let sameLen := neqv (ncall "tlean_k_pool_len" [params]) (ncall "tlean_k_pool_len" [levels])
  let aligned := fun (x : NX) => neqv (ncall "tlean_k_app_head" [x]) goal
  let checked := fun (x : NX) => nand (nlt (nc 0) x) (nnot (nread K_ERR))
  let compare := nseq
    [ nbind "reduced" (ncall "tlean_k_spine_beta" [app,nv "specialized",size])
    , nbranch (nand (checked (nv "reduced")) (aligned (nv "reduced")))
        (ncall "tlean_k_is_def_eq" [nv "reduced",nv "other",nv "fuel"]) (nc 0) ]
  let specialize := nseq
    [ nbind "specialized" (ncall "tlean_k_e_subst_u" [value,params,levels,nc streamTermDepth])
    , nbranch (nand (checked (nv "specialized")) (nis (nget OFF_E_TAG (nv "specialized")) 4))
        compare (nc 0) ]
  let inspect := nseq
    [ nbind "fn" (kGatherHead app),nbind "size" (loopValue "find" 2)
    , nbranch (nall [nis (nget OFF_E_TAG fn) 2,neqv (nget OFF_E_A fn) id,
        nlt (nc 0) size,nlt size (nc 33)])
        (nbranch (nand sameLen (aligned peel)) specialize (nc 0)) (nc 0) ]
  nfunction "tlean_k_wrapper_trial" ["app","wrapper","recursor","other","fuel"]
    (nseq [nbind "value" (nget OFF_C_VAL id),
      nbranch (nall [nlt (nc 0) value,nis (nget OFF_E_TAG value) 4,
          nlt (nc 0) (ncall "tlean_k_delta_budget" [value,nc 160])])
        inspect (nc 0)])

/-- One reduction of a closed application. A miss hands control back
    to the ordinary weak-head evaluator. -/
private def kSpineNext : MLIRFunc :=
  let app := nv "app"
  let fuel := nv "fuel"
  let head := nv "head"
  let parent := nget OFF_E_A (nv "node")
  let gather := nloop "chain" ["more","node","seen"] [nc 1,app,nc 0]
    [nand (nis (nget OFF_E_TAG parent) 3) (nlt (nv "seen") (nc 31)),
     parent,ninc (nv "seen")] 1
  let id := nv "id"
  let kind := nv "kind"
  let beta := fun (fn : NX) => ncall "tlean_k_spine_beta" [app,fn,nv "size"]
  let unfoldFn := nseq [nbind "fn" (ncall "tlean_k_whnf" [head,fuel]),
    nbranch (nis (nget OFF_E_TAG (nv "fn")) 4) (beta (nv "fn")) (nc 0)]
  let constant := nseq [nbind "kind" (nget OFF_C_DEF id),
    nbranch (nis kind 5) (ncall "tlean_k_iota" [app,fuel])
      (nbranch (nand (nis kind 2) (nis (nget OFF_E_TAG (nget OFF_C_VAL id)) 4))
        unfoldFn (nc 0))]
  let inspect := nseq [nbind "head" gather,nbind "size" (loopValue "chain" 2),
    nbind "tag" (nget OFF_E_TAG head),nbind "id" (nget OFF_E_A head),
    nbranch (nis (nv "tag") 4) (beta head)
      (nbranch (nand (nis (nv "tag") 2) (nlt id (nc C_CAP))) constant (nc 0))]
  nfunction "tlean_k_spine_next" ["app","fuel"]
    (nbranch (nis (nget OFF_E_TAG app) 3) inspect (nc 0))

/-- Each turn can call the recursive evaluator at strictly smaller depth.
    A depleted run must still report a budget event through k_whnf. -/
private def kSpineDrive : MLIRFunc :=
  let app := nv "app"
  let term := nv "term"
  let left := nv "left"
  let next := nv "next"
  let child := ndiv (nminus left 1) (nc 8)
  let step := nseq [nbind "next" (ncall "tlean_k_spine_next" [term,child]),
    nbind "progress" (nall [nlt (nc 0) next,nnot (neqv term next),nok]),
    nand (nv "progress") (nlt (nc 1) left)]
  let drive := nloop "drive" ["run","term","left"]
    [nc 1,app,nmul (nminus (nv "fuel") 16) (nc 8)]
    [step,nbranch (nv "progress") next term,nminus left 1] 1
  nfunction "tlean_k_spine_drive" ["app","fuel"]
    (nseq [nbind "result" drive,
      nbranch (nand nok (nnot (neqv app (nv "result"))))
        (ncall "tlean_k_whnf" [nv "result",ndiv (loopValue "drive" 2) (nc 8)]) (nc 0)])

/-- A variable or a registered non-computing data head is already
    neutral. For a lambda telescope, discharge all arguments in one
    traversal. Zero delegates to ordinary weak-head reduction. -/
private def kContract : MLIRFunc :=
  let app := nv "app"
  let fuel := nv "fuel"
  let held := nv "held"
  let size := nv "size"
  let head := nv "head"
  let parent := nget OFF_E_A (nv "node")
  let gather := nloop "chain" ["more","node","seen"] [nc 1,app,nc 0]
    [ nall [nis (nget OFF_E_TAG parent) 3,nlt (nv "seen") (nc 31),
        nlt (nplus (nv "seen") 2) fuel],parent,ninc (nv "seen") ] 1
  let evalHead := fun (term : NX) (remaining : NX) =>
    nbranch held (ncall "tlean_k_seek" [term,remaining,held])
      (ncall "tlean_k_whnf" [term,remaining])
  let arg := nv "arg"
  let body := nv "body"
  let rem := nv "rem"
  let peel := nloop "peel" ["reducing","arg","rem"] [nc 1,nv "fn",size]
    [ nseq [nbind "lam" (nis (nget OFF_E_TAG arg) 4),
        nand (nv "lam") (nlt (nc 1) rem)]
    , nbranch (nv "lam") (nget OFF_E_B arg) (nc 0),nminus rem 1 ] 1
  let mask := nread K_EXPORT_MASK
  let full := nc (ndMemoLarge - 1)
  let enextCur := nread K_ENEXT
  let liveScr := nbranch (nlt enextCur (nc E_SCRATCH_BASE)) enextCur (nsub enextCur (nc E_SCRATCH_BASE))
  let expand := nall [nlt (nc 0) mask,nlt mask full,
    nnot (nlt liveScr (nc ndContractThreshold))]
  let contract := nseq
    [ nbranch expand (nset K_EXPORT_MASK full) (nc 0)
    , nbind "fn" (evalHead head (nsub fuel size))
    , nbind "body" peel
    , nbranch body (evalHead (kDischarge body app size) (nminus fuel 1)) (nc 0) ]
  let id := nv "id"
  let kind := nv "kind"
  let enough := nand (nlt (nc 1) size) (nlt size fuel)
  let major := nadd (nadd (nadd (nget OFF_C_REC_NP id) (nget OFF_C_REC_NMOT id))
    (nget OFF_C_REC_NMIN id)) (nget OFF_C_REC_NIDX id)
  let closedRec := nbranch (nall [nis kind 5,nnot held,nlt (nc 96) fuel,
    nis (ndiv (nget OFF_E_DEF app) (nc 16)) 1,
    nnot (nrem (ndiv (nget OFF_E_DEF app) (nc 4)) (nc 2))]) (nlt (ninc major) size) (nc 0)
  let constant := nseq
    [ nbind "kind" (nget OFF_C_DEF id)
    , nbranch (nor (nis kind 3) (nand (nis kind 4) (nnot (neqv id (nread K_NAT_SUCC_CID))))) (nc 2)
        (nbranch (nall [enough,nis kind 2,nis (nget OFF_E_TAG (nget OFF_C_VAL id)) 4])
          (nc 1) (nbranch closedRec (nc 3) (nc 0))) ]
  nfunction "tlean_k_contract" ["app","fuel","held"]
    (nseq [nbind "head" gather,nbind "size" (loopValue "chain" 2),
      nbind "tag" (nget OFF_E_TAG head),nbind "id" (nget OFF_E_A head),
      nbind "mode" (nbranch (nis (nv "tag") 0) (nc 2)
        (nbranch (nand (nis (nv "tag") 2) (nlt id (nc C_CAP))) constant
          (nand enough (nis (nv "tag") 4)))),
      nbranch (nall [nis (nv "tag") 9,nis size 1,
          nnot (nread K_CTX_LEN),nlt (nc 128) fuel])
        (ncall "tlean_k_tail_run" [head,nget OFF_E_B app,fuel,held])
        (nbranch (nis (nv "mode") 3) (ncall "tlean_k_spine_drive" [app,fuel])
        (nbranch (nis (nv "mode") 2) app (nbranch (nv "mode") contract (nc 0))))])

/-- Successor of a maximum is a maximum of successors. On fuel
    exhaustion the undistributed successor has the same valuation. -/
private def kPushSucc : MLIRFunc :=
  let u := nv "u"
  let fuel := nv "fuel"
  let step := fun (side : Nat) =>
    ncall "tlean_k_u_push" [nget side u,nminus fuel 1]
  nfunction "tlean_k_u_push" ["u","fuel"]
    (nbranch (nand (nlt (nc 0) fuel) (nis (nget OFF_U_TAG u) 2))
      (ncall "tlean_k_rebuild_level" [nc 2,step OFF_U_A,step OFF_U_B])
      (ncall "tlean_k_rebuild_level" [nc 1,u,nc 0]))

/-- Fast cases of Level.piLevel. Only identical IDs witness equality
    here. Other equivalent pairs still go through full normalization. -/
private def kPiLevel : MLIRFunc :=
  let dom := nv "dom"
  let cod := nv "cod"
  let one := nand (nis (nget OFF_U_TAG dom) 1) (nnot (nget OFF_U_A dom))
  nfunction "tlean_k_pi_level" ["dom","cod"]
    (nbranch (nany [nnot cod,nnot dom,neqv dom cod,one]) cod
      (ncall "tlean_k_rebuild_level" [nc 3,dom,cod]))

/-- Optional matches never interpret a literal payload as a node. A
    missing match leaves ordinary delta reduction enabled. -/
private def ndDivChild (term : NX) (tag side : Nat) : NX :=
  nbranch (nis (nget OFF_E_TAG term) tag) (nget side term) (nc 0)

private def ndDivFn (term : NX) : NX := ndDivChild term 3 OFF_E_A
private def ndDivArg (term : NX) : NX := ndDivChild term 3 OFF_E_B
private def ndDivDom (term : NX) : NX := ndDivChild term 5 OFF_E_A
private def ndDivTail (term : NX) : NX := ndDivChild term 5 OFF_E_B
private def ndDivWh (term : NX) : NX := ncall "tlean_k_whnf" [term,nc 512]
private def ndDivInfer (term : NX) : NX := ncall "tlean_k_infer_type" [term,nc 512]
private def ndDivSucc (term : NX) : NX := kApp (kConst (nread K_NAT_SUCC_CID)) term
private def ndDivLive (e : NX) : NX := nlt (nc 0) e

private def ndProofDomain : MLIRFunc :=
  nfunction "tlean_nd_proof_domain" ["type"]
    (nseq [nbind "sort" (ndDivWh (ndDivInfer (nv "type"))),
      nbranch (nis (nget OFF_E_TAG (nv "sort")) 1)
        (ncall "tlean_k_u_is_zero" [nget OFF_E_A (nv "sort"),nc 128]) (nc 0)])

/-- The initial worker application must preserve the divisor and
    dividend and pass the successor of the dividend as counter. The
    two remaining arguments have already been checked as proofs. -/
private def ndDivisionStart : MLIRFunc :=
  let worker := nv "worker"
  let step := fun (label : String) (arg : NX) => nbind label (ndDivFn arg)
  nfunction "tlean_nd_division_start" ["worker","branch","x","y"]
    (nseq [nbind "entry" (ncall "tlean_k_seek" [nv "branch",nc 512,worker]),
      step "atX" (nv "entry"),step "counter" (nv "atX"),step "proof" (nv "counter"),
      step "atY" (nv "proof"),step "head" (nv "atY"),
      nbranch (kIsMono (nv "head") worker)
        (nall [kSame (ndDivArg (nv "atY")) (nv "y"),
          kSame (ndDivArg (nv "counter")) (ndDivSucc (nv "x")),
          kSame (ndDivArg (nv "atX")) (nv "x")]) (nc 0)])

/-- Reconstruct and type-check the recursive call using the decremented
    counter, the original divisor proof, and the proof supplied by the
    recursive branch. Both the call and the returned result must convert. -/
private def ndDivisionStep : MLIRFunc :=
  let quotient := nv "quotient"
  let term := nv "term"
  let call := nv "call"
  let recursive := nv "recursive"
  let y := kBvar 5
  let x := kBvar 2
  let head := kApp2 (kConst (nv "worker")) y (kBvar 4)
  let next := kApp2 head (kBvar 3) (kApp2 (kConst (nread K_NAT_SUB_CID)) x y)
  let check := nseq
    [ nbind "recursive" (kApp next (ndDivArg call))
    , nbranch (kIsMono (ndDivWh (ndDivInfer recursive)) (nread K_NAT_CID))
        (kSame term (nbranch quotient (ndDivSucc recursive) recursive)) (nc 0) ]
  nfunction "tlean_nd_division_step" ["worker","branch","quotient"]
    (nseq [nbind "term" (ndDivWh (nv "branch")),
      nbind "call" (nbranch quotient
        (nbranch (kIsMono (ndDivFn term) (nread K_NAT_SUCC_CID)) (ndDivWh (ndDivArg term)) (nc 0)) term),
      nbranch (nis (nget OFF_E_TAG call) 3) check (nc 0)])

/-- Match a fully applied, published two-way eliminator. A matching
    signature alone does not establish what either branch returns. -/
private def ndDecisionHead : MLIRFunc :=
  let id := nv "id"
  let ready := nall [nis (nget OFF_C_DEF id) 5,nis (nget OFF_C_REC_NP id) 1,
    nis (nget OFF_C_REC_NMOT id) 1,nis (nget OFF_C_REC_NMIN id) 2,
    nnot (nget OFF_C_REC_NIDX id),nrange (nget OFF_C_REC_RULES id) 1 P_CAP]
  nfunction "tlean_nd_decision_head" ["input"]
    (nseq [nbind "pre" (ndDivFn (nv "input")),nbind "no" (ndDivFn (nv "pre")),
      nbind "mot" (ndDivFn (nv "no")),nbind "param" (ndDivFn (nv "mot")),
      nbind "id" (ndDivChild (ndDivFn (nv "param")) 2 OFF_E_A),
      nbranch (nrange id 1 C_CAP) (nbranch ready id (nc 0)) (nc 0)])

/-- The chosen rule must be exactly five lambdas returning the
    corresponding minor applied to the only field. Read tagged
    children only, including when a candidate does not match. -/
private def ndDecisionRule : MLIRFunc :=
  let cell := nv "cell"
  let ctor := nv "ctor"
  let side := nv "side"
  let tail := fun (p : NX) => nget OFF_P_NEXT p
  let value := fun (p : NX) => nget OFF_P_VAL p
  let strip := fun (e : NX) => ndDivChild e 4 OFF_E_B
  let body := nv "body"
  let check := nseq
    [ nbind "a" (strip (value (tail (tail cell))))
    , nbind "b" (strip (nv "a")),nbind "c" (strip (nv "b"))
    , nbind "d" (strip (nv "c")),nbind "body" (strip (nv "d"))
    , nbranch (nis (nget OFF_E_TAG body) 3)
        (nall [gIsVar (nget OFF_E_A body) (nsub (nc 2) side),
          gIsVar (nget OFF_E_B body) (nc 0)]) (nc 0) ]
  nfunction "tlean_nd_decision_rule" ["rid","ctor","side"]
    (nseq [nbind "first" (nget OFF_C_REC_RULES (nv "rid")),
      nbind "cell" (nbranch (neqv (value (nv "first")) ctor) (nv "first")
        (tail (tail (tail (nv "first"))))),
      nbranch (nall [ndDivLive cell,neqv (value cell) ctor,nis (value (tail cell)) 1]) check (nc 0)])

/-- A classifier applied to a Boolean must yield the expected
    constructor. Its intermediate proof handler must yield that same
    constructor for an arbitrary admissible proof. -/
private def ndDecisionRoute : MLIRFunc :=
  let side := nv "side"
  let ctor := nv "ctor"
  let classify := nv "classify"
  let saved := nv "saved"
  let field := nv "field"
  let ctorHead := fun (e : NX) => ndDivFn (ndDivFn e)
  let truth := nbranch side (nread K_BOOL_TRUE_CID) (nread K_BOOL_FALSE_CID)
  let branch := nseq
    [ nbind "saved" (nread K_CTX_LEN)
    , ndLocalBind saved (nget OFF_E_A field)
    , nbind "mapped" (ndDivWh (nget OFF_E_B field))
    , nset K_CTX_LEN saved
    , nand nok (kIsMono (ctorHead (nv "mapped")) ctor) ]
  let check := nseq
    [ nbind "field" (ndDivWh (nv "handler"))
    , nbranch (nall [nis (nget OFF_C_DEF ctor) 4,nis (nget ndCtorFields ctor) 1,
        neqv (nget OFF_CTOR_INDEX ctor) side,kIsMono (ctorHead classify) ctor,
        nis (nget OFF_E_TAG field) 4])
        (nbranch (nand (ncall "tlean_nd_proof_domain" [nget OFF_E_A field])
            (ncall "tlean_nd_decision_rule" [nv "rid",ctor,side])) branch (nc 0)) (nc 0) ]
  nfunction "tlean_nd_decision_route" ["rid","cases","handler","side"]
    (nseq [nbind "classify" (ndDivWh (kApp (nv "cases") (kConst truth))),
      nbind "ctor" (ndDivChild (ctorHead classify) 2 OFF_E_A),
      nbranch (nrange ctor 1 C_CAP) check (nc 0)])

private def ndDecisionArm (whole : NX) (positive : Bool) : NX :=
  let prefixNode := ndDivFn whole
  ndDivArg (if positive then prefixNode else ndDivFn prefixNode)

/-- Expose a dependent Boolean case split. Verify its discriminant,
    then apply the same case function to each of the two constructors.
    Each resulting lambda is checked with a fresh final binder. -/
private def ndDivisionGuard : MLIRFunc :=
  let worker := nv "worker"
  let q := nv "quotient"
  let step := nv "step"
  let wrap := nv "wrap"
  let test := nv "test"
  let idx := nv "idx"
  let yes := nv "yes"
  let no := nv "no"
  let x := nv "x"
  let y := nv "y"
  let whole := nv "whole"
  let rhs := nv "rhs"
  let d := nv "discr"
  let xAt := fun (i : Nat) => nbranch wrap (ndDivSucc (kBvar i)) (kBvar i)
  let useDividend := nor step wrap
  let expected := kApp2 (kConst (nread K_NAT_BLE_CID))
    (nbranch useDividend (kBvar 0) (kWord (nc 1)))
    (nbranch useDividend (xAt 1) (kBvar 0))
  let checkTest := nbranch step
    (kSame d (kApp2 (kConst (nread K_NAT_BLE_CID)) (kBvar 4) (kBvar 1)))
    (kSame d expected)
  let reduce := fun (slot : Nat) => ndDivWh (kApp (nv "cases") (kConst (nread slot)))
  let pass := nbranch step (ncall "tlean_nd_division_step" [worker,rhs,q])
    (nbranch wrap (kSame rhs (kApp2 (kConst worker) x y))
      (ncall "tlean_nd_division_start" [worker,rhs,x,y]))
  let branches := nseq
    [ nbind "x" (xAt 2)
    , nbind "y" (nbranch step (kBvar 5) (kBvar 1))
    , nbind "idx" (nread K_CTX_LEN)
    , ndLocalBind idx (nget OFF_E_A no)
    , nbind "base" (kSame (nget OFF_E_B no) (nbranch q (kWord (nc 0)) x))
    , ndLocalBind idx (nget OFF_E_A yes)
    , nbind "rhs" (nget OFF_E_B yes)
    , nbind "result" (nbranch (nv "base") pass (nc 0))
    , nset K_CTX_LEN idx, nv "result" ]
  let rid := nv "rid"
  let dec := nv "decision"
  let route := fun (positive : Bool) => ncall "tlean_nd_decision_route"
    [rid,nv "cases",ndDecisionArm dec positive,nc (if positive then 1 else 0)]
  let routes := nbranch (neqv rid (ncall "tlean_nd_decision_head" [dec]))
    (nbranch (route false) (route true) (nc 0)) (nc 0)
  let proof := fun (e : NX) => ncall "tlean_nd_proof_domain" [nget OFF_E_A e]
  let splitCases := nseq
    [ nbind "no" (nbranch rid (ndDivWh (ndDecisionArm whole false)) (reduce K_BOOL_FALSE_CID))
    , nbind "yes" (nbranch rid (ndDivWh (ndDecisionArm whole true)) (reduce K_BOOL_TRUE_CID))
    , nbranch (nand (nis (nget OFF_E_TAG no) 4) (nis (nget OFF_E_TAG yes) 4))
        (nbranch (nbranch rid (nand (proof no) (proof yes)) (nc 1)) branches (nc 0)) (nc 0) ]
  nfunction "tlean_nd_division_guard" ["worker","input","quotient","step","wrap"]
    (nseq [nbind "whole" (ndDivWh (nv "input")),
      nbind "rid" (ncall "tlean_nd_decision_head" [whole]),
      nbind "decision" (nbranch rid (ndDivWh (ndDivArg whole)) (nc 0)),
      nbind "test" (nbranch rid (ndDivWh (ndDivArg dec)) (ndDivFn whole)),
      nbind "discr" (ndDivArg test),nbind "cases" (ndDivFn test),
      nbranch (nand (ndDivLive (nv "cases")) (kIsMono (ndDivWh (ndDivInfer d)) (nread ndBoolName)))
        (nbranch checkTest (nbranch (nbranch rid routes (nc 1)) splitCases (nc 0)) (nc 0)) (nc 0)])

/-- Inspect all five binders of the worker. The two proof domains must
    be in Prop. Check the successor branch at an arbitrary counter. -/
private def ndDivisionWorker : MLIRFunc :=
  let id := nv "id"
  let y := nv "y"
  let nat := nread K_NAT_CID
  let schema := fun (e : NX) => kIsMono e nat
  let workerApp := kApp2 (kApp2 (kConst id) (kBvar 3) (kBvar 2)) (ndDivSucc (kBvar 1)) (kBvar 0)
  let proof := fun (e : NX) => ncall "tlean_nd_proof_domain" [e]
  let run := nseq
    [ nbind "prefix" workerApp
    , nbind "hyp" (ndDivDom (ndDivWh (ndDivInfer (nv "prefix"))))
    , nbranch (ndDivLive (nv "hyp"))
        (nseq [ndLocalBind (nc 4) (nv "hyp"),
          nbind "input" (kApp (gLift (nv "prefix") (nc 1)) (kBvar 0)),
          ncall "tlean_nd_division_guard" [id,nv "input",nv "quotient",nc 1,nc 0]]) (nc 0) ]
  let hypotheses := nseq
    [ ndLocalBind (nc 0) (ndDivDom y)
    , nbind "positive" (proof (ndDivDom (nv "hy")))
    , ndLocalBind (nc 1) (ndDivDom (nv "hy"))
    , ndLocalBind (nc 2) (ndDivDom (nv "fuel"))
    , ndLocalBind (nc 3) (ndDivDom (nv "x"))
    , nbranch (nand (nv "positive") (proof (ndDivDom (nv "hx")))) run (nc 0) ]
  nfunction "tlean_nd_division_worker" ["id","quotient"]
    (nseq [nbind "y" (nget OFF_C_TY id),
      nbind "hy" (ndDivTail y),nbind "fuel" (ndDivTail (nv "hy")),
      nbind "x" (ndDivTail (nv "fuel")),nbind "hx" (ndDivTail (nv "x")),
      nbranch (nall [ndDivLive id,nis (nget OFF_C_DEF id) 2,ndDivLive (nget OFF_C_VAL id),
          nnot (nget OFF_C_NPARAMS id),schema (ndDivDom y),schema (ndDivDom (nv "fuel")),
          schema (ndDivDom (nv "x")),schema (ndDivTail (nv "hx"))]) hypotheses (nc 0)])

private def ndDivision : MLIRFunc :=
  let name := nv "name"
  let q := nv "quotient"
  let worker := nv "worker"
  let wrap := nv "wrap"
  let x := kBvar 1
  let y := kBvar 0
  let nat := kConst (nread K_NAT_CID)
  let f := kConst name
  let start := nseq
    [ ndLocalBind (nc 0) nat,ndLocalBind (nc 1) nat
    , nbind "zero" (nbranch wrap (kSame (kApp2 f (kWord (nc 0)) y) (kWord (nc 0))) (nc 1))
    , nbind "input" (kApp2 f (nbranch wrap (ndDivSucc x) x) y)
    , nbranch (nv "zero")
        (ncall "tlean_nd_division_guard" [worker,nv "input",q,nc 0,wrap]) (nc 0) ]
  let check := nseq
    [ nbind "old" (nread K_NO_TY_CACHE)
    , nrequire (nnot (nread K_CTX_LEN)),nset K_NO_TY_CACHE (nc 1)
    , nbind "valid" (nbranch wrap (nread ndCoreReady)
        (ncall "tlean_nd_division_worker" [worker,q]))
    , nset K_CTX_LEN (nc 0)
    , nbind "ok" (nbranch (nv "valid") start (nc 0))
    , nset K_CTX_LEN (nc 0),nset K_NO_TY_CACHE (nv "old")
    , nrequire (nnot (nread K_ERR))
    , nbranch (nand nok (nv "ok"))
        (nbranch wrap (nseq [nset K_NAT_MOD_CID name, ncall "tlean_nd_bump_epochs" []])
          (nbranch q (nseq [nset K_NAT_DIV_CID name, ncall "tlean_nd_bump_epochs" []])
            (nset ndCoreReady (nc 1)))) (nc 0) ]
  nfunction "tlean_nd_division" ["name"]
    (nseq [nbind "quotient" (neqv name (nread ndDivName)),
      nbind "wrap" (neqv name (nread ndModName)),
      nbind "worker" (nbranch wrap (nread ndCoreName)
        (nbranch q (nread ndDivGo) (nread ndCoreGo))),
      nbranch (nall [ndDivLive worker,ndDivLive (nread K_NAT_BLE_CID),ndDivLive (nread K_NAT_SUB_CID),
          ndDivLive (nread K_BOOL_TRUE_CID),ncall "tlean_nd_op_type" [name,nc 0]]) check (nc 0)])

/-- Registration checks for binary natural operations. The names
    only locate candidates. The captured parts of the worker and its
    pair constructor must be closed under the three fresh variables. -/
private def ndBitClosed (e : NX) : NX :=
  nand (ndDivLive e) (nis (ndiv (nget OFF_E_DEF e) (nc 16)) 1)

private def ndBitAt (slot : Nat) (x y : NX) : NX := kApp2 (kConst (nread slot)) x y

private def ndBitTruth : MLIRFunc :=
  let slot := nv "slot"
  let f := nv "f"
  let ff := kConst (nread K_BOOL_FALSE_CID)
  let tt := kConst (nread K_BOOL_TRUE_CID)
  let b := kConst (nread ndBoolName)
  let ty := kPi b (kPi b b)
  let different := nbranch (nis slot K_NAT_LAND_CID) ff tt
  let equal := nbranch (nis slot K_NAT_XOR_CID) ff tt
  let test := fun (x : NX) (y : NX) (r : NX) => kSame (kApp2 f x y) r
  let cases := nall [test ff ff ff,test ff tt different,test tt ff different,test tt tt equal,
    kSame (ndBitAt ndBoolEqName ff tt) ff,kSame (ndBitAt ndBoolEqName tt tt) tt]
  nfunction "tlean_nd_bit_truth" ["slot","f"]
    (nbranch (nall [kSame (ndDivInfer f) ty,
        kSame (nget OFF_C_TY (nread ndBoolEqName)) ty,
        nnot (nget OFF_C_NPARAMS (nread ndBoolEqName))]) cases (nc 0))

/-- Both output branches have the same recursive call. It takes the
    preceding fuel and the pair of halves. The last argument must be
    a proof, checked in the branch's own context. -/
private def ndBitResult : MLIRFunc :=
  let head := nv "head"
  let pair := nv "pair"
  let body := nv "body"
  let yes := nv "yes"
  let half := fun (i : Nat) => ndBitAt K_NAT_DIV_CID (ndDivSucc (kBvar i)) (kWord (nc 2))
  let args := kApp2 pair (half 4) (half 3)
  let expected := kApp2 head (kBvar 2) args
  let seek := fun (t : NX) => ncall "tlean_k_seek" [t,nc 512,nread K_NAT_ADD_CID]
  let outer := nv "outer"
  let sum := nv "sum"
  let rhs := nv "rhs"
  let call := nv "call"
  let pre := nv "pre"
  let check := nseq
    [ nbind "call" (ndDivWh rhs)
    , nbind "pre" (ndDivFn call)
    , nbranch (ndDivLive pre) (nseq
        [ nbind "hyp" (ndDivDom (ndDivWh (ndDivInfer pre)))
        , nbranch (ndDivLive (nv "hyp")) (nall
            [ ncall "tlean_nd_proof_domain" [nv "hyp"],kSame pre expected,
              kSame (ndDivArg (ndDivFn sum)) rhs ]) (nc 0) ]) (nc 0) ]
  let valid := fun (s : NX) => kIsMono (ndDivFn (ndDivFn s)) (nread K_NAT_ADD_CID)
  let inner := nseq
    [ nbind "sum" (nbranch yes (seek (ndDivArg (ndDivFn outer))) outer)
    , nbind "rhs" (ndDivArg sum)
    , nbranch (nand (valid sum) (ndDivLive rhs)) check (nc 0) ]
  nfunction "tlean_nd_bit_result" ["head","pair","body","yes"]
    (nseq [nbind "outer" (seek body),nbranch (valid outer)
      (nbranch (nbranch yes (kSame (ndDivArg outer) (kWord (nc 1))) (nc 1)) inner (nc 0))
      (nc 0)])

/-- The two inputs are successors. The discriminant must equal the
    selected truth table applied to the checked remainder tests. -/
private def ndBitDecision : MLIRFunc :=
  let f := nv "f"
  let d := nv "d"
  let test := nv "test"
  let whole := nv "whole"
  let cases := nv "cases"
  let bit := fun (i : Nat) =>
    ndBitAt K_NAT_BEQ_CID (ndBitAt K_NAT_MOD_CID (ndDivSucc (kBvar i)) (kWord (nc 2)))
      (kWord (nc 1))
  let discr := ndBitAt ndBoolEqName (kApp2 f (bit 3) (bit 2)) (kConst (nread K_BOOL_TRUE_CID))
  let reduce := fun (slot : Nat) => ndDivWh (kApp cases (kConst (nread slot)))
  let check := fun (arg : NX) (yes : Nat) => nseq
    [ ndLocalBind (nc 4) (nget OFF_E_A arg)
    , ncall "tlean_nd_bit_result" [nv "head",nv "pair",nget OFF_E_B arg,nc yes] ]
  let branches := nseq
    [ nbind "low" (check (nv "no") 0)
    , nset K_CTX_LEN (nc 4)
    , nbind "high" (nbranch (nv "low") (check (nv "yes") 1) (nc 0))
    , nset K_CTX_LEN (nc 4),nv "high" ]
  let splitCases := nseq
    [ nbind "no" (reduce K_BOOL_FALSE_CID),nbind "yes" (reduce K_BOOL_TRUE_CID)
    , nbranch (nand (nis (nget OFF_E_TAG (nv "no")) 4)
        (nis (nget OFF_E_TAG (nv "yes")) 4)) branches (nc 0) ]
  nfunction "tlean_nd_bit_decision" ["head","pair","f","input"]
    (nseq [nbind "whole" (ndDivWh (nv "input")),nbind "test" (ndDivFn whole),
      nbind "d" (ndDivArg test),nbind "cases" (ndDivFn test),
      nbranch (nand (ndDivLive cases) (ndDivLive d))
        (nbranch (kIsMono (ndDivWh (ndDivInfer d)) (nread ndBoolName))
          (nbranch (kSame d discr) splitCases (nc 0)) (nc 0)) (nc 0)])

/-- Rebuild the worker application with fresh fuel. Its proof premise
    is bound separately in each branch. No branch may retain a local. -/
private def ndBitCase : MLIRFunc :=
  let head := nv "head"
  let pair := nv "pair"
  let mode := nv "mode"
  let left := nis mode 0
  let right := nis mode 1
  let zero := kWord (nc 0)
  let sx := ndDivSucc (kBvar 2)
  let y := kBvar 1
  let first := nbranch left zero sx
  let second := nbranch left y (nbranch right zero (ndDivSucc y))
  let args := kApp2 pair first second
  let pre := kApp2 head (ndDivSucc (kBvar 0)) args
  let identity := nbranch left (kBvar 2) (ndDivSucc (kBvar 3))
  let answer := nbranch (nis (nv "slot") K_NAT_LAND_CID) zero identity
  let run := nseq
    [ ndLocalBind (nc 3) (nv "hyp")
    , nbind "input" (kApp (gLift (nv "pre") (nc 1)) (kBvar 0))
    , nbind "valid" (nbranch (nis mode 2)
        (ncall "tlean_nd_bit_decision" [head,pair,nv "f",nv "input"])
        (kSame (nv "input") answer))
    , nset K_CTX_LEN (nc 3),nv "valid" ]
  nfunction "tlean_nd_bit_case" ["head","pair","slot","f","mode"]
    (nseq [nbind "pre" pre,nbind "hyp" (ndDivDom (ndDivWh (ndDivInfer (nv "pre")))),
      nbranch (ndDivLive (nv "hyp"))
        (nbranch (ncall "tlean_nd_proof_domain" [nv "hyp"]) run (nc 0)) (nc 0)])

/-- Check a direct successor or the conditional used to force eager
    evaluation of a closed counter. The latter exposes a Bool case
    split on equality with itself. Both proof branches must return
    the successor under one more binder. -/
private def ndBitCounter : MLIRFunc :=
  let counter := nv "counter"
  let whole := nv "whole"
  let want := ndDivSucc (kBvar 2)
  let guardTerm := ndBitAt ndBoolEqName (ndBitAt K_NAT_BEQ_CID want want)
    (kConst (nread K_BOOL_TRUE_CID))
  let arm := fun (slot : Nat) => ndDivWh (kApp (nv "cases") (kConst (nread slot)))
  let check := fun (body : NX) =>
    nseq [ndLocalBind (nc 3) (nget OFF_E_A body),
      kSame (nget OFF_E_B body) (ndDivSucc (kBvar 3))]
  let verify := nseq
    [ nbind "low" (check (nv "no")),nset K_CTX_LEN (nc 3)
    , nbind "high" (check (nv "yes")),nset K_CTX_LEN (nc 3)
    , nand (nv "low") (nv "high") ]
  let cases := nseq
    [ nbind "no" (arm K_BOOL_FALSE_CID),nbind "yes" (arm K_BOOL_TRUE_CID)
    , nbranch (nand (nis (nget OFF_E_TAG (nv "no")) 4)
        (nis (nget OFF_E_TAG (nv "yes")) 4)) verify (nc 0) ]
  let wrapped := nseq
    [ nbind "whole" (ndDivWh counter)
    , nbind "test" (ndDivFn whole),nbind "d" (ndDivArg (nv "test"))
    , nbind "cases" (ndDivFn (nv "test"))
    , nbranch (nand (ndDivLive (nv "cases")) (ndDivLive (nv "d")))
        (nbranch (kSame (nv "d") guardTerm) cases (nc 0)) (nc 0) ]
  nfunction "tlean_nd_bit_counter" ["counter"]
    (nbranch (kSame counter want) (nc 1) wrapped)

private def ndBitEntry : MLIRFunc :=
  let name := nv "name"
  let x := kBvar 2
  let y := kBvar 1
  let nat := kConst (nread K_NAT_CID)
  let entry := nv "entry"
  let before := nv "before"
  let counter := nv "counter"
  let head := nv "head"
  let args := nv "args"
  let pair := nv "pair"
  let check := fun (mode : Nat) =>
    ncall "tlean_nd_bit_case" [head,pair,nv "slot",nv "f",nc mode]
  let checks := nbranch (check 0) (nbranch (check 1) (check 2) (nc 0)) (nc 0)
  let verify := nseq
    [ nbind "hyp" (ndDivDom (ndDivWh (ndDivInfer before)))
    , nbranch (ndDivLive (nv "hyp")) (nbranch (nall
        [ ncall "tlean_nd_proof_domain" [nv "hyp"]
        , ncall "tlean_nd_bit_counter" [ndDivArg counter]
        , kSame (ndDivArg (ndDivFn args)) x,kSame (ndDivArg args) y ]) checks (nc 0)) (nc 0) ]
  nfunction "tlean_nd_bit_entry" ["name","slot","f"]
    (nseq [ndLocalBind (nc 0) nat,ndLocalBind (nc 1) nat,ndLocalBind (nc 2) nat,
      nbind "entry" (ncall "tlean_k_seek" [kApp2 (kConst name) x y,nc 512,nread ndWFGo]),
      nbind "before" (ndDivFn entry),nbind "counter" (ndDivFn before),
      nbind "head" (ndDivFn counter),nbind "args" (ndDivArg before),
      nbind "pair" (ndDivFn (ndDivFn args)),
      nbranch (nand (ndBitClosed head) (ndBitClosed pair)) verify (nc 0)])

private def ndBitCheck : MLIRFunc :=
  let name := nv "name"
  let slot := nv "slot"
  let f := nv "f"
  let live := fun (id : Nat) => ndDivLive (nread id)
  let ready := nall [live K_NAT_ADD_CID,live K_NAT_DIV_CID,live K_NAT_MOD_CID,
    live K_NAT_BEQ_CID,live K_BOOL_TRUE_CID,live K_BOOL_FALSE_CID,live ndWFGo,
    live ndBoolEqName,ndBitClosed f,nis (nget OFF_C_DEF name) 2,
    ndDivLive (nget OFF_C_DEF (nread ndBoolEqName)),ndDivLive (nget OFF_C_DEF (nread ndWFGo))]
  let check := nseq
    [ nbind "old" (nread K_NO_TY_CACHE)
    , nrequire (nnot (nread K_CTX_LEN)),nset K_NO_TY_CACHE (nc 1)
    , nbind "table" (ncall "tlean_nd_bit_truth" [slot,f])
    , nbind "ok" (nbranch (nv "table") (ncall "tlean_nd_bit_entry" [name,slot,f]) (nc 0))
    , nset K_CTX_LEN (nc 0),nset K_NO_TY_CACHE (nv "old")
    , nrequire (nnot (nread K_ERR)),nand nok (nv "ok") ]
  nfunction "tlean_nd_bit_check" ["name","slot"]
    (nseq [nbind "f" (ndDivArg (nget OFF_C_VAL name)),nbranch ready check (nc 0)])

/-- The elaborator consumes the outer successor of a Type. Expose
    exactly one common successor if every maximum summand has one.
    If either side lacks it, leave the normalized level alone. -/
private def kPackSort : MLIRFunc :=
  let level := nv "level"
  let fuel := nv "fuel"
  let side := fun (field : Nat) =>
    ncall "tlean_k_pack_sort" [nget field level,nminus fuel 1]
  let a := nv "a"
  let b := nv "b"
  let combined := ncall "tlean_k_rebuild_level"
    [nc 2,nget OFF_U_A a,nget OFF_U_A b]
  let pack := nseq
    [ nbind "a" (side OFF_U_A),nbind "b" (side OFF_U_B)
    , nbranch (nand (nis (nget OFF_U_TAG a) 1) (nis (nget OFF_U_TAG b) 1))
        (ncall "tlean_k_rebuild_level" [nc 1,combined,nc 0]) level ]
  nfunction "tlean_k_pack_sort" ["level","fuel"]
    (nbranch (nand (nlt (nc 0) fuel) (nis (nget OFF_U_TAG level) 2)) pack level)

private def kPresentationSort : MLIRFunc :=
  nfunction "tlean_k_sort_shape" ["level","fuel"]
    (ncall "tlean_k_pack_sort"
      [ncall "tlean_k_u_norm" [nv "level",nv "fuel"],nv "fuel"])

-- Wave 11-B / Wave 12: Zero-Allocation Closure Type Checker & DAG Memoization

private def cloReset : MLIRFunc :=
  nfunction "tlean_k_clo_reset" []
    (nseq
      [ nbind "ep" (nread K_CLO_EPOCH)
      , nset K_WSP_SP (nc 0)
      , nset K_CLO_TYPE_SORT_U (nc U_CAP)
      , nbind "needReset"
          (nany
            [ nnot (nv "ep")
            , nread K_CLO_OVERFLOW
            , nlt (nc 3000000) (nread K_CLO_NEXT)
            , nlt (nc 900000) (nread K_CFRAME_NEXT)
            , nlt (nc 6000000) (nread K_CSLOT_NEXT)
            , nlt (nc 28000) (nread K_CLVL_NEXT)
            , nlt (nc 190000) (nread K_LCTX_NEXT) ])
      , nbranch (nv "needReset")
          (nbranch (nlt (nv "ep") (nc typeMemoBase))
            (nseq
              [ nset K_CLO_NEXT (nc 1)
              , nset K_CFRAME_NEXT (nc 1)
              , nset K_CSLOT_NEXT (nc 0)
              , nset K_CLVL_NEXT (nc 1)
              , nset K_LCTX_NEXT (nc 1)
              , nset K_CLO_OVERFLOW (nc 0)
              , nset K_CLO_EPOCH (ninc (nv "ep"))
              , nc 1 ])
            (nseq [nset K_CLO_OVERFLOW (nc 1), nc 0]))
          (nc 1) ])

/-- Bidirectional top-level `def`/`thm` checker peeling matching outer `Pi`/`Lam`
    binders (`dom_pi == dom_lam`) onto `OFF_FV_FRAME` in a single zero-copy pass:
    - checks each shared domain type `: Sort ui` once (instead of twice),
    - checks `endV` directly under the active FVar frame via `tlean_k_check_open`
      (zero `e_many_work` on `endV`, zero `abstract_many`, zero `deq_binder_fv`),
    - folds `tlean_k_pi_level` into `K_CLO_TYPE_SORT_U` for O(1) `checkProp`. -/
private def cloCheckDefBidir : MLIRFunc :=
  let fvBase := nv "fvBase"
  let fd0 := nv "fd0"
  let wsp0 := nv "wsp0"
  let tcur := nv "tcur"
  let vcur := nv "vcur"
  let cnt := nv "cnt"
  let remF := nv "remF"
  let canStep := fun (t : NX) (v : NX) (n : NX) (f : NX) =>
    nall
      [ nis (nget OFF_E_TAG t) 5
      , nis (nget OFF_E_TAG v) 4
      , neqv (nget OFF_E_A t) (nget OFF_E_A v)
      , nlt (nc 1) f
      , nlt (nadd fvBase n) (nc FV_FRAME_CAP)
      , nlt n (nc WORK_CAP)
      , nlt (nadd wsp0 n) (nc WSP_CAP) ]
  let peelStep := nseq
    [ nbind "domRaw" (nget OFF_E_A tcur)
    , nbind "domOpen" (ncall "tlean_k_open_frame" [nv "domRaw", fvBase, cnt, nc 0])
    , nbind "dTy" (ncall "tlean_k_infer_type" [nv "domOpen", nminus remF 1])
    , nbind "dWh" (nbranch (nand (nlt (nc 0) (nv "dTy")) (nis (nget OFF_E_TAG (nv "dTy")) 1))
        (nv "dTy")
        (nbranch (nlt (nc 0) (nv "dTy")) (ncall "tlean_k_whnf" [nv "dTy", nc 128]) (nc 0)))
    , nbind "dOk" (nall [nlt (nc 0) (nv "dTy"), nis (nget OFF_E_TAG (nv "dWh")) 1, nnot (nread K_ERR)])
    , nbind "fv" (nbranch (nv "dOk") (ncall "tlean_k_mint_fvar" [nv "domOpen", nc 0]) (nc 0))
    , nbind "stepOk" (nand (nv "dOk") (nlt (nc 0) (nv "fv")))
    , nbranch (nv "stepOk")
        (nseq
          [ nput OFF_FV_FRAME (nadd fvBase cnt) (nv "fv")
          , nput OFF_WSP (nadd wsp0 cnt) (nget OFF_E_A (nv "dWh"))
          , nset K_FV_FRAME_SP (ninc (nadd fvBase cnt))
          , nset K_FVAR_DEPTH (ninc (nadd fd0 cnt))
          , nset K_WSP_SP (ninc (nadd wsp0 cnt)) ])
        (nc 0)
    , nbind "nt" (nbranch (nv "stepOk") (nget OFF_E_B tcur) tcur)
    , nbind "nv0" (nbranch (nv "stepOk") (nget OFF_E_B vcur) vcur)
    , nbind "nc1" (nbranch (nv "stepOk") (ninc cnt) cnt)
    , nbind "nf1" (nbranch (nv "stepOk") (nminus remF 1) remF)
    , nand (nv "stepOk") (canStep (nv "nt") (nv "nv0") (nv "nc1") (nv "nf1")) ]
  let foldLvlStep := nseq
    [ nbind "fi1" (nminus (nv "fi") 1)
    , nbind "ui" (nget OFF_WSP (nadd wsp0 (nv "fi1")))
    , nbind "nu" (ncall "tlean_k_pi_level" [nv "ui", nv "uacc"])
    , nlt (nc 0) (nv "fi1") ]
  nfunction "tlean_k_check_def_bidir" ["e1k","e2k","inferFuel","declFuel"]
    (nseq
      [ nset K_CLO_TYPE_SORT_U (nc U_CAP)
      , nbind "fvBase" (nread K_FV_FRAME_SP)
      , nbind "oldCurB" (nread K_CUR_FV_BASE)
      , nbind "oldCurC" (nread K_CUR_FV_CNT)
      , nbind "oldCurMk" (nread K_CUR_FV_MKEY)
      , nbind "fd0" (nread K_FVAR_DEPTH)
      , nbind "wsp0" (nread K_WSP_SP)
      , nbind "peelOk"
          (nloop "bd_peel" ["go","tcur","vcur","cnt","ok","remF"]
            [canStep (nv "e1k") (nv "e2k") (nc 0) (nv "inferFuel"),
             nv "e1k", nv "e2k", nc 0, nc 1, nv "inferFuel"]
            [peelStep, nv "nt", nv "nv0", nv "nc1", nv "stepOk", nv "nf1"] 4)
      , nbind "endT" (loopValue "bd_peel" 1)
      , nbind "endV" (loopValue "bd_peel" 2)
      , nbind "endCnt" (loopValue "bd_peel" 3)
      , nbind "endF" (loopValue "bd_peel" 5)
      , nbind "res"
          (nbranch (nand (nv "peelOk") (nnot (nread K_ERR)))
            (nseq
              [ nbind "frameMk" (kBumpFrameMkey (nv "endCnt"))
              , nbind "remT" (ncall "tlean_k_open_frame" [nv "endT", fvBase, nv "endCnt", nv "frameMk"])
              , nbind "dty" (ncall "tlean_k_infer_type" [nv "remT", nv "endF"])
              , nbind "dtyw" (nbranch (nand (nlt (nc 0) (nv "dty")) (nis (nget OFF_E_TAG (nv "dty")) 1))
                  (nv "dty")
                  (nbranch (nlt (nc 0) (nv "dty")) (ncall "tlean_k_whnf" [nv "dty", nv "declFuel"]) (nc 0)))
              , nbind "sortOk" (nall [nlt (nc 0) (nv "dty"), nis (nget OFF_E_TAG (nv "dtyw")) 1, nnot (nread K_ERR)])
              , nbranch (nv "sortOk")
                  (nseq
                    [ nbind "uFin"
                        (nloop "bd_ufold" ["fmore","fi","uacc"]
                          [nlt (nc 0) (nv "endCnt"), nv "endCnt", nget OFF_E_A (nv "dtyw")]
                          [foldLvlStep, nv "fi1", nv "nu"] 2)
                    , nset K_CLO_TYPE_SORT_U (nv "uFin")
                    , nset K_CUR_FV_BASE fvBase
                    , nset K_CUR_FV_CNT (nv "endCnt")
                    , nset K_CUR_FV_MKEY (nv "frameMk")
                    , nbind "openEp" (nbranch (nlt (nc 0) (nv "endCnt")) kBumpOpenEpoch (nc 0))
                    , ncall "tlean_k_check_open"
                        [nv "endV", nv "remT", fvBase, nv "endCnt", nv "openEp", nv "endF"] ])
                  (nc 0) ])
            (nc 0))
      , nset K_CUR_FV_BASE (nv "oldCurB")
      , nset K_CUR_FV_CNT (nv "oldCurC")
      , nset K_CUR_FV_MKEY (nv "oldCurMk")
      , nset K_FVAR_DEPTH fd0
      , nset K_FV_FRAME_SP fvBase
      , nset K_WSP_SP wsp0
      , nv "res" ])

def ndJsonFuncs : List MLIRFunc :=
  [ ndSparsePages
  , ndLookup
  , ndSkipSpace
  , ndReadNumber
  , ndHex4
  , ndEscapeCode
  , ndDecodeUtf8
  , ndEncodeUtf8
  , ndReadString
  , ndMembers
  , ndParse
  , ndUnsigned
  , ndPushToken
  , ndDisableDirect
  , ndSetExprInfo
  , ndAllocAuxCommit
  , ndMatCommit
  , ndCommitTokens
  , ndArray
  , ndMetadata
  , ndSaveText
  , ndCheckName
  , ndResolveSlot
  , ndReadSymbol
  , ndReadName
  , ndReadLevel
  , ndReadBinder
  , ndReadExpr
  , ndBumpEpochs
  , ndReleaseScratch
  , ndReadDecl
  , ndReadCtor
  , ndPrimaryRec
  , ndReadRec
  , ndReadInd
  , ndRecord
  , ndFastNumber
  , ndFastApp
  , ndFastConst
  , ndFastBVar
  , ndFastIe
  , ndFastLevel
  , ndFastInfo
  , ndFastBinder
  , ndFastExpr
  , ndLine
  , ndReadBatch
  , ndReadBatchPtr
  , ndReadStreamMmap
  , ndReadStreamFread
  , ndReadStream
  , ndCheckNat
  , ndContext
  , ndScopeLevelSlow
  , ndScopeLevel
  , ndScopeExprSlow
  , ndScopeExpr
  , ndSpine
  , ndReportLine
  , ndExprChild
  , ndCheckEq
  , ndDigitStep
  , ndWideLiteral
  , ndCheckBool
  , ndNatCandidate
  , ndOpType
  , ndOpEquations
  , ndRegisterOp
  , kWideDigits
  , kWideExpand
  , kWideEncode
  , kWideAdd
  , kWideCmp
  , kWideMul
  , kWidePow
  , kWideSub
  , kQuotDigit
  , kWideDivMod
  , kMagStep
  , kMagTrim
  , kMagFill
  , kMagRebase
  , kMagRead
  , kPackChoice
  , kPackEqual
  , kPackPublish
  , kPackIntern
  , kPackRead
  , kPackDecimal
  , kPackLiteral
  , kMagOpen
  , kMagClose
  , kMagLinear
  , kMagRow
  , kMagMul
  , kMagShiftInto
  , kMagShift
  , kMagPow
  , kMagWordMod
  , kMagBits
  , kMagDivide
  , kMagShort
  , kMagDivMod
  , kMagOp
  , kBitOp
  , kMagMajor
  , kWideOp
  , kShift
  , kWideMajor
  , kPowerRemainder
  , kResidue
  , ndSpecialName
  , ndExactType
  , ndCheckLogicalInd
  , ndAxiomType
  , ndQuotType
  , ndProveBool
  , ndReadPrimitive
  , ndNoSelf
  , ndRegisterStructure
  , kEmptyStructure
  , kUniqueFields
  , kUniqueFamily
  , kProofMajor
  , kUnderEta
  , kEtaCandidate
  , kMissingEta
  , kHeadNode
  , kAuxiliaryEta
  , kAuxiliaryPrefix
  , kTheoremSpine
  , kTheoremMajor
  , kStructMajor
  , kOffsetApart
  , kPropositionOf
  , kProofPair
  , kApplicationTrial
  , kMeet
  , kFrozen
  , kPreferBody
  , kOffsetPair
  , kConversionHead
  , kBetaPair
  , kBranchTrial
  , kPrefix
  , kMajorFirst
  , kProjectedPrefix
  , ndLiteralValues
  , ndReadText
  , kSameLiteral
  , kExposeInductive
  , ndCommitTree
  , kInductiveView
  , kGroupMember
  , kNestedArg
  , ndPositiveContainer
  , ndCertifyWitness
  , ndCertifyProduct
  , ndCertifyChoice
  , ndCertifyTree
  , ndMapOrder
  , ndCertifyMap
  , kMapOccurrence
  , ndCertifyListWrapper
  , ndUnaryCtor
  , ndCertifyUniform
  , ndDataFieldCheck
  , ndDataCtorCheck
  , ndCertifyData
  , ndUnaryType
  , ndCertifyUnary
  , ndGeneratedPath
  , ndQueueDefinition
  , ndResolveDefinition
  , ndResolveCopies
  , ndRecAccessor
  , ndRecCopyValue
  , ndRecCopySource
  , ndDefinitionCopy
  , ndDeclarationGroup
  , ndGroupNames
  , ndGroupLevels
  , ndFeatures
  , kGuard
  , kAssignLevel
  , kCasesLE
  , kConversionLE
  , ndDirectIndex
  , ndConstructorResult
  , ndFieldLevels
  , ndGroupTail
  , ndRelationVarsLower
  , ndRelConstLower
  , ndRelationPrefixLower
  , ndRelationAtLower
  , ndRelationSlot
  , ndRelationFamilies
  , ndRelationSignature
  , ndRelationWrap
  , ndRelationClauseLower
  , ndRelationMinors
  , ndGroupHeader
  , ndGroupForward
  , ndGroupCtors
  , ndGroupUniverses
  , ndGroupFamilies
  , ndPredicateMinors
  , ndSmallFamily
  , ndSmallFields
  , ndSmallMinor
  , ndSmallMinors
  , ndIndexedMinor
  , ndCheckWitnessMinor
  , ndGroupPrefix
  , ndWitnessFamilies
  , ndCheckWitnessTail
  , ndGroupSignature
  , ndGroupRegister
  , ndBoundSpine
  , ndCheckRecursiveField
  , ndFieldResult
  , ndSingleEquation
  , ndRecursiveArg
  , ndMinorBody
  , ndCtorAt
  , ndRuleExpected
  , ndGroupEquation
  , ndGroupRules
  , ndReadGroup
  , ndSameLevels
  , kDropArgs
  , kSpineVariable
  , kHasBVar0Fn
  , kMaterializeSpineArgFn
  , kDischargeChildFn
  , kDischargeWorkFn
  , kDischargeAppFn
  , kMatchInstApp
  , kMatchInstULevels
  , kMatchInstURec
  , kMatchInstU
  , kMatchInstUApp
  , kDischargeFusedAppFn
  , kDischargeFusedUWorkFn
  , kCheckArgDomUFn
  , kInferSpineFallback
  , kCheckClosedArgFn
  , kInferSpine
  , kCheckSpine
  , kOpenFvFn
  , kOpenFrameFn
  , kDeqOpenBodiesFn
  , kCheckOpenArgFn
  , kCheckOpenSpine
  , kInferOpenSpine
  , kInferLamOpenFn
  , kInferPiOpenFn
  , kInferLetBodyOpenFn
  , kInferLetOpenFn
  , kInferProjOpenFn
  , kInferOpenFn
  , kCheckLamOpenFn
  , kCheckLetOpenFn
  , kCheckOpenFn
  , kRecoverSpineFallback
  , kRecoverSpine
  , kTailTrial
  , kTailRun
  , kSpineBeta
  , kBetaSpineTrial
    , kTwinOperand
    , kTwinSpine
  , kWrapperTrial
  , kSpineNext
  , kSpineDrive
  , kContract
  , kPushSucc
  , kPackSort
  , kPresentationSort
  , kPiLevel
  , ndProofDomain
  , ndDivisionStart
  , ndDivisionStep
  , ndDecisionHead
  , ndDecisionRule
  , ndDecisionRoute
  , ndDivisionGuard
  , ndDivisionWorker
  , ndDivision
  , ndBitTruth
  , ndBitResult
  , ndBitDecision
  , ndBitCase
  , ndBitCounter
  , ndBitEntry
  , ndBitCheck
  , ndTraceRejectDecl
  , ndBufNum
  , ndBufInfo
  , ndBufFastApp
  , ndBufFastBinder
  , ndBufFastConst
  , ndBufFastBVar
  , ndBufFastIe
  , ndBufFastLevel
  , ndBufFastIn
  , ndBufFastDispatch
  , ndParNoteUndeclFn
  , ndParCleanUndeclFn
  , ndParNThreadsFn
  , ndParCheckOneFbFn
  , ndParWorkerFn
  , ndParFlushQueueFn
  , ndParFlushFn
  , ndParFlushThmsFn
  , ndParEnqueueThmFn
  , ndParEnqueueFn
  , ndParFreeResourcesFn
  , ndParReportStatsFn
  , cloReset
  , cloCheckDefBidir ]

end Titanium.Codegen
