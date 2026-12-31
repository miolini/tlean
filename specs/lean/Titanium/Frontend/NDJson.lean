import Titanium.Kernel.Expr

namespace Titanium.Frontend

/-!
The Lean export format numbers names and levels from one, reserving zero
for the anonymous name and level zero. Expressions start at zero. The
native export environment reserves expression slot zero, so translate
both definitions and references. A reference must precede its use.
-/

/-- Linux private anonymous storage is zero-filled. Do not reserve swap
    for untouched sparse columns. Failed mappings cannot enter the reader. -/
def ndMapFlags : Nat := 2 + 32 + 16384
def ndMapProtection : Nat := 1 + 2
def ndMappingLive (address : Nat) : Bool :=
  address != 0 && address != 18446744073709551615

def ndHeapStatus (live : Bool) (reader release : Nat) : Nat :=
  if live && release == 0 then reader else 2

/-- The export heap uses sparse columns. Round a live allocation inward
    to 64 KiB boundaries before requesting base pages on Linux. The
    allocator keeps both edge pages and all allocation metadata. -/
def ndPageBlock : Nat := 65536
def ndPageSkip (address : Nat) : Nat := ndPageBlock - address % ndPageBlock
def ndPageBytes (size : Nat) : Nat := (size - ndPageBlock) / ndPageBlock * ndPageBlock

/-- For a buffered reader, only bytes returned by the last successful
    read belong to the stream. A short read preserves all those bytes. -/
def ndReadBlock : Nat := 2097152
def ndUnread (block : List UInt8) (position : Nat) (rest : List UInt8) : List UInt8 :=
  block.drop position ++ rest

/-- Primary `ie` indices map directly to `kernel_id = ie + 1` in
    `[1 .. ndAuxCommitBase)`. Auxiliary committed nodes (`strVal`,
    `byteArrayVal`, folded inductive headers) allocate monotonically in
    `[ndAuxCommitBase .. E_COMMIT_CAP)` so child indices always precede
    their parents while preserving `ie -> ie + 1` across the stream. -/
def ndAuxCommitBase : Nat := 120000000
def ndScopeMaskHi : Nat := 18446744073708503040
def ndDirectJoinHi (sa sb : Nat) : Nat :=
  if sa == 0 || sb == 0 then 0 else if Nat.blt sa sb then sb else sa
def ndDirectUnderHi (sb : Nat) : Nat :=
  if Nat.blt 1048576 sb then sb - 1048576 else sb
def ndScopeEmptyAllowed (hasLevelParam : Bool) : Bool := !hasLevelParam
def ndScopeReuseOK (prevCnt cnt : Nat) (same : Bool) : Bool :=
  Nat.blt 0 cnt && Nat.ble cnt 4 && prevCnt == cnt && same

/-- A mask selects one candidate. The full identity is always compared.
    The export reader can grow the table between declarations. -/
def ndMemoSmall : Nat := 2048
def ndMemoMedium : Nat := 8192
def ndMemoLarge : Nat := 262144
def ndMemoCapacity (expressions : Nat) : Nat :=
  if Nat.blt expressions 4096 then ndMemoSmall else
    if Nat.blt expressions 65536 then ndMemoMedium else ndMemoLarge

/-- A single declaration can generate far more expressions than the
    stream contains. Let a multi-argument contraction use the existing
    large table once the arena reaches the same threshold. The next
    record boundary chooses the usual input-based capacity. -/
def ndContractThreshold : Nat := 65536
def ndContractMask (mask frontier : Nat) : Nat :=
  if Nat.blt 0 mask && Nat.blt mask (ndMemoLarge-1) && Nat.ble ndContractThreshold frontier
  then ndMemoLarge-1 else mask

/-- Compare every child of a let entry at the same remaining depth.
    The body uses the existing de Bruijn binder convention. -/
def ndLetFields (ty value body : Bool) : Bool :=
  if ty then if value then body else false else false

/-- Compare a projection entry by its structure name, field index, and
    receiver expression at the same remaining depth. -/
def ndProjFields (sameOwner sameIdx receiver : Bool) : Bool :=
  if sameOwner && sameIdx then receiver else false

/-- Scalar leaf tags (nat literal, wide nat literal, free variable) match
    by exact payload word equality in signature comparison. -/
def ndExactAtomTag (tag : Nat) : Bool :=
  tag == 7 || tag == 10 || tag == 11

/-- A signature comparison may re-use a positive result from the same
    expression arena generation at exactly the recorded depth. -/
def ndExactCapacity : Nat := 32768

def ndInferenceDepth (mask legacy : Nat) : Nat :=
  if mask == 0 then legacy else Titanium.Kernel.streamTermDepth

def ndExactHit (gen saved x left y right fuel budget : Nat) : Bool :=
  gen != 0 && Nat.blt gen Titanium.Kernel.typeMemoBase &&
    gen == saved && x == left && y == right && fuel == budget

/-- An export declaration uses only previously stored type and body
    roots. Roll back the temporary expression suffix after a large check.
    Leave the level and parameter pools in place. -/
def ndScratchLimit : Nat := 64

/-- The export reader publishes a theorem body for delta reduction in
    formats 3.0 and 3.1 only. Mode 1 is the theorem case. Publication
    follows both kernel checking and validation of the Prop sort. -/
def ndProofRoot (modern checked prop : Bool) (mode body : Nat) : Nat :=
  if !modern && checked && prop && mode == 1 then body else 0

def ndCanRelease (mark stop ty value depth generation : Nat) : Bool :=
  Nat.blt 0 mark && Nat.blt (mark + ndScratchLimit) stop &&
  Nat.blt 0 ty && Nat.blt ty mark && Nat.blt value mark &&
  depth == 0 && Nat.blt generation Titanium.Kernel.typeMemoBase

def ndAfterCheck (mark stop ty value depth generation : Nat) : Nat :=
  if ndCanRelease mark stop ty value depth generation then mark else stop

/-- String components point to immutable, zero-terminated encoded text in the
    export heap. The numeric component range is disjoint. -/
def ndComponentBase : Nat := 4294967296
def ndParentStride : Nat := 8589934592
def ndDescriptor (parent : Nat) (numeric : Bool) (value : Nat) : Nat :=
  parent * ndParentStride + (if numeric then ndComponentBase else 0) + value
def ndNameBuckets : Nat := 1048576

def ndLineBound : Nat := 16777216
def ndNodeBound : Nat := 65536
def ndDepthBound : Nat := 64
/-- Positive kernel ids represent committed expressions. The empty
    slot is distinct from the first expression of the stream, whose
    external index is zero. -/
def ndExprEntry (word : Nat) : Option Nat :=
  if word == 0 then none else some word

def ndExprBound : Nat := 134217727
def ndCompactLimit : Nat := ndExprBound + 1
def ndNameBound : Nat := 2097152
def ndLevelBound : Nat := 524288
def ndTokenBound : Nat := 4096

/-- A bound variable carries a context index, independent of the number
of tokens in a row. Declaration checking enforces the actual scope. -/
def ndBVarIndex (i : Nat) : Option Nat :=
  if Nat.blt i Titanium.Kernel.streamBinderDepth then some i else none

/-- Kernel slot zero means missing. Reserve the last slot only when an
    anonymous constant or universe name occurs. Binder names and parent
    links remain raw export indices. -/
def ndAnonSlot : Nat := ndNameBound - 1
def ndSymbol (id : Nat) : Nat := if id == 0 then ndAnonSlot else id
def ndNameRoom (used : Bool) : Nat := if used then ndAnonSlot else ndNameBound

/-- Namespace prefixes and binder spellings are part of the export dictionary.
    Only symbols that the kernel uses need a declaration slot. -/
def ndSourceBound : Nat := 8388608
def ndDictionaryLimit (stream : Bool) : Nat :=
  if stream then ndSourceBound else ndNameBound

/-- Disjoint word columns between the kernel control block and declarations. -/
def ndLinkBase : Nat := 1048576
def ndKeyBase : Nat := ndLinkBase + ndSourceBound
def ndSlotBase : Nat := ndKeyBase + ndSourceBound
def ndSourceBase : Nat := ndSlotBase + ndSourceBound
def ndBucketBase : Nat := ndSourceBase + ndNameBound

/-- A missing source name cannot match a recognized parent, including the root. -/
def ndParentSlot (raw mapped : Nat) : Nat :=
  if raw == 0 then 0 else if mapped == 0 then ndNameBound else mapped

/-- Slot zero is the unassigned sentinel. A previously assigned name is
    still readable after exhaustion. Reserve the final slot for anonymous
    references only if the reference occurs before that slot is taken. -/
def ndChooseSlot (raw prior fresh : Nat) (anon : Bool) : Option Nat :=
  if raw == 0 then
    if Nat.blt fresh ndNameBound then some ndAnonSlot else none
  else if prior == 0 then
    if Nat.blt fresh (ndNameRoom anon) then some fresh else none
  else some prior

def ndInstall (table : Nat → Nat) (key value i : Nat) : Nat :=
  if i == key then value else table i

/-- Grouped structures may support projections independently of eta.
    The group header has already checked the result sort and indices. -/
def ndGroupProjects (modern requested imp : Bool) (ctors indices : Nat) : Bool :=
  (if modern then requested && !imp else true) && ctors == 1 && indices == 0

/-- Keep a byte for the scalar reader. It owns all line boundaries,
    EOF transitions and overflow checks. -/
def ndBatchWidth : Nat := 8
def ndBatchRoom (atByte available filled : Nat) : Bool :=
  Nat.blt (atByte + ndBatchWidth) available &&
  Nat.ble (filled + ndBatchWidth) ndLineBound

def ndAnyLF : List UInt8 → Bool
  | [] => false
  | b :: bs => (b.toNat == 10) || ndAnyLF bs

def ndBatchCopy (line chunk : List UInt8) : Option (List UInt8) :=
  if chunk.length == ndBatchWidth && !(ndAnyLF chunk) &&
      Nat.ble (line.length + ndBatchWidth) ndLineBound then some (line ++ chunk)
  else none

/-- Larger naturals use a stream-local table of decimal prefixes. Slot
    zero is the empty prefix. Each occupied slot stores its exact edge,
    so an open-addressing collision does not identify two literals. -/
def ndDecimalSlots : Nat := 524288
def ndDecimalDigits : Nat := 4096
def ndDecimalKey (parent digit : Nat) : Nat := parent * 10 + digit + 1
def ndFitsWord (acc digit : Nat) : Bool :=
  Nat.blt acc 1844674407370955161 || (acc == 1844674407370955161 && Nat.blt digit 6)

/-- Digits are listed from last to first, following the parents. -/
def ndSpells (table : Nat → Nat) (slot : Nat) : List Nat → Prop
  | [] => slot = 0
  | d :: ds => slot ≠ 0 ∧ d < 10 ∧ ∃ parent,
      table slot = ndDecimalKey parent d ∧ ndSpells table parent ds

/-- The visited tables are reused across declarations. The generation
    and full node index distinguish collisions in the direct-mapped table. -/
def ndVisitKey (generation node : Nat) : Nat := generation * 4294967296 + node

def ndDeclScoped (params : List Nat) (ty value : Kernel.Expr) : Bool :=
  Kernel.Level.natListUnique params && Kernel.Expr.levelParamsIn params ty &&
    Kernel.Expr.levelParamsIn params value

/-- A closed Boolean claim can be re-proved by a checked reflexivity
    term. This is a proof obligation, independent of the export name. -/
def ndBoolClaim (eqId boolId trueId : Nat) (lhs : Kernel.Expr) : Kernel.Expr :=
  .app (.app (.app (.const eqId [.succ .zero]) (.const boolId [])) lhs) (.const trueId [])

def ndBoolRefl (reflId boolId trueId : Nat) : Kernel.Expr :=
  .app (.app (.const reflId [.succ .zero]) (.const boolId [])) (.const trueId [])

def ndBoolObligation (quot flagged reserved : Bool) (levels : Nat)
    (eqReady boolReady shape : Bool) : Bool :=
  !quot && !flagged && !reserved && levels == 0 && eqReady && boolReady && shape

def ndBoolProved (eligible vacant constructed checked : Bool) : Bool :=
  eligible && vacant && constructed && checked

def ndProofSlot (i proof : Nat) (old : Nat → Nat) : Nat :=
  if i == 0 then proof else old i

def ndGeneratedMarker : String := "_@"
def ndContextMarker : String := "_hygCtx"
def ndHygieneMarker : String := "_hyg"

/-- A generated definition may retain the original singleton group.
    The name must descend from that original through the generated
    marker, a nonempty module path, two scope markers and numeric ids. -/
def ndCopyPath (parent generated modules serial context hygiene index : Bool) : Bool :=
  parent && generated && modules && serial && context && hygiene && index

def ndCopyStep (old fresh : Nat) (valid matched : Bool) : Bool :=
  valid && matched && Nat.blt 0 fresh && Nat.blt fresh old

def ndCopyShape (mode kind source target ty oldTy value oldValue : Nat)
    (nameOK paramsOK : Bool) : Bool :=
  mode == 0 && kind == 2 && Nat.blt 0 source && !(source == target) &&
    Nat.blt 0 ty && Nat.blt 0 value && ty == oldTy && value == oldValue &&
    nameOK && paramsOK

/-- A later source must still resolve to a matching, checked definition.
    The pending list stores pairs of slots, never usable declarations. -/
def ndQueueCopy (mode kind original copy : Nat) (path : Bool) : Bool :=
  mode == 0 && kind == 0 && Nat.blt 0 original && Nat.blt 0 copy &&
    !(original == copy) && path

def ndCopyLevelStep (left right x y : Nat) : Bool :=
  Nat.blt 0 left && Nat.blt 0 right && x == y

def ndCopyResolved (original copy ty ty' value value' n n' : Nat) (sameLevels : Bool) : Bool :=
  original == 2 && copy == 2 && Nat.blt 0 ty && Nat.blt 0 value &&
    ty == ty' && value == value' && n == n' && sameLevels

def ndCopiesComplete (resolved : Nat → Nat → Bool) : List (Nat × Nat) → Bool
  | [] => true
  | (a,b) :: more => resolved a b && ndCopiesComplete resolved more

/-- The generated name identifies a registered structure recursor.
    Its singleton group is the parent inductive, not a definition. -/
def ndRecCopyParent (owner group kind parent recKind : Nat)
    (primary structureOK ready : Bool) : Bool :=
  Nat.blt 0 owner && owner == group && kind == 3 && parent == owner &&
    recKind == 5 && primary && structureOK && ready

def ndRecCopyBinder (tag domain binder ty : Nat) : Bool :=
  tag == 4 && binder == 5 && domain == ty

/-- A named field accessor takes the structure parameters followed
    by the major premise. The final three binders are the motive,
    the minor premise and the major premise. -/
def ndAccessorParam (tag arg index seen : Nat) : Bool :=
  tag == 3 && arg == 0 && index == seen + 3

def ndAccessorHead (head kind fn major index : Nat) : Bool :=
  head == 2 && kind == 2 && Nat.blt 0 fn && major == 0 && index == 0

def ndAccessorBody (direct params lambdas : Nat) (projected : Bool) : Bool :=
  direct == 9 || (lambdas == params + 1 && projected)

def ndRecCopyField (app proj owner expected index left tag major : Nat) : Bool :=
  Nat.blt 0 left && app == 3 && proj == 9 && owner == expected &&
    index == left - 1 && tag == 0 && major == 0

def ndRecCopyMinor (tag index : Nat) : Bool := tag == 0 && index == 1

def ndRecCopyShape (cert path levels : Bool) (ty src : Nat)
    (binders fields minor : Bool) : Bool :=
  cert && path && levels && Nat.blt 0 ty && ty == src && binders && fields && minor

def ndCopyGroup (identical copy : Bool) : Bool := identical || copy

def ndCopyAccepted (group inScope checked : Bool) : Bool := group && inScope && checked

def ndCtorArity (params fields : Nat) : Nat := params + fields
def ndRuleArity (params motives minors fields : Nat) : Nat :=
  params + motives + minors + fields

def ndVersions : List String := ["3.0.0", "3.1.0", "3.2.0"]

/-- Keywords are matched against complete decoded strings. They are never
    identified by a hash or by the first characters of a name. -/
def ndKeywords : List String :=
  [ "meta", "exporter", "format", "lean", "version", "githash", "name"
  , "in", "num", "str", "pre", "i", "il", "succ", "max", "imax", "param"
  , "ie", "bvar", "sort", "const", "us", "app", "fn", "arg", "lam", "forallE"
  , "type", "body", "binderInfo", "default", "implicit", "strictImplicit"
  , "instImplicit", "letE", "value", "nondep", "proj", "typeName", "idx"
  , "struct", "natVal", "strVal", "mdata", "expr", "data", "def", "thm"
  , "opaque", "levelParams", "isUnsafe", "all", "hints", "safety", "safe"
  , "regular", "abbrev", "axiom", "quot", "kind", "ctor", "lift", "ind"
  , "inductive", "types", "ctors", "recs", "numParams", "numIndices"
  , "numNested", "isRec", "isReflexive", "induct", "cidx", "numFields"
  , "hasEta", "hasLargeElim", "hasProjections", "isImpredicative", "isK"
  , "numMotives", "numMinors", "rules", "nfields", "rhs", "k", "Nat"
  , "true", "false", "null", "String", "zero", "add", "mul", "sub", "pow"
  , "div", "mod", "beq", "ble", "Eq", "refl", "Bool", "rec"
  , "Nonempty", "Iff", "intro", "Classical", "choice", "propext"
  , "Quot", "mk", "sound", "sorryAx"
  , "byteArrayVal", "List", "nil", "cons", "Array", "ByteArray", "UInt8"
  , "ofNat", "Char", "ofList", "pred", "modCore", "go", "shiftLeft", "shiftRight"
  , "land", "lor", "xor", "WellFounded", "fix"
  ]

section
variable {A : Type}

/-- Signatures are built once for two interpretations. The reference
    specification builds kernel expressions and the lowering constructs
    the same binders in the export arena. Binder numbers count from zero
    at the innermost binder. Only argument names may differ. -/
def ndChoiceShape (pi ap : A → A → A) (v : Nat → A) (u nonempty : A) : A :=
  pi u (pi (ap nonempty (v 0)) (v 1))

def ndNonemptyIntroShape (pi ap : A → A → A) (v : Nat → A) (u nonempty : A) : A :=
  pi u (pi (v 0) (ap nonempty (v 1)))

def ndIffIntroShape (pi ap : A → A → A) (v : Nat → A) (p iff : A) : A :=
  pi p (pi p (pi (pi (v 1) (v 1)) (pi (pi (v 1) (v 3)) (ap (ap iff (v 3)) (v 2)))))

def ndPropExtShape (pi ap : A → A → A) (v : Nat → A) (p iff eq : A) : A :=
  pi p (pi p (pi (ap (ap iff (v 1)) (v 0)) (ap (ap (ap eq p) (v 2)) (v 1))))

def ndQuotFor (pi : A → A → A) (v : Nat → A) (u p body : A) : A :=
  pi u (pi (pi (v 0) (pi (v 1) p)) body)

def ndQuotCtorShape (pi ap : A → A → A) (v : Nat → A) (u p q : A) : A :=
  ndQuotFor pi v u p (pi (v 1) (ap (ap q (v 2)) (v 1)))

def ndQuotLiftShape (pi ap : A → A → A) (v : Nat → A) (u p w q eq : A) : A :=
  let same := ap (ap (ap eq (v 4)) (ap (v 3) (v 2))) (ap (v 3) (v 1))
  let respect := pi (v 3) (pi (v 4) (pi (ap (ap (v 4) (v 1)) (v 0)) same))
  ndQuotFor pi v u p (pi w (pi (pi (v 2) (v 1))
    (pi respect (pi (ap (ap q (v 4)) (v 3)) (v 3)))))

def ndQuotIndShape (pi ap : A → A → A) (v : Nat → A) (u p q mk : A) : A :=
  let motive := pi (ap (ap q (v 1)) (v 0)) p
  let minor := pi (v 2) (ap (v 1) (ap (ap (ap mk (v 3)) (v 2)) (v 0)))
  ndQuotFor pi v u p (pi motive (pi minor
    (pi (ap (ap q (v 3)) (v 2)) (ap (v 2) (v 0)))))

def ndQuotSoundShape (pi ap : A → A → A) (v : Nat → A) (u p q mk eq : A) : A :=
  let wrap := ap (ap mk (v 4)) (v 3)
  let same := ap (ap (ap eq (ap (ap q (v 4)) (v 3))) (ap wrap (v 2))) (ap wrap (v 1))
  ndQuotFor pi v u p (pi (v 1) (pi (v 2) (pi (ap (ap (v 2) (v 1)) (v 0)) same)))

def ndHoleShape (pi : A → A → A) (v : Nat → A) (u b : A) : A :=
  pi u (pi b (v 1))

end

def ndAuthorizePrimitive (allowedName safe checkedType exactSignature prerequisites : Bool) : Bool :=
  allowedName && safe && checkedType && exactSignature && prerequisites


/-- Interpret decoded scalar values as applications of the checked
    element conversion and list constructors. The native reader builds
    the reversed sequence while decoding the input. -/
def ndLiteralList (nil cons convert : Titanium.Kernel.Expr) (values : List Nat) :
    Titanium.Kernel.Expr :=
  values.reverse.foldl (fun acc value =>
    .app (.app cons (.app convert (.lit (.natVal value)))) acc) nil

/-- Check the list from the empty suffix outward, before checking
the final String or ByteArray application. Each step gets its own
bounded call to the ordinary type checker. -/
def ndLiteralFuel : Nat := 512

/-- The decoder compacts string data into a zero-terminated buffer.
255 never occurs in UTF-8. Only an escaped zero in a string literal
or name component may use this internal byte after validation. -/
def ndZeroMarker : Nat := 255
def ndZeroAllowed (key : Nat) (value component : Bool) : Bool :=
  Nat.blt 0 key && (value || component)

def ndCompactByte (payload : Bool) (byte : Nat) : Option Nat :=
  if byte == 0 then
    if payload then some ndZeroMarker else none
  else if Nat.blt byte 245 then some byte else none

def ndRestoreByte (byte : Nat) : Nat :=
  if byte == ndZeroMarker then 0 else byte


def ndCheckedList (check : Titanium.Kernel.Expr → Bool)
    (nil cons convert : Titanium.Kernel.Expr) : List Nat → Option Titanium.Kernel.Expr
  | [] => if check nil then some nil else none
  | x :: xs =>
    match ndCheckedList check nil cons convert xs with
    | none => none
    | some tail =>
      let cell := Titanium.Kernel.Expr.app (.app cons (.app convert (.lit (.natVal x)))) tail
      if check cell then some cell else none

/-- The payload contains the checked expansion, its result type and
    the decoded values in reverse order. Equality compares the type and
    the entire sequence. Ordinary reduction can open the expansion. -/
def ndSameLiteral (typeA typeB : Nat) (xs ys : List Nat) : Bool :=
  typeA == typeB && xs == ys

def ndHexByte (high low : Nat) : Nat := high * 16 + low

def ndTextPoint (bytes : Bool) (v : Nat) : Bool :=
  if bytes then Nat.blt v 256
  else Nat.blt v 1114112 && (Nat.blt v 55296 || !(Nat.blt v 57344))

/-- Registration of binary subtraction requires the predecessor and
    subtraction equations at arbitrary natural-number arguments. -/
def ndSubEquations (f : Nat → Nat → Nat) (p : Nat → Nat) : Prop :=
  p 0 = 0 ∧ (∀ n, p (n+1) = n) ∧ (∀ x, f x 0 = x) ∧
    (∀ x y, f x (y+1) = p (f x y))

/-- The 3.2 quotient type lives in Sort (max 1 u). In the earlier
    formats it lives in Sort u. Use this level in Quot.sound too. -/
def ndQuotLevel (modern : Bool) (u : Titanium.Kernel.Level) : Titanium.Kernel.Level :=
  if modern then .max (.succ .zero) u else u

def ndExprSlot (i : Nat) : Nat := i + 1

def ndExprRef (next i : Nat) : Option Nat :=
  if Nat.blt i next && Nat.blt i ndExprBound then some (ndExprSlot i) else none

/-- A compact record is an exact spelling of a supported expression
    object. A miss restarts the ordinary reader at the same line. -/
def ndCompactIndex (next source : Nat) : Bool :=
  Nat.beq next source && Nat.blt source ndExprBound

def ndCompactApp (next id fn arg : Nat) : Option (List Nat) :=
  if ndCompactIndex next id && Nat.blt fn next && Nat.blt arg next
  then some [ndExprSlot id, ndExprSlot fn, ndExprSlot arg] else none

def ndCompactBinder (next names id info name ty body : Nat) : Option (List Nat) :=
  if ndCompactIndex next id && Nat.blt info 4 && Nat.blt name names &&
      Nat.blt ty next && Nat.blt body next
  then some [ndExprSlot id, info, name, ndExprSlot ty, ndExprSlot body] else none

def ndCompactConst (next names hole id name : Nat) : Option (List Nat) :=
  if ndCompactIndex next id && Nat.blt 0 name && Nat.blt name names && name != hole
  then some [ndExprSlot id, name] else none

def ndCompactDigit (acc digit : Nat) : Nat := 10 * acc + digit

/-- Metadata does not affect the type or value of an expression. A metadata
    node has its own fresh index and shares the previously checked term. -/
def ndMetadataRef (next i : Nat) : Option (Nat × Nat) :=
  match ndExprRef next i with
  | some slot => some (ndExprSlot next, slot)
  | none => none

/-- Check the syntactic prefix first and the complete telescope after
    reduction. Any missing binder or trailing binder is an error. -/
def ndInductiveArity (initial actual params indices : Nat) (endsInSort : Bool) : Bool :=
  Nat.ble initial (params + indices) && actual == params + indices && endsInSort

/-- Lean 4.38 exports five flags in place of isReflexive. These are
    descriptive fields. A flag cannot grant an elimination rule. -/
def ndInductiveFields (v32 : Bool) : Nat := if v32 then 15 else 11

/-- Version 3.2 omits computation rules for minor premises if the
    inductive does not have large elimination. The minor count stays. -/
def ndRuleCount (modern largeElim : Bool) (ctors : Nat) : Nat :=
  if modern && !largeElim then 0 else ctors

/-- A direct block of closed predicates can share a Prop-valued motive
    telescope. In 3.2 these recursors have minor premises but no rules. -/
def ndPredicateGroup (modern large : Bool) (params levels direct motives : Nat) : Bool :=
  modern && !large && params == 0 && levels == 0 && direct == motives

/-- Impredicativity is a single choice for a mutual block. The two
    values must agree, including blocks whose types all live in Prop. -/
def ndGroupImp (first current : Bool) : Bool := first == current

/-- Each minor for a nullary constructor applies the corresponding
    motive to that constructor, under the preceding minor binders. -/
def ndPredicateMinor (motives family prior ctor : Nat) : Kernel.Expr :=
  .app (.bvar (motives - (family + 1) + prior)) (.const ctor [])

/-- A block of relations shares a parameter telescope. Its members may
    have different indices, but every motive maps a proof to Prop. -/
def ndRelationGroup (recursive : Bool) (direct motives params levels recLevels : Nat) : Bool :=
  recursive && Nat.blt 1 direct && direct == motives && Nat.blt params 32 &&
  levels == 0 && recLevels == 0

def ndRelationHeader (modern recFlag imp large projections : Bool) (params indices : Nat) : Bool :=
  recFlag && Nat.blt indices 32 && Nat.blt (params + indices) 33 &&
  (!modern || (imp && !large && !projections))

def ndRelationMark (before locals : Nat) : Nat :=
  if locals == 0 then (if before == 0 then 1 else before) else 2

def ndRelationComplete (modern reflexive : Bool) (mark : Nat) : Bool :=
  Nat.blt 0 mark && (modern || reflexive == (mark == 2))

def ndRelationRoom (shared fields : Nat) : Bool :=
  Nat.blt (shared + (fields + fields)) 256

/-- Apply field variables from oldest to newest, above the hypotheses. -/
def ndRelationVars (base : Kernel.Expr) (low : Nat) : Nat → Kernel.Expr
  | 0 => base
  | n+1 => .app (ndRelationVars base (low+1) n) (.bvar low)

/-- Replay the already shifted indices in the original order. -/
def ndRelationAt (base : Kernel.Expr) : List Kernel.Expr → Kernel.Expr
  | [] => base
  | x :: xs => ndRelationAt (.app base x) xs

/-- Move references to the shared parameters past motives and earlier
    minors, leaving locally bound indices and earlier fields unchanged. -/
def ndRelationMove (dom : Kernel.Expr) (gap localCount later : Nat) : Kernel.Expr :=
  Kernel.Expr.lift later 0 (Kernel.Expr.lift gap localCount dom)

def ndRelationOwner (owner params gap indices : Nat) : Kernel.Expr :=
  ndRelationVars (ndRelationVars (.const owner []) (gap + indices) params) 0 indices

def ndRelationTail (gap slot indices : Nat) : Kernel.Expr :=
  ndRelationVars (.bvar (gap + indices - slot)) 0 (indices+1)

def ndRelationClose (rule : Bool) (domains : List Kernel.Expr) (body : Kernel.Expr) : Kernel.Expr :=
  if rule then domains.foldr Kernel.Expr.lam body else domains.foldr Kernel.Expr.forallE body

def ndRelationMajor (fields prior field locals : Nat) : Kernel.Expr :=
  ndRelationVars (.bvar (fields - (field+1) + prior + locals)) 0 locals

def ndRelationHyp (gap fields prior field slot : Nat) (domains indices : List Kernel.Expr) : Kernel.Expr :=
  ndRelationClose false domains
    (.app (ndRelationAt (.bvar (gap + fields + prior + domains.length - (slot+1))) indices)
      (ndRelationMajor fields prior field domains.length))

def ndRelationCall (rid shared fields field : Nat) (domains indices : List Kernel.Expr) : Kernel.Expr :=
  ndRelationClose true domains
    (.app (ndRelationAt (ndRelationVars (.const rid []) (fields + domains.length) shared) indices)
      (ndRelationMajor fields 0 field domains.length))

def ndRelationConclusion (ctor params gap fields prior slot : Nat) (indices : List Kernel.Expr) : Kernel.Expr :=
  .app (ndRelationAt (.bvar (gap + fields + prior - (slot+1))) indices)
    (ndRelationVars (ndRelationVars (.const ctor []) (gap + fields + prior) params) prior fields)

def ndRelationClause (domains recursiveArgs result inferred : Bool) : Bool :=
  domains && recursiveArgs && result && inferred

def ndRelationPrefix (domains : List Kernel.Expr) (body : Kernel.Expr) : Kernel.Expr :=
  domains.foldr Kernel.Expr.forallE body

def ndRelationMotive (owner params slot : Nat) (domains : List Kernel.Expr) : Kernel.Expr :=
  ndRelationPrefix domains (.forallE (ndRelationOwner owner params slot domains.length) (.sort .zero))

/-- A non-nested mutual data block can add an elimination universe to
    its recursors. Every indexed minor and computation rule is checked. -/
def ndIndexedBlock (recursive : Bool) (direct motives params levels recLevels indices : Nat) : Bool :=
  recursive && Nat.blt 1 direct && direct == motives && Nat.blt params 32 &&
    levels == 0 && recLevels == 1 && Nat.blt 0 indices

def ndIndexedHeader (modern recFlag imp large : Bool) (params indices : Nat) : Bool :=
  recFlag && Nat.blt indices 32 && Nat.blt (params + indices) 33 &&
    (!modern || (!imp && large))

def ndIndexedMotive (owner params slot u : Nat) (domains : List Kernel.Expr) : Kernel.Expr :=
  ndRelationPrefix domains
    (.forallE (ndRelationOwner owner params slot domains.length) (.sort (.param u)))

def ndIndexedCall (rid u shared fields field : Nat) (domains indices : List Kernel.Expr) : Kernel.Expr :=
  ndRelationClose true domains
    (.app (ndRelationAt (ndRelationVars (.const rid [.param u]) (fields + domains.length) shared) indices)
      (ndRelationMajor fields 0 field domains.length))

/-- Construct a relation family, constructor, or recursor constant with the
    block's universe parameters, prepending the elimination universe for
    large-eliminating recursors. -/
def ndRelConstLevels (prependU predicate : Bool) (u : Nat) (levels : List Nat) :
    List Kernel.Level :=
  let base := levels.map Kernel.Level.param
  if prependU && !predicate then Kernel.Level.param u :: base else base

def ndRelConst (cid : Nat) (prependU predicate : Bool) (u : Nat) (levels : List Nat) :
    Kernel.Expr :=
  .const cid (ndRelConstLevels prependU predicate u levels)

/-- Polymorphic mutual relations require matching recursor level counts
    (Prop / predicate elimination) and keep large-eliminating indexed blocks
    monomorphic until constructor field-level bounds are checked. -/
def ndPolyRelationGroup (recursive : Bool) (direct motives params levels recLevels indices : Nat) :
    Bool :=
  recursive && Nat.blt 1 direct && direct == motives && Nat.blt params 32 &&
    Nat.blt levels 128 &&
    (recLevels == levels || (levels == 0 && Nat.blt 0 indices && recLevels == 1))

def ndPolyRelationPredicate (predicate : Bool) (levels recLevels : Nat) : Bool :=
  predicate == (recLevels == levels)

def ndPolyRelationOwner (owner params gap indices : Nat) (levels : List Nat) : Kernel.Expr :=
  ndRelationVars (ndRelationVars (ndRelConst owner false true 0 levels) (gap + indices) params)
    0 indices

def ndRelationRule (minor fields : Nat) (calls : List Kernel.Expr) : Kernel.Expr :=
  calls.foldl Kernel.Expr.app (ndRelationVars (.bvar minor) 0 fields)

/-- Ordinary checked trees and their one-field wrappers. Only the outer
    wrapper exposes a value parameter to a new nested declaration. -/
def ndTreeCert : Nat := 8
def ndIndexedTreeCert : Nat := 9
def ndMapCert : Nat := 10

def ndTreeParams (u v : Kernel.Level) (dependent : Bool) (body : Kernel.Expr) : Kernel.Expr :=
  .forallE (.sort (.succ u))
    (.forallE (if dependent then .forallE (.bvar 0) (.sort (.succ v)) else .sort (.succ v)) body)

def ndTreeType (u v : Kernel.Level) : Kernel.Expr :=
  ndTreeParams u v true (.sort (.max (.succ u) (.succ v)))

def ndTreeAt (id : Nat) (u v : Kernel.Level) (n : Nat) : Kernel.Expr :=
  .app (.app (.const id [u,v]) (.bvar (n+1))) (.bvar n)

def ndTreeInner (id natId : Nat) (u v : Kernel.Level) : Kernel.Expr :=
  ndTreeParams u v true (.forallE (.const natId []) (.forallE (.bvar 2)
    (.forallE (.app (.bvar 2) (.bvar 0)) (.forallE (ndTreeAt id u v 3)
      (.forallE (ndTreeAt id u v 4) (ndTreeAt id u v 5))))))

def ndTreeLeaf (id : Nat) (u v : Kernel.Level) : Kernel.Expr :=
  ndTreeParams u v true (ndTreeAt id u v 0)

def ndTreeEligible (levels params indices ctors inner leaf : Nat)
    (recurs knownNat family branch empty : Bool) : Bool :=
  levels == 2 && params == 2 && indices == 0 && ctors == 2 && recurs && knownNat &&
    inner == 5 && leaf == 0 && family && branch && empty

/-- The comparator mentions the key and a closed result. Both optional
    annotation constants are closed. No occurrence of the value is allowed. -/
def ndMapComparator (result : Kernel.Expr) : Kernel.Expr :=
  .forallE (.bvar 1) (.forallE (.bvar 2) result)

def ndMapOrderOK (arrow result wrapper script : Bool) (decorated : Bool) : Bool :=
  arrow && result && (!decorated || (wrapper && script))

def ndMapType (u v : Kernel.Level) (dependent : Bool) (cmp : Kernel.Expr) : Kernel.Expr :=
  ndTreeParams u v dependent (.forallE cmp (.sort (.max (.succ u) (.succ v))))

def ndMapField (inner : Nat) (u v : Kernel.Level) (dependent : Bool) : Kernel.Expr :=
  if dependent then ndTreeAt inner u v 1 else
    .app (.app (.app (.const inner [u,v]) (.bvar 2)) (.lam (.bvar 2) (.bvar 2))) (.bvar 0)

def ndMapCtor (id inner : Nat) (u v : Kernel.Level) (dep : Bool) (cmp : Kernel.Expr) : Kernel.Expr :=
  ndTreeParams u v dep (.forallE cmp (.forallE (ndMapField inner u v dep)
    (.app (.app (.app (.const id [u,v]) (.bvar 3)) (.bvar 2)) (.bvar 1))))

def ndMapEligible (levels params indices ctors fields : Nat)
    (recurs comparator inner family ctor : Bool) : Bool :=
  levels == 2 && params == 3 && indices == 0 && ctors == 1 && !recurs && fields == 1 &&
    comparator && inner && family && ctor

def ndMapUse (predicate : Bool) (kind mark params : Nat) : Bool :=
  !predicate && kind == 3 && mark == ndMapCert && params == 3

def ndTreeMotive (predicate : Bool) (kind mark params args : Nat) : Bool :=
  !predicate && kind == 3 && params == args && ((mark == ndTreeCert && args == 2) ||
    ((mark == ndIndexedTreeCert || mark == ndMapCert) && args == 3))

/-- The prefix including the key and the comparator are forbidden
    positions. Only the middle parameter has the field polarity. -/
def ndMapNegative (fuel : Nat) (application keyBad valueBad comparatorBad : Bool) : Bool :=
  fuel == 0 || !application || keyBad || valueBad || comparatorBad

def ndUniformCert : Nat := 7

def ndUniformShape (levels params indices nested : Nat) (recursive validType allCtors : Bool) : Bool :=
  levels == 1 && params == 1 && indices == 0 && nested == 0 &&
    !recursive && validType && allCtors

def ndUniformUse (predicate : Bool) (kind mark params : Nat) : Bool :=
  !predicate && kind == 3 && mark == ndUniformCert && params == 1

/-- Data wrappers store either a list of their sole parameter or a
    list of pairs of their two parameters. The list and the pair must
    already have passed their independent signature checks. -/
def ndPairListCert : Nat := 5
def ndSingleListCert : Nat := 6

def ndSingleListCtor (id list : Nat) (u : Kernel.Level) : Kernel.Expr :=
  .forallE (.sort (.succ u)) (.forallE (.app (.const list [u]) (.bvar 0))
    (.app (.const id [u]) (.bvar 1)))

def ndPairListCtor (id list pair : Nat) (u v : Kernel.Level) : Kernel.Expr :=
  .forallE (.sort (.succ u)) (.forallE (.sort (.succ v))
    (.forallE (.app (.const list [.max u v]) (.app (.app (.const pair [u,v]) (.bvar 1)) (.bvar 0)))
      (.app (.app (.const id [u,v]) (.bvar 2)) (.bvar 1))))

def ndListWrapper (params indices levels ctors fields : Nat) (recursive listOK pairOK
    family ctor : Bool) : Nat :=
  if indices == 0 && params == levels && ctors == 1 && fields == 1 &&
      !recursive && listOK && family && ctor then
    if params == 1 then ndSingleListCert
    else if params == 2 && pairOK then ndPairListCert else 0
  else 0

def ndWrapperUse (predicate : Bool) (kind mark params : Nat) : Bool :=
  !predicate && kind == 3 && ((mark == ndPairListCert && params == 2) ||
    (mark == ndSingleListCert && params == 1))

/-- Certificates for one or two parameters checked in every field of
    every constructor. The last parameter may occur under previously
    certified unary types or to the right of a closed constant domain. -/
def ndUnaryDataCert : Nat := 11
def ndBinaryDataCert : Nat := 12

def ndDataHead (predicate : Bool) (kind mark arity : Nat) : Bool :=
  !predicate && kind == 3 &&
    ((mark == ndUnaryDataCert && arity == 1) || (mark == ndBinaryDataCert && arity == 2))

/-- Only the two-parameter field certificate validates both positions.
    Map prefixes use the same split with a forbidden final comparator. -/
def ndBinaryRole (predicate : Bool) (kind mark arity : Nat) : Nat :=
  if ndDataHead predicate kind mark arity && arity == 2 then 7 else 2

def ndPrefixSplit (role : Nat) : Bool := role == 6 || role == 7

def ndFinalPolarity (role : Nat) : Nat :=
  if role == 6 then 1 else if role == 7 then 2 else role

def ndBothNegative (fuel : Nat) (app headBad firstBad lastBad : Bool) : Bool :=
  fuel == 0 || !app || headBad || firstBad || lastBad

def ndDataShape (count levels params indices mark : Nat) (signature fields : Bool) : Bool :=
  count == 1 && (params == 1 || params == 2) && (levels == 0 || levels == params) &&
    indices == 0 && mark == 0 && signature && fields

def ndDataParam (arity depth index : Nat) : Bool :=
  index == depth || (arity == 2 && index == depth + 1)

def ndDataType (u v out : Kernel.Level) (arity : Nat) : Kernel.Expr :=
  .forallE (.sort u) (if arity == 2 then .forallE (.sort v) (.sort out) else .sort out)

def ndDataResult (head : Kernel.Expr) (arity depth : Nat) : Kernel.Expr :=
  .app (if arity == 2 then .app head (.bvar (depth+1)) else head) (.bvar depth)

def ndDataClosed (owner : Nat) : Kernel.Expr → Bool
  | .const id _ => !(id == owner)
  | .bvar _ => false
  | .sort _ => false
  | .app _ _ => false
  | .lam _ _ => false
  | .forallE _ _ => false
  | .letE _ _ _ => false
  | .lit _ => false
  | .proj _ _ _ => false

def ndDataUnary (kind arity mark : Nat) : Bool :=
  kind == 3 && arity == 1 &&
    (mark == 1 || mark == ndSingleListCert || mark == ndUniformCert || mark == ndUnaryDataCert)

def ndDataField (unary : Nat → Bool) (owner arity : Nat) (head : Kernel.Expr)
    (same : Kernel.Expr → Kernel.Expr → Bool) : Nat → Nat → Kernel.Expr → Bool
  | 0, _, _ => false
  | fuel+1, depth, field =>
    match field with
    | .bvar i => ndDataParam arity depth i
    | .const id _ => !(id == owner)
    | .forallE dom body =>
      ndDataClosed owner dom && ndDataField unary owner arity head same fuel (depth+1) body
    | .app fn arg =>
      match fn with
      | .const id us =>
        if id == owner then arity == 1 && same (.const id us) head && same arg (.bvar depth)
        else unary id && ndDataField unary owner arity head same fuel depth arg
      | .bvar _ => false
      | .sort _ => false
      | .app _ _ => false
      | .lam _ _ => false
      | .forallE _ _ => false
      | .letE _ _ _ => false
      | .lit _ => false
      | .proj _ _ _ => false
    | .sort _ => false
    | .lam _ _ => false
    | .letE _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false

def ndDataCtor (prefixOK fieldsOK exactResult : Bool) : Bool :=
  prefixOK && fieldsOK && exactResult

/-- Inspect a candidate application or binder without committing to
    its shape. A mismatch cannot publish a certificate. -/
def ndProbeChild (tag needed slot : Nat) : Nat :=
  if tag == needed then slot else 0

/-- Three-parameter sum with a pair, a single payload and an empty
    case. Every field is a parameter. Only the last parameter is
    exposed to the positive occurrence check of a nested family. -/
def ndChoiceCert : Nat := 4

def ndChoiceParams (u v w : Kernel.Level) (body : Kernel.Expr) : Kernel.Expr :=
  .forallE (.sort (.succ u)) (.forallE (.sort (.succ v))
    (.forallE (.sort (.succ w)) body))

def ndChoiceType (u v w : Kernel.Level) : Kernel.Expr :=
  ndChoiceParams u v w (.sort (.max (.max (.succ u) (.succ v)) (.succ w)))

def ndChoiceResult (id : Nat) (u v w : Kernel.Level) (n : Nat) : Kernel.Expr :=
  .app (.app (.app (.const id [u,v,w]) (.bvar (n+2))) (.bvar (n+1))) (.bvar n)

def ndChoicePair (id : Nat) (u v w : Kernel.Level) : Kernel.Expr :=
  ndChoiceParams u v w (.forallE (.bvar 2) (.forallE (.bvar 2) (ndChoiceResult id u v w 2)))

def ndChoiceSingle (id : Nat) (u v w : Kernel.Level) : Kernel.Expr :=
  ndChoiceParams u v w (.forallE (.bvar 0) (ndChoiceResult id u v w 1))

def ndChoiceEmpty (id : Nat) (u v w : Kernel.Level) : Kernel.Expr :=
  ndChoiceParams u v w (ndChoiceResult id u v w 0)

def ndChoiceEligible (params indices levels ctors pair single empty : Nat)
    (recursive family first second third : Bool) : Bool :=
  params == 3 && indices == 0 && levels == 3 && ctors == 3 &&
    pair == 2 && single == 1 && empty == 0 &&
    !recursive && family && first && second && third

def ndChoiceUse (predicate : Bool) (kind mark params : Nat) : Bool :=
  !predicate && kind == 3 && mark == ndChoiceCert && params == 3

def ndChoiceMotive (predicate : Bool) (kind mark params outer inner head : Nat) : Bool :=
  ndChoiceUse predicate kind mark params && outer == 3 && inner == 3 && head == 2

/-- The certificate for a binary product is distinct from the unary
    container and dependent witness certificates. It is granted after
    checking the actual type and the sole constructor, independently
    of their names. Only the final argument gains a positive position. -/
def ndProductCert : Nat := 3

def ndProductType (u v : Kernel.Level) : Kernel.Expr :=
  .forallE (.sort (.succ u)) (.forallE (.sort (.succ v))
    (.sort (.max (.succ u) (.succ v))))

def ndProductCtor (id : Nat) (u v : Kernel.Level) : Kernel.Expr :=
  .forallE (.sort (.succ u)) (.forallE (.sort (.succ v))
    (.forallE (.bvar 1) (.forallE (.bvar 1)
      (.app (.app (.const id [u,v]) (.bvar 3)) (.bvar 2)))))

def ndProductEligible (params indices levels ctors fields : Nat)
    (recursive validType validCtor : Bool) : Bool :=
  params == 2 && indices == 0 && levels == 2 && ctors == 1 && fields == 2 &&
    !recursive && validType && validCtor

def ndProductUse (predicate : Bool) (kind mark params : Nat) : Bool :=
  !predicate && kind == 3 && mark == ndProductCert && params == 2

def ndProductMotive (predicate : Bool) (kind mark params fn head : Nat) : Bool :=
  ndProductUse predicate kind mark params && fn == 3 && head == 2

/-- A closed recursive family may also have a Prop-valued recursor
    through monomorphic unary containers. Every field is recursive in
    this fragment, so each is followed in the minor by one hypothesis
    after all the fields have been introduced. -/
def ndNestedSmall (params levels direct motives : Nat) : Bool :=
  params == 0 && levels == 0 && direct == 1 && Nat.blt direct motives

def ndSmallHyp (depth fields ordinal family : Nat) : Kernel.Expr :=
  .app (.bvar (depth + fields + ordinal - (family + 1))) (.bvar (fields - 1))

def ndSmallResult (depth fields family : Nat) (major : Kernel.Expr) : Kernel.Expr :=
  .app (.bvar (depth + (fields + fields) - (family + 1))) major

/-- One uniform parameter, a closed index domain and two mutual
    motives. The final minor eliminates the witness container. -/
def ndWitnessGroup (params levels indices direct motives count minors : Nat) : Bool :=
  params == 1 && levels == 0 && indices == 1 && direct == 1 && motives == 2 &&
    count + 1 == minors

/-- At depth d the parameter is d-1 binders away. Inside the
    predicate lambda its index is d. -/
def ndWitnessPredicate (family depth : Nat) (index : Kernel.Expr) : Kernel.Expr :=
  .lam index (.app (.app (.const family []) (.bvar depth)) (.bvar 0))

def ndWitnessHyp (depth fields ordinal : Nat) : Kernel.Expr :=
  .app (.bvar (depth + fields + ordinal - 3)) (.bvar (fields - 1))

def ndWitnessMinor (family depth : Nat) (index intro : Kernel.Expr) : Kernel.Expr :=
  let h := ndWitnessPredicate family (depth + 1) index
  let p := ndWitnessPredicate family (depth + 3) index
  let major := Kernel.Expr.app (.app (.app (.app intro index) p) (.bvar 2)) (.bvar 1)
  .forallE index (.forallE (.app h (.bvar 0))
    (.forallE (.app (.app (.bvar depth) (.bvar 1)) (.bvar 0)) (.app (.bvar depth) major)))

def ndWitnessTail (family shared : Nat) (index carrier : Kernel.Expr) (direct : Bool) :
    Kernel.Expr :=
  if direct then
    .forallE index (.forallE (.app (.app (.const family []) (.bvar shared)) (.bvar 0))
      (.app (.app (.bvar shared) (.bvar 1)) (.bvar 0)))
  else
    .forallE (.app carrier (ndWitnessPredicate family shared index))
      (.app (.bvar (shared - 2)) (.bvar 0))

/-- Nat literals use the built-in interpretation only after kernel
    admission of the unparameterized zero and unary successor signature. -/
def ndNatSignature (params indices levels constructors : Nat)
    (isType zeroIsNat succIsNatToNat : Bool) : Bool :=
  params == 0 && indices == 0 && levels == 0 && constructors == 2 &&
    isType && zeroIsNat && succIsNatToNat

/-- The primitive equality reduction requires the admitted Eq type and
    nullary reflexivity constructor, including the universe argument.
    A declaration name or the exported k flag alone cannot enable it. -/
def ndEqType (u : Nat) : Kernel.Expr :=
  .forallE (.sort (.param u)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))

def ndReflType (eq u : Nat) : Kernel.Expr :=
  .forallE (.sort (.param u)) (.forallE (.bvar 0)
    (.app (.app (.app (.const eq [.param u]) (.bvar 1)) (.bvar 0)) (.bvar 0)))

/-- Each checked declaration is represented by its name, type slot, body
    slot and universe parameters, in the order consumed by the kernel. -/
def ndDefinition (next name ty value : Nat) (params : List Nat) : Option (List Nat) :=
  match ndExprRef next ty with
  | none => none
  | some t =>
    match ndExprRef next value with
    | none => none
    | some v => some (name :: t :: v :: params)

/-- A failed parse or kernel check is sticky. No declarations are committed
    after a failure. No header, or a header without a declaration, is not
    a successful proof check. -/
structure NDStream where
  header : Bool
  failed : Bool
  committed : Nat

def ndStart : NDStream := ⟨false, false, 0⟩

def ndStep (st : NDStream) (isHeader isDecl wellFormed checked : Bool) : NDStream :=
  if st.failed || !wellFormed || (isHeader == st.header) || (isDecl && (!checked || isHeader)) then
    { st with failed := true }
  else
    ⟨true, false, if isDecl then st.committed + 1 else st.committed⟩

def ndAccept (st : NDStream) : Bool :=
  st.header && !st.failed && Nat.blt 0 st.committed

end Titanium.Frontend
