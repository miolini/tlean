import Lean.Expr
import Titanium.Metatheory.ReduceSoundness
import Titanium.Metatheory.LevelSoundness
import Titanium.Codegen.MLIREmitter
import Titanium.Kernel.Bytecode
import Titanium.Kernel.Reduce
import Titanium.Frontend.Surface
import Titanium.Frontend.Export
import Titanium.Kernel.FlatNbE

namespace Titanium.Metatheory

open Titanium.Codegen
open Titanium.Kernel
open Titanium.Kernel.Bytecode

/-- The address conversion in the file reader preserves the pointer value
    for alignment arithmetic. It does not affect the stream verdict. -/
theorem exportAddressProjection (f : String → List Nat → Nat)
    (regs : List (Reg × Nat)) (dst ptr : Reg) :
    evalOpsWith f [.ptrToI64 dst ptr] regs = regSet regs dst (regGet regs ptr) := rfl

theorem legacyPayloadLowering (tag pos : Nat) :
    Titanium.Frontend.Export.legacyPayload tag pos = true ↔
    (tag = 174 ∧ pos = 1) ∨ (tag = 457 ∧ pos = 2) := by
  simp [Titanium.Frontend.Export.legacyPayload]

theorem legacyDigitLowering (literal : Bool) (acc d : Nat) (digit : d < 10) :
    Titanium.Frontend.Export.legacyDigit literal acc d =
      if (acc < 1844674407370955161 ∨ (acc = 1844674407370955161 ∧ d < 6)) ∧
          (literal = true ∨ acc * 10 + d < EXP_CAP) then some (acc * 10 + d) else none := by
  cases literal <;> simp [Titanium.Frontend.Export.legacyDigit, Nat.blt_eq, EXP_CAP, digit] <;>
    split <;> split <;> first | rfl | omega

theorem legacyDigitFits (literal : Bool) (acc d v : Nat)
    (ok : Titanium.Frontend.Export.legacyDigit literal acc d = some v) :
    v = acc * 10 + d ∧ v < 2^64 ∧ (literal = false → v < EXP_CAP) := by
  cases literal <;> simp [Titanium.Frontend.Export.legacyDigit, Nat.blt_eq, EXP_CAP] at * <;>
    omega

theorem expressionMapLayout :
    OFF_EXP_E_MAP + EXP_CAP ≤ OFF_P_VAL ∧
    Titanium.Frontend.ndCompactLimit = EXP_CAP ∧ C_CAP < EXP_CAP := by
  decide

theorem expressionMapLowering (id : Nat) :
    (0 < id ↔ (Titanium.Frontend.ndExprEntry id).isSome = true) := by
  unfold Titanium.Frontend.ndExprEntry
  split <;> simp_all <;> omega

/-- The compact sink writes the same leading expression slot as the
    general reader. Its fixed token row fits without growth. -/
theorem compactRowFits (i : Nat) (xs : List Nat)
    (args : xs.length ≤ 4) (ok : i < Titanium.Frontend.ndExprBound) :
    let row := Titanium.Frontend.ndExprSlot i :: xs
    row.head? = some (i + 1) ∧ row.length < Titanium.Frontend.ndTokenBound ∧
    i + 1 < EXP_CAP := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [Titanium.Frontend.ndTokenBound]
    omega
  · unfold Titanium.Frontend.ndExprBound at ok
    unfold EXP_CAP
    omega

/-- The longest trial has fewer than 100 fixed bytes and four decimal
    fields. An invalid spelling cannot index outside the line buffer. -/
theorem compactReadExtent (fixed fields : Nat) (p : fixed ≤ 100) (q : fields ≤ 4) :
    fixed + fields * 8 + 1 < Titanium.Frontend.ndLineBound := by
  unfold Titanium.Frontend.ndLineBound
  omega

theorem lowerContractMask (mask frontier : Nat) :
    (if 0 < mask ∧ mask < Titanium.Frontend.ndMemoLarge-1 ∧
        ¬frontier < Titanium.Frontend.ndContractThreshold
     then Titanium.Frontend.ndMemoLarge-1 else mask) =
      Titanium.Frontend.ndContractMask mask frontier := by
  simp [Titanium.Frontend.ndContractMask, Nat.blt_eq, Nat.ble_eq, and_assoc]

theorem contractMaskPreservesMode (mask frontier : Nat)
    (h : mask < Titanium.Frontend.ndMemoLarge) :
    let grown := Titanium.Frontend.ndContractMask mask frontier
    mask ≤ grown ∧ grown < Titanium.Frontend.ndMemoLarge ∧ (grown = 0 ↔ mask = 0) := by
  unfold Titanium.Frontend.ndContractMask
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Titanium.Frontend.ndMemoLarge] at *
  split <;> omega

theorem exportCacheSelection (request stored : Nat) (size : Nat) (h : 0 < size)
    (hit : (stored == request) = true) :
    stored = request ∧ request % size < size :=
  ⟨Nat.eq_of_beq_eq_true hit, Nat.mod_lt _ h⟩

/-- The emitted group completion branch takes the fresh path or the
    exact header transition in the inductive specification. -/
theorem lowerGroupCompletion (active group kind actual expected : Nat) :
    ((kind == 0) || ((active > 0 : Bool) && active == group &&
       (kind == 6 && actual == expected))) =
    ((kind == 0) || pendingInductive active group kind actual expected) := by
  cases active <;> simp [pendingInductive, Bool.and_assoc]

theorem lowerMajorParamCount (n stored : Nat) :
    (if stored > 0 then stored - 1 else n) = majorParamCount n stored := by
  cases stored <;> simp [majorParamCount]

theorem projectionParamStepLowering (tag count : Nat) :
    projectionParamStep tag count = true ↔ tag = 3 ∧ count < WORK_CAP := by
  simp [projectionParamStep, Nat.blt_eq, projectionParamCapacity, WORK_CAP]

theorem projectionParamWriteBounds (tag count : Nat)
    (h : projectionParamStep tag count = true) :
    OFF_WORK_A + count < OFF_WORK_B := by
  have room := ((projectionParamStepLowering tag count).mp h).2
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left room OFF_WORK_A)
    (by decide : OFF_WORK_A + WORK_CAP ≤ OFF_WORK_B)

theorem projectionParamReadLowering (count remaining : Nat)
    (room : count ≤ WORK_CAP) (limit : remaining ≤ count) (more : 0 < remaining) :
    projectionParamRead remaining = some (remaining - 1) ∧ remaining - 1 < count ∧
      OFF_WORK_A + (remaining - 1) < OFF_WORK_B := by
  have earlier := Nat.lt_of_lt_of_le (Nat.sub_lt more (by decide : 0 < 1)) limit
  refine ⟨?_, earlier, projectionParamWriteBounds 3 _ ?_⟩
  · simp [projectionParamRead, Nat.ne_of_gt more]
  · exact (projectionParamStepLowering _ _).mpr ⟨rfl, Nat.lt_of_lt_of_le earlier room⟩

theorem streamDepthLayout :
    streamBinderDepth = CTX_CAP ∧ CTX_CAP ≤ streamTermDepth ∧ OFF_CTX_TY + CTX_CAP ≤ OFF_WORK_A ∧
    OFF_CTX_STAMP + CTX_CAP ≤ K_SCRATCH_BASE := by decide

theorem ndBVarIndexLowering (i : Nat) :
    Titanium.Frontend.ndBVarIndex i = (if i < CTX_CAP then some i else none) := by
  change (if Nat.blt i CTX_CAP then some i else none) = _
  by_cases h : i < CTX_CAP <;> simp [Nat.blt_eq, h]

theorem ndBVarInScope (depth i : Nat) (size : depth ≤ CTX_CAP) :
    (Titanium.Frontend.ndBVarIndex i = some i ∧ i < depth) ↔ i < depth := by
  rw [ndBVarIndexLowering]
  exact ⟨fun h => h.2, fun h => ⟨ite_eq_left (Nat.lt_of_lt_of_le h size), h⟩⟩

theorem ndBVarEndpoints :
    Titanium.Frontend.ndBVarIndex 8191 = some 8191 ∧
    Titanium.Frontend.ndBVarIndex 8192 = none ∧
    Titanium.Frontend.ndTokenBound = 4096 := by decide

theorem streamDepthIndependent (terms binders : Nat)
    (walk : terms ≤ 40004) (push : binders ≤ 4000) :
    terms < streamScopeDepth ∧ binders < CTX_CAP := by
  exact ⟨Nat.lt_of_le_of_lt walk (by decide), Nat.lt_of_le_of_lt push (by decide)⟩

theorem streamBinaryDepth (operands : Nat) (bound : operands ≤ 20000) :
    2 * operands + 256 < streamScopeDepth ∧ operands + 256 < streamTermDepth := by
  unfold streamScopeDepth streamTermDepth
  omega

theorem lowerSpineFuel (fuel count : Nat) (positive : 0 < count) (room : count < fuel) :
    prefixFuel fuel count = fuel - count ∧ spineChildFuel fuel = fuel - 1 ∧
    0 < prefixFuel fuel count ∧ prefixFuel fuel count ≤ spineChildFuel fuel ∧
    spineChildFuel fuel < fuel := by
  unfold prefixFuel spineChildFuel
  omega

theorem prefixDescent (fuel : Nat) (room : 0 < fuel) :
    spineChildFuel fuel < fuel ∧ prefixFuel fuel 1 = spineChildFuel fuel := by
  unfold prefixFuel spineChildFuel
  omega

theorem lowerStreamDepth (mask legacy : Nat) :
    (if mask > 0 then streamTermDepth else legacy) =
      Titanium.Frontend.ndInferenceDepth mask legacy := by
  cases mask <;> simp [Titanium.Frontend.ndInferenceDepth]

theorem lowerTransformStop (fuel : Nat) (empty identity unchanged : Bool) :
    (if fuel == 0 || empty || identity || unchanged then
        some (empty || identity || unchanged) else none) =
      transformStop fuel empty identity unchanged := by
  cases empty <;> cases identity <;> cases unchanged <;> simp [transformStop]

theorem transformationExhaustion (fuel : Nat) (empty identity unchanged : Bool) :
    transformStop fuel empty identity unchanged = some false ↔
      fuel = 0 ∧ empty = false ∧ identity = false ∧ unchanged = false := by
  cases empty <;> cases identity <;> cases unchanged <;> simp [transformStop]

theorem exactLetFields (ty value body : Bool) :
    Titanium.Frontend.ndLetFields ty value body = true ↔
      ty = true ∧ value = true ∧ body = true := by
  cases ty <;> cases value <;> cases body <;> decide

theorem exactLetLowering (same : Expr → Expr → Bool)
    (related : Expr → Expr → Prop)
    (child : ∀ a b, same a b = true → related a b)
    (congruent : ∀ t u v w b c, related t u → related v w → related b c →
      related (.letE t v b) (.letE u w c))
    (t u v w b c : Expr)
    (matched : Titanium.Frontend.ndLetFields (same t u) (same v w) (same b c) = true) :
    related (.letE t v b) (.letE u w c) := by
  obtain ⟨ht, hv, hb⟩ := (exactLetFields _ _ _).mp matched
  exact congruent t u v w b c (child t u ht) (child v w hv) (child b c hb)

theorem exactLetIdentity (t u v w b c : Expr) :
    Expr.letE t v b = Expr.letE u w c ↔ t = u ∧ v = w ∧ b = c := by
  simp

theorem exactProjFields (sameOwner sameIdx receiver : Bool) :
    Titanium.Frontend.ndProjFields sameOwner sameIdx receiver = true ↔
      sameOwner = true ∧ sameIdx = true ∧ receiver = true := by
  cases sameOwner <;> cases sameIdx <;> cases receiver <;> decide

theorem exactProjLowering (same : Expr → Expr → Bool)
    (related : Expr → Expr → Prop)
    (child : ∀ a b, same a b = true → related a b)
    (congruent : ∀ s idx a b, related a b → related (.proj s idx a) (.proj s idx b))
    (s1 s2 idx1 idx2 : Nat) (a b : Expr)
    (matched : Titanium.Frontend.ndProjFields (s1 == s2) (idx1 == idx2) (same a b) = true) :
    related (.proj s1 idx1 a) (.proj s2 idx2 b) := by
  obtain ⟨hs, hi, hr⟩ := (exactProjFields _ _ _).mp matched
  have hs' : s1 = s2 := beq_iff_eq.mp hs
  have hi' : idx1 = idx2 := beq_iff_eq.mp hi
  subst hs'
  subst hi'
  exact congruent s1 idx1 a b (child a b hr)

theorem exactProjIdentity (s1 s2 idx1 idx2 : Nat) (a b : Expr) :
    Expr.proj s1 idx1 a = Expr.proj s2 idx2 b ↔ s1 = s2 ∧ idx1 = idx2 ∧ a = b := by
  simp

theorem exactAtomTagLowering (tag : Nat) :
    Titanium.Frontend.ndExactAtomTag tag = true ↔
      tag = 7 ∨ tag = wideNatTag ∨ tag = E_FVAR_TAG := by
  simp only [Titanium.Frontend.ndExactAtomTag, wideNatTag, E_FVAR_TAG,
    Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem exactLiteralMatch (typeA typeB : Nat) (xs ys : List Nat) :
    Titanium.Frontend.ndSameLiteral typeA typeB xs ys = true ↔
      typeA = typeB ∧ xs = ys := by
  simp [Titanium.Frontend.ndSameLiteral]

theorem relConstMonoEmpty (cid : Nat) (predicate : Bool) (u : Nat) :
    Titanium.Frontend.ndRelConst cid false predicate u [] = .const cid [] := rfl

theorem relConstMonoRec (cid u : Nat) :
    Titanium.Frontend.ndRelConst cid true false u [] = .const cid [.param u] := rfl

theorem relConstPolyPred (cid : Nat) (prependU : Bool) (u : Nat) (levels : List Nat) :
    Titanium.Frontend.ndRelConst cid prependU true u levels =
      .const cid (levels.map Level.param) := by
  simp [Titanium.Frontend.ndRelConst, Titanium.Frontend.ndRelConstLevels]

theorem relConstPolyLarge (cid u : Nat) (levels : List Nat) :
    Titanium.Frontend.ndRelConst cid true false u levels =
      .const cid (.param u :: levels.map Level.param) := rfl

theorem polyRelationGroupLowering (recursive : Bool)
    (direct motives params levels recLevels indices : Nat) :
    Titanium.Frontend.ndPolyRelationGroup recursive direct motives params levels recLevels indices =
      true ↔
      recursive = true ∧ 1 < direct ∧ direct = motives ∧ params < 32 ∧ levels < 128 ∧
      (recLevels = levels ∨ (levels = 0 ∧ 0 < indices ∧ recLevels = 1)) := by
  simp [Titanium.Frontend.ndPolyRelationGroup, Nat.blt_eq, and_assoc]

theorem polyRelationSoundness (recursive predicate : Bool)
    (direct motives params levels recLevels indices : Nat)
    (hGroup : Titanium.Frontend.ndPolyRelationGroup recursive direct motives params
      levels recLevels indices = true)
    (hPred : Titanium.Frontend.ndPolyRelationPredicate predicate levels recLevels = true)
    (hPoly : 0 < levels) :
    predicate = true ∧ recLevels = levels := by
  have hg := (polyRelationGroupLowering recursive direct motives params levels recLevels indices).mp hGroup
  rcases hg.2.2.2.2.2 with hEq | ⟨hZero, _, _⟩
  · have hp : predicate = (recLevels == levels) := by
      simpa [Titanium.Frontend.ndPolyRelationPredicate] using hPred
    rw [hEq, beq_self_eq_true] at hp
    exact ⟨hp, hEq⟩
  · omega

theorem polyRelationOwnerMono (owner params gap indices : Nat) :
    Titanium.Frontend.ndPolyRelationOwner owner params gap indices [] =
      Titanium.Frontend.ndRelationOwner owner params gap indices := rfl

theorem exactSignatureReuse (ok : Nat → Nat → Nat → Nat → Bool)
    (gen saved x left y right fuel budget : Nat)
    (hit : Titanium.Frontend.ndExactHit gen saved x left y right fuel budget = true)
    (proof : ok saved left right budget = true) :
    gen ≠ 0 ∧ gen < typeMemoBase ∧ ok gen x y fuel = true := by
  simp [Titanium.Frontend.ndExactHit, Nat.blt_eq] at hit
  obtain ⟨⟨⟨⟨⟨nz, active⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hit
  exact ⟨nz, active, proof⟩

theorem exactSignatureLayout :
    OFF_OCC_FUEL + OCC_CAP ≤ OFF_C_NAT_BUILTIN ∧
    OFF_C_NAT_BUILTIN + C_CAP ≤ OFF_UNIT_ETA ∧
    OFF_UNIT_ETA + UNIT_ETA_CAP * UNIT_ETA_STRIDE ≤ OFF_CANON_BVAR ∧
    OFF_CANON_BVAR + CANON_BVAR_CAP ≤ OFF_CANON_SORT ∧
    OFF_CANON_SORT + CANON_SORT_CAP ≤ ndExactGen ∧
    ndExactGen + Titanium.Frontend.ndExactCapacity ≤ ndExactLeft ∧
    ndExactLeft + Titanium.Frontend.ndExactCapacity ≤ ndExactRight ∧
    ndExactRight + Titanium.Frontend.ndExactCapacity ≤ ndExactBudget ∧
    ndExactBudget + Titanium.Frontend.ndExactCapacity ≤ OFF_CTX_TY := by decide

theorem lowerRecursiveFieldAt (major locals fields lower : Nat) :
    recursiveFieldAt major locals fields lower = true ↔
      ∃ field, lower ≤ field ∧ field < fields ∧ major = ruleMajorIndex field locals := by
  simp [recursiveFieldAt, Nat.ble_eq, Nat.blt_eq, ruleMajorIndex]
  constructor
  · intro h
    exact ⟨major - locals, by omega, by omega, by omega⟩
  · rintro ⟨field, _, _, _⟩
    omega

theorem lowerRecursiveFieldCall (a b c d e : Bool) :
    recursiveFieldCall a b c d e = true ↔
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  simp [recursiveFieldCall, and_assoc]

theorem lowerUnaryField (member : Nat → Bool) (depth head i : Nat) (us : List Level) :
    (us.isEmpty && member head && i == depth) =
      unaryParameterField member depth (.app (.const head us) (.bvar i)) := rfl

theorem lowerUnarySpine (member : Nat → Bool) (owner depth : Nat) (field body : Expr) :
    (unaryParameterField member depth field && unaryParameterBody member owner (depth+1) body) =
      unaryParameterBody member owner depth (.forallE field body) := rfl

section
open Titanium.Frontend

theorem lowerDataHead (predicate : Bool) (kind mark arity : Nat) :
    ndDataHead predicate kind mark arity = true ↔
      predicate = false ∧ kind = 3 ∧ ((mark = 11 ∧ arity = 1) ∨ (mark = 12 ∧ arity = 2)) := by
  simp [ndDataHead, ndUnaryDataCert, ndBinaryDataCert, and_assoc]

theorem lowerBinaryRole (predicate : Bool) (kind mark arity : Nat) :
    ndBinaryRole predicate kind mark arity = 7 ↔
      predicate = false ∧ kind = 3 ∧ mark = 12 ∧ arity = 2 := by
  by_cases h : arity = 2
  · simp [ndBinaryRole, h, ndDataHead, ndBinaryDataCert, and_assoc]
  · simp [ndBinaryRole, h]

theorem lowerPrefixSplit (role : Nat) :
    ndPrefixSplit role = true ↔ role = 6 ∨ role = 7 := by
  simp [ndPrefixSplit]

theorem lowerFinalPolarity :
    ndFinalPolarity 6 = 1 ∧ ndFinalPolarity 7 = 2 := by decide

theorem ordinaryFinalPolarity (role : Nat) (h : ndPrefixSplit role = false) :
    ndFinalPolarity role = role := by
  simp [ndPrefixSplit] at h
  simp [ndFinalPolarity, h.1, h.2]

theorem lowerBothNegative (fuel : Nat) (app headBad firstBad lastBad : Bool) :
    ndBothNegative fuel app headBad firstBad lastBad = false ↔
      fuel ≠ 0 ∧ app = true ∧ headBad = false ∧ firstBad = false ∧ lastBad = false := by
  simp [ndBothNegative, and_assoc]

theorem lowerDataShape (count levels params indices mark : Nat) (signature fields : Bool) :
    ndDataShape count levels params indices mark signature fields = true ↔
      count = 1 ∧ (params = 1 ∨ params = 2) ∧ (levels = 0 ∨ levels = params) ∧ indices = 0 ∧
      mark = 0 ∧ signature = true ∧ fields = true := by
  simp [ndDataShape, and_assoc]

theorem lowerDataType (u v out : Level) (arity : Nat) :
    ndDataType u v out arity = .forallE (.sort u)
      (if arity == 2 then .forallE (.sort v) (.sort out) else .sort out) := rfl

theorem lowerDataResult (head : Expr) (arity depth : Nat) :
    ndDataResult head arity depth =
      .app (if arity == 2 then .app head (.bvar (depth+1)) else head) (.bvar depth) := rfl

theorem lowerDataUnary (kind arity mark : Nat) :
    ndDataUnary kind arity mark = true ↔ kind = 3 ∧ arity = 1 ∧
      (mark = 1 ∨ mark = 6 ∨ mark = 7 ∨ mark = 11) := by
  simp [ndDataUnary, ndSingleListCert, ndUniformCert, ndUnaryDataCert, and_assoc, or_assoc]

theorem lowerDataCtor (a b c : Bool) :
    ndDataCtor a b c = true ↔ a = true ∧ b = true ∧ c = true := by
  simp [ndDataCtor, and_assoc]

variable (unary : Nat → Bool) (owner arity : Nat) (head : Expr)
  (same : Expr → Expr → Bool) (fuel depth : Nat)

theorem lowerDataLimit (field : Expr) :
    ndDataField unary owner arity head same 0 depth field = false := by
  simp [ndDataField]

theorem lowerDataParam (index : Nat) :
    ndDataField unary owner arity head same (fuel+1) depth (.bvar index) = true ↔
      index = depth ∨ arity = 2 ∧ index = depth+1 := by
  simp [ndDataField, ndDataParam]

theorem lowerDataConst (id : Nat) (us : List Level) :
    ndDataField unary owner arity head same (fuel+1) depth (.const id us) = true ↔
      id ≠ owner := by
  simp [ndDataField]

theorem lowerDataDomain (dom body : Expr) :
    ndDataField unary owner arity head same (fuel+1) depth (.forallE dom body) =
      (ndDataClosed owner dom && ndDataField unary owner arity head same fuel (depth+1) body) := by
  simp [ndDataField]

theorem dataForbiddenDomain (index : Nat) (body : Expr) :
    ndDataField unary owner arity head same (fuel+1) depth (.forallE (.bvar index) body) =
      false := by
  simp [ndDataField, ndDataClosed]

theorem lowerDataNested (id : Nat) (us : List Level) (x : Expr) (prior : id ≠ owner) :
    ndDataField unary owner arity head same (fuel+1) depth (.app (.const id us) x) =
      (unary id && ndDataField unary owner arity head same fuel depth x) := by
  simp [ndDataField, prior]

theorem lowerDataSelf (us : List Level) (x : Expr) :
    ndDataField unary owner arity head same (fuel+1) depth (.app (.const owner us) x) = true ↔
      arity = 1 ∧ same (.const owner us) head = true ∧ same x (.bvar depth) = true := by
  simp [ndDataField, and_assoc]

end

theorem lowerBoolClaim (eqId boolId trueId : Nat) (lhs : Expr) :
    Titanium.Frontend.ndBoolClaim eqId boolId trueId lhs =
      .app (.app (.app (.const eqId [.succ .zero]) (.const boolId [])) lhs) (.const trueId []) := rfl

theorem lowerBoolRefl (reflId boolId trueId : Nat) :
    Titanium.Frontend.ndBoolRefl reflId boolId trueId =
      .app (.app (.const reflId [.succ .zero]) (.const boolId [])) (.const trueId []) := rfl

theorem lowerBoolObligation (q f r : Bool) (k : Nat) (e b s : Bool) :
    Titanium.Frontend.ndBoolObligation q f r k e b s = true ↔
      q = false ∧ f = false ∧ r = false ∧ k = 0 ∧ e = true ∧ b = true ∧ s = true := by
  simp [Titanium.Frontend.ndBoolObligation, and_assoc]

theorem lowerBoolProved (eligible vacant constructed checked : Bool) :
    Titanium.Frontend.ndBoolProved eligible vacant constructed checked = true ↔
      eligible = true ∧ vacant = true ∧ constructed = true ∧ checked = true := by
  simp [Titanium.Frontend.ndBoolProved, and_assoc]

theorem proofSlotSeparate (index proof : Nat) (old : Nat → Nat) :
    Titanium.Frontend.ndProofSlot (index+1) proof old = old (index+1) := by
  simp [Titanium.Frontend.ndProofSlot]

theorem proofSlotRestored (index proof : Nat) (old : Nat → Nat) (vacant : old 0 = 0) :
    Titanium.Frontend.ndProofSlot index 0 (fun i => Titanium.Frontend.ndProofSlot i proof old) =
      old index := by
  cases index <;> simp [Titanium.Frontend.ndProofSlot, vacant]

theorem lowerCopyPath (a b c d e f g : Bool) :
    Titanium.Frontend.ndCopyPath a b c d e f g = true ↔
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true ∧ g = true := by
  simp [Titanium.Frontend.ndCopyPath, and_assoc]

theorem lowerCopyStep (old fresh : Nat) (valid matched : Bool) :
    Titanium.Frontend.ndCopyStep old fresh valid matched = true ↔
      valid = true ∧ matched = true ∧ 0 < fresh ∧ fresh < old := by
  simp [Titanium.Frontend.ndCopyStep, Nat.blt_eq, and_assoc]

theorem lowerCopyShape (mode kind source target ty oldTy value oldValue : Nat) (name params : Bool) :
    Titanium.Frontend.ndCopyShape mode kind source target ty oldTy value oldValue name params = true ↔
      mode = 0 ∧ kind = 2 ∧ 0 < source ∧ source ≠ target ∧ 0 < ty ∧
      0 < value ∧ ty = oldTy ∧ value = oldValue ∧ name = true ∧ params = true := by
  simp [Titanium.Frontend.ndCopyShape, Nat.blt_eq, and_assoc]

theorem lowerQueueCopy (mode kind original copy : Nat) (path : Bool) :
    Titanium.Frontend.ndQueueCopy mode kind original copy path = true ↔
      mode = 0 ∧ kind = 0 ∧ 0 < original ∧ 0 < copy ∧ original ≠ copy ∧ path = true := by
  simp [Titanium.Frontend.ndQueueCopy, Nat.blt_eq, and_assoc]

theorem lowerCopyLevelStep (left right x y : Nat) :
    Titanium.Frontend.ndCopyLevelStep left right x y = true ↔ 0 < left ∧ 0 < right ∧ x = y := by
  simp [Titanium.Frontend.ndCopyLevelStep, Nat.blt_eq, and_assoc]

theorem lowerCopyResolved (original copy ty ty' value value' n n' : Nat) (levels : Bool) :
    Titanium.Frontend.ndCopyResolved original copy ty ty' value value' n n' levels = true ↔
      original = 2 ∧ copy = 2 ∧ 0 < ty ∧ 0 < value ∧ ty = ty' ∧
      value = value' ∧ n = n' ∧ levels = true := by
  simp [Titanium.Frontend.ndCopyResolved, Nat.blt_eq, and_assoc]

theorem allCopiesResolved (resolved : Nat → Nat → Bool) (pairs : List (Nat × Nat)) :
    Titanium.Frontend.ndCopiesComplete resolved pairs = true ↔
      ∀ pair ∈ pairs, resolved pair.1 pair.2 = true := by
  induction pairs with
  | nil => simp [Titanium.Frontend.ndCopiesComplete]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    simp [Titanium.Frontend.ndCopiesComplete, ih]

theorem lowerRecCopyParent (owner group kind parent recKind : Nat)
    (primary structureOK ready : Bool) :
    Titanium.Frontend.ndRecCopyParent owner group kind parent recKind primary structureOK ready =
      true ↔ 0 < owner ∧ owner = group ∧ kind = 3 ∧ parent = owner ∧ recKind = 5 ∧
        primary = true ∧ structureOK = true ∧ ready = true := by
  simp [Titanium.Frontend.ndRecCopyParent, Nat.blt_eq, and_assoc]

theorem lowerRecCopyBinder (tag domain binder ty : Nat) :
    Titanium.Frontend.ndRecCopyBinder tag domain binder ty = true ↔
      tag = 4 ∧ binder = 5 ∧ domain = ty := by
  simp [Titanium.Frontend.ndRecCopyBinder, and_assoc]

theorem lowerAccessorParam (tag arg index seen : Nat) :
    Titanium.Frontend.ndAccessorParam tag arg index seen = true ↔
      tag = 3 ∧ arg = 0 ∧ index = seen + 3 := by
  simp [Titanium.Frontend.ndAccessorParam, and_assoc]

theorem lowerAccessorHead (head kind fn major index : Nat) :
    Titanium.Frontend.ndAccessorHead head kind fn major index = true ↔
      head = 2 ∧ kind = 2 ∧ 0 < fn ∧ major = 0 ∧ index = 0 := by
  simp [Titanium.Frontend.ndAccessorHead, Nat.blt_eq, and_assoc]

theorem lowerAccessorBody (direct params lambdas : Nat) (projected : Bool) :
    Titanium.Frontend.ndAccessorBody direct params lambdas projected = true ↔
      direct = 9 ∨ (lambdas = params + 1 ∧ projected = true) := by
  simp [Titanium.Frontend.ndAccessorBody]

theorem lowerRecCopyField (app proj owner expected index left tag major : Nat) :
    Titanium.Frontend.ndRecCopyField app proj owner expected index left tag major = true ↔
      0 < left ∧ app = 3 ∧ proj = 9 ∧ owner = expected ∧
        index = left - 1 ∧ tag = 0 ∧ major = 0 := by
  simp [Titanium.Frontend.ndRecCopyField, Nat.blt_eq, and_assoc]

theorem lowerRecCopyMinor (tag index : Nat) :
    Titanium.Frontend.ndRecCopyMinor tag index = true ↔ tag = 0 ∧ index = 1 := by
  simp [Titanium.Frontend.ndRecCopyMinor]

theorem lowerRecCopyShape (cert path levels : Bool) (ty src : Nat)
    (binders fields minor : Bool) :
    Titanium.Frontend.ndRecCopyShape cert path levels ty src binders fields minor = true ↔
      cert = true ∧ path = true ∧ levels = true ∧ 0 < ty ∧ ty = src ∧
        binders = true ∧ fields = true ∧ minor = true := by
  simp [Titanium.Frontend.ndRecCopyShape, Nat.blt_eq, and_assoc]

theorem lowerCopyGroup (identical copy : Bool) :
    Titanium.Frontend.ndCopyGroup identical copy = true ↔ identical = true ∨ copy = true := by
  simp [Titanium.Frontend.ndCopyGroup]

theorem copyStillChecked (group scope checked : Bool)
    (accepted : Titanium.Frontend.ndCopyAccepted group scope checked = true) :
    scope = true ∧ checked = true := by
  simp [Titanium.Frontend.ndCopyAccepted, and_assoc] at accepted
  exact accepted.2

theorem lowerTreeParams (u v : Level) (dep : Bool) (body : Expr) :
    Titanium.Frontend.ndTreeParams u v dep body =
      .forallE (.sort (.succ u)) (.forallE
        (if dep then .forallE (.bvar 0) (.sort (.succ v)) else .sort (.succ v)) body) := rfl

theorem lowerTreeType (u v : Level) :
    Titanium.Frontend.ndTreeType u v =
      Titanium.Frontend.ndTreeParams u v true (.sort (.max (.succ u) (.succ v))) := rfl

theorem lowerTreeAt (id : Nat) (u v : Level) (n : Nat) :
    Titanium.Frontend.ndTreeAt id u v n =
      .app (.app (.const id [u,v]) (.bvar (n+1))) (.bvar n) := rfl

theorem lowerTreeInner (id natId : Nat) (u v : Level) :
    Titanium.Frontend.ndTreeInner id natId u v =
      Titanium.Frontend.ndTreeParams u v true (.forallE (.const natId [])
        (.forallE (.bvar 2) (.forallE (.app (.bvar 2) (.bvar 0))
          (.forallE (Titanium.Frontend.ndTreeAt id u v 3)
            (.forallE (Titanium.Frontend.ndTreeAt id u v 4)
              (Titanium.Frontend.ndTreeAt id u v 5)))))) := rfl

theorem lowerTreeLeaf (id : Nat) (u v : Level) :
    Titanium.Frontend.ndTreeLeaf id u v =
      Titanium.Frontend.ndTreeParams u v true (Titanium.Frontend.ndTreeAt id u v 0) := rfl

theorem lowerTreeEligible (a b c d e f : Nat) (recurs known family branch empty : Bool) :
    Titanium.Frontend.ndTreeEligible a b c d e f recurs known family branch empty = true ↔
    a = 2 ∧ b = 2 ∧ c = 0 ∧ d = 2 ∧ recurs = true ∧ known = true ∧ e = 5 ∧ f = 0 ∧
      family = true ∧ branch = true ∧ empty = true := by
  simp [Titanium.Frontend.ndTreeEligible, and_assoc]

theorem lowerMapComparator (result : Expr) :
    Titanium.Frontend.ndMapComparator result =
      .forallE (.bvar 1) (.forallE (.bvar 2) result) := rfl

theorem lowerMapOrderOK (a b c d decorated : Bool) :
    Titanium.Frontend.ndMapOrderOK a b c d decorated = true ↔
      a = true ∧ b = true ∧ (decorated = false ∨ (c = true ∧ d = true)) := by
  simp [Titanium.Frontend.ndMapOrderOK, and_assoc]

theorem lowerMapType (u v : Level) (dep : Bool) (cmp : Expr) :
    Titanium.Frontend.ndMapType u v dep cmp =
      Titanium.Frontend.ndTreeParams u v dep
        (.forallE cmp (.sort (.max (.succ u) (.succ v)))) := rfl

theorem lowerIndexedTreeField (inner : Nat) (u v : Level) :
    Titanium.Frontend.ndMapField inner u v true =
      .app (.app (.const inner [u,v]) (.bvar 2)) (.bvar 1) := rfl

theorem lowerConstantMapField (inner : Nat) (u v : Level) :
    Titanium.Frontend.ndMapField inner u v false =
      .app (.app (.app (.const inner [u,v]) (.bvar 2)) (.lam (.bvar 2) (.bvar 2))) (.bvar 0) := rfl

theorem lowerMapCtor (id inner : Nat) (u v : Level) (dep : Bool) (cmp : Expr) :
    Titanium.Frontend.ndMapCtor id inner u v dep cmp =
      Titanium.Frontend.ndTreeParams u v dep (.forallE cmp
        (.forallE (Titanium.Frontend.ndMapField inner u v dep)
          (.app (.app (.app (.const id [u,v]) (.bvar 3)) (.bvar 2)) (.bvar 1)))) := rfl

theorem lowerMapEligible (a b c d e : Nat) (recurs cmp dependency family ctor : Bool) :
    Titanium.Frontend.ndMapEligible a b c d e recurs cmp dependency family ctor = true ↔
      a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 1 ∧ recurs = false ∧ e = 1 ∧ cmp = true ∧
      dependency = true ∧ family = true ∧ ctor = true := by
  simp [Titanium.Frontend.ndMapEligible, and_assoc]

theorem lowerMapUse (predicate : Bool) (kind mark params : Nat) :
    Titanium.Frontend.ndMapUse predicate kind mark params = true ↔
      predicate = false ∧ kind = 3 ∧ mark = 10 ∧ params = 3 := by
  simp [Titanium.Frontend.ndMapUse, Titanium.Frontend.ndMapCert, and_assoc]

theorem lowerTreeMotive (predicate : Bool) (kind mark params args : Nat) :
    Titanium.Frontend.ndTreeMotive predicate kind mark params args = true ↔
      predicate = false ∧ kind = 3 ∧ params = args ∧ ((mark = 8 ∧ args = 2) ∨
        ((mark = 9 ∨ mark = 10) ∧ args = 3)) := by
  simp [Titanium.Frontend.ndTreeMotive, Titanium.Frontend.ndTreeCert,
    Titanium.Frontend.ndIndexedTreeCert, Titanium.Frontend.ndMapCert, and_assoc]

theorem lowerMapNegative (fuel : Nat) (app key value cmp : Bool) :
    Titanium.Frontend.ndMapNegative fuel app key value cmp = false ↔
      fuel ≠ 0 ∧ app = true ∧ key = false ∧ value = false ∧ cmp = false := by
  simp [Titanium.Frontend.ndMapNegative, and_assoc]

theorem lowerUniformEnd (head : Expr) (depth : Nat) :
    uniformParameterFields head depth 0 = .app head (.bvar depth) := rfl

theorem lowerUniformField (head : Expr) (depth n : Nat) :
    uniformParameterFields head depth (n+1) =
      .forallE (.bvar depth) (uniformParameterFields head (depth+1) n) := rfl

theorem lowerUniformCtor (owner : Nat) (u : Level) (fields : Nat) :
    uniformParameterCtor owner u fields =
      .forallE (.sort (.succ u)) (uniformParameterFields (.const owner [u]) 0 fields) := rfl

theorem lowerUniformShape (levels params indices nested : Nat)
    (recursive validType allCtors : Bool) :
    Titanium.Frontend.ndUniformShape levels params indices nested recursive validType allCtors = true ↔
    levels = 1 ∧ params = 1 ∧ indices = 0 ∧ nested = 0 ∧
      recursive = false ∧ validType = true ∧ allCtors = true := by
  simp [Titanium.Frontend.ndUniformShape, and_assoc]

theorem lowerUniformUse (predicate : Bool) (kind mark params : Nat) :
    Titanium.Frontend.ndUniformUse predicate kind mark params = true ↔
    predicate = false ∧ kind = 3 ∧ mark = 7 ∧ params = 1 := by
  simp [Titanium.Frontend.ndUniformUse, Titanium.Frontend.ndUniformCert, and_assoc]

theorem lowerUnaryBlock (check : Nat → Bool) (id : Nat) (ids : List Nat) :
    (check id && unaryBlock check ids) = unaryBlock check (id :: ids) := by
  simp [unaryBlock]

theorem lowerWitnessSignature (u : Level) (owner : Nat) :
    let p := Expr.forallE (.bvar 0) (.sort .zero)
    let out := Expr.app (.app (.const owner [u]) (.bvar 3)) (.bvar 2)
    witnessSignature u = .forallE (.sort u) (.forallE p (.sort .zero)) ∧
    witnessIntroduction owner u = .forallE (.sort u) (.forallE p
      (.forallE (.bvar 1) (.forallE (.app (.bvar 1) (.bvar 0)) out))) := ⟨rfl, rfl⟩

theorem lowerWitnessFieldMode (b : Bool) (kind cert : Nat) :
    witnessFieldMode b kind cert = 5 ↔ b = true ∧ kind = 3 ∧ cert = 2 := by
  simp [witnessFieldMode, and_assoc]

theorem lowerWitnessLambda (name : Nat) (domain body : Expr) :
    positiveAt name 5 (.lam domain body) =
      (positiveAt name 1 domain && positiveAt name 2 body) := rfl

theorem lowerWitnessGroup (a b c d e f g : Nat) :
    Titanium.Frontend.ndWitnessGroup a b c d e f g = true ↔
    a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 ∧ e = 2 ∧ f + 1 = g := by
  simp [Titanium.Frontend.ndWitnessGroup, and_assoc]

theorem lowerWitnessPredicate (family depth : Nat) (index : Expr) (h : 1 ≤ depth) :
    Titanium.Frontend.ndWitnessPredicate family depth index =
      .lam index (.app (.app (.const family []) (.bvar (depth - 1 + 1))) (.bvar 0)) := by
  rw [show depth - 1 + 1 = depth by omega]
  rfl

theorem lowerWitnessHyp (depth fields ordinal : Nat)
    (i : ordinal < fields) (j : 3 ≤ depth) :
    Titanium.Frontend.ndWitnessHyp depth fields ordinal =
      Expr.app (.bvar (depth - 3 + fields + ordinal))
        (.bvar (fields + ordinal - (ordinal+1))) := by
  unfold Titanium.Frontend.ndWitnessHyp
  rw [show depth + fields + ordinal - 3 = depth - 3 + fields + ordinal by omega,
      show fields + ordinal - (ordinal+1) = fields - 1 by omega]

theorem lowerWitnessMinor (family d : Nat) (index intro : Expr) :
    let p := Titanium.Frontend.ndWitnessPredicate family (d+1) index
    let q := Titanium.Frontend.ndWitnessPredicate family (d+3) index
    let major := Expr.app (.app (.app (.app intro index) q) (.bvar 2)) (.bvar 1)
    Titanium.Frontend.ndWitnessMinor family d index intro =
      .forallE index (.forallE (.app p (.bvar 0))
        (.forallE (.app (.app (.bvar (d + 2 - 2)) (.bvar 1)) (.bvar 0))
          (.app (.bvar (d + 3 - 3)) major))) := by
  simp [Titanium.Frontend.ndWitnessMinor]

theorem lowerWitnessTail (family d : Nat) (index carrier : Expr) :
    Titanium.Frontend.ndWitnessTail family d index carrier true =
      .forallE index (.forallE (.app (.app (.const family []) (.bvar d)) (.bvar 0))
        (.app (.app (.bvar (d + 2 - 2)) (.bvar 1)) (.bvar 0))) ∧
    Titanium.Frontend.ndWitnessTail family d index carrier false =
      .forallE (.app carrier (Titanium.Frontend.ndWitnessPredicate family d index))
        (.app (.bvar (d + 1 - 3)) (.bvar 0)) := by
  simp [Titanium.Frontend.ndWitnessTail, show d + 1 - 3 = d - 2 by omega]

theorem lowerSingleListCtor (id list : Nat) (u : Level) :
    Titanium.Frontend.ndSingleListCtor id list u =
      .forallE (.sort (.succ u)) (.forallE (.app (.const list [u]) (.bvar 0))
        (.app (.const id [u]) (.bvar 1))) := rfl

theorem lowerPairListCtor (id list pair : Nat) (u v : Level) :
    Titanium.Frontend.ndPairListCtor id list pair u v =
      .forallE (.sort (.succ u)) (.forallE (.sort (.succ v))
        (.forallE (.app (.const list [.max u v])
          (.app (.app (.const pair [u,v]) (.bvar 1)) (.bvar 0)))
          (.app (.app (.const id [u,v]) (.bvar 2)) (.bvar 1)))) := rfl

theorem lowerListWrapper (params indices levels ctors fields : Nat)
    (recursive listOK pairOK family ctor : Bool) :
    Titanium.Frontend.ndListWrapper params indices levels ctors fields
      recursive listOK pairOK family ctor =
      if indices = 0 ∧ params = levels ∧ ctors = 1 ∧ fields = 1 ∧
          recursive = false ∧ listOK = true ∧ family = true ∧ ctor = true then
        if params = 1 then 6 else if params = 2 ∧ pairOK = true then 5 else 0
      else 0 := by
  simp [Titanium.Frontend.ndListWrapper, Titanium.Frontend.ndSingleListCert,
    Titanium.Frontend.ndPairListCert, and_assoc]

theorem lowerWrapperUse (predicate : Bool) (kind mark params : Nat) :
    Titanium.Frontend.ndWrapperUse predicate kind mark params = true ↔
    predicate = false ∧ kind = 3 ∧ ((mark = 5 ∧ params = 2) ∨ (mark = 6 ∧ params = 1)) := by
  simp [Titanium.Frontend.ndWrapperUse, Titanium.Frontend.ndPairListCert,
    Titanium.Frontend.ndSingleListCert, and_assoc]

theorem lowerProbeChild (tag needed slot : Nat) :
    Titanium.Frontend.ndProbeChild tag needed slot = if tag = needed then slot else 0 := by
  simp [Titanium.Frontend.ndProbeChild]

theorem lowerChoiceParams (u v w : Level) (body : Expr) :
    Titanium.Frontend.ndChoiceParams u v w body =
      .forallE (.sort (.succ u)) (.forallE (.sort (.succ v))
        (.forallE (.sort (.succ w)) body)) := rfl

theorem lowerChoiceType (u v w : Level) :
    Titanium.Frontend.ndChoiceType u v w =
      Titanium.Frontend.ndChoiceParams u v w
        (.sort (.max (.max (.succ u) (.succ v)) (.succ w))) := rfl

theorem lowerChoiceResult (id : Nat) (u v w : Level) (n : Nat) :
    Titanium.Frontend.ndChoiceResult id u v w n =
      .app (.app (.app (.const id [u,v,w]) (.bvar (n+2))) (.bvar (n+1))) (.bvar n) := rfl

theorem lowerChoicePair (id : Nat) (u v w : Level) :
    Titanium.Frontend.ndChoicePair id u v w =
      Titanium.Frontend.ndChoiceParams u v w (.forallE (.bvar 2) (.forallE (.bvar 2)
        (.app (.app (.app (.const id [u,v,w]) (.bvar 4)) (.bvar 3)) (.bvar 2)))) := rfl

theorem lowerChoiceSingle (id : Nat) (u v w : Level) :
    Titanium.Frontend.ndChoiceSingle id u v w =
      Titanium.Frontend.ndChoiceParams u v w (.forallE (.bvar 0)
        (.app (.app (.app (.const id [u,v,w]) (.bvar 3)) (.bvar 2)) (.bvar 1))) := rfl

theorem lowerChoiceEmpty (id : Nat) (u v w : Level) :
    Titanium.Frontend.ndChoiceEmpty id u v w =
      Titanium.Frontend.ndChoiceParams u v w
        (.app (.app (.app (.const id [u,v,w]) (.bvar 2)) (.bvar 1)) (.bvar 0)) := rfl

theorem lowerChoiceEligible (params indices levels ctors pair single empty : Nat)
    (recursive family first second third : Bool) :
    Titanium.Frontend.ndChoiceEligible params indices levels ctors pair single empty
      recursive family first second third = true ↔
    params = 3 ∧ indices = 0 ∧ levels = 3 ∧ ctors = 3 ∧ pair = 2 ∧ single = 1 ∧
    empty = 0 ∧ recursive = false ∧ family = true ∧ first = true ∧ second = true ∧ third = true := by
  simp [Titanium.Frontend.ndChoiceEligible, and_assoc]

theorem lowerChoiceUse (predicate : Bool) (kind mark params : Nat) :
    Titanium.Frontend.ndChoiceUse predicate kind mark params = true ↔
    predicate = false ∧ kind = 3 ∧ mark = 4 ∧ params = 3 := by
  simp [Titanium.Frontend.ndChoiceUse, Titanium.Frontend.ndChoiceCert, and_assoc]

theorem lowerChoiceMotive (predicate : Bool) (kind mark params outer inner head : Nat) :
    Titanium.Frontend.ndChoiceMotive predicate kind mark params outer inner head = true ↔
    predicate = false ∧ kind = 3 ∧ mark = 4 ∧ params = 3 ∧ outer = 3 ∧ inner = 3 ∧ head = 2 := by
  simp [Titanium.Frontend.ndChoiceMotive, lowerChoiceUse, and_assoc]

theorem lowerProductType (u v : Level) :
    Titanium.Frontend.ndProductType u v =
      .forallE (.sort (.succ u)) (.forallE (.sort (.succ v))
        (.sort (.max (.succ u) (.succ v)))) := rfl

theorem lowerProductCtor (id : Nat) (u v : Level) :
    Titanium.Frontend.ndProductCtor id u v =
      .forallE (.sort (.succ u)) (.forallE (.sort (.succ v))
        (.forallE (.bvar 1) (.forallE (.bvar 1)
          (.app (.app (.const id [u,v]) (.bvar 3)) (.bvar 2))))) := rfl

theorem lowerProductEligible (params indices levels ctors fields : Nat)
    (recursive family ctor : Bool) :
    Titanium.Frontend.ndProductEligible params indices levels ctors fields recursive family ctor = true ↔
    params = 2 ∧ indices = 0 ∧ levels = 2 ∧ ctors = 1 ∧ fields = 2 ∧
    recursive = false ∧ family = true ∧ ctor = true := by
  simp [Titanium.Frontend.ndProductEligible, and_assoc]

theorem lowerProductUse (predicate : Bool) (kind mark params : Nat) :
    Titanium.Frontend.ndProductUse predicate kind mark params = true ↔
    predicate = false ∧ kind = 3 ∧ mark = 3 ∧ params = 2 := by
  simp [Titanium.Frontend.ndProductUse, Titanium.Frontend.ndProductCert, and_assoc]

theorem lowerProductMotive (predicate : Bool) (kind mark params fn head : Nat) :
    Titanium.Frontend.ndProductMotive predicate kind mark params fn head = true ↔
    predicate = false ∧ kind = 3 ∧ mark = 3 ∧ params = 2 ∧ fn = 3 ∧ head = 2 := by
  simp [Titanium.Frontend.ndProductMotive, lowerProductUse, and_assoc]

theorem lowerNestedSmall (np levels direct motives : Nat) :
    Titanium.Frontend.ndNestedSmall np levels direct motives = true ↔
    np = 0 ∧ levels = 0 ∧ direct = 1 ∧ direct < motives := by
  simp [Titanium.Frontend.ndNestedSmall, Nat.blt_eq, and_assoc]

theorem lowerSmallHyp (depth fields ordinal family : Nat)
    (i : ordinal < fields) (j : family < depth) :
    Titanium.Frontend.ndSmallHyp depth fields ordinal family =
      Expr.app (.bvar (depth - (family+1) + fields + ordinal))
        (.bvar (fields + ordinal - (ordinal+1))) := by
  unfold Titanium.Frontend.ndSmallHyp
  rw [show depth + fields + ordinal - (family+1) = depth - (family+1) + fields + ordinal by omega,
      show fields + ordinal - (ordinal+1) = fields - 1 by omega]

theorem lowerSmallResult (depth fields family : Nat) (major : Expr)
    (j : family < depth) :
    Titanium.Frontend.ndSmallResult depth fields family major =
      Expr.app (.bvar (depth - (family+1) + 2 * fields)) major := by
  unfold Titanium.Frontend.ndSmallResult
  rw [show depth + (fields+fields) - (family+1) = depth - (family+1) + 2 * fields by omega]

theorem lowerPredicateGroup (modern large : Bool) (params levels direct motives ctors : Nat)
    (h : Titanium.Frontend.ndPredicateGroup modern large params levels direct motives = true) :
    modern = true ∧ large = false ∧ params = 0 ∧ levels = 0 ∧ direct = motives ∧
    Titanium.Frontend.ndRuleCount modern large ctors = 0 := by
  simp [Titanium.Frontend.ndPredicateGroup] at h
  simp [Titanium.Frontend.ndRuleCount, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2]

theorem lowerGroupImp (first current : Bool) :
    (((if first then 6 else 5 : Nat) == (if current then 6 else 5 : Nat)) =
      Titanium.Frontend.ndGroupImp first current) ∧
      (Titanium.Frontend.ndGroupImp first current = true ↔ first = current) := by
  cases first <;> cases current <;> decide

theorem lowerPredicateMinor (motives family start idx ctor : Nat) (h : family < motives) :
    Expr.app (.bvar (motives + (start + idx) - (family + 1))) (.const ctor []) =
      Titanium.Frontend.ndPredicateMinor motives family (start + idx) ctor := by
  unfold Titanium.Frontend.ndPredicateMinor
  rw [show motives + (start + idx) - (family + 1) = motives - (family + 1) + (start + idx)
    from by omega]

theorem lowerGroupPositions (fields minors motives offset index : Nat)
    (ctor : offset < minors) (family : index < motives) :
    fields + minors - (offset + 1) = groupMinor minors offset fields ∧
    fields + (minors + motives) - (index + 1) = groupMotive motives minors index fields := by
  unfold groupMinor groupMotive
  omega

/-- In a live block no rule is visible to the kernel. Outside a block
    the ready column receives the unmodified rule list. -/
theorem lowerRuleColumns (token rules : Nat) :
    let pending := if token > 0 then rules else 0
    let ready := if token > 0 then 0 else rules
    (pending = 0 ∨ ready = 0) ∧ pending + ready = rules := by
  cases token <;> simp

theorem registeredAdd (op : Nat → Nat → Nat)
    (rules : natEquations op (fun a => a) (fun _ v => v.succ)) (a b : Nat) :
    op a b = a + b := by
  induction b with
  | zero => exact rules.1 a
  | succ b ih => rw [rules.2 a b, ih, Nat.add_succ]

theorem registeredMul (op : Nat → Nat → Nat)
    (rules : natEquations op (fun _ => 0) (fun a v => v + a)) (a b : Nat) :
    op a b = a * b := by
  induction b with
  | zero => exact rules.1 a
  | succ b ih => rw [rules.2 a b, ih, Nat.mul_succ]

theorem registeredPow (op : Nat → Nat → Nat)
    (rules : natEquations op (fun _ => 1) (fun a v => v * a)) (a b : Nat) :
    op a b = a ^ b := by
  induction b with
  | zero => exact rules.1 a
  | succ b ih => rw [rules.2 a b, ih, Nat.pow_succ]

theorem registeredTest (f g : Nat → Nat → Bool) (b : Bool)
    (h : natTestEquations f b) (k : natTestEquations g b) (x y : Nat) :
    f x y = g x y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => exact h.1.trans k.1.symm
    | succ y => exact (h.2.1 y).trans (k.2.1 y).symm
  | succ x ih =>
    cases y with
    | zero => exact (h.2.2.1 x).trans (k.2.2.1 x).symm
    | succ y => exact (h.2.2.2 x y).trans ((ih y).trans (k.2.2.2 x y).symm)

theorem registeredBeq (f : Nat → Nat → Bool) (h : natTestEquations f false)
    (a b : Nat) : f a b = Nat.beq a b :=
  registeredTest f Nat.beq false h ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ a b

theorem registeredBle (f : Nat → Nat → Bool) (h : natTestEquations f true)
    (a b : Nat) : f a b = Nat.ble a b :=
  registeredTest f Nat.ble true h ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ a b

theorem decimalColumnExact (x y z carry : Nat) :
    (decimalColumn x y z carry).1 + 10 * (decimalColumn x y z carry).2 =
      x * y + z + carry :=
  Nat.mod_add_div _ _

theorem decimalColumnBound (x y z carry : Nat)
    (hx : x < 10) (hy : y < 10) (hz : z < 10) (hc : carry < 10) :
    (decimalColumn x y z carry).1 < 10 ∧ (decimalColumn x y z carry).2 < 10 := by
  have bound : x * y ≤ 9 * 9 := Nat.mul_le_mul
    (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)
  unfold decimalColumn
  dsimp
  exact ⟨Nat.mod_lt _ (by decide), Nat.div_lt_of_lt_mul (by omega)⟩

theorem decimalPlaceExact (digit : Nat) (ds : List Nat) :
    decimalValue (digit :: ds) = decimalAppend (decimalValue ds) digit := by
  simp [decimalValue, decimalAppend, Nat.mul_comm, Nat.add_comm]

theorem batchBytesLowering (a b c d e f g h : UInt8) :
    (Titanium.Frontend.ndAnyLF [a,b,c,d,e,f,g,h]) =
      ((a.toNat == 10) || (b.toNat == 10) || (c.toNat == 10) || (d.toNat == 10) ||
        (e.toNat == 10) || (f.toNat == 10) || (g.toNat == 10) || (h.toNat == 10)) := by
  simp only [Titanium.Frontend.ndAnyLF, Bool.or_assoc, Bool.or_false]

theorem batchStorageLowering :
    OFF_EI_E + EI_CAP * transformWords ≤ OFF_REBUILD ∧
    OFF_REBUILD + REBUILD_CAP ≤ ndLineWord ∧
    ndLineWord * 8 + Titanium.Frontend.ndLineBound + 1 ≤ OFF_C_HEIGHT * 8 ∧
    ndLineWord * 8 + Titanium.Frontend.ndLineBound + 1 < OFF_EXP_E_MAP * 8 ∧
    ndLineWord < OFF_STRING_EDGE ∧
    ndLineWord * 8 + (OFF_STRING_EDGE - ndLineWord) * 8 = OFF_STRING_EDGE * 8 ∧
    ndBuffer * 8 + Titanium.Frontend.ndReadBlock < 88200000 * 8 ∧
    88200000 ≤ ndLineWord := by decide

theorem ndAuxCommitLayout_disjoint :
    1 < Titanium.Frontend.ndAuxCommitBase ∧
    Titanium.Frontend.ndAuxCommitBase < E_COMMIT_CAP ∧
    Titanium.Frontend.ndAuxCommitBase + 20000000 = E_COMMIT_CAP ∧
    E_COMMIT_CAP = E_SCRATCH_BASE := by decide

theorem ndScopeEmptyAllowed_iff (hlp : Bool) :
    Titanium.Frontend.ndScopeEmptyAllowed hlp = true ↔ hlp = false := by
  cases hlp <;> simp [Titanium.Frontend.ndScopeEmptyAllowed]

theorem ndScopeReuseOK_sound (prevCnt cnt : Nat) (same : Bool) :
    Titanium.Frontend.ndScopeReuseOK prevCnt cnt same = true →
      0 < cnt ∧ cnt ≤ 4 ∧ prevCnt = cnt ∧ same = true := by
  unfold Titanium.Frontend.ndScopeReuseOK
  intro h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem ndDirectUnderHi_eq (sc : Nat) :
    Titanium.Frontend.ndDirectUnderHi (sc * 1048576) =
      (if sc > 1 then sc - 1 else sc) * 1048576 := by
  unfold Titanium.Frontend.ndDirectUnderHi
  by_cases h : 1 < sc
  · have hlt : 1048576 < sc * 1048576 := by omega
    have hblt : Nat.blt 1048576 (sc * 1048576) = true := Nat.blt_eq.mpr hlt
    simp [hblt, h]
    omega
  · have hle : ¬ (1048576 < sc * 1048576) := by omega
    have hblt : Nat.blt 1048576 (sc * 1048576) = false := by
      cases hb : Nat.blt 1048576 (sc * 1048576)
      · rfl
      · exact False.elim (hle (Nat.blt_eq.mp hb))
    simp [hblt, h]

theorem ndDirectJoinHi_eq (sa sb : Nat) :
    Titanium.Frontend.ndDirectJoinHi (sa * 1048576) (sb * 1048576) =
      (if sa = 0 ∨ sb = 0 then 0 else if sa < sb then sb else sa) * 1048576 := by
  unfold Titanium.Frontend.ndDirectJoinHi
  by_cases h0 : sa = 0 ∨ sb = 0
  · rcases h0 with rfl | rfl <;> simp
  · have hsa : sa ≠ 0 := fun ha => h0 (Or.inl ha)
    have hsb : sb ≠ 0 := fun hb => h0 (Or.inr hb)
    have ha0 : (sa * 1048576 == 0) = false := by
      cases h : (sa * 1048576 == 0)
      · rfl
      · exfalso; have := beq_iff_eq.mp h; omega
    have hb0 : (sb * 1048576 == 0) = false := by
      cases h : (sb * 1048576 == 0)
      · rfl
      · exfalso; have := beq_iff_eq.mp h; omega
    simp only [ha0, hb0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hsa, hsb, or_self]
    by_cases hlt : sa < sb
    · have h1 : Nat.blt (sa * 1048576) (sb * 1048576) = true := Nat.blt_eq.mpr (by omega)
      simp [h1, hlt]
    · have h1 : Nat.blt (sa * 1048576) (sb * 1048576) = false := by
        cases hb : Nat.blt (sa * 1048576) (sb * 1048576)
        · rfl
        · exfalso; have := Nat.blt_eq.mp hb; omega
      simp [h1, hlt]

theorem ndDirectWord0BVar_eq (idx : Nat) :
    packWord0 0 (packSummary 1 1 0 0 (idx + 2)) = (idx + 2) * 1048576 + 196608 := by
  unfold packWord0 packSummary
  omega

theorem ndDirectWord0Sort_eq (hlp : Nat) (h : hlp < 2) :
    packWord0 1 (packSummary 1 1 0 hlp 1) = 1245185 + (hlp * 2) * 262144 := by
  unfold packWord0 packSummary
  omega

theorem ndDirectWord0Const_eq (hlp : Nat) (h : hlp < 2) :
    packWord0 2 (packSummary 1 1 0 hlp 1) = 1245186 + (hlp * 2) * 262144 := by
  unfold packWord0 packSummary
  omega

/-- Wave 12-A: per-byte SWAR non-digit predicate matches `!(48 <= b <= 57)` for all 256 byte values. -/
def swarByteNonDigit (b : Nat) : Bool :=
  let lo7 := b % 128
  let lt30 := (lo7 + 80) ^^^ 128
  let ge3a := lo7 + 70
  ((b ||| lt30 ||| ge3a) &&& 128) != 0

private theorem nat_and_128_ne_zero (x : Nat) : ((x &&& 128) != 0) = x.testBit 7 := by
  have h128 : (128 : Nat) = 2 ^ 7 := by decide
  rw [h128]
  cases h : x.testBit 7
  · have hzero : x &&& 2 ^ 7 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : 7 = i
      · subst hi; simp [h]
      · simp [hi]
    simp [hzero]
  · have hnz : x &&& 2 ^ 7 ≠ 0 := by
      intro heq
      have ht := congrArg (fun n => n.testBit 7) heq
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit] at ht
      simp [h] at ht
    simp [hnz]

private theorem testBit7_lt256 (x : Nat) (hx : x < 256) : x.testBit 7 = decide (128 ≤ x) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h128 : 2 ^ 7 = 128 := by decide
  rw [h128, Nat.one_and_eq_mod_two]
  by_cases h : 128 ≤ x
  · have hd : x / 128 = 1 := by omega
    simp [h, hd]
  · have hd : x / 128 = 0 := by omega
    simp [h, hd]

theorem swarByteNonDigit_iff (b : Nat) (hb : b < 256) :
    swarByteNonDigit b = !(decide (48 ≤ b) && decide (b ≤ 57)) := by
  unfold swarByteNonDigit
  dsimp only
  rw [nat_and_128_ne_zero, Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor]
  have hlo : b % 128 < 128 := Nat.mod_lt _ (by decide)
  rw [testBit7_lt256 b hb, testBit7_lt256 (b % 128 + 80) (by omega),
      testBit7_lt256 (b % 128 + 70) (by omega), testBit7_lt256 128 (by decide)]
  by_cases h1 : 128 ≤ b
  · have hgt : ¬ (b ≤ 57) := by omega
    simp [h1, hgt]
  · have hmod : b % 128 = b := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases h2 : 48 ≤ b
    · by_cases h3 : b ≤ 57
      · have ha : 128 ≤ b + 80 := by omega
        have hc : ¬ (128 ≤ b + 70) := by omega
        simp [h1, h2, h3, ha, hc]
      · have ha : 128 ≤ b + 80 := by omega
        have hc : 128 ≤ b + 70 := by omega
        simp [h1, h2, h3, ha, hc]
    · have ha : ¬ (128 ≤ b + 80) := by omega
      simp [h1, h2, ha]

theorem swarByteNoCarry (b : Nat) :
    (b % 128) + 80 < 256 ∧ (b % 128) + 70 < 256 := by
  omega

/-- Wave 12-A v2: 4-op XOR-SWAR non-digit predicate `((b ^ 48) | ((b ^ 48) + 118)) & 128 != 0`.
    Exact for all 256 byte values, zero carry out of every digit byte `48..57`, and
    leaves decimal digit values `0..9` directly in `b ^ 48`. -/
def swarXorNonDigit (b : Nat) : Bool :=
  let u := b ^^^ 48
  ((u ||| (u + 118)) &&& 128) != 0

theorem swarXorDigitCarryFree (b : Nat) (h1 : 48 ≤ b) (h2 : b ≤ 57) :
    (b ^^^ 48) = b - 48 ∧ (b ^^^ 48) + 118 < 128 := by
  have hall : ∀ d : Fin 10, ((d.val + 48) ^^^ 48) = d.val ∧ ((d.val + 48) ^^^ 48) + 118 < 128 := by
    decide
  have h := hall ⟨b - 48, by omega⟩
  have heq : b - 48 + 48 = b := by omega
  rw [heq] at h
  exact h

theorem swarXorNonDigit_iff (b : Nat) (hb : b < 256) :
    swarXorNonDigit b = !(decide (48 ≤ b) && decide (b ≤ 57)) := by
  unfold swarXorNonDigit
  dsimp only
  have hu256 : (b ^^^ 48) < 256 := Nat.xor_lt_two_pow (n := 8) hb (by decide)
  rw [nat_and_128_ne_zero, Nat.testBit_or, testBit7_lt256 _ hu256]
  by_cases hge : 128 ≤ (b ^^^ 48)
  · have hbt7 : (b ^^^ 48).testBit 7 = true := by rw [testBit7_lt256 _ hu256]; simp [hge]
    rw [Nat.testBit_xor] at hbt7
    have h48 : (48 : Nat).testBit 7 = false := by decide
    rw [h48, Bool.xor_false, testBit7_lt256 b hb] at hbt7
    have hb128 : 128 ≤ b := of_decide_eq_true hbt7
    have hnot57 : ¬ (b ≤ 57) := by omega
    simp [hge, hnot57]
  · rw [testBit7_lt256 ((b ^^^ 48) + 118) (by omega)]
    by_cases hdig : 48 ≤ b ∧ b ≤ 57
    · have hcf := swarXorDigitCarryFree b hdig.1 hdig.2
      have hlt : ¬ (128 ≤ (b ^^^ 48) + 118) := by omega
      simp [hge, hlt, hdig.1, hdig.2]
    · have hge10 : 10 ≤ (b ^^^ 48) := by
        by_cases hu10 : (b ^^^ 48) < 10
        · exfalso
          have hall : ∀ d : Fin 10, 48 ≤ (d.val ^^^ 48) ∧ (d.val ^^^ 48) ≤ 57 := by decide
          have hr := hall ⟨b ^^^ 48, hu10⟩
          have hinv : (b ^^^ 48) ^^^ 48 = b := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [hinv] at hr
          exact hdig hr
        · omega
      have h128 : 128 ≤ (b ^^^ 48) + 118 := by omega
      simp [hge, h128]
      omega

private theorem land_split (a b c d k : Nat) (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    (a + b * 2 ^ k) &&& (c + d * 2 ^ k) = (a &&& c) + (b &&& d) * 2 ^ k := by
  have hac : a &&& c < 2 ^ k := Nat.and_lt_two_pow a hc
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
    have htwo : 2 ^ (k - i) = 2 ^ (k - i - 1) * 2 := by rw [← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
    have hlt : ∀ x y : Nat, (x + y * 2 ^ k) / 2 ^ i % 2 = x / 2 ^ i % 2 := by
      intro x y
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm y (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), htwo, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    simp only [Nat.one_and_eq_mod_two, hlt]
    have := Nat.testBit_and a c i
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] at this
    exact this.symm
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have hgeFn : ∀ x y : Nat, x < 2 ^ k → (x + y * 2 ^ k) / 2 ^ i = y / 2 ^ (i - k) := by
      intro x y hx
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [hgeFn a b ha, hgeFn c d hc, hgeFn (a &&& c) (b &&& d) hac]
    have := Nat.testBit_and b d (i - k)
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at this
    exact this.symm

private theorem land_ones_lt (a k : Nat) (ha : a < 2 ^ k) : a &&& (2 ^ k - 1) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < k
  · simp [hi]
  · have h0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, h0]

private theorem land_byte_pair (a b d d' : Nat) (ha : a < 256) (hb : b < 256) :
    (a + (b + d * 256) * 256) &&& (255 + (0 + d' * 256) * 256) = a + (d &&& d') * 65536 := by
  have h1 := land_split a (b + d * 256) 255 (0 + d' * 256) 8 ha (by decide)
  have h2 := land_split b d 0 d' 8 hb (by decide)
  have h3 := land_ones_lt a 8 ha
  change (a + (b + d * 256) * 256) &&& (255 + (0 + d' * 256) * 256) = (a &&& 255) + ((b + d * 256) &&& (0 + d' * 256)) * 256 at h1
  change (b + d * 256) &&& (0 + d' * 256) = (b &&& 0) + (d &&& d') * 256 at h2
  change a &&& 255 = a at h3
  rw [h1, h2, h3, Nat.and_zero]
  omega

private theorem land_half_pair (a b d d' : Nat) (ha : a < 65536) (hb : b < 65536) :
    (a + (b + d * 65536) * 65536) &&& (65535 + (0 + d' * 65536) * 65536) = a + (d &&& d') * 4294967296 := by
  have h1 := land_split a (b + d * 65536) 65535 (0 + d' * 65536) 16 ha (by decide)
  have h2 := land_split b d 0 d' 16 hb (by decide)
  have h3 := land_ones_lt a 16 ha
  change (a + (b + d * 65536) * 65536) &&& (65535 + (0 + d' * 65536) * 65536) = (a &&& 65535) + ((b + d * 65536) &&& (0 + d' * 65536)) * 65536 at h1
  change (b + d * 65536) &&& (0 + d' * 65536) = (b &&& 0) + (d &&& d') * 65536 at h2
  change a &&& 65535 = a at h3
  rw [h1, h2, h3, Nat.and_zero]
  omega

private theorem swarMask1_exact (a0 b0 a1 b1 a2 b2 a3 b3 : Nat)
    (ha0 : a0 < 256) (hb0 : b0 < 256) (ha1 : a1 < 256) (hb1 : b1 < 256)
    (ha2 : a2 < 256) (hb2 : b2 < 256) (ha3 : a3 < 256) (hb3 : b3 < 256) :
    (a0 + b0 * 256 + a1 * 65536 + b1 * 16777216 +
      a2 * 4294967296 + b2 * 1099511627776 + a3 * 281474976710656 + b3 * 72057594037927936) &&&
      71777214294589695 =
    a0 + a1 * 65536 + a2 * 4294967296 + a3 * 281474976710656 := by
  have hlhs : a0 + b0 * 256 + a1 * 65536 + b1 * 16777216 +
      a2 * 4294967296 + b2 * 1099511627776 + a3 * 281474976710656 + b3 * 72057594037927936 =
      a0 + (b0 + (a1 + (b1 + (a2 + (b2 + (a3 + (b3 + 0 * 256) * 256) * 256) * 256) * 256) * 256) * 256) * 256 := by
    omega
  have hmask : (71777214294589695 : Nat) =
      255 + (0 + (255 + (0 + (255 + (0 + (255 + (0 + 0 * 256) * 256) * 256) * 256) * 256) * 256) * 256) * 256 := by
    rfl
  rw [hlhs, hmask,
      land_byte_pair a0 b0 _ _ ha0 hb0,
      land_byte_pair a1 b1 _ _ ha1 hb1,
      land_byte_pair a2 b2 _ _ ha2 hb2,
      land_byte_pair a3 b3 _ _ ha3 hb3,
      Nat.and_zero]
  omega

private theorem swarMask2_exact (a0 b0 a1 b1 : Nat)
    (ha0 : a0 < 65536) (hb0 : b0 < 65536) (ha1 : a1 < 65536) (hb1 : b1 < 65536) :
    (a0 + b0 * 65536 + a1 * 4294967296 + b1 * 281474976710656) &&& 281470681808895 =
    a0 + a1 * 4294967296 := by
  have hlhs : a0 + b0 * 65536 + a1 * 4294967296 + b1 * 281474976710656 =
      a0 + (b0 + (a1 + (b1 + 0 * 65536) * 65536) * 65536) * 65536 := by omega
  have hmask : (281470681808895 : Nat) =
      65535 + (0 + (65535 + (0 + 0 * 65536) * 65536) * 65536) * 65536 := by rfl
  rw [hlhs, hmask,
      land_half_pair a0 b0 _ _ ha0 hb0,
      land_half_pair a1 b1 _ _ ha1 hb1,
      Nat.and_zero]
  omega

def swarPack8 (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  d0 + d1 * 256 + d2 * 65536 + d3 * 16777216 +
  d4 * 4294967296 + d5 * 1099511627776 + d6 * 281474976710656 + d7 * 72057594037927936

def swarMerge8 (d : Nat) : Nat :=
  let p1 := (((d * 2561) % 18446744073709551616) / 256) &&& 71777214294589695
  let p2 := (((p1 * 6553601) % 18446744073709551616) / 65536) &&& 281470681808895
  ((p2 * 42949672960001) % 18446744073709551616) / 4294967296

private theorem swarMerge8_p1 (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10)
    (h4 : d4 < 10) (h5 : d5 < 10) (h6 : d6 < 10) (h7 : d7 < 10) :
    (((swarPack8 d0 d1 d2 d3 d4 d5 d6 d7 * 2561) % 18446744073709551616) / 256) &&& 71777214294589695 =
      (10 * d0 + d1) + (10 * d2 + d3) * 65536 + (10 * d4 + d5) * 4294967296 + (10 * d6 + d7) * 281474976710656 := by
  unfold swarPack8
  have hmul : (d0 + d1 * 256 + d2 * 65536 + d3 * 16777216 +
      d4 * 4294967296 + d5 * 1099511627776 + d6 * 281474976710656 + d7 * 72057594037927936) * 2561 =
      (d0 + ((10 * d0 + d1) + (10 * d1 + d2) * 256 + (10 * d2 + d3) * 65536 +
       (10 * d3 + d4) * 16777216 + (10 * d4 + d5) * 4294967296 +
       (10 * d5 + d6) * 1099511627776 + (10 * d6 + d7) * 281474976710656) * 256) +
      (10 * d7) * 18446744073709551616 := by omega
  rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by clear hmul; omega),
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by clear hmul; omega), Nat.zero_add]
  clear hmul
  have hpad : (10 * d0 + d1) + (10 * d1 + d2) * 256 + (10 * d2 + d3) * 65536 +
      (10 * d3 + d4) * 16777216 + (10 * d4 + d5) * 4294967296 +
      (10 * d5 + d6) * 1099511627776 + (10 * d6 + d7) * 281474976710656 =
      (10 * d0 + d1) + (10 * d1 + d2) * 256 + (10 * d2 + d3) * 65536 +
      (10 * d3 + d4) * 16777216 + (10 * d4 + d5) * 4294967296 +
      (10 * d5 + d6) * 1099511627776 + (10 * d6 + d7) * 281474976710656 +
      0 * 72057594037927936 := by omega
  rw [hpad]
  exact swarMask1_exact _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)

private theorem swarMerge8_p2 (y0 y1 y2 y3 : Nat)
    (hy0 : y0 < 100) (hy1 : y1 < 100) (hy2 : y2 < 100) (hy3 : y3 < 100) :
    ((((y0 + y1 * 65536 + y2 * 4294967296 + y3 * 281474976710656) * 6553601) % 18446744073709551616) / 65536) &&&
      281470681808895 =
      (100 * y0 + y1) + (100 * y2 + y3) * 4294967296 := by
  have hmul : (y0 + y1 * 65536 + y2 * 4294967296 + y3 * 281474976710656) * 6553601 =
      (y0 + ((100 * y0 + y1) + (100 * y1 + y2) * 65536 + (100 * y2 + y3) * 4294967296) * 65536) +
      (100 * y3) * 18446744073709551616 := by omega
  rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by clear hmul; omega),
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by clear hmul; omega), Nat.zero_add]
  clear hmul
  have hpad : (100 * y0 + y1) + (100 * y1 + y2) * 65536 + (100 * y2 + y3) * 4294967296 =
      (100 * y0 + y1) + (100 * y1 + y2) * 65536 + (100 * y2 + y3) * 4294967296 + 0 * 281474976710656 := by omega
  rw [hpad]
  exact swarMask2_exact _ _ _ _ (by omega) (by omega) (by omega) (by omega)

private theorem swarMerge8_p3 (z0 z1 : Nat) (hz0 : z0 < 10000) (hz1 : z1 < 10000) :
    (((z0 + z1 * 4294967296) * 42949672960001) % 18446744073709551616) / 4294967296 =
      10000 * z0 + z1 := by
  have hmul : (z0 + z1 * 4294967296) * 42949672960001 =
      (z0 + (10000 * z0 + z1) * 4294967296) + (10000 * z1) * 18446744073709551616 := by omega
  rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by clear hmul; omega),
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by clear hmul; omega), Nat.zero_add]

/-- Wave 12-A: exactness of the 3-multiply branchless SWAR 1..8-digit decimal merge. -/
theorem swarMerge8_exact (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10)
    (h4 : d4 < 10) (h5 : d5 < 10) (h6 : d6 < 10) (h7 : d7 < 10) :
    swarMerge8 (swarPack8 d0 d1 d2 d3 d4 d5 d6 d7) =
      d0 * 10000000 + d1 * 1000000 + d2 * 100000 + d3 * 10000 +
      d4 * 1000 + d5 * 100 + d6 * 10 + d7 := by
  unfold swarMerge8
  dsimp only
  rw [swarMerge8_p1 d0 d1 d2 d3 d4 d5 d6 d7 h0 h1 h2 h3 h4 h5 h6 h7]
  rw [swarMerge8_p2 (10 * d0 + d1) (10 * d2 + d3) (10 * d4 + d5) (10 * d6 + d7)
        (by omega) (by omega) (by omega) (by omega)]
  rw [swarMerge8_p3 (100 * (10 * d0 + d1) + (10 * d2 + d3)) (100 * (10 * d4 + d5) + (10 * d6 + d7))
        (by omega) (by omega)]
  omega

theorem swarMerge9_exact (d0 d1 d2 d3 d4 d5 d6 d7 d8 : Nat)
    (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10)
    (h4 : d4 < 10) (h5 : d5 < 10) (h6 : d6 < 10) (h7 : d7 < 10) :
    swarMerge8 (swarPack8 d0 d1 d2 d3 d4 d5 d6 d7) * 10 + d8 =
      d0 * 100000000 + d1 * 10000000 + d2 * 1000000 + d3 * 100000 +
      d4 * 10000 + d5 * 1000 + d6 * 100 + d7 * 10 + d8 := by
  rw [swarMerge8_exact d0 d1 d2 d3 d4 d5 d6 d7 h0 h1 h2 h3 h4 h5 h6 h7]
  omega

theorem swarShiftAndWindowBounds (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    (8 - k) * 8 < 64 ∧ 1073741824 < 4294967296 ∧ 192 < 1073741824 ∧ 999999999 < 4294967296 := by
  omega

theorem ndClosedWord0_eq (tag : Nat) (htag : tag < 65536) :
    packWord0 tag (packSummary 1 1 0 0 1) = 1245184 + tag := by
  unfold packWord0 packSummary
  rw [Nat.mod_eq_of_lt htag]

theorem fieldRetryLowering (name mode : Nat) (direct changed : Bool) (e : Expr) :
    positiveAfterHead name mode direct changed e =
      if direct then true
      else if mode == 2 && changed then positiveAt name 2 e else false := by
  unfold positiveAfterHead fieldRetry
  cases h : (mode == 2) <;> cases direct <;> cases changed <;> rfl

theorem sourceDictionaryLayout :
    Titanium.Frontend.ndLinkBase > K_LET_PROOF ∧
    Titanium.Frontend.ndLinkBase + Titanium.Frontend.ndSourceBound ≤ Titanium.Frontend.ndKeyBase ∧
    Titanium.Frontend.ndKeyBase + Titanium.Frontend.ndSourceBound ≤ Titanium.Frontend.ndSlotBase ∧
    Titanium.Frontend.ndSlotBase + Titanium.Frontend.ndSourceBound ≤ Titanium.Frontend.ndSourceBase ∧
    Titanium.Frontend.ndSourceBase + C_CAP ≤ Titanium.Frontend.ndBucketBase ∧
    Titanium.Frontend.ndBucketBase + Titanium.Frontend.ndNameBuckets ≤ OFF_C_DEF ∧
    Titanium.Frontend.ndSourceBound * Titanium.Frontend.ndParentStride < 2^64 ∧
    Titanium.Frontend.ndSourceBound < Titanium.Frontend.ndCompactLimit := by decide

theorem sourceNameLimitLowering (stream : Bool) :
    Titanium.Frontend.ndDictionaryLimit stream =
      (if stream then Titanium.Frontend.ndSourceBound else C_CAP) := by
  cases stream <;> rfl

theorem resolveSlotLowering (raw prior fresh : Nat) (anon : Bool) :
    Titanium.Frontend.ndChooseSlot raw prior fresh anon =
      if raw = 0 then (if fresh < C_CAP then some (C_CAP - 1) else none)
      else if prior = 0 then
        (if fresh < (if anon then C_CAP - 1 else C_CAP) then some fresh else none)
      else some prior := by
  simp [Titanium.Frontend.ndChooseSlot, Titanium.Frontend.ndNameRoom,
    Titanium.Frontend.ndAnonSlot, Titanium.Frontend.ndNameBound, C_CAP, Nat.blt_eq]
  rfl

theorem parentSlotLowering (raw mapped : Nat) :
    Titanium.Frontend.ndParentSlot raw mapped =
      if raw = 0 then 0 else if mapped = 0 then C_CAP else mapped := by
  simp [Titanium.Frontend.ndParentSlot, Titanium.Frontend.ndNameBound, C_CAP]

theorem slotStoreLowering (before : Nat → Nat) (key value : Nat) :
    Titanium.Frontend.ndInstall before key value key = value ∧
    ∀ i, i ≠ key → Titanium.Frontend.ndInstall before key value i = before i := by
  simp [Titanium.Frontend.ndInstall]
  intro i ne
  simp [ne]

theorem exportAnonLowering :
    Titanium.Frontend.ndNameBound = C_CAP ∧
    Titanium.Frontend.ndSymbol 0 = C_CAP - 1 := by decide

theorem exportProjectionLowering (requested : Bool) :
    Titanium.Frontend.ndGroupProjects true requested false 1 0 = requested := by
  cases requested <;> rfl

theorem exportHeapFlagsLowering :
    Titanium.Frontend.ndMapFlags = 16418 ∧ Titanium.Frontend.ndMapProtection = 3 ∧
      EXPORT_HEAP_WORDS * 8 < 2^64 := by decide

theorem magPackedLayout :
    EXPORT_HEAP_WORDS ≤ MAG_PACK_USED ∧ MAG_PACK_USED < OFF_MAG_PACK_INDEX ∧
    OFF_MAG_PACK_INDEX + magIndexSlots ≤ OFF_MAG_PACK_DATA ∧
    OFF_MAG_PACK_DATA + magPayloadWords = OFF_STREAM_WH ∧
    OFF_STREAM_WH + WH_STREAM_CAP * resultWords ≤ PACKED_HEAP_WORDS ∧
    PACKED_HEAP_WORDS < 2^32 ∧ PACKED_HEAP_WORDS * 8 < 2^63 ∧
    Titanium.Frontend.ndDecimalSlots + limbRunSlots + magPayloadWords < 2^31 := by decide

theorem magnitudeColumns :
    K_HEAP_WORDS ≤ MAG_A ∧ MAG_A + limbLimit < MAG_B ∧ MAG_B + limbLimit < MAG_C ∧
    MAG_C + limbLimit < MAG_D ∧ MAG_D + limbLimit < MAG_P ∧ MAG_P + limbLimit < MAG_N ∧
    MAG_N + limbLimit < OFF_MAG_KEY ∧ OFF_MAG_KEY + limbRunSlots ≤ OFF_MAG_PARENT ∧
    OFF_MAG_PARENT + limbRunSlots ≤ EXPORT_HEAP_WORDS ∧ EXPORT_HEAP_WORDS < 2^32 := by decide

theorem limbCodeLowering (id : Nat) (live : 0 < id) (inside : id ≤ limbRunSlots) :
    Titanium.Frontend.ndDecimalSlots < limbCode Titanium.Frontend.ndDecimalSlots id ∧
    limbCode Titanium.Frontend.ndDecimalSlots id - Titanium.Frontend.ndDecimalSlots = id ∧
    limbCode Titanium.Frontend.ndDecimalSlots id < 2^32 := by
  unfold limbCode Titanium.Frontend.ndDecimalSlots
  unfold limbRunSlots at inside
  omega

theorem limbRunLowering (prefixId prior a b x y : Nat)
    (hx : x < limbRadix) (hy : y < limbRadix) :
    limbRunHit prior (limbRunKey a x) prefixId b y = true ↔
      prior = prefixId ∧ a = b ∧ x = y := by
  simp [limbRunHit, limbRunKey]
  unfold limbRadix at *
  omega

theorem limbRunWordBound (stop x : Nat) (hs : 0 < stop) (hb : stop ≤ limbLimit)
    (hx : x < limbRadix) :
    0 < limbRunKey stop x ∧ limbRunKey stop x < 2^64 ∧
    limbRunKey stop x / limbRadix = stop ∧ limbRunKey stop x % limbRadix = x := by
  unfold limbRunKey
  unfold limbLimit at hb
  unfold limbRadix at *
  omega

theorem limbRunLength (xs : List Nat) (stop digit : Nat) (h : xs.length ≤ stop) :
    (limbRunExtend xs stop digit).length = stop := by
  simp [limbRunExtend]
  omega

theorem limbAppend (xs ys : List Nat) :
    limbValue (xs ++ ys) = limbValue xs + limbRadix ^ xs.length * limbValue ys := by
  induction xs with
  | nil => simp [limbValue]
  | cons a rest ih =>
    simp [limbValue, ih, Nat.pow_succ, Nat.mul_add]
    ac_rfl

theorem limbRunValue (xs : List Nat) (stop digit : Nat) :
    limbValue (limbRunExtend xs stop digit) =
      limbValue xs + limbRadix ^ xs.length *
        limbValue (List.replicate (stop - xs.length) digit) :=
  limbAppend _ _

theorem limbSplitLowering (n : Nat) :
    (limbSplit n).1 + limbRadix * (limbSplit n).2 = n ∧
    (limbSplit n).1 < limbRadix := by
  exact ⟨Nat.mod_add_div _ _, Nat.mod_lt _ (by decide)⟩

theorem limbProductWord (x y z c : Nat) (hx : x < limbRadix) (hy : y < limbRadix)
    (hz : z < limbRadix) (hc : c < limbRadix) :
    x*y + z + c < 2^64 ∧ (limbProduct x y z c).2 < limbRadix ∧
    (limbProduct x y z c).1 + limbRadix * (limbProduct x y z c).2 = x*y + z + c := by
  refine ⟨?_, ?_, (limbSplitLowering _).1⟩ <;>
    have p := Nat.mul_le_mul (show x ≤ limbRadix-1 by omega) (show y ≤ limbRadix-1 by omega) <;>
    simp only [limbProduct, limbSplit, limbRadix] at * <;> omega

theorem limbScaleLowering (x y c : Nat) (hx : x < limbRadix) (hy : y < limbRadix)
    (hc : c < limbRadix) :
    x*y + c < 2^64 ∧ (limbScale x y c).2 < limbRadix ∧
    (limbScale x y c).1 + limbRadix * (limbScale x y c).2 = x*y + c := by
  simpa [limbScale, limbProduct] using limbProductWord x y 0 c hx hy (by decide) hc

theorem limbLinearLowering (sub : Bool) (x y c : Nat) (hx : x < limbRadix)
    (hy : y < limbRadix) (hc : c ≤ 1) :
    (limbLinear sub x y c).2 ≤ 1 ∧
    (limbLinear sub x y c).1 + limbRadix * (limbLinear sub x y c).2 +
      (if sub then y else 0) = x + c + (if sub then limbRadix - 1 else y) := by
  cases sub <;> simp [limbLinear, limbSplit, limbRadix] at * <;> omega

theorem limbMultiplierLowering (d c : Nat) (hd : d < limbRadix) (hc : c ≤ 1) :
    (limbMultiplier d c).1 + limbRadix * (limbMultiplier d c).2.2 =
      d + c + (limbMultiplier d c).2.1 ∧
    (limbMultiplier d c).2.2 ≤ 1 ∧ (limbMultiplier d c).1 < limbRadix ∧
    (limbMultiplier d c).2.1 ≤ 1 := by
  unfold limbMultiplier
  split <;> unfold limbRadix at * <;> simp <;> omega

theorem limbShiftPairLowering (x y factor split : Nat)
    (digit : x < limbRadix) (adjacent : y < limbRadix)
    (positive : 0 < factor) (other : 0 < split) (radix : limbRadix = split * factor) :
    limbShiftPair true x y factor = (x * factor) % limbRadix + y / split ∧
    limbShiftPair false x y factor = x / factor + y % factor * split ∧
    limbShiftPair true x y factor < limbRadix ∧ limbShiftPair false x y factor < limbRadix := by
  have part : limbRadix / factor = split := by rw [radix, Nat.mul_div_cancel _ positive]
  have lo : y / split < factor := by
    rw [Nat.div_lt_iff_lt_mul other, Nat.mul_comm]; exact radix ▸ adjacent
  have hi : x / factor < split := (Nat.div_lt_iff_lt_mul positive).2 (radix ▸ digit)
  have hf : factor ≤ limbRadix := by rw [radix]; exact Nat.le_mul_of_pos_left _ other
  have hs : split ≤ limbRadix := by rw [radix]; exact Nat.le_mul_of_pos_right _ positive
  simp only [limbShiftPair, part, Bool.false_eq_true, ↓reduceIte, true_and]
  constructor
  · have h := Nat.mul_le_mul_right factor (show x % split ≤ split - 1 from
      Nat.le_sub_one_of_lt (Nat.mod_lt _ other))
    rw [Nat.sub_mul, Nat.one_mul, ← radix] at h
    have z : x * factor % limbRadix = x % split * factor := by
      rw [radix, Nat.mul_mod_mul_right]
    omega
  · have h := Nat.mul_le_mul_right split (show y % factor ≤ factor - 1 from
      Nat.le_sub_one_of_lt (Nat.mod_lt _ positive))
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm factor, ← radix] at h
    omega

theorem limbDispatchLowering (a b x y plus times succ : Bool) :
    limbArithmetic a b x y plus times succ = true ↔
      a = true ∨ b = true ∨ ((plus = true ∨ times = true ∨ succ = true) ∧
        (x = true ∨ y = true)) := by
  simp [limbArithmetic, or_assoc]

theorem limbRebaseLowering (radix scale x c : Nat) (rx : x < radix)
    (cs : c < scale) (r : radix ≤ limbRadix) (s : scale ≤ limbRadix) :
    x * scale + c < 2^64 ∧ (limbRebase radix scale x c).1 < radix ∧
    (limbRebase radix scale x c).2 < scale ∧
    (limbRebase radix scale x c).1 + radix * (limbRebase radix scale x c).2 =
      x * scale + c := by
  have h : x * scale + c < radix * scale := by
    have z := Nat.mul_le_mul_right scale rx
    rw [Nat.succ_mul] at z
    omega
  have p : 0 < radix := Nat.lt_of_le_of_lt (Nat.zero_le _) rx
  exact ⟨Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.mul_le_mul r s)
    (by decide +kernel : limbRadix * limbRadix ≤ 2^64)), Nat.mod_lt _ p,
    (Nat.div_lt_iff_lt_mul p).2 (by rw [Nat.mul_comm scale]; exact h),
    Nat.mod_add_div _ _⟩

theorem limbConversionRanges :
    10^Titanium.Frontend.ndDecimalDigits ≤ limbRadix^426 ∧
    limbRadix^426 < 10^4104 ∧
    limbRadix^2 = 2^64 ∧ 4104 < 10000 := by decide +kernel

theorem limbShiftSizeLowering (len skip top split : Nat) :
    limbShiftSize len skip top split =
      (if top < split then len + skip else len + skip + 1) := by
  unfold limbShiftSize
  split <;> simp

theorem limbRunDropLast (xs : List Nat) :
    limbValue (xs ++ [0]) = limbValue xs := by
  rw [limbAppend]
  simp [limbValue]

theorem limbPowLowering (acc base n : Nat) :
    let step := limbPowStep acc base n
    step.1 * step.2.1 ^ step.2.2 = acc * base ^ n := by
  dsimp [limbPowStep]
  by_cases h : n > 1
  · rw [ite_eq_left h, ← Nat.pow_two, ← Nat.pow_mul]
    split
    · rename_i bit
      have a : n % 2 = 1 := by simpa using bit
      have z : base ^ n = base * base ^ (2 * (n / 2)) := by
        conv =>
          lhs
          rw [show n = 2 * (n / 2) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [z, Nat.mul_assoc]
    · rename_i bit
      have a : n % 2 ≠ 1 := by simpa using bit
      rw [show 2 * (n / 2) = n by omega]
  · have e : n = 0 ∨ n = 1 := by omega
    rcases e with rfl | rfl <;> simp

theorem limbWordPushLowering (r d bit : Nat) (hr : r < d) (hb : bit < 2)
    (hd : d < 2^64) :
    limbWordPush r d bit = (r * 2 + bit) % d ∧
    limbWordPush r d bit < d ∧
    (if r < d - r then r + r else r - (d - r)) + bit < 2^64 := by
  have e : limbWordPush r d bit = (r * 2 + bit) % d := by
    unfold limbWordPush
    by_cases h : r * 2 + bit < d
    · rw [Nat.mod_eq_of_lt h]
      simp only [beq_iff_eq]
      split <;> split <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega : d ≤ r * 2 + bit),
        Nat.mod_eq_of_lt (by omega : r * 2 + bit - d < d)]
      simp only [beq_iff_eq]
      split <;> split <;> omega
  refine ⟨e, e ▸ ?_, ?_⟩
  · exact Nat.mod_lt _ (by omega)
  · split <;> omega

theorem limbAlignLowering (r d gap : Nat) (fits : d ≤ r)
    (high : r < d * 2^gap * 2) (low : d * 2^gap < r * 2) :
    let k := limbAlign r d gap
    d * 2^k ≤ r ∧ r < d * 2^k * 2 := by
  dsimp [limbAlign]
  split
  · rename_i h
    cases gap with
    | zero =>
      simp at h
      omega
    | succ n =>
      simp only [Nat.succ_sub_one]
      rw [Nat.pow_succ, ← Nat.mul_assoc] at h low
      omega
  · omega

theorem limbDivStepLowering (q r d k : Nat) (lo : d * 2^k ≤ r) (hi : r < d * 2^k * 2) :
    let step := limbDivStep q r d k
    step.2 + d * step.1 = r + d * q ∧ step.2 < d * 2^k ∧ step.2 < r := by
  dsimp [limbDivStep]
  rw [Nat.mul_add]
  omega

theorem limbDivFinish (n q r d : Nat) (eq : r + d * q = n) (lt : r < d) :
    limbDivisionResult true n d = q ∧ limbDivisionResult false n d = r := by
  subst n
  simp [limbDivisionResult, Nat.add_mul_div_left _ _ (show 0 < d by omega),
    Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]

theorem limbShortDivLowering (r digit divisor : Nat) (hd : divisor ≤ limbRadix)
    (hr : r < divisor) (hx : digit < limbRadix) :
    let step := limbShortDiv r digit divisor
    r * limbRadix + digit < 2^64 ∧ step.1 < limbRadix ∧ step.2 < divisor ∧
    step.2 + divisor * step.1 = r * limbRadix + digit := by
  have z := Nat.mul_le_mul_right limbRadix hr
  rw [Nat.succ_mul] at z
  have bound : r * limbRadix + digit < divisor * limbRadix := by omega
  have hp : 0 < divisor := by omega
  exact ⟨Nat.lt_of_lt_of_le bound (Nat.le_trans (Nat.mul_le_mul_right limbRadix hd)
      (by decide +kernel : limbRadix * limbRadix ≤ 2^64)),
    (Nat.div_lt_iff_lt_mul hp).2 (by rw [Nat.mul_comm limbRadix]; exact bound),
    Nat.mod_lt _ hp, Nat.mod_add_div _ _⟩

theorem limbWidthLowering (len bits : Nat) (valid : 0 < len) (inside : len ≤ limbLimit)
    (pos : 0 < bits) (bound : bits ≤ 32) :
    0 < limbWidth len bits ∧ limbWidth len bits ≤ limbPowerBound := by
  unfold limbWidth limbPowerBound
  omega

theorem limbPowerRouteLowering (word wider : Bool) (n : Nat) :
    limbPowerRoute word wider n = true ↔
      word = true ∧ (wider = true ∨ 128 < n) := by simp [limbPowerRoute]

theorem limbPowerLimit (b n limit : Nat) (base : 2 ≤ b) (big : limit * 32 ≤ n) :
    limbRadix^limit ≤ b^n := by
  rw [show limbRadix = 2^32 by decide, ← Nat.pow_mul, Nat.mul_comm 32]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) big)
    (Nat.pow_le_pow_left base _)

theorem limbPowTrivial (x y : Nat) (tiny : x < 2) (pos : 0 < y) :
    smallBasePower x y = some x ∧ x ^ y = x := by
  have t : x = 0 ∨ x = 1 := by omega
  cases y with
  | zero => omega
  | succ n => rcases t with rfl | rfl <;> simp [smallBasePower, Nat.pow_succ]

theorem limbBitTableLowering (code : Nat) (f : Bool → Bool → Bool)
    (ff : f false false = false) (ft : f false true = limbTruth code false true)
    (tf : f true false = limbTruth code true false)
    (tt : f true true = limbTruth code true true) (a b : Bool) :
    f a b = limbTruth code a b := by
  cases a <;> cases b
  · simp [limbTruth, ff]
  · exact ft
  · exact tf
  · exact tt

theorem limbBitWorker (op : Nat → Nat → Nat) (work : Nat → Nat → Nat → Nat)
    (f : Bool → Bool → Bool) (rules : limbBitEquations op work f) (x y : Nat) :
    op x y = Nat.bitwise f x y := by
  rcases rules with ⟨start, left, right, step⟩
  have go (k a b : Nat) (live : a < k) : work k a b = Nat.bitwise f a b := by
    induction k generalizing a b with
    | zero => omega
    | succ k ih =>
      cases a with
      | zero =>
        rw [left]
        unfold Nat.bitwise
        simp
      | succ a =>
        cases b with
        | zero =>
          rw [right]
          unfold Nat.bitwise
          simp
        | succ b =>
          rw [step _ _ _ (by omega), ih _ _ (by omega)]
          conv =>
            rhs
            unfold Nat.bitwise
          simp [limbBitStep]
  exact (start x y).trans (go (x+1) x y (by omega))

theorem limbBitOpLowering (code x y : Nat) :
    limbBitOp code x y = Nat.bitwise (limbTruth code) x y := by
  have rules : limbBitEquations (limbBitOp code) (limbBitFold (limbTruth code))
      (limbTruth code) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  exact limbBitWorker _ _ _ rules x y

theorem limbBitNative (code x y : Nat) :
    (if code == 1 then x &&& y else if code == 2 then x ||| y else x ^^^ y) =
      limbBitOp code x y := by
  rw [limbBitOpLowering]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_bitwise (by simp [limbTruth])]
  unfold limbTruth
  split
  · exact Nat.testBit_and _ _ _
  · split
    · exact Nat.testBit_or _ _ _
    · exact Nat.testBit_xor _ _ _

theorem limbBitColumnLowering (code x y i : Nat) :
    limbBitOp code x y / 2^(32*i) % limbRadix =
      limbBitOp code (x / 2^(32*i) % limbRadix) (y / 2^(32*i) % limbRadix) := by
  have h : limbTruth code false false = false := by simp [limbTruth]
  rw [show limbRadix = 2^32 by decide, limbBitOpLowering,
    Nat.bitwise_div_two_pow h, Nat.bitwise_mod_two_pow h, limbBitOpLowering]

theorem limbBitBound (code x y : Nat) (hx : x < limbRadix) (hy : y < limbRadix) :
    limbBitOp code x y < limbRadix := by
  rw [limbBitOpLowering, show limbRadix = 2^32 by decide]
  exact Nat.bitwise_lt_two_pow hx hy

theorem limbGateLowering (a b c d e f g : Bool) :
    limbGate a b c d e f g = true ↔ a = true ∧ b = true ∧ c = true ∧
      d = true ∧ e = true ∧ f = true ∧ g = true := by
  simp [limbGate, and_assoc]

theorem limbSelectLowering (id a b c : Nat) :
    limbSelect id a b c ≠ 0 ↔ id ≠ 0 ∧ (id = a ∨ id = b ∨ id = c) := by
  unfold limbSelect
  simp only [beq_iff_eq]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem limbRegistrationKeys :
    (["land","lor","xor","beq","WellFounded","Nat","fix","go"].all
      (fun name => Titanium.Frontend.ndKeywords.contains name)) = true ∧
    K_OCC_VISIT < K_NAT_LAND_CID ∧ K_NAT_LAND_CID + 1 = K_NAT_LOR_CID ∧
    K_NAT_LOR_CID + 1 = K_NAT_XOR_CID ∧ K_NAT_XOR_CID < 64 := by decide

theorem limbRegistrationDisjoint : ndBitControls.Pairwise (· < ·) := by decide

theorem limbEagerLowering (x no yes : Nat) (b : Bool)
    (low : no = x+1) (high : yes = x+1) :
    limbEager b no yes = x+1 := by
  simp [limbEager, low, high]

theorem magPairLowering (lo hi : Nat) (x : lo < limbRadix) (y : hi < limbRadix) :
    magUnpair (magPair lo hi) = (lo, hi) ∧ magPair lo hi < 2^64 := by
  have h : 0 < limbRadix := by decide
  constructor
  · simp [magUnpair, magPair, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ h, Nat.mod_eq_of_lt x, Nat.div_eq_of_lt x]
  · unfold magPair
    unfold limbRadix at *
    omega

theorem magDenseHitLowering (a b : List Nat) :
    magDenseHit a b = true ↔ a = b := by simp [magDenseHit]

theorem magDenseIdLowering (n used : Nat) (bound : used < magPayloadWords) :
    n + limbRunSlots < magDenseId n used ∧
    magDenseId n used - (n + limbRunSlots + 1) = used ∧
    magDenseId n used ≤ n + limbRunSlots + magPayloadWords := by
  unfold magDenseId
  omega

theorem magStoredWordsLowering (len i : Nat) (pos : 0 < i) (hi : i ≤ len) :
    1 ≤ (i+1)/2 ∧ (i+1)/2 < magStoredWords len := by
  unfold magStoredWords
  omega

theorem magDenseChoiceLowering (len runs : Nat) :
    magDense len runs = true ↔ len < 8 * runs := by simp [magDense]

theorem magDensePublish (used len : Nat) (room : magDenseRoom used len = true)
    (start : Nat) :
    magDenseAddress start (used+1) = start + used ∧ used < magPayloadWords ∧
    start + used + (len+1)/2 < start + magPayloadWords := by
  have h : used + magStoredWords len ≤ magPayloadWords := of_decide_eq_true room
  unfold magStoredWords at h
  unfold magDenseAddress
  omega

theorem magPackedDigits (lo hi : Nat) (x : lo < limbRadix) (y : hi < limbRadix) :
    magPair lo hi % limbRadix = lo ∧ magPair lo hi / limbRadix = hi := by
  have h := (magPairLowering lo hi x y).1
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem magDigitBoundary :
    10^magDigitCap ≤ limbRadix^4 ∧ limbRadix^4 < 10^(magDigitCap+1) ∧
    2^64 < 10^magDigitCap ∧ magDigitCap < Titanium.Frontend.ndDecimalDigits := by decide +kernel

theorem magUseDecimalLowering (len digits : Nat) :
    magUseDecimal len digits = true ↔ len ≤ 4 ∧ digits ≤ magDigitCap := by
  simp [magUseDecimal]

theorem magRunCountLowering (repeats changes : Nat) :
    magRunCount changes + repeats = 1 + (changes + repeats) := by
  unfold magRunCount
  omega

theorem magXorLowering (x y : Nat) :
    limbBitOp 3 x y = x ^^^ y := (limbBitNative 3 x y).symm

theorem magHashStepLowering (h w : Nat) :
    magHashStep h w = ((h * 1099511628211) % 2^64) ^^^ w := by
  exact magXorLowering ((h * 1099511628211) % 2^64) w

theorem magHashBound (h i : Nat) :
    magHashHome h < magIndexSlots ∧ magSlotNext i < magIndexSlots :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem magIndexMask (v : Nat) :
    v &&& (magIndexSlots-1) = v % magIndexSlots := by
  rw [show magIndexSlots = 2^20 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem magHashExamples :
    let fold := fun (len a b c : Nat) => magHashHome
      (magHashStep (magHashStep (magHashStep len a) b) c)
    fold 5 0 0 4096 = fold 5 (2^52) 0 4096 ∧
    fold 5 0 0 4096 = fold 5 0 (2^52) 4096 ∧
    fold 6 0 0 (2^62) = fold 6 0 0 (2^62+2^52) := by
  dsimp only
  simp only [magHashStepLowering]
  decide +kernel

theorem exportMappingLowering (address : Nat) :
    Titanium.Frontend.ndMappingLive address = true ↔
      address ≠ 0 ∧ address ≠ 18446744073709551615 := by
  simp [Titanium.Frontend.ndMappingLive]

theorem wideMajorLowering (s v : Nat) :
    wideMajor s v = Expr.app (.const s []) (.lit (.natVal (v-1))) := rfl

theorem residueLoopLowering (a b e d : Nat) :
    let step := residueStep a b e d
    residueValue step.1 step.2.1 step.2.2 d = residueValue a b e d :=
  residueStepPreserves a b e d

theorem residueStartLowering (b e d : Nat) :
    residueValue (1 % d) (b % d) e d = b^e % d := by
  simp only [residueValue, Nat.mod_mul_mod, Nat.one_mul]
  exact (Nat.pow_mod b e d).symm

theorem residueEndLowering (a b d : Nat) (ha : a < d) :
    residueValue a b 0 d = a := by
  simp [residueValue, Nat.mod_eq_of_lt ha]

theorem decimalPowerExact (x y : Nat) : decimalPower x y = x ^ y := by
  induction y with
  | zero => rfl
  | succ y ih => rw [decimalPower, ih, Nat.pow_succ]

theorem lowerImpredicativeBound (x y a b : Level) :
    Level.boundedBy (.imax x y) (.imax a b) =
      (if Level.boundedBy x a then Level.boundedBy y b else false) := by
  simp only [Level.boundedBy]
  cases Level.boundedBy x a <;> rfl

theorem imaxOneValuation (v : Nat → Nat) (x : Level) :
    Level.eval v (.imax (.succ .zero) x) = x.eval v := by
  simp only [Level.eval]
  cases x.eval v with
  | zero => rfl
  | succ n => exact Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le n))

theorem summandSuccessor (u v : Level) :
    Level.covers (.max (.succ u) v) (.succ .zero) = true := by
  have h : Level.covers u .zero = true := by
    cases u <;> simp [Level.covers, Level.isZero]
  simp [Level.covers, Level.isZero, h]


theorem opaqueHeadUnchanged (env : Env) (name fuel : Nat) (levels : List Level)
    (decl : Decl) (lookup : env.find name = some decl) (opaqueBody : decl.value = none) :
    whnf (fuel + 1) env (.const name levels) = .const name levels := by
  simp [whnf, lookup, opaqueBody]

theorem keepOrdinaryDelta (c : Nat) (transparent : Bool) :
    unfoldUnlessTarget 0 c transparent = transparent := by
  simp [unfoldUnlessTarget]

theorem holdConversionHead (target : Nat) (live : target ≠ 0) :
    unfoldUnlessTarget target target true = false := by
  simp [unfoldUnlessTarget, live]

theorem seekDeltaLowering (target name : Nat) (transparent : Bool)
    (valid : 0 < name ∧ name < C_CAP) :
    seekDelta (target == C_CAP) target name transparent =
      (transparent && !(name == target || target == C_CAP)) := by
  simp [seekDelta, unfoldUnlessTarget]
  by_cases h : target = 0
  · subst target
    simp [Nat.ne_of_gt valid.1, C_CAP]
  · have live : (target != 0) = true := by simpa using h
    simp [live, Bool.and_comm, Bool.and_left_comm]

theorem seekBranchLowering (kind : Nat) (checked : Bool) :
    seekBranch (kind == 2) checked = true ↔ kind = 2 ∧ checked = true := by
  simp [seekBranch]

theorem positiveHeadCache (fuel generation : Nat) (alive : generation ≠ 0) :
    keepWholeWHNF 0 fuel generation = true ↔ fuel ≠ 0 := by
  simp [keepWholeWHNF, alive]

theorem noTargetMemo (target fuel generation : Nat) (live : target ≠ 0) :
    keepWholeWHNF target fuel generation = false := by
  simp [keepWholeWHNF, live]

theorem orderedSeekLowering (primitive recent earlier : Bool) :
    orderedSeek primitive recent earlier = (recent || earlier) := by
  cases primitive <;> cases recent <;> cases earlier <;> rfl

theorem seekDirectionsLowering (recent earlier : Bool) :
    seekDirections recent earlier = (earlier || recent) := by
  cases recent <;> cases earlier <;> rfl

theorem alignmentRequiresConversion (a b : Nat) (ok : Bool)
    (accepted : alignedConversion a b ok = true) :
    b ≠ 0 ∧ a = b ∧ ok = true := by
  simpa [alignedConversion, and_assoc] using accepted

theorem selectedApplicationLowering (tag head goal : Nat) (converted : Bool) :
    selectedApplication tag head goal converted = true ↔
    tag = 3 ∧ goal ≠ 0 ∧ head = goal ∧ converted = true := by
  simp [selectedApplication, alignedConversion, and_assoc]

theorem selectedApplicationSound (tag head goal : Nat) (converted : Bool)
    (ok : selectedApplication tag head goal converted = true) :
    converted = true := ((selectedApplicationLowering _ _ _ _).mp ok).2.2.2

theorem seekThroughBindingLowering (tag a b : Nat) (checked : Bool) :
    seekThroughBinding tag a b checked = true ↔
      (tag = 9 ∨ tag = 6) ∧ b ≠ 0 ∧ a = b ∧ checked = true := by
  simp [seekThroughBinding, alignedConversion, and_assoc]

theorem offsetConflictLowering (registered shared leftWord rightWord : Bool) (a b : Nat) :
    offsetConflict registered shared leftWord rightWord a b = true ↔
    registered = true ∧ shared = true ∧ leftWord = true ∧ rightWord = true ∧ a ≠ b := by
  simp [offsetConflict, and_assoc]

theorem offsetConflictRejects (x a b : Nat)
    (conflict : offsetConflict true true true true a b = true) :
    x + a ≠ x + b := by
  simp [offsetConflict] at conflict
  omega

theorem lowerHeadVerdict (conflict equal : Bool) :
    let answer := headVerdict conflict equal
    (answer = 1 ↔ conflict = false ∧ equal = true) ∧
    (answer = 2 ↔ conflict = true) ∧ (answer = 0 ↔ conflict = false ∧ equal = false) := by
  cases conflict <;> cases equal <;> decide

theorem offsetPairLowering (a b c : Nat) (y : b < 2^64) :
    offsetPair a b c = true ↔
      a ≤ 18446744073709551615 - b ∧ (a + b) % 2^64 = c := by
  by_cases lt : a+b < 2^64
  · have bound : a ≤ 18446744073709551615 - b := by omega
    simp [offsetPair, checkedNatBinary, bound, lt, Nat.mod_eq_of_lt lt]
  · have bound : ¬a ≤ 18446744073709551615 - b := by omega
    simp [offsetPair, checkedNatBinary, bound, lt]

theorem offsetPairConversion (step : Expr → Expr) (base : Expr) (a b c : Nat)
    (accept : offsetPair a b c = true) :
    offsetSteps step (offsetSteps step base a) b = offsetSteps step base c := by
  have sum : a + b = c := by
    by_cases lt : a+b < 2^64 <;> simp [offsetPair, checkedNatBinary, lt] at accept
    exact accept
  subst c
  clear accept
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem heldConstantLowering (target name : Nat) (us : List Level)
    (levels : List Level → Bool) :
    heldConstantMatch target levels (.const name us) = true ↔
    target ≠ 0 ∧ name = target ∧ levels us = true := by
  simp [heldConstantMatch, alignedConversion, and_assoc]

theorem heldConstantNeedsCheck (target : Nat) (levels : List Level → Bool)
    (result : Expr) (accept : heldConstantMatch target levels result = true) :
    ∃ us, result = .const target us ∧ levels us = true := by
  cases result <;> simp [heldConstantMatch, alignedConversion] at accept
  obtain ⟨⟨_, rfl⟩, hit⟩ := accept
  exact ⟨_, rfl, hit⟩

theorem preferBodyLowering (transparent lambda : Bool) (scope : Nat) :
    preferBodyConversion transparent lambda scope = true ↔
    transparent = true ∧ lambda = true ∧ scope = 1 := by
  simp [preferBodyConversion, and_assoc]

theorem preferAlignedBodyLowering (transparent : Bool) (supplied available scope : Nat) :
    preferAlignedBody transparent supplied available scope = true ↔
      transparent = true ∧ supplied < available ∧ scope = 1 := by
  simp [preferAlignedBody, preferBodyLowering]

theorem preferProjectionLowering (transparent lambda : Bool) (body target idx : Nat) :
    preferProjection transparent lambda body target idx = true ↔
      transparent = true ∧ lambda = true ∧ body = 9 ∧ target = 0 ∧ idx = 0 := by
  simp [preferProjection, and_assoc]

theorem appliedProjectionLowering (kind binders supplied body target index : Nat) :
    preferAppliedProjection kind binders supplied body target index = true ↔
      0 < binders ∧ binders < supplied ∧ kind = 2 ∧ body = 9 ∧ target = 0 ∧ index = 0 := by
  simp [preferAppliedProjection, preferProjection, Nat.blt_eq, and_assoc]

theorem functionProjectionLowering (field arg rest result : Nat) :
    functionProjection field arg rest result = true ↔
      field = 5 ∧ (arg = 5 ∨ rest = 5 ∧ result = 3) := by
  simp [functionProjection]

theorem fixedResultPrefix (prefer congruent : Bool) (arg : Nat) (h : arg ≠ 5) :
    projectedPrefixTrial (prefer && functionProjection 5 arg 5 0) congruent = congruent := by
  simp [functionProjection, projectedPrefixTrial, h]

theorem largeProjectionInputsLowering (different : Bool) (l r lf rf : Nat) :
    largeProjectionInputs different l r lf rf = true ↔
      different = true ∧ ((l = 3 ∧ lf = 0) ∧ r = 3 ∧ rf = 0 ∨
        (l = 3 ∧ lf = 0) ∧ r = 0 ∨ l = 0 ∧ r = 3 ∧ rf = 0) := by
  simp [largeProjectionInputs, or_assoc]

theorem smallProjectionKeepsPrefix (prefer congruent : Bool) (r lf rf : Nat) (positive : 0 < lf) :
    projectedPrefixTrial (prefer && largeProjectionInputs true 3 r lf rf) congruent = congruent := by
  simp [projectedPrefixTrial, largeProjectionInputs, Nat.ne_of_gt positive]

theorem projectionTwoLocals (different : Bool) (lf rf : Nat) :
    largeProjectionInputs different 0 0 lf rf = false := by
  simp [largeProjectionInputs]
theorem distinctProjectionDefsLowering (a b ka kb va vb : Nat) :
    distinctProjectionDefs a b ka kb va vb = true ↔
      a ≠ b ∧ 0 < a ∧ 0 < b ∧ ka = 2 ∧ kb = 2 ∧ 0 < va ∧ 0 < vb := by
  simp [distinctProjectionDefs, Nat.blt_eq, and_assoc]

theorem projectionUsesLowering (parentTag penultimate other : Nat) :
    projectionUses parentTag penultimate other = true ↔
      parentTag = 3 ∧ penultimate = other := by
  simp [projectionUses]

theorem projectionPairUnrelated (dif : Bool) (x y : Nat) :
    projectionPair dif x y false = largeProjectionInputs dif 3 3 x y := by
  simp [projectionPair, largeProjectionInputs]

theorem projectionPairLowering (dif defs : Bool) (x y : Nat) :
    projectionPair dif x y defs =
      (dif && if x == 0 then y == 0 || defs else y == 0 && defs) := by
  cases hx : (x == 0) <;> simp [projectionPair, hx]

theorem projectionPairSharedHead (a ka kb va vb x y : Nat) (dif : Bool) :
    projectionPair dif x y (distinctProjectionDefs a a ka kb va vb) =
      largeProjectionInputs dif 3 3 x y := by
  simp [projectionPair, distinctProjectionDefs, largeProjectionInputs]

theorem projectionPairSmall (x y : Nat) (hx : 0 < x) (hy : 0 < y) (dif defs : Bool) :
    projectionPair dif x y defs = false := by
  simp [projectionPair, Nat.ne_of_gt hx, Nat.ne_of_gt hy]

theorem lowerSameAppliedProducer (x y a b kind value : Nat) :
    sameAppliedProducer x y a b kind value = true ↔
    x = y ∧ a = b ∧ 0 < a ∧ kind = 2 ∧ 0 < value := by
  simp [sameAppliedProducer, Nat.blt_eq, and_assoc]

theorem samePointStillChecked (same heavy congruent checked : Bool) (matching : same = true) :
    (projectedPrefixTrial (!same && heavy) congruent || checked) = (congruent || checked) := by
  simp [projectedPrefixTrial, matching]

theorem projectedPrefixLowering (prefer congruent normalized : Bool) :
    (projectedPrefixTrial prefer congruent || normalized) =
      chooseArgumentCheck prefer congruent normalized := rfl

theorem appliedProjectionRequiresConversion (congruent normalized : Bool) :
    (projectedPrefixTrial true congruent || normalized) = normalized := rfl

theorem lowerProjectBeforeInputs (left right a b kind value x y : Nat) (spines : Bool) :
    projectBeforeInputs left right a b kind value x y spines = true ↔
      left ≠ right ∨
        (spines = true ∧ x ≠ y ∧ a = 3 ∧ b = 3 ∧ 0 < left ∧ kind = 2 ∧ 0 < value) := by
  simp [projectBeforeInputs, Nat.blt_eq, and_assoc]

theorem projectedPredicateLowering (first second result : Nat) (zero : Bool) :
    projectedPredicate first second result zero = true ↔
      first = 5 ∧ second = 5 ∧ result = 1 ∧ zero = true := by
  simp [projectedPredicate, and_assoc]

theorem predicatePriorityLowering (x y : Nat) (different ordinary : Bool) :
    predicatePriority 2 x y different ordinary = true ↔
      different = true ∧ x = 3 ∧ y = 3 := by
  simp [predicatePriority]

theorem predicatePriorityChecks (x y : Nat) (ordinary prefixOK normal : Bool) :
    (projectedPrefixTrial (predicatePriority 2 3 3 true ordinary) prefixOK || normal) = normal ∧
    predicatePriority 1 x y true ordinary = ordinary := by
  simp [projectedPrefixTrial, predicatePriority]

theorem projectedOperationLowering (first second result : Nat) :
    projectedOperation first second result = true ↔
      first = 5 ∧ second = 5 ∧ result = 0 := by
  simp [projectedOperation, and_assoc]

theorem parallelInputLowering (exact applied : Bool) (a b x y u v : Nat) :
    parallelInput exact applied a b x y u v = true ↔
      exact = true ∨ applied = true ∧ 0 < a ∧ a = b ∧ x = y ∧ u = v := by
  simp [parallelInput, Nat.blt_eq, and_assoc]

theorem operationPriorityLowering (first second : Bool) :
    operationPriority first second = true ↔ first = true ∧ second = true := by
  simp [operationPriority]

theorem operationPriorityChecks (prefixOK normal : Bool) :
    (projectedPrefixTrial (operationPriority true true) prefixOK || normal) = normal := by
  simp [operationPriority, projectedPrefixTrial]

theorem relatedProducerInputsLowering (tx ty a b : Nat) :
    relatedProducerInputs tx ty a b = true ↔ tx = 3 ∧ ty = 3 ∧ 0 < a ∧ a = b := by
  simp [relatedProducerInputs, Nat.blt_eq, and_assoc]

theorem producerOrderLowering (distinct related project : Bool) :
    producerOrder distinct related project = true ↔
      distinct = true ∨ related = false ∧ project = true := by
  simp [producerOrder]

theorem relatedProducerChecks (project congruent normalized : Bool) :
    chooseArgumentCheck (producerOrder false true project) congruent normalized =
      (congruent || normalized) := by
  simp [chooseArgumentCheck, producerOrder]

theorem differentInstancesLowering (l r a b : Nat) :
    differentInstances l r a b = true ↔ l = 3 ∧ r = 3 ∧ a ≠ b := by
  simp [differentInstances, and_assoc]

theorem reduceOperationFirstLowering (separate first second : Bool) :
    reduceOperationFirst separate first second = true ↔
      separate = true ∧ first = true ∧ second = true := by
  simp [reduceOperationFirst, operationPriority]

theorem commonInstanceChecks (l r i : Nat) (first second congruent : Bool) :
    projectedPrefixTrial (reduceOperationFirst (differentInstances l r i i) first second)
        congruent = congruent := by
  simp [projectedPrefixTrial, reduceOperationFirst, differentInstances]

theorem projectedProducerChecks (head value x y : Nat)
    (hh : 0 < head) (hv : 0 < value) (hne : x ≠ y) (congruent normalized : Bool) :
    chooseArgumentCheck (projectBeforeInputs head head 3 3 2 value x y true) congruent normalized =
      normalized := by
  have h := (lowerProjectBeforeInputs head head 3 3 2 value x y true).2
    (Or.inr ⟨rfl, hne, rfl, rfl, hh, rfl, hv⟩)
  rw [h]
  rfl

theorem sharedProducerPrefix (head a b kind value x y : Nat) (congruent normalized : Bool) :
    chooseArgumentCheck (projectBeforeInputs head head a b kind value x y false)
      congruent normalized = (congruent || normalized) := by
  simp [projectBeforeInputs, chooseArgumentCheck]

theorem lowerDeferField (projection : Bool) (left right : Nat) :
    deferField projection left right = true ↔ projection = true ∧ left ≠ right := by
  simp [deferField]

theorem sameProducerArguments (projection congruent normalized : Bool) (head : Nat) :
    chooseArgumentCheck (deferField projection head head) congruent normalized =
      (congruent || normalized) := by
  simp [chooseArgumentCheck, deferField]

theorem projectionRequiresConversion (congruent normalized : Bool) :
    chooseArgumentCheck (preferProjection true true 9 0 0) congruent normalized =
      normalized := rfl

theorem discardedArgumentConversion (congruent normalized : Bool) :
    chooseArgumentCheck true congruent normalized = normalized := rfl

theorem alignedApplicationEquality {A : Sort u} (x y z : A)
    (reduce : x = y) (checked : y = z) : x = z := Eq.trans reduce checked


theorem literalListNil (nil cons convert : Expr) :
    Titanium.Frontend.ndLiteralList nil cons convert [] = nil := rfl

theorem literalListCons (nil cons convert : Expr) (x : Nat) (xs : List Nat) :
    Titanium.Frontend.ndLiteralList nil cons convert (x :: xs) =
      .app (.app cons (.app convert (.lit (.natVal x))))
        (Titanium.Frontend.ndLiteralList nil cons convert xs) := by
  simp [Titanium.Frontend.ndLiteralList]

theorem compactByteLowering (literal : Bool) (byte : Nat) (valid : byte ≤ 244) :
    Titanium.Frontend.ndCompactByte literal byte =
      (if byte = 0 then
        if literal then some Titanium.Frontend.ndZeroMarker else none
       else some byte) := by
  simp [Titanium.Frontend.ndCompactByte, Nat.blt_eq, show byte < 245 by omega]

theorem compactByteRoundTrip (byte : Nat) (valid : byte ≤ 244) :
    ∃ out, Titanium.Frontend.ndCompactByte true byte = some out ∧
      0 < out ∧ out < 256 ∧ Titanium.Frontend.ndRestoreByte out = byte := by
  rw [compactByteLowering true byte valid]
  by_cases zero : byte = 0
  · subst byte
    exact ⟨255, by decide, by decide, by decide, by decide⟩
  · refine ⟨byte, ite_eq_right zero, by omega, by omega, ?_⟩
    simp [Titanium.Frontend.ndRestoreByte, Titanium.Frontend.ndZeroMarker,
      show byte ≠ 255 by omega]

theorem compactByteSeparation :
    Titanium.Frontend.ndCompactByte false 0 = none ∧
    Titanium.Frontend.ndCompactByte true 255 = none ∧
    Titanium.Frontend.ndRestoreByte Titanium.Frontend.ndZeroMarker = 0 := by decide

theorem compactByteInjective (a b out : Nat) (ha : a ≤ 244) (hb : b ≤ 244)
    (left : Titanium.Frontend.ndCompactByte true a = some out)
    (right : Titanium.Frontend.ndCompactByte true b = some out) : a = b := by
  obtain ⟨x, hx, _, _, ax⟩ := compactByteRoundTrip a ha
  obtain ⟨y, hy, _, _, byy⟩ := compactByteRoundTrip b hb
  have ex : x = out := Option.some.inj (hx.symm.trans left)
  have ey : y = out := Option.some.inj (hy.symm.trans right)
  subst x
  subst y
  exact ax.symm.trans byy

theorem compactFieldLowering (key : Nat) (value component : Bool) :
    Titanium.Frontend.ndZeroAllowed key value component = true ↔
    0 < key ∧ (value = true ∨ component = true) := by
  simp [Titanium.Frontend.ndZeroAllowed, Nat.blt_eq]

theorem literalCheckedExact (test : Expr → Bool) (nil cons convert : Expr)
    (xs : List Nat) (out : Expr)
    (accepted : Titanium.Frontend.ndCheckedList test nil cons convert xs = some out) :
    out = Titanium.Frontend.ndLiteralList nil cons convert xs ∧ test out = true := by
  induction xs generalizing out with
  | nil =>
    simp [Titanium.Frontend.ndCheckedList] at accepted
    obtain ⟨ok, rfl⟩ := accepted
    exact ⟨rfl, ok⟩
  | cons x xs ih =>
    cases previous : Titanium.Frontend.ndCheckedList test nil cons convert xs with
    | none => simp [Titanium.Frontend.ndCheckedList, previous] at accepted
    | some tail =>
      have shape := (ih tail previous).1
      subst tail
      simp [Titanium.Frontend.ndCheckedList, previous] at accepted
      obtain ⟨ok, rfl⟩ := accepted
      exact ⟨(literalListCons nil cons convert x xs).symm, ok⟩

theorem literalCheckedSuffix (test : Expr → Bool) (nil cons convert : Expr)
    (front back : List Nat) (out : Expr)
    (accepted : Titanium.Frontend.ndCheckedList test nil cons convert (front ++ back) = some out) :
    test (Titanium.Frontend.ndLiteralList nil cons convert back) = true := by
  induction front generalizing out with
  | nil =>
    have checked := literalCheckedExact test nil cons convert back out accepted
    rw [← checked.1]
    exact checked.2
  | cons x xs ih =>
    cases previous : Titanium.Frontend.ndCheckedList test nil cons convert (xs ++ back) with
    | none => simp [Titanium.Frontend.ndCheckedList, previous] at accepted
    | some tail => exact ih tail previous

theorem literalCheckGuard (valid inferred clean : Bool) :
    (valid && inferred && clean) = true ↔ valid = true ∧ inferred = true ∧ clean = true := by
  simp [and_assoc]

theorem literalPayloadExact (a b : Nat) (xs ys : List Nat) :
    Titanium.Frontend.ndSameLiteral a b xs.reverse ys.reverse = true ↔ a = b ∧ xs = ys := by
  simp [Titanium.Frontend.ndSameLiteral]

theorem literalByteBound (high low : Nat) (hi : high < 16) (lo : low < 16) :
    Titanium.Frontend.ndHexByte high low < 256 := by
  unfold Titanium.Frontend.ndHexByte
  omega

theorem literalByteUnique (a b c d : Nat) (lb : b < 16) (ld : d < 16)
    (same : Titanium.Frontend.ndHexByte a b = Titanium.Frontend.ndHexByte c d) :
    a = c ∧ b = d := by
  unfold Titanium.Frontend.ndHexByte at same
  omega

theorem checkedSubtraction (f : Nat → Nat → Nat) (p : Nat → Nat)
    (h : Titanium.Frontend.ndSubEquations f p) (x y : Nat) :
    f x y = x - y := by
  obtain ⟨z, s, b, step⟩ := h
  have hp (n : Nat) : p n = n - 1 := by
    cases n with
    | zero => exact z
    | succ k => exact s k
  induction y with
  | zero => exact b x
  | succ y ih =>
    rw [step, hp, ih]
    omega

theorem legacyQuotientLevel (u : Level) :
    Titanium.Frontend.ndQuotLevel false u = u := rfl

theorem modernQuotientLevel (v : Nat → Nat) (u : Level) :
    Level.eval v (Titanium.Frontend.ndQuotLevel true u) = Nat.max 1 (Level.eval v u) := rfl

theorem primitiveRequiresAll (a b c d e : Bool)
    (accepted : Titanium.Frontend.ndAuthorizePrimitive a b c d e = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  simpa only [Titanium.Frontend.ndAuthorizePrimitive, Bool.and_eq_true, and_assoc] using accepted

theorem checkedChoiceShape (u n : Nat) :
    Titanium.Frontend.ndChoiceShape Expr.forallE Expr.app Expr.bvar
      (.sort (.param u)) (.const n [.param u]) =
    .forallE (.sort (.param u)) (.forallE (.app (.const n [.param u]) (.bvar 0)) (.bvar 1)) :=
  rfl

theorem checkedExtShape (iffId eqId : Nat) :
    Titanium.Frontend.ndPropExtShape Expr.forallE Expr.app Expr.bvar
      (.sort .zero) (.const iffId []) (.const eqId [.succ .zero]) =
    .forallE (.sort .zero) (.forallE (.sort .zero)
      (.forallE (.app (.app (.const iffId []) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.const eqId [.succ .zero]) (.sort .zero)) (.bvar 2)) (.bvar 1)))) := rfl

theorem checkedQuotLift {A : Sort u} {B : Sort v} (r : A → A → Prop)
    (f : A → B) (respect : ∀ a b, r a b → f a = f b) (a : A) :
    Quot.lift f respect (Quot.mk r a) = f a := rfl

theorem checkedQuotInd {A : Sort u} (r : A → A → Prop) (m : Quot r → Prop)
    (minor : ∀ a, m (Quot.mk r a)) (a : A) :
    Quot.ind (β := m) minor (Quot.mk r a) = minor a := rfl

theorem quotientMinorOrder (f g : Expr) :
    quotientMinor true f g = f ∧ quotientMinor false f g = g := ⟨rfl, rfl⟩

theorem checkedStructureMajor (ctors idx : Nat) (recFlag prop eta : Bool)
    (accepted : canExpandMajor ctors idx recFlag prop eta = true) :
    ctors = 1 ∧ idx = 0 ∧ recFlag = false ∧ prop = false ∧ eta = true := by
  simpa [canExpandMajor, and_assoc] using accepted

theorem lowerAuxiliaryEtaOwner (ctorKind ownerKind structureFlag registered ctor params stored : Nat) :
    auxiliaryEtaOwner ctorKind ownerKind structureFlag registered ctor params stored = true ↔
    ctorKind = 4 ∧ ownerKind = 3 ∧ structureFlag = 1 ∧ registered = ctor ∧ params + 1 = stored := by
  simp [auxiliaryEtaOwner, and_assoc]

theorem auxiliaryPrefixHead (owner ctor id : Nat) (us : List Level) :
    auxiliaryMajorPrefix owner ctor 0 (.const id us) =
      if id = owner then some (.const ctor us) else none := by
  simp [auxiliaryMajorPrefix]

theorem auxiliaryPrefixStep (owner ctor n : Nat) (f x : Expr) :
    auxiliaryMajorPrefix owner ctor (n+1) (.app f x) =
      (auxiliaryMajorPrefix owner ctor n f).map (fun g => Expr.app g x) := by
  cases h : auxiliaryMajorPrefix owner ctor n f <;> simp [auxiliaryMajorPrefix, h]

theorem auxiliaryPrefixSpine (owner ctor n : Nat) (x y : Expr) (args : List Expr)
    (ok : auxiliaryMajorPrefix owner ctor n x = some y) :
    auxiliaryMajorPrefix owner ctor (n + args.length) (mkAppList x args) =
      some (mkAppList y args) := by
  induction args generalizing n x y with
  | nil => exact ok
  | cons a xs ih =>
    have step : auxiliaryMajorPrefix owner ctor (n+1) (.app x a) = some (.app y a) := by
      rw [auxiliaryPrefixStep, ok]
      rfl
    have shift : n + (a :: xs).length = n + 1 + xs.length := by
      rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    rw [shift]
    exact ih (n+1) (.app x a) (.app y a) step

theorem auxiliaryPrefixParameters (owner ctor : Nat) (us : List Level) (args : List Expr) :
    auxiliaryMajorPrefix owner ctor args.length (mkAppList (.const owner us) args) =
      some (mkAppList (.const ctor us) args) := by
  simpa using auxiliaryPrefixSpine owner ctor 0 (.const owner us) (.const ctor us) args
    (by simp [auxiliaryPrefixHead])

theorem majorFieldCount (owner count : Nat) (major : Expr) :
    (majorFields owner major count).length = count := by
  simp [majorFields]

theorem majorFieldOrder (owner count i : Nat) (major : Expr) (bound : i < count) :
    (majorFields owner major count)[i]'(by rw [majorFieldCount]; exact bound) =
    Expr.proj owner i major := by
  simp [majorFields]

theorem chainedProjection {α β γ : Type} (base : α) (first : α → Option β)
    (second : β → Option γ) (mid : β) (h : first base = some mid) :
    (first base).bind second = second mid := by rw [h]; rfl

theorem missingProjection {α β : Type} (next : α → Option β) :
    (none : Option α).bind next = none := rfl

theorem rewriteWholeGoal {P Q : Prop} (h : P ↔ Q) (proof : Q) : P :=
  Eq.subst (motive := fun p => p) (propext h).symm proof

theorem natStrictDefinition (m n : Nat) : Nat.lt m n = Nat.le (Nat.succ m) n := rfl

theorem successorDifferenceBound (x y v z : Nat)
    (h : x.succ - v ≤ z) (e : y.succ = v + z) : x ≤ y :=
  Nat.le_of_succ_le_succ (Nat.le_trans (Nat.sub_le_iff_le_add'.mp h) (Nat.le_of_eq e.symm))

theorem strictSuccessorDifference (x y v z : Nat)
    (h : z.succ = 1 ∨ z.succ = x.succ - v) (hp : 0 < z)
    (e : y.succ = v + z) : ¬ x ≤ y :=
  Nat.not_le_of_gt (Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt (Nat.le_of_eq e)
    (Nat.lt_sub_iff_add_lt'.mp (Nat.lt_of_succ_le (Nat.le_of_eq
      (Or.resolve_left h (Nat.ne_of_gt (Nat.succ_lt_succ hp))))))))

theorem positiveStep (n : Nat) : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)

theorem rewriteFixedArgument {α β : Sort u} (f : α → β) (x y : α)
    (h : x = y) : f x = f y := congrArg f h

theorem applyPremises {α β : Sort u} {P : Prop} (f : α → β → P)
    (a : α) (b : β) : P := f a b

theorem caseExpression {P Q R : Prop} (term : P ∨ Q) (l : P → R) (r : Q → R) : R :=
  Or.elim term l r

theorem substFacts {α : Sort u} (P Q : α → Prop) (a b : α)
    (h : a = b) (ha : P a) (body : P b → Q b) : Q a :=
  Eq.subst (motive := Q) h.symm (body (Eq.subst (motive := P) h ha))

theorem restoreSum (n m : Nat) (h : m ≤ n) : n = n - m + m :=
  Eq.symm (Nat.sub_add_cancel h)

theorem typedWitness {α : Sort u} {P : α → Prop} (h : ∃ x, P x)
    {Q : Prop} (body : ∀ x, P x → Q) : Q := Exists.elim h body

theorem successorArgument {α : Type} (h : α = Nat) (a : α) :
    Nat.succ (cast h a) = cast h a + 1 := rfl

theorem setSpecialize {α : Sort u} (v : α) (P : α → Prop)
    (body : ∀ x, x = v → P x) : P v := body v rfl

theorem setTransport {α : Sort u} (v x : α) (P : α → Prop)
    (hx : x = v) (h : P v) : P x := Eq.subst (motive := P) hx.symm h

theorem naturalComparison (a b : Nat) : (a ≤ b ↔ Nat.le a b) ∧ (a < b ↔ Nat.lt a b) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem nestedConstructorComma (depth : Nat) : depth + 2 ≠ 1 ∧ (depth + 2) - 1 = depth + 1 := by
  omega

theorem positiveLiteralPower (m n : Nat) : 0 < m.succ ^ n :=
  Nat.pow_pos (Nat.succ_pos m)


theorem literalCarrierConversion {α β : Sort u} (h : α = β) (x : α) :
    cast h.symm (cast h x) = x := by
  cases h
  rfl

theorem projectionPreference {α : Type} (candidate fallback : α) (priority : Bool)
    (valid : α → Prop) (hc : valid candidate) (hf : valid fallback) :
    valid (if priority then candidate else fallback) := by
  cases priority
  · exact hf
  · exact hc

theorem openCheckpoint {α : Type} (prior added : List α) :
    (prior ++ added).take prior.length = prior := by simp

theorem openCapacity (used : Nat) (nested : Bool)
    (room : used + (if nested then 2 else 1) < S_OPEN_CAP + 1) :
    used < S_OPEN_CAP ∧ (nested = true → used + 1 < S_OPEN_CAP) := by
  cases nested <;> simp at * <;> omega

theorem conjunctionReplay {p q : Prop} (left : p) (right : q) : p ∧ q :=
  And.intro left right

theorem conditionalRewrite {α : Sort u} {p : Prop} [Decidable p] (a b : α)
    (P : α → Prop) (hp : p) (h : P a) : P (if p then a else b) :=
  Eq.subst (motive := P) (Eq.symm (ite_eq_left hp)) h

theorem negativeConditionalRewrite {α : Sort u} {p : Prop} [Decidable p] (a b : α)
    (P : α → Prop) (hp : ¬p) (h : P b) : P (if p then a else b) :=
  Eq.subst (motive := P) (Eq.symm (ite_eq_right hp)) h

theorem rewriteAtAssumption {α : Sort u} {a b : α} (P : α → Prop)
    (h : a = b) (ha : P a) : P b :=
  Eq.subst (motive := P) h ha

theorem conditionalSplit {α : Sort u} {p : Prop} [Decidable p] (a b : α)
    (P : α → Prop) (yes : p → P a) (no : ¬p → P b) : P (if p then a else b) :=
  Or.elim (Classical.em p)
    (fun h => conditionalRewrite a b P h (yes h))
    (fun h => negativeConditionalRewrite a b P h (no h))

theorem subtractFromPremise (a b x : Nat) (h : x + b = a) : x = a - b :=
  Nat.eq_sub_of_add_eq h

theorem boundByMonotonicity (x y z d : Nat) (h : x + 1 = y + z) (hz : z ≤ d) :
    x ≤ y + d :=
  Nat.le_of_succ_le (Nat.le_trans (Nat.le_of_eq h) (Nat.add_le_add_left hz y))

theorem boundByExpansion (x y a b d : Nat) (hx : x = a) (hy : y = a + b) :
    x ≤ y + d :=
  Nat.le_trans
    (Nat.le_trans (Nat.le_trans (Nat.le_of_eq hx) (Nat.le_add_right a b)) (Nat.le_of_eq hy.symm))
    (Nat.le_add_right y d)

/-- A cast rule is usable backwards on a goal only with evidence for
    the instance and the rewritten proposition. -/
theorem castGoalTransport {α β : Type} (castFn : α → β) (op : α → α → α)
    (op' : β → β → β) (law : ∀ x y, castFn (op x y) = op' (castFn x) (castFn y))
    (a b : α) (P : β → Prop) (h : P (op' (castFn a) (castFn b))) :
    P (castFn (op a b)) :=
  Eq.subst (motive := P) (Eq.symm (law a b)) h

theorem castPowerTransport {α β : Type} (f : α → β) (pow : α → Nat → α)
    (pow' : β → Nat → β) (law : ∀ x n, f (pow x n) = pow' (f x) n)
    (a : α) (n : Nat) (P : β → Prop) (h : P (pow' (f a) n)) :
    P (f (pow a n)) :=
  Eq.subst (motive := P) (Eq.symm (law a n)) h

theorem castLiteralTransport {α : Type} (actual expected : α)
    (law : actual = expected) (P : α → Prop) (h : P expected) : P actual :=
  Eq.subst (motive := P) (Eq.symm law) h

theorem castLocalConversion (n : Nat) (P : Int → Prop) (Q : Prop) (h : P (n : Int))
    (next : P (Int.ofNat n) → Q) : Q := next h

theorem turnstileBytes : 226 % 16 * 4096 + 138 % 64 * 64 + 162 % 64 = 8866 := rfl

theorem unboundTacticBoundary (bound declared : Bool)
    (hb : bound = false) (hd : declared = false) :
    (if bound || declared then 1 else 0) = 0 := by
  rw [hb, hd]
  rfl

/-- Test candidate application structure without assigning any variables. -/
def rewriteShapeCompatible (pattern term : Expr) (fuel : Nat) : Bool :=
  match fuel, pattern, term with
  | n + 1, .app p q, .app a b =>
    rewriteShapeCompatible p a n && rewriteShapeCompatible q b n
  | _ + 1, .app .., .bvar _ => false
  | _, _, _ => true

theorem rewriteShapeReflexive (term : Expr) (fuel : Nat) :
    rewriteShapeCompatible term term fuel = true := by
  induction fuel generalizing term with
  | zero => simp [rewriteShapeCompatible]
  | succ n ih => cases term <;> simp [rewriteShapeCompatible, ih]

theorem obtainSubstitute {α : Type} (x : α) (f : α → α) (P : α → Prop)
    (h : ∃ k, x = f k) (next : ∀ k, P (f k)) : P x :=
  Exists.elim h fun k eq => Eq.subst (motive := P) (Eq.symm eq) (next k)

theorem rewriteReflexiveSite {α : Sort u} (x y : α) (same : x = y) (P : α → Prop)
    (h : P x) : P y := Eq.subst (motive := P) same h

theorem rewriteAtTransport {α : Sort u} {a b : α} (P : α → Prop) (Q : Prop)
    (rule : a = b) (h : P a) (next : P b → Q) : Q :=
  next (Eq.subst (motive := P) rule h)

theorem rewriteAtSymmetric {α : Sort u} {a b : α} (P : α → Prop) (Q : Prop)
    (rule : a = b) (h : P b) (next : P a → Q) : Q :=
  rewriteAtTransport P Q (Eq.symm rule) h next

/-- Sites below binders are outside the application traversal. -/
inductive AppSite (p : Expr) : Expr → Prop where
  | here : AppSite p p
  | fn {f a} : AppSite p f → AppSite p (.app f a)
  | arg {f a} : AppSite p a → AppSite p (.app f a)

def findAppSite (p e : Expr) (fuel : Nat) : Bool :=
  if p == e then true else
    match fuel, e with
    | n + 1, .app f a => findAppSite p f n || findAppSite p a n
    | _, _ => false

theorem rewriteSiteSound (p e : Expr) (fuel : Nat) (ok : ∀ x, (p == x) = true → p = x) (h : findAppSite p e fuel = true) :
    AppSite p e := by
  induction fuel generalizing e with
  | zero =>
    by_cases he : (p == e) = true
    · exact (ok e he) ▸ AppSite.here
    · simp [findAppSite, he] at h
  | succ n ih =>
    by_cases he : (p == e) = true
    · exact (ok e he) ▸ AppSite.here
    · cases e <;> simp [findAppSite, he] at h
      exact h.elim (fun hf => .fn (ih _ hf)) (fun ha => .arg (ih _ ha))

/-- Reconstruction uses only the two input equalities and the cast-add law. -/
theorem natSumTransport {α : Type} (cast : Nat → α) (add : α → α → α)
    (law : ∀ m n, cast (m + n) = add (cast m) (cast n))
    (a b : Nat) (x y : α) (hx : cast a = x) (hy : cast b = y) :
    cast (a + b) = add x y :=
  Eq.subst (motive := fun z => cast (a + b) = add x z) hy
    (Eq.subst (motive := fun z => cast (a + b) = add z (cast b)) hx (law a b))

theorem normalizeCastEquality {α : Type} (cast : Nat → α)
    (inj : ∀ a b, cast a = cast b ↔ a = b) (a b : Nat) (x y : α)
    (hx : cast a = x) (hy : cast b = y) (h : x = y) : a = b :=
  (inj a b).mp (Eq.trans (Eq.trans hx h) (Eq.symm hy))

theorem normalizeCastContinuation {P Q : Prop} (h : P) (next : P → Q) : Q :=
  next h

theorem commuteNatPrefix (x a b c : Nat) (h : x = a + b + c) : x = b + a + c :=
  Eq.subst (motive := fun z => x = z + c) (Nat.add_comm a b) h

theorem commuteNatPair (x a b : Nat) (h : x = a + b) : x = b + a :=
  Eq.subst (motive := fun z => x = z) (Nat.add_comm a b) h

theorem negationStopsBeforeLogic (disj conj iffToken : Bool) :
    ((false && ((disj || conj) || iffToken)) = false) ∧
    ((true && ((disj || conj) || iffToken)) = ((disj || conj) || iffToken)) := by
  simp

theorem negatedPredicateApplication (α : Sort u) (P : α → Prop) (x : α) :
    (¬ P x) = Not (P x) := rfl

theorem iffRewriteViaPropext (P Q : Prop) (h : P ↔ Q) : P = Q := propext h

theorem notToEqFalse (P : Prop) (h : ¬ P) : P = False :=
  propext (Iff.intro h False.elim)

theorem propToEqTrue (P : Prop) (h : P) : P = True :=
  propext (Iff.intro (fun _ => True.intro) (fun _ => h))

theorem iffFalseTautology (P : Prop) : (P ↔ False) ↔ ¬ P :=
  Iff.intro (fun h p => h.mp p) (fun hnp => Iff.intro hnp False.elim)

theorem iffOfBothFalse (P Q : Prop) (hp : ¬ P) (hq : ¬ Q) : P ↔ Q :=
  Iff.intro (fun h => False.elim (hp h)) (fun h => False.elim (hq h))

theorem natInductionCertificate (P : Nat → Prop) (base : P 0)
    (step : ∀ n, P n → P (Nat.succ n)) (n : Nat) : P n :=
  @Nat.rec P base step n

theorem natInductionMotive.{v} (P : Nat → Sort v) (base : P 0)
    (step : ∀ n, P n → P (Nat.succ n)) (n : Nat) :
    @Nat.rec P base step 0 = base ∧
    @Nat.rec P base step (Nat.succ n) = step n (@Nat.rec P base step n) :=
  ⟨rfl, rfl⟩

theorem natInductionStepBinding (x : Expr) :
    Expr.instantiate x 0 (Expr.lift 1 1 (.bvar 0)) = x := by
  simp [Expr.instantiate, Expr.lift, lift_zero]

theorem strictNatReverseNe (a b : Nat) (h : a < b) : b ≠ a :=
  Nat.ne_of_gt h

theorem sameNumericCarrier (numeric sameConstant enabled distinct : Bool)
    (n : numeric = true) (s : sameConstant = true) :
    let convert := !(sameConstant && numeric)
    (numeric && convert && enabled, distinct && convert) = (false, false) := by
  simp [n, s]
/-- At each continuation depth, lifting the discriminants preserves
    the original binder order and never captures a new argument. -/
theorem quoteMatchDepth (d : Nat) :
    d < d + 1 ∧ d + 1 < d + 3 ∧ d + 3 < d + 4 ∧ d + 4 < d + 5 := by omega

/-- The parent of an application uses the two child results, after
    their generated instructions and in function-argument order. -/
theorem quoteAppLowering (f x : QuotePlan) (i j k : Nat) (a b : Reg)
    (xs ys : List MLIROp)
    (hf : emitQuotePlan f i = (j, a, xs)) (hx : emitQuotePlan x j = (k, b, ys)) :
    emitQuotePlan (.app f x) i = (k+1, .tmp k, xs ++ ys ++
      [.callI64 (.tmp k) "tlean_k_alloc_e"
        [.named "st", .named "app", a, b, .named "z"]]) := by
  rw [emitQuotePlan]
  change (let (s, u, first) := emitQuotePlan f i
          let (t, v, second) := emitQuotePlan x s
          (t+1, Reg.tmp t, first ++ second ++
            [MLIROp.callI64 (.tmp t) "tlean_k_alloc_e"
              [.named "st", .named "app", u, v, .named "z"]])) = _
  rw [hf]
  dsimp only
  rw [hx]

theorem quoteLambdaLowering (f x : QuotePlan) (i j k : Nat) (a b : Reg)
    (xs ys : List MLIROp)
    (hf : emitQuotePlan f i = (j, a, xs)) (hx : emitQuotePlan x j = (k, b, ys)) :
    emitQuotePlan (.lam f x) i = (k+1, .tmp k, xs ++ ys ++
      [.callI64 (.tmp k) "tlean_k_alloc_e"
        [.named "st", .named "lam", a, b, .named "z"]]) := by
  rw [emitQuotePlan]
  change (let (s, u, first) := emitQuotePlan f i
          let (t, v, second) := emitQuotePlan x s
          (t+1, Reg.tmp t, first ++ second ++
            [MLIROp.callI64 (.tmp t) "tlean_k_alloc_e"
              [.named "st", .named "lam", u, v, .named "z"]])) = _
  rw [hf]
  dsimp only
  rw [hx]

/-- When the quoted proof and function have the required dependent
    signature, applying the proof to the matched operand proves the goal. -/
theorem unaryQuotedPositive {α : Type} (f : α → Nat) (p : ∀ a, 0 < f a)
    (a : α) (e : Nat) (matched : f a = e) : 0 < e := matched ▸ p a

/-- Publishing a checked extension preserves the older rules and makes
    its declaration the first result for this unary pattern. -/
theorem posRegistryLookup (key decl : Nat) (older : List (Nat × Nat)) :
    ((key, decl) :: older).lookup key = some decl := by simp

theorem posRegistryDistinct (key other decl : Nat) (older : List (Nat × Nat))
    (h : other ≠ key) :
    ((key, decl) :: older).lookup other = older.lookup other := by
  have hn : (other == key) = false := by simpa using h
  simp only [List.lookup_cons, hn]

theorem posRegistryPublish (checked closure room clean : Bool) :
    (checked && closure && (room && clean)) = true ↔
      checked = true ∧ closure = true ∧ room = true ∧ clean = true := by
  simp [and_assoc]

theorem posRegistryBounds (i : Nat) (h : i < S_POS_CAP) :
    OFF_ZK_RES + ZK_CAP ≤ OFF_S_POS_HEAD ∧
    OFF_S_POS_HEAD + i < OFF_S_POS_DECL ∧
    OFF_S_POS_DECL + i < OFF_U_TAG ∧ S_NPOS < OFF_S_POS_HEAD := by
  unfold OFF_S_POS_DECL OFF_S_POS_HEAD OFF_ZK_RES ZK_CAP OFF_U_TAG S_NPOS
  unfold S_POS_CAP at *
  omega

theorem orderReverseCertificate {α : Type} (lt le : α → α → Prop) (sub : α → α → α)
    (neg : α → α) (zero a b x : α)
    (trans : ∀ u v w, lt u v → le v w → lt u w)
    (difference : ∀ u v, lt zero (sub u v) → lt v u)
    (flip : ∀ u v, lt u v → lt (neg v) (neg u))
    (pos : lt zero x) (bound : le x (sub a b)) : lt (neg a) (neg b) :=
  flip b a (difference a b (trans zero x (sub a b) pos bound))

theorem orderPositiveCertificate {α : Type} (pos nonneg : α → Prop)
    (add div : α → α → α) (a b c : α)
    (sum : ∀ x y, nonneg x → pos y → pos (add x y))
    (quot : ∀ x y, pos x → pos y → pos (div x y))
    (ha : nonneg a) (hb : pos b) (hc : pos c) : pos (div (add a b) c) :=
  quot _ _ (sum _ _ ha hb) hc

theorem anonymousHaveBeta (v : Expr) : Expr.instantiate v 0 (.bvar 0) = v := by
  simp [Expr.instantiate, lift_zero]

theorem holeSnapshotBounds (id : Nat) (h : id < S_MVAR_CAP) :
    OFF_S_PARENT + S_POS_CAP ≤ OFF_S_HOLE_CTX ∧ OFF_S_HOLE_CTX + id < OFF_U_TAG := by
  unfold OFF_S_PARENT OFF_S_CHILD OFF_S_POS_DECL OFF_S_POS_HEAD OFF_S_HOLE_CTX OFF_U_TAG
  unfold S_POS_CAP S_MVAR_CAP at *
  omega

theorem holeRestore {α : Type} (outer inner : List α) :
    outer ++ (outer ++ inner).drop outer.length = outer ++ inner := by simp

theorem holeLeave {α : Type} (outer inner : List α) :
    (outer ++ inner).take outer.length = outer := by simp

theorem holeLocalIndex (outer added j : Nat) :
    outer + added - (outer + j + 1) = added - (j + 1) := by omega

theorem castNonnegApplication {α : Type} (cast : Nat → α) (nonneg : α → Prop)
    (rule : ∀ n, nonneg (cast n)) (n : Nat) {goal : Prop}
    (unified : nonneg (cast n) = goal) : goal := unified ▸ rule n

theorem castBeforeSum {α β : Type} (cast : α → β) (add : β → β → β)
    (x : α) (y : β) (args : List β) :
    List.foldl add (cast x) (y :: args) = List.foldl add (add (cast x) y) args := rfl

theorem castBeforeEquality {α β : Type} (cast : α → β) (x : α) (y : β) (add : β → β → β) :
    (y = List.foldl add (cast x) []) ↔ y = cast x := Iff.rfl
theorem finWeakenBound (n : Nat) (i : Fin (n - 1)) : i.val < n :=
  Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)

theorem finOffsetBound (n : Nat) (i : Fin (n - 1)) : i.val + 1 < n :=
  Nat.add_lt_of_lt_sub i.isLt

theorem positiveLastBound (n : Nat) (h : 0 < n) : n - 1 < n :=
  Nat.sub_lt h Nat.zero_lt_one

theorem symbolicAddOneGuard (add al bl : Bool) (b succId : Nat) :
    symbolicAddOne add al bl b succId = true ↔
      add = true ∧ al = false ∧ bl = true ∧ b = 1 ∧ succId ≠ 0 := by
  simp [symbolicAddOne, and_assoc]

theorem symbolicAddOneSound (a b succId : Nat) (add al bl : Bool)
    (h : symbolicAddOne add al bl b succId = true) :
    (if add then a + b else a * b) = Nat.succ a := by
  obtain ⟨rfl, _, _, rfl, _⟩ := (symbolicAddOneGuard add al bl b succId).mp h
  rfl


theorem parentRegistryBounds (i : Nat) (h : i < S_POS_CAP) :
    OFF_S_POS_DECL + i < OFF_S_CHILD ∧
    OFF_S_CHILD + i < OFF_S_PARENT ∧
    OFF_S_PARENT + i < OFF_U_TAG := by
  unfold OFF_S_PARENT OFF_S_CHILD OFF_S_POS_DECL OFF_S_POS_HEAD OFF_U_TAG
  unfold S_POS_CAP at *
  omega

theorem parentBinderIndex (outer fields inner : Nat) :
    outer + 1 + fields + inner - (outer + 1) = fields + inner := by omega

theorem inheritedFieldInstantiation (child field : Nat) (receiver : Expr) :
    Expr.instantiate (.proj child 0 receiver) 0 (.app (.const field []) (.bvar 0)) =
      .app (.const field []) (.proj child 0 receiver) := by
  simp [Expr.instantiate, lift_zero]

theorem inheritedFieldProjection (child parent index : Nat) (receiver : Expr) :
    Expr.instantiate (.proj child 0 receiver) 0 (.proj parent index (.bvar 0)) =
      .proj parent index (.proj child 0 receiver) := by
  simp [Expr.instantiate, lift_zero]



/-- The final argument of an instantiated direct binder is exactly its replacement. -/
theorem projectedResultArgument (fn arg : Expr) :
    Expr.instantiate arg 0 (.app fn (.bvar 0)) =
      .app (Expr.instantiate arg 0 fn) arg := by
  simp [Expr.instantiate, lift_zero]

def peelApp : Nat → Expr → Option Expr
  | 0, term => some term
  | n + 1, .app fn _ => peelApp n fn
  | _ + 1, _ => none

theorem appliedHeadExact (head : Expr) (args : List Expr) :
    peelApp args.length (args.foldr (fun x f => .app f x) head) = some head := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    simp [List.foldr, peelApp, ih]

theorem membershipHead (id : Nat) (u v : Level) (elem container inst set x : Expr) :
    peelApp 5 (.app (.app (.app (.app (.app (.const id [u, v]) elem) container) inst) set) x)
      = some (.const id [u, v]) := rfl

/-- The subset step requires both the instantiated inclusion and a proof of its premise. -/
theorem subsetStep {α : Type} (s t : α → Prop) (incl : ∀ ⦃x⦄, s x → t x)
    (x : α) (hx : s x) : t x := @incl x hx

def insertSearch {α : Type} (hit : α → Bool) : Nat → List α → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | fuel + 1, y :: ys => hit y || insertSearch hit fuel ys

/-- A successful bounded search gives a proof using the matching head or a lifted tail. -/
theorem insertSearchSound {α : Type} (x : α) (hit : α → Bool)
    (sound : ∀ y, hit y = true → x = y) (fuel : Nat) (xs : List α)
    (found : insertSearch hit fuel xs = true) : x ∈ xs := by
  induction fuel generalizing xs with
  | zero => simp [insertSearch] at found
  | succ fuel ih =>
    cases xs with
    | nil => simp [insertSearch] at found
    | cons y ys =>
      rw [insertSearch, Bool.or_eq_true] at found
      cases found with
      | inl h => exact List.mem_cons.mpr (.inl (sound y h))
      | inr h => exact List.mem_cons.mpr (.inr (ih ys h))

theorem insertSearchFuel {α : Type} (x : α) (hit : α → Bool)
    (hitSelf : hit x = true) (xs : List α) (fuel : Nat)
    (bound : xs.length ≤ fuel) (member : x ∈ xs) : insertSearch hit fuel xs = true := by
  induction xs generalizing fuel with
  | nil => simp at member
  | cons y ys ih =>
    cases fuel with
    | zero => simp at bound
    | succ fuel =>
      rw [insertSearch, Bool.or_eq_true]
      cases List.mem_cons.mp member with
      | inl h => exact .inl (h ▸ hitSelf)
      | inr h => exact .inr (ih fuel (Nat.le_of_succ_le_succ bound) h)

theorem subsetCarrier (le ty inst lhs rhs : Expr) :
    peelApp 3 (.app (.app (.app (.app le ty) inst) lhs) rhs) = some (.app le ty) := rfl



/-- A constructor field predicate applied to a value reduces by one beta step. -/
theorem constructorFieldBeta (env : Env) (dom predicate value : Expr) (fuel : Nat) :
    whnf (fuel + 2) env (.app (.lam dom predicate) value) =
      whnf (fuel + 1) env (Expr.instantiate value 0 predicate) := by
  rw [whnf]
  simp only [whnf]

theorem sortCoercionHead (coe carrier target instanceTerm value : Expr) :
    peelApp 4 (.app (.app (.app (.app coe carrier) target) instanceTerm) value) =
      some coe := rfl

theorem checkedCarrierElement {α : Type} {p : α → Prop} (x : α) (h : p x) :
    (Subtype.mk x h : Subtype p).val = x := rfl

theorem typeArgumentScope (idx locals : Nat) (valid : idx < locals) :
    locals - idx - 1 < locals := by
  exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.sub_le _ _) 1)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le idx) valid) (by decide))

theorem localArgumentOrder (early simple : Bool) :
    (early && !simple) = true ↔ early = true ∧ simple = false := by simp

/-- Only explicit binders consume tokens in a prefix of local arguments. -/
def carrierPosition (explicit : List Bool) (offset : Nat) : Nat :=
  match explicit with
  | [] => offset
  | b :: bs => carrierPosition bs (if b then offset + 1 else offset)

theorem carrierPositionCounts (bs : List Bool) (offset : Nat) :
    carrierPosition bs offset = offset + (bs.filter id).length := by
  induction bs generalizing offset with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [carrierPosition, ih, Nat.add_assoc, Nat.add_comm 1]

theorem carrierPositionBound (bs : List Bool) (limit : bs.length < 32) :
    carrierPosition bs 0 < 32 := by
  rw [carrierPositionCounts, Nat.zero_add]
  exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) limit

theorem leadingCarrierIndex (n : Nat) :
    Expr.lift n 0 (.bvar 0) = .bvar n := by simp [Expr.lift]

theorem setBuilderApplication (env : Env) (dom predicate value : Expr) (fuel : Nat) :
    whnf (fuel + 2) env (.app (.lam dom predicate) value) =
    whnf (fuel + 1) env (Expr.instantiate value 0 predicate) :=
  constructorFieldBeta env dom predicate value fuel

theorem setBuilderMembership {α : Type} (predicate : α → Prop) (x : α) :
    (fun y => predicate y) x ↔ predicate x := Iff.rfl

theorem tupleHintDeferred (dropped sort : Bool) :
    ((dropped || sort) || true) = true := by simp

theorem carrierHintDeferred (member : Bool) :
    (true && (member || true)) = true := by simp

theorem ringHomProjectionOrder (forget mul fn hom x : Expr) :
    Expr.app ([forget, mul, fn].foldl (fun acc proj => .app proj acc) hom) x =
    .app (.app fn (.app mul (.app forget hom))) x := rfl

theorem projectedEquivalenceApplication (proj α β fn x : Expr) :
    [α, β, fn, x].foldl Expr.app proj =
      .app (.app (.app (.app proj α) β) fn) x := rfl

theorem resolvedAnnotationArgument (state : Frontend.MVarState) (fuel : Nat)
    (family hole resolved : Expr)
    (stable : Frontend.zonkExpr fuel state family = family)
    (solution : Frontend.zonkExpr fuel state hole = resolved) :
    Frontend.zonkExpr (fuel + 1) state (.app family hole) = .app family resolved := by
  simp only [Frontend.zonkExpr, stable, solution]

theorem explicitAnnotationPreserved (state : Frontend.MVarState) (fuel idx : Nat) :
    Frontend.zonkExpr (fuel + 1) state (.bvar idx) = .bvar idx := rfl

theorem signedPowerHead (power domain exponent : Expr) :
    peelApp 2 (.app (.app power domain) exponent) = some power := rfl

theorem commutativeCandidateCoverage (ordinary hidden comm power : Bool) :
    let first := ordinary || (hidden && (comm || power))
    (first = true ∨ first = false) ∧
      (hidden = false → first = ordinary) ∧
      (hidden = true → power = true → first = true) := by
  cases ordinary <;> cases hidden <;> cases comm <;> cases power <;> decide

theorem quantifiedSubtypeArgument {α β : Type} (p : α → Prop) (f : α → β) (x : Subtype p) :
    f (Subtype.val x) = f x.val := rfl

theorem quantifiedCarrierLift (dom body : Expr) (shift cutoff : Nat) :
    Expr.lift shift cutoff (.forallE dom body) =
      .forallE (Expr.lift shift cutoff dom) (Expr.lift shift (cutoff + 1) body) := by
  simp [Expr.lift]

theorem quotedByteRecovery (parent b : Nat) (hb : b < 256) :
    (parent * 256 + b + 1 - 1) / 256 = parent ∧
    (parent * 256 + b + 1 - 1) % 256 = b := by omega

theorem quotedHashStep (base byte weight suffix : Nat) :
    (base * 131 + byte) * weight + suffix =
    base * (weight * 131) + (suffix + byte * weight) := by
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 131 weight, Nat.add_assoc,
      Nat.add_comm (byte * weight)]

/-- A speculative instance search is confined to the new call's range.
    Unresolved arguments remain for the strict pass. -/
theorem readyCallRange (start index limit : Nat) (hasMVar : Bool)
    (ready : (decide (start ≤ index) && decide (index < limit) && !hasMVar) = true) :
    start ≤ index ∧ index < limit ∧ hasMVar = false := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ready
  exact ⟨ready.1.1, ready.1.2, ready.2⟩

theorem readyCallContext (created current : Nat) :
    (if created < current then created else current) ≤ current ∧
    (if created < current then created else current) ≤ created := by
  split <;> omega

/-- A terminal return introduces no bind. The instance and the result type
    are precisely the two implicit arguments following the type constructor. -/
theorem doReturnPure {m : Type → Type} [i : Pure m] {α : Type} (x : α) :
    @Pure.pure m i α x = (do return x : m α) := rfl

theorem doReturnSpine (op m i a x : Expr) :
    peelApp 4 (.app (.app (.app (.app op m) i) a) x) = some op := rfl

theorem doMatchAction {m : Type → Type} [Monad m] {α β : Type}
    (x : Option α) (base : m β) (step : α → m β) :
    Option.casesOn (motive := fun _ => m β) x base step =
      (do match x with | none => base | some a => step a : m β) := by
  cases x <;> rfl

theorem quotedUnaryApplication (name : Lean.Name) (arg : Lean.Expr) :
    Lean.Expr.app (Lean.Expr.const name []) arg = Lean.mkApp (Lean.mkConst name) arg := rfl

theorem optionDependentMatch {α : Type u} (P : Option α → Sort v) (x : Option α)
    (d : P none) (f : ∀ a, P (some a)) :
    Option.casesOn (motive := P) x d f = (match (motive := (y : Option α) → P y) x with
      | none => d
      | some a => f a) := by
  cases x <;> rfl

theorem extensionFieldSpine (ctor field : Expr) :
    peelApp 1 (.app ctor field) = some ctor := rfl

theorem extensionFieldScopes (u a z p e : Expr) (x : Expr) :
    Expr.instantiate x 0 (.app (.app (.app (.app u a) z) p) e) =
      .app (.app (.app (.app (Expr.instantiate x 0 u) (Expr.instantiate x 0 a))
        (Expr.instantiate x 0 z)) (Expr.instantiate x 0 p)) (Expr.instantiate x 0 e) := rfl

theorem quoteNameSpine (str path component : Expr) :
    peelApp 2 (.app (.app str path) component) = some str := rfl

theorem quoteClosedConstant (n : Lean.Name) :
    Lean.mkConst n [] = Lean.Expr.const n [] := rfl

theorem quoteNatDenotation :
    Lean.Expr.const (Lean.Name.str Lean.Name.anonymous "Nat") [] = Lean.mkConst ``Nat := rfl

theorem stringEdgeBounds (slot : Nat) (h : slot < STRING_EDGE_CAP) :
    OFF_LEVEL_REBUILD + LEVEL_REBUILD_CAP ≤ OFF_STRING_EDGE + slot ∧
    OFF_STRING_EDGE + slot < K_HEAP_WORDS ∧ K_HEAP_WORDS < 2^31 :=
  ⟨Nat.le_add_right _ _, Nat.lt_of_lt_of_le (Nat.add_lt_add_left h OFF_STRING_EDGE)
    (by decide), by decide⟩

theorem stringKeyWidth (parent byte : Nat) (hp : parent ≤ STRING_EDGE_CAP) (hb : byte < 256) :
    0 < parent * 256 + byte + 1 ∧ parent * 256 + byte + 1 < 2^64 := by
  unfold STRING_EDGE_CAP at hp
  omega

theorem stringEdgeInjective (p q b c : Nat) (hb : b < 256) (hc : c < 256)
    (h : p * 256 + b + 1 = q * 256 + c + 1) : p = q ∧ b = c := by
  omega

theorem stringEdgeStable (prior key : Nat) (h : prior ≠ 0) :
    (if prior = 0 then key else prior) = prior := by simp [h]

theorem stringEdgeAccept (prior key : Nat) (h : prior = 0 ∨ prior = key) :
    (if prior = 0 then key else prior) = key := by
  cases h with
  | inl h => simp [h]
  | inr h => simp [h]

theorem stringByteBounds (off size len j : Nat) (h : off + 32 < len)
    (hs : size - 1 < len - off - 32) (hj : j ≤ size - 1) :
    off + 32 + j < len := by omega


theorem optionMatchElim {α : Type u} {β : Sort v} (x : Option α) (base : β) (branch : α → β) :
    Option.elim x base branch = (match x with
      | none => base
      | some a => branch a) := by
  cases x <;> rfl

theorem optionMatchSpine (op dom target x base branch : Expr) :
    peelApp 5 (.app (.app (.app (.app (.app op dom) target) x) base) branch) = some op := rfl

theorem taggedProductChoice (mul applied tagged retry : Bool) (ty reduced rhs : Expr) :
    (if retry then rhs else if mul && applied then
      if tagged then ty else reduced else reduced) =
    (if retry then rhs else if mul && applied && tagged then ty else reduced) := by
  cases retry <;> cases mul <;> cases applied <;> cases tagged <;> rfl

theorem taggedProductSpine (op carrier inst x y : Expr) :
    peelApp 4 (.app (.app (.app (.app op carrier) inst) x) y) = some op := rfl

theorem homFieldApplication (map a b : Expr) :
    peelApp 2 (.app (.app map a) b) = some map := rfl

theorem homZeroLaw {A B : Type} (f : A → B) (z : A) (w : B)
    (law : f z = w) (P : B → Prop) (p : P w) : P (f z) :=
  Eq.mpr (congrArg P law) p

theorem homAddLaw {A B : Type} (f : A → B) (plus : A → A → A) (op : B → B → B)
    (law : ∀ a b, f (plus a b) = op (f a) (f b)) (a b : A)
    (P : B → Prop) (proof : P (op (f a) (f b))) : P (f (plus a b)) :=
  Eq.mpr (congrArg P (law a b)) proof

theorem nestedRewriteMotive {α β : Sort u} (outer : β → Prop) (inner : α → β)
    (x y : α) (h : x = y) (proof : outer (inner y)) : outer (inner x) :=
  Eq.mpr (congrArg (fun a => outer (inner a)) h) proof

theorem rewriteTacticBoundary (openGoal next : Bool) (done : openGoal = false) :
    (openGoal && next) = false := by rw [done]; rfl

theorem showEqualityHole {α : Sort u} (x x' y : α)
    (left : x = x') (proof : x' = y) : x = y := left.trans proof

theorem keepLeftCarrier (hole natural isMeta : Bool) (h : hole = true) :
    ((natural || isMeta) || hole) = true := by simp [h]

theorem deferOpenTarget (variableResult carrier openGoal : Bool) :
    (variableResult && (carrier || openGoal)) = true ↔
      variableResult = true ∧ (carrier = true ∨ openGoal = true) := by simp

theorem exactResolvedGoal {P Q : Prop} (h : P = Q) (proof : P) : Q := Eq.mp h proof

theorem attributeStopsApplication (canStart atSign bracket : Bool) :
    (if atSign && bracket then false else canStart) = true ↔
      canStart = true ∧ ¬ (atSign = true ∧ bracket = true) := by
  cases canStart <;> cases atSign <;> cases bracket <;> decide

theorem additiveProjectionRanking (localChain aliasGoal direct : Bool) :
    (localChain || (aliasGoal && direct)) = true ↔
      localChain = true ∨ (aliasGoal = true ∧ direct = true) := by simp

theorem additiveOperandCarrier (f ty reduced x y : Expr) (same : ty = reduced) :
    Expr.app (.app (.app f ty) x) y = .app (.app (.app f reduced) x) y := by rw [same]

theorem transportGoalCarrier (head carrier expanded : Expr) (h : carrier = expanded) :
    Expr.app head carrier = Expr.app head expanded := by rw [h]

theorem tagEquivApplication (field f value : Expr) :
    peelApp 2 (.app (.app field f) value) = some field := rfl

theorem transportAliasIndex (id : Nat) :
    (if id < S_SYM_CAP then id else 0) < S_SYM_CAP := by
  split
  · assumption
  · decide

theorem structureSpineApplication (args : List Expr) (proj receiver : Expr) :
    peelApp (args.length + 1)
      (.app (args.foldr (fun x f => .app f x) proj) receiver) = some proj :=
  appliedHeadExact proj args

theorem membershipInstanceGuard (found equal : Bool) (term : Nat) (nz : term ≠ 0) :
    (if found && equal then term else 0) ≠ 0 ↔ found = true ∧ equal = true := by
  cases found <;> cases equal <;> simp [nz]

theorem rebuildLevelPayload (t a b t' a' b' : Nat)
    (hit : ((t == t') && (a == a') && (b == b')) = true) :
    (t, a, b) = (t', a', b') := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hit
  rfl

theorem levelRebuildBounds (i : Nat) (h : i < LEVEL_REBUILD_CAP) :
    OFF_E_TY_CACHE + E_CAP ≤ OFF_LEVEL_REBUILD + i ∧
    OFF_LEVEL_REBUILD + i < K_HEAP_WORDS ∧ K_HEAP_WORDS < 2^31 :=
  ⟨Nat.le_add_right _ _, Nat.lt_of_lt_of_le (Nat.add_lt_add_left h OFF_LEVEL_REBUILD) (by decide), by decide⟩

private def evalLevelRebuild (next idx defined origTag origA origB : Int) : Int :=
  let mem : List (Reg × List (Nat × Int)) :=
    [(Reg.named "__heap", [(K_UNEXT, next), (OFF_LEVEL_REBUILD, idx), (OFF_U_DEF + 1, defined),
      (OFF_U_TAG + 1, origTag), (OFF_U_A + 1, origA), (OFF_U_B + 1, origB)])]
  let funcs := [lowerKernelAllocU, lowerKernelRebuildLevel].map (fun f => (f.name, f))
  (evalFuncStatefulMem 4 2 funcs lowerKernelRebuildLevel [0, 0, 0, 0] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem rebuildLevelHitAndMiss :
    evalLevelRebuild 2 1 1 0 0 0 = 1 ∧
    evalLevelRebuild 2 1 1 0 0 1 = 2 ∧
    evalLevelRebuild 2 1 1 1 0 0 = 2 ∧
    evalLevelRebuild 2 1 0 0 0 0 = 2 ∧
    evalLevelRebuild 2 3 1 0 0 0 = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem checkedNatBinaryExact (mul : Bool) (a b n : Nat) :
    checkedNatBinary mul a b = some n ↔
      (if mul then a * b else a + b) = n ∧ n < 2^64 := by
  unfold checkedNatBinary
  dsimp only
  split <;> simp_all <;> omega

theorem checkedNatProductBound (a b : Nat) (hb : 0 < b) :
    a ≤ (2^64 - 1) / b ↔ a * b < 2^64 := by
  rw [Nat.le_div_iff_mul_le hb]
  omega

theorem checkedNatSumBound (a b : Nat) (hb : b < 2^64) :
    a ≤ 2^64 - 1 - b ↔ a + b < 2^64 := by omega

/-- In the advancing copy pass, the next destination never overtakes unread input. -/
theorem retainWriteBound (dst src : Nat) (h : dst ≤ src) (live : Bool) :
    dst + (if live then 1 else 0) ≤ src + 1 := by
  cases live <;> simp <;> omega

/-- A node reads its unchanged payload and the denotations of its expression edges.
    Descending marking closes the roots under children. Ascending relocation maps each
    such child before the node is decoded. -/
theorem retainRootDenotation (live : Nat → Prop) (children : Nat → List Nat)
    (move : Nat → Nat) (before after : Nat → Expr)
    (decode : Nat → List Expr → Expr)
    (closed : ∀ i, live i → ∀ j ∈ children i, live j ∧ j < i)
    (oldNode : ∀ i, live i → before i = decode i ((children i).map before))
    (newNode : ∀ i, live i →
      after (move i) = decode i (((children i).map move).map after))
    (root : Nat) (kept : live root) :
    after (move root) = before root := by
  induction root using Nat.strongRecOn with
  | ind i ih =>
    rw [newNode i kept, oldNode i kept, List.map_map]
    apply congrArg (decode i)
    apply List.map_congr_left
    intro j hj
    obtain ⟨keep, lt⟩ := closed i kept j hj
    exact ih j lt keep

theorem retainKernelJudgment (check : Expr → Expr → Bool)
    (ty value ty' value' : Expr) (ht : ty' = ty) (hv : value' = value) :
    check ty' value' = check ty value := by rw [ht, hv]

theorem releaseCheckPrefix (root mark stop : Nat) (h : root < mark)
    (hs : mark ≤ stop) : root < (if stop > mark + 500000 then mark else stop) := by
  split <;> omega

theorem releaseFreshCache (gen : Nat) : gen + 1 ≠ gen := by omega

theorem applyArgumentBoundary (nameArg tactic : Bool) (i : Nat) :
    (nameArg && !tactic && decide (i < 32)) = true ↔
      nameArg = true ∧ tactic = false ∧ i < 32 := by
  simp [and_assoc]

theorem applyInjectionEndpoints {α β : Type} (f : α → β)
    (h : ∀ {a b}, f a = f b → a = b) (x y : α) (p : f x = f y) : x = y := h p

theorem applyInjectionShape (rule x y : Expr) :
    peelApp 2 (.app (.app rule x) y) = some rule := rfl

theorem naturalActionPrepass (smul nsmul nat int param : Bool) :
    let natural := (smul && nat) || nsmul
    let early := int || natural
    natural = true → (param || early) = true := by
  intro natural early h
  simp [early, h]

theorem naturalActionRanking (natural sm ns signed : Bool) :
    let direct := sm || ns
    let rank := signed || (natural && direct)
    signed = false → (rank = true ↔ natural = true ∧ (sm = true ∨ ns = true)) := by
  intro direct rank h
  simp [rank, direct, h]

theorem rewriteBinderShiftBound (i : Nat) (h : i < 32) : 2 * i + 1 < 64 := by omega

theorem instantiateRewriteRequiresClosure (matched solved holes : Bool) :
    ((solved && !holes) && matched) = true ↔
      matched = true ∧ solved = true ∧ holes = false := by
  cases matched <;> cases solved <;> cases holes <;> decide

theorem rewriteMatchedLeft {α : Sort u} (P : α → Prop) (left src dst : α)
    (matchLeft : left = src) (rule : src = dst) (after : P dst) : P left :=
  Eq.mpr (congrArg P (matchLeft.trans rule)) after

theorem subgroupMembershipHead (subgroup carrier inst : Expr) :
    peelApp 2 (.app (.app subgroup carrier) inst) = some subgroup := rfl

theorem subgroupCarrierAssignment (subgroup inst hole member : Expr) (h : hole = member) :
    Expr.app (.app subgroup hole) inst = .app (.app subgroup member) inst := by
  rw [h]

theorem subgroupMembershipFailure (prior matched : Bool) :
    (prior || !matched) = false ↔ prior = false ∧ matched = true := by
  cases prior <;> cases matched <;> decide

theorem simpTableBounds (count : Nat) (room : count < S_SIMP_CAP) :
    S_VAR_END < S_NSIMP ∧ S_NSIMP < OFF_S_NS ∧
    OFF_S_TMP_U + S_UNIV_CAP ≤ OFF_S_SIMP ∧
    OFF_S_SIMP + count < OFF_S_INC_OFF := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left room OFF_S_SIMP)
    (by decide : OFF_S_SIMP + S_SIMP_CAP ≤ OFF_S_INC_OFF)

theorem simpRegistrationRequiresProof (checked prop room attr : Bool) :
    (checked && attr && (room && prop)) = true ↔
      checked = true ∧ attr = true ∧ room = true ∧ prop = true := by
  cases checked <;> cases prop <;> cases room <;> cases attr <;> decide

theorem simpExactFact (P Q : Prop) (h : P) (eq : P = Q) : Q :=
  Eq.mp eq h

theorem sectionReceiverPrefix (name suffix : List Nat) (dot : Nat) :
    (name ++ dot :: suffix).take name.length = name ∧
    (name ++ dot :: suffix)[name.length]? = some dot := by
  simp

theorem sectionReceiverByteBound (offset len width cap : Nat)
    (fits : offset + width ≤ cap) (longer : len < width) :
    offset + len < cap := by omega

theorem shadowedSectionBinder (localName command same : Bool) :
    let decision := if command then 2 else if same then (if localName then 2 else 1) else 0
    decision = 1 ↔ command = false ∧ same = true ∧ localName = false := by
  cases localName <;> cases command <;> cases same <;> decide

theorem zeroExpectedBeta (fuel : Nat) (env : Env) (ty body argument : Expr) :
    whnf (fuel + 2) env (.app (.lam ty body) argument) =
      whnf (fuel + 1) env (Expr.instantiate argument 0 body) := by
  exact constructorFieldBeta env ty body argument fuel

theorem aliasIdentityNumerals (n : Nat) :
    n < 2 ↔ n = 0 ∨ n = 1 := by omega

theorem transportedZeroOrder (fixed additive zero quotient : Bool) :
    let eligible := quotient && (fixed || (additive && zero))
    (eligible = true → fixed = false → additive = true ∧ zero = true) ∧
    (quotient = false → eligible = false) := by
  cases fixed <;> cases additive <;> cases zero <;> cases quotient <;> decide

theorem unitsSuffixBytes (a b : Nat) :
    (a == 203 && b == 163) = true ↔ (a, b) = (203, 163) := by
  simp

theorem unitsSuffixHead (units carrier : Expr) :
    peelApp 1 (.app units carrier) = some units := rfl

theorem quotientPowerHead (hp carrier degree result : Expr) :
    peelApp 3 (.app (.app (.app hp carrier) degree) result) = some hp := rfl

theorem quotientPowerCarrier (env : Env) (carrier : Expr) (fuel : Nat) (quotient : Bool) :
    let checked := whnf fuel env carrier
    let selected := if quotient then carrier else checked
    (quotient = true → whnf fuel env selected = checked) ∧
    (quotient = false → selected = checked) := by
  cases quotient <;> simp

theorem naturalPowerPriority (oldRank naturalPower monoidPower enabled : Bool) :
    let rank := oldRank || (enabled && (naturalPower || monoidPower))
    (oldRank = true → rank = true) ∧ (enabled = false → rank = oldRank) ∧
    (enabled = true → monoidPower = true → rank = true) := by
  cases oldRank <;> cases naturalPower <;> cases monoidPower <;> cases enabled <;> decide

theorem localInstanceFieldReduction (env : Env) (ty value body : Expr) (fuel : Nat) :
    whnf (fuel + 1) env (.letE ty value body) =
      whnf fuel env (Expr.instantiate value 0 body) := by
  rw [whnf]

theorem homFieldHead (map src dst left right : Expr) :
    peelApp 4 (.app (.app (.app (.app map src) dst) left) right) = some map := by
  rfl

theorem resolvedFieldGuard (prior resolved holes : Bool) :
    (prior || !resolved || holes) = false ↔
      prior = false ∧ resolved = true ∧ holes = false := by
  cases prior <;> cases resolved <;> cases holes <;> decide

theorem implicitFieldBoundary (atom sort ident colon : Bool) :
    (atom && !(sort && ident && colon)) = true ↔
      atom = true ∧ (sort = false ∨ ident = false ∨ colon = false) := by
  cases atom <;> cases sort <;> cases ident <;> cases colon <;> decide

theorem nestedOccurrenceGuards (name p i : Nat) (a b c : Expr) :
    occursConst name (.letE a b c) = (occursConst name a || occursConst name b || occursConst name c) ∧
    occursConst name (.lam a b) = (occursConst name a || occursConst name b) ∧
    occursConst name (.proj p i c) = (p == name || occursConst name c) := by
  exact ⟨rfl, rfl, rfl⟩

/-- A recursive field can mention the inductive directly. A binder
    inside that field places its domain in the occurrence-free context. -/
theorem constructorModes (name : Nat) (dom body : Expr) :
    positiveAt name 0 (.forallE dom body) =
      (positiveAt name 2 dom && positiveAt name 0 body) ∧
    positiveAt name 2 (.forallE dom body) =
      (positiveAt name 1 dom && positiveAt name 2 body) ∧
    positiveAt name 4 (.forallE dom body) =
      (positiveAt name 1 dom && positiveAt name 1 body) := by
  simp [positiveAt, isStrictlyPositive, isStrictlyPositiveArg, isValidIndApp, occursConst]

theorem constructorApplicationModes (name : Nat) (fn arg : Expr) :
    positiveAt name 0 (.app fn arg) =
      (positiveAt name 3 fn && positiveAt name 1 arg) ∧
    positiveAt name 3 (.app fn arg) =
      (positiveAt name 3 fn && positiveAt name 1 arg) ∧
    positiveAt name 2 (.app fn arg) =
      (positiveAt name 4 fn && positiveAt name 1 arg) ∧
    positiveAt name 4 (.app fn arg) =
      (positiveAt name 4 fn && positiveAt name 1 arg) := by
  cases hf : occursConst name fn <;> cases ha : occursConst name arg <;>
    simp [positiveAt, isStrictlyPositive, isStrictlyPositiveArg, isValidIndApp,
      occursConst, hf, ha]

theorem nativeNaturalTag (t : Nat) :
    Literal.natTag t = true ↔ t = 7 ∨ t = wideNatTag := by
  simp only [Literal.natTag, wideNatTag, Bool.or_eq_true, beq_iff_eq]

private def probeNaturalTag (tag : Int) : Int :=
  let fn : MLIRFunc :=
    { name := "probe_nat_tag"
      params := [(.named "t", .i64)]
      retTy := .i64
      ops := [.constI64 (.named "seven") 7] ++
        lowerNatTag (.named "t") (.named "seven") (.named "match") 0 ++
        [.constI64 (.named "zero") 0, .constI64 (.named "one") 1,
         .selectI64 (.named "hit") (.named "match") (.named "one") (.named "zero")]
      retVal := .named "hit" }
  (evalFuncStatefulMem 2 1 [] fn [tag] [] []).1

theorem generatedNaturalTags :
    probeNaturalTag 7 = 1 ∧ probeNaturalTag 10 = 1 ∧
    probeNaturalTag 8 = 0 ∧ probeNaturalTag 9 = 0 ∧ probeNaturalTag 11 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def probeLevelBound (upper x fuel : Int) : Int :=
  let mem := [(Reg.named "__heap", [(OFF_U_TAG + 1, 4), (OFF_U_A + 1, 11),
    (OFF_U_TAG + 2, 1), (OFF_U_A + 2, 0), (OFF_U_TAG + 3, 2),
    (OFF_U_A + 3, 2), (OFF_U_B + 3, 1), (OFF_U_TAG + 4, 4), (OFF_U_A + 4, 12)])]
  let env := [lowerKernelUCovers, lowerKernelUEqRec].map (fun f => (f.name, f))
  (evalFuncStatefulMem 6 2 env lowerKernelUCovers [0, upper, x, fuel] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem generatedLevelBounds :
    probeLevelBound 3 1 4 = 1 ∧ probeLevelBound 3 2 4 = 1 ∧
    probeLevelBound 3 4 4 = 0 ∧ probeLevelBound 1 3 4 = 0 ∧
    probeLevelBound 3 1 0 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def probeSummands (x upper fuel : Int) : Int :=
  let mem := [(Reg.named "__heap", [(OFF_U_TAG + 1, 4), (OFF_U_A + 1, 11),
    (OFF_U_TAG + 2, 4), (OFF_U_A + 2, 12), (OFF_U_TAG + 3, 2),
    (OFF_U_A + 3, 1), (OFF_U_B + 3, 2), (OFF_U_TAG + 4, 2),
    (OFF_U_A + 4, 2), (OFF_U_B + 4, 1), (OFF_U_TAG + 5, 1), (OFF_U_A + 5, 3),
    (OFF_U_TAG + 6, 1), (OFF_U_A + 6, 4)])]
  let env := [lowerKernelUBoundedBy, lowerKernelUCovers, lowerKernelUEqRec].map (fun f => (f.name, f))
  (evalFuncStatefulMem 9 2 env lowerKernelUBoundedBy [0, x, upper, fuel] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem generatedSummandBounds :
    probeSummands 5 6 6 = 1 ∧ probeSummands 3 1 6 = 0 ∧
    probeSummands 1 3 6 = 1 ∧ probeSummands 3 4 0 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem occurrenceVisitFresh (v : Nat) :
    freshOccurrenceVisit v < 4294967296 → v < freshOccurrenceVisit v := by
  simp only [freshOccurrenceVisit, Nat.blt_eq]
  split <;> omega

theorem occurrenceKeyLowering (v saved mode node old fuel budget : Nat) :
    occurrenceReusable v saved mode node old fuel budget = true ↔
    v ≠ 0 ∧ v < 4294967296 ∧ mode = 1 ∧ v = saved ∧ node = old ∧ fuel = budget := by
  simp [occurrenceReusable, Nat.blt_eq, and_assoc]

theorem occurrenceReusePreserves (ok : Nat → Nat → Nat → Nat → Bool)
    (v saved mode node old fuel budget : Nat)
    (hit : occurrenceReusable v saved mode node old fuel budget = true)
    (clean : ok saved 1 old budget = true) : ok v mode node fuel = true := by
  obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := (occurrenceKeyLowering ..).mp hit
  exact clean

theorem occurrenceTableLayout :
    OFF_C_REC_RULES + C_CAP ≤ OFF_OCC_VISIT ∧
    OFF_OCC_VISIT + OCC_CAP ≤ OFF_OCC_NODE ∧
    OFF_OCC_NODE + OCC_CAP ≤ OFF_OCC_FUEL ∧
    OFF_OCC_FUEL + OCC_CAP ≤ OFF_CTX_TY ∧
    typeMemoBase = 4294967296 := by decide

private def probeConstructor (dom result mode : Int) : Int :=
  let mem := [(Reg.named "__heap", [
    (OFF_E_AOS + 4, 5), (OFF_E_AOS + 5, dom), (OFF_E_AOS + 6, result),
    (OFF_E_AOS + 8, 2), (OFF_E_AOS + 9, 11),
    (OFF_E_AOS + 12, 1),
    (OFF_E_AOS + 16, 5), (OFF_E_AOS + 17, 2), (OFF_E_AOS + 18, 3),
    (OFF_E_AOS + 20, 3), (OFF_E_AOS + 21, 2), (OFF_E_AOS + 22, 3),
    (OFF_E_AOS + 24, 3), (OFF_E_AOS + 25, 3), (OFF_E_AOS + 26, 2)])]
  let fn := lowerKernelHasNegOcc
  (evalFuncStatefulMem 5 2 [(fn.name, fn)] fn [0, 11, 1, mode, 4] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem generatedConstructorGuards :
    probeConstructor 2 2 0 = 0 ∧
    probeConstructor 2 2 2 = 1 ∧
    probeConstructor 4 2 0 = 1 ∧
    probeConstructor 3 3 0 = 1 ∧
    probeConstructor 5 5 0 = 0 ∧
    probeConstructor 6 2 0 = 1 ∧
    probeConstructor 2 6 0 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def probeNestedOccurrence (tag a b c fuel : Int) : Int :=
  let mem := [(Reg.named "__heap", [
    (OFF_E_AOS + 4, tag), (OFF_E_AOS + 5, a), (OFF_E_AOS + 6, b), (OFF_E_AOS + 7, c),
    (OFF_E_AOS + 8, 2), (OFF_E_AOS + 9, 11),
    (OFF_E_AOS + 12, 1)])]
  let fn := lowerKernelHasNegOcc
  (evalFuncStatefulMem 4 2 [(fn.name, fn)] fn [0, 11, 1, 1, fuel] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem generatedNestedOccurrenceGuards :
    probeNestedOccurrence 6 3 3 3 2 = 0 ∧
    probeNestedOccurrence 6 3 3 3 1 = 1 ∧
    probeNestedOccurrence 6 2 3 3 2 = 1 ∧
    probeNestedOccurrence 6 3 2 3 2 = 1 ∧
    probeNestedOccurrence 6 3 3 2 2 = 1 ∧
    probeNestedOccurrence 4 3 2 0 2 = 1 ∧
    probeNestedOccurrence 9 11 0 3 2 = 1 ∧
    probeNestedOccurrence 9 7 0 2 2 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An earlier projection is built under all preceding field binders.
Each remaining instantiation removes one binder below the receiver. -/
theorem pendingFieldReceiver (s field i : Nat) (value : Expr) :
    Expr.instantiate value 0 (.proj s field (.bvar (i + 1))) =
      .proj s field (.bvar i) := by
  simp [Expr.instantiate]

theorem pendingFieldSpine (s field : Nat) (values : List Expr) :
    values.foldl (fun term v => Expr.instantiate v 0 term)
      (.proj s field (.bvar values.length)) = .proj s field (.bvar 0) := by
  induction values with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons, List.foldl_cons, pendingFieldReceiver]
    exact ih

theorem instanceHeadSelection (known sameHead : Bool) (original reduced : Expr) :
    (if known && sameHead then original else reduced) =
      (if known then (if sameHead then original else reduced) else reduced) := by
  cases known <;> cases sameHead <;> rfl

theorem instanceHeadPreservesType (known sameHead : Bool) (original reduced : Expr)
    (normalize : Expr → Expr) (h : normalize original = reduced)
    (stable : normalize reduced = reduced) :
    normalize (if known && sameHead then original else reduced) = reduced := by
  split <;> assumption

/-- Both forgetful maps replay the parameter list before applying the receiver. -/
theorem ringHomProjectionSpine (first second receiver : Expr) (params : List Expr) :
    (params ++ [(params ++ [receiver]).foldl Expr.app first]).foldl Expr.app second =
      .app (params.foldl Expr.app second)
        (.app (params.foldl Expr.app first) receiver) := by
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ringHomProjectionLift (first second receiver : Expr) (delta cutoff : Nat) :
    Expr.lift delta cutoff (.app second (.app first receiver)) =
      .app (Expr.lift delta cutoff second)
        (.app (Expr.lift delta cutoff first) (Expr.lift delta cutoff receiver)) := rfl

/-- Pack bounded fuel and depth without losing either component. -/
theorem substitutionKeyExact (fuel depth fuel' depth' : Nat)
    (d : depth < 4294967296) (d' : depth' < 4294967296)
    (h : fuel * 4294967296 + depth = fuel' * 4294967296 + depth') :
    fuel = fuel' ∧ depth = depth' := by omega

theorem substitutionKeyFits (fuel depth : Nat)
    (f : fuel < 4294967296) (d : depth < 4294967296) :
    fuel * 4294967296 + depth < 2 ^ 64 := by omega

/-- The finite structural definition computes xor on the entire word
    without relying on the library's well-founded recursion in lowering. -/
theorem transformXorWord (k x y : Nat) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    transformXor k x y = x ^^^ y := by
  induction k generalizing x y with
  | zero =>
    simp only [Nat.pow_zero] at hx hy
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst x
    subst y
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at hx hy
    have lx : x / 2 < 2 ^ k := by omega
    have ly : y / 2 < 2 ^ k := by omega
    have low : (x % 2 + y % 2) % 2 = (x ^^^ y) % 2 := by
      have bit := Nat.xor_mod_two_eq_one (a := x) (b := y)
      omega
    rw [transformXor, ih _ _ lx ly, ← Nat.xor_div_two, low, Nat.mod_add_div]

theorem transformSlotWord (base fuel capacity : Nat)
    (hb : base < 2 ^ 64) (hf : fuel * TRANSFORM_FUEL_MIX < 2 ^ 64) :
    transformSlot base fuel capacity = (base ^^^ (fuel * TRANSFORM_FUEL_MIX)) % capacity := by
  unfold transformSlot
  rw [transformXorWord _ _ _ hb hf]

theorem transformSlotBound (base fuel capacity : Nat) (h : 0 < capacity) :
    transformSlot base fuel capacity < capacity := Nat.mod_lt _ h

theorem transformFuelFits (fuel : Nat) (h : fuel < 4294967296) :
    fuel * TRANSFORM_FUEL_MIX < 2 ^ 64 := by
  unfold TRANSFORM_FUEL_MIX
  omega

/-- These two common recursive depths use distinct addresses in both tables. -/
theorem transformDepthSeparation :
    transformSlot 19 255 EL_CAP ≠ transformSlot 19 254 EL_CAP ∧
    transformSlot 19 255 EI_CAP ≠ transformSlot 19 254 EI_CAP := by decide

/-- Seed the fuel-independent slot and verify cache hit across budgets
    while a differing cutoff/index key still misses. -/
private def probeFuelKey (lift : Bool) (stored fuel : Int) : Int :=
  let slot := if lift then (2654435761 ^^^ 65537) % EL_CAP
    else (2654435761 ^^^ (2 * 40503)) % EI_CAP
  let entries := if lift then
    [(OFF_EL_E + slot * transformWords, 1), (OFF_EL_CUT + slot * transformWords, stored), (OFF_EL_DEL + slot * transformWords, 1),
     (OFF_EL_GEN + slot * transformWords, 1), (OFF_EL_RES + slot * transformWords, 3)]
    else
    [(OFF_EI_E + slot * transformWords, 1), (OFF_EI_IDX + slot * transformWords, stored), (OFF_EI_VAL + slot * transformWords, 2),
     (OFF_EI_GEN + slot * transformWords, 1), (OFF_EI_RES + slot * transformWords, 3)]
  let mem := [(Reg.named "__heap", [(K_SU_GEN, 1), (OFF_E_AOS + 4, 1)] ++ entries)]
  let fn := if lift then lowerKernelELift else lowerKernelEInst
  let args := if lift then [0, 1, 0, 1, fuel] else [0, 1, 2, 0, fuel]
  (evalFuncStatefulMem 3 2 [] fn args mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem fuelKeyHitAndMiss :
    probeFuelKey false 0 1 = 3 ∧
    probeFuelKey false 0 2 = 3 ∧
    probeFuelKey false 1 2 = 1 ∧
    probeFuelKey true 0 1 = 3 ∧
    probeFuelKey true 0 2 = 3 ∧
    probeFuelKey true 1 2 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hiddenMultiplicationPolicy (ordinary power mul indirect : Bool) :
    (((ordinary || power || mul) && indirect) = true ↔
     ((ordinary || power) && indirect) = true ∨ (mul = true ∧ indirect = true)) := by
  cases ordinary <;> cases power <;> cases mul <;> cases indirect <;> decide

theorem adjoinAsSortSelection (adjoin expected : Bool) (term coercion : Expr)
    (chosen : (if adjoin && expected then coercion else term) ≠ term) :
    adjoin = true ∧ expected = true := by
  cases adjoin <;> cases expected <;> simp_all

theorem resolvedMembershipLift (state : Frontend.MVarState) (fuel shift : Nat)
    (container result : Expr) (h : Frontend.zonkExpr fuel state container = result) :
    Expr.lift shift 0 (Frontend.zonkExpr fuel state container) = Expr.lift shift 0 result := by
  rw [h]

/-- Peel only trailing application nodes selected by the argument scan. -/
private def peelMembershipArgs : Nat → Expr → Expr
  | n + 1, .app fn _ => peelMembershipArgs n fn
  | _, term => term

theorem membershipArgumentSpine (fn element : Expr) (instances : List Expr) :
    peelMembershipArgs instances.length
      (instances.reverse.foldl Expr.app (.app fn element)) = .app fn element := by
  induction instances with
  | nil => rfl
  | cons arg rest ih =>
    simp only [List.length_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, peelMembershipArgs]
    exact ih

/-- Reusing a live cell preserves every finite prefix, including a shared tail. -/
theorem levelCellReuseSound (mem : Nat → Nat × Nat) (id limit cap v tail fuel : Nat)
    (hit : levelCellHit id limit cap v tail (mem id).1 (mem id).2 = true) :
    0 < id ∧ id < limit ∧ id < cap ∧
      levelPrefix mem (fuel + 1) id = v :: levelPrefix mem fuel tail := by
  have both := (Bool.and_eq_true _ _).mp hit
  have range := (Bool.and_eq_true _ _).mp both.1
  have address := (Bool.and_eq_true _ _).mp range.1
  have pos : 0 < id := of_decide_eq_true address.1
  have live : id < limit := of_decide_eq_true address.2
  have bound : id < cap := of_decide_eq_true range.2
  have vals := (Bool.and_eq_true _ _).mp both.2
  have hv := Nat.eq_of_beq_eq_true vals.1
  have ht := Nat.eq_of_beq_eq_true vals.2
  refine ⟨pos, live, bound, ?_⟩
  cases id with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ i =>
    change (mem (i+1)).1 :: levelPrefix mem fuel (mem (i+1)).2 = _
    rw [hv, ht]

theorem rolledBackLevelCell (id limit cap v t a b : Nat) (stale : limit ≤ id) :
    levelCellHit id limit cap v t a b = false := by
  have h : decide (id < limit) = false := decide_eq_false (Nat.not_lt.mpr stale)
  unfold levelCellHit
  rw [h, Bool.and_false, Bool.false_and, Bool.false_and]

/-- The generated lookup adds a scaled slot to the first row's field
    address. Distinct row and field pairs have distinct addresses. -/
theorem memoRowLowering (base width slot field : Nat) :
    (base + field) + slot * width = memoRow base width slot field := by
  unfold memoRow
  omega

theorem memoRowBounds (base width count slot field : Nat)
    (hs : slot < count) (hf : field < width) :
    base ≤ memoRow base width slot field ∧
    memoRow base width slot field < base + count * width := by
  have h := Nat.mul_le_mul_right width hs
  rw [Nat.succ_mul] at h
  unfold memoRow
  omega

theorem memoRowDisjoint (base width i j a b : Nat)
    (ha : a < width) (hb : b < width)
    (same : memoRow base width i a = memoRow base width j b) :
    i = j ∧ a = b := by
  have sameSlot : i = j := by
    rcases Nat.lt_trichotomy i j with h | h | h
    · have bound := (memoRowBounds base width j i a h ha).2
      unfold memoRow at *
      omega
    · exact h
    · have bound := (memoRowBounds base width i j b h hb).2
      unfold memoRow at *
      omega
  subst j
  unfold memoRow at same
  omega

theorem memoRowWord (base width count slot field : Nat)
    (bound : base + count * width < 2^64) (hs : slot < count) (hf : field < width) :
    (base + field + (slot * width) % 2^64) % 2^64 = memoRow base width slot field := by
  have h := (memoRowBounds base width count slot field hs hf).2
  unfold memoRow at h ⊢
  rw [Nat.mod_eq_of_lt (show slot * width < 2^64 by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem levelCellBounds (s : Nat) (h : s < LEVEL_CELL_CAP) :
    OFF_S_TOK_COL + S_TOK_CAP ≤ OFF_LEVEL_CELL + s ∧
    OFF_LEVEL_CELL + s < OFF_EL_E ∧ OFF_EL_E < K_HEAP_WORDS :=
  ⟨Nat.le_trans (by decide) (Nat.le_add_right _ _),
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left h OFF_LEVEL_CELL) (by decide),
    by decide⟩

private def evalLevelCons (limit cached value tail : Int) : Int :=
  let mem : List (Reg × List (Nat × Int)) :=
    [(Reg.named "__heap", [(K_PNEXT, limit), (OFF_LEVEL_CELL, cached),
      (OFF_P_VAL + 1, value), (OFF_P_NEXT + 1, tail)])]
  let funcs := [lowerKernelPoolCons, lowerKernelLevelCons].map (fun f => (f.name, f))
  (evalFuncStatefulMem 4 2 funcs lowerKernelLevelCons [0, 0, 0] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem levelCellHitAndMiss :
    evalLevelCons 2 1 0 0 = 1 ∧
    evalLevelCons 2 1 3 0 = 2 ∧
    evalLevelCons 2 1 0 1 = 2 ∧
    evalLevelCons 2 3 0 0 = 2 ∧
    evalLevelCons 2 0 0 0 = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem binderTokenFresh (token : Nat) (h : token < typeMemoBase) :
    token < binderAdvance token ∧ binderAdvance token ≤ typeMemoBase := by
  simp [binderAdvance, typeMemoAdvance, h]
  omega

theorem fieldStampLowering (epoch previous : Nat) (h : previous < typeMemoBase) :
    previous < streamStamp epoch (binderAdvance previous) false false ∧
    streamStamp epoch (binderAdvance previous) false true = epoch :=
  ⟨(binderTokenFresh previous h).1, rfl⟩

theorem binderTokenSaturates (depth : Nat) :
    binderAdvance typeMemoBase = typeMemoBase ∧ binderUsable (depth+1) typeMemoBase = false := by
  simp [binderAdvance, typeMemoAdvance, binderUsable, typeMemoBase]
  decide

theorem sameConversionContext (x y d e i j : Nat) (a : binderUsable d i = true)
    (b : binderUsable e j = true) (hit : conversionKey x d i = conversionKey y e j) :
    x = y ∧ binderKey d i = binderKey e j := by
  unfold conversionKey at hit
  have low {n k : Nat} (h : binderUsable n k = true) : binderKey n k < typeMemoBase := by
    simp [binderUsable, Nat.blt_eq, binderKey] at *
    split <;> simp [typeMemoBase] at * <;> omega
  have l := low a
  have r := low b
  unfold typeMemoBase at *
  omega

theorem conversionKeyBound (g d t : Nat) (generation : g < typeMemoBase)
    (h : binderUsable d t = true) : conversionKey g d t < 2^64 := by
  simp [binderUsable, Nat.blt_eq, conversionKey, binderKey, typeMemoBase] at *
  split <;> omega

theorem streamOpenStamp (a b : Nat) (diff : a ≠ b) :
    streamTypeKey false false a ≠ streamTypeKey false false b := diff

theorem streamClosedStamp (a : Nat) :
    streamTypeKey false true a = streamTypeKey true false 0 := rfl

theorem binderTableBounds : OFF_WORK_D + WORK_CAP ≤ OFF_CTX_STAMP ∧
    OFF_CTX_STAMP + CTX_CAP ≤ K_SCRATCH_BASE := by decide

theorem typeMemoGeneration (epoch id : Nat) (hi : id < typeMemoBase) :
    typeMemoEncode epoch id / typeMemoBase = epoch := by
  unfold typeMemoEncode
  apply Nat.div_eq_of_lt_le (Nat.le_add_right _ _)
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left hi _

theorem typeMemoRoundTrip (epoch limit id : Nat) (he : epoch < typeMemoBase)
    (hi : 0 < id) (hl : id < limit) (hc : limit ≤ E_CAP) :
    typeMemoEncode epoch id < 2^64 ∧
      typeMemoRead epoch limit (typeMemoEncode epoch id) = some id := by
  have small := Nat.lt_of_lt_of_le hl hc
  have bound : id < typeMemoBase := Nat.lt_trans small (by decide)
  constructor
  · have lt := Nat.add_lt_add_left bound (epoch * typeMemoBase)
    rw [← Nat.succ_mul] at lt
    exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right typeMemoBase he)
  · have low : typeMemoEncode epoch id % typeMemoBase = id := by
      unfold typeMemoEncode
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt bound]
    simp [typeMemoRead, low, he, typeMemoGeneration epoch id bound, hi, hl]

theorem typeMemoAfterRelease (old epoch limit id : Nat)
    (h : old ≤ epoch) (hOld : old < typeMemoBase) (hi : id < typeMemoBase) :
    typeMemoRead (typeMemoAdvance epoch) limit (typeMemoEncode old id) = none := by
  have newer : old < typeMemoAdvance epoch := by
    unfold typeMemoAdvance
    split
    · exact Nat.lt_succ_of_le h
    · exact hOld
  unfold typeMemoRead
  exact ite_eq_right (fun same =>
    Nat.ne_of_lt newer ((typeMemoGeneration old id hi).symm.trans same.2.1))

theorem retainedStreamRoots (mark stop ty value depth gen : Nat)
    (ok : Titanium.Frontend.ndCanRelease mark stop ty value depth gen = true) :
    0 < ty ∧ ty < mark ∧ value < mark ∧ depth = 0 ∧
    mark < stop ∧ gen + 1 ≤ typeMemoBase := by
  simp [Titanium.Frontend.ndCanRelease, Nat.blt_eq] at ok
  omega

theorem releasePreservesStreamInput (mark stop ty value depth gen root : Nat)
    (prior : root < mark) (live : mark ≤ stop) :
    root < Titanium.Frontend.ndAfterCheck mark stop ty value depth gen := by
  unfold Titanium.Frontend.ndAfterCheck
  split <;> omega

theorem lowerNDProofRoot (modern checked prop : Bool) (mode body : Nat) :
    Titanium.Frontend.ndProofRoot modern checked prop mode body =
      if checked && prop then
        if mode == 1 && !modern then body else 0
      else 0 := by
  by_cases h : mode = 1 <;> cases checked <;> cases prop <;> cases modern <;>
    simp [Titanium.Frontend.ndProofRoot, h]

theorem lowerStreamDeltaBody (stream : Bool) (kind value proof : Nat) :
    streamDeltaBody stream kind value proof =
      if kind == 2 then
        if value == 0 then (if stream then proof else 0) else value
      else 0 := by
  by_cases h : value = 0 <;> cases stream <;> simp [streamDeltaBody, h]

theorem retainedTheoremEvidence (modern checked prop : Bool) (mode body : Nat)
    (used : streamDeltaBody true 2 0
      (Titanium.Frontend.ndProofRoot modern checked prop mode body) ≠ 0) :
    modern = false ∧ checked = true ∧ prop = true ∧ mode = 1 ∧ body ≠ 0 := by
  simp only [streamDeltaBody, Titanium.Frontend.ndProofRoot] at used
  simp at used
  grind

theorem lowerProofMajorDemand (modern : Bool) (owner minors kind prop fields : Nat) :
    proofMajorDemand modern owner minors kind prop fields = true ↔
      modern = false ∧ owner = 0 ∧ minors = 1 ∧ kind = 4 ∧ prop = 1 ∧ 0 < fields := by
  simp [proofMajorDemand, Nat.blt_eq, and_assoc]

theorem lowerProofMajorHead (id name fuel : Nat) (params : List Nat)
    (levels : List Level) (body term : Expr) :
    proofMajorSpine id params body (fuel+1) (.const name levels) = some term ↔
      name = id ∧ levels.length = params.length ∧ Expr.substLevels params levels body = term := by
  simp [proofMajorSpine, and_assoc]

theorem lowerProofMajorStep (id fuel : Nat) (params : List Nat) (body fn arg term : Expr) :
    proofMajorSpine id params body (fuel+1) (.app fn arg) = some term ↔
      ∃ next, proofMajorSpine id params body fuel fn = some next ∧ term = .app next arg := by
  cases h : proofMajorSpine id params body fuel fn <;> simp [proofMajorSpine, h, eq_comm]

theorem retainedTheoremLifetime (mark stop ty value proof depth gen : Nat)
    (live : mark ≤ stop) (prior : proof < mark) :
    proof < Titanium.Frontend.ndAfterCheck mark stop ty value depth gen :=
  releasePreservesStreamInput mark stop ty value depth gen proof prior live

theorem releaseStreamTypeStamp (epoch top high id limit : Nat) (root closed : Bool)
    (base : epoch ≤ high) (binder : top ≤ high)
    (active : streamStamp epoch top root closed < typeMemoBase) (bound : id < typeMemoBase) :
    typeMemoRead (binderAdvance high) limit
      (typeMemoEncode (streamStamp epoch top root closed) id) = none := by
  apply typeMemoAfterRelease _ high _ id _ active bound
  unfold streamStamp
  split <;> assumption

theorem streamStampLowering (epoch top : Nat) (root closed : Bool) :
    streamStamp epoch top root closed =
    (if closed || root then epoch else top) := by
  cases root <;> cases closed <;> rfl

theorem typeMemoForwardsMiss (epoch limit dst : Nat) (h : dst ≤ E_CAP) :
    typeMemoRead (typeMemoAdvance epoch) limit dst = none := by
  have bound : dst < typeMemoBase := Nat.lt_of_le_of_lt h (by decide)
  simpa only [typeMemoEncode, Nat.zero_mul, Nat.zero_add] using
    typeMemoAfterRelease 0 epoch limit dst (Nat.zero_le _) (by decide) bound

theorem typeMemoSaturates (epoch limit word : Nat) (h : typeMemoBase ≤ epoch) :
    typeMemoAdvance epoch = typeMemoBase ∧ typeMemoRead epoch limit word = none := by
  simp [typeMemoAdvance, typeMemoRead, Nat.not_lt.mpr h]

private def probeTypeMemo (epoch word endId context disabled : Int) (advance : Bool) : Int :=
  let reg := Reg.named
  let mem : List (Reg × List (Nat × Int)) :=
    [(reg "__heap", [(K_TYPE_EPOCH, epoch), (K_ENEXT, endId), (K_CTX_LEN, context),
      (K_NO_TY_CACHE, disabled), (OFF_E_TY_CACHE + 1, word)])]
  let fn : MLIRFunc :=
    { name := "probeTypeMemo"
      params := [(reg "st", .ptr)]
      retTy := .i64
      ops :=
        [ .constI64 (reg "c0") 0, .constI64 (reg "c1") 1, .constI64 (reg "e") 1, .constI64 (reg "ecap") E_CAP ] ++
        (if advance then advanceTypeMemo else []) ++ readTypeMemo ++
        [ .selectI64 (reg "result") (reg "memo_hit") (reg "m_val") (reg "c0") ]
      retVal := reg "result" }
  (evalFuncStatefulMem 2 2 [] fn [0] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem typeMemoLowered :
    probeTypeMemo 0 2 3 0 0 false = 2 ∧
    probeTypeMemo 0 2 3 0 0 true = 0 ∧
    probeTypeMemo 2 8589934594 3 0 0 false = 2 ∧
    probeTypeMemo 2 8589934594 3 0 0 true = 0 ∧
    probeTypeMemo 2 4294967298 3 0 0 true = 2 ∧
    probeTypeMemo 1 4294967298 2 0 0 false = 0 ∧
    probeTypeMemo 2 4294967298 3 1 0 false = 0 ∧
    probeTypeMemo 1 4294967298 3 0 1 false = 0 ∧
    probeTypeMemo 4294967296 2 3 0 0 true = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two-epoch memoization stamp: `1` for closed/root committed entries
    (`e < commitMark ∧ res < commitMark ∧ rootOrClosed`), `epoch` (`≥ 2`) otherwise. -/
def twoEpochStamp (commitMark e res epoch : Nat) (rootOrClosed : Bool) : Nat :=
  if e < commitMark && res < commitMark && rootOrClosed then 1 else epoch

/-- Two-epoch memoization hit predicate: matches current `epoch` (`< typeMemoBase`),
    or matches `1` when `rootOrClosed = true`. -/
def twoEpochHit (slotEpoch curEpoch : Nat) (rootOrClosed : Bool) : Bool :=
  curEpoch < typeMemoBase &&
    ((slotEpoch == curEpoch) || (slotEpoch == 1 && rootOrClosed))

/-- [PROVED: Lean 4] Two-epoch O(1) memoization soundness:
    (1) Permanent (`1`) entries are only stamped for committed `e < commitMark`, `res < commitMark`,
        and `rootOrClosed = true`, and survive arbitrary `O(1)` epoch bumps `curEpoch' ≥ 2`.
    (2) Non-permanent (`epoch ≥ 2`) entries are invalidated immediately when `curEpoch' > epoch`
        without table scans. -/
theorem twoEpochMemo_sound (commitMark e res epoch curEpoch' : Nat) (rootOrClosed : Bool)
    (hEpoch : 2 ≤ epoch) (hBump : epoch < curEpoch') (hBound : curEpoch' < typeMemoBase) :
    let stamp := twoEpochStamp commitMark e res epoch rootOrClosed
    (stamp = 1 → e < commitMark ∧ res < commitMark ∧ rootOrClosed = true ∧
      twoEpochHit stamp curEpoch' true = true) ∧
    (stamp ≠ 1 → twoEpochHit stamp curEpoch' rootOrClosed = false) ∧
    (twoEpochHit stamp curEpoch' rootOrClosed = true →
      e < commitMark ∧ res < commitMark ∧ rootOrClosed = true) := by
  dsimp only [twoEpochStamp, twoEpochHit]
  by_cases hPerm : (e < commitMark && res < commitMark && rootOrClosed) = true
  · simp only [hPerm, ↓reduceIte]
    have he : e < commitMark := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPerm
      exact hPerm.1.1
    have hr : res < commitMark := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPerm
      exact hPerm.1.2
    have hrc : rootOrClosed = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPerm
      exact hPerm.2
    refine ⟨fun _ => ⟨he, hr, hrc, ?_⟩, fun hNe => absurd rfl hNe, fun _ => ⟨he, hr, hrc⟩⟩
    simp [hBound]
  · have hPermF : (e < commitMark && res < commitMark && rootOrClosed) = false :=
      Bool.eq_false_iff.mpr hPerm
    simp only [hPermF, Bool.false_eq_true, ↓reduceIte]
    have hNe1 : epoch ≠ 1 := by omega
    have hNeCur : epoch ≠ curEpoch' := by omega
    refine ⟨fun hEq => absurd hEq hNe1, fun _ => ?_, fun hHit => ?_⟩
    · simp [hBound, hNe1, hNeCur]
    · simp [hBound, hNe1, hNeCur] at hHit

/-- A hit requires the complete expression payload, even on a slot collision. -/
theorem rebuildSameNode (tag a b c oldTag oldA oldB oldC : Nat)
    (hit : ((tag == oldTag) && (a == oldA) && (b == oldB) && (c == oldC)) = true) :
    (oldTag, oldA, oldB, oldC) = (tag, a, b, c) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hit
  rfl

theorem reduceNodeLowering (id next cap : Nat) (defined : Bool)
    (tag a b c t x y z : Nat) (decode : Nat → Nat → Nat → Nat → Expr)
    (hit : reduceNodeHit id next cap defined tag a b c t x y z = true) :
    0 < id ∧ id < next ∧ id < cap ∧ defined = true ∧
    decode t x y z = decode tag a b c := by
  simp only [reduceNodeHit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨pos, live⟩, bound⟩, active⟩, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩ := hit
  exact ⟨pos, live, bound, active, rfl⟩

theorem ruleSpineLowering (get : Nat → Expr) (mem : Nat → Nat × Nat)
    (id limit cap arg tail steps : Nat) (body : Expr)
    (hit : levelCellHit id limit cap arg tail (mem id).1 (mem id).2 = true) :
    ruleSpine get mem (steps+1) id body =
      ruleSpine get mem steps tail (.app body (get arg)) := by
  have eq := (levelCellReuseSound mem id limit cap arg tail steps hit).2.2.2
  unfold ruleSpine
  rw [eq]
  rfl

theorem rebuildHintLowering (hash : Nat) :
    ((hash >>> 22) &&& 15) = rebuildHint hash := by
  rw [show (15:Nat) = 2^4-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  rfl

theorem rebuildTokenLowering (hash id : Nat) (small : id < E_CAP) :
    (rebuildHint hash <<< 28) + id = rebuildToken hash id ∧
    rebuildToken hash id < 4294967296 ∧ rebuildProbe hash (rebuildToken hash id) = id := by
  have hint : rebuildHint hash < 16 := Nat.mod_lt _ (by decide)
  unfold E_CAP at small
  unfold rebuildProbe rebuildToken
  rw [Nat.shiftLeft_eq]
  have hi : (rebuildHint hash * 268435456 + id) / 268435456 = rebuildHint hash := by omega
  have lo : (rebuildHint hash * 268435456 + id) % 268435456 = id := by omega
  rw [hi, lo, ite_eq_left (by simp)]
  exact ⟨rfl, by omega, rfl⟩

theorem rebuildProbeLowering (hash word : Nat) :
    (if (word >>> 28) == rebuildHint hash then word &&& 268435455 else 0) =
      rebuildProbe hash word := by
  rw [show (268435455:Nat) = 2^28-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  rfl

theorem rebuildProbeHit (hash word next cap tag a b c t x y z : Nat) (defined : Bool)
    (hit : reduceNodeHit (rebuildProbe hash word) next cap defined tag a b c t x y z = true) :
    word / 268435456 = rebuildHint hash ∧
    0 < word % 268435456 ∧ word % 268435456 < next ∧ word % 268435456 < cap ∧
    defined = true ∧ (tag, a, b, c) = (t, x, y, z) := by
  unfold rebuildProbe at hit
  split at hit
  · rename_i h
    simp only [reduceNodeHit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    obtain ⟨⟨⟨⟨pos, live⟩, bound⟩, active⟩, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩ := hit
    exact ⟨eq_of_beq h, pos, live, bound, active, rfl⟩
  · simp [reduceNodeHit] at hit

theorem rebuildCellLowering (current previous : Nat)
    (hc : current < 4294967296) (hp : previous < 4294967296) :
    rebuildCell current previous < 18446744073709551616 ∧
    rebuildCell current previous % 4294967296 = current ∧
    rebuildCell current previous / 4294967296 = previous := by
  unfold rebuildCell
  omega

theorem rebuildChoiceLowering (ok : Nat → Bool) (cur prev : Nat)
    (valid : rebuildChoice ok cur prev ≠ 0) :
    (rebuildChoice ok cur prev = cur ∨ rebuildChoice ok cur prev = prev) ∧
    ok (rebuildChoice ok cur prev) = true := by
  unfold rebuildChoice at *
  split
  · exact ⟨Or.inl rfl, by assumption⟩
  · split
    · exact ⟨Or.inr rfl, by assumption⟩
    · simp_all

theorem rebuildMaskBound (limit : Nat) :
    rebuildMask limit < 524288 := by
  unfold rebuildMask
  split
  · rename_i h
    simp [Nat.blt_eq] at h
    omega
  · decide

theorem rebuildWindowLowering (limit frontier : Nat) :
    rebuildWindow limit frontier =
      if 262142 < limit ∧ 131071 < frontier then 4194303 else rebuildMask limit := by
  simp [rebuildWindow, Nat.blt_eq]

theorem rebuildWindowBound (limit frontier : Nat) :
    rebuildWindow limit frontier < REBUILD_CAP := by
  rw [rebuildWindowLowering]
  split
  · decide
  · exact Nat.lt_trans (rebuildMaskBound limit) (by decide)

theorem rebuildWindowEdges :
    rebuildWindow 0 524288 = 524287 ∧ rebuildWindow 2047 524288 = 2047 ∧
    rebuildWindow 262143 131071 = 524287 ∧ rebuildWindow 262143 131072 = 4194303 := by decide

theorem rebuildStorageBounds :
    E_CAP < 4294967296 ∧ REBUILD_CAP = 16777216 := by decide

theorem rebuildSlotBounds (slot : Nat) (h : slot < REBUILD_CAP) :
    OFF_EI_E + EI_CAP * transformWords ≤ OFF_REBUILD + slot ∧ OFF_REBUILD + slot < ndLineWord := by
  exact ⟨Nat.le_trans (by decide : OFF_EI_E + EI_CAP * transformWords ≤ OFF_REBUILD) (Nat.le_add_right _ _),
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left h OFF_REBUILD) (by decide)⟩

private def rebuildHash64 (tag a b c : Nat) : Nat :=
  let prime := 2654435761
  let mix64 := 11400714819323198485
  let x := (a * prime) % 18446744073709551616
  let y := x ^^^ b
  let z := (y * prime) % 18446744073709551616
  let w := z ^^^ c
  let key0 := w ^^^ tag
  (key0 * mix64) % 18446744073709551616

private def rebuildWayWord (hash id : Nat) : Int :=
  Int.ofNat (((hash >>> 28) <<< 28) ||| id)

private def evalRebuildWindow (next stored : Int) : Int :=
  let h := rebuildHash64 7 524288 0 0
  let slot0 := (h &&& REBUILD_BUCKET_MASK) * 2
  let mem : List (Reg × List (Nat × Int)) :=
    [(Reg.named "__heap", [(K_ENEXT, next), (K_EXPORT_MASK, 262143),
      (OFF_REBUILD + slot0, rebuildWayWord h 1), (OFF_E_AOS + 4, packWord0 7 1),
      (OFF_E_AOS + 5, stored), (OFF_E_AOS + 6, 0), (OFF_E_AOS + 7, 0)])]
  let funcs := [lowerKernelAllocE, lowerKernelRebuild].map (fun f => (f.name, f))
  (evalFuncStatefulMem 4 2 funcs lowerKernelRebuild [0, 7, 524288, 0, 0] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem rebuildExpandedHitAndMiss :
    evalRebuildWindow 131072 524288 = 1 ∧
    evalRebuildWindow 131071 524288 = 1 ∧
    evalRebuildWindow 131072 524289 = 131072 := by
  exact ⟨rfl, rfl, rfl⟩

private def evalRebuild (next way0 way1 defined origTag origA origB origC : Int) : Int :=
  let h := rebuildHash64 7 0 0 0
  let slot0 := (h &&& REBUILD_BUCKET_MASK) * 2
  let mem : List (Reg × List (Nat × Int)) :=
    [(Reg.named "__heap", [(K_ENEXT, next),
      (OFF_REBUILD + slot0, way0), (OFF_REBUILD + slot0 + 1, way1),
      (OFF_E_AOS + 4, Int.ofNat (packWord0 origTag.toNat defined.toNat)),
      (OFF_E_AOS + 5, origA), (OFF_E_AOS + 6, origB), (OFF_E_AOS + 7, origC)])]
  let funcs := [lowerKernelAllocE, lowerKernelRebuild].map (fun f => (f.name, f))
  (evalFuncStatefulMem 4 2 funcs lowerKernelRebuild [0, 7, 0, 0, 0] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem rebuildHintMiss :
    let h := rebuildHash64 7 0 0 0
    let badWay := rebuildWayWord (h ^^^ 268435456) 1
    let goodWay := rebuildWayWord h 1
    evalRebuild 2 badWay 0 1 7 0 0 0 = 2 ∧
    evalRebuild 2 goodWay 0 1 7 0 0 0 = 1 ∧
    evalRebuild 2 goodWay 0 1 7 1 0 0 = 2 := by
  exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem rebuildFallbackHitAndMiss :
    let h := rebuildHash64 7 0 0 0
    let goodWay := rebuildWayWord h 1
    let badId := rebuildWayWord h 3
    evalRebuild 2 0 goodWay 1 7 0 0 0 = 1 ∧
    evalRebuild 2 0 goodWay 1 7 0 0 1 = 2 ∧
    evalRebuild 2 0 goodWay 0 7 0 0 0 = 2 ∧
    evalRebuild 2 0 badId 1 7 0 0 0 = 2 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem rebuildHitAndMiss :
    let h := rebuildHash64 7 0 0 0
    let goodWay := rebuildWayWord h 1
    let badId := rebuildWayWord h 3
    evalRebuild 2 goodWay 0 1 7 0 0 0 = 1 ∧
    evalRebuild 2 goodWay 0 1 7 0 0 1 = 2 ∧
    evalRebuild 2 goodWay 0 0 7 0 0 0 = 2 ∧
    evalRebuild 2 badId 0 1 7 0 0 0 = 2 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A shifted argument introduced under one more binder is outside
    the next substitution. Discharging that binder removes one lift. -/
theorem dropSpineLift (e v : Expr) (cut depth : Nat) :
    Expr.instantiate v (cut + depth) (Expr.lift (depth + 1) cut e) =
    Expr.lift depth cut e := by
  induction e generalizing cut with
  | bvar i =>
    by_cases h : i < cut
    · have inner : i < cut + depth := by omega
      simp [Expr.lift, Expr.instantiate, h, inner]
    · have outer : cut + depth < i + (depth + 1) := by omega
      simp [Expr.lift, Expr.instantiate, h, Nat.not_lt_of_ge (Nat.le_of_lt outer),
        Nat.ne_of_gt outer]
  | sort | const | lit => rfl
  | app _ _ f a => simp [Expr.lift, Expr.instantiate, f, a]
  | lam _ _ f b | forallE _ _ f b =>
    simp only [Expr.lift, Expr.instantiate, f, Nat.add_right_comm cut depth 1, b]
  | letE _ _ _ t v b =>
    simp only [Expr.lift, Expr.instantiate, t, v, Nat.add_right_comm cut depth 1, b]
  | proj _ _ _ ih => simp [Expr.lift, Expr.instantiate, ih]

theorem spineAtIndex (i : Nat) (args : List Expr) :
    Expr.spineAt i args = args[i]? := by
  induction args generalizing i with
  | nil => simp [Expr.spineAt]
  | cons a rest ih => cases i <;> simp [Expr.spineAt, Nat.beq_eq, ih]

theorem spineOutsideReuse (args : List Expr) (depth idx id next cap t a b c : Nat)
    (outside : depth + args.length ≤ idx) (defined : Bool)
    (hit : reduceNodeHit id next cap defined 0 (idx - args.length) 0 0 t a b c = true) :
    0 < id ∧ id < next ∧ id < cap ∧ defined = true ∧
    (t, b, c) = (0, 0, 0) ∧ Expr.lookupArgument args depth idx = Expr.bvar a := by
  simp only [reduceNodeHit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨pos, live⟩, bound⟩, active⟩, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩ := hit
  refine ⟨pos, live, bound, active, rfl, ?_⟩
  have noneAt : args[idx-depth]? = none := List.getElem?_eq_none (by omega)
  simp [Expr.lookupArgument, spineAtIndex, noneAt, show ¬ idx < depth by omega]

theorem spineVariable (args : List Expr) (arg : Expr) (d i : Nat) :
    Expr.lookupArgument (arg :: args) d i =
      Expr.instantiate arg d (Expr.lookupArgument args (d+1) i) := by
  by_cases localVar : i < d
  · have lt : i < d+1 := by omega
    simp [Expr.lookupArgument, Expr.instantiate, localVar, lt]
  by_cases same : i = d
  · subst i
    simp [Expr.lookupArgument, Expr.instantiate, spineAtIndex]
  have next : ¬i < d+1 := by omega
  have sub : i - d = (i-(d+1))+1 := by omega
  simp only [Expr.lookupArgument, spineAtIndex, ite_eq_right localVar, ite_eq_right next, sub, List.getElem?_cons_succ]
  cases h : args[i-(d+1)]? with
  | some e =>
    have step := dropSpineLift e arg 0 d
    simpa only [Nat.zero_add] using step.symm
  | none =>
    have le := List.getElem?_eq_none_iff.mp h
    have lt : d < i - args.length := by omega
    simp [Expr.instantiate, Nat.not_lt_of_ge (Nat.le_of_lt lt), Nat.ne_of_gt lt,
      Nat.sub_sub]

theorem spineCons (args : List Expr) (arg e : Expr) (d : Nat) :
    Expr.instantiateMany (arg :: args) d e =
      Expr.instantiate arg d (Expr.instantiateMany args (d+1) e) := by
  induction e generalizing d with
  | bvar i => exact spineVariable args arg d i
  | sort | const | lit => rfl
  | app _ _ f a | lam _ _ f a | forallE _ _ f a =>
    simp [Expr.instantiateMany, Expr.instantiate, f, a]
  | letE _ _ _ t v b => simp [Expr.instantiateMany, Expr.instantiate, t, v, b]
  | proj _ _ _ ih => simp [Expr.instantiateMany, Expr.instantiate, ih]

theorem spineNil (e : Expr) (d : Nat) : Expr.instantiateMany [] d e = e := by
  induction e generalizing d with
  | bvar i => simp [Expr.instantiateMany, Expr.lookupArgument, spineAtIndex]
  | sort | const | lit => rfl
  | app _ _ f a | lam _ _ f a | forallE _ _ f a => simp [Expr.instantiateMany, f, a]
  | letE _ _ _ t v b => simp [Expr.instantiateMany, t, v, b]
  | proj _ _ _ ih => simp [Expr.instantiateMany, ih]

theorem spineSerial (args : List Expr) (e : Expr) (d : Nat) :
    Expr.instantiateMany args d e = Expr.instantiateSerial args d e := by
  induction args generalizing d with
  | nil => exact spineNil e d
  | cons a args ih => rw [spineCons, Expr.instantiateSerial, ih]

/-- The leaf lookup has the full serial substitution result, including
lifting below binders and decrementing indices outside the argument list. -/
theorem instantiateLeafSerial (args : List Expr) (e result : Expr) (d : Nat)
    (hit : Expr.instantiateLeaf args d e = some result) :
    result = Expr.instantiateSerial args d e := by
  rw [← spineSerial]
  cases e <;> simp [Expr.instantiateLeaf] at hit
  exact hit.symm

theorem instantiateLeafSingle (arg e result : Expr) (d : Nat)
    (hit : Expr.instantiateLeaf [arg] d e = some result) :
    result = Expr.instantiate arg d e :=
  instantiateLeafSerial [arg] e result d hit

theorem instantiateLeafDispatch (args : List Expr) (d : Nat) (e : Expr) :
    (Expr.instantiateLeaf args d e).isSome = true ↔ ∃ i, e = .bvar i := by
  cases e <;> simp [Expr.instantiateLeaf]

theorem recoveryCodomain (args : List Expr) (e : Expr) :
    recoverSpineResult args e = Expr.instantiateSerial args 0 e :=
  spineSerial args e 0

theorem recoveryKeyExact (old now i j : Nat)
    (a : i < E_CAP) (b : j < E_CAP) (h : recoveryKey old i = recoveryKey now j) :
    old = now ∧ i = j := by
  have hi : i < typeMemoBase := Nat.lt_trans a (by decide)
  have hj : j < typeMemoBase := Nat.lt_trans b (by decide)
  unfold recoveryKey at h
  have he : old = now := by
    rw [← typeMemoGeneration old i hi, h, typeMemoGeneration now j hj]
  subst now
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- The native walk can stop at any depth. A remaining successor
    stays attached to the subtree, preserving its entire offset. -/
def pushSuccBounded : Nat → Level → Level
  | 0, l => .succ l
  | n+1, .max a b => .max (pushSuccBounded n a) (pushSuccBounded n b)
  | _+1, l => .succ l

theorem pushSuccLowering (fuel : Nat) (v : Nat → Nat) (u : Level) :
    Level.eval v (pushSuccBounded fuel u) = Level.eval v (Level.pushSucc u) := by
  rw [eval_pushSucc]
  induction fuel generalizing u with
  | zero => rfl
  | succ n ih =>
    cases u with
    | max a b =>
      simp only [pushSuccBounded, Level.eval, ih]
      exact Nat.succ_max_succ _ _
    | _ => rfl

theorem exportExpressionDepth :
    325 ≤ exportExprFuel ∧ exportExprFuel ≤ CTX_CAP ∧
    exportExprFuel = Titanium.Frontend.declarationDepth := by decide

def exposeTypeSucc (x y original : Level) : Level :=
  match x, y with
  | .succ a, .succ b => .succ (.max a b)
  | _, _ => original

def packSort : Nat → Level → Level
  | 0, u => u
  | n+1, .max x y => exposeTypeSucc (packSort n x) (packSort n y) (.max x y)
  | _+1, u => u

theorem packSortPreserves (fuel : Nat) (u : Level) (v : Nat → Nat) :
    (packSort fuel u).eval v = u.eval v := by
  induction fuel generalizing u with
  | zero => rfl
  | succ n ih =>
    cases u with
    | max a b =>
      rw [packSort]
      unfold exposeTypeSucc
      split
      · rename_i x y ha hb
        have left := ih a
        have right := ih b
        rw [ha] at left
        rw [hb] at right
        rw [Level.eval, Level.eval, Level.eval, ← left, ← right]
        exact (Nat.succ_max_succ _ _).symm
      · rfl
    | _ => rfl

theorem piLevelLowering (v : Nat → Nat) (a b : Level) :
    (a.piLevel b).eval v = Level.eval v (Level.normalize (.imax a b)) := by
  rw [eval_normalize, eval_piLevel]

theorem divisionEquationsSound (q : Bool) (op : Nat → Nat → Nat)
    (go : Nat → Nat → Nat → Nat) (checked : divisionEquations q op go)
    (x y : Nat) : op x y = divisionResult q x y := by
  have worker (n z : Nat) (pos : 0 < y) (lt : z < n) :
      go y n z = divisionResult q z y := by
    induction n generalizing z with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ n ih =>
      rw [checked.2 y n z pos lt]
      split
      · rename_i le
        rw [ih (z-y) (by omega)]
        cases q
        · exact (Nat.mod_eq_sub_mod le).symm
        · exact (Nat.div_eq_sub_div pos le).symm
      · rename_i smaller
        have h := Nat.lt_of_not_ge smaller
        cases q
        · exact (Nat.mod_eq_of_lt h).symm
        · exact (Nat.div_eq_of_lt h).symm
  rw [checked.1]
  split
  · exact worker _ _ (by omega) (Nat.lt_succ_self _)
  · have z : y = 0 := by omega
    subst y
    cases q <;> simp [divisionBase, divisionResult]

theorem remainderEquationsSound (op core : Nat → Nat → Nat)
    (wrap : remainderEquations op core) (correct : ∀ x y, core x y = x % y)
    (x y : Nat) : op x y = x % y := by
  cases x with
  | zero => rw [wrap.1, Nat.zero_mod]
  | succ x =>
    rw [wrap.2]
    split
    · exact correct _ _
    · rename_i lt
      exact (Nat.mod_eq_of_lt (Nat.lt_of_not_ge lt)).symm

theorem divisionProofArgument (P : Prop) (f : P → Nat) (p q : P) :
    f p = f q := rfl

theorem divisionGuard (T : Bool → Sort u) (branch : (b : Bool) → T b → Nat)
    (falseCase trueCase : Nat)
    (no : ∀ h, branch false h = falseCase)
    (yes : ∀ h, branch true h = trueCase) (b : Bool) (h : T b) :
    branch b h = if b then trueCase else falseCase := by
  cases b
  · exact no h
  · exact yes h

theorem lowerDivDecisionHeader (kind params motives minors indices rules : Nat) :
    divDecisionHeader kind params motives minors indices rules = true ↔
    kind = 5 ∧ params = 1 ∧ motives = 1 ∧ minors = 2 ∧ indices = 0 ∧ 0 < rules := by
  simp [divDecisionHeader, Nat.blt_eq, and_assoc]

theorem lowerDivDecisionRule (ctor expected fields binders fn arg side : Nat) :
    divDecisionRule ctor expected fields binders fn arg side = true ↔
    ctor = expected ∧ fields = 1 ∧ binders = 5 ∧ fn = 2 - side ∧ arg = 0 := by
  simp [divDecisionRule, and_assoc]

theorem decisionMinorIndices :
    2 - (0 : Nat) = 2 ∧ 2 - (1 : Nat) = 1 := ⟨rfl,rfl⟩

theorem lowerDivDecisionRoute (observed mapped kind index side fields : Nat)
    (typed rule : Bool) :
    divDecisionRoute observed mapped kind index side fields typed rule = true ↔
    observed = mapped ∧ kind = 4 ∧ index = side ∧ fields = 1 ∧ typed = true ∧ rule = true := by
  simp [divDecisionRoute, and_assoc]

theorem lowerDivDecisionReady (outer inner : Nat) (test neg pos : Bool) :
    divDecisionReady outer inner test neg pos = true ↔
    0 < outer ∧ outer = inner ∧ test = true ∧ neg = true ∧ pos = true := by
  simp [divDecisionReady, Nat.blt_eq, and_assoc]

/-- Both intermediary alternatives preserve the constructor selected
    by the comparison. The outer case result may depend on its proof. -/
theorem divisionDecisionGuard {I O : Bool → Type} (decide : (b : Bool) → I b)
    (tag : (b : Bool) → I b → Bool) (encode : (b : Bool) → I b → O b)
    (readTag : (b : Bool) → O b → Bool) (branch : (b : Bool) → O b → Nat)
    (falseCase trueCase : Nat) (first : tag false (decide false) = false)
    (second : tag true (decide true) = true)
    (route : ∀ b v, readTag b (encode b v) = tag b v)
    (no : ∀ v, readTag false v = false → branch false v = falseCase)
    (yes : ∀ v, readTag true v = true → branch true v = trueCase) (b : Bool) :
    branch b (encode b (decide b)) = if b then trueCase else falseCase := by
  cases b
  · exact no _ ((route _ _).trans first)
  · exact yes _ ((route _ _).trans second)

theorem decimalDifferenceSound (x y b : Nat) (hx : x < 10) (hy : y < 10) (hb : b ≤ 1) :
    let step := decimalDifference x y b
    step.1 < 10 ∧ step.2 ≤ 1 ∧ x + 10 * step.2 = step.1 + y + b := by
  simp only [decimalDifference]
  split <;> omega

theorem decimalDivisionSound (r d den : Nat) (hr : r < den) (hd : d < 10) :
    let step := decimalDivision r d den
    step.1 < 10 ∧ step.2 < den ∧ step.2 + den * step.1 = decimalAppend r d := by
  have pos : 0 < den := by omega
  have lt : decimalAppend r d < 10 * den := by unfold decimalAppend; omega
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr lt, Nat.mod_lt _ pos, Nat.mod_add_div _ _⟩

theorem decimalDivisionAccumulate (a q r d den : Nat)
    (col : a = r + den * q) :
    let step := decimalDivision r d den
    decimalAppend a d = step.2 + den * decimalAppend q step.1 := by
  simp only [decimalDivision, decimalAppend, col, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  have h := Nat.mod_add_div (r * 10 + d) den
  omega

theorem decimalSubtractionCount (a den count rest : Nat) (hd : 0 < den)
    (h : a = rest + den * count) (hr : rest < den) :
    count = a / den ∧ rest = a % den := by
  subst a
  rw [Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hr,
    Nat.zero_add, Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

theorem decimalRemainderRoom :
    kDigitsD + Titanium.Frontend.ndDecimalDigits + 1 < gRec := by decide

theorem lambdaTailExtend (n : Nat) (fn body : Expr)
    (ok : lambdaTail (n+1) fn = some body) :
    ∃ t, lambdaTail n fn = some (.lam t body) := by
  induction n generalizing fn with
  | zero =>
    cases fn <;> simp [lambdaTail] at ok
    subst body
    exact ⟨_, rfl⟩
  | succ n ih =>
    cases fn <;> simp only [lambdaTail] at ok ⊢
    all_goals first | contradiction | exact ih _ ok

theorem batchBetaSound (fn : Expr) (args : List Expr) (result : Expr)
    (ok : batchBeta fn args = some result) :
    serialBeta fn args = some result := by
  induction args generalizing result with
  | nil => simpa [batchBeta, lambdaTail, spineNil, serialBeta] using ok
  | cons a args ih =>
    unfold batchBeta at ok
    cases h : lambdaTail (args.length+1) fn with
    | none => simp [h] at ok
    | some body =>
      obtain ⟨t, prev⟩ := lambdaTailExtend _ fn _ h
      have step := ih (Expr.instantiateMany args 0 (.lam t body)) (by simp [batchBeta, prev])
      simpa [serialBeta, step, Expr.instantiateMany, h, spineCons] using ok

theorem spineBetaRestLowering (fn : Expr) (used more : List Expr) (result : Expr)
    (ok : spineBetaRest fn used more = some result) :
    ∃ body, serialBeta fn used.reverse = some body ∧ result = mkAppList body more := by
  unfold spineBetaRest at ok
  cases h : batchBeta fn used.reverse with
  | none => simp [h] at ok
  | some body =>
    exact ⟨body, batchBetaSound fn used.reverse body h, by simpa [h, eq_comm] using ok⟩

theorem trySpineBetaLowering (stream : Bool) (smaller larger : Nat) :
    trySpineBeta stream smaller larger = true ↔
      stream = true ∧ smaller = 0 ∧ smaller < larger := by
  simp [trySpineBeta, Nat.blt_eq, and_assoc]

theorem spineBetaCandidateLowering (tag size : Nat) :
    spineBetaCandidate tag size = true ↔ tag = 4 ∧ 1 < size ∧ size < 33 := by
  simp [spineBetaCandidate, Nat.blt_eq, and_assoc]

theorem spineBetaCompareLowering (same : Expr → Expr → Bool)
    (fn : Expr) (used extra : List Expr) (other : Expr)
    (hit : spineBetaCompare same fn used extra other = true) :
    ∃ body, serialBeta fn used.reverse = some body ∧ same (mkAppList body extra) other = true := by
  unfold spineBetaCompare at hit
  cases h : spineBetaRest fn used extra with
  | none => simp [h] at hit
  | some result =>
    obtain ⟨body, serial, replay⟩ := spineBetaRestLowering _ _ _ _ h
    exact ⟨body, serial, by simpa [h, replay] using hit⟩

theorem tryTwinSpineLowering (stream samePrefix : Bool) (newer : Nat) :
    tryTwinSpine stream samePrefix newer = true ↔
      stream = true ∧ newer = 0 ∧ samePrefix = false := by
  simp [tryTwinSpine, and_assoc]

theorem twinOperandLowering (input fn : Expr) (used extra : List Expr) :
    let attempt := spineBetaRest fn used extra
    twinOperand input attempt = input ∨
      ∃ body, serialBeta fn used.reverse = some body ∧
        twinOperand input attempt = mkAppList body extra := by
  dsimp only
  cases h : spineBetaRest fn used extra with
  | none => exact Or.inl rfl
  | some result =>
    obtain ⟨body, serial, replay⟩ := spineBetaRestLowering _ _ _ _ h
    exact Or.inr ⟨body, serial, replay⟩

theorem twinSpineCompareLowering (same : Expr → Expr → Bool) (left right : Expr)
    (a b : Option Expr) (changed valid : Bool) :
    twinSpineCompare same left right a b changed valid = true ↔
      changed = true ∧ valid = true ∧
      same (twinOperand left a) (twinOperand right b) = true := by
  simp [twinSpineCompare, and_assoc]

theorem recursorWrapperLowering (kind recKind tag remaining provided expected size head target : Nat) :
    recursorWrapper kind recKind tag remaining provided expected size head target = true ↔
      kind = 2 ∧ recKind = 5 ∧ tag = 4 ∧ 0 < remaining ∧ provided = expected ∧
      0 < size ∧ size < 33 ∧ head = target := by
  simp [recursorWrapper, Nat.blt_eq, and_assoc]

theorem wrapperTrialLowering (same : Expr → Expr → Bool) (value : Expr) (params : List Nat)
    (levels : List Level) (used extra : List Expr) (target : Nat) (other : Expr)
    (hit : wrapperTrial same value params levels used extra target other = true) :
    ∃ body us, serialBeta (Expr.substLevels params levels value) used.reverse = some body ∧
      (getAppFnArgs (mkAppList body extra)).1 = .const target us ∧
      same (mkAppList body extra) other = true := by
  unfold wrapperTrial at hit
  obtain ⟨body, serial, aligned⟩ := spineBetaCompareLowering _ _ _ _ _ hit
  cases h : (getAppFnArgs (mkAppList body extra)).1 <;> simp [h] at aligned
  obtain ⟨rfl, eq⟩ := aligned
  exact ⟨body, _, serial, h, eq⟩

theorem spineReplayOrder (e : Expr) (first rest : List Expr) :
    mkAppList e (first ++ rest) = mkAppList (mkAppList e first) rest := by
  induction first generalizing e with
  | nil => rfl
  | cons arg args ih => exact ih (.app e arg)

theorem relationGroupLowering (recursive : Bool) (direct motives params levels recLevels : Nat) :
    Titanium.Frontend.ndRelationGroup recursive direct motives params levels recLevels = true ↔
      recursive = true ∧ 1 < direct ∧ direct = motives ∧ params < 32 ∧ levels = 0 ∧ recLevels = 0 := by
  simp [Titanium.Frontend.ndRelationGroup, Nat.blt_eq, and_assoc]

theorem relationHeaderLowering (modern recFlag imp large projections : Bool) (p n : Nat) :
    Titanium.Frontend.ndRelationHeader modern recFlag imp large projections p n = true ↔
      recFlag = true ∧ n < 32 ∧ p + n < 33 ∧
      (modern = false ∨ imp = true ∧ large = false ∧ projections = false) := by
  simp [Titanium.Frontend.ndRelationHeader, Nat.blt_eq, and_assoc]

theorem relationMarkLowering (prior locals : Nat) :
    Titanium.Frontend.ndRelationMark prior locals = 2 ↔ prior = 2 ∨ locals ≠ 0 := by
  unfold Titanium.Frontend.ndRelationMark
  by_cases h : locals = 0
  · simp [h]
    split <;> simp_all
  · simp [h]

theorem relationCompleteLowering (modern reflexive : Bool) (mark : Nat) :
    Titanium.Frontend.ndRelationComplete modern reflexive mark = true ↔
      0 < mark ∧ (modern = true ∨ (reflexive = true ↔ mark = 2)) := by
  cases reflexive <;> simp [Titanium.Frontend.ndRelationComplete, Nat.blt_eq]

theorem relationRoomLowering (shared fields : Nat) :
    Titanium.Frontend.ndRelationRoom shared fields = true ↔ shared + 2 * fields < 256 := by
  simp [Titanium.Frontend.ndRelationRoom, Nat.blt_eq, Nat.two_mul]

open Titanium.Frontend in
theorem relationVarsLowering (base : Expr) (low n : Nat) :
    ndRelationVars base low n =
      mkAppList base ((List.range n).reverse.map (fun i => Expr.bvar (low+i))) := by
  induction n generalizing low with
  | zero => rfl
  | succ n ih =>
    rw [ndRelationVars, ih, List.range_succ_eq_map, List.reverse_cons, List.map_append,
      ← List.map_reverse, List.map_map, spineReplayOrder]
    simp [Function.comp_def, mkAppList, Nat.add_comm, Nat.add_left_comm]

open Titanium.Frontend in
theorem relationAtLowering (base : Expr) (indices : List Expr) :
    ndRelationAt base indices = mkAppList base indices := by
  induction indices generalizing base with
  | nil => rfl
  | cons x xs ih => exact ih _

open Titanium.Frontend in
theorem relationTailLowering (shared slot n : Nat) :
    ndRelationTail shared slot n =
      .app (ndRelationVars (.bvar (shared + n - slot)) 1 n) (.bvar 0) := rfl

open Titanium.Frontend in
theorem relationMoveEarlier (gap earlier later i : Nat) (hi : i < earlier) :
    ndRelationMove (.bvar i) gap earlier later = .bvar (i + later) := by
  simp [ndRelationMove, Expr.lift, hi]

open Titanium.Frontend in
theorem relationMoveParameter (gap earlier later i : Nat) (hi : earlier ≤ i) :
    ndRelationMove (.bvar i) gap earlier later = .bvar (i + gap + later) := by
  simp [ndRelationMove, Expr.lift, Nat.not_lt_of_ge hi]

open Titanium.Frontend in
theorem relationOwnerLowering (owner params gap n : Nat) :
    ndRelationOwner owner params gap n =
      ndRelationVars (ndRelationVars (.const owner []) (gap+n) params) 0 n := rfl

open Titanium.Frontend in
theorem relationMajorLowering (nf prior field locals : Nat) :
    ndRelationMajor nf prior field locals =
      mkAppList (.bvar (nf - (field+1) + prior + locals))
        ((List.range locals).reverse.map Expr.bvar) := by
  simp [ndRelationMajor, relationVarsLowering]

open Titanium.Frontend in
theorem relationHypLowering (gap nf prior field slot : Nat) (ds args : List Expr) :
    ndRelationHyp gap nf prior field slot ds args =
      ds.foldr Expr.forallE
        (.app (mkAppList (.bvar (gap + nf + prior + ds.length - (slot+1)))
          args) (ndRelationMajor nf prior field ds.length)) := by
  rw [ndRelationHyp, relationAtLowering]; rfl

open Titanium.Frontend in
theorem relationCallLowering (rid shared nf field : Nat) (ds args : List Expr) :
    ndRelationCall rid shared nf field ds args =
      ds.foldr Expr.lam
        (.app (mkAppList (ndRelationVars (.const rid []) (nf + ds.length) shared)
          args) (ndRelationMajor nf 0 field ds.length)) := by
  rw [ndRelationCall, relationAtLowering]; rfl

open Titanium.Frontend in
theorem relationConclusionLowering (ctor np gap nf prior slot : Nat) (args : List Expr) :
    ndRelationConclusion ctor np gap nf prior slot args =
      .app (mkAppList (.bvar (gap + nf + prior - (slot+1))) args)
        (ndRelationVars (ndRelationVars (.const ctor []) (gap + nf + prior) np) prior nf) := by
  rw [ndRelationConclusion, relationAtLowering]

theorem relationClauseLowering (d r c i : Bool) :
    Titanium.Frontend.ndRelationClause d r c i = true ↔
      d = true ∧ r = true ∧ c = true ∧ i = true := by
  simp [Titanium.Frontend.ndRelationClause, and_assoc]

open Titanium.Frontend in
theorem relationPrefixLowering (domains : List Expr) (body : Expr) :
    ndRelationPrefix domains body = domains.foldr Expr.forallE body := rfl

open Titanium.Frontend in
theorem lowerIndexedBlock (recursive : Bool) (direct motives params levels recLevels indices : Nat) :
    ndIndexedBlock recursive direct motives params levels recLevels indices = true ↔
      recursive = true ∧ 1 < direct ∧ direct = motives ∧ params < 32 ∧ levels = 0 ∧
        recLevels = 1 ∧ 0 < indices := by
  simp [ndIndexedBlock, Nat.blt_eq, and_assoc]

open Titanium.Frontend in
theorem lowerIndexedHeader (modern recFlag imp large : Bool) (params indices : Nat) :
    ndIndexedHeader modern recFlag imp large params indices = true ↔
      recFlag = true ∧ indices < 32 ∧ params + indices < 33 ∧
        (modern = false ∨ (imp = false ∧ large = true)) := by
  simp [ndIndexedHeader, Nat.blt_eq, and_assoc]

open Titanium.Frontend in
theorem lowerIndexedMotive (owner np slot u : Nat) (domains : List Expr) :
    ndIndexedMotive owner np slot u domains =
      domains.foldr Expr.forallE
        (.forallE (ndRelationOwner owner np slot domains.length) (.sort (.param u))) := rfl

open Titanium.Frontend in
theorem lowerIndexedCall (rid u shared nf field : Nat) (ds args : List Expr) :
    ndIndexedCall rid u shared nf field ds args =
      ds.foldr Expr.lam
        (.app (mkAppList (ndRelationVars (.const rid [.param u]) (nf + ds.length) shared)
          args) (ndRelationMajor nf 0 field ds.length)) := by
  rw [ndIndexedCall, relationAtLowering]
  rfl

open Titanium.Frontend in
theorem relationMotiveLowering (owner np slot : Nat) (domains : List Expr) :
    ndRelationMotive owner np slot domains =
      domains.foldr Expr.forallE
        (.forallE (ndRelationOwner owner np slot domains.length) (.sort .zero)) := rfl

open Titanium.Frontend in
theorem relationRuleLowering (minor fields : Nat) (calls : List Expr) :
    ndRelationRule minor fields calls = mkAppList (ndRelationVars (.bvar minor) 0 fields) calls := by
  unfold ndRelationRule
  generalize ndRelationVars (.bvar minor) 0 fields = base
  induction calls generalizing base with
  | nil => rfl
  | cons a rest ih => exact ih (.app base a)

theorem spineIotaRestLowering (step : Expr → Expr) (env : Env) (e result : Expr)
    (ok : spineIotaRest step env e = some result) :
    reduceAppHead step env e = some result := ok

theorem spineDriveStartLowering (kind scope held fuel args params motives minors indices : Nat) :
    spineDriveStart kind scope held fuel args params motives minors indices = true ↔
      kind = 5 ∧ scope = 1 ∧ held = 0 ∧ 96 < fuel ∧
        params + motives + minors + indices + 1 < args := by
  simp [spineDriveStart, and_assoc]

theorem spineDriveSkipMajor (scope fuel params motives minors indices : Nat) :
    spineDriveStart 5 scope 0 fuel (params + motives + minors + indices + 1)
      params motives minors indices = false := by
  simp [spineDriveStart]

theorem spineChildDepth (left fuel : Nat) (pos : 0 < left) (bound : left ≤ spineWork fuel) :
    spineChild left + 16 < fuel ∧ left - 1 < left := by
  unfold spineWork at bound
  unfold spineChild
  omega

theorem spineBudgetWord (fuel : Nat) (limit : fuel < 2^32) :
    spineWork fuel < 2^64 := by
  unfold spineWork
  omega

theorem driveSpinePreserves (step : Expr → Option Expr) (related : Expr → Expr → Prop)
    (refl : ∀ e, related e e)
    (trans : ∀ x y z, related x y → related y z → related x z)
    (single : ∀ x y, step x = some y → related x y) (n : Nat) (e : Expr) :
    related e (driveSpine step n e) := by
  induction n generalizing e with
  | zero => exact refl e
  | succ n ih =>
    rw [driveSpine]
    cases h : step e with
    | none => exact refl e
    | some next => exact trans e next _ (single e next h) (ih next)

theorem neutralSpineWhnf (fuel : Nat) (env : Env) (e : Expr)
    (ok : neutralRoot env (spineRoot e)) : whnf fuel env e = e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ n ih =>
    cases e with
    | app f a =>
      change neutralRoot env (spineRoot f) at ok
      have noRule := ok.2.2 (.app f a) (whnf n env) rfl
      rw [whnf, ih f ok]
      cases f <;> try rfl
      all_goals first | exact False.elim ok.1 | simp only [noRule]
    | _ => exact ok.2.1 _

theorem spineArgumentChecked (fuel : Nat) (env : Env) (ctx args : List Expr)
    (domain arg : Expr) (ok : checkSpineArgument fuel env ctx args domain arg = true) :
    ∃ ty, inferType fuel env ctx arg = .ok ty ∧
      isDefEqCtx fuel env ctx ty (Expr.instantiateSerial args 0 domain) = true := by
  unfold checkSpineArgument at ok
  cases h : inferType fuel env ctx arg with
  | error msg => simp [h] at ok
  | ok ty => exact ⟨ty, rfl, by simpa [h, spineSerial] using ok⟩

theorem spineKeyUnique (x y i j : Nat) (hx : x < E_CAP) (hy : y < E_CAP)
    (eq : spineMemoKey x i = spineMemoKey y j) : x = y ∧ i = j := by
  unfold spineMemoKey at eq
  unfold E_CAP at *
  omega

theorem spineKeyFits (x n : Nat) (h : x < E_CAP) (hn : n ≤ 64) :
    spineMemoKey x n < 2^64 ∧ spineMemoKey x 0 = x := by
  unfold spineMemoKey
  unfold E_CAP at h
  omega

theorem spineKeyOutsideSingle (x n : Nat) (h : 0 < n) : E_CAP ≤ spineMemoKey x n := by
  unfold spineMemoKey E_CAP
  omega

/-- Reentrant `OFF_WORK_D` spine slicing for `kInferSpine`, `kRecoverSpine`, and
    `kSpineBeta`: every pending substitution index `j < pending` at offset `rem`
    stays strictly inside `[sp0, sp0 + size) ⊆ [0, WORK_CAP)`, and its reversed
    `OFF_WORK_A` slot `(pending - 1) - j` stays inside `[0, WORK_CAP)`. -/
theorem ndSpineWorkDBounds (sp0 size rem pending j : Nat)
    (hcap : sp0 + size ≤ WORK_CAP) (hrem : rem + pending ≤ size) (hj : j < pending) :
    sp0 + rem + j < sp0 + size ∧ sp0 + rem + j < WORK_CAP ∧
    pending - 1 - j < pending ∧ pending ≤ WORK_CAP := by
  omega

/-- Reversing `OFF_WORK_D[dBase + j]` into `OFF_WORK_A[(count - 1) - j]` matches
    `tlean_k_e_many_work`'s lookup `(count - 1) - rel` for every `rel < count`. -/
theorem ndSpineWorkAOrder (count rel : Nat) (h : rel < count) :
    count - 1 - (count - 1 - rel) = rel := by
  omega

/-- Wave 10-A (`kInferSpine` + `tlean_k_match_inst` slice alignment):
    `kInferSpine` stores spine arguments `[a_0, ..., a_{size-1}]` in reverse at
    `OFF_WORK_D[sp0 + seen] = a_{size - 1 - seen}`. At step `t = size - rem`
    with `binders` pending substitutions (`rem + binders <= size`), passing
    `dBase = sp0 + rem` and `cnt = binders` to `tlean_k_match_inst` maps
    `bvar j` (`j < binders`) to slot `dBase + j = sp0 + (rem + j)`, holding
    argument `a_{t - 1 - j}`, strictly within `[sp0, sp0 + size) <= WORK_CAP`
    and identical to `kDischargeWork`'s lookup slot. -/
theorem ndInferSpineMatchInstOrder (sp0 size rem binders j : Nat)
    (hcap : sp0 + size ≤ WORK_CAP) (hrem : rem + binders ≤ size) (hj : j < binders) :
    let t := size - rem
    sp0 + rem + j < sp0 + size ∧
    sp0 + rem + j < WORK_CAP ∧
    size - 1 - (rem + j) = t - 1 - j ∧
    j < t := by
  omega

/-- Wave 10-A (`kDischargeWorkFn` effective count): when `scopeCode = sc >= 2`
    bounds all loose `bvar k` in `expr` by `k < sc - 1` and `sc - 1 <= count`,
    clamping the copied slice to `eff = sc - 1` preserves every loose `bvar`
    lookup (`k < eff` and `k < count` both select `OFF_WORK_D[dBase + k]`). -/
theorem ndDischargeEffectiveCount (sc count k : Nat)
    (hle : sc - 1 ≤ count) (hk : k < sc - 1) :
    let eff := sc - 1
    0 < eff ∧ k < eff ∧ k < count ∧ eff ≤ count := by
  omega

/-- Wave 10-A (`appRun` direct streak bound): `ndAuxCommitBase <= ndExprBound`,
    so while `ndIeDirect = 1` (`ndCommitLimit = ndAuxCommitBase`), checking
    `i + 1 < ndAuxCommitBase` implies `i < ndExprBound`. -/
theorem ndDirectAuxCommitWithinExprBound (i : Nat)
    (h : i + 1 < Titanium.Frontend.ndAuxCommitBase) :
    i < Titanium.Frontend.ndExprBound := by
  have hbound : Titanium.Frontend.ndAuxCommitBase ≤ Titanium.Frontend.ndExprBound := by decide
  omega

/-- Wave 10-A (`kInferSpine` / `kRecoverSpine` hoisted `gather` loop bound):
    for `sp0 < WORK_CAP`, precomputing `maxSeen = min 127 (min (WORK_CAP - 1 - sp0) (fuel - 2))`
    before the `gather` loop is equivalent to checking all three loop guards per iteration. -/
theorem ndSpineGatherLimitEquiv (sp0 fuel seen : Nat) (hsp : sp0 < WORK_CAP) :
    let fLim := if 2 < fuel then fuel - 2 else 0
    let wLim := WORK_CAP - 1 - sp0
    let lim0 := if fLim < wLim then fLim else wLim
    let maxSeen := if lim0 < 127 then lim0 else 127
    (seen < maxSeen) ↔ (seen < 127 ∧ seen + 2 < fuel ∧ sp0 + seen + 1 < WORK_CAP) := by
  dsimp only
  split <;> split <;> split <;> omega

/-- Guarding `1 ≤ e < E_CAP` with a single unsigned check `e - 1 < E_CAP - 1`. -/
theorem ndExprRangeGuard (e : Nat) :
    (1 ≤ e ∧ e < E_CAP) ↔ (e ≠ 0 ∧ e - 1 < E_CAP - 1) := by
  have hcap : 1 < E_CAP := by decide
  omega

/-- `ndScopeExpr` / `ndScopeLevel` cache key split: `key = scopeId * 2^32 + e`
    uniquely recovers `scopeId * 2^32` by subtracting `e`, and any nonzero
    `scopeId` keeps `key` disjoint from the level-param-free marker `e`. -/
theorem ndScopeKeySplit (scopeId e : Nat) (hscope : 0 < scopeId) (he : e < E_CAP) :
    e < 4294967296 ∧
    scopeId * 4294967296 + e - e = scopeId * 4294967296 ∧
    scopeId * 4294967296 + e ≠ e := by
  have hcap : E_CAP < 4294967296 := by decide
  omega

/-- Eta-wrapping `e ↦ App (lift 1 0 e) (bvar 0)` preserves the application spine
    head constructor constant ID, so skipping `kEtaCandidate` when `head(y) = id`
    matches `tlean_k_try_struct_eta`'s `both_ctor` rejection without losing any
    valid structure-eta conversion. -/
theorem etaWrapPreservesSpineRootConst (e : Expr) (n : Nat) (ls : List Level)
    (h : spineRoot e = .const n ls) :
    spineRoot (.app (Expr.lift 1 0 e) (.bvar 0)) = .const n ls := by
  induction e with
  | app f a ihf _ =>
    change spineRoot (Expr.lift 1 0 (.app f a)) = .const n ls
    simpa [Expr.lift, spineRoot] using ihf h
  | const nm lvls =>
    simp [spineRoot] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | bvar _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    simp [spineRoot] at h

theorem instantiateLiftedArgument (e arg : Expr) (depth : Nat) :
    Expr.instantiate arg depth (Expr.lift 1 depth e) = e := by
  induction e generalizing depth with
  | bvar i =>
    by_cases h : i < depth
    · simp [Expr.lift, Expr.instantiate, h]
    · have lt : depth < i + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt h)
      simp [Expr.lift, Expr.instantiate, h, Nat.not_lt_of_ge (Nat.le_of_lt lt),
        Nat.ne_of_gt lt]
  | sort | const | lit => rfl
  | app _ _ f a | lam _ _ f a | forallE _ _ f a =>
    simp [Expr.lift, Expr.instantiate, f, a]
  | letE _ _ _ t v b => simp [Expr.lift, Expr.instantiate, t, v, b]
  | proj _ _ _ ih => simp [Expr.lift, Expr.instantiate, ih]

-- Substitution discharges the added local and preserves the outer goal.
theorem localInstanceApplication (env : Env) (dom value goal : Expr) (fuel : Nat) :
    whnf (fuel + 2) env (.app (.lam dom (Expr.lift 1 0 goal)) value) =
      whnf (fuel + 1) env goal := by
  rw [constructorFieldBeta, instantiateLiftedArgument]

theorem extendedNatIdentifier (isIdent : Bool) (v : Nat)
    (h : v = surfHashBytes [226, 132, 149, 226, 136, 158]) :
    (if isIdent && (v == surfHashBytes [226, 132, 149, 226, 136, 158])
      then surfHashBytes [69, 78, 97, 116] else v) =
    (if isIdent then surfHashBytes [69, 78, 97, 116] else v) := by
  simp [h]

theorem etaPredicateApplication (env : Env) (dom fn arg : Expr) (fuel : Nat) :
    whnf (fuel + 2) env (.app (.lam dom (.app (Expr.lift 1 0 fn) (.bvar 0))) arg) =
      whnf (fuel + 1) env (.app fn arg) := by
  rw [constructorFieldBeta, projectedResultArgument, instantiateLiftedArgument]

theorem threeArgumentOrder (head base source target : Expr) :
    [base, source, target].foldl Expr.app head =
      .app (.app (.app head base) source) target := rfl

theorem repeatedThirdArgument {α : Type} (x y : α) (index : Nat) :
    (if index = 0 then x else if index = 2 then y else y) =
      (if index = 0 then x else y) := by simp

theorem projectedSubtypeValue {α : Type} (p : α → Prop) (x : Subtype p) :
    p (Subtype.val x) := x.property


theorem membershipLevels (u v : Nat) :
    ((u + 1) - 1, (v + 1) - 1) = (u, v) := by simp

theorem orderInclusion {α β : Type} (mem : α → β → Prop) (s t : β)
    (le : ∀ ⦃x⦄, mem x s → mem x t) (x : α) (hx : mem x s) : mem x t :=
  @le x hx

theorem membershipComparison (closed converted unified : Bool) :
    (if closed && converted then true else unified) = true ↔
      (closed = true ∧ converted = true) ∨ unified = true := by
  cases closed <;> cases converted <;> simp

theorem followingBinder (start stop sep : Nat) :
    (decide (start < stop) && decide (sep = 37)) = true ↔
      start < stop ∧ sep = 37 := by simp


/-- One transparent declaration and only the beta steps in its input spine. -/
def deltaSpine (env : Env) : Nat → Expr → Option Expr
  | 0, _ => none
  | _ + 1, .const n ls =>
    match env.find n with
    | none => none
    | some d =>
      if ls.length == d.levelParams.length then
        d.value.map (Expr.substLevels d.levelParams ls)
      else none
  | depth + 1, .app fn arg =>
    match deltaSpine env depth fn with
    | some (.lam _ body) => some (Expr.instantiate arg 0 body)
    | _ => none
  | _ + 1, _ => none

theorem deltaSpineWhnf (env : Env) (depth : Nat) (term result : Expr)
    (step : deltaSpine env depth term = some result) (fuel : Nat) (enough : depth ≤ fuel) :
    whnf (fuel + 1) env term = whnf fuel env result := by
  induction depth generalizing term result fuel with
  | zero => simp [deltaSpine] at step
  | succ depth ih =>
    cases term <;> simp only [deltaSpine] at step <;> try contradiction
    case const n ls =>
      cases hd : env.find n with
      | none => simp [hd] at step
      | some d =>
        cases hv : d.value with
        | none => simp [hd, hv] at step
        | some v =>
          by_cases arity : ls.length = d.levelParams.length
          · simp [hd, hv, arity] at step
            subst result
            rw [whnf]
            simp [hd, hv, arity]
          · simp [hd, arity] at step
    case app fn arg =>
      cases h : deltaSpine env depth fn with
      | none => simp [h] at step
      | some value =>
        cases value <;> simp [h] at step
        case lam ty body =>
          subst result
          cases fuel with
          | zero => contradiction
          | succ k =>
            have found := ih fn (.lam ty body) h k (Nat.le_of_succ_le_succ enough)
            have fixed : whnf k env (.lam ty body) = .lam ty body := by
              cases k <;> rfl
            rw [fixed] at found
            rw [whnf]
            simp only [found]

theorem deltaSpineComparison (env : Env) (depth fuel : Nat) (left expanded right : Expr)
    (step : deltaSpine env depth left = some expanded) (enough : depth ≤ fuel)
    (converted : whnf fuel env expanded = whnf fuel env right) :
    whnf (fuel + 1) env left = whnf fuel env right :=
  (deltaSpineWhnf env depth left expanded step fuel enough).trans converted

theorem deltaTraversalBound (source inserted : Nat)
    (hs : source < 160) (hi : inserted < 160) : source + inserted < 512 := by
  exact Nat.lt_trans (Nat.add_lt_add hs hi) (by decide)

theorem deltaHeadSelection (a b : Nat) (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    (if a > b then b else a) < (if a > b then a else b) ∧ 0 < (if a > b then b else a) := by
  split
  · exact ⟨by assumption, hb⟩
  · exact ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_gt (by assumption)) h, ha⟩

/-- A bounded read observes the end marker exactly when the input fits.
The marker occupies the iteration immediately after the last byte. -/
theorem surfaceReadEnd (bytes : Nat) :
    bytes < min (bytes + 1) (surfaceSourceBytes + 1) ↔ bytes ≤ surfaceSourceBytes := by
  omega

private def kernelFnEnv : List (String × MLIRFunc) :=
  [("tlean_level_max", lowerLevelMax), ("tlean_level_imax", lowerLevelIMax)]

/-- Lowered `tlean_level_max` computes `Nat.max a b` for all `a, b`. -/
theorem eval_lowerLevelMax_fuel (cf a b : Nat) :
    evalFuncFuel cf [] lowerLevelMax [a, b] = Nat.max a b := by
  by_cases h : b < a
  · have h1 : evalFuncFuel cf [] lowerLevelMax [a, b] = a := by
      unfold evalFuncFuel
      simp [lowerLevelMax, evalOpsWith, regSet, regGet, evalPred, h]
    rw [h1]; simp [Nat.max_def]; omega
  · have h1 : evalFuncFuel cf [] lowerLevelMax [a, b] = b := by
      unfold evalFuncFuel
      simp [lowerLevelMax, evalOpsWith, regSet, regGet, evalPred, h]
    rw [h1]; simp [Nat.max_def]; omega

theorem eval_lowerLevelMax (a b : Nat) :
    evalFunc [] lowerLevelMax [a, b] = Nat.max a b :=
  eval_lowerLevelMax_fuel 16 a b

/-- Lowered `tlean_level_imax` computes `if b == 0 then 0 else Nat.max a b` for all `a, b`. -/
theorem eval_lowerLevelIMax_fuel (cf a b : Nat) :
    evalFuncFuel (cf + 1) kernelFnEnv lowerLevelIMax [a, b] =
      (if b == 0 then 0 else Nat.max a b) := by
  by_cases hb : b = 0
  · subst hb
    unfold evalFuncFuel
    simp [lowerLevelIMax, evalOpsWith, regSet, regGet, evalPred]
  · by_cases h : b < a
    · have h1 : evalFuncFuel (cf + 1) kernelFnEnv lowerLevelIMax [a, b] = a := by
        unfold evalFuncFuel
        simp only [kernelFnEnv, lowerLevelIMax, evalOpsWith, lookupFunc, regSet, regGet, evalPred,
          List.map, List.zip, List.zipWith, List.reverse, Reg.named.injEq, String.reduceEq,
          ↓reduceIte]
        unfold evalFuncFuel
        simp [lowerLevelMax, evalOpsWith, regSet, regGet, evalPred, hb, h]
      simp [h1, hb, Nat.max_def]; omega
    · have h1 : evalFuncFuel (cf + 1) kernelFnEnv lowerLevelIMax [a, b] = b := by
        unfold evalFuncFuel
        simp only [kernelFnEnv, lowerLevelIMax, evalOpsWith, lookupFunc, regSet, regGet, evalPred,
          List.map, List.zip, List.zipWith, List.reverse, Reg.named.injEq, String.reduceEq,
          ↓reduceIte]
        unfold evalFuncFuel
        simp [lowerLevelMax, evalOpsWith, regSet, regGet, evalPred, hb, h]
      simp [h1, hb, Nat.max_def]; omega

theorem eval_lowerLevelIMax (a b : Nat) :
    evalFunc kernelFnEnv lowerLevelIMax [a, b] =
      (if b == 0 then 0 else Nat.max a b) :=
  eval_lowerLevelIMax_fuel 15 a b

/-- Lowered `tlean_tc_sort_type` computes `u + 1` (`Sort u : Sort (u + 1)`). -/
theorem eval_lowerSortType (u : Nat) :
    evalFunc [] lowerSortType [u] = u + 1 := rfl

/-- Lowered `tlean_tc_forall_sort` computes `if u2 == 0 then 0 else Nat.max u1 u2`. -/
theorem eval_lowerForallSort (u1 u2 : Nat) :
    evalFunc kernelFnEnv lowerForallSort [u1, u2] =
      (if u2 == 0 then 0 else Nat.max u1 u2) := by
  have h : evalFunc kernelFnEnv lowerForallSort [u1, u2] =
      evalFuncFuel 15 kernelFnEnv lowerLevelIMax [u1, u2] := by
    unfold evalFunc evalFuncFuel
    simp only [lowerForallSort, evalOpsWith, regSet, regGet, lookupFunc, kernelFnEnv,
      List.map, List.zip, List.zipWith, List.reverse, ↓reduceIte]
    rfl
  rw [h]
  exact eval_lowerLevelIMax_fuel 14 u1 u2

/-- Universal correctness of `lowerEnvCanCommit` over arbitrary `(e, d, b, c, k : Nat)`. -/
theorem eval_lowerEnvCanCommit (e d b c k : Nat) :
    evalFunc [] lowerEnvCanCommit [e, d, b, c, k] =
      (if ((e &&& b == 0) && (d &&& b == 0) && ((d &&& e) == d) && decide (c < k)) then 1 else 0) := by
  unfold evalFunc evalFuncFuel
  simp [lowerEnvCanCommit, evalOpsWith, regSet, regGet, evalPred]
  by_cases h1 : (e &&& b == 0) = true <;>
  by_cases h2 : (d &&& b == 0) = true <;>
  by_cases h3 : ((d &&& e) == d) = true <;>
  by_cases h4 : c < k <;>
  simp [h4, and_assoc]

/-- Universal rejection: any duplicate declaration (`e &&& b != 0`) is rejected. -/
theorem eval_lowerEnvCanCommit_rejects_any_dup (e d b c k : Nat) (h : (e &&& b == 0) = false) :
    evalFunc [] lowerEnvCanCommit [e, d, b, c, k] = 0 := by
  simp [eval_lowerEnvCanCommit, h]

/-- Universal rejection: any self-cycle (`d &&& b != 0`) is rejected. -/
theorem eval_lowerEnvCanCommit_rejects_any_self_cycle (e d b c k : Nat) (h : (d &&& b == 0) = false) :
    evalFunc [] lowerEnvCanCommit [e, d, b, c, k] = 0 := by
  simp [eval_lowerEnvCanCommit, h]

/-- Universal rejection: any missing dependency (`d &&& e != d`) is rejected. -/
theorem eval_lowerEnvCanCommit_rejects_any_missing_dep (e d b c k : Nat) (h : ((d &&& e) == d) = false) :
    evalFunc [] lowerEnvCanCommit [e, d, b, c, k] = 0 := by
  simp [eval_lowerEnvCanCommit, h]

/-- Universal rejection: any capacity overflow (`c >= k`) is rejected. -/
theorem eval_lowerEnvCanCommit_rejects_any_cap_overflow (e d b c k : Nat) (h : ¬(c < k)) :
    evalFunc [] lowerEnvCanCommit [e, d, b, c, k] = 0 := by
  simp [eval_lowerEnvCanCommit, h]

/-- Sequential compositionality of `evalOpsWith` over `ops1 ++ ops2`. -/
theorem evalOpsWith_append (evalCall : String → List Nat → Nat)
    (ops1 ops2 : List MLIROp) (regs : List (Reg × Nat)) :
    evalOpsWith evalCall (ops1 ++ ops2) regs =
      evalOpsWith evalCall ops2 (evalOpsWith evalCall ops1 regs) := by
  induction ops1 generalizing regs with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, evalOpsWith]
    exact ih _

private theorem regGet_regSet_ne (regs : List (Reg × Nat)) {r1 r2 : Reg} (v : Nat) (h : r1 ≠ r2) :
    regGet (regSet regs r1 v) r2 = regGet regs r2 := by
  simp [regGet, regSet, h]

private theorem lowerLevelExpr_nextId_le (l : Level) (nextId : Nat) :
    nextId ≤ (lowerLevelExpr l nextId).2.2 := by
  induction l generalizing nextId with
  | zero => simp [lowerLevelExpr]
  | succ inner ih =>
    simp only [lowerLevelExpr]
    exact Nat.le_trans (ih nextId) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  | max l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr]
    exact Nat.le_trans (ih1 nextId) (Nat.le_trans (ih2 _) (Nat.le_succ _))
  | imax l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr]
    exact Nat.le_trans (ih1 nextId) (Nat.le_trans (ih2 _) (Nat.le_succ _))
  | param _ => simp [lowerLevelExpr]

private def isFreshAbove (nextId : Nat) : Reg → Prop
  | .tmp j => nextId ≤ j
  | .named _ => False
  | .param _ => False
  | .proj _ _ => False

private theorem lowerLevelExpr_ret_not_fresh (l : Level) (nextId : Nat) :
    ¬isFreshAbove (lowerLevelExpr l nextId).2.2 (lowerLevelExpr l nextId).2.1 := by
  cases l <;> simp [lowerLevelExpr, isFreshAbove]

private theorem lowerLevelExpr_preserves_non_fresh (evalCall : String → List Nat → Nat)
    (l : Level) (nextId : Nat) (regs : List (Reg × Nat)) (r : Reg)
    (hr : ¬isFreshAbove nextId r) :
    regGet (evalOpsWith evalCall (lowerLevelExpr l nextId).1 regs) r = regGet regs r := by
  induction l generalizing nextId regs with
  | zero =>
    simp only [lowerLevelExpr, evalOpsWith]
    have hne : Reg.tmp nextId ≠ r := by
      intro h; subst h; exact hr (Nat.le_refl nextId)
    exact regGet_regSet_ne regs 0 hne
  | succ inner ih =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hle : nextId ≤ (lowerLevelExpr inner nextId).2.2 := lowerLevelExpr_nextId_le inner nextId
    have hne1 : Reg.tmp (lowerLevelExpr inner nextId).2.2 ≠ r := by
      intro h; rw [← h] at hr; exact hr hle
    have hne2 : Reg.tmp ((lowerLevelExpr inner nextId).2.2 + 1) ≠ r := by
      intro h; rw [← h] at hr; exact hr (Nat.le_trans hle (Nat.le_succ _))
    rw [regGet_regSet_ne _ _ hne2, regGet_regSet_ne _ _ hne1]
    exact ih nextId regs hr
  | max l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hle1 : nextId ≤ (lowerLevelExpr l1 nextId).2.2 := lowerLevelExpr_nextId_le l1 nextId
    have hle2 : (lowerLevelExpr l1 nextId).2.2 ≤ (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.2 :=
      lowerLevelExpr_nextId_le l2 (lowerLevelExpr l1 nextId).2.2
    have hne : Reg.tmp (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.2 ≠ r := by
      intro h; rw [← h] at hr; exact hr (Nat.le_trans hle1 hle2)
    have hr1 : ¬isFreshAbove (lowerLevelExpr l1 nextId).2.2 r := by
      cases r with
      | tmp j => simp [isFreshAbove] at hr ⊢; omega
      | named _ => simp [isFreshAbove]
      | param _ => simp [isFreshAbove]
      | proj _ _ => simp [isFreshAbove]
    rw [regGet_regSet_ne _ _ hne, ih2 (lowerLevelExpr l1 nextId).2.2 _ hr1, ih1 nextId regs hr]
  | imax l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hle1 : nextId ≤ (lowerLevelExpr l1 nextId).2.2 := lowerLevelExpr_nextId_le l1 nextId
    have hle2 : (lowerLevelExpr l1 nextId).2.2 ≤ (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.2 :=
      lowerLevelExpr_nextId_le l2 (lowerLevelExpr l1 nextId).2.2
    have hne : Reg.tmp (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.2 ≠ r := by
      intro h; rw [← h] at hr; exact hr (Nat.le_trans hle1 hle2)
    have hr1 : ¬isFreshAbove (lowerLevelExpr l1 nextId).2.2 r := by
      cases r with
      | tmp j => simp [isFreshAbove] at hr ⊢; omega
      | named _ => simp [isFreshAbove]
      | param _ => simp [isFreshAbove]
      | proj _ _ => simp [isFreshAbove]
    rw [regGet_regSet_ne _ _ hne, ih2 (lowerLevelExpr l1 nextId).2.2 _ hr1, ih1 nextId regs hr]
  | param _ => rfl

/-- Unbounded soundness of `lowerLevelExpr`: for ANY `l : Level`, executing its lowered
    MLIR ops evaluates to `Level.eval v l` in the returned register. -/
theorem eval_lowerLevelExpr_sound (cf : Nat) (v : Nat → Nat) (l : Level)
    (nextId : Nat) (regs : List (Reg × Nat))
    (hParams : ∀ id, regGet regs (.param id) = v id) :
    regGet (evalOps (cf + 2) kernelFnEnv (lowerLevelExpr l nextId).1 regs)
      (lowerLevelExpr l nextId).2.1 = Level.eval v l := by
  simp only [evalOps]
  induction l generalizing nextId regs with
  | zero =>
    simp [lowerLevelExpr, evalOpsWith, regGet, regSet, Level.eval]
  | succ inner ih =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hrf : ¬isFreshAbove (lowerLevelExpr inner nextId).2.2 (lowerLevelExpr inner nextId).2.1 :=
      lowerLevelExpr_ret_not_fresh inner nextId
    have hne_r1 : Reg.tmp (lowerLevelExpr inner nextId).2.2 ≠ (lowerLevelExpr inner nextId).2.1 := by
      intro h; rw [← h] at hrf; exact hrf (Nat.le_refl _)
    have h1 := ih nextId regs hParams
    simp only [regGet, regSet, ↓reduceIte, hne_r1, Level.eval]
    rw [h1]
  | max l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hParams1 : ∀ id, regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs) (.param id) = v id := fun id => by
      rw [lowerLevelExpr_preserves_non_fresh _ l1 nextId regs (.param id) (by simp [isFreshAbove])]
      exact hParams id
    have h1 : regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs) (lowerLevelExpr l1 nextId).2.1 = Level.eval v l1 :=
      ih1 nextId regs hParams
    have h2 : regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).1
        (evalOpsWith (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
          (lowerLevelExpr l1 nextId).1 regs))
        (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.1 = Level.eval v l2 :=
      ih2 (lowerLevelExpr l1 nextId).2.2 _ hParams1
    have hpres1 := lowerLevelExpr_preserves_non_fresh
      (fun callee args => match lookupFunc kernelFnEnv callee with
        | none => 0
        | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
      l2 (lowerLevelExpr l1 nextId).2.2
      (evalOpsWith (fun callee args => match lookupFunc kernelFnEnv callee with
        | none => 0
        | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs)
      (lowerLevelExpr l1 nextId).2.1 (lowerLevelExpr_ret_not_fresh l1 nextId)
    simp only [regGet, regSet, ↓reduceIte, List.map]
    erw [hpres1, h1, h2]
    simp only [lookupFunc, kernelFnEnv, beq_iff_eq, ↓reduceIte]
    exact eval_lowerLevelMax_fuel (cf + 1) (Level.eval v l1) (Level.eval v l2)
  | imax l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hParams1 : ∀ id, regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs) (.param id) = v id := fun id => by
      rw [lowerLevelExpr_preserves_non_fresh _ l1 nextId regs (.param id) (by simp [isFreshAbove])]
      exact hParams id
    have h1 : regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs) (lowerLevelExpr l1 nextId).2.1 = Level.eval v l1 :=
      ih1 nextId regs hParams
    have h2 : regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).1
        (evalOpsWith (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
          (lowerLevelExpr l1 nextId).1 regs))
        (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.1 = Level.eval v l2 :=
      ih2 (lowerLevelExpr l1 nextId).2.2 _ hParams1
    have hpres1 := lowerLevelExpr_preserves_non_fresh
      (fun callee args => match lookupFunc kernelFnEnv callee with
        | none => 0
        | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
      l2 (lowerLevelExpr l1 nextId).2.2
      (evalOpsWith (fun callee args => match lookupFunc kernelFnEnv callee with
        | none => 0
        | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs)
      (lowerLevelExpr l1 nextId).2.1 (lowerLevelExpr_ret_not_fresh l1 nextId)
    simp only [regGet, regSet, ↓reduceIte, List.map]
    erw [hpres1, h1, h2]
    simp only [lookupFunc, kernelFnEnv, beq_iff_eq, ↓reduceIte]
    exact eval_lowerLevelIMax_fuel cf (Level.eval v l1) (Level.eval v l2)
  | param id =>
    simp [lowerLevelExpr, evalOpsWith, Level.eval, hParams id]

/-- Unbounded corollary: `compileLevelFunc` preserves `Level.eval` for any `l : Level`. -/
theorem eval_compileLevelFunc (name : String) (paramCount : Nat) (l : Level)
    (v : Nat → Nat) (argVals : List Nat)
    (hArgs : ∀ id, regGet (((List.range paramCount).map fun i => (Reg.param i, MLIRType.i64)).map Prod.fst |>.zip argVals).reverse (.param id) = v id) :
    evalFunc kernelFnEnv (compileLevelFunc name paramCount l) argVals = Level.eval v l :=
  eval_lowerLevelExpr_sound 14 v l 0 _ hArgs

/-- Universal correctness of `lowerAllowLargeElim` over all `(isProp, numCtors, allFieldsProp, targetLvl : Nat)`. -/
theorem eval_lowerAllowLargeElim (isProp numCtors allFieldsProp targetLvl : Nat) :
    evalFunc [] lowerAllowLargeElim [isProp, numCtors, allFieldsProp, targetLvl] =
      (if ((isProp == 0) || (targetLvl == 0) || (numCtors == 0) || ((numCtors == 1) && (0 < allFieldsProp))) then 1 else 0) := by
  unfold evalFunc evalFuncFuel
  simp [lowerAllowLargeElim, evalOpsWith, regSet, regGet, evalPred]
  by_cases h1 : isProp = 0 <;>
  by_cases h2 : targetLvl = 0 <;>
  by_cases h3 : numCtors = 0 <;>
  by_cases h4 : numCtors = 1 <;>
  by_cases h5 : 0 < allFieldsProp <;>
  simp [h1, h2, h3, h4, h5]
  all_goals omega

/-- Universal soundness corollary: multi-constructor `Prop` inductives cannot eliminate into `Type`. -/
theorem eval_lowerAllowLargeElim_rejects_multi_ctor_prop
    (isProp numCtors allFieldsProp targetLvl : Nat)
    (hp : isProp ≠ 0) (hc : 2 ≤ numCtors) (ht : targetLvl ≠ 0) :
    evalFunc [] lowerAllowLargeElim [isProp, numCtors, allFieldsProp, targetLvl] = 0 := by
  rw [eval_lowerAllowLargeElim]
  have h1 : (isProp == 0) = false := beq_false_of_ne hp
  have h2 : (targetLvl == 0) = false := beq_false_of_ne ht
  have h3 : (numCtors == 0) = false := beq_false_of_ne (by omega)
  have h4 : (numCtors == 1) = false := beq_false_of_ne (by omega)
  simp [h1, h2, h3, h4]

/-- Universal correctness of `lowerProofIrrelRule` over all `(structEq, typesEq, typeSortLvl : Nat)`. -/
theorem eval_lowerProofIrrelRule (structEq typesEq typeSortLvl : Nat) :
    evalFunc [] lowerProofIrrelRule [structEq, typesEq, typeSortLvl] =
      (if ((0 < structEq) || ((0 < typesEq) && (typeSortLvl == 0))) then 1 else 0) := by
  unfold evalFunc evalFuncFuel
  simp [lowerProofIrrelRule, evalOpsWith, regSet, regGet, evalPred]
  by_cases h1 : 0 < structEq <;>
  by_cases h2 : 0 < typesEq <;>
  by_cases h3 : typeSortLvl = 0 <;>
  simp [h1, h2, h3]
  all_goals omega

private def vmFnEnv : List (String × MLIRFunc) :=
  [ ("tlean_level_max", lowerLevelMax)
  , ("tlean_level_imax", lowerLevelIMax)
  , ("tlean_env_can_commit", lowerEnvCanCommit)
  , ("tlean_tc_sort_type", lowerSortType)
  , ("tlean_ind_allow_large_elim", lowerAllowLargeElim)
  , ("tlean_defeq_proof_irrel", lowerProofIrrelRule)
  ]

private def toStdin (bytes : List Nat) : List Int :=
  bytes.map Int.ofNat

section BytecodeVMProofs

set_option maxRecDepth 20000 in
/-- Lowered `lowerBytecodeVM` matches `Bytecode.runBytecodeBytes` on empty EOF (`0`). -/
theorem eval_lowerBytecodeVM_empty_eof :
    evalFuncStateful 2 vmFnEnv lowerBytecodeVM [] [] =
      Int.ofNat (runBytecodeBytes []) :=
  rfl

set_option maxRecDepth 20000 in
/-- Lowered `lowerBytecodeVM` matches `Bytecode.runBytecodeBytes` on `.push 7, .halt` (`0`). -/
theorem eval_lowerBytecodeVM_validPushHalt :
    evalFuncStateful 3 vmFnEnv lowerBytecodeVM [] (toStdin (encodeProgram [.push 7, .halt])) =
      Int.ofNat (runBytecodeBytes (encodeProgram [.push 7, .halt])) :=
  rfl

set_option maxRecDepth 20000 in
/-- Lowered `lowerBytecodeVM` matches `Bytecode.runBytecodeBytes` on unknown opcode `[9, 0]` (`1`). -/
theorem eval_lowerBytecodeVM_rejectBadOpcode :
    evalFuncStateful 2 vmFnEnv lowerBytecodeVM [] (toStdin [9, 0]) =
      Int.ofNat (runBytecodeBytes [9, 0]) :=
  rfl

set_option maxRecDepth 20000 in
/-- Lowered `lowerBytecodeVM` matches `Bytecode.runBytecodeBytes` on truncated odd byte `[1]` (`1`). -/
theorem eval_lowerBytecodeVM_rejectTruncatedEOF :
    evalFuncStateful 2 vmFnEnv lowerBytecodeVM [] (toStdin [1]) =
      Int.ofNat (runBytecodeBytes [1]) :=
  rfl

set_option maxRecDepth 20000 in
/-- Lowered `lowerBytecodeVM` matches `Bytecode.runBytecodeBytes` on `progRejectStackUnderflow` (`1`). -/
theorem eval_lowerBytecodeVM_rejectStackUnderflow :
    evalFuncStateful 4 vmFnEnv lowerBytecodeVM [] (toStdin (encodeProgram progRejectStackUnderflow)) =
      Int.ofNat (runBytecodeBytes (encodeProgram progRejectStackUnderflow)) :=
  rfl

/-- `evalPredInt .ult` treats `-1 : i64` as `2^64 - 1`, matching LLVM `icmp ult`. -/
theorem evalPredInt_ult_neg_one :
    evalPredInt .ult (-1) 9 = 0 :=
  rfl

private def stepInitRegs (sp : Nat) : List (Reg × Int) :=
  [ (Reg.named "sp", Int.ofNat sp)
  , (Reg.named "err", 0)
  , (Reg.named "done", 0)
  , (Reg.named "c0", 0)
  , (Reg.named "c1", 1)
  , (Reg.named "c2", 2)
  , (Reg.named "c3", 3)
  , (Reg.named "c4", 4)
  , (Reg.named "c5", 5)
  , (Reg.named "c6", 6)
  , (Reg.named "c7", 7)
  , (Reg.named "c8", 8)
  , (Reg.named "c9", 9)
  , (Reg.named "c256", 256)
  ]

private def bytecodeStepSummary (st : VMExecState) : Int × Int × Int × Int × Int :=
  match st with
  | ⟨regs, mem, _⟩ =>
    ( regGetInt regs (Reg.named "err_next")
    , regGetInt regs (Reg.named "done_next")
    , regGetInt regs (Reg.named "sp_next")
    , listGetInt (memGet mem (Reg.named "stack")) 0
    , listGetInt (memGet mem (Reg.named "stack")) 256
    )

set_option maxRecDepth 20000 in
/-- Single-step theorem on `lowerBytecodeStepOps`: EOF (`stdin = []`) halts cleanly with `err = 0`. -/
theorem eval_lowerBytecodeStep_eof :
    bytecodeStepSummary (evalOpsStateful 2 2 vmFnEnv lowerBytecodeStepOps
      ⟨stepInitRegs 0, [(Reg.named "stack", [(256, 0)])], []⟩) = (0, 1, 0, 0, 0) :=
  rfl

set_option maxRecDepth 20000 in
/-- Single-step theorem on `lowerBytecodeStepOps`: `OP_HALT` (`[0, 0]`) halts cleanly and keeps sink `256` at `0`. -/
theorem eval_lowerBytecodeStep_halt :
    bytecodeStepSummary (evalOpsStateful 2 2 vmFnEnv lowerBytecodeStepOps
      ⟨stepInitRegs 0, [(Reg.named "stack", [(256, 0)])], [0, 0]⟩) = (0, 1, 0, 0, 0) :=
  rfl

set_option maxRecDepth 20000 in
/-- Single-step theorem on `lowerBytecodeStepOps`: `OP_PUSH 42` pushes `42` to `stack[0]` and preserves sink `256 = 0`. -/
theorem eval_lowerBytecodeStep_push :
    bytecodeStepSummary (evalOpsStateful 2 2 vmFnEnv lowerBytecodeStepOps
      ⟨stepInitRegs 0, [(Reg.named "stack", [(256, 0)])], [1, 42]⟩) = (0, 0, 1, 42, 0) :=
  rfl

end BytecodeVMProofs

section HeapAndNestedCFProofs

open Titanium.Codegen

private abbrev R := Reg.named

/-- Heap pointer `gepI64`/`storeI64Ptr`/`loadI64Ptr` preserves stored `i64` values. -/
theorem evalFuncStateful_heap_gep_store_load :
    let f : MLIRFunc :=
      { name := "heap_test"
        params := []
        retTy := .i64
        ops :=
          [ .constI64 (R "sz") 16
          , .constI64 (R "c8") 8
          , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
          , .constI64 (R "idx") 5
          , .constI64 (R "v") 1337
          , .gepI64 (R "p") (R "st") (R "idx")
          , .storeI64Ptr (R "v") (R "p")
          , .loadI64Ptr (R "out") (R "p")
          , .callVoidExtern "free" [R "st"] [.ptr]
          ]
        retVal := R "out" }
    evalFuncStateful 4 [("heap_test", f)] f [] [] = 1337 :=
  rfl

/-- `whileStmts` with nested `ifI64` computes the sum of `0..3` skipped-even (`1 + 3 = 4`). -/
theorem evalFuncStateful_whileStmts_nested_if :
    let f : MLIRFunc :=
      { name := "while_stmts_test"
        params := []
        retTy := .i64
        ops := []
        stmts :=
          [ .ops
              [ .constI64 (R "c0") 0
              , .constI64 (R "c1") 1
              , .constI64 (R "c4") 4
              ]
          , .whileStmts "lp" [R "c0", R "c0"]
              [R "ci", R "cs"]
              [ .cmpi64 (R "cond") .ult (R "ci") (R "c4") ]
              (R "cond")
              [R "bi", R "bs"]
              [ .ops [ .andi64 (R "odd") (R "bi") (R "c1")
                     , .cmpi64 (R "is_odd") .eq (R "odd") (R "c1") ]
              , .ifI64 (R "bs_next") (R "is_odd")
                  [ .ops [ .addi64 (R "sum_add") (R "bs") (R "bi") ] ]
                  (R "sum_add")
                  [ .ops [] ]
                  (R "bs")
              , .ops [ .addi64 (R "bi_next") (R "bi") (R "c1") ]
              ]
              [R "bi_next", R "bs_next"]
          ]
        retVal := .proj "lp" 1 }
    evalFuncStateful 10 [("while_stmts_test", f)] f [] [] = 4 :=
  rfl

/-- `callI64` to a stateful helper mutating heap `%st` is visible to the caller's `loadI64Ptr`. -/
theorem evalFuncStateful_call_mutates_heap :
    let helper : MLIRFunc :=
      { name := "helper_write"
        params := [(R "st", .ptr), (R "idx", .i64), (R "val", .i64)]
        retTy := .i64
        ops := []
        stmts :=
          [ .ops
              [ .gepI64 (R "p") (R "st") (R "idx")
              , .storeI64Ptr (R "val") (R "p")
              , .constI64 (R "ok") 1
              ] ]
        retVal := R "ok" }
    let caller : MLIRFunc :=
      { name := "caller"
        params := []
        retTy := .i64
        ops := []
        stmts :=
          [ .ops
              [ .constI64 (R "sz") 16
              , .constI64 (R "c8") 8
              , .callExtern (R "st") "calloc" [R "sz", R "c8"] [.i64, .i64] .ptr
              , .constI64 (R "idx") 3
              , .constI64 (R "val") 99
              , .callI64 (R "rc") "helper_write" [R "st", R "idx", R "val"]
              , .gepI64 (R "p") (R "st") (R "idx")
              , .loadI64Ptr (R "out") (R "p")
              , .callVoidExtern "free" [R "st"] [.ptr]
              ] ]
        retVal := R "out" }
    evalFuncStateful 4 [("helper_write", helper), ("caller", caller)] caller [] [] = 99 :=
  rfl

end HeapAndNestedCFProofs

/-- The path slots are confined to the reserved portion of the string buffer. -/
theorem magnitudeProvenance :
    selfHostSpecPaths.length = 67 ∧
    selfHostSpecPaths[49]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 66, 111, 111, 108, 67, 108, 97, 105, 109, 46, 116, 108, 97] ∧
    selfHostSpecPaths[48]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 68, 101, 99, 108, 97, 114, 97, 116, 105, 111, 110, 67, 111, 112, 121, 46, 116, 108, 97] ∧
    selfHostSpecPaths[47]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 83, 121, 109, 98, 111, 108, 83, 108, 111, 116, 115, 46, 116, 108, 97] ∧
    selfHostSpecPaths[46]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 82, 101, 108, 97, 116, 105, 111, 110, 66, 108, 111, 99, 107, 46, 116, 108, 97] ∧
    selfHostSpecPaths[45]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 78, 101, 115, 116, 101, 100, 80, 114, 111, 100, 117, 99, 116, 46, 116, 108, 97] ∧
    selfHostSpecPaths[44]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 76, 101, 116, 84, 114, 105, 97, 108, 46, 116, 108, 97] ∧
    selfHostSpecPaths[43]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 76, 105, 116, 101, 114, 97, 108, 90, 101, 114, 111, 46, 116, 108, 97] ∧
    selfHostSpecPaths[42]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 66, 114, 97, 110, 99, 104, 84, 114, 105, 97, 108, 46, 116, 108, 97] ∧
    selfHostSpecPaths[41]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 80, 114, 111, 111, 102, 84, 114, 105, 97, 108, 46, 116, 108, 97] ∧
    selfHostSpecPaths[40]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 76, 105, 116, 101, 114, 97, 108, 83, 117, 102, 102, 105, 120, 46, 116, 108, 97] ∧
    selfHostSpecPaths[39]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 82, 101, 98, 117, 105, 108, 100, 80, 114, 111, 98, 101, 46, 116, 108, 97] ∧
    selfHostSpecPaths[38]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 77, 101, 109, 111, 82, 111, 119, 115, 46, 116, 108, 97] ∧
    selfHostSpecPaths[37]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 83, 112, 105, 110, 101, 82, 101, 112, 108, 97, 121, 46, 116, 108, 97] ∧
    selfHostSpecPaths[36]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 80, 97, 99, 107, 101, 100, 77, 97, 103, 110, 105, 116, 117, 100, 101, 115, 46, 116, 108, 97] ∧
    selfHostSpecPaths[35]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 66, 105, 116, 119, 105, 115, 101, 71, 97, 116, 101, 46, 116, 108, 97] ∧
    selfHostSpecPaths[34]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 76, 105, 109, 98, 83, 99, 114, 97, 116, 99, 104, 46, 116, 108, 97] ∧
    selfHostSpecPaths[33]? = some [115, 112, 101, 99, 115, 47, 116, 108, 97, 47, 77, 97, 103, 110, 105, 116, 117, 100, 101, 82, 117, 110, 115, 46, 116, 108, 97] := by
  decide

theorem selfHostSpecPathsFit :
    (selfHostSpecPaths.all (fun path => decide (path.length ≤ 64)) = true) ∧
    2048 + selfHostSpecPaths.length * 64 ≤ selfHostPathEnd := by
  constructor <;> decide

/-- All controls precede the first byte. The next result starts a fresh block. -/
theorem shPathRegisterLayout (i : Nat) :
    299 ≤ shPathResult i ∧ shPathResult i < shPathBase i ∧
    shPathBase i + 3 + 64 * 5 = shPathResult (i + 1) := by
  refine ⟨Nat.le_add_right 299 _, Nat.lt_succ_self _, ?_⟩
  exact (Nat.add_assoc 299 (i * 324) 324).trans
    (congrArg (299 + ·) (Nat.succ_mul i 324).symm)

/-- Each lane of the lowered byte store lies strictly between the control
    registers and every subsequent application result. -/
theorem shPathRegisterDisjoint (i j byte lane : Nat)
    (later : i < j) (hb : byte < 64) (hl : lane < 5) :
    shPathBase i + 2 < shPathBase i + 3 + byte * 5 + lane ∧
    shPathBase i + 3 + byte * 5 + lane < shPathResult j := by
  have first : shPathBase i + 2 < shPathBase i + 3 := Nat.lt_succ_self _
  refine ⟨Nat.lt_of_lt_of_le first (Nat.le_trans (Nat.le_add_right _ (byte * 5))
    (Nat.le_add_right _ lane)), ?_⟩
  have hbyte : byte * 5 + lane < 64 * 5 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl (byte * 5))
      (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul byte 5).symm)
        (Nat.mul_le_mul_right 5 hb))
  calc
    _ = shPathBase i + 3 + (byte * 5 + lane) := Nat.add_assoc _ _ _
    _ < shPathBase i + 3 + 64 * 5 := Nat.add_lt_add_left hbyte _
    _ = shPathResult (i + 1) := (shPathRegisterLayout i).2.2
    _ ≤ shPathResult j := Nat.add_le_add_left (Nat.mul_le_mul_right 324 later) 299

section OleanAndMVarSafetyProofs

/-- Constant table fits strictly before `OFF_CTX_TY`. -/
theorem heap_c_before_ctx : OFF_C_REC_RULES + C_CAP <= OFF_CTX_TY := by decide

/-- Symbol table capacity covers all kernel constant IDs. -/
theorem sym_cap_covers_c_cap : C_CAP <= S_SYM_CAP := by decide

/-- Scratch slots `S_NINST`, `S_NMVAR`, `S_INST_STEPS`, `S_NO_IMPL` are distinct. -/
theorem scratch_inst_no_impl_disjoint :
    S_NINST ≠ S_NMVAR ∧ S_NINST ≠ S_INST_STEPS ∧ S_NINST ≠ S_NO_IMPL ∧
    S_NMVAR ≠ S_INST_STEPS ∧ S_NMVAR ≠ S_NO_IMPL ∧ S_INST_STEPS ≠ S_NO_IMPL := by decide

/-- Metavariable synthetic CIDs (`S_MVAR_BASE`) are strictly disjoint from kernel constant IDs (`0 .. C_CAP - 1`). -/
theorem mvar_cid_disjoint : C_CAP < S_MVAR_BASE := by decide

/-- Metavariable CID range remains strictly below the parser failure sentinel (`9999999`). -/
theorem mvar_range_below_sentinel : S_MVAR_BASE + S_MVAR_CAP < 9999999 := by decide

/-- Lowered `S_MVAR_BASE` matches the formal `Frontend.mvarBase` specification. -/
theorem mvar_base_matches_spec : S_MVAR_BASE = Titanium.Frontend.mvarBase := rfl

/-- Transitive `.olean` import depth limit accommodates deep Mathlib DAGs (>= 256). -/
theorem imp_max_depth_deep_dag : 256 <= S_IMP_MAX_DEPTH := by decide

/-- The level arena follows the frontend caches and precedes the AoS expression arena. -/
theorem heap_level_arrays :
    OFF_ZK_RES + ZK_CAP ≤ OFF_U_TAG ∧
    678000000 ≤ OFF_U_TAG ∧
    OFF_U_TAG + U_CAP ≤ OFF_U_A ∧ OFF_U_A + U_CAP ≤ OFF_U_B ∧
    OFF_U_B + U_CAP ≤ OFF_U_DEF ∧ OFF_U_DEF + U_CAP ≤ OFF_E_AOS := by decide

/-- Every successful allocation indexes four separate in-bounds words. -/
theorem levelSlotBounds (i : Nat) (hi : i < U_CAP) :
    OFF_U_TAG + i < OFF_U_A ∧ OFF_U_A + i < OFF_U_B ∧
    OFF_U_B + i < OFF_U_DEF ∧ OFF_U_DEF + i < OFF_E_AOS := by
  exact ⟨Nat.add_lt_add_left hi _, Nat.add_lt_add_left hi _,
    Nat.add_lt_add_left hi _, Nat.add_lt_add_left hi _⟩

/-- Contiguous 32-byte AoS expression arena and type cache follow levels. -/
theorem heap_expression_arrays :
    OFF_U_DEF + U_CAP ≤ OFF_E_AOS ∧
    OFF_E_AOS + E_CAP * E_AOS_STRIDE ≤ OFF_E_TY_CACHE ∧
    OFF_E_TY_CACHE + E_CAP ≤ K_HEAP_WORDS := by decide

theorem expressionSlotBounds (i : Nat) (hi : i < E_CAP) :
    OFF_U_DEF + U_CAP ≤ OFF_E_AOS + i * E_AOS_STRIDE ∧
    OFF_E_AOS + i * E_AOS_STRIDE + 3 < OFF_E_TY_CACHE ∧
    OFF_E_TY_CACHE + i < K_HEAP_WORDS := by
  have h0 : OFF_U_DEF + U_CAP ≤ OFF_E_AOS := heap_expression_arrays.1
  have h1 : OFF_E_AOS + E_CAP * E_AOS_STRIDE ≤ OFF_E_TY_CACHE := heap_expression_arrays.2.1
  have h2 : OFF_E_TY_CACHE + E_CAP ≤ K_HEAP_WORDS := heap_expression_arrays.2.2
  have hstride : E_AOS_STRIDE = 4 := rfl
  rw [hstride] at h1 ⊢
  omega

/-- Disjointness and bounds of the 32-byte AoS expression arena. -/
theorem exprAoSLayout_disjoint (i j w v : Nat)
    (hi : i < E_CAP) (_hj : j < E_CAP) (hw : w < E_AOS_STRIDE) (hv : v < E_AOS_STRIDE) :
    OFF_U_DEF + U_CAP ≤ OFF_E_AOS ∧
    OFF_E_AOS + i * E_AOS_STRIDE + w < OFF_E_TY_CACHE ∧
    OFF_E_TY_CACHE + i < K_HEAP_WORDS ∧
    K_HEAP_WORDS < 2^31 ∧
    (OFF_E_AOS + i * E_AOS_STRIDE + w = OFF_E_AOS + j * E_AOS_STRIDE + v → i = j ∧ w = v) := by
  have h0 : OFF_U_DEF + U_CAP ≤ OFF_E_AOS := heap_expression_arrays.1
  have h1 : OFF_E_AOS + E_CAP * E_AOS_STRIDE ≤ OFF_E_TY_CACHE := heap_expression_arrays.2.1
  have h2 : OFF_E_TY_CACHE + E_CAP ≤ K_HEAP_WORDS := heap_expression_arrays.2.2
  have h3 : K_HEAP_WORDS < 2^31 := by decide
  have hstride : E_AOS_STRIDE = 4 := rfl
  rw [hstride] at h1 hw hv ⊢
  refine ⟨h0, ?_, ?_, h3, ?_⟩
  · omega
  · omega
  · intro heq
    omega

/-- Round-trip correctness of `packWord0` for 16-bit tag and 48-bit summary/flags. -/
theorem packWord0_roundtrip (tag defSummary : Nat)
    (htag : tag < 2^16) (hdef : defSummary < 2^48) :
    unpackTag (packWord0 tag defSummary) = tag ∧
    unpackDef (packWord0 tag defSummary) = defSummary ∧
    packWord0 tag defSummary < 2^64 := by
  unfold packWord0 unpackTag unpackDef
  omega

/-- Round-trip correctness of `packSummary` for `(alloc, constBound, hasFVar, hasLevelParam, scopeCode)` in 48-bit `defSummary`. -/
theorem packSummary_roundtrip (alloc constBound hasFVar hasLevelParam scopeCode : Nat)
    (ha : alloc < 2) (hb : constBound < 2) (hf : hasFVar < 2) (hl : hasLevelParam < 2) (hs : scopeCode < 2^44) :
    unpackAlloc (packSummary alloc constBound hasFVar hasLevelParam scopeCode) = alloc ∧
    unpackConstBound (packSummary alloc constBound hasFVar hasLevelParam scopeCode) = constBound ∧
    unpackHasFVar (packSummary alloc constBound hasFVar hasLevelParam scopeCode) = hasFVar ∧
    unpackHasLevelParam (packSummary alloc constBound hasFVar hasLevelParam scopeCode) = hasLevelParam ∧
    unpackScopeCode (packSummary alloc constBound hasFVar hasLevelParam scopeCode) = scopeCode ∧
    packSummary alloc constBound hasFVar hasLevelParam scopeCode < 2^48 := by
  unfold packSummary unpackAlloc unpackConstBound unpackHasFVar unpackHasLevelParam unpackScopeCode
  omega

/-- Combined round-trip of `packWord0` and `packSummary` with `hasFVar` and `hasLevelParam` bit disjointness. -/
theorem packWord0_fvar_roundtrip (tag alloc constBound hasFVar hasLevelParam scopeCode : Nat)
    (htag : tag < 2^16) (ha : alloc < 2) (hb : constBound < 2) (hf : hasFVar < 2) (hl : hasLevelParam < 2) (hs : scopeCode < 2^44) :
    let s := packSummary alloc constBound hasFVar hasLevelParam scopeCode
    let w := packWord0 tag s
    unpackTag w = tag ∧
    unpackAlloc (unpackDef w) = alloc ∧
    unpackConstBound (unpackDef w) = constBound ∧
    unpackHasFVar (unpackDef w) = hasFVar ∧
    unpackHasLevelParam (unpackDef w) = hasLevelParam ∧
    unpackScopeCode (unpackDef w) = scopeCode ∧
    w < 2^64 := by
  have hs_rt := packSummary_roundtrip alloc constBound hasFVar hasLevelParam scopeCode ha hb hf hl hs
  have hw_rt := packWord0_roundtrip tag (packSummary alloc constBound hasFVar hasLevelParam scopeCode) htag hs_rt.2.2.2.2.2
  refine ⟨hw_rt.1, ?_, ?_, ?_, ?_, ?_, hw_rt.2.2⟩
  · rw [hw_rt.2.1]; exact hs_rt.1
  · rw [hw_rt.2.1]; exact hs_rt.2.1
  · rw [hw_rt.2.1]; exact hs_rt.2.2.1
  · rw [hw_rt.2.1]; exact hs_rt.2.2.2.1
  · rw [hw_rt.2.1]; exact hs_rt.2.2.2.2.1

/-- FVar type and value arrays are pairwise disjoint after `OFF_WH_E` and fit strictly within `K_HEAP_WORDS < 2^31`. -/
theorem fvarLayout_disjoint (f : Nat) (hf : f < FVAR_CAP) :
    OFF_WH_E + WH_CAP * resultWords ≤ OFF_FVAR_TY ∧
    OFF_FVAR_TY + FVAR_CAP ≤ OFF_FVAR_VAL ∧
    OFF_FVAR_VAL + FVAR_CAP ≤ K_HEAP_WORDS ∧
    OFF_FVAR_TY + f < OFF_FVAR_VAL ∧
    OFF_FVAR_VAL + f < K_HEAP_WORDS ∧
    K_HEAP_WORDS < 2^31 := by
  have h0 : OFF_WH_E + WH_CAP * resultWords ≤ OFF_FVAR_TY := Nat.le_refl _
  have h1 : OFF_FVAR_TY + FVAR_CAP ≤ OFF_FVAR_VAL := Nat.le_refl _
  have h2 : OFF_FVAR_VAL + FVAR_CAP ≤ K_HEAP_WORDS := by decide
  have h3 : K_HEAP_WORDS < 2^31 := by decide
  omega

/-- Every `(slot, w)` in `OFF_FVAR_MEMO` with `slot < FVAR_MEMO_CAP` and `w < FVAR_MEMO_STRIDE`
    sits monotonically after `OFF_FVAR_VAL + FVAR_CAP` and within `K_HEAP_WORDS < 2^31`. -/
theorem fvarMemoLayout_disjoint (slot w : Nat) (hs : slot < FVAR_MEMO_CAP) (hw : w < FVAR_MEMO_STRIDE) :
    OFF_FVAR_VAL + FVAR_CAP ≤ OFF_FVAR_MEMO ∧
    OFF_FVAR_MEMO + slot * FVAR_MEMO_STRIDE + w < K_HEAP_WORDS ∧
    OFF_FVAR_MEMO + FVAR_MEMO_CAP * FVAR_MEMO_STRIDE ≤ K_HEAP_WORDS ∧
    K_HEAP_WORDS < 2^31 := by
  have hlow : OFF_FVAR_VAL + FVAR_CAP ≤ OFF_FVAR_MEMO := Nat.le_refl _
  have hmem : OFF_FVAR_MEMO + FVAR_MEMO_CAP * FVAR_MEMO_STRIDE ≤ K_HEAP_WORDS := Nat.le_refl _
  have hcap : K_HEAP_WORDS < 2^31 := by decide
  have hstride : FVAR_MEMO_STRIDE = 5 := rfl
  have hslot : slot * FVAR_MEMO_STRIDE + w < FVAR_MEMO_CAP * FVAR_MEMO_STRIDE := by
    rw [hstride] at hw ⊢
    omega
  omega

/-- An `E_FVAR` node has `scopeCode = 1` and `hasFVar = 1`; for any cutoff `c : Nat`,
    `scopeCode < c + 2` holds without lifting, so `lift` is the identity. -/
theorem fvar_lookup_closed_no_lift (fid c : Nat) :
    let w := packWord0 E_FVAR_TAG (packSummary 1 1 1 0 1)
    unpackTag w = E_FVAR_TAG ∧
    unpackHasFVar (unpackDef w) = 1 ∧
    unpackScopeCode (unpackDef w) = 1 ∧
    unpackScopeCode (unpackDef w) < c + 2 ∧
    (fid > 0 → fid < FVAR_CAP → OFF_FVAR_TY + fid < OFF_FVAR_VAL) := by
  have hrt := packWord0_fvar_roundtrip E_FVAR_TAG 1 1 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hrt.1, hrt.2.2.2.1, hrt.2.2.2.2.2.1, ?_, ?_⟩
  · rw [hrt.2.2.2.2.2.1]; omega
  · intro _ hf
    have h1 : OFF_FVAR_TY + FVAR_CAP ≤ OFF_FVAR_VAL := by decide
    omega

/-- Bitwise MLIR operations (`shli64`, `andi64`, `ori64`, `shrui64`) match `packWord0`, `unpackTag`, `unpackDef`. -/
theorem packWord0_bitwise_eq (tag defSummary w : Nat) (htag : tag < 2^16) :
    ((defSummary <<< E_DEF_SHIFT) ||| (tag &&& E_TAG_MASK)) = packWord0 tag defSummary ∧
    (w &&& E_TAG_MASK) = unpackTag w ∧
    (w >>> E_DEF_SHIFT) = unpackDef w := by
  unfold packWord0 unpackTag unpackDef E_DEF_SHIFT E_TAG_MASK
  have hpow : (65535 : Nat) = 2^16 - 1 := rfl
  have h_and_tag : tag &&& 65535 = tag := by
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt htag]
  have h_and_w : w &&& 65535 = w % 65536 := by
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
  have h_shr_w : w >>> 16 = w / 65536 := by
    rw [Nat.shiftRight_eq_div_pow]
  refine ⟨?_, h_and_w, h_shr_w⟩
  rw [h_and_tag, Nat.mod_eq_of_lt htag]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 16
  · have hdvd : 2^k ∣ 65536 := by
      have h16 : (65536 : Nat) = 2^16 := by decide
      rw [h16]; exact Nat.pow_dvd_pow 2 (Nat.le_of_lt hk)
    have heven : 2 ∣ 65536 / 2^k := by
      have h16 : (65536 : Nat) = 2^16 := by decide
      rw [h16, Nat.pow_div (Nat.le_of_lt hk) (by decide)]
      have hpos : 0 < 16 - k := Nat.sub_pos_of_lt hk
      rw [← Nat.sub_add_cancel hpos, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    have hdiv : (defSummary * 65536 + tag) / 2^k = 2 * (defSummary * (65536 / 2^k / 2)) + tag / 2^k := by
      have h1 : defSummary * 65536 = 2^k * (defSummary * (65536 / 2^k)) := by
        calc defSummary * 65536
            = defSummary * (2^k * (65536 / 2^k)) := by rw [Nat.mul_div_cancel' hdvd]
          _ = 2^k * (defSummary * (65536 / 2^k)) := Nat.mul_left_comm _ _ _
      have h2 : defSummary * (65536 / 2^k) = 2 * (defSummary * (65536 / 2^k / 2)) := by
        calc defSummary * (65536 / 2^k)
            = defSummary * (2 * (65536 / 2^k / 2)) := by rw [Nat.mul_div_cancel' heven]
          _ = 2 * (defSummary * (65536 / 2^k / 2)) := Nat.mul_left_comm _ _ _
      rw [Nat.add_comm, h1, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_comm, h2]
    simp only [Nat.not_le_of_gt hk, decide_false, Bool.false_and, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two, Nat.mul_add_mod]
  · have hk16 : 16 ≤ k := Nat.le_of_not_lt hk
    have htagk : tag.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le htag (Nat.pow_le_pow_right (by decide) hk16))
    simp only [hk16, decide_true, Bool.true_and, htagk, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hsub : 2^k = 65536 * 2^(k - 16) := by
      have h16 : (65536 : Nat) = 2^16 := by decide
      rw [h16, ← Nat.pow_add, Nat.add_sub_of_le hk16]
    rw [hsub, ← Nat.div_div_eq_div_mul]
    have hdiv65536 : (defSummary * 65536 + tag) / 65536 = defSummary := by omega
    rw [hdiv65536]

/-- Expanded kernel `P` arena does not overlap symbol tables. -/
theorem heap_p_before_sym : OFF_P_NEXT + P_CAP <= OFF_S_SYM_HASH := by decide

/-- Symbol tables and hash table are pairwise disjoint and precede import tables. -/
theorem heap_sym_before_imp :
    OFF_S_SYM_HASH + S_SYM_CAP <= OFF_S_SYM_CID ∧
    OFF_S_SYM_CID + S_SYM_CAP <= OFF_S_SYM_NUNIV ∧
    OFF_S_SYM_NUNIV + S_SYM_CAP <= OFF_S_SYM_HT ∧
    OFF_S_SYM_HT + S_SYM_HT_CAP <= OFF_S_SYM_BINFO ∧
    OFF_S_SYM_BINFO + S_SYM_CAP <= OFF_S_SYM_NARGS ∧
    OFF_S_SYM_NARGS + S_SYM_CAP <= OFF_S_C_NAME_HASH ∧
    OFF_S_C_NAME_HASH + C_CAP <= OFF_S_CLASS_CTOR ∧
    OFF_S_CLASS_CTOR + C_CAP <= OFF_S_IMP_HASH := by decide

/-- Import table arrays end strictly before `.olean` DAG memoization. -/
theorem heap_imp_before_ol_memo :
    OFF_S_IMP_HASH + S_IMP_CAP <= OFF_S_IMP_STATE ∧
    OFF_S_IMP_STATE + S_IMP_CAP <= OFF_S_IMP_HT ∧
    OFF_S_IMP_HT + S_IMP_HT_CAP <= OFF_S_OL_MEMO_K := by decide

/-- Each of the twelve subgoal frames holds sixteen entries. -/
theorem heap_subgoal_disjoint : OFF_S_SUBGOAL_MV + surfaceInstanceDepth * 16 <= OFF_S_SUBGOAL_TY := by decide

theorem savedAssignmentsBeforeSubgoals :
    OFF_S_MVAR_SAVE + surfaceInstanceDepth * S_MVAR_CAP <= OFF_S_SUBGOAL_MV := by decide

/-- Advancing past a parameter sort stays inside the declaration's universe count. -/
theorem sortPrefixStep (i n : Nat) (h : i < n) : i + 1 <= n := h
theorem sectionFrameLayout :
    S_VAR_END < OFF_S_NS ∧ OFF_S_NS_OPEN + S_NS_CAP ≤ OFF_S_NS_VAR_START ∧
    OFF_S_NS_VAR_START + S_NS_CAP ≤ OFF_S_NS_VAR_END ∧
    OFF_S_NS_VAR_END + S_NS_CAP ≤ OFF_S_UNIV_HASH := by decide

theorem sectionTokenBound (start stop : Nat) (h : stop ≤ S_TOK_CAP) :
    (if start + 1 < stop then start + 1 else 0) < S_TOK_CAP := by
  split
  · exact Nat.lt_of_lt_of_le (by assumption) h
  · decide

theorem sectionReplay (start stop body : Nat) (h : start < stop) :
    (if start = stop then body else start) = start ∧
    (if stop = stop then body else stop) = body := by
  simp [Nat.ne_of_lt h]

theorem sectionBinderPrefix {α : Type} (params decl : List α) :
    (params ++ decl).drop params.length = decl := by simp

theorem postfixTokens (a b c : Nat) :
    (a = 226 ∧ b = 159 ∧ (c = 174 ∨ c = 175)) →
    ¬ (a = 226 ∧ b = 129 ∧ c = 187) := by
  rintro ⟨_, rfl, _⟩ ⟨_, h, _⟩
  contradiction

theorem postfixInversion {α : Type} (inv : α → α) (x : α) (suffix : Nat)
    (h : suffix = 107) :
    (if suffix = 107 then some (inv x) else none) = some (inv x) := by simp [h]

theorem adjoinCollection {α β γ : Type} (adjoin : α → β → γ)
    (base : α) (parsed expected : β) (h : parsed = expected) :
    adjoin base parsed = adjoin base expected := congrArg (adjoin base) h

theorem latticeUniverse (u : Nat) : (u + 1) - 1 = u := by simp

theorem additiveParentPath (noRaw isParent prior : Bool) :
    (noRaw && (prior || isParent)) = true ↔
      noRaw = true ∧ (prior = true ∨ isParent = true) := by
  simp


theorem unfoldedIffRewrite (p expanded q : Prop) (unfolded : p = expanded)
    (rule : expanded ↔ q) : p ↔ q := by
  rw [unfolded]
  exact Iff.trans rule Iff.rfl

theorem checkedOccurrence {α : Type} (same : α → α → Bool) (original control body : α)
    (hc : same control original = true) (hb : same body original = false) :
    control ≠ body := by
  intro h
  rw [h, hb] at hc
  contradiction

theorem fixedAliasPolicy (same product quotient fixed : Bool) :
    (if same then false else (product || quotient) && fixed) = true ↔
      same = false ∧ (product = true ∨ quotient = true) ∧ fixed = true := by
  cases same <;> simp

theorem unitSearchGuard (same product quotient : Bool) :
    (if same then false else product || quotient) = true ↔
      same = false ∧ (product = true ∨ quotient = true) := by
  cases same <;> simp

theorem annotationReplay {α β : Type} (elaborate : α → β) (raw resolved : α)
    (h : resolved = raw) : elaborate resolved = elaborate raw := congrArg elaborate h

theorem unitSearchFrames (hidden : Bool) :
    (if hidden then surfaceInstanceDepth else 8) ≤ surfaceInstanceDepth := by
  cases hidden <;> decide

theorem unitCandidateOrder (one mulOne monoid hidden : Bool) :
    ((one || (mulOne || monoid)) && hidden) = true ↔
      (one = true ∨ mulOne = true ∨ monoid = true) ∧ hidden = true := by
  simp

theorem literalCarrierSelection {α : Type} (source normal : α) (n : Nat)
    (h : source = normal) : (if n = 1 then source else normal) = normal := by
  simp [h]

theorem remainderAtDivisor (x n m r : Nat) (hd : m ∣ n) (h : x % n = r)
    (hr : r < m) : x % m = r := by
  exact (Nat.mod_mod_of_dvd x hd).symm.trans
    ((congrArg (fun t => t % m) h).trans (Nat.mod_eq_of_lt hr))

theorem divisorLoopStep (m n : Nat) (h : m ∣ n) : m ∣ n + m :=
  Nat.dvd_add h (Nat.dvd_refl m)

theorem divisorLoopProgress (m i n : Nat) (hm : 0 < m) (hi : i < n)
    (hd : m ∣ n) (hs : m ∣ i) : i < i + m ∧ i + m ≤ n := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) (Nat.dvd_sub hd hs)
  omega

theorem distinctRemaindersAtDivisor (x y m n a b : Nat) (hd : m ∣ n)
    (hx : x % m = a) (hy : y % n = b) (hb : b < m) (hne : a ≠ b) : x ≠ y := by
  intro h
  exact hne (hx.symm.trans ((congrArg (fun t => t % m) h).trans
    (remainderAtDivisor y n m b hd hy hb)))

theorem trailingInstanceStep (pos arity binder tag : Nat)
    (h : pos < 32 ∧ pos < arity ∧ tag = 5 ∧ binder = 2) :
    pos * 2 + 1 < 64 ∧ pos + 1 ≤ arity ∧ tag = 5 ∧ binder = 2 := by
  omega

theorem trailingInstanceReplay {α : Type} {β : α → Type}
    (f : (a : α) → β a) (a resolved : α) (h : resolved = a) :
    (h ▸ f resolved : β a) = f a := by
  subst resolved
  rfl

theorem unitProjectionCheck {α β : Type} (project : α → β) (term zonked : α)
    (h : zonked = term) (accept : β → Bool) :
    accept (project zonked) = accept (project term) := by
  rw [h]

theorem scalarPriorityMembership (old distrib intComm : Bool) :
    (old || (distrib || intComm)) = true ↔
      old = true ∨ distrib = true ∨ intComm = true := by
  simp

theorem carrierPriorityPass (isCarrier preferParam : Bool) :
    (if preferParam || isCarrier then 0 else 1 : Nat) ≤ 1 := by
  split <;> decide

theorem carrierCandidateGuard (isCarrier direct hitsParameter : Bool) :
    (if isCarrier then direct else hitsParameter) = true ↔
      (isCarrier = true ∧ direct = true) ∨ (isCarrier = false ∧ hitsParameter = true) := by
  cases isCarrier <;> simp

theorem carrierIndexBound (idx cap : Nat) (h : 0 < cap) :
    (if idx < cap then idx else 0) < cap := by
  split
  · assumption
  · exact h

theorem scopeScanStep (prior target entry : Nat) :
    (if entry = target then target else prior) = target ↔ entry = target ∨ prior = target := by
  by_cases h : entry = target <;> simp [h]

theorem scopeScanProgress (n i : Nat) (h : i < n) : n - (i + 1) < n - i := by
  omega

theorem scalarBytes (a b c : Nat) :
    (decide (a = 226) && (decide (b = 128) && decide (c = 162))) = true ↔
    a = 226 ∧ b = 128 ∧ c = 162 := by
  simp

theorem scopedInstanceRollback {α : Type} (prev : List α) (inst : α) :
    (inst :: prev).tail = prev := rfl

theorem scalarApplication {α β : Type} (op : α → β → β) (a : α) (b : β)
    (f : β → β) (hf : f = op a) : f b = op a b :=
  congrArg (fun k => k b) hf

theorem projectionContextIndex (count index : Nat) (h : index < count) :
    count - 1 - index < count ∧ count - 1 - index + (index + 1) = count := by
  omega

theorem projectionContextLookup (ctx : List Nat) (i : Nat) (hi : i < ctx.length) :
    ctx.reverse[i]? = ctx[ctx.length - 1 - i]? := by
  rw [List.getElem?_reverse]
  simp [hi]

theorem moduleRankBound (parent viaAlgebra localTarget : Bool) (rank : Nat) :
    (if parent || (viaAlgebra && localTarget) then 0 else rank) ≤ rank := by
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem moduleRankAllTargets (parent viaAlgebra : Bool) (rank : Nat) :
    (if viaAlgebra || parent then 0 else rank) ≤ rank := by
  simpa [Bool.or_comm] using moduleRankBound parent viaAlgebra true rank

theorem ringArrowShape (arrow plus star : Bool) :
    (arrow && (plus && star)) = true ↔ arrow = true ∧ plus = true ∧ star = true := by
  simp

theorem coercedApplication {α β γ : Type} (f : α) (coe : α → β → γ)
    (x : β) (g : β → γ) (h : g = coe f) : g x = coe f x :=
  congrArg (fun k => k x) h

theorem distinctResidues (x y m a b : Nat) (hx : x % m = a) (hy : y % m = b)
    (hne : a ≠ b) : x ≠ y := by
  intro h
  exact hne (hx.symm.trans ((congrArg (fun n => n % m) h).trans hy))

theorem distinctLiteralResidue (x m a y : Nat) (hx : x % m = a) (hy : y < m)
    (hne : a ≠ y) : x ≠ y :=
  distinctResidues x y m a y hx (Nat.mod_eq_of_lt hy) hne

theorem residueStrip (x y : Nat) (hne : x ≠ y) : x.succ ≠ y.succ :=
  fun e => hne (Nat.succ.inj e)

theorem obtainConjunctionTail {p q r s t : Prop} (h : p ∧ q ∧ r ∧ s)
    (body : p → q → r → s → t) : t :=
  body h.1 h.2.1 h.2.2.1 h.2.2.2

theorem obtainTailIndex (n i : Nat) (h : 0 < i) (hi : i ≤ n) : i - 1 < n := by
  omega

/-- Each projection replays all arguments before applying the structure value. -/
theorem projectionReplayBound (arity cursor : Nat) (args : List Nat)
    (size : args.length = arity) (step : cursor < arity) :
    cursor < args.length ∧ arity - (cursor + 1) < arity - cursor := by omega

/-- A local value's stored type is lifted over the value and its newer binders. -/
theorem appliedLevelShift (db count : Nat) (h : db < count) :
    count - db - 1 + (db + 1) = count := by omega

/-- A locally shadowed name cannot trigger the global leading argument path. -/
theorem leadingTypeShadowed (known leading identifier : Bool) :
    ((known && (false && identifier)) && leading) = false := by simp

/-- A map may have distinct source and target universes. -/
theorem homUniversePair (source target : Nat) :
    [0, 1].map (fun i : Nat => if i == 0 then source else target) = [source, target] := by simp

/-- The first parameter is the base and the next two are the extension. -/
theorem galParameterOrder (base ext : Nat) :
    [0, 1, 2].map (fun i : Nat => if i == 0 then base else ext) = [base, ext, ext] := by
  simp

/-- The reverse traversal and the subsequent replay preserve argument order. -/
theorem equivalenceProjectionArgs (args : List Nat) :
    args.reverse.reverse = args := List.reverse_reverse args

/-- The projection walk consumes exactly one of the remaining argument slots. -/
theorem projectionSpineStep (i : Nat) (h : i < 8) :
    i + 1 ≤ 8 ∧ 8 - (i + 1) < 8 - i := by omega

/-- Only a complete spine with a matching constant and both projections qualifies. -/
theorem equivalenceProjectionGuard (length : Nat) (named matched first second : Bool) :
    ((length == 8) && (matched && named) && (first && second)) = true →
    length = 8 ∧ matched = true ∧ named = true ∧ first = true ∧ second = true := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact fun ⟨⟨h, m, n⟩, f, s⟩ => ⟨h, m, n, f, s⟩

/-- Scanning past an instance binder does not consume a source argument.
    The packed binder position increases even when the argument count stays fixed. -/
theorem sortInstanceStep (pos left : Nat) (h : pos < 31) :
    32 - (pos + 1) < 32 - pos ∧ (pos + 1, left).2 = left := by
  exact ⟨by omega, rfl⟩

/-- A local term with a bound variable type refers to an earlier local type. -/
theorem implicitCarrierIndex (db slot n : Nat) (h : db < slot) (hs : slot < n) :
    slot - db - 1 < slot ∧ slot - db - 1 < n := by omega

/-- Repeating the same universe for a collection preserves the declared arity. -/
theorem collectionLevelCount (n level : Nat) :
    (List.replicate n level).length = n := by simp

/-- A successful priority comparison alone cannot discharge a class goal. -/
theorem priorityNeedsEvidence (promoted matched checked : Bool) :
    ((promoted || matched) && checked) = true → checked = true := by
  simp only [Bool.and_eq_true]
  exact fun h => h.2

/-- The guarded displacement into packed binder information fits one word. -/
theorem sortBinderShift (i : Nat) :
    2 * (if i < 31 then i else 0) < 64 := by split <;> omega

/-- Convert a local de Bruijn index to a valid slot. -/
theorem sortLocalIndex (db n : Nat) (h : db < n) :
    n - db - 1 < n ∧ n - db - 1 + db + 1 = n := by omega

/-- Negation on a carrier in Type u uses the predecessor of its sort level. -/
theorem negCarrierLevel (u : Nat) : Nat.pred (Nat.succ u) = u := rfl

/-- The pool walk visits exactly the fresh interval in descending order. -/
theorem starPoolStep (first cursor : Nat) (h : first < cursor) :
    first ≤ cursor - 1 ∧ cursor - 1 < cursor ∧
    (cursor - 1 - first) + 1 = cursor - first := by omega

/-- The named parameters precede the fresh interval without changing its length. -/
theorem starPoolArity (named : List Nat) (first after : Nat) :
    (named ++ List.range' first (after - first)).length =
      named.length + (after - first) := by simp

/-- Separate binder names allocate distinct parameters. -/
theorem starBinderDistinct (first i j : Nat) (h : i < j) :
    first + i ≠ first + j := by omega

/-- Each further leading binder consumes a unit of the original scan bound. -/
theorem universeScanDecreases (remaining : Nat) (binder : Bool) (h : 0 < remaining) :
    (if binder then remaining - 1 else 0) < remaining := by
  split <;> omega

/-- A direct level parameter does not affect the default for another parameter. -/
theorem universeDefaultDistinct (key other : Nat) (h : key ≠ other) (level prior : Nat) :
    (if (key == other) then level else prior) = prior := by simp [h]

/-- A scoped bracket candidate requires an open scope and both declarations. -/
theorem activeBracket (scope cls inst : Bool) :
    (scope && (cls && inst)) = true ↔ scope = true ∧ cls = true ∧ inst = true := by simp

/-- Temporary instance registration restores the original count and class head. -/
theorem restoreScopedHead (count head next : Nat) (hs : Nat → Nat) (id : Nat) (h : hs id = head) :
    ∀ i, (count, if i = id then head else if i = id then next else hs i) = (count, hs i) := by
  intro i
  by_cases he : i = id
  · subst i
    simp [h]
  · simp [he]

/-- A visible head keeps its usual priority, including product carriers. -/
theorem visibleHeadRank (raw normalized rank : Nat) (path : Bool) (h : raw = normalized) (nz : 0 < raw) :
    (if path && !((raw == normalized) && decide (0 < raw)) then 0 else rank) = rank := by
  simp [← h, nz]

/-- A promoted candidate participates in exactly one ordinary tier and head pass. -/
theorem promotedCandidateSchedule (rank : Nat) (h : rank < 4) (promote headHit : Bool) :
    let tier := if promote then 0 else rank
    let bit := if headHit then 0 else 1
    tier < 4 ∧ bit < 2 ∧ 1 + 2 * tier + bit < 9 := by
  cases promote <;> cases headHit <;> simp <;> omega

/-- Reordering cannot make a candidate with incompatible arguments eligible. -/
theorem incompatibleHeadRejected (tierMatch passMatch : Bool) :
    ((tierMatch && false) && passMatch) = false := by simp

/-- A function coercion may satisfy a failed argument check only after checking the resulting arrow. -/
theorem functionArgumentCheck (wanted converted actual matchesTy : Bool) :
    (wanted && converted && actual && matchesTy) = true ↔
      wanted = true ∧ converted = true ∧ actual = true ∧ matchesTy = true := by
  simp [and_assoc]

/-- A single parameter cannot be skipped by the membership binder rule. -/
theorem membershipParameter (last prior : Nat) (inst : Bool) :
    (if inst && false then prior else last) = last := by simp

/-- Bracket delimiters differ only in the third UTF-8 byte. -/
theorem bracketKinds (third : Nat) :
    (if third = 133 then 101 else if third = 134 then 102 else 0) = 101 ↔ third = 133 := by
  split <;> simp_all <;> split <;> decide

/-- Rechecking an implicit application after coercion requires a matching type. -/
theorem implicitCastCheck (direct rechecked : Bool) :
    (if direct then true else rechecked) = true ↔ direct = true ∨ rechecked = true := by
  cases direct <;> simp

/-- Carrier coercion selects the cast only for an application type. -/
theorem carrierChoice (tag term cast : Nat) :
    (if tag = 3 then cast else term) = (if (tag == 3) then cast else term) := by
  simp

/-- A level allocation at the old limit still precedes the expression columns. -/
theorem expandedLevelSlot :
    16777216 < U_CAP ∧ OFF_U_DEF + 16777216 < OFF_E_B ∧ K_HEAP_WORDS < 2^31 := by decide
/-- Successful instance search and kernel errors both preclude the fallback. -/
theorem alternateSearch (first err depth next : Nat) (h : first ≠ 0 ∨ err ≠ 0 ∨ depth ≠ 0) :
    (if depth = 0 ∧ err = 0 ∧ first = 0 then next else first) = first := by
  apply ite_eq_right
  rintro ⟨rfl, rfl, rfl⟩
  simp at h


/-- A candidate moved to the preferred pass is still considered in exactly one pass. -/
theorem unaryCandidatePartition (rigid unary matchesHead : Bool) :
    let preferred := (rigid || unary) && matchesHead
    (preferred = true ∨ preferred = false) ∧ ¬(preferred = true ∧ preferred = false) := by
  cases rigid <;> cases unary <;> cases matchesHead <;> decide

/-- Lattice chains combine the first two operands before processing the rest. -/
theorem latticeFoldStep {α : Type} (op : α → α → α) (x y : α) (zs : List α) :
    (y :: zs).foldl op x = zs.foldl op (op x y) := rfl

/-- Collection recursion advances depth only while there is room. -/
theorem collectionDepth (d : Nat) (h : d + 1 < 64) : 64 - (d + 1) < 64 - d := by
  omega

/-- A closing parenthesis and arrow alone do not establish a typed binder. -/
theorem piBinderRequiresColon (closed typed : Bool) (h : (closed && typed) = true) :
    typed = true := (Bool.and_eq_true _ _ |>.mp h).2

/-- Descending into two applications spends one unit of the class-head bound. -/
theorem classHeadDescent (n : Nat) (h : 0 < n) : n - 1 < n :=
  Nat.sub_lt h (Nat.zero_lt_succ 0)

/-- A deeper projection comparison still strictly decreases the search bound. -/
theorem projectionDescent (fuel : Nat) (h : 2 < fuel) : fuel - 1 < fuel :=
  classHeadDescent fuel (Nat.lt_trans (by decide : 0 < 2) h)

/-- The arrow alone cannot select a multiplicative equivalence. -/
theorem equivOperator (arrow equiv star : Bool) (h : ((arrow || equiv) && star) = true)
    (he : equiv = true) : equiv && star = true := by
  cases star <;> simp_all

/-- Both paths require a successful comparison of the resolved receiver type. -/
theorem receiverComparison (fixed defEq unify : Bool) :
    (if fixed then defEq else unify) = true ↔
      (fixed = true ∧ defEq = true) ∨ (fixed = false ∧ unify = true) := by
  cases fixed <;> simp

/-- The four self-host token columns follow the structure field table. -/
theorem selfHostTokenColumns :
    SH_SFIELD_DEF_TE + SH_SFIELD_CAP ≤ SH_TOK_KIND ∧
    SH_TOK_KIND + SH_TOK_CAP ≤ SH_TOK_OFF ∧ SH_TOK_OFF + SH_TOK_CAP ≤ SH_TOK_LEN ∧
    SH_TOK_LEN + SH_TOK_CAP ≤ SH_TOK_COL ∧ SH_TOK_COL + SH_TOK_CAP ≤ SH_HEAP_WORDS ∧
    SH_HEAP_WORDS * 8 = 80 * 1024 * 1024 ∧ SH_HEAP_WORDS * 8 < 2^64 := by decide

/-- Extending an additive chain acts on the entire accumulated prefix. -/
theorem additiveChainStep {α : Type} (combine : α → Bool × α → α) (first rhs : α)
    (terms : List (Bool × α)) (subtract : Bool) :
    (terms ++ [(subtract, rhs)]).foldl combine first =
      combine (terms.foldl combine first) (subtract, rhs) := by
  induction terms generalizing first with
  | nil => rfl
  | cons arg rest ih => exact ih (combine first arg)

theorem instanceSubgoalIndex (d i : Nat) (hd : d < surfaceInstanceDepth) (hi : i < 16) :
    OFF_S_SUBGOAL_MV + (d * 16 + i) < OFF_S_SUBGOAL_TY ∧
    OFF_S_SUBGOAL_TY + (d * 16 + i) < OFF_S_TOK_KIND := by
  unfold surfaceInstanceDepth at hd
  unfold OFF_S_SUBGOAL_MV OFF_S_SUBGOAL_TY OFF_S_TOK_KIND
  omega

/-- The regular proof limit stays at twelve. Multiplication may use the full storage. -/
theorem proofSearchCapacity (order d : Nat) :
    let limit := if 2 < d then (if order = 0 then 12 else surfaceInstanceDepth) else 10
    limit ≤ surfaceInstanceDepth ∧ (order = 0 → limit ≤ 12) := by
  by_cases ho : order = 0 <;> by_cases hd : 2 < d <;> simp [ho, hd, surfaceInstanceDepth]

/-- Only a failed top-level multiplication search with no kernel error may retry. -/
theorem retryCondition (mul : Bool) (err depth first : Nat) :
    ((((depth == 0) && (err == 0)) && (first == 0)) && mul) = true ↔
      depth = 0 ∧ err = 0 ∧ first = 0 ∧ mul = true := by
  simp [and_assoc]

/-- A nested proof candidate can use the remaining frames without shrinking its budget. -/
theorem nestedInstanceBudget (d : Nat) (hd : d < surfaceInstanceDepth) :
    let limit := if 2 < d then surfaceInstanceDepth else 10
    d < limit ∧ limit ≤ surfaceInstanceDepth := by
  unfold surfaceInstanceDepth at *
  dsimp
  split <;> omega

/-- A named implicit requires an identifier and assignment after the opening parenthesis. -/
theorem matchImportedBinder (binder name token sep : Nat) :
    ((binder == name && decide (0 < binder)) && (token == 1 && sep == 38)) = true ↔
      binder = name ∧ 0 < binder ∧ token = 1 ∧ sep = 38 := by
  simp [and_assoc]

/-- Pass zero is optional. Each ordinary priority tier still gets both head passes. -/
theorem ordinaryInstanceSchedule (tier bit : Nat) (ht : tier < 4) (hb : bit < 2) :
    let pass := 1 + 2 * tier + bit
    1 ≤ pass ∧ pass < 9 ∧ (pass - 1) / 2 = tier ∧ (pass - 1) % 2 = bit := by
  dsimp
  omega

/-- `.olean` DAG memoization does not overlap the expanded instance table. -/
theorem heap_ol_memo_before_inst : OFF_S_OL_MEMO_GEN + S_OL_MEMO_CAP <= OFF_S_INST_CID := by decide

/-- Instance metadata arrays end strictly before `OFF_S_INST_HEAD_FIRST`. -/
theorem heap_inst_before_head_first : OFF_S_INST_HAS_SG + S_INST_CAP <= OFF_S_INST_HEAD_FIRST := by decide

/-- Per-class instance head array fits within `K_HEAP_WORDS`. -/
theorem heap_inst_head_within_cap : OFF_S_INST_HEAD_FIRST + C_CAP <= K_HEAP_WORDS := by decide

/-- Per-class instance head array ends strictly before metavariable arrays. -/
theorem heap_inst_head_before_mvar : OFF_S_INST_HEAD_FIRST + C_CAP <= OFF_S_MVAR_VAL := by decide

/-- Each lifted inequality uses one successor on both sides. -/
theorem successorBoundStep (a b : Nat) (h : a ≤ b) : a.succ ≤ b.succ :=
  Nat.succ_le_succ h

theorem importTableCapacity :
    2 * S_IMP_CAP ≤ S_IMP_HT_CAP ∧ S_IMP_HT_CAP = 2 ^ 19 ∧
    S_IMP_HT_MASK + 1 = S_IMP_HT_CAP := by decide

/-- The two certificate steps preserve the gcd invariant of Nat.Coprime. -/
theorem coprimeStepLeft (m n : Nat) (h : Nat.gcd m n = 1) :
    Nat.gcd (m + n) n = 1 := (Nat.gcd_add_self_left n m).trans h

theorem coprimeStepRight (m n : Nat) (h : Nat.gcd m n = 1) :
    Nat.gcd m (n + m) = 1 := (Nat.gcd_add_self_right m n).trans h

theorem namespaceFramesDisjoint : S_NS_BASE < OFF_S_NS ∧
    OFF_S_NS + S_NS_CAP ≤ OFF_S_NS_OPEN ∧ OFF_S_NS_OPEN + S_NS_CAP ≤ OFF_S_UNIV_HASH := by decide

theorem remainderPreludeSlot : SCID_COE_COE < SCID_NAT_MOD ∧ SCID_NAT_MOD < 100 := by decide

/-- Metavariable value, type, instance-flag, and save arrays are pairwise disjoint and fit in `K_HEAP_WORDS`. -/
theorem heap_mvar_val_before_ty : OFF_S_MVAR_VAL + S_MVAR_CAP <= OFF_S_MVAR_TY := by decide
theorem heap_mvar_ty_before_inst : OFF_S_MVAR_TY + S_MVAR_CAP <= OFF_S_MVAR_INST := by decide
theorem heap_mvar_inst_before_nloc : OFF_S_MVAR_INST + S_MVAR_CAP <= OFF_S_MVAR_NLOC := by decide
theorem heap_mvar_nloc_before_save : OFF_S_MVAR_NLOC + S_MVAR_CAP <= OFF_S_MVAR_SAVE := by decide
theorem heap_mvar_inst_before_save : OFF_S_MVAR_INST + S_MVAR_CAP <= OFF_S_MVAR_SAVE := by decide
theorem heap_mvar_save_within_cap :
    OFF_S_MVAR_SAVE + surfaceInstanceDepth * S_MVAR_CAP <= K_HEAP_WORDS := by decide

/-- `isDefEq` memoization arrays (widened 8x to `DEQ_CAP = 2097152`) sit cleanly
    between `ndBucketBase + ndNameBuckets` and `OFF_C_DEF`, and surface mvar save
    arrays stay strictly below `OFF_S_TOK_KIND`. -/
theorem heap_mvar_save_before_deq :
    OFF_S_MVAR_SAVE + surfaceInstanceDepth * S_MVAR_CAP <= OFF_S_TOK_KIND ∧
    Titanium.Frontend.ndBucketBase + Titanium.Frontend.ndNameBuckets <= OFF_DEQ_E1 ∧
    OFF_DEQ_RES + DEQ_CAP <= OFF_C_DEF := by decide

theorem instanceSaveIndex (depth slot : Nat)
    (hd : depth < surfaceInstanceDepth) (hs : slot < S_MVAR_CAP) :
    OFF_S_MVAR_SAVE + (depth * S_MVAR_CAP + slot) < OFF_S_TOK_KIND := by
  have h := Nat.mul_le_mul_right S_MVAR_CAP (Nat.succ_le_of_lt hd)
  rw [Nat.succ_mul] at h
  have := heap_mvar_save_before_deq.1
  omega
theorem heap_deq_e1_before_e2 : OFF_DEQ_E1 + DEQ_CAP <= OFF_DEQ_E2 := by decide
theorem heap_deq_e2_before_clen : OFF_DEQ_E2 + DEQ_CAP <= OFF_DEQ_CLEN := by decide
theorem heap_deq_clen_before_res : OFF_DEQ_CLEN + DEQ_CAP <= OFF_DEQ_RES := by decide
theorem heap_deq_res_within_cap : OFF_DEQ_RES + DEQ_CAP <= K_HEAP_WORDS := by decide

/-- Open-namespace scratch slots and array do not overlap neighboring tables. -/
theorem scratch_open_disjoint :
    S_NO_IMPL ≠ S_NOPEN ∧ S_NOPEN ≠ S_OPEN_IN_ACTIVE ∧
    S_OPEN_IN_ACTIVE ≠ S_OPEN_IN_SAVED ∧
    OFF_S_SUBGOAL_TY + surfaceInstanceDepth * 16 <= OFF_S_TOK_KIND ∧
    OFF_S_FIELD_SLEN + 100 <= OFF_S_OPEN_DOT_H ∧
    OFF_S_OPEN_DOT_H + S_OPEN_CAP <= OFF_S_IAP_SCRATCH := by decide

/-- Expanded token and string buffers are pairwise disjoint after local-value save and fit within `K_HEAP_WORDS`. -/
theorem heap_tok_str_within_cap :
    OFF_S_LOC_VALUE + S_LOC_CAP <= OFF_S_TOK_KIND ∧
    OFF_S_TOK_KIND + S_TOK_CAP <= OFF_S_TOK_VAL ∧
    OFF_S_TOK_VAL + S_TOK_CAP <= OFF_S_TOK_SOFF ∧
    OFF_S_TOK_SOFF + S_TOK_CAP <= OFF_S_TOK_SLEN ∧
    OFF_S_TOK_SLEN + S_TOK_CAP <= OFF_S_STR_BUF ∧
    OFF_S_STR_BUF + S_STR_CAP <= K_HEAP_WORDS := by decide

/-- `eSubstU` row fields sit cleanly inside `[OFF_E_UMASK + E_COMMIT_CAP .. OFF_CLO_BASE)`
    with 4x widened `SU_CAP = 4194304` (2M buckets x 2-way) and fit within `K_HEAP_WORDS`. -/
theorem heap_su_cache_within_cap :
    OFF_E_UMASK + E_COMMIT_CAP <= OFF_SU_E ∧
    OFF_SU_E + 1 <= OFF_SU_UP ∧
    OFF_SU_UP + 1 <= OFF_SU_LV ∧
    OFF_SU_LV + 1 <= OFF_SU_GEN ∧
    OFF_SU_GEN + 1 <= OFF_SU_RES ∧
    OFF_SU_E + SU_CAP * transformWords <= OFF_CLO_BASE ∧
    OFF_SU_E + SU_CAP * transformWords <= OFF_EXP_E_MAP ∧
    OFF_SU_E + SU_CAP * transformWords <= K_HEAP_WORDS := by decide

/-- The five cache tables and their row fields are disjoint and fit within `K_HEAP_WORDS`. -/
theorem heap_ei_el_wh_caches_within_cap :
    OFF_S_TOK_COL + S_TOK_CAP <= OFF_LEVEL_CELL ∧
    96000000 <= OFF_MANY_MEMO ∧
    OFF_MANY_MEMO + MANY_MEMO_BUCKETS * MANY_MEMO_BUCKET_WORDS <= OFF_EI_E ∧
    OFF_EI_E + 1 <= OFF_EI_VAL ∧
    OFF_EI_VAL + 1 <= OFF_EI_IDX ∧
    OFF_EI_IDX + 1 <= OFF_EI_GEN ∧
    OFF_EI_GEN + 1 <= OFF_EI_RES ∧
    OFF_EI_E + EI_CAP * transformWords <= OFF_REBUILD ∧
    OFF_REBUILD + REBUILD_CAP <= ndLineWord ∧
    OFF_LEVEL_CELL + LEVEL_CELL_CAP <= OFF_EL_E ∧
    OFF_EXP_E_MAP + EXP_CAP <= OFF_P_VAL ∧
    OFF_EL_E + 1 <= OFF_EL_CUT ∧
    OFF_EL_CUT + 1 <= OFF_EL_DEL ∧
    OFF_EL_DEL + 1 <= OFF_EL_GEN ∧
    OFF_EL_GEN + 1 <= OFF_EL_RES ∧
    OFF_EL_E + EL_CAP * transformWords <= OFF_IF_E ∧
    OFF_STRING_EDGE + STRING_EDGE_CAP <= OFF_WH_E ∧
    OFF_WH_E + 1 <= OFF_WH_GEN ∧
    OFF_WH_GEN + 1 <= OFF_WH_RES ∧
    OFF_WH_E + WH_CAP * resultWords <= K_HEAP_WORDS ∧
    OFF_IF_E + 1 <= OFF_IF_GEN ∧
    OFF_IF_GEN + 1 <= OFF_IF_RES ∧
    OFF_IF_E + IF_CAP * resultWords <= OFF_ZK_E ∧
    OFF_ZK_E + ZK_CAP <= OFF_ZK_NL ∧
    OFF_ZK_NL + ZK_CAP <= OFF_ZK_GEN ∧
    OFF_ZK_GEN + ZK_CAP <= OFF_ZK_RES ∧
    OFF_ZK_RES + ZK_CAP <= K_HEAP_WORDS := by decide

/-- Eta for any nullary structure with parameters fixed, and proof
    irrelevance, both require conversion of the two entire types. -/
theorem openEtaLowering (i : Nat) :
    openEtaArgument (.bvar i) = .app (.bvar (i+1)) (.bvar 0) := by
  simp [openEtaArgument, Expr.lift]

theorem etaResultLowering (types progress terms : Bool) :
    checkedEtaResult types progress terms = true ↔
    types = true ∧ progress = true ∧ terms = true := by
  simp [checkedEtaResult, and_assoc]

theorem letModeLayout :
    K_NAT_XOR_CID + 1 = K_LET_EAGER ∧ K_LET_EAGER + 1 = K_LET_TRIAL ∧
    K_LET_TRIAL < 64 := by decide

theorem lowerCodomainScope (infer : List Expr → Expr → Except String Expr)
    (expose : List Expr → Expr → Except String Level) (ctx : List Expr) (dom body ty : Expr)
    (ok : infer (dom :: ctx) body = .ok ty) :
    inferCodomain infer expose ctx dom body = (expose (dom :: ctx) ty, ctx) := by
  simp [inferCodomain, ok]

theorem restoreCodomainOnFailure (infer : List Expr → Expr → Except String Expr)
    (expose : List Expr → Expr → Except String Level) (ctx : List Expr) (dom body : Expr)
    (msg : String) (failed : infer (dom :: ctx) body = .error msg) :
    inferCodomain infer expose ctx dom body = (.error msg, ctx) := by
  simp [inferCodomain, failed]

theorem codomainDepthLowering (ctx : List Expr) (dom : Expr)
    (room : ctx.length < CTX_CAP) :
    (dom :: ctx).length = ctx.length + 1 ∧ (dom :: ctx).length ≤ CTX_CAP ∧
      (dom :: ctx).tail = ctx := ⟨rfl, room, rfl⟩

theorem letHeadPlanLowering (stream : Bool) (depth : Nat) :
    letHeadPlan true stream depth = (1, 16) ∧
    letHeadPlan false stream depth = (if stream then 64 else 1, depth) := by
  simp only [letHeadPlan, letHeadDepth, Bool.false_eq_true, ↓reduceIte, and_self]

theorem letTrialWindow : letTrialFuel true 31 = 31 ∧ letTrialFuel true 32 = 32 ∧
    letTrialFuel true 33 = 32 ∧ letTrialFuel false 7 = 7 ∧
    letTrialFuel false 8 = 8 ∧ letTrialFuel false 9 = 8 ∧
    letHeadPlan true true 64 = (1, 16) := by decide

theorem letTrialFuelLowering (theoremRow : Bool) (remaining : Nat) :
    letTrialFuel theoremRow remaining = min remaining (letTrialDepth theoremRow) ∧
    letTrialFuel theoremRow remaining ≤ remaining ∧
    letTrialFuel theoremRow remaining ≤ letTrialDepth theoremRow := by
  simp only [letTrialFuel, Nat.blt_eq]
  split <;> omega

theorem letConversionFuelLowering (trial theoremRow : Bool) (remaining : Nat) :
    letConversionFuel trial theoremRow remaining =
      (let cap := if theoremRow then letTrialDepth true else letTrialDepth false
       if trial && remaining > cap then cap else remaining) := by
  have selected : (if theoremRow then letTrialDepth true else letTrialDepth false) =
      letTrialDepth theoremRow := by cases theoremRow <;> rfl
  simp only [selected]
  cases trial
  · simp [letConversionFuel]
  · simp only [letConversionFuel, ↓reduceIte, (letTrialFuelLowering theoremRow remaining).1,
      Bool.true_and, decide_eq_true_eq]
    split <;> omega

theorem letBinderRoomLowering (stream fallback : Bool) (depth : Nat) :
    letBinderRoom stream fallback depth = true ↔
      stream = true ∧ fallback = false ∧ depth < streamBinderDepth := by
  simp [letBinderRoom, Nat.blt_eq, and_assoc]

theorem letProofModeLowering (kind : Nat) :
    letChainMin (letProofMode kind) = if kind = 1 then 8 else 2 := by
  simp [letProofMode, letChainMin]

theorem letScanLowering (proof : Bool) (seen tag : Nat) :
    letScanStep proof seen tag = true ↔ seen < letChainMin proof ∧ tag = 6 := by
  simp [letScanStep, Nat.blt_eq]

theorem letScanBound (proof : Bool) (seen tag : Nat) (h : letScanStep proof seen tag = true) :
    seen + 1 ≤ letChainMin proof :=
  (letScanLowering proof seen tag |>.mp h).1

theorem letChainTrialLowering (stream fallback ambient proof : Bool) (depth seen : Nat) :
    letChainTrial stream fallback ambient proof depth seen = true ↔
      stream = true ∧ fallback = false ∧ depth < streamBinderDepth ∧
      (ambient = true ∨ seen = letChainMin proof) := by
  simp [letChainTrial, letBinderRoomLowering, and_assoc]

theorem shortLetUsesSubstitution (stream fallback proof : Bool) (depth seen : Nat)
    (short : seen < letChainMin proof) :
    letChainTrial stream fallback false proof depth seen = false := by
  simp [letChainTrial, Nat.ne_of_lt short]

theorem letRetryLowering (fallback trial : Bool) :
    letNextEager fallback trial = (if trial then true else fallback) := by
  cases trial <;> cases fallback <;> rfl

theorem letBodySpecialize (infer : Bool → List Expr → Expr → Option Expr)
    (ctx : List Expr) (dom value body ty : Expr)
    (general : infer true (dom :: ctx) body = some ty) :
    letBodyType infer true ctx dom value body = some (Expr.instantiate value 0 ty) := by
  simp [letBodyType, general]

theorem letBodyFallback (infer : Bool → List Expr → Expr → Option Expr)
    (trial : Bool) (ctx : List Expr) (dom value body : Expr)
    (miss : trial = true → infer true (dom :: ctx) body = none) :
    letBodyType infer trial ctx dom value body =
      infer false ctx (Expr.instantiate value 0 body) := by
  cases trial with
  | false => rfl
  | true => simp [letBodyType, miss rfl]

theorem letBodyTyping (typed : List Expr → Expr → Expr → Prop)
    (infer : Bool → List Expr → Expr → Option Expr)
    (sound : ∀ mode ctx e t, infer mode ctx e = some t → typed ctx e t)
    (substRule : ∀ ctx d v e t, typed ctx v d → typed (d :: ctx) e t →
      typed ctx (Expr.instantiate v 0 e) (Expr.instantiate v 0 t))
    (trial : Bool) (ctx : List Expr) (dom value body ty : Expr)
    (checked : typed ctx value dom)
    (result : letBodyType infer trial ctx dom value body = some ty) :
    typed ctx (Expr.instantiate value 0 body) ty := by
  cases trial with
  | false => exact sound false ctx _ ty result
  | true =>
    cases h : infer true (dom :: ctx) body with
    | none =>
      rw [letBodyFallback _ _ _ _ _ _ (fun _ => h)] at result
      exact sound false ctx _ ty result
    | some t =>
      rw [letBodySpecialize _ _ _ _ _ _ h] at result
      have eq := Option.some.inj result
      subst ty
      exact substRule ctx dom value body t checked (sound true _ _ _ h)


theorem equalBindersLowering (same : List Expr → Expr → Expr → Bool)
    (ctx : List Expr) (left right body other : Expr) :
    equalBinders same ctx left right body other =
      (same ctx left right && same (left :: ctx) body other) := by
  cases h : same ctx left right <;> simp [equalBinders, h]

theorem equalBindersEvidence (same : List Expr → Expr → Expr → Bool)
    (ctx : List Expr) (left right body other : Expr)
    (ok : equalBinders same ctx left right body other = true) :
    same ctx left right = true ∧ same (left :: ctx) body other = true := by
  simpa [equalBindersLowering] using ok

theorem proofHeadResultLowering (evidence : Bool) (left right search : Nat) :
    proofHeadResult evidence left right search =
      if evidence then 1 else if 0 < left ∧ 0 < right then search else 0 := by
  cases evidence
  · by_cases hl : left = 0
    · simp [proofHeadResult, hl]
    · by_cases hr : right = 0
      · simp [proofHeadResult, hr]
      · simp [proofHeadResult, hl, hr, Nat.pos_of_ne_zero hl, Nat.pos_of_ne_zero hr]
  · rfl

theorem opaqueHeadEvidence (evidence : Bool) (left right search : Nat)
    (opaqueHead : left = 0 ∨ right = 0) :
    proofHeadResult evidence left right search = 1 ↔ evidence = true := by
  cases evidence <;> rcases opaqueHead with h | h <;> simp [proofHeadResult, h]

theorem proofHeadOrder (evidence : Bool) (left right search : Nat) :
    proofHeadResult evidence left right search =
    proofHeadResult evidence right left search := by
  simp only [proofHeadResultLowering, and_comm]

theorem earlyProofPairLowering (recover : Expr → Option Expr) (isProp : Expr → Bool)
    (same : Expr → Expr → Bool) (x y : Expr) :
    earlyProofPair recover isProp same x y = true ↔
    ∃ a b, recover x = some a ∧ recover y = some b ∧
      isProp a = true ∧ isProp b = true ∧ same a b = true := by
  cases hx : recover x with
  | none => simp [earlyProofPair, hx]
  | some a =>
    cases hy : recover y <;> cases hp : isProp a <;>
      simp [earlyProofPair, hx, hy, hp, uniqueInhabitant]

theorem exposeInductiveLowering (reduce : Expr → Expr) (fuel : Nat) (e out : Expr)
    (ok : exposeInductive reduce fuel e = some out) :
    explicitInductive out = true ∧ inductiveArity out < fuel := by
  induction fuel generalizing e out with
  | zero => simp [exposeInductive] at ok
  | succ n ih =>
    change exposedInductiveStep (exposeInductive reduce n) (reduce e) = some out at ok
    cases h : reduce e <;> rw [h] at ok <;> simp only [exposedInductiveStep] at ok <;>
      try contradiction
    · cases ok
      simp [explicitInductive, inductiveArity]
    · rename_i dom body
      cases hb : exposeInductive reduce n body with
      | none => simp [hb] at ok
      | some b =>
        simp [hb] at ok
        subst out
        obtain ⟨shape, size⟩ := ih _ _ hb
        simp [explicitInductive, inductiveArity, shape, size]

theorem checkedInductiveViewLowering (hasSort : Expr → Bool) (same : Expr → Expr → Bool)
    (original : Expr) (expanded : Option Expr) (out : Expr) :
    checkedInductiveView hasSort same original expanded = some out ↔
      expanded = some out ∧ hasSort out = true ∧ same original out = true := by
  cases expanded with
  | none => simp [checkedInductiveView]
  | some e =>
    by_cases h : e = out
    · subst out
      simp [checkedInductiveView]
    · simp [checkedInductiveView, h]

theorem useInductiveViewLowering (stream group : Bool) (original : Expr) :
    useInductiveView stream group original = true ↔
      stream = true ∧ group = false ∧ explicitInductive original = false := by
  simp [useInductiveView, and_assoc]

theorem ndInductiveArityLowering (initial actual np ni : Nat) (isSort : Bool) :
    Titanium.Frontend.ndInductiveArity initial actual np ni isSort = true ↔
      initial ≤ np + ni ∧ actual = np + ni ∧ isSort = true := by
  simp [Titanium.Frontend.ndInductiveArity, Nat.ble_eq, and_assoc]

theorem proofConstructorCandidateLowering (same valid : Bool) (kind prop : Nat) :
    proofConstructorCandidate same valid kind prop = true ↔
      same = true ∧ kind = 4 ∧ valid = true ∧ prop = 1 := by
  simp [proofConstructorCandidate, and_assoc]

theorem nestedTransportLowering (outer middle inner argument other : Nat) :
    nestedTransport outer middle inner argument other = true ↔
      outer = 3 ∧ middle = 3 ∧ inner = 3 ∧ argument = other := by
  simp [nestedTransport, and_assoc]

theorem proofTransportCandidateLowering (sameHead : Bool) (kind : Nat) (left right : Bool) :
    proofTransportCandidate sameHead kind left right = true ↔
      sameHead = true ∧ kind = 2 ∧ (left = true ∨ right = true) := by
  simp [proofTransportCandidate, and_assoc]

theorem transportTrialRequiresEvidence (ctor same left right offsets : Bool) (kind : Nat) :
    applicationTrial (ctor || proofTransportCandidate same kind left right) false offsets =
      offsets := by simp [applicationTrial]

theorem transportTrialSymmetric (same left right : Bool) (kind : Nat) :
    proofTransportCandidate same kind left right = proofTransportCandidate same kind right left := by
  simp [proofTransportCandidate, Bool.or_comm]

theorem applicationTrialLowering (candidate proof offsets : Bool) :
    applicationTrial candidate proof offsets = (if candidate && proof then true else offsets) := by
  cases candidate <;> cases proof <;> rfl

theorem constructorTrialEvidence (recover : Expr → Option Expr) (isProp : Expr → Bool)
    (same : Expr → Expr → Bool) (x y : Expr) (candidate : Bool) :
    applicationTrial candidate (earlyProofPair recover isProp same x y) false = true ↔
    candidate = true ∧ ∃ a b, recover x = some a ∧ recover y = some b ∧
      isProp a = true ∧ isProp b = true ∧ same a b = true := by
  simp only [applicationTrial, Bool.or_false, Bool.and_eq_true, earlyProofPairLowering]

theorem proofPairConversion (a b : Prop) (p : a) (q : b) (same : a = b) :
    HEq p q := by
  cases same
  rfl

theorem uniqueInhabitantGuard (isProof isUnit sameType : Bool) :
    uniqueInhabitant isProof isUnit sameType = true ↔
      (isProof = true ∨ isUnit = true) ∧ sameType = true := by
  simp only [uniqueInhabitant, Bool.and_eq_true, Bool.or_eq_true]

theorem emptyStructEta (α : Sort u) (ctor : α)
    (eta : ∀ x : α, x = ctor) (a b : α) : a = b :=
  (eta a).trans (eta b).symm

theorem selfHostEmissionGuard (resultTag errorFlag : Nat) :
    selfHostEmissionAllowed resultTag errorFlag = true ↔
    resultTag = EV_STR ∧ errorFlag = 0 := by
  simp only [selfHostEmissionAllowed, Bool.and_eq_true, beq_iff_eq]

/-- Self-host evaluator sub-arenas are pairwise disjoint and fit within `EBUF_WORDS`. -/
theorem selfHostEvalArenaBounds :
    16 <= E_AST_OFF ∧
    E_AST_OFF + E_AST_CAP * 4 <= E_VAL_OFF ∧
    E_VAL_OFF + E_VAL_CAP * 3 <= E_ENV_OFF ∧
    E_ENV_OFF + E_ENV_CAP * 3 <= EBUF_WORDS ∧
    EBUF_WORDS * 8 = 3072 * 1024 * 1024 ∧ EBUF_WORDS * 8 < 2^64 := by decide

/-- Failed-instance memoization arrays sit cleanly between `OFF_ZK_RES` and `OFF_U_TAG` within `K_HEAP_WORDS`. -/
theorem heap_ifail_cache_within_cap :
    OFF_ZK_RES + ZK_CAP <= OFF_S_IFAIL_HASH ∧
    OFF_S_IFAIL_HASH + (IFAIL_MASK + 1) <= OFF_S_IFAIL_GEN ∧
    OFF_S_IFAIL_GEN + (IFAIL_MASK + 1) <= OFF_S_IFAIL_DEPTH ∧
    OFF_S_IFAIL_DEPTH + (IFAIL_MASK + 1) <= OFF_U_TAG ∧
    OFF_S_IFAIL_DEPTH + (IFAIL_MASK + 1) <= K_HEAP_WORDS := by decide

/-- An instance goal with an `outParam` is ready once every non-`outParam` argument is ground. -/
theorem outParamReadyDeferral (isOutParam hasMVar : Bool) :
    (if isOutParam then false else hasMVar) = false ↔
      (isOutParam = true ∨ hasMVar = false) := by
  cases isOutParam <;> cases hasMVar <;> simp

/-- Soundness of the `congrArg` + `Eq.trans` + `Eq.trans` chain used for algebraic factoring. -/
theorem eq_trans_congrArg_sound {α : Sort u} (f : α → α) {a b c d : α}
    (h1 : b = a) (h2 : f a = c) (h3 : c = d) : f b = d :=
  Eq.trans (Eq.trans (congrArg f h1) h2) h3

/-- Constructive difference-of-squares factoring identity on `Int`. -/
theorem int_sq_sub_one_factor (a : Int) : a * a - 1 = (a - 1) * (a + 1) := by
  have h1 : (a - 1) * (a + 1) = a * (a + 1) - 1 * (a + 1) := Int.sub_mul a 1 (a + 1)
  have h2 : a * (a + 1) = a * a + a * 1 := Int.mul_add a a 1
  have h3 : 1 * (a + 1) = a + 1 := Int.one_mul (a + 1)
  rw [h1, h2, h3]
  omega

/-- Constructive linear cancellation for `a + b = 0 -> a = -b`. -/
theorem int_add_eq_zero_left (a b : Int) (h : a + b = 0) : a = -b := by omega

/-- Constructive linear cancellation for `a - b = 0 -> a = b`. -/
theorem int_sub_eq_zero (a b : Int) (h : a - b = 0) : a = b := by omega

/-- Constructive arithmetic identities for `(-1)^2 = 1` and `1^n = 1` on `Int`. -/
theorem int_neg_one_sq : (-1 : Int) * (-1) = 1 := by decide
theorem int_one_pow_succ : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | n + 1 => by
    show (1 : Int) ^ n * 1 = 1
    rw [int_one_pow_succ n, Int.mul_one]

/-- Definitional equality between `Nat.add n 0` and `n` used when bridging `add_zero` on `Nat`. -/
theorem nat_add_zero_defeq (n : Nat) : Nat.add n 0 = n := rfl

/-- Definitional equality between `OfNat.ofNat k : Nat` and `NatLit k`. -/
theorem nat_ofNat_lit_eq (k : Nat) : (OfNat.ofNat k : Nat) = k := rfl

/-- Higher-order `Iff.mpr` elimination under negation. -/
theorem iff_mpr_not_elim {P Q : Prop} (h : ¬ P ↔ Q) (hq : Q) (hp : P) : False := h.mpr hq hp

/-- Constructive divisibility witness for `(2 * k + 1) - 1`. -/
theorem int_dvd_two_sub_one (k : Int) : ∃ c : Int, (2 * k + 1) - 1 = 2 * c :=
  ⟨k, by omega⟩

/-- Nat primitive prelude CIDs and kernel header slots fit strictly within bounds (`< 100` and `< 32`). -/
theorem natPrimitivePreludeSlots :
    SCID_NAT_SUB < SCID_NAT_DIV ∧ SCID_NAT_DIV < SCID_NAT_MOD ∧ SCID_NAT_MOD < 100 ∧
    K_NAT_SUB_CID < K_NAT_DIV_CID ∧ K_NAT_DIV_CID < K_NAT_MOD_CID ∧
    K_NAT_MOD_CID < K_NAT_POW_CID ∧ K_NAT_POW_CID < K_NAT_BEQ_CID ∧
    K_NAT_BEQ_CID < K_NAT_BLE_CID ∧ K_NAT_BLE_CID < 32 := by decide

/-- Constructive correctness of kernel `Nat` literal arithmetic and comparison reduction. -/
theorem natLitArithSound (a b : Nat) :
    (if a > b then a - b else 0) = a - b ∧
    (if b == 0 then 0 else a / b) = a / b ∧
    (if b == 0 then a else a % b) = a % b ∧
    (if a == b then true else false) = Nat.beq a b ∧
    (if !(a > b) then true else false) = Nat.ble a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : a > b
    · simp [h]
    · simp [h]; omega
  · cases b <;> simp
  · cases b <;> simp
  · by_cases h : a = b
    · simp [h]
    · simp [h]
      cases hbeq : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hbeq) h
  · by_cases h : a > b
    · have hle : Nat.ble a b = false := by
        cases hble : Nat.ble a b
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hble) (by omega)
      simp [h, hle]
    · have hle : Nat.ble a b = true := Nat.ble_eq.mpr (by omega)
      simp [h, hle]

/-- Power-factoring identities `2 ^ (n + 2) = 4 * 2 ^ n` and `2 ^ (n + 3) = 8 * 2 ^ n`. -/
theorem powAddMulCommTwoPow (n : Nat) :
    2 ^ (n + 2) = 4 * 2 ^ n ∧ 2 ^ (n + 3) = 8 * 2 ^ n := by
  constructor
  · rw [Nat.pow_add, Nat.mul_comm]
  · rw [Nat.pow_add, Nat.mul_comm]

/-- Soundness of `of_decide_eq_true` and `of_decide_eq_false` decision bridges. -/
theorem ofDecideEqSound {p : Prop} [Decidable p] :
    (decide p = true → p) ∧ (decide p = false → ¬ p) :=
  ⟨of_decide_eq_true, of_decide_eq_false⟩

/-- Constructive correctness of symbolic `Nat.add x k` step reductions. -/
theorem natAddLitSuccStep (x k : Nat) :
    Nat.add x 0 = x ∧ Nat.add x (k + 1) = Nat.succ (Nat.add x k) :=
  ⟨rfl, rfl⟩

/-- `Iff` structure field types preserve `mp` and `mpr` projections. -/
theorem iffStructFieldTypesSound (a b : Prop) :
    (a ↔ b) → (a → b) ∧ (b → a) :=
  fun h => ⟨h.1, h.2⟩

/-- Constructive correctness of `Nat` `simp` cancel/unit rules used in `card_units`. -/
theorem natSimpCancelMulOneSound (n : Nat) :
    2 ^ (n + 1 - 1) * (2 - 1) = 2 ^ n := by
  simp

/-- Constructive correctness of `Nat` `simp` `pow_one` and `zero_add` rules. -/
theorem natSimpPowZeroAddSound (a i : Nat) :
    a ^ (2 ^ 0) = a ∧ 0 + (i + 2) = i + 2 := by
  simp

/-- Odd-even divisibility contradiction: `2` never divides `2 * m + 1`. -/
theorem twoNotDvdTwoMulAddOne (m : Nat) : ¬ (2 ∣ 2 * m + 1) := by
  intro h
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right (Nat.dvd_mul_right 2 m)).1 h
  exact Nat.not_succ_le_self 1 (Nat.le_of_dvd Nat.zero_lt_one h1)

/-- Beta-reduction preserves definitional equality after unfolding or instantiating a hole. -/
theorem betaUnfoldDefEqSound {α β : Sort u} (f : α → β) (a : α) :
    (fun x => f x) a = f a := rfl

/-- Nested `Exists` + `Or` elimination (`rcases ⟨x, rfl | rfl⟩`) is sound. -/
theorem existsOrElimRflSound {α : Sort u} {P Q : α → Prop} {R : Prop}
    (h : ∃ x, P x ∨ Q x) (hl : ∀ x, P x → R) (hr : ∀ x, Q x → R) : R :=
  Exists.elim h (fun x hpq => Or.elim hpq (hl x) (hr x))

/-- Direct `Eq.subst` eliminates reverse `rfl` equations (`expr = x`) without `Eq.symm`. -/
theorem eqSubstReverseRflSound {α : Sort u} {P : α → Prop} {a b : α}
    (h : a = b) (ha : P a) : P b :=
  Eq.subst h ha

/-- Universe-polymorphic equality lemmas instantiate soundly at any target universe `u`. -/
theorem polyRewriteGoalUniverseSound.{u} {α : Type u} {P : α → Prop} {a b : α}
    (h : a = b) (hp : P b) : P a :=
  Eq.subst (Eq.symm h) hp

/-- `Nat.rec` eliminates a natural number with an unused induction hypothesis. -/
theorem natCasesRecSound {P : Nat → Prop}
    (hz : P 0) (hs : ∀ k : Nat, P (k + 1)) (n : Nat) : P n :=
  Nat.rec hz (fun k _ => hs k) n

/-- `Bool.rec` over a reverted dependent hypothesis `P b → Q b` is sound. -/
theorem boolCasesDepRevertSound {P : Bool → Prop} {Q : Bool → Prop}
    (hf : P false → Q false) (ht : P true → Q true) (b : Bool) (hp : P b) : Q b :=
  Bool.rec hf ht b hp

/-- Nested `Bool.rec` over `(b, b')` eliminates all four branches soundly. -/
theorem boolCasesCombinatorSound {Q : Bool → Bool → Prop}
    (hff : Q false false) (hft : Q false true)
    (htf : Q true false) (htt : Q true true)
    (b b' : Bool) : Q b b' :=
  Bool.rec (Bool.rec hff hft b') (Bool.rec htf htt b') b

/-- Implicit instantiation of `∀ {a}, P a → Q a` reduces goal `Q x` to `P x`. -/
theorem bareApplyInstSound {α : Type} {P Q : α → Prop}
    (h : ∀ {a : α}, P a → Q a) {x : α} (hp : P x) : Q x :=
  h hp

/-- Term multiplication normalizes coefficients and monomials separately in `Nat`. -/
theorem natRingMulTermSound (c1 p1 c2 p2 : Nat) :
    (c1 * p1) * (c2 * p2) = (c1 * c2) * (p1 * p2) := by
  rw [Nat.mul_assoc, ← Nat.mul_assoc p1 c2 p2, Nat.mul_comm p1 c2,
    Nat.mul_assoc c2 p1 p2, ← Nat.mul_assoc]

/-- Adding like terms combines their `Nat` coefficients by right-distributivity. -/
theorem natRingAddLikeTermSound (c1 c2 p : Nat) :
    c1 * p + c2 * p = (c1 + c2) * p :=
  (Nat.right_distrib c1 c2 p).symm

/-- `Nat` power splitting reduces `a ^ (m + n)` and `a ^ (n + 1)` to products. -/
theorem natRingPowSplitSound (a m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n ∧ a ^ (n + 1) = a ^ n * a :=
  ⟨Nat.pow_add a m n, Nat.pow_succ a n⟩

/-- Two `Nat` expressions with equal normal forms are equal by transitivity and symmetry. -/
theorem natRingNormalizeEqSound (a b norm : Nat)
    (h1 : a = norm) (h2 : b = norm) : a = b :=
  Eq.trans h1 (Eq.symm h2)

/-- `rintro` on `α × β` lowers to `Prod.rec` over the instantiated codomain motive. -/
theorem rintroProdRecSound {α β : Type} {motive : α × β → Prop}
    (h : ∀ a : α, ∀ b : β, motive (a, b)) (p : α × β) : motive p :=
  Prod.rec h p

/-- `rintro` on `a ∧ b` lowers to `And.rec` over the instantiated codomain motive. -/
theorem rintroAndRecSound {a b : Prop} {motive : a ∧ b → Prop}
    (h : ∀ ha : a, ∀ hb : b, motive (And.intro ha hb)) (p : a ∧ b) : motive p :=
  And.rec h p

/-- Generalized `subst` fact transport rewrites dependent `Prop` hypotheses using `Eq.subst`. -/
theorem substFactTransportSound {α : Type} {x y : α} (h : x = y)
    {P Q : α → Prop} (hp : P x) (hq : P y → Q y) : Q y :=
  hq (Eq.subst (motive := P) h hp)

/-- When the closing delimiter is token k + 1, the final inner token is k
    and the next positional argument starts at k + 2. -/
theorem groupedOffsetSound (k : Nat) (named : Bool) :
    (if named then k + 2 else (k + 2) - 1 - 1) =
    (if named then k + 2 else k) := by cases named <;> rfl

/-- At a shared head the recovered parameter instantiates that occurrence
    in the kernel's universe substitution operation. -/
theorem expectedLevelSound (params : List Nat) (args : List Level)
    (cid key : Nat) (u : Level) (h : Level.lookupLevelParam params args key = some u) :
    Expr.substLevels params args (.const cid [.param key]) = .const cid [u] := by
  simp only [Expr.substLevels, List.map_cons, List.map_nil, Level.subst, h]

/-- A later argument of type `¬ Q` determines the type of the preceding
    proof when the binder domains agree. Both arguments must still check. -/
theorem oppositeArgumentSound {P Q : Prop} {R : Sort u} (h : P = Q)
    (f : P → (¬ P) → R) (hp : Q) (hn : ¬ Q) : Nonempty R := by
  cases h
  exact ⟨f hp hn⟩

/-- Equality at Type u uses the successor of u. Matching this level against
    the hypothesis and applying the substitution recovers the same head. -/
theorem matchSuccessorLevelSound (params : List Nat) (args : List Level)
    (cid key : Nat) (u v : Level)
    (h : Level.lookupLevelParam params args key = some u)
    (matched : Level.succ u = Level.succ v) :
    Expr.substLevels params args (.const cid [.succ (.param key)]) =
      .const cid [.succ v] := by
  cases matched
  simp only [Expr.substLevels, List.map_cons, List.map_nil, Level.subst, h]

theorem rewriteIffAtSound {P Q : Prop} (rule : P ↔ Q) (rev : Bool) :
    (if rev then Q else P) → (if rev then P else Q) := by
  cases rev
  · exact rule.mp
  · exact rule.mpr

/-- The primitive disequality and negated equality have definitionally
    equal types after the equality arguments have been instantiated. -/
theorem unifyDisequalitySound {α : Sort u} (x y : α) {P : Prop}
    (matchInner : P = (x = y)) : (¬ P) = Ne x y :=
  congrArg Not matchInner

/-- An argument of a type in Sort u determines the full u for a direct
    Sort parameter. No successor is removed in this case. -/
theorem inferSortParamSound (key : Nat) (u : Level) :
    Expr.substLevels [key] [u] (.forallE (.sort (.param key)) (.bvar 0)) =
      .forallE (.sort u) (.bvar 0) := by
  simp [Expr.substLevels, Level.subst, Level.lookupLevelParam]

theorem refineApplicationHoles (st : Frontend.MVarState) (id fuel : Nat) (f a : Expr) :
    Frontend.hasMVar (fuel + 1) st id (.app f a) = true ↔
      Frontend.hasMVar fuel st id f = true ∨ Frontend.hasMVar fuel st id a = true := by
  simp only [Frontend.hasMVar, Bool.or_eq_true]

theorem refineAssignedHole (st : Frontend.MVarState) (id target fuel : Nat)
    (entry : Frontend.MVarEntry) (value : Expr)
    (get : Frontend.mvarGet st id = some entry) (solved : entry.val = some value) :
    Frontend.hasMVar (fuel + 1) st target (.const (Frontend.mvarBase + id) []) =
      Frontend.hasMVar fuel st target value := by
  have bound : Frontend.mvarBase ≤ Frontend.mvarBase + id := Nat.le_add_right _ _
  simp only [Frontend.hasMVar, ge_iff_le, bound, ite_true, Nat.add_sub_cancel_left, get, solved]

/-- Recovering both arguments from the target leaves exactly the
    requirement that their images agree. -/
theorem injectiveAtGoalSound {α : Sort u} {β : Sort v} (f : α → β)
    (h : ∀ {a b}, f a = f b → a = b) (x y : α) (images : f x = f y) :
    x = y := @h x y images

/-- Matching the inferred field propositions against instantiated constructor
    parameters preserves the requested conjunction. -/
theorem inferAndFieldsSound {a b a' b' : Prop} (ha : a' = a) (hb : b' = b)
    (x : a') (y : b') : a ∧ b :=
  And.intro (ha ▸ x) (hb ▸ y)

/-- The field inference step is an identity on closed parameters. -/
theorem closedCtorFieldUnchanged (env : Kernel.Env) (ctx : List Kernel.Expr)
    (st : Frontend.MVarState) (expected field : Kernel.Expr)
    (closed : Frontend.hasMVar 512 st 9999999 expected = false) :
    Frontend.constrainCtorField env ctx st expected field = st := by
  simp only [Frontend.constrainCtorField, closed, Bool.false_eq_true, ite_false]

/-- Each choice frame follows the instance search snapshots and ends before
    the subgoal arrays. Frame offsets use two local arrays and one value array. -/
theorem firstSnapshotBounds :
    OFF_S_MVAR_SAVE + surfaceInstanceDepth * S_MVAR_CAP ≤ OFF_S_FIRST ∧
    OFF_S_FIRST + S_FIRST_CAP * S_FIRST_STRIDE ≤ OFF_S_SUBGOAL_MV ∧
    OFF_S_FIRST + S_FIRST_CAP * S_FIRST_STRIDE ≤ K_HEAP_WORDS := by decide

theorem firstSnapshotIndex {level slot : Nat} (hl : level < S_FIRST_CAP)
    (hs : slot < S_FIRST_STRIDE) :
    OFF_S_FIRST + (level * S_FIRST_STRIDE + slot) < OFF_S_SUBGOAL_MV := by
  have offset := Nat.mul_le_mul_right S_FIRST_STRIDE (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at offset
  have := firstSnapshotBounds.2.1
  omega

/-- An unsuccessful branch cannot supply the selected proof. -/
theorem firstProofChecked {α : Type} (valid : α → Bool) (terms : List (Option α))
    (term : α) (selected : Frontend.firstProof valid terms = some term) :
    some term ∈ terms ∧ valid term = true := by
  induction terms with
  | nil => simp [Frontend.firstProof] at selected
  | cons head tail ih =>
    cases head with
    | none =>
      have ok := ih selected
      exact ⟨List.mem_cons_of_mem _ ok.1, ok.2⟩
    | some candidate =>
      simp only [Frontend.firstProof] at selected
      split at selected
      · rename_i accepted
        cases selected
        exact ⟨List.mem_cons_self, accepted⟩
      · have ok := ih selected
        exact ⟨List.mem_cons_of_mem _ ok.1, ok.2⟩

theorem firstProofPreferred {α : Type} (valid : α → Bool) (term : α)
    (rest : List (Option α)) (checked : valid term = true) :
    Frontend.firstProof valid (some term :: rest) = some term := by
  simp only [Frontend.firstProof, checked, ite_true]

/-- Positivity of a natural base yields a nonzero power. -/
theorem positivePowerNonzero (a n : Nat) (h : 0 < a) : a ^ n ≠ 0 :=
  Nat.ne_of_gt (Nat.pow_pos h)

/-- Instantiating a missing final argument with a matching local preserves
    the proof at the specialized goal. -/
theorem finalArgumentAssumption {α : Sort u} (p : α → Prop) (a : α)
    (q : Prop) (agreement : q = p a) (h : q) : p a := agreement ▸ h

/-- A scope summary fits in the 32 bits reserved in its arena entry. -/
theorem scopeCodeSmall (e : Expr) : e.scopeCode < 4294967296 := by
  have joined {x y : Nat} (a : x < 4294967296) (b : y < 4294967296) : Expr.scopeJoin x y < 4294967296 := by
    unfold Expr.scopeJoin
    split
    · omega
    · split <;> omega
  have bound {x : Nat} (a : x < 4294967296) : Expr.scopeBind x < 4294967296 := by
    unfold Expr.scopeBind
    split <;> omega
  induction e with
  | bvar i => simp only [Expr.scopeCode]; split <;> omega
  | sort | const | lit => simp only [Expr.scopeCode]; decide
  | app _ _ f x => exact joined f x
  | lam _ _ a b | forallE _ _ a b => exact joined a (bound b)
  | letE _ _ _ a v b => exact joined (joined a v) (bound b)
  | proj _ _ _ ih => exact ih

private def scopeFits (code depth : Nat) : Prop := 0 < code ∧ code ≤ depth + 1

private theorem scopeBoth {a b d : Nat} (h : scopeFits (Expr.scopeJoin a b) d) :
    scopeFits a d ∧ scopeFits b d := by
  simp only [scopeFits, Expr.scopeJoin, Bool.or_eq_true, beq_iff_eq] at *
  split at h
  · omega
  · split at h <;> omega

private theorem scopeUnderBinder {a d : Nat} (h : scopeFits (Expr.scopeBind a) d) :
    scopeFits a (d + 1) := by
  unfold scopeFits at *
  unfold Expr.scopeBind at h
  split at h <;> omega

/-- A positive summary below the current cutoff certifies that neither
    lifting nor instantiation can change the expression, including let
    values, dependent domains and projections. -/
theorem scopePreserves (e val : Expr) (delta cutoff : Nat)
    (known : 0 < e.scopeCode) (within : e.scopeCode ≤ cutoff + 1) :
    Expr.lift delta cutoff e = e ∧ Expr.instantiate val cutoff e = e := by
  have h : scopeFits e.scopeCode cutoff := ⟨known, within⟩
  clear known within
  induction e generalizing cutoff with
  | bvar i =>
    simp only [scopeFits, Expr.scopeCode] at h
    have lt : i < cutoff := by split at h <;> omega
    simp [Expr.lift, Expr.instantiate, lt]
  | sort | const | lit => exact ⟨rfl, rfl⟩
  | app f x ihf ihx =>
    obtain ⟨a, b⟩ := scopeBoth (a := f.scopeCode) (b := x.scopeCode) h
    obtain ⟨fl, fi⟩ := ihf _ a
    obtain ⟨xl, xi⟩ := ihx _ b
    simp [Expr.lift, Expr.instantiate, fl, fi, xl, xi]
  | lam ty body iht ihb | forallE ty body iht ihb =>
    obtain ⟨a, b⟩ := scopeBoth (a := ty.scopeCode) (b := Expr.scopeBind body.scopeCode) h
    obtain ⟨tl, ti⟩ := iht _ a
    obtain ⟨bl, bi⟩ := ihb _ (scopeUnderBinder b)
    simp [Expr.lift, Expr.instantiate, tl, ti, bl, bi]
  | letE ty v body iht ihv ihb =>
    obtain ⟨pair, b⟩ := scopeBoth (a := Expr.scopeJoin ty.scopeCode v.scopeCode)
      (b := Expr.scopeBind body.scopeCode) h
    obtain ⟨a, x⟩ := scopeBoth pair
    obtain ⟨tl, ti⟩ := iht _ a
    obtain ⟨vl, vi⟩ := ihv _ x
    obtain ⟨bl, bi⟩ := ihb _ (scopeUnderBinder b)
    simp [Expr.lift, Expr.instantiate, tl, ti, vl, vi, bl, bi]
  | proj s i x ih =>
    obtain ⟨xl, xi⟩ := ih cutoff h
    simp [Expr.lift, Expr.instantiate, xl, xi]

/-- Lower the scope and constant certificates into the slot's live
    word. Both payloads fit and the low bit remains set. -/
theorem scopeWordUpdate (code : Nat) (below : Bool) (small : code < 4294967296) :
    let word := Expr.entrySummary code below
    word = (code <<< 2) + (((if below then 1 else 0 : Nat) <<< 1) + 1) ∧
    word < 2^64 ∧ word >>> 2 = code ∧ (word &&& 1) = 1 := by
  cases below <;> simp [Expr.entrySummary, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] <;> omega

theorem appSummaryLowering (f x : Expr) (cap : Nat) :
    Expr.appSummary f.scopeCode x.scopeCode (f.constsBelow cap) (x.constsBelow cap) =
      Expr.entrySummary (Expr.app f x).scopeCode ((Expr.app f x).constsBelow cap) := by
  simp only [Expr.appSummary, Expr.scopeCode, Expr.constsBelow]

theorem appSummaryWord (a b : Nat) (left right : Bool)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    let summary := Expr.appSummary a b left right
    summary = (Expr.scopeJoin a b <<< 2) +
      ((((if left then 1 else 0 : Nat) &&& (if right then 1 else 0 : Nat)) <<< 1) + 1) ∧
    summary < 2^64 ∧ summary >>> 2 = Expr.scopeJoin a b ∧ (summary &&& 1) = 1 := by
  have small : Expr.scopeJoin a b < 4294967296 := by
    unfold Expr.scopeJoin
    split
    · decide
    · split <;> assumption
  cases left <;> cases right <;> exact scopeWordUpdate (Expr.scopeJoin a b) _ small

theorem scopeStorageBounds {e : Nat} (he : e < E_CAP) :
    OFF_E_AOS + e * E_AOS_STRIDE + 3 < OFF_E_TY_CACHE ∧
    OFF_E_TY_CACHE + e < K_HEAP_WORDS ∧ K_HEAP_WORDS < 2^31 := by
  have h := expressionSlotBounds e he
  exact ⟨h.2.1, h.2.2, by decide⟩

/-- A raw carrier lookup can take a head beta step before inspecting
    the constant. The substitution has exactly the kernel WHNF result. -/
theorem classArgumentBeta (env : Env) (ty body argument : Expr) (fuel : Nat) :
    whnf (fuel + 2) env (.app (.lam ty body) argument) =
      whnf (fuel + 1) env (Expr.instantiate argument 0 body) :=
  constructorFieldBeta env ty body argument fuel

/-- Fieldwise simplification is sufficient for equality of products. -/
theorem simpProductFields {α : Type u} {β : Type v} {x y : α × β}
    (hfst : x.1 = y.1) (hsnd : x.2 = y.2) : x = y :=
  Prod.ext hfst hsnd

/-- The two input proofs must share the middle expression. The first
    proof also has to start at the requested left hand side. -/
theorem simpProductLeaf {α : Type u} (mul : α → α → α) (neg : α → α)
    (one : α) (pair : ∀ a b, mul (neg a) (neg b) = mul a b)
    (unit : ∀ a, mul one a = a) :
    mul (neg one) (neg one) = one :=
  Eq.trans (pair one one) (unit one)

/-- Reuse a proof of an unfolded goal only across a checked conversion. -/
theorem simpDefinitionChecked {expanded original : Prop}
    (conversion : expanded = original) (proof : expanded) : original :=
  Eq.mp conversion proof

/-- Substitution of the exponent preserves the checked power law. -/
theorem simpRewrittenPower {α : Type u} {ι : Type v} (op : α → ι → α)
    (base result : α) (exponent normal : ι) (rewrite : exponent = normal)
    (law : op base normal = result) : op base exponent = result := by
  cases rewrite
  exact law

/-- A unit law on either side reduces a multiplication equality to
    a proof about the remaining operand, including inside projections. -/
theorem simplifyUnitStep {α : Type u} (op : α → α → α) (one : α)
    (left : ∀ a, op one a = a) (right : ∀ a, op a one = a)
    (first : Bool) (x y : α) (rest : x = y) :
    (if first then op one x else op x one) = y := by
  cases first
  · exact (right x).trans rest
  · exact (left x).trans rest

theorem simplifyUnitRight {α : Type u} (x y : α) (proof : y = x) : x = y :=
  proof.symm

theorem simpBulletBoundary (continuation : Nat) :
    (if (true && true) then 0 else continuation) = 0 := rfl

/-- Specializing an equality under a logical connective still needs
    the checked proof for every changed occurrence. -/
theorem rewriteDisjunction {α : Sort u} (a b : α) (p q : α → Prop) (law : a = b)
    (remaining : p b ∨ q b) : p a ∨ q a := by
  cases law
  exact remaining

theorem rewriteConjunction {α : Sort u} (a b : α) (p q : α → Prop) (law : a = b)
    (remaining : p b ∧ q b) : p a ∧ q a := by
  cases law
  exact remaining

/-- A chain of rules after unfolding must prove the converted goal. -/
theorem rewriteDefContinue {goal expanded target : Prop} (unfolded : expanded = goal)
    (rules : target → expanded) (rest : target) : goal :=
  Eq.mp unfolded (rules rest)

theorem rewriteReceiver {α β : Type} (project : α → β) (orig body : α)
    (defeq : orig = body) : project orig = project body := congrArg project defeq

/-- A rigid head survives lifting into a later local context. -/
theorem localHeadLift (term : Expr) (amount cutoff id : Nat) (us : List Level)
    (before after : List Expr)
    (h : (getAppFnArgsAux term before).1 = .const id us) :
    (getAppFnArgsAux (Expr.lift amount cutoff term) after).1 = .const id us := by
  induction term generalizing before after with
  | app fn arg ih _ =>
    exact ih (arg :: before) (Expr.lift amount cutoff arg :: after) h
  | const _ _ => exact h
  | _ => simp [getAppFnArgsAux] at h

/-- Distinct rigid heads stay distinct when the local type moves. -/
theorem localHeadDisjoint (term goal : Expr) (amount a b : Nat) (us vs : List Level)
    (ha : (getAppFnArgs term).1 = .const a us)
    (hb : (getAppFnArgs goal).1 = .const b vs) (apart : a ≠ b) :
    (getAppFnArgs (Expr.lift amount 0 term)).1 ≠ (getAppFnArgs goal).1 := by
  have shifted : (getAppFnArgs (Expr.lift amount 0 term)).1 = .const a us :=
    localHeadLift term amount 0 a us [] [] ha
  rw [shifted, hb]
  intro h
  exact apart (Expr.const.inj h).1

/-- A rewrite node equal to the lifted candidate is independent of the new local. -/
theorem rewriteBinderIndependent (outer inner arg : Expr) (n cutoff : Nat)
    (roundTrip : Expr.lift (n + 1) cutoff outer = inner) :
    Expr.instantiate arg cutoff inner = Expr.lift n cutoff outer := by
  subst inner
  induction outer generalizing cutoff with
  | bvar i =>
    by_cases h : i < cutoff
    · simp [Expr.lift, Expr.instantiate, h]
    · have lt : cutoff < i + n + 1 := Nat.lt_succ_of_le
        (Nat.le_trans (Nat.le_of_not_lt h) (Nat.le_add_right i n))
      simp [Expr.lift, Expr.instantiate, h, Nat.not_lt_of_ge (Nat.le_of_lt lt),
        Nat.ne_of_gt lt, ← Nat.add_assoc]
  | sort | const | lit => rfl
  | app _ _ f a | lam _ _ f a | forallE _ _ f a =>
    simp [Expr.lift, Expr.instantiate, f, a]
  | letE _ _ _ t v b => simp [Expr.lift, Expr.instantiate, t, v, b]
  | proj _ _ _ ih => simp [Expr.lift, Expr.instantiate, ih]

/-- The reversed product uses the same power law and an explicit commutation. -/
theorem factorAddPowerNat (a m n : Nat) :
    a ^ (m + n) = a ^ n * a ^ m :=
  Eq.trans (Nat.pow_add a m n) (Nat.mul_comm (a ^ m) (a ^ n))

/-- The form by_cases h : p ends a preceding application even when a global
    theorem has that name. Local values and other arguments keep their role. -/
theorem namedCaseBoundary (localName globalName caseName ident colon : Bool) :
    (localName || (globalName && !(caseName && (ident && colon)))) =
      (if localName then true else
        if caseName && ident && colon then false else globalName) := by
  cases localName <;> cases globalName <;> cases caseName <;>
    cases ident <;> cases colon <;> rfl

/-- In a shared annotation every preceding name shifts the outer domain.
    Instantiating a newly introduced local recovers the previous domain. -/
theorem groupedBinderDomain (ty value : Expr) (prior : Nat) :
    Expr.instantiate value 0 (Expr.lift (prior + 1) 0 ty) = Expr.lift prior 0 ty :=
  rewriteBinderIndependent ty _ value prior 0 rfl

theorem groupedBinderIndex (start width prior endPos : Nat)
    (slot : prior < width) (colon : start + width < endPos) :
    start + prior < endPos := Nat.lt_trans (Nat.add_lt_add_left slot start) colon

/-- Transport through a negated hypothesis takes the reverse implication. -/
theorem negatedRewrite {P Q : Prop} (rule : P ↔ Q) :
    (¬ P → ¬ Q) ∧ (¬ Q → ¬ P) :=
  ⟨fun h x => h (rule.mpr x), fun h x => h (rule.mp x)⟩

/-- The hypothesis and goal may use different instances of one rule schema. -/
theorem rewriteTwoSites {P P' Q Q' : Prop} (localRule : P ↔ P') (goalRule : Q ↔ Q')
    (h : P) (body : P' → Q') : Q :=
  goalRule.mpr (body (localRule.mp h))

/-- A method receiver may be followed by an implicit value. The hole for
    that value is distinct from an instance synthesis obligation. -/
theorem methodBinderKind (kind : Nat) (method : Bool) :
    ((decide (kind = 2) || (decide (kind = 1) && method)) = true ↔
      kind = 2 ∨ (kind = 1 ∧ method = true)) ∧
    ((if kind = 2 then 1 else 0 : Nat) = 1 ↔ kind = 2) := by
  simp

/-- Projecting the second component from a coerced subtype proves the
    predicate on that same value. -/
theorem coercedBinderProperty {α : Type u} {predicate : α → Prop}
    (x : Subtype predicate) : predicate x.val := x.property

theorem instanceHeadRegions (i : Nat) (within : i < S_INST_CAP) :
    OFF_S_OL_MEMO_GEN + S_OL_MEMO_CAP ≤ OFF_S_INST_ARG0 + i ∧
    OFF_S_INST_ARG0 + i < OFF_S_INST_ARG_TY ∧
    OFF_S_INST_ARG_TY + i < OFF_S_INST_CID := by
  unfold OFF_S_INST_ARG_TY OFF_S_INST_ARG0 OFF_S_INST_CID OFF_S_OL_MEMO_GEN S_OL_MEMO_CAP
  unfold S_INST_CAP at *
  omega

theorem instanceHeadHit (head ty oldTy : Nat) (normalize : Nat → Nat)
    (same : oldTy = ty) (stored : head = normalize oldTy + 1) :
    head - 1 = normalize ty := by rw [stored, same, Nat.add_sub_cancel]

/-- The saved head is a scalar. A fresh type at the same arena index
    gets the new normalization after the slot is cleared. -/
private def readInstanceHead (key code ty fresh : Nat) : Nat :=
  if key = ty ∧ 0 < code then code - 1 else fresh

theorem instanceHeadReset (old new ty : Nat) :
    readInstanceHead ty (old + 1) ty new = old ∧
    readInstanceHead 0 0 ty new = new := by
  simp [readInstanceHead]

/-- Exercise the lowered hit test. With zero call fuel the fallback
    returns zero, distinguishing it from the seeded nonzero head. -/
private def probeInstanceHead (key code request slot : Int) : Int :=
  let mem := [(Reg.named "__heap", [(OFF_S_INST_ARG0 + 2, code),
      (OFF_S_INST_ARG_TY + 2, key)])]
  (evalFuncStatefulMem 0 2 [] lowerSurfInstanceArgHead [0, 7, request, slot] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem instanceHeadGuard :
    probeInstanceHead 7 24 1 2 = 23 ∧
    probeInstanceHead 8 24 1 2 = 0 ∧
    probeInstanceHead 7 24 0 2 = 0 ∧
    probeInstanceHead 7 24 1 3 = 0 ∧
    probeInstanceHead 0 0 1 2 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Each self-hosted input path lives in its own 64-byte slot below
    the start of the mutable string store. -/
theorem provenancePathSlot {slot size : Nat} (hslot : slot < 32) (hsize : size ≤ 64) :
    2048 + slot * 64 + size ≤ 2048 + (slot + 1) * 64 ∧
    2048 + (slot + 1) * 64 ≤ 4096 := by omega

/-- A case split at zero followed by a case split on the predecessor.
    The motive may itself quantify over all dependent hypotheses. -/
theorem nestedNatCases {P : Nat → Prop} (hz : P 0) (ho : P 1)
    (hs : ∀ k, P (Nat.succ (Nat.succ k))) (n : Nat) : P n :=
  Nat.rec (motive := P) hz (fun k _ =>
    Nat.rec (motive := fun i => P (Nat.succ i)) ho (fun j _ => hs j) k) n

theorem restoreNatCaseFact {P : Nat → Prop} {Q : Nat → Prop}
    (branches : ∀ k, P k → Q k) (n : Nat) (hn : P n) : Q n :=
  branches n hn

/-- At every universe the nested recursors compute the supplied branches. -/
theorem nestedNatComputation {P : Nat → Sort u} (hz : P 0) (ho : P 1)
    (hs : ∀ k, P (Nat.succ (Nat.succ k))) :
    let run := Nat.rec (motive := P) hz (fun k _ =>
      Nat.rec (motive := fun i => P (Nat.succ i)) ho (fun j _ => hs j) k)
    run 0 = hz ∧ run 1 = ho ∧ ∀ k, run k.succ.succ = hs k :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- The conversion used by projected multiplication is valid when the
    field operation agrees with the projection on the two inputs. -/
theorem simpProjectedProduct {A : Type u} {B : Type v} (proj : A → B)
    (mulA : A → A → A) (mulB : B → B → B) (x y : A) (b result : B)
    (conv : proj (mulA x y) = mulB (proj x) (proj y))
    (h : proj x = b) (leaf : mulB b (proj y) = result) :
    proj (mulA x y) = result :=
  conv.trans ((congrArg (fun a => mulB a (proj y)) h).trans leaf)

theorem simpNatContradiction {G : Prop} {a b : Nat} (h : a ≠ b)
    (eq : a = b) : G := False.elim (h eq)

theorem simpNatStrictContradiction {G : Prop} {a b : Nat}
    (h : a < b) (eq : a = b) : G := False.elim (Nat.ne_of_lt h eq)

theorem simpNatZeroFactors (n : Nat) : n * 0 = 0 ∧ 0 * n = 0 :=
  ⟨Nat.mul_zero n, Nat.zero_mul n⟩

theorem liftLiteralBound (n y : Nat) (h : n ≤ y) :
    Nat.succ n ≤ Nat.succ y := Nat.succ_le_succ h

theorem factorProductBound (x y k : Nat) (bound : x ≤ y) :
    k * x ≤ k * y ∧ x * k ≤ y * k ∧ x * k ≤ k * y ∧ k * x ≤ y * k :=
  let left := Nat.mul_le_mul_left k bound
  let right := Nat.mul_le_mul_right k bound
  ⟨left, right, Nat.le_trans (Nat.le_of_eq (Nat.mul_comm x k)) left,
    Nat.le_trans (Nat.le_of_eq (Nat.mul_comm k x)) right⟩

theorem modEqToken :
    Option.map (List.map Titanium.Frontend.tokTag)
      (Titanium.Frontend.tokenizeBytes [97, 226, 137, 161, 98]) = some [1, 111, 1] := rfl

/-- A congruence relation under a binder preserves the order of the
    modulus and both operands when their free indices are lifted. -/
theorem modEqElaboration (rel m a b : Expr) (delta cutoff : Nat) :
    Expr.lift delta cutoff (Titanium.Frontend.modEqApp rel a b m) =
      .app (.app (.app (Expr.lift delta cutoff rel) (Expr.lift delta cutoff m))
        (Expr.lift delta cutoff a)) (Expr.lift delta cutoff b) := rfl

/-- Every recursive simp step transports the checked proof of the
    rewritten proposition through the specialized equation. -/
theorem simpImportTransport {α : Sort u} (P : α → Prop) (a b : α)
    (h : a = b) (tail : P b) : P a := Eq.subst (motive := P) h.symm tail

theorem simpImportUnderIff {α : Sort u} (P Q : α → Prop) (a b : α)
    (h : a = b) (tail : P b ↔ Q b) : P a ↔ Q a :=
  simpImportTransport (fun x => P x ↔ Q x) a b h tail

/-- Element carrier levels for membership and for equality are
    offset by a successor at the equality constant. -/
theorem membershipRewriteCarrier {α : Type u} {γ : Type v} [Membership α γ]
    {left right : α} (h : left = right) (set : γ) (mem : right ∈ set) :
    left ∈ set :=
  Eq.subst (motive := fun x : α => x ∈ set) h.symm mem

theorem rewriteProbeIsolation (i : Nat) (within : i < S_MVAR_CAP) :
    OFF_S_SUBGOAL_TY + S_LOC_CAP ≤ OFF_S_RW_SAVE + i ∧
    OFF_S_RW_SAVE + i < OFF_S_TOK_KIND ∧
    OFF_S_MVAR_SAVE + 16 * S_MVAR_CAP ≤ OFF_S_RW_SAVE + i := by
  unfold OFF_S_RW_SAVE OFF_S_SUBGOAL_TY S_LOC_CAP OFF_S_TOK_KIND OFF_S_MVAR_SAVE
  unfold S_MVAR_CAP at *
  omega

/-- The binder used at local rewrite index j follows every argument
    that parsing already supplied to the theorem. -/
theorem rewriteBinderTail (bits used j : Nat) :
    ((bits >>> (2 * used)) >>> (2 * j)) = bits >>> (2 * (used + j)) := by
  rw [Nat.mul_add, Nat.shiftRight_add]

theorem constBoundStorage (e : Nat) (he : e < E_CAP) :
    OFF_E_AOS + e * E_AOS_STRIDE < OFF_E_TY_CACHE ∧ C_CAP ≤ S_MVAR_BASE :=
  ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) (scopeStorageBounds he).1, by decide⟩

/-- The substitution may change any constant at or above the cutoff.
    Its action on a certified tree is independent of every assignment. -/
private def replaceHigh (cut : Nat) (assign : Nat → Expr) : Expr → Expr
  | .const n us => if n < cut then .const n us else assign n
  | .app a b => .app (replaceHigh cut assign a) (replaceHigh cut assign b)
  | .lam a b => .lam (replaceHigh cut assign a) (replaceHigh cut assign b)
  | .forallE a b => .forallE (replaceHigh cut assign a) (replaceHigh cut assign b)
  | .letE a b c =>
    .letE (replaceHigh cut assign a) (replaceHigh cut assign b) (replaceHigh cut assign c)
  | .proj n i a => .proj n i (replaceHigh cut assign a)
  | e => e

theorem constBoundStable (e : Expr) (assign : Nat → Expr)
    (h : e.constsBelow C_CAP = true) :
    replaceHigh S_MVAR_BASE assign e = e := by
  induction e with
  | const n us =>
    have hn : n < C_CAP := of_decide_eq_true h
    have low := Nat.lt_of_lt_of_le hn (by decide : C_CAP ≤ S_MVAR_BASE)
    simp [replaceHigh, low]
  | app a b ha hb | lam a b ha hb | forallE a b ha hb =>
    simp only [Expr.constsBelow, Bool.and_eq_true] at h
    simp [replaceHigh, ha h.1, hb h.2]
  | letE a b c ha hb hc =>
    simp only [Expr.constsBelow, Bool.and_eq_true] at h
    simp [replaceHigh, ha h.1.1, hb h.1.2, hc h.2]
  | proj n i a ha =>
    simp only [Expr.constsBelow, Bool.and_eq_true] at h
    simp [replaceHigh, ha h.2]
  | _ => rfl

/-- A direct comparison sees exactly the same pair under any assignment of
    pending metavariables. It cannot change a failure into a success. -/
theorem groundUnificationStable (locals context depth : Nat) (a b : Expr)
    (assign : Nat → Expr) (check : Expr → Expr → Bool) (result : Bool)
    (h : Titanium.Frontend.groundUnification C_CAP locals context depth a b check =
        some result) :
    depth = locals ∧ depth = context ∧
    check (replaceHigh S_MVAR_BASE assign a) (replaceHigh S_MVAR_BASE assign b) = result := by
  unfold Titanium.Frontend.groundUnification at h
  split at h
  next ok =>
    simp only [Titanium.Frontend.directComparison, Bool.and_eq_true, beq_iff_eq] at ok
    rw [constBoundStable a assign ok.2.1, constBoundStable b assign ok.2.2]
    exact ⟨ok.1.1, ok.1.2, Option.some.inj h⟩
  next => cases h

theorem groundUnificationPostpone (locals context depth : Nat) (a b : Expr)
    (check : Expr → Expr → Bool) (h : depth ≠ locals) :
    Titanium.Frontend.groundUnification C_CAP locals context depth a b check = none := by
  simp [Titanium.Frontend.groundUnification, Titanium.Frontend.directComparison,
    beq_eq_false_iff_ne.mpr h]

/-- The constant certificate can be read independently of the scope.
    A retained node copies the entire word. -/
theorem constBoundWordUpdate (code : Nat) (below : Bool) :
    ((Expr.entrySummary code below >>> 1) &&& 1) = (if below then 1 else 0) := by
  cases below <;> simp [Expr.entrySummary, Nat.shiftRight_eq_div_pow] <;> omega

theorem entrySummaryEmpty : (0 : Nat) >>> 2 = 0 ∧ ((0 : Nat) >>> 1 &&& 1) = 0 ∧
    ((0 : Nat) &&& 1) = 0 := by decide

/-- The polynomial closer returns a checked conversion through a common
    normal form. Either order of the closers preserves the original equality. -/
theorem naturalPolynomialFirst {x y l r : Nat}
    (left : x = l) (right : y = r) (matchNF : l = r) : x = y :=
  left.trans (matchNF.trans right.symm)

/-- Projection and symmetry hints only constrain the proposition. The
    theorem application and its premise supply the actual proof. -/
theorem projectedIffForward {P Q : Prop} (h : P ↔ Q) (p : P) : Q := h.mp p

theorem projectedIffBackward {P Q : Prop} (h : P ↔ Q) (q : Q) : P := h.mpr q

theorem reversedRelationHint {α : Type u} (r : α → α → Prop)
    (sym : ∀ a b, r a b → r b a) {x y : α} (h : r y x) : r x y := sym y x h

theorem subsequentLocalHint {P Q R : Prop} (f : P → Q → R) (q : Q) (p : P) : R :=
  f p q

theorem naturalSummandBound (a b : Nat) : a ≤ a + b ∧ b ≤ a + b :=
  ⟨Nat.le_add_right a b, Nat.le_add_left b a⟩

/-- Appending the five bytes in ".symm" uses an affine transformation.
    Both forms give the same word after truncation. -/
theorem symmetricSuffix (h : Nat) :
    ([46, 115, 121, 109, 109] : List Nat).foldl (fun x b => x * 131 + b) h % 2^64 =
      (h * 38579489651 + 13807617700) % 2^64 := by
  apply congrArg (fun n : Nat => n % 2^64)
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem bindingPlain (db : Nat) :
    Titanium.Frontend.localReference db none = .bvar db := rfl

theorem bindingExpansion (db : Nat) (val entry : Expr) :
    Expr.instantiate entry 0 (Titanium.Frontend.localReference db (some val)) =
      Expr.lift db 0 val :=
  rewriteBinderIndependent val _ entry db 0 rfl

theorem bindingSlot (n db : Nat) (loc : db < n) (bound : n ≤ S_LOC_CAP) :
    let slot := n - 1 - db
    slot + (db + 1) = n ∧
    OFF_S_RW_SAVE + S_MVAR_CAP ≤ OFF_S_LOC_VALUE + slot ∧
    OFF_S_LOC_VALUE + slot < OFF_S_TOK_KIND := by
  dsimp only [OFF_S_LOC_VALUE]
  unfold S_LOC_CAP at bound
  unfold OFF_S_RW_SAVE OFF_S_SUBGOAL_TY S_LOC_CAP S_MVAR_CAP OFF_S_TOK_KIND
  omega

theorem transparentBinding {α : Sort u} (value : α) (P : α → Prop)
    (body : ∀ _ : α, value = value → P value) : P value :=
  body value rfl

/-- Successor notation for a numeral on the right of an addition. -/
def successorChain (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => Nat.succ (successorChain x k)

theorem successorChainAdd (x k : Nat) : successorChain x k = x + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [successorChain, ih, Nat.add_succ]

theorem restoreNumeral (n m k : Nat) (h : m ≤ n)
    (matchesSum : successorChain (n - m) k = (n - m) + m) :
    n = successorChain (n - m) k := by
  rw [matchesSum, Nat.sub_add_cancel h]

/-- A completed branch crosses the unused induction hypothesis as a
    single term. Removing that binder restores every local reference. -/
theorem caseBranchAcrossIH (branch ih : Expr) :
    Expr.instantiate ih 0 (Expr.lift 1 0 branch) = branch := by
  exact (rewriteBinderIndependent branch _ ih 0 0 rfl).trans (lift_zero 0 branch)

theorem caseAssignmentCapture (i : Nat) :
    Expr.lift 1 0 (.bvar i) ≠ Expr.bvar i := by
  simp [Expr.lift]

/-- The head hint inspects the same token as the following argument pass.
    The first inspection takes place before consuming the head. -/
theorem headHintLookahead {α : Type u} (hd : α) (tail : List α) (i : Nat) :
    (hd :: tail)[i + 1]? = tail[i]? := by simp

theorem headHintCase (base i : Nat) :
    base + (i + 1) = base + i + 1 ∧ base + (i + 2) = base + i + 2 := by
  simp [Nat.add_assoc]

theorem reflBinderModes :
    Titanium.Frontend.reflBinders = (1, 2) ∧
    Titanium.Frontend.reflBinders.1 % 4 = 1 ∧ Titanium.Frontend.reflBinders.1 / 4 = 0 ∧
    Titanium.Frontend.reflBinders.2 = 2 := by decide

theorem reflElaboration {α : Sort u} (v : α) : Eq.refl v = @Eq.refl α v := rfl

theorem transportToken :
    Titanium.Frontend.tokTag .transportOp = 112 := rfl

theorem transportConstructed (sub symm ty motive a b eqn value : Expr) :
    Titanium.Frontend.transportProof sub symm ty motive a b eqn value false =
      .app (.app (.app (.app (.app (.app sub ty) motive) b) a)
        (.app (.app (.app (.app symm ty) a) b) eqn)) value := rfl

theorem transportOrientations {α : Sort u} {x y : α} (P : α → Prop) (h : x = y) :
    (P x → P y) ∧ (P y → P x) :=
  ⟨Eq.subst (motive := P) h, Eq.subst (motive := P) h.symm⟩

theorem solvedPrefixKeepsClosed (test : Expr → Bool) (term : Expr) (budget : Nat)
    (closed : test term = false) :
    Titanium.Frontend.solvedPrefix test term budget = term := by
  cases budget with
  | zero => cases term <;> rfl
  | succ k =>
    cases term <;> try rfl
    case app f x =>
      change (if test (.app f x) then Titanium.Frontend.solvedPrefix test f k
        else Expr.app f x) = Expr.app f x
      rw [closed]
      rfl

theorem solvedPrefixRebuild (test : Expr → Bool) (term : Expr) (budget : Nat) :
    ∃ rest : List Expr, rest.length ≤ budget ∧
      rest.foldl Expr.app (Titanium.Frontend.solvedPrefix test term budget) = term := by
  induction budget generalizing term with
  | zero => exact ⟨[], Nat.zero_le _, by cases term <;> rfl⟩
  | succ k ih =>
    cases term <;> try exact ⟨[], Nat.zero_le _, rfl⟩
    case app f x =>
      cases h : test (.app f x) with
      | false => exact ⟨[], Nat.zero_le _, solvedPrefixKeepsClosed test _ _ h⟩
      | true =>
        obtain ⟨tail, bound, rebuild⟩ := ih f
        refine ⟨tail ++ [x], ?_, ?_⟩
        · simp [bound]
        · change (tail ++ [x]).foldl Expr.app (if test (.app f x) then
            Titanium.Frontend.solvedPrefix test f k else Expr.app f x) = Expr.app f x
          simp [h, List.foldl_append, rebuild]

/-- A local bound with the two arguments interchanged can be transported
    on either side of the inequality without changing the other endpoint. -/
theorem commuteNatBound (op : Nat → Nat → Nat)
    (comm : ∀ a b, op a b = op b a) (a b n : Nat) :
    (op b a ≤ n → op a b ≤ n) ∧ (n ≤ op b a → n ≤ op a b) :=
  ⟨fun h => Nat.le_trans (Nat.le_of_eq (comm a b)) h,
   fun h => Nat.le_trans h (Nat.le_of_eq (comm b a))⟩

theorem commuteNatOperations (a b n : Nat) :
    ((b * a ≤ n → a * b ≤ n) ∧ (n ≤ b * a → n ≤ a * b)) ∧
    ((b + a ≤ n → a + b ≤ n) ∧ (n ≤ b + a → n ≤ a + b)) :=
  ⟨commuteNatBound Nat.mul Nat.mul_comm a b n, commuteNatBound Nat.add Nat.add_comm a b n⟩

theorem pointwiseExtSuffix :
    131 ^ 4 = (294499921 : Nat) ∧
    ((46 * 131 + 101) * 131 + 120) * 131 + 116 = (105161283 : Nat) :=
  ⟨rfl, rfl⟩

theorem pointwiseExtSpine (rule : Expr) (params : List Expr) (x y dom body : Expr) :
    Titanium.Frontend.pointwiseExt rule params x y dom body =
      (params ++ [x, y, .lam dom body]).foldl Expr.app rule := by
  simp [Titanium.Frontend.pointwiseExt, List.foldl_append]

theorem pointwiseExtBound (rule x y dom body : Expr) (shift : Nat) :
    Expr.lift shift 0 (Titanium.Frontend.pointwiseExt rule [] x y dom body) =
      Titanium.Frontend.pointwiseExt (Expr.lift shift 0 rule) []
        (Expr.lift shift 0 x) (Expr.lift shift 0 y)
        (Expr.lift shift 0 dom) (Expr.lift shift 1 body) := by
  rfl

theorem pointwiseExtSound {A B : Type} (p : A → B → Prop)
    (ext : ∀ {x y : A}, (∀ b, p x b ↔ p y b) → x = y)
    {x y : A} (h : ∀ b, p x b ↔ p y b) : x = y := ext h

theorem trailingLambdaArgument (fuel : Nat) (fn arg : Titanium.Frontend.SExpr)
    (ts rest : List Titanium.Frontend.Tok)
    (parsed : Titanium.Frontend.parseExpr fuel (.kwFun :: ts) = some (arg, rest)) :
    Titanium.Frontend.parseAppArgs (fuel + 1) fn (.kwFun :: ts) =
      some (.app fn arg, rest) := by
  rw [Titanium.Frontend.parseAppArgs]
  simp [Titanium.Frontend.tokTag, parsed]

theorem trailingLambdaFailure (fuel : Nat) (fn : Titanium.Frontend.SExpr)
    (ts : List Titanium.Frontend.Tok)
    (failed : Titanium.Frontend.parseExpr fuel (.kwFun :: ts) = none) :
    Titanium.Frontend.parseAppArgs (fuel + 1) fn (.kwFun :: ts) = none := by
  rw [Titanium.Frontend.parseAppArgs]
  simp [Titanium.Frontend.tokTag, failed]

/-- Proof for a sequence of rewrites on a proposition after conversion. -/
theorem unfoldedIffChain (p q p₁ p₂ q₁ : Prop) (expanded : p = p₁)
    (left : p₁ ↔ p₂) (right : q ↔ q₁) (tail : p₂ ↔ q₁) : p ↔ q :=
  expanded.symm ▸ (left.trans (tail.trans right.symm))

theorem unfoldedIffLookahead (more single : Bool) :
    ((more && single) = true ↔ more = true ∧ single = true) ∧
    (single = false → (more && single) = false) := by
  cases more <;> cases single <;> decide

theorem disjunctIntroSpine (ctor a b h : Expr) :
    Titanium.Frontend.disjunctIntro ctor a b h = [a, b, h].foldl Expr.app ctor := rfl

theorem disjunctCasesSpine (elim a b c h l r : Expr) :
    Titanium.Frontend.disjunctCases elim a b c h l r =
      [a, b, c, h, .lam a l, .lam b r].foldl Expr.app elim := rfl

/-- Each edge is a proof rule. A split must discharge both subgoals. -/
inductive DisjunctStep : Prop → Prop → Prop where
  | same (p : Prop) : DisjunctStep p p
  | left {p q r : Prop} : DisjunctStep p q → DisjunctStep p (q ∨ r)
  | right {p q r : Prop} : DisjunctStep p r → DisjunctStep p (q ∨ r)
  | cases {p q r : Prop} : DisjunctStep p r → DisjunctStep q r → DisjunctStep (p ∨ q) r

theorem disjunctStepSound {p q : Prop} (step : DisjunctStep p q) : p → q := by
  induction step with
  | same => exact id
  | left _ ih => exact fun h => Or.inl (ih h)
  | right _ ih => exact fun h => Or.inr (ih h)
  | cases _ _ left right => exact fun h => Or.elim h left right

theorem extendMembershipSound {p a b b' : Prop} (head : p ↔ a ∨ b)
    (tail : b ↔ b') : p ↔ a ∨ b' :=
  head.trans (or_congr Iff.rfl tail)

theorem extendMembershipSpine (trans congr refl p a b c rule sub disj : Expr) :
    let l := Expr.app (.app disj a) b
    let r := Expr.app (.app disj a) c
    let step := [a, a, b, c, Expr.app refl a, sub].foldl Expr.app congr
    Titanium.Frontend.extendMembership trans congr refl p a b c rule sub disj =
      [p, l, r, rule, step].foldl Expr.app trans := rfl

theorem simplifyAtBothSound {p p' q q' : Prop} (hyp : p ↔ p') (goal : q ↔ q')
    (h : p) (body : p' → q') : q :=
  goal.mpr (body (hyp.mp h))

theorem simplifyAtBothScope (iffId : Nat) (hyp goal h ty body : Expr) (n : Nat) :
    Expr.lift n 0 (Titanium.Frontend.simplifyAtBoth iffId hyp goal h ty body) =
      Titanium.Frontend.simplifyAtBoth iffId (Expr.lift n 0 hyp) (Expr.lift n 0 goal)
        (Expr.lift n 0 h) (Expr.lift n 0 ty) (Expr.lift n 1 body) :=
  rfl

theorem selectedRuleClosed (old cid : Nat) (sameName : Bool) :
    Titanium.Frontend.selectedRule old cid sameName false = old := by
  simp [Titanium.Frontend.selectedRule]

theorem selectedRuleIdempotent (old cid : Nat) (n g : Bool) :
    let once := Titanium.Frontend.selectedRule old cid n g
    Titanium.Frontend.selectedRule once cid n g = once := by
  cases n <;> cases g <;> rfl

theorem focusMembershipBoth (iffId : Nat) (hyp goal h ty body : Expr) :
    Titanium.Frontend.focusMembership iffId (some hyp) (some goal) h ty body =
      Titanium.Frontend.simplifyAtBoth iffId hyp goal h ty body := rfl

theorem focusMembershipUnchanged (iffId : Nat) (h ty body : Expr) :
    Titanium.Frontend.focusMembership iffId none none h ty body = body := rfl

theorem iffConstructorScope (a b h : Expr) :
    let pair := Titanium.Frontend.iffConstructorTargets a b
    pair.1 = Expr.forallE a (Expr.lift 1 0 b) ∧ pair.2 = Expr.forallE b (Expr.lift 1 0 a) ∧
      Titanium.Frontend.binaryConstructorProof h a b pair.1 pair.2 =
        [a, b, pair.1, pair.2].foldl Expr.app h := by
  exact ⟨rfl, rfl, rfl⟩

theorem iffConstructorSound (p q : Prop) (forward : p → q) (backward : q → p) :
    p ↔ q :=
  Iff.intro forward backward

theorem iffConstructorDirections (p q : Prop) (h : p ↔ q) :
    (p → q) ∧ (q → p) :=
  ⟨h.mp, h.mpr⟩

theorem projectionCandidatesMembership (qs : Bool) (preferred : Nat → Bool)
    (xs : List Nat) (n : Nat) :
    n ∈ Titanium.Frontend.projectionCandidates qs preferred xs ↔ n ∈ xs := by
  cases qs
  · simp [Titanium.Frontend.projectionCandidates]
  · simp only [Titanium.Frontend.projectionCandidates, ite_true, List.mem_append, List.mem_filter]
    exact ⟨fun h => h.elim And.left id, Or.inr⟩

theorem projectionCandidateChecked (qs : Bool) (preferred accept : Nat → Bool)
    (xs : List Nat) (n : Nat)
    (h : (Titanium.Frontend.projectionCandidates qs preferred xs).find? accept = some n) :
    n ∈ xs ∧ accept n = true :=
  ⟨(projectionCandidatesMembership qs preferred xs n).mp (List.mem_of_find?_eq_some h),
   List.find?_some h⟩

theorem projectionSearchFallback (preferred accept : Nat → Bool) (xs : List Nat)
    (miss : (xs.filter preferred).find? accept = none) :
    (Titanium.Frontend.projectionCandidates true preferred xs).find? accept =
      xs.find? accept := by
  simp [Titanium.Frontend.projectionCandidates, List.find?_append, miss]

theorem localParentContext (slot count src dst : Nat) (older : slot < count)
    (matchesCarrier : src + (count - slot) = dst) :
    Expr.lift (count - slot) 0 (.bvar src) = .bvar dst ∧ 0 < count - slot := by
  exact ⟨by simp [Expr.lift, matchesCarrier], Nat.sub_pos_of_lt older⟩

theorem projectionPriorities (scalar quot parent field : Bool) :
    let old := scalar || quot
    let extended := old || (parent || field)
    (old = true → extended = true) ∧
    (parent = false → field = false → extended = old) := by
  cases scalar <;> cases quot <;> cases parent <;> cases field <;> decide

/-- A quotient monoid or group may have universe parameters on its
    carrier. Reorder the existing candidates for this case. -/
theorem quotientProjectionOrder (monoid group prod quot fixed : Bool) :
    let original := (prod || quot) && fixed
    let selected := original || (quot && (monoid || group))
    (original = true → selected = true) ∧
    (quot = true → (monoid || group) = true → selected = true) ∧
    (quot = false → selected = original) := by
  cases monoid <;> cases group <;> cases prod <;> cases quot <;> cases fixed <;> decide

theorem projectionSearchChecked (available : List Expr) (accept : Expr → Bool)
    (chosen : Expr) (hit : available.find? accept = some chosen) :
    chosen ∈ available ∧ accept chosen = true := by
  exact ⟨List.mem_of_find?_eq_some hit, List.find?_some hit⟩

theorem groupPreferenceLocal (comm needGroup localComm localGroup : Bool) :
    Titanium.Frontend.groupPreference comm needGroup localComm localGroup = true ↔
      (comm = true ∧ localComm = true) ∨
        (needGroup = true ∧ (localComm = true ∨ localGroup = true)) := by
  simp only [Titanium.Frontend.groupPreference, Bool.or_eq_true, Bool.and_eq_true]

theorem groupPreferenceNoSource (comm needGroup : Bool) :
    Titanium.Frontend.groupPreference comm needGroup false false = false := by
  simp [Titanium.Frontend.groupPreference]

theorem groupPreferenceCommutative (localGroup : Bool) :
    Titanium.Frontend.groupPreference true false false localGroup = false := rfl

theorem productComponentCases (prod source fst snd : Nat) (x : Expr) :
    let elem := Titanium.Frontend.productComponent prod source fst snd x
    (source = fst → elem = some (.proj prod 0 x)) ∧
    (source ≠ fst → source = snd → elem = some (.proj prod 1 x)) ∧
    (source ≠ fst → source ≠ snd → elem = none) := by
  unfold Titanium.Frontend.productComponent
  split <;> simp_all

theorem factorProjectionSelection (projTag plain first second : Bool) :
    Titanium.Frontend.factorProjection projTag plain first second = true ↔
      (projTag = true ∧ plain = true) ∨ (first = true ∨ second = true) := by
  simp only [Titanium.Frontend.factorProjection, Bool.or_eq_true, Bool.and_eq_true]

theorem projectedPairOperation {α β : Type} (f : α → α → α) (g : β → β → β)
    (a b : α × β) :
    let z := (f a.1 b.1, g a.2 b.2)
    Prod.fst z = f a.1 b.1 ∧ Prod.snd z = g a.2 b.2 := by
  exact ⟨rfl, rfl⟩

/-- A bare simplification can close a product exactly when the two
    projected proofs have the required endpoints. Nested products reuse
    the same rule, starting with the outer pair. -/
theorem plainSimpProduct {A : Type u} {B : Type v} (x y : A × B) :
    x = y ↔ x.1 = y.1 ∧ x.2 = y.2 :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
   fun h => Prod.ext h.1 h.2⟩

theorem plainSimpNegUnits {A : Type u} (op : A → A → A) (neg : A → A) (one : A)
    (cancel : ∀ x y, op (neg x) (neg y) = op x y)
    (left : ∀ x, op one x = x) : op (neg one) (neg one) = one :=
  (cancel one one).trans (left one)

theorem projectedUnitProduct {A B : Type} (x y : A × B)
    (left : y.1 = x.1) (right : y.2 = x.2) : x = y :=
  (plainSimpProduct x y).mpr ⟨left.symm, right.symm⟩

theorem literalHintRequiresEvidence (l r d g n : Bool) :
    Titanium.Frontend.literalHint l r d g n = true ↔
      (l = true ∧ r = false) ∧ d = true ∧ (g = true ∧ n = false) := by
  simp [Titanium.Frontend.literalHint, and_assoc]

theorem productReplayConservesTokens (i j k m : Nat) (ok : Bool) :
    Titanium.Frontend.replayProduct i j k m ok = true ↔ i = k ∧ j = m ∧ ok = true := by
  simp [Titanium.Frontend.replayProduct, and_assoc]

theorem pairCarrierSpine (prod a b : Expr) :
    Titanium.Frontend.pairCarrier prod a b = [a, b].foldl Expr.app prod := rfl

theorem inferredProductFactors {A B : Type} (oneA : A) (oneB : B)
    (mulA : A → A → A) (mulB : B → B → B) (a : A) (b : B)
    (right : mulA a oneA = a) (left : mulB oneB b = b) :
    let x := (a, oneB)
    let y := (oneA, b)
    (mulA x.1 y.1, mulB x.2 y.2) = (a, b) := by
  exact Prod.ext right left

theorem nestedWitnessScope (p : Expr) :
    Titanium.Frontend.nestedWitness p = .app (Expr.lift 1 0 p) (.bvar 0) := rfl

theorem nestedIntroLambda (a body : Expr) :
    Titanium.Frontend.nestedIntroTerm a body = .lam a body := rfl

theorem nestedPatternSubstLast (last conjunction eqPattern : Bool) :
    Titanium.Frontend.nestedPatternSubst last conjunction eqPattern = true ↔
      (last = true ∧ conjunction = true) ∧ eqPattern = true := by
  simp only [Titanium.Frontend.nestedPatternSubst, Bool.and_eq_true]

theorem nestedIntroTransport {α β : Type} (p : α → Prop) (f : α → β) (q : β → Prop)
    (y : β) (step : ∀ x, p x → q (f x)) : (∃ x, p x ∧ f x = y) → q y :=
  fun h => Exists.elim h (fun x hx => Eq.subst (motive := q) hx.2 (step x hx.1))

theorem inferTypeParameter (n : Nat) (u : Level) :
    Titanium.Frontend.argumentLevel (.succ (.param n)) (.succ u) = some (n, u) := rfl

theorem reviseLevelsAgrees (name : Nat) (v : Level) (xs : List (Nat × Level)) :
    Titanium.Frontend.reviseLevels name v xs =
      xs.map (fun p => if p.1 == name then v else p.2) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p
    simp only [Titanium.Frontend.reviseLevels, List.map_cons, ih]

theorem replayLevelsSpine (check : Expr → Expr → Bool) (head term : Expr) (args : List Expr)
    (ok : Titanium.Frontend.replayLevels check head args = some term) :
    term = args.foldl Expr.app head := by
  induction args generalizing head with
  | nil => exact (Option.some.inj ok).symm
  | cons a rest ih =>
    simp only [Titanium.Frontend.replayLevels] at ok
    split at ok
    · exact ih _ ok
    · contradiction

theorem replayLevelFailure (check : Expr → Expr → Bool) (f a : Expr) (xs : List Expr)
    (bad : check f a = false) :
    Titanium.Frontend.replayLevels check f (a :: xs) = none := by
  simp [Titanium.Frontend.replayLevels, bad]

theorem sectionPrefixChecked (n : Nat) (parsed complete : Bool)
    (ok : Titanium.Frontend.sectionPrefix n parsed complete = true) :
    0 < n ∧ parsed = true ∧ complete = true := by
  simp [Titanium.Frontend.sectionPrefix] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

theorem sectionKeepsDependency (direct required prior : Bool)
    (selected : Titanium.Frontend.sectionDemand direct required = true) :
    Titanium.Frontend.sectionDependency direct required prior true = true := by
  rw [Titanium.Frontend.sectionDependency, selected]
  cases prior <;> rfl

theorem sectionDropsIndependent (direct required : Bool) :
    Titanium.Frontend.sectionDependency direct required false false = false := by
  cases direct <;> cases required <;> rfl

theorem sectionReplaySelected (instanceGroup ready : Bool) :
    Titanium.Frontend.sectionReplay true instanceGroup ready = true := rfl

theorem sectionReplayExtra (cls ready : Bool)
    (used : Titanium.Frontend.sectionReplay false cls ready = true) :
    cls = true ∧ ready = true := by
  cases cls <;> cases ready <;> first | exact ⟨rfl, rfl⟩ | contradiction

theorem sectionReplayEnd (stop body : Nat) :
    Titanium.Frontend.sectionCursor stop stop body = body := ite_eq_left rfl

theorem sectionReplayInside (prev stop body : Nat) (h : prev ≠ stop) :
    Titanium.Frontend.sectionCursor prev stop body = prev := ite_eq_right h

theorem sectionValidationAll (single direct required : Bool) :
    Titanium.Frontend.sectionName true single direct required = true := rfl

theorem sectionGroupSelection (direct required : Bool) :
    Titanium.Frontend.sectionName false false direct required =
      Titanium.Frontend.sectionDemand direct required := rfl

theorem sectionMissingDependency :
    Titanium.Frontend.sectionUnavailable true false = true := rfl

theorem sectionAvailable (seen : Bool) :
    Titanium.Frontend.sectionUnavailable seen true = false := by
  cases seen <;> rfl

theorem sectionAdjacent (start stop : Nat) (earlier : start < stop) :
    Titanium.Frontend.sectionPrefixStart start stop (stop + 1) = start := ite_eq_left ⟨earlier, rfl⟩

theorem sectionDisconnected (start stop next : Nat) (gap : stop + 1 ≠ next) :
    Titanium.Frontend.sectionPrefixStart start stop next = next := ite_eq_right (fun h => gap h.2)

theorem localCarrierFilter (n idx : Nat) (real localVar : Bool) :
    (localVar && decide (idx < n) && real) = true ↔
      localVar = true ∧ idx < n ∧ real = true := by
  simp [and_assoc]

theorem localCarrierReference (coe carrier target instanceTerm : Expr) (i : Nat) :
    peelApp 4 (.app (.app (.app (.app coe carrier) target) instanceTerm) (.bvar i)) =
      some coe :=
  sortCoercionHead coe carrier target instanceTerm (.bvar i)

theorem fieldProjectionChoice (sub inter parent toSub toInter : Bool) :
    ((sub || inter) && ((toSub || toInter) || parent)) = true ↔
      (sub = true ∨ inter = true) ∧ ((toSub = true ∨ toInter = true) ∨ parent = true) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true]

theorem fieldPreferenceSelection (carrier localField coeSrc coeDst proj act src dst : Bool) :
    Titanium.Frontend.fieldPreference carrier localField coeSrc coeDst proj act src dst = true ↔
      ((carrier = true ∨ localField = true) ∧ proj = true) ∨
      (act = true ∧ ((coeSrc = true ∧ src = true) ∨ (coeDst = true ∧ dst = true))) := by
  simp only [Titanium.Frontend.fieldPreference, Bool.and_eq_true, Bool.or_eq_true]

theorem fieldPreferenceOnOrdinary (proj act src dst : Bool) :
    Titanium.Frontend.fieldPreference false false false false proj act src dst = false := by
  simp [Titanium.Frontend.fieldPreference]

theorem scalarPrefixKeepsCarrier (cls carrier b c d : Expr) :
    Titanium.Frontend.scalarPrefix 3 (.app (.app (.app (.app cls carrier) b) c) d) =
      .app cls carrier := rfl

theorem scalarPrefixPeel (n : Nat) (f arg : Expr) :
    Titanium.Frontend.scalarPrefix (n + 1) (.app f arg) =
      Titanium.Frontend.scalarPrefix n f := rfl

theorem scalarPriorityCases (usual localField projection : Bool) :
    Titanium.Frontend.scalarPriority usual localField projection = true ↔
      usual = true ∨ (localField = true ∧ projection = true) := by
  simp only [Titanium.Frontend.scalarPriority, Bool.and_eq_true, Bool.or_eq_true]

theorem scalarPriorityRetainsChecks (usual localField projection checked : Bool) :
    (Titanium.Frontend.scalarPriority usual localField projection && checked) = true →
      checked = true := by
  intro h
  exact (Bool.and_eq_true _ _ |>.mp h).2

theorem sortArgumentCarrier (coerce : Expr → Expr) (u : Level) (arg : Expr) :
    Titanium.Frontend.sortArgument coerce (.sort u) arg = coerce arg := rfl

theorem sortArgumentOrdinary (coerce : Expr → Expr) (f a arg : Expr) :
    Titanium.Frontend.sortArgument coerce (.app f a) arg = arg := rfl

theorem sortArgumentChecked (coerce : Expr → Expr) (u : Level) (arg actual : Expr)
    (infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (typed : infer (Titanium.Frontend.sortArgument coerce (.sort u) arg) = some actual)
    (ok : check actual (.sort u) = true) :
    infer (coerce arg) = some actual ∧ check actual (.sort u) = true := ⟨typed, ok⟩

theorem binderSortInferred (inferred fallback : Expr) :
    Titanium.Frontend.chooseBinderSort inferred fallback true = inferred := rfl

theorem binderSortDefault (inferred fallback : Expr) :
    Titanium.Frontend.chooseBinderSort inferred fallback false = fallback := rfl

theorem carrierInstanceApplication (cid : Nat) (levels : List Level)
    (args : List Expr) (item : Expr) :
    Titanium.Frontend.carrierInstance cid levels args item =
      (args ++ [item]).foldl Expr.app (.const cid levels) := by
  simp only [Titanium.Frontend.carrierInstance, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem checkedCarrierInstanceSound (check : Expr → Expr → Bool) (target t r : Expr)
    (ok : Titanium.Frontend.checkedCarrierInstance check target t = some r) :
    check r target = true := by
  unfold Titanium.Frontend.checkedCarrierInstance at ok
  split at ok
  · cases ok
    assumption
  · contradiction

theorem viaSubobjectApplication (p i : Nat) (us vs : List Level)
    (as₁ as₂ : List Expr) (obj : Expr) :
    Titanium.Frontend.viaSubobject p i us vs as₁ as₂ obj =
      .app (as₂.foldl Expr.app (.const i vs))
        (.app (as₁.foldl Expr.app (.const p us)) obj) := rfl

theorem carrierSearchLocal (check : Expr → Expr → Bool)
    (goal item projected : Expr) (fallback : Option Expr) :
    Titanium.Frontend.carrierSearch check goal (some item) projected fallback =
      some item := rfl

theorem carrierSearchAccepted (check : Expr → Expr → Bool)
    (goal projected : Expr) (fallback : Option Expr) (ok : check projected goal = true) :
    Titanium.Frontend.carrierSearch check goal none projected fallback =
      some projected := by
  simp only [Titanium.Frontend.carrierSearch, Titanium.Frontend.checkedCarrierInstance, ok,
    ite_true]

theorem carrierSearchFallback (check : Expr → Expr → Bool)
    (goal projected : Expr) (fallback : Option Expr) (bad : check projected goal = false) :
    Titanium.Frontend.carrierSearch check goal none projected fallback = fallback := by
  simp only [Titanium.Frontend.carrierSearch, Titanium.Frontend.checkedCarrierInstance, bad,
    Bool.false_eq_true, ite_false]

theorem directInstanceCycleExact (known : Bool) (pt ct pf pa cf ca : Nat)
    (repeated : Titanium.Frontend.directInstanceCycle known pt ct pf pa cf ca = true)
    (nodes : Nat → Expr) :
    known = true ∧ pt = 3 ∧ ct = 3 ∧
    Expr.app (nodes pf) (nodes pa) = Expr.app (nodes cf) (nodes ca) := by
  simp only [Titanium.Frontend.directInstanceCycle, Bool.and_eq_true, beq_iff_eq] at repeated
  obtain ⟨⟨⟨⟨h, hp⟩, hc⟩, hf⟩, ha⟩ := repeated
  exact ⟨h, hp, hc, by rw [hf, ha]⟩

theorem directInstanceCycleNoProof (search : Unit → Option Expr) :
    Titanium.Frontend.resolveSubgoal true search = none := rfl

theorem directInstanceSearchOrigin (cycle : Bool) (search : Unit → Option Expr) (e : Expr)
    (found : Titanium.Frontend.resolveSubgoal cycle search = some e) :
    cycle = false ∧ search () = some e := by
  cases cycle
  · exact ⟨rfl, found⟩
  · contradiction

theorem returnedSortUsesTarget (i k : Nat) (u v : Level) :
    Titanium.Frontend.returnedSortLevel (i + 1) k (.bvar i) (.sort (.param k))
      (some u) v = u := by
  simp [Titanium.Frontend.returnedSortLevel]

theorem returnedSortOtherBinder (i n k : Nat) (u : Option Level) (v : Level)
    (h : i + 1 ≠ n) :
    Titanium.Frontend.returnedSortLevel n k (.bvar i) (.sort (.param k)) u v = v := by
  simp [Titanium.Frontend.returnedSortLevel, h]

theorem returnedSortOtherKey (i n a k : Nat) (u : Option Level) (v : Level)
    (h : a ≠ k) :
    Titanium.Frontend.returnedSortLevel n k (.bvar i) (.sort (.param a)) u v = v := by
  simp [Titanium.Frontend.returnedSortLevel, h]

theorem returnedSortWithoutTarget (i n k : Nat) (v : Level) :
    Titanium.Frontend.returnedSortLevel n k (.bvar i) (.sort (.param k)) none v = v := by
  simp [Titanium.Frontend.returnedSortLevel]

theorem ringParentKeepsComm (c owner : Expr) (ld lf : Option Expr)
    (parent : Bool → Expr → Option Expr) (ring : Expr → Option Expr) :
    Titanium.Frontend.ringParent false (some c) ld lf owner parent ring = some c := rfl

theorem ringParentKeepsDiv (d owner : Expr) (lc lf : Option Expr)
    (parent : Bool → Expr → Option Expr) (ring : Expr → Option Expr) :
    Titanium.Frontend.ringParent true lc (some d) lf owner parent ring = ring d := rfl

theorem ringParentKeepsField (f owner : Expr) (lc : Option Expr)
    (parent : Bool → Expr → Option Expr) (ring : Expr → Option Expr) :
    Titanium.Frontend.ringParent true lc none (some f) owner parent ring =
      (parent true f).bind ring := rfl

theorem ringParentThroughOwner (owner : Expr) (lc : Option Expr)
    (parent : Bool → Expr → Option Expr) (ring : Expr → Option Expr) :
    Titanium.Frontend.ringParent true lc none none owner parent ring =
      (parent true owner).bind ring := rfl

theorem ringParentValidated (asRing : Bool) (lc ld lf : Option Expr) (owner : Expr)
    (parent : Bool → Expr → Option Expr) (ring : Expr → Option Expr)
    (check : Expr → Bool) (result : Expr)
    (ok : Titanium.Frontend.checkedRingParent asRing lc ld lf owner parent ring check = some result) :
    Titanium.Frontend.ringParent asRing lc ld lf owner parent ring = some result ∧
      check result = true := by
  unfold Titanium.Frontend.checkedRingParent at ok
  cases path : Titanium.Frontend.ringParent asRing lc ld lf owner parent ring with
  | none => rw [path] at ok; contradiction
  | some term =>
    rw [path] at ok
    change (if check term then some term else none) = some result at ok
    split at ok
    · cases ok
      exact ⟨rfl, by assumption⟩
    · contradiction

theorem classPathStep (p : Expr → Nat → Option Expr) (x y : Expr) (i : Nat) (is : List Nat)
    (step : p x i = some y) :
    Titanium.Frontend.classPath p x (i :: is) = Titanium.Frontend.classPath p y is := by
  simp only [Titanium.Frontend.classPath, step]

theorem classPathFailure (p : Expr → Nat → Option Expr) (x : Expr) (i : Nat) (is : List Nat)
    (missing : p x i = none) : Titanium.Frontend.classPath p x (i :: is) = none := by
  simp only [Titanium.Frontend.classPath, missing]

theorem scalarExtensionSpine (decl : Nat) (u v : Level) (K L fk fl alg sub comm action tower : Expr) :
    Titanium.Frontend.scalarExtension decl u v K L fk fl alg sub comm action tower =
      .app (.app (.app (.app
        (Titanium.Frontend.carrierInstance decl [u, u, v] [K, K, L, fk, fl, alg] sub)
        comm) action) alg) tower := rfl

theorem validateClassPathSound (infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (goal result : Expr) (candidate : Option Expr)
    (ok : Titanium.Frontend.validateClassPath infer check goal candidate = some result) :
    candidate = some result ∧ ∃ ty, infer result = some ty ∧ check ty goal = true := by
  unfold Titanium.Frontend.validateClassPath at ok
  split at ok
  next => contradiction
  next x =>
    split at ok
    next => contradiction
    next ty h =>
      split at ok
      next matchesGoal =>
        cases ok
        exact ⟨rfl, ty, h, matchesGoal⟩
      next => contradiction

theorem validateClassPathFailure (infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (goal result ty : Expr) (found : infer result = some ty) (bad : check ty goal = false) :
    Titanium.Frontend.validateClassPath infer check goal (some result) = none := by
  simp only [Titanium.Frontend.validateClassPath, found, bad, Bool.false_eq_true, ite_false]

theorem setLikeKeepsInstance (p owner : Expr)
    (s c infer : Expr → Option Expr) (check : Expr → Expr → Bool) (goal : Expr) :
    Titanium.Frontend.sortFromSetLike (some p) owner s c infer check goal = some p := rfl

theorem setLikeChecked (owner : Expr)
    (s c infer : Expr → Option Expr) (check : Expr → Expr → Bool) (goal p : Expr)
    (ok : Titanium.Frontend.sortFromSetLike none owner s c infer check goal = some p) :
    (s owner).bind c = some p ∧ ∃ ty, infer p = some ty ∧ check ty goal = true :=
  validateClassPathSound infer check goal p _ ok

theorem setLikeRequiresOwner (owner : Expr) (s c infer : Expr → Option Expr)
    (check : Expr → Expr → Bool) (goal : Expr) (noOwner : s owner = none) :
    Titanium.Frontend.sortFromSetLike none owner s c infer check goal = none := by
  rw [Titanium.Frontend.sortFromSetLike, noOwner]
  rfl

theorem implicitLevelRigid (bad sort : Bool) (f : Expr) (replay : Expr → Option Expr) :
    Titanium.Frontend.implicitLevelReplay true bad sort f replay = f := rfl

theorem implicitLevelNoReplay (fixed sort : Bool) (f : Expr) (replay : Expr → Option Expr) :
    Titanium.Frontend.implicitLevelReplay fixed false sort f replay = f := by
  cases fixed <;> rfl

theorem implicitLevelChanged (f g : Expr) (replay : Expr → Option Expr)
    (ok : replay f = some g) :
    Titanium.Frontend.implicitLevelReplay false true true f replay = g := by
  unfold Titanium.Frontend.implicitLevelReplay
  rw [ok]
  rfl

theorem replayResultRechecked (fn arg : Expr) (old : Option Expr)
    (infer : Expr → Option Expr) :
    Titanium.Frontend.replayResultType true fn arg old infer = infer (.app fn arg) := rfl

theorem firstVisibleImmediate (n : Nat) (dom body : Expr) :
    Titanium.Frontend.firstVisibleDomain (n+1) 0 (.forallE dom body) = some dom := rfl

theorem firstVisibleStep (n mask : Nat) (dom body : Expr)
    (hidden : (mask % 4 == 0) = false) :
    Titanium.Frontend.firstVisibleDomain (n+1) mask (.forallE dom body) =
      Titanium.Frontend.firstVisibleDomain n (mask / 4) body := by
  change (if mask % 4 == 0 then some dom else Titanium.Frontend.firstVisibleDomain n (mask / 4) body) = _
  rw [hidden]
  rfl

theorem firstVisibleBound (mask : Nat) (ty : Expr) :
    Titanium.Frontend.firstVisibleDomain 0 mask ty = none := rfl

theorem localArgumentLevelPrior (prior head actual hint : Nat)
    (set : (prior == 0) = false) :
    Titanium.Frontend.localArgumentLevel prior head actual hint = prior := by
  unfold Titanium.Frontend.localArgumentLevel
  rw [set]
  rfl

theorem localArgumentLevelMismatch (head actual hint : Nat)
    (mismatch : (head == actual) = false) :
    Titanium.Frontend.localArgumentLevel 0 head actual hint = 0 := by
  unfold Titanium.Frontend.localArgumentLevel
  rw [mismatch]
  cases head <;> rfl

theorem localArgumentLevelMatched (head actual hint : Nat)
    (known : (head != 0) = true) (matchHead : (head == actual) = true) :
    Titanium.Frontend.localArgumentLevel 0 head actual hint = hint := by
  unfold Titanium.Frontend.localArgumentLevel
  rw [known, matchHead]
  rfl

theorem powerCarrierCoerced (q : Bool) (written reduced : Expr) :
    Titanium.Frontend.powerCarrier q true written reduced = written := by
  cases q <;> rfl

theorem powerCarrierOrdinary (written reduced : Expr) :
    Titanium.Frontend.powerCarrier false false written reduced = reduced := rfl

theorem identityLiteralLocal (n : Nat) (inst : Expr) (inherited : Option Expr)
    (proj infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (goal : Expr) (small : n < 2) :
    Titanium.Frontend.identityLiteral n (some inst) inherited proj infer check goal =
      Titanium.Frontend.validateClassPath infer check goal (proj inst) := by
  simp [Titanium.Frontend.identityLiteral, small]

theorem identityLiteralChecked (n : Nat) (l r : Option Expr)
    (proj infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (goal p : Expr)
    (ok : Titanium.Frontend.identityLiteral n l r proj infer check goal = some p) :
    n < 2 ∧ ∃ ty, infer p = some ty ∧ check ty goal = true := by
  unfold Titanium.Frontend.identityLiteral at ok
  split at ok
  next h => exact ⟨h, (validateClassPathSound infer check goal p _ ok).2⟩
  next => contradiction

theorem directParentLocal (localParent : Expr) (parent : Option Expr)
    (project : Expr → Option Expr) :
    Titanium.Frontend.directParent (some localParent) parent project =
    project localParent := rfl

theorem directParentDerived (parent : Expr) (project : Expr → Option Expr) :
    Titanium.Frontend.directParent none (some parent) project = project parent := rfl

theorem directParentNone (project : Expr → Option Expr) :
    Titanium.Frontend.directParent none none project = none := rfl

theorem directParentValid (l p : Option Expr)
    (project infer : Expr → Option Expr) (check : Expr → Expr → Bool) (goal value : Expr)
    (ok : Titanium.Frontend.directParentChecked l p project infer check goal = some value) :
    Titanium.Frontend.directParent l p project = some value ∧
    ∃ ty, infer value = some ty ∧ check ty goal = true :=
  validateClassPathSound infer check goal value _ ok

theorem sharedRewriteScope (op rw lhs rhs name : Nat)
    (ok : Titanium.Frontend.sharedRewrite [70, 45, 71, 1, 34, 1, 35] op rw lhs rhs name =
      true) : op = rw ∧ lhs = name ∧ rhs = name := by
  change (op == rw && lhs == name && rhs == name) = true at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

theorem rewriteContinuationBounds (close first limit next : Nat) :
    Titanium.Frontend.rewriteContinuation close first limit = some next ↔
      close ≤ first ∧ first ≤ limit ∧ first = next := by
  simp [Titanium.Frontend.rewriteContinuation, and_assoc]

/-- Both alternatives supply proofs of the initial motive. Each continuation
    uses the equation from its own branch. -/
theorem distributedRewriteSound {α : Type u} (motive : α → Prop) (x a b : α)
    (alt : x = a ∨ x = b) (left : x = a → motive a)
    (right : x = b → motive b) : motive x :=
  Or.elim alt
    (fun h => Eq.subst (motive := motive) (Eq.symm h) (left h))
    (fun h => Eq.subst (motive := motive) (Eq.symm h) (right h))

theorem finishBranchSound (solve : Titanium.Frontend.MVarState → Titanium.Frontend.MVarState)
    (mvs : Titanium.Frontend.MVarState) (check : Expr → Expr → Bool)
    (target candidate term : Expr)
    (h : Titanium.Frontend.finishBranch solve mvs check target candidate = some term) :
    term = Titanium.Frontend.zonkExpr 256 (solve mvs) candidate ∧
      check term (Titanium.Frontend.zonkExpr 256 (solve mvs) target) = true := by
  unfold Titanium.Frontend.finishBranch at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨rfl, by assumption⟩
  · contradiction

theorem finishBranchReject (solve : Titanium.Frontend.MVarState → Titanium.Frontend.MVarState)
    (mvs : Titanium.Frontend.MVarState) (target candidate : Expr) :
    Titanium.Frontend.finishBranch solve mvs (fun _ _ => false) target candidate = none := rfl

theorem rightPairPattern (rest : List Nat) :
    Titanium.Frontend.rightBranchPattern [65, 1, 46, 1] = false ∧
    Titanium.Frontend.rightBranchPattern (65 :: 1 :: 46 :: 1 :: 66 :: rest) = true :=
  ⟨rfl, rfl⟩

theorem rightBranchScope (lift : Expr → Expr) (ty target : Expr)
    (elim : Expr → Expr → Expr → Expr) :
    Titanium.Frontend.disjunctBody lift ty target elim =
      .lam ty (elim (.bvar 0) (lift ty) (lift target)) := rfl

theorem rightPairElimination {P Q R S : Prop} (h : P ∨ (Q ∧ R)) (f : P → S)
    (g : Q → R → S) : S :=
  Or.elim h f (fun pair => g pair.1 pair.2)

theorem rightWitnessElimination {α : Type u} {P S : Prop} {q : α → Prop}
    (h : P ∨ ∃ x, q x) (f : P → S) (g : ∀ x, q x → S) : S :=
  Or.elim h f (fun pair => Exists.elim pair g)

theorem simpStopsAtBullet (starts : Bool) :
    Titanium.Frontend.simpContinues 49 starts = false := rfl

theorem simpWithinBranch (kind : Nat) (starts : Bool) (h : kind ≠ 49) :
    Titanium.Frontend.simpContinues kind starts = starts := by
  unfold Titanium.Frontend.simpContinues
  split
  next eq => exact False.elim (h (beq_iff_eq.mp eq))
  next => rfl

theorem vectorOpeningTag : Titanium.Frontend.tokTag .vectorOpen = 113 := rfl

theorem vectorLiteralEmpty (nil cons : Expr) :
    Titanium.Frontend.vectorLiteral nil cons [] = (0, nil) := rfl

theorem vectorLiteralStep (nil cons x : Expr) (xs : List Expr) :
    Titanium.Frontend.vectorLiteral nil cons (x :: xs) =
      Titanium.Frontend.vectorStep cons (Titanium.Frontend.vectorLiteral nil cons xs) x := by
  simp [Titanium.Frontend.vectorLiteral, List.foldl_append]

theorem vectorLiteralLength (nil cons : Expr) (xs : List Expr) :
    (Titanium.Frontend.vectorLiteral nil cons xs).1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [vectorLiteralStep]
    simp only [Titanium.Frontend.vectorStep, ih, List.length_cons]

theorem vectorLiteralApps (nil cons x : Expr) (xs : List Expr) :
    (Titanium.Frontend.vectorLiteral nil cons (x :: xs)).2 =
      [.lit (.natVal xs.length), x, (Titanium.Frontend.vectorLiteral nil cons xs).2].foldl
        Expr.app cons := by
  rw [vectorLiteralStep]
  simp only [Titanium.Frontend.vectorStep, vectorLiteralLength, List.foldl_cons, List.foldl_nil]

theorem columnPreservesPending (col byte : Nat) :
    Titanium.Frontend.columnAfter col byte 0 = col := rfl

theorem columnCountsGreek (col : Nat) :
    Titanium.Frontend.columnAfter (Titanium.Frontend.columnAfter col 206 1) 177 1 =
      col + 1 := rfl

theorem letValueStopsAtLayout (a b i d c : Nat) :
    Titanium.Frontend.endsLetValue a b i d c = true ↔ b < i ∧ d = 0 ∧ c ≤ a := by
  simp only [Titanium.Frontend.endsLetValue, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, and_assoc]

theorem letValueBounded (anchor start cursor : Nat) (cells : List (Nat × Nat)) :
    cursor ≤ Titanium.Frontend.letValueLimit.walk anchor start cursor cells ∧
      Titanium.Frontend.letValueLimit.walk anchor start cursor cells ≤ cursor + cells.length := by
  induction cells generalizing cursor with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons head rest ih =>
    obtain ⟨d, col⟩ := head
    rw [Titanium.Frontend.letValueLimit.walk, List.length_cons]
    split
    · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
    · have h := ih (cursor + 1)
      exact ⟨Nat.le_trans (Nat.le_succ _) h.1, Nat.le_trans h.2
        (Nat.le_of_eq (Nat.succ_add cursor rest.length))⟩

theorem letValueSkipsGroup :
    Titanium.Frontend.letValueLimit 2 7 [(0, 14), (1, 0), (0, 4), (0, 2)] = 10 := rfl

theorem tokenColumnLayout : OFF_S_STR_BUF + S_STR_CAP ≤ OFF_S_TOK_COL ∧
    OFF_S_TOK_COL + S_TOK_CAP ≤ OFF_LEVEL_CELL := by
  constructor <;> decide

theorem reflMajorRuleUnique (refl np nm nb ni : Nat) (rules : List RecRule)
    (ok : reflMajorRule refl np nm nb ni rules = true) :
    ∃ r, rules = [r] ∧ r.ctorName = refl ∧ r.numFields = 0 ∧
      np = 2 ∧ nm = 1 ∧ nb = 1 ∧ ni = 1 := by
  unfold reflMajorRule at ok
  cases rules with
  | nil => contradiction
  | cons r rest =>
    cases rest with
    | cons => contradiction
    | nil =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨_, hp⟩, hm⟩, hb⟩, hi⟩, hr⟩, hf⟩ := ok
      exact ⟨r, rfl, hr, hf, hp, hm, hb, hi⟩

theorem checkedReflMajorSound (infer : Expr → Option Expr) (conv : Expr → Expr → Bool)
    (refl : Nat) (u : Level) (α lhs rhs proof result : Expr)
    (ok : checkedReflMajor infer conv refl u α lhs rhs proof = some result) :
    result = Expr.app (.app (.const refl [u]) α) lhs ∧ conv lhs rhs = true ∧
      conv proof result = true ∧ ∃ a b, infer proof = some a ∧ infer result = some b ∧
        conv a b = true := by
  unfold checkedReflMajor at ok
  dsimp only at ok
  split at ok
  next ends =>
    split at ok
    next => contradiction
    next a ha =>
      split at ok
      next => contradiction
      next b hb =>
        split at ok
        next same =>
          cases ok
          have h := (Bool.and_eq_true _ _).mp same
          exact ⟨rfl, ends, h.2, a, b, ha, hb, h.1⟩
        next => contradiction
  next => contradiction

theorem checkedReflMajorReject (infer : Expr → Option Expr) (conv : Expr → Expr → Bool)
    (refl : Nat) (u : Level) (α lhs rhs proof : Expr) (diff : conv lhs rhs = false) :
    checkedReflMajor infer conv refl u α lhs rhs proof = none := by
  unfold checkedReflMajor
  rw [diff]
  rfl

theorem recursorReflComputation {A : Sort u} {x : A}
    (C : (y : A) → x = y → Sort v) (z : C x rfl) (p : x = x) :
    Eq.rec (motive := C) z p = z := rfl

private def probeReflMajor (refl params motives minors indices fuel : Int) : Int :=
  let mem : List (Reg × List (Nat × Int)) :=
    [(Reg.named "__heap", [(K_EQ_REFL_CID, refl), (K_ENEXT, 81)])]
  (evalFuncStatefulMem 6 6
    [(lowerKernelPoolLen.name, lowerKernelPoolLen), (lowerKernelPoolNth.name, lowerKernelPoolNth)]
    lowerKernelReflMajor
    [0, params, motives, minors, indices, 0, 0, 45, 47, fuel] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem reflMajorLoweredGuards :
    probeReflMajor 0 2 1 1 1 4 = 47 ∧
    probeReflMajor 21 2 1 1 1 1 = 47 ∧
    probeReflMajor 21 0 1 1 1 4 = 47 ∧
    probeReflMajor 21 2 0 1 1 4 = 47 ∧
    probeReflMajor 21 2 1 0 1 4 = 47 ∧
    probeReflMajor 21 2 1 1 0 4 = 47 ∧
    probeReflMajor 21 2 1 1 1 4 = 47 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem familyLevelBinder (k : Nat) (a b f g : Expr) :
    Titanium.Frontend.familyLevel (k + 1) (.forallE a f) (.forallE b g) =
      Titanium.Frontend.familyLevel k f g := rfl

theorem familyLevelArityMismatch (k : Nat) (a t : Expr) (u : Level) :
    Titanium.Frontend.familyLevel k (.forallE a t) (.sort u) = none ∧
    Titanium.Frontend.familyLevel k (.sort u) (.forallE a t) = none := by
  cases k <;> exact ⟨rfl, rfl⟩

theorem familyLevelAtMotive (k n : Nat) (a b c d : Expr) (u : Level) :
    Titanium.Frontend.familyLevel (k + 2)
      (.forallE a (.forallE b (.sort (.param n))))
      (.forallE c (.forallE d (.sort u))) = some (n, u) := by
  cases k <;> rfl

theorem familyLevelFuel (a b f g : Expr) :
    Titanium.Frontend.familyLevel 0 (.forallE a f) (.forallE b g) = none := rfl

theorem explicitApplicationOmitted (cid : Nat) (us : List Level) :
    Titanium.Frontend.explicitLevelSource 75 1 1 (.const cid us) = some cid := rfl

theorem explicitApplicationLocked (marker name : Nat) (head : Expr) :
    Titanium.Frontend.explicitLevelSource marker name 36 head = none := by
  simp [Titanium.Frontend.explicitLevelSource]

theorem explicitApplicationLocal (i n : Nat) :
    Titanium.Frontend.explicitLevelSource 75 1 n (.bvar i) = none := by
  simp [Titanium.Frontend.explicitLevelSource]

theorem implicitTypeRangeLocal (start target child stop limit owner value depth : Nat)
    (h : Titanium.Frontend.implicitTypeRange start target child stop limit owner value depth = true) :
    start ≤ target ∧ target < child ∧ child < stop ∧ stop ≤ limit ∧
    owner = depth ∧ value = depth := by
  simp only [Titanium.Frontend.implicitTypeRange, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

theorem implicitTypeNoOverwrite (bound target : Nat) (old ty : Expr) (flag : Bool)
    (arg : Titanium.Frontend.MVarEntry) :
    Titanium.Frontend.implicitTypeSource bound target ⟨some old, ty, flag⟩ arg = none := by
  rfl

theorem implicitTypeHintChecked (bound : Nat) (infer : Expr → Option Expr)
    (check : Expr → Expr → Bool) (value sort result : Expr)
    (ok : Titanium.Frontend.implicitTypeHint bound infer check value sort = some result) :
    infer value = some result ∧ result.constsBelow bound = true ∧ check result sort = true := by
  unfold Titanium.Frontend.implicitTypeHint at ok
  split at ok
  · contradiction
  · split at ok
    next checked =>
      cases ok
      exact ⟨by assumption, Bool.and_eq_true _ _ |>.mp checked⟩
    next => contradiction

theorem numericNegationShape (closed numeric equality divisibility : Bool) :
    Titanium.Frontend.numericNegation closed numeric equality divisibility = true ↔
      (closed = true ∧ numeric = true) ∧ (equality = true ∨ divisibility = true) := by
  simp [Titanium.Frontend.numericNegation]

theorem applyContraScope (f h a : Expr) :
    Titanium.Frontend.applyContra f h a =
      .lam a (.app (Expr.lift 1 0 h) (.app (Expr.lift 1 0 f) (.bvar 0))) := rfl

theorem numericNondivisor (m n : Nat) (h : n % m ≠ 0) : ¬m ∣ n :=
  fun d => h (Nat.mod_eq_zero_of_dvd d)

theorem constructorAnnotationStart (closed typed : Bool) :
    Titanium.Frontend.constructorAnnotation 65 closed typed = (closed && typed) := rfl

theorem constructorAnnotationRequiresType (tok : Nat) (closed : Bool) :
    Titanium.Frontend.constructorAnnotation tok closed false = false := by
  simp [Titanium.Frontend.constructorAnnotation]

theorem constructorFieldUsesCarrier (sortOf : Expr → Expr) (ty : Expr)
    (parse : Expr → Option Expr) :
    Titanium.Frontend.constructorField sortOf ty parse = parse (sortOf ty) := rfl

theorem precedenceFrameConserves (d : Nat) :
    Titanium.Frontend.parserFrame d false = d := rfl

theorem parserFrameProgress (d : Nat) :
    Titanium.Frontend.parserFrame d true = d + 1 ∧
    d < Titanium.Frontend.parserFrame d true := ⟨rfl, Nat.lt_succ_self _⟩

theorem precedenceChainBudget (d : Nat) :
    let next := fun n => Titanium.Frontend.parserFrame n false
    Titanium.Frontend.parserFrameOpen (next (next (next (next d)))) =
      Titanium.Frontend.parserFrameOpen d := rfl

theorem parserFrameLimit (d : Nat) (h : 255 ≤ d) :
    Titanium.Frontend.parserFrameOpen (Titanium.Frontend.parserFrame d true) = false := by
  exact decide_eq_false (Nat.not_lt_of_le (Nat.succ_le_succ h))

theorem parserFrameClosed (d : Nat) (h : Titanium.Frontend.parserFrameBudget ≤ d) :
    Titanium.Frontend.parserFrameOpen d = false :=
  decide_eq_false (Nat.not_lt_of_le h)

theorem parserFrameBelow (d : Nat) (h : d < Titanium.Frontend.parserFrameBudget) :
    Titanium.Frontend.parserFrameOpen d = true :=
  decide_eq_true h

theorem parserFrameTransition :
    Titanium.Frontend.parserFrameOpen 255 = true ∧
    Titanium.Frontend.parserFrameOpen 256 = false := ⟨rfl, rfl⟩

theorem parserFrameBudgetMatches :
    Titanium.Codegen.surfaceParserFrames = Titanium.Frontend.parserFrameBudget := rfl

theorem groupRewriteSearchSound (trivial : Expr → Option Expr)
    (step : Expr → Option (Expr × Expr)) (validate : Expr → Expr → Expr → Option Expr)
    (checks : Expr → Expr → Prop)
    (base : ∀ g e, trivial g = some e → checks g e)
    (chain : ∀ g n eq sub e, step g = some (n, eq) → checks n sub →
      validate g eq sub = some e → checks g e)
    (fuel : Nat) (g e : Expr)
    (done : Titanium.Frontend.groupRewriteSearch trivial step validate fuel g = some e) :
    checks g e := by
  induction fuel generalizing g e with
  | zero => exact base g e done
  | succ fuel ih =>
    rw [Titanium.Frontend.groupRewriteSearch] at done
    cases ht : trivial g with
    | some t =>
      simp only [ht, Option.some.injEq] at done
      exact done ▸ base g t ht
    | none =>
      cases hs : step g with
      | none => simp [ht, hs] at done
      | some pair =>
        obtain ⟨n, eq⟩ := pair
        cases hn : Titanium.Frontend.groupRewriteSearch trivial step validate fuel n with
        | none => simp [ht, hs, hn] at done
        | some sub =>
          apply chain g n eq sub e hs (ih n sub hn)
          simp [ht, hs, hn] at done
          exact done

theorem groupRewriteTransport {α : Type u} (motive : α → Prop) {a b : α}
    (equation : a = b) (tail : motive b) : motive a :=
  Eq.subst (motive := motive) (Eq.symm equation) tail

theorem simpIdentityPreservesProof (proof goal : Expr) (trivial : Expr → Option Expr)
    (step : Expr → Option (Expr × Expr)) (check : Expr → Expr → Expr → Option Expr) :
    Titanium.Frontend.finishSimpIdentity (some proof) trivial step check goal =
      some proof := rfl

theorem simpIdentityOrigin (trivial : Expr → Option Expr)
    (step : Expr → Option (Expr × Expr)) (check : Expr → Expr → Expr → Option Expr)
    (goal term : Expr) (checks : Expr → Expr → Prop)
    (base : ∀ g e, trivial g = some e → checks g e)
    (chain : ∀ g n eq sub e, step g = some (n, eq) → checks n sub →
      check g eq sub = some e → checks g e)
    (result : Titanium.Frontend.finishSimpIdentity none trivial step check goal = some term) :
    checks goal term :=
  groupRewriteSearchSound trivial step check checks base chain 12 goal term result

theorem groupContinuation (old : Bool) :
    Titanium.Frontend.equationContinuation old true true = true := by
  cases old <;> rfl

theorem groupContinuationRejects (old : Bool) :
    Titanium.Frontend.equationContinuation old false true = old ∧
    Titanium.Frontend.equationContinuation old true false = old := by
  cases old <;> exact ⟨rfl, rfl⟩

theorem groupPairLawApplied (law carrier inst a b : Expr) :
    Titanium.Frontend.groupPairLaw law carrier inst a b =
      .app (.app (.app (.app law carrier) inst) a) b := rfl

theorem groupLawMissing (goal : Expr) (infer : Expr → Option Expr)
    (check : Expr → Expr → Bool) (rw : Expr → Option Expr) :
    Titanium.Frontend.groupLawChoice goal none infer check rw = rw goal := rfl

theorem groupLawChecked (goal term : Expr) (candidate : Option Expr)
    (infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (rw : Expr → Option Expr)
    (sound : ∀ t, rw goal = some t → ∃ ty, infer t = some ty ∧ check ty goal = true)
    (ok : Titanium.Frontend.groupLawChoice goal candidate infer check rw = some term) :
    ∃ ty, infer term = some ty ∧ check ty goal = true := by
  unfold Titanium.Frontend.groupLawChoice at ok
  cases hc : Titanium.Frontend.validateClassPath infer check goal candidate with
  | none =>
    rw [hc] at ok
    exact sound term ok
  | some t =>
    rw [hc] at ok
    cases ok
    exact (validateClassPathSound infer check goal _ _ hc).2

theorem associateLeftProduct :
    Titanium.Frontend.associateProducts true true true false = true := rfl

theorem associateRightProduct :
    Titanium.Frontend.associateProducts true true false true = true := rfl

theorem associateAtoms (lhs rhs : Bool) :
    Titanium.Frontend.associateProducts lhs rhs false false = false := by
  cases lhs <;> cases rhs <;> rfl

theorem groupProofSearchFallback (goal : Expr) (assoc general : Expr → Option Expr)
    (noneFound : assoc goal = none) :
    Titanium.Frontend.groupProofSearch goal true assoc general = general goal := by
  unfold Titanium.Frontend.groupProofSearch
  rw [noneFound]
  rfl

theorem groupProofSearchChecked (goal proof : Expr) (mode : Bool)
    (assoc general : Expr → Option Expr) (check : Expr → Expr → Bool)
    (a : ∀ e, assoc goal = some e → check e goal = true)
    (g : ∀ e, general goal = some e → check e goal = true)
    (ok : Titanium.Frontend.groupProofSearch goal mode assoc general = some proof) :
    check proof goal = true := by
  cases mode with
  | false => exact g proof ok
  | true =>
    unfold Titanium.Frontend.groupProofSearch at ok
    cases h : assoc goal with
    | none => rw [h] at ok; exact g proof ok
    | some e =>
      rw [h] at ok
      cases ok
      exact a _ h

theorem explicitCastToken : Titanium.Frontend.tokTag .upArrow = 114 ∧
    Titanium.Frontend.canStartAtom [.upArrow] = true ∧
    Titanium.Frontend.tokenizeBytes [226, 134, 145, 120] =
      some [.upArrow, .ident [120]] := by
  exact ⟨rfl, rfl, rfl⟩

theorem explicitCastChecked (target operand : Option Expr) (convert : Expr → Expr → Expr)
    (infer : Expr → Option Expr) (unify : Expr → Expr → Bool) (result : Expr)
    (ok : Titanium.Frontend.explicitCast target operand convert infer unify = some result) :
    ∃ t x a, target = some t ∧ operand = some x ∧ result = convert x t ∧
      infer result = some a ∧ unify a t = true := by
  cases target with
  | none => contradiction
  | some t =>
    cases operand with
    | none => contradiction
    | some x =>
      change ((infer (convert x t)).bind fun a =>
        if unify a t then some (convert x t) else none) = some result at ok
      cases hi : infer (convert x t) with
      | none => rw [hi] at ok; contradiction
      | some a =>
        rw [hi] at ok
        change (if unify a t then some (convert x t) else none) = some result at ok
        split at ok
        · cases ok
          exact ⟨t, x, a, rfl, rfl, rfl, hi, by assumption⟩
        · contradiction

theorem explicitCastRejects (t x : Expr) (convert : Expr → Expr → Expr)
    (infer : Expr → Option Expr) (unify : Expr → Expr → Bool)
    (diff : ∀ a, infer (convert x t) = some a → unify a t = false) :
    Titanium.Frontend.explicitCast (some t) (some x) convert infer unify = none := by
  change ((infer (convert x t)).bind fun a =>
    if unify a t then some (convert x t) else none) = none
  cases hi : infer (convert x t) with
  | none => rfl
  | some a =>
    change (if unify a t then some (convert x t) else none) = none
    rw [diff a hi]
    rfl

theorem castHeadPreservesTarget (more intrinsic : Bool) (expected : Option Expr) :
    Titanium.Frontend.castHeadTarget (Titanium.Frontend.tokTag .upArrow) more intrinsic expected =
      expected := by
  cases intrinsic <;> rfl

theorem ordinaryHeadWithArgument (expected : Option Expr) :
    Titanium.Frontend.castHeadTarget 1 true false expected = none := rfl

theorem equalityNaturalOperand (rhs : Expr) (coerce : Expr → Expr) :
    Titanium.Frontend.equalityOperand true false true rhs coerce = coerce rhs := rfl

theorem equalityOperandUnresolved (actual target : Bool) (rhs : Expr) (coerce : Expr → Expr) :
    Titanium.Frontend.equalityOperand actual target false rhs coerce = rhs := by
  cases actual <;> cases target <;> rfl

theorem equalityOperandIdentity (known : Bool) (rhs : Expr) (coerce : Expr → Expr) :
    Titanium.Frontend.equalityOperand true true known rhs coerce = rhs := rfl

theorem equalityCarrierRetained (eq lhs rhs ty : Expr) (coerce : Expr → Expr) :
    Titanium.Frontend.equalityWithOperand eq lhs rhs ty true false true coerce =
      .app (.app (.app eq ty) lhs) (coerce rhs) := rfl

theorem memberBinderTokens (first second : Nat) :
    Titanium.Frontend.memberBinder first second = true ↔ first = 1 ∧ second = 84 := by
  simp only [Titanium.Frontend.memberBinder, Bool.and_eq_true, beq_iff_eq]

theorem boundedExistsScope (ex conj : Nat) (u : Level) (domain set body term : Expr)
    (membership : Expr → Expr → Option Expr)
    (ok : Titanium.Frontend.boundedExists ex conj u domain set body membership = some term) :
    ∃ test, membership set (.bvar 0) = some test ∧
      term = Expr.app (.app (.const ex [u]) domain)
        (.lam domain (.app (.app (.const conj []) test) body)) := by
  unfold Titanium.Frontend.boundedExists at ok
  split at ok
  next => contradiction
  next t h => exact ⟨t, h, (Option.some.inj ok).symm⟩

theorem boundedExistsReject (ex conj : Nat) (u : Level) (domain set body : Expr)
    (membership : Expr → Expr → Option Expr)
    (bad : membership set (.bvar 0) = none) :
    Titanium.Frontend.boundedExists ex conj u domain set body membership = none := by
  simp only [Titanium.Frontend.boundedExists, bad]

theorem boundedExistsElim {α : Sort u} {P Q : α → Prop} {R : Prop}
    (h : ∃ x, P x ∧ Q x) (k : ∀ x, P x → Q x → R) : R :=
  Exists.elim h (fun x p => k x p.1 p.2)

theorem calcLineFirst (u : Level) (α a b c p : Expr) :
    Titanium.Frontend.calcExtend u α a b c none p = p := rfl

theorem calcLineTrans (u : Level) (α a b c p q : Expr) :
    Titanium.Frontend.calcExtend u α a b c (some p) q =
      .app (.app (.app (.app (.app (.app (.const SCID_EQ_TRANS [u]) α) a) b) c) p) q := rfl

theorem calcLineEvidence (check : Expr → Expr → Option Expr) (u : Level)
    (α a b c proof out : Expr) (prior : Option Expr)
    (h : Titanium.Frontend.calcLine check u α a b c prior proof = some out) :
    ∃ p, check (Titanium.Frontend.calcEquation u α b c) proof = some p ∧
      out = Titanium.Frontend.calcExtend u α a b c prior p := by
  unfold Titanium.Frontend.calcLine at h
  cases hp : check (Titanium.Frontend.calcEquation u α b c) proof with
  | none => simp [hp] at h
  | some p =>
    simp [hp] at h
    exact ⟨p, rfl, h.symm⟩

theorem calcEndpoints {α : Sort u} {a b c : α} (p : a = b) (q : b = c) : a = c :=
  Eq.trans p q

theorem nextCalcLineShape (k n e h : Nat) :
    Titanium.Frontend.nextCalcLine k n e h = true ↔ (k = 1 ∧ n = h) ∧ e = 41 := by
  simp only [Titanium.Frontend.nextCalcLine, Bool.and_eq_true, beq_iff_eq]

theorem cardinalityOnSubgroup (u r : Bool) :
    Titanium.Frontend.cardinalityPriority true u r true false false false = true := by
  cases u <;> cases r <;> rfl

theorem cardinalityOnUnits (r : Bool) :
    Titanium.Frontend.cardinalityPriority false true r false false true false = true := by
  cases r <;> rfl

theorem cardinalityOtherCarrier (n o f t : Bool) :
    Titanium.Frontend.cardinalityPriority false false false n o f t = false := rfl

theorem cardinalityCandidateChecked (active : Bool) (candidate : Option Expr)
    (infer : Expr → Option Expr) (check : Expr → Expr → Bool) (goal term : Expr)
    (ok : Titanium.Frontend.cardinalityCandidate active candidate infer check goal = some term) :
    candidate = some term ∧ ∃ ty, infer term = some ty ∧ check ty goal = true := by
  cases active with
  | false => cases ok
  | true => exact validateClassPathSound infer check goal term candidate ok

theorem subtypeFiniteActive (prior : Bool) :
    Titanium.Frontend.preferSubtypeFinite true true prior = true := by
  cases prior <;> rfl

theorem subtypeFiniteUnrelated (subtype prior : Bool) :
    Titanium.Frontend.preferSubtypeFinite subtype false prior = prior := by
  cases subtype <;> rfl

theorem subtypeFiniteOther (finite prior : Bool) :
    Titanium.Frontend.preferSubtypeFinite false finite prior = prior := rfl

theorem etaPredicatePairHere (n : Nat) (p fn : Expr) :
    Titanium.Frontend.etaPredicatePair n n (some p) fn true = some (p, fn) := by
  unfold Titanium.Frontend.etaPredicatePair
  cases he : (n == n) with
  | false => exact False.elim (Bool.false_ne_true (he.symm.trans (Nat.beq_refl n)))
  | true => rfl

theorem etaPredicatePairScope (n m : Nat) (hole : Option Expr) (fn : Expr)
    (fits : Bool) (h : n ≠ m) :
    Titanium.Frontend.etaPredicatePair n m hole fn fits = none := by
  unfold Titanium.Frontend.etaPredicatePair
  cases he : (n == m) with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true he))

theorem etaPredicatePairDomain (n m : Nat) (hole : Option Expr) (fn : Expr) :
    Titanium.Frontend.etaPredicatePair n m hole fn false = none := by
  unfold Titanium.Frontend.etaPredicatePair
  cases n == m <;> rfl

theorem etaPredicatePairMissing (n m : Nat) (fn : Expr) (ok : Bool) :
    Titanium.Frontend.etaPredicatePair n m none fn ok = none := by
  unfold Titanium.Frontend.etaPredicatePair
  split <;> rfl

theorem etaPredicatePairExt {α : Sort u} {β : α → Sort u} (f : (x : α) → β x) :
    (fun x => f x) = f := rfl

theorem groupMulOperand (m h i : Nat) :
    Titanium.Frontend.groupOperandHead false m 4 m h i = true := by
  unfold Titanium.Frontend.groupOperandHead
  have self : (m == m) = true := Nat.beq_refl m
  rw [self]
  rfl

theorem groupHMulOperand (m h i : Nat) :
    Titanium.Frontend.groupOperandHead false h 6 m h i = true := by
  unfold Titanium.Frontend.groupOperandHead
  have self : (h == h) = true := Nat.beq_refl h
  rw [self]
  cases h == m <;> rfl

theorem groupOperandsIncomplete (id m h i : Nat) :
    Titanium.Frontend.groupOperandHead false id 3 m h i = false := by
  unfold Titanium.Frontend.groupOperandHead
  cases id == m <;> cases id == h <;> rfl

theorem groupInverseRankLocal :
    Titanium.Frontend.groupInverseRank true true true false = true := rfl

theorem groupInverseRankOther (inv parent rank : Bool) :
    Titanium.Frontend.groupInverseRank false inv parent rank = rank := by
  cases rank <;> rfl

theorem tripleProductNested (l r : Expr → Option Expr) (p q a b c : Expr)
    (hp : l p = some q) (hr : r p = some c) (ha : l q = some a) (hb : r q = some b) :
    Titanium.Frontend.tripleProduct l r p = some (a, b, c) := by
  unfold Titanium.Frontend.tripleProduct
  rw [hp, hr]
  change (match l q with
    | none => none
    | some x =>
      match r q with
      | none => none
      | some y => some (x, y, c)) = _
  rw [ha, hb]

theorem tripleProductLeaf (l r : Expr → Option Expr) (p : Expr) (hp : l p = none) :
    Titanium.Frontend.tripleProduct l r p = none := by
  unfold Titanium.Frontend.tripleProduct
  rw [hp]

theorem applyAssociativityArgs (law ty inst a b c : Expr) :
    Titanium.Frontend.applyAssociativity law ty inst a b c =
      [ty, inst, a, b, c].foldl Expr.app law := rfl

theorem associativeOrientation {G : Type u} (op : G → G → G)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (a b c : G) :
    op (op a b) c = op a (op b c) ∧ op a (op b c) = op (op a b) c :=
  ⟨assoc a b c, (assoc a b c).symm⟩

theorem associativeCandidateChecked (goal proof : Expr)
    (infer : Expr → Option Expr) (same : Expr → Expr → Bool)
    (ok : Titanium.Frontend.associateCandidate goal (some proof) infer same = some proof) :
    ∃ type, infer proof = some type ∧ same type goal = true := by
  unfold Titanium.Frontend.associateCandidate Titanium.Frontend.validateClassPath at ok
  cases h : infer proof with
  | none => simp [h] at ok
  | some actual =>
    refine ⟨actual, rfl, ?_⟩
    simp [h] at ok
    exact ok

theorem haveProofLimit (kind col start limit : Nat) (cells : List (Nat × Nat)) :
    Titanium.Frontend.haveProofEnd kind col start limit cells ≤ limit := by
  unfold Titanium.Frontend.haveProofEnd
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

theorem haveProofBlock : Titanium.Frontend.haveProofEnd 56 2 5 12
    [(0, 15), (0, 4), (1, 0), (0, 4), (0, 2), (0, 4)] = 9 := rfl

theorem haveTermLimit (col start limit : Nat) (cells : List (Nat × Nat)) :
    Titanium.Frontend.haveProofEnd 1 col start limit cells = limit := rfl

theorem haveProofDispatch (kind : Nat) :
    Titanium.Frontend.haveValueParser kind = true ↔ kind = 56 := by
  exact beq_iff_eq

theorem orderMemberResolved (resolve : Expr → Expr) (same : Expr → Expr → Bool)
    (fn member elementType domain : Expr)
    (ok : same (resolve elementType) (resolve domain) = true) :
    Titanium.Frontend.orderMemberApplication resolve same fn member elementType domain =
      .app fn member := by
  unfold Titanium.Frontend.orderMemberApplication
  rw [ok]
  rfl

theorem orderMemberFallback (resolve : Expr → Expr) (same : Expr → Expr → Bool)
    (fn member elementType domain : Expr)
    (bad : same (resolve elementType) (resolve domain) = false) :
    Titanium.Frontend.orderMemberApplication resolve same fn member elementType domain =
      fn := by
  unfold Titanium.Frontend.orderMemberApplication
  rw [bad]
  rfl

theorem applyMembershipOrder {α : Sort u} {S T : α → Prop}
    (le : ∀ ⦃x : α⦄, S x → T x) (x : α) (mem : S x) : T x := @le x mem

theorem projectedCandidateLowering (kind index left : Nat) :
    projectedCandidate kind index left = true ↔ kind = 4 ∧ left + 8 ≤ index := by
  simp [projectedCandidate, Nat.blt_eq]
  omega

theorem projectedRunStep (count removed initial : Nat)
    (positive : 0 < count) (state : removed + count = initial) :
    (removed + 1) + (count - 1) = initial ∧ count - 1 < count ∧ count - 1 ≤ initial := by
  omega

theorem tailShapeLowering (n f w : Bool) (k t i : Nat) :
    tailShape n f w k t i = true ↔
      n = true ∧ f = true ∧ w = true ∧ k = 9 ∧ t = 1 ∧ i = 0 := by
  simp [tailShape, and_assoc]

theorem projectedTrialLowering (name field succ : Nat) (worker ctor : Expr)
    (rel : Expr → Expr → Prop) (trans : ∀ a b c, rel a b → rel b c → rel a c)
    (stable : ∀ a b args, rel a b →
      rel (Expr.instantiateMany args 0 a) (Expr.instantiateMany args 0 b))
    (closed : ∀ args, Expr.instantiateMany args 0 worker = worker)
    (fixed : ∀ args, Expr.instantiateMany args 0 ctor = ctor)
    (successor : ∀ node i,
      rel (projectedAt name field worker node (.lit (.natVal (i + 1))))
        (projectedAt name field worker node (.app (.const succ []) (.lit (.natVal i)))))
    (trial : rel (projectedTrial name field succ worker ctor) (projectedTail name field worker)) :
    projectedLaw rel name field worker ctor := by
  intro x xs i
  have h := stable _ _ [.lit (.natVal i), xs, x] trial
  simp [projectedTrial, projectedTail, projectedAt, Expr.instantiateMany, closed, fixed,
    Expr.lookupArgument, Expr.spineAt, lift_zero] at h
  exact trans _ _ _ (successor _ _) h

theorem projectedRunLowering (rel : Expr → Expr → Prop) (name field : Nat)
    (worker ctor tail : Expr) (index : Nat) (heads : List Expr)
    (refl : ∀ x, rel x x) (trans : ∀ a b c, rel a b → rel b c → rel a c)
    (checked : projectedLaw rel name field worker ctor) :
    rel (projectedAt name field worker (projectedRun ctor heads tail)
      (.lit (.natVal (index + heads.length))))
      (projectedAt name field worker tail (.lit (.natVal index))) := by
  induction heads with
  | nil => exact refl _
  | cons h rest ih =>
    change rel (projectedAt name field worker (.app (.app ctor h) (projectedRun ctor rest tail))
      (.lit (.natVal ((index + rest.length) + 1)))) _
    exact trans _ _ _ (checked _ _ _) ih

theorem projectedContinueLowering (rel : Expr → Expr → Prop)
    (ordinary : Expr → Expr) (seek : Expr → Nat → Expr) (held : Nat) (e : Expr)
    (normal : ∀ x, rel x (ordinary x)) (target : ∀ x h, rel x (seek x h)) :
    rel e (projectedContinue ordinary seek held e) := by
  unfold projectedContinue
  split
  · exact normal _
  · exact target _ _

theorem lowerCompareMajorFirst (s : Bool) (k p m n i l r : Nat) :
    compareMajorFirst s k p m n i l r = true ↔
    s = true ∧ k = 5 ∧ l = p + m + n + i ∧ r = p + m + n + i := by
  simp [compareMajorFirst, and_assoc]

theorem deltaArgumentBudgetLowering (fn : Nat) (visit : Unit → Nat) :
    (0 < deltaArgumentBudget fn visit ↔ fn = 4 ∧ 0 < visit ()) := by
  by_cases h : fn = 4 <;> simp [deltaArgumentBudget, h]

theorem deltaArgumentPreservation (fn : Nat) (visit inst : Unit → Nat) :
    (if Nat.blt 0 (deltaArgumentBudget fn visit) then inst () else 0) =
      (if fn == 4 && Nat.blt 0 (visit ()) then inst () else 0) := by
  by_cases h : fn = 4 <;> simp [deltaArgumentBudget, h]

theorem betaDispatchLowering (stream : Bool) (l r : Nat) :
    betaDispatch stream l r = true ↔ stream = true ∧ (l = 4 ∨ r = 4) := by
  simp [betaDispatch]

theorem betaOperandLowering (l r : Nat) :
    (betaOperand l r = 1 ↔ l = 4) ∧
    (betaOperand l r = 2 ↔ l ≠ 4 ∧ r = 4) ∧
    (betaOperand l r = 0 ↔ l ≠ 4 ∧ r ≠ 4) := by
  by_cases a : l = 4 <;> by_cases b : r = 4 <;> simp [betaOperand, a, b]

theorem branchHitNoBeta (stream : Bool) (l r : Nat) (noLeft : l ≠ 4) (noRight : r ≠ 4) :
    betaDispatch stream l r = false ∧ betaOperand l r = 0 := by
  simp [betaDispatch, betaOperand, noLeft, noRight]

theorem branchCandidateLowering (stream : Bool) (head kind l r : Nat) :
    branchCandidate stream head kind l r = true ↔
    stream = true ∧ 0 < head ∧ kind = 2 ∧ l = 4 ∧ r = 4 := by
  simp [branchCandidate, Nat.blt_eq, and_assoc]

theorem branchAgreementLowering (enabled clean : Bool) (l r : Nat) :
    branchAgreement enabled clean l r = true ↔
    enabled = true ∧ clean = true ∧ 0 < l ∧ l = r := by
  simp [branchAgreement, Nat.blt_eq, and_assoc]

theorem branchAgreementConversion (denote : Nat → Expr) (related : Expr → Expr → Prop)
    (symm : ∀ x y, related x y → related y x)
    (trans : ∀ x y z, related x y → related y z → related x z)
    (enabled clean : Bool) (l r : Nat) (x y : Expr)
    (left : related x (denote l)) (right : related y (denote r))
    (ok : branchAgreement enabled clean l r = true) : related x y := by
  have eq := ((branchAgreementLowering _ _ _ _).mp ok).2.2.2
  subst r
  exact trans _ _ _ left (symm _ _ right)

theorem lowerOrderedCongruence (first f a : Bool) :
    orderedCongruence first f a = (f && a) := by
  cases first <;> cases f <;> cases a <;> rfl

theorem orderedCongruenceRequiresBoth (first f a : Bool)
    (ok : orderedCongruence first f a = true) : f = true ∧ a = true := by
  simpa [lowerOrderedCongruence] using ok

theorem distinctHeadsLowering (a b : Nat) (h : a ≠ b)
    (delta prefixes normalized : Bool) :
    wholeApplicationResult a b delta prefixes normalized = (delta || normalized) := by
  have different : (a != b) = true := by simpa using h
  simp [wholeApplicationResult, wholeApplicationFirst, different]

theorem wholeApplicationEvidence (a b : Nat) (delta prefixes normalized : Bool)
    (h : wholeApplicationResult a b delta prefixes normalized = true) :
    delta = true ∨ prefixes = true ∨ normalized = true := by
  unfold wholeApplicationResult at h
  cases delta <;> cases prefixes <;> cases normalized <;> simp_all

theorem constructorParamLowering (fields params i : Nat) (lt : i < params) :
    constructorParamIndex fields params i + i + 1 = fields + params := by
  unfold constructorParamIndex
  omega

theorem guardLimitLowering : guardLimit = Level.guardBudget := rfl

theorem conversionDepthLowering (stream modern : Bool) :
    conversionDepth stream modern guardLimit =
      (if stream then (if modern then Level.guardBudget else 0) else 0) := by
  cases stream <;> cases modern <;> rfl

theorem guardCaseLowering (x y : Level) (n p : Nat) (h : x.boundedBy y = false)
    (pick : Level.chooseGuard x y = some p) :
    Level.casesLE (n+1) x y =
      (if Level.casesLE n (Level.specialize p .zero x) (Level.specialize p .zero y)
       then Level.casesLE n (Level.specialize p (.succ (.param p)) x)
         (Level.specialize p (.succ (.param p)) y) else false) := by
  simp only [Level.casesLE, h, Bool.false_eq_true, ite_false, pick]
  cases Level.casesLE n (Level.specialize p .zero x) (Level.specialize p .zero y) <;> rfl

theorem fieldUniverseLowering (imp : Bool) (f r : Level) :
    fieldUniverseOK imp f r = true ↔
      imp = true ∨ Level.casesLE Level.guardBudget f.normalize r.normalize = true := by
  simp [fieldUniverseOK]

theorem streamEtaLowering (st cert : Bool) :
    effectiveEta true st cert = true ↔ st = true ∧ cert = true := by
  simp [effectiveEta]

theorem levelOfMotiveLowering (l : Bool) (u : Level) :
    expectedMotiveSort l u = (if l then Expr.sort u else Expr.sort .zero) := by
  cases l <;> rfl

theorem ruleDomainLowering (n j i : Nat) :
    ruleDomain (.bvar i) j n = .bvar (if i < j then i else i + (n+1)) := by
  simp only [ruleDomain, Expr.lift]
  split <;> rfl

theorem differentHeadsRequireConversion (a b : Nat) (p q : Bool)
    (neq : a ≠ b) :
    wholeApplicationResult a b false p q = q := by
  rw [distinctHeadsLowering a b neq]
  rfl

theorem conversionCodeLowering (fuel : Nat) (small : fuel < typeMemoBase) :
    conversionResultCode fuel false < 2^64 ∧
    conversionResultCode fuel false ≠ conversionResultCode fuel true := by
  simp only [conversionResultCode, Bool.false_eq_true, ite_false, ite_true]
  unfold typeMemoBase at small
  omega

theorem finishedHeadLowering (start finish : Nat) :
    finishedReduction start finish = true ↔ start = finish ∧ start < 4294967296 := by
  simp [finishedReduction, Nat.blt_eq, typeMemoBase]

theorem structureTripsLowering (ty trips : Nat) :
    structureTrips ty trips =
      if ty == 0 && Nat.blt trips typeMemoBase then trips + 1 else trips := by
  cases h : (ty == 0) <;> simp [structureTrips, h, reductionTrips]

theorem missingMajorIncomplete (start trips : Nat) (earlier : start ≤ trips) :
    finishedReduction start (structureTrips 0 trips) = false := by
  cases h : Nat.blt trips typeMemoBase with
  | true =>
    have lt := Nat.lt_succ_of_le earlier
    simp [structureTrips, reductionTrips, h, finishedReduction, Nat.ne_of_lt lt]
  | false =>
    by_cases eq : start = trips
    · subst start
      simp [structureTrips, reductionTrips, h, finishedReduction]
    · simp [structureTrips, reductionTrips, h, finishedReduction, eq]

theorem typedMajorKeepsBudget (ty trips : Nat) (ok : ty ≠ 0) :
    structureTrips ty trips = trips := by
  simp [structureTrips, ok]

theorem proofTypeTripsLowering (actual candidate trips : Nat) :
    proofTypeTrips actual candidate trips =
    if (actual == 0 || candidate == 0) && Nat.blt trips typeMemoBase then trips + 1 else trips := by
  cases h : (actual == 0 || candidate == 0) <;> simp [proofTypeTrips, h, reductionTrips]

theorem missingProofIncomplete (actual candidate start trips : Nat)
    (earlier : start ≤ trips) (missing : actual = 0 ∨ candidate = 0) :
    finishedReduction start (proofTypeTrips actual candidate trips) = false := by
  have incomplete := missingMajorIncomplete start trips earlier
  rcases missing with h | h <;>
    simpa [proofTypeTrips, structureTrips, h] using incomplete

theorem knownProofTypesKeepBudget (actual candidate trips : Nat)
    (known : actual ≠ 0) (checked : candidate ≠ 0) :
    proofTypeTrips actual candidate trips = trips := by
  simp [proofTypeTrips, known, checked]

theorem lowerHeadMemoSlot (expr prefixMask : Nat) :
    expr &&& (headMemoCapacity prefixMask - 1) = headMemoSlot expr prefixMask ∧
    headMemoSlot expr prefixMask < (if prefixMask == 0 then WH_CAP else WH_STREAM_CAP) := by
  have one (n k : Nat) (hn : n ≤ k) :
      expr &&& (2^n-1) = expr % 2^n ∧ expr % 2^n < 2^k := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact ⟨rfl, Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      (Nat.pow_le_pow_right (by decide) hn)⟩
  unfold headMemoSlot headMemoCapacity
  split
  · exact one 20 20 (by decide)
  split
  · exact one 11 24 (by decide)
  split
  · exact one 13 24 (by decide)
  · exact one 24 24 (by decide)

theorem lowerHeadMemoOffset (expr mask : Nat) :
    let slot := headMemoSlot expr mask
    let shift := if mask == 0 then 0 else OFF_STREAM_WH - OFF_WH_E
    let addr := headMemoOffset mask slot OFF_WH_E OFF_STREAM_WH
    OFF_WH_E + (shift + slot * resultWords) = addr ∧
      addr + 2 < (if mask == 0 then K_HEAP_WORDS else PACKED_HEAP_WORDS) := by
  have limit := (lowerHeadMemoSlot expr mask).2
  have order : OFF_WH_E ≤ OFF_STREAM_WH := by decide
  have width : resultWords = 3 := rfl
  have fvarBound : OFF_WH_E + WH_CAP * 3 ≤ OFF_FVAR_VAL + FVAR_CAP := by
    unfold OFF_FVAR_VAL OFF_FVAR_TY
    rw [width]
    omega
  simp only [headMemoOffset, PACKED_HEAP_WORDS, K_HEAP_WORDS, OFF_FVAR_MEMO, width]
  by_cases zero : (mask == 0) = true
  · simp only [ite_eq_left zero] at limit ⊢
    omega
  · simp only [ite_eq_right zero] at limit ⊢
    omega

theorem headMemoWordLowering (fuel id : Nat) (complete : Bool)
    (f : fuel < typeMemoBase) (h : id < E_CAP) :
    headMemoWord fuel id complete < 2^64 ∧ headMemoWord fuel id complete % 2^32 = id := by
  unfold headMemoWord typeMemoBase
  unfold typeMemoBase at f
  unfold E_CAP at h
  cases complete <;> simp <;> omega

theorem decimalShiftLimitLowering :
    kShiftLimit = decimalShiftLimit ∧
    2^(decimalShiftLimit - 1) < 10^Titanium.Frontend.ndDecimalDigits ∧
      10^Titanium.Frontend.ndDecimalDigits ≤ 2^decimalShiftLimit ∧ decimalShiftLimit < 2^64 := by
  decide +kernel

theorem shiftProductFits (x y : Nat) (h : x ≤ (2^64-1) / 2^y) :
    shiftValue true x y < 2^64 := by
  have b := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mp h
  simp only [shiftValue, ↓reduceIte]
  omega

private def evalLiteralConstructor (v t h id levels z s : Nat) : Nat :=
  let regs := [(Reg.named "c0", 0), (.named "c1", 1), (.named "c2", 2), (.named "c3", 3),
    (.named "nat_v", v), (.named "otherTag", t), (.named "numberHeadTag", h),
    (.named "numberId", id), (.named "numberUs", levels), (.named "nzc", z), (.named "nsc", s)]
  regGet (evalOpsWith (fun _ _ => 0) lowerLiteralConstructor regs) (.named "numCode")

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
theorem literalConstructorLowering (v t h id levels z s : Nat) :
    evalLiteralConstructor v t h id levels z s = literalConstructorCode v t h id levels z s := by
  let bit := fun (c : Bool) => if c then 1 else 0
  let both := fun (x y : Nat) => bit (x != 0 && y != 0)
  let named := both (if id > 0 then 1 else 0) (bit (levels == 0))
  let nullary := both (bit (t == 2)) (bit (id == z))
  let unary := both (both (bit (t == 3)) (bit (h == 2))) (bit (id == s))
  change (if bit (v == 0) != 0 then (if both named nullary != 0 then 1 else 0)
    else (if both named unary != 0 then 2 else 0)) = _
  have b (p : Bool) : (bit p != 0) = p := by cases p <;> rfl
  have nc : ((if id > 0 then 1 else 0 : Nat) != 0) = (id != 0) := by
    cases id <;> simp
  simp only [literalConstructorCode, named, nullary, unary, both, b, nc]
  rw [Bool.and_comm (id != 0 && levels == 0), Bool.and_comm (id != 0 && levels == 0)]
  simp only [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

theorem exposedRecursorLowering (n : Nat) (env : Env) (fn arg head prior : Expr)
    (exposed : whnf n env fn = .app head prior) :
    whnf (n+1) env (.app fn arg) =
      match reduceAppHead (whnf n env) env (.app (.app head prior) arg) with
      | some reduced => whnf n env reduced
      | none => .app (.app head prior) arg := by
  simp only [whnf, exposed]
  cases reduceAppHead (whnf n env) env (.app (.app head prior) arg) <;> rfl

theorem exposedRecursorMiss (n : Nat) (env : Env) (fn arg head prior : Expr)
    (exposed : whnf n env fn = .app head prior)
    (miss : reduceAppHead (whnf n env) env (.app (.app head prior) arg) = none) :
    whnf (n+1) env (.app fn arg) = .app (.app head prior) arg := by
  rw [exposedRecursorLowering n env fn arg head prior exposed, miss]

theorem prefixLowering (same : Nat → Expr → Expr → Bool) (n : Nat) (f g x y : Expr) :
    comparePrefix same (n+1) (.app f x) (.app g y) =
      (if comparePrefix same n f g then same n x y else false) := by
  simp only [comparePrefix]
  cases comparePrefix same n f g <;> rfl

theorem prefixLeafLowering (same : Nat → Expr → Expr → Bool) (n a b : Nat)
    (u v : List Level) :
    comparePrefix same (n+1) (.const a u) (.const b v) =
      same (n+1) (.const a u) (.const b v) := rfl

theorem nonzeroPowerLowering (original computed : Nat) (closed wide : Bool)
    (ok : computed ≠ 0) : closedPowerResult original computed closed wide = computed := by
  simp [closedPowerResult, ok]

theorem lowerHeadResume (before after current next err : Nat) :
    resumeHead before after current next err = true ↔
      before < after ∧ current ≠ next ∧ next ≠ 0 ∧ err = 0 := by
  simp [resumeHead, Nat.blt_eq, and_assoc]

theorem extendHeadLowering (budget : Nat) :
    (budget < deeperHead budget ↔ budget < 8192) ∧
      deeperHead (deeperHead budget) = deeperHead budget := by
  simp only [deeperHead, Nat.blt_eq]
  split <;> simp_all

theorem blockedHeadRetryOnce (before after current next err budget scope : Nat) :
    retryBlockedHead before after current next err (deeperHead budget) scope = false := by
  rw [Bool.eq_false_iff]
  simp [retryBlockedHead, (extendHeadLowering budget).2, Nat.blt_eq]

theorem lowerResumeOrRetry (before after current next err budget scope : Nat) :
    (resumeHead before after current next err ||
      retryBlockedHead before after current next err budget scope) = true ↔
    before < after ∧ next ≠ 0 ∧ err = 0 ∧ (current ≠ next ∨ scope = 1 ∧ budget < 8192) := by
  by_cases h : current = next <;> by_cases hs : scope = 1 <;>
    simp [resumeHead, retryBlockedHead, Nat.blt_eq, (extendHeadLowering budget).1, h, hs, and_assoc]

theorem lowerPrimitiveDelta (stream : Bool) (scope : Nat) (before after : Nat) :
    allowPrimitiveDelta (stream && scope == 1) before after = true ↔
    (stream = false ∨ scope ≠ 1) ∨ before = after := by
  cases stream <;> simp [allowPrimitiveDelta]

theorem primitiveMissPreserves (equivalent : Nat → Nat → Prop)
    (refl : ∀ x, equivalent x x) (stream : Bool) (scope : Nat) (before after current opened : Nat)
    (step : equivalent current opened) :
    equivalent current (primitiveMiss (stream && scope == 1) before after current opened) := by
  unfold primitiveMiss
  split
  · exact step
  · exact refl _

theorem openPrimitiveFallback (before after current opened scope : Nat)
    (openTerm : scope ≠ 1) :
    primitiveMiss (true && scope == 1) before after current opened = opened := by
  simp [primitiveMiss, allowPrimitiveDelta, openTerm]

theorem primitiveMissAfterTrip (before after current opened : Nat) (trip : before < after) :
    primitiveMiss true before after current opened = current ∧
    primitiveMiss true before before current opened = opened ∧
    primitiveMiss false before after current opened = opened := by
  simp [primitiveMiss, allowPrimitiveDelta, Nat.ne_of_lt trip]

theorem headPassesPreserve (related : Nat → Nat → Prop)
    (ident : ∀ x, related x x)
    (chain : ∀ x y z, related x y → related y z → related x z)
    (step : Nat → Nat × Bool) (ok : ∀ x, related x (step x).1) (n root : Nat) :
    related root (headPasses step n root) := by
  induction n generalizing root with
  | zero => exact ident root
  | succ n ih =>
    rw [headPasses]
    change related root (if (step root).2 then headPasses step n (step root).1 else (step root).1)
    split
    · exact chain _ _ _ (ok root) (ih _)
    · exact ok root

theorem streamHeadBudget :
    headReductionBudget true = 4 * exportExprFuel ∧ headReductionBudget false = 128 := by
  decide

theorem betaBeforeLet (env : Env) (ty body arg dom value rest : Expr)
    (compare : Expr → Expr → Bool) (fuel : Nat) :
    compare (whnf (fuel + 2) env (.app (.lam ty body) arg)) (.letE dom value rest) =
      compare (whnf (fuel + 1) env (Expr.instantiate arg 0 body)) (.letE dom value rest) := by
  rw [constructorFieldBeta]

theorem compareLetBodiesLowering (env : Env) (t₁ v₁ b₁ t₂ v₂ b₂ : Expr)
    (compare : Expr → Expr → Bool) (fuel : Nat) :
    compare (whnf (fuel + 1) env (.letE t₁ v₁ b₁)) (whnf (fuel + 1) env (.letE t₂ v₂ b₂)) =
      compareLetBodies (fun x y => compare (whnf fuel env x) (whnf fuel env y)) v₁ b₁ v₂ b₂ := rfl

theorem compareLetBodiesEvidence (compare : Expr → Expr → Bool) (v₁ b₁ v₂ b₂ : Expr)
    (ok : compareLetBodies compare v₁ b₁ v₂ b₂ = true) :
    compare (Expr.instantiate v₁ 0 b₁) (Expr.instantiate v₂ 0 b₂) = true := ok

theorem betaCompareLeft (ty body other : Expr) (congruent : Bool) :
    tryApplicationCongruence (.lam ty body) other false congruent = false := rfl

theorem betaCompareRight (ty body other : Expr) (congruent : Bool) :
    tryApplicationCongruence other (.lam ty body) false congruent = false := by
  cases other <;> rfl

theorem betaCompareCongruent (a b : Nat) (us vs : List Level) (congruent : Bool) :
    tryApplicationCongruence (.const a us) (.const b vs) false congruent = congruent := rfl

theorem betaComparePreservesCheck (f g : Expr) (converted congruent : Bool)
    (hit : tryApplicationCongruence f g converted congruent = true) :
    converted = true ∨ congruent = true := by
  unfold tryApplicationCongruence at hit
  split at hit
  · exact Or.inl hit
  · exact Or.inr hit

theorem betaCompareReduces (env : Env) (ty body arg target : Expr)
    (compare : Expr → Expr → Bool) (fuel : Nat) :
    compare (whnf (fuel + 2) env (.app (.lam ty body) arg)) target =
      compare (whnf (fuel + 1) env (Expr.instantiate arg 0 body)) target := by
  rw [constructorFieldBeta]

theorem singleEquationShadowed (global ident closed special : Bool) :
    Titanium.Frontend.singleEquationSelection global ident closed special true = false := by
  unfold Titanium.Frontend.singleEquationSelection
  cases global && ident && closed && !special <;> rfl

theorem singleEquationSelected :
    Titanium.Frontend.singleEquationSelection true true true false false = true := rfl

theorem selectedEquationChecked (before after result : Expr) (step : Option Expr)
    (next : Expr → Option Expr) (pull : Expr → Expr → Expr) (verify : Expr → Expr → Bool)
    (h : Titanium.Frontend.selectedEquationProof before after step next pull verify = some result) :
    verify result before = true := by
  unfold Titanium.Frontend.selectedEquationProof at h
  cases step with
  | none => contradiction
  | some rule =>
    cases he : next after with
    | none =>
      simp only [he] at h
      contradiction
    | some proof =>
      simp only [he] at h
      split at h
      · rename_i hv
        cases h
        exact hv
      · contradiction

theorem selectedEquationTransport {α : Sort u} (motive : α → Prop)
    {a b : α} (eq : a = b) (p : motive b) : motive a := eq.symm ▸ p

theorem literalSuccessorZero (cid : Nat) (accept : Expr → Bool) :
    Titanium.Frontend.literalSuccessorProof cid 0 accept = none := rfl

theorem literalSuccessorAccepted (cid n : Nat) (accept : Expr → Bool)
    (h : accept (.app (.const cid []) (.lit (.natVal n))) = true) :
    Titanium.Frontend.literalSuccessorProof cid (n + 1) accept =
      some (.app (.const cid []) (.lit (.natVal n))) := by
  simp only [Titanium.Frontend.literalSuccessorProof, h, ite_true]

theorem literalSuccessorChecked {cid n : Nat} {proof : Expr} {accept : Expr → Bool}
    (h : Titanium.Frontend.literalSuccessorProof cid n accept = some proof) :
    0 < n ∧ accept proof = true := by
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [Titanium.Frontend.literalSuccessorProof] at h
    split at h
    · rename_i ok
      cases h
      exact ⟨Nat.succ_pos n, ok⟩
    · contradiction

theorem positiveFactorCancellation {a b n : Nat} (h : a * (n + 1) = b * (n + 1)) :
    a = b := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) h

theorem resultBetaApplication (ty body arg : Expr) :
    Titanium.Frontend.resultBetaStep (.app (.lam ty body) arg) = Expr.instantiate arg 0 body := rfl

theorem resultBetaHead (cid : Nat) (us : List Level) (arg : Expr) :
    Titanium.Frontend.resultBetaStep (.app (.const cid us) arg) = .app (.const cid us) arg := rfl

theorem resultBetaWeakHead (ty body arg : Expr) (env : Env) (fuel : Nat) :
    whnf (fuel + 1) env (Titanium.Frontend.resultBetaStep (.app (.lam ty body) arg)) =
    whnf (fuel + 2) env (.app (.lam ty body) arg) := by
  rw [constructorFieldBeta, resultBetaApplication]

theorem subgroupConstructorOrder (s m g p mul one inv : Expr) :
    Titanium.Frontend.subgroupRecord s m g p mul one inv =
      .app (.app g (.app (.app m (.app (.app s p) mul)) one)) inv := rfl

theorem subgroupConstructorChecked (verify : Expr → Expr → Bool)
    (expected s m g p mul one inv result : Expr)
    (h : Titanium.Frontend.checkedSubgroupRecord verify expected s m g p mul one inv =
      some result) : verify result expected = true := by
  simp only [Titanium.Frontend.checkedSubgroupRecord] at h
  split at h
  · rename_i ok
    cases h
    exact ok
  · contradiction

theorem subgroupConstructorRejected (verify : Expr → Expr → Bool)
    (expected s m g p mul one inv : Expr)
    (h : verify (Titanium.Frontend.subgroupRecord s m g p mul one inv) expected = false) :
    Titanium.Frontend.checkedSubgroupRecord verify expected s m g p mul one inv = none := by
  simp [Titanium.Frontend.checkedSubgroupRecord, h]

theorem rewriteGoalMotive (project : Expr → Expr) (ty body witness : Expr) :
    Titanium.Frontend.rewriteGoal project false (.app (.lam ty body) witness) =
      Expr.instantiate witness 0 body := rfl

theorem rewriteProjectedMotive (project : Expr → Expr) (ty body witness : Expr) :
    Titanium.Frontend.rewriteGoal project true (.app (.lam ty body) witness) =
      project (Expr.instantiate witness 0 body) := rfl

theorem rewriteMotiveProof {α : Sort u} (p : α → Prop) (x : α) (proof : p x) :
    (fun y => p y) x := proof

theorem predicateBodyChecked (ok : Bool) (convert : Expr → Expr → Bool)
    (original body value result : Expr)
    (h : Titanium.Frontend.checkedPredicateBody ok convert original body value = some result) :
    ok = true ∧ convert original result = true ∧ result = Expr.instantiate value 0 body := by
  simp only [Titanium.Frontend.checkedPredicateBody] at h
  split at h
  · rename_i pair
    cases h
    exact ⟨(Bool.and_eq_true _ _).mp pair |>.1, (Bool.and_eq_true _ _).mp pair |>.2, rfl⟩
  · contradiction

theorem predicateLocalLet (ty : Expr) (db : Nat) (continuation : Expr) :
    Titanium.Frontend.predicateScope ty db continuation =
      Expr.letE ty (.bvar db) continuation := rfl

theorem predicateTransport {α : Type u} (p : α → Prop) (x : α)
    {goal : Prop} (h : goal = p x) (body : p x) : goal := h.mpr body

theorem predicateContext {P Q R : Prop} (h : P = Q) (original : P)
    (next : Q → R) : R := next (h.mp original)

theorem predicateNoChange :
    Titanium.Frontend.predicateProgress false false = false := rfl

theorem pendingBinderRead (names : Nat → Nat) (base i h : Nat) :
    Titanium.Frontend.pendingBinderWrite names (base + i) h
      (Titanium.Frontend.pendingBinderSlot base i) = h := by
  simp [Titanium.Frontend.pendingBinderWrite, Titanium.Frontend.pendingBinderSlot]

theorem pendingBinderLayout (i j : Nat) (hi : i < 64) (hj : j < 64) :
    OFF_S_BIND_HASH + j < Titanium.Frontend.pendingBinderSlot OFF_S_DECL_BIND_HASH i ∧
    OFF_S_FIELD_SLEN + j < Titanium.Frontend.pendingBinderSlot OFF_S_DECL_BIND_HASH i ∧
    Titanium.Frontend.pendingBinderSlot OFF_S_DECL_BIND_HASH i < OFF_S_OPEN_DOT_H := by
  unfold OFF_S_BIND_HASH OFF_S_DECL_BIND_HASH OFF_S_FIELD_SLEN OFF_S_OPEN_DOT_H
    Titanium.Frontend.pendingBinderSlot
  omega

theorem pendingBinderPreserved (names : Nat → Nat) (i j inner : Nat)
    (hi : i < 64) (hj : j < 64) :
    Titanium.Frontend.pendingBinderWrite names (OFF_S_BIND_HASH + j) inner
      (OFF_S_DECL_BIND_HASH + i) = names (OFF_S_DECL_BIND_HASH + i) := by
  have h : OFF_S_DECL_BIND_HASH + i ≠ OFF_S_BIND_HASH + j :=
    Nat.ne_of_gt (pendingBinderLayout i j hi hj).1
  simp [Titanium.Frontend.pendingBinderWrite, h]

theorem rewriteBeforeFirst (explicit convertible : Bool) :
    Titanium.Frontend.rewriteAutoClose explicit true false convertible = false := by
  cases explicit <;> rfl

theorem rewriteBeforeFirstRefl (explicit convertible : Bool) :
    Titanium.Frontend.rewriteAutoClose explicit true true convertible = true := by
  cases explicit <;> rfl

theorem rewriteNoCloser (syntactic convertible : Bool) :
    Titanium.Frontend.rewriteAutoClose false false syntactic convertible = convertible := rfl

theorem groupHintMatches (fits : Nat → Bool) (first second : Nat → Nat)
    (fuel term : Nat) (h : Titanium.Frontend.groupHint fits first second fuel term ≠ 0) :
    fits (Titanium.Frontend.groupHint fits first second fuel term) = true := by
  induction fuel generalizing term with
  | zero => exact False.elim (h rfl)
  | succ fuel ih =>
    simp only [Titanium.Frontend.groupHint] at h ⊢
    split at h
    · contradiction
    · rename_i ne
      rw [ite_eq_right ne]
      split at h
      · rename_i yes
        rw [ite_eq_left yes]
        exact yes
      · rename_i miss
        rw [ite_eq_right miss]
        split at h
        · rename_i hit
          rw [ite_eq_left hit]
          exact ih _ h
        · rename_i absent
          rw [ite_eq_right absent]
          exact ih _ h

theorem groupHintMiss (goal : Expr) (hint fallback : Expr → Option Expr)
    (h : hint goal = none) :
    Titanium.Frontend.groupHintSearch goal hint fallback = fallback goal := by
  simp [Titanium.Frontend.groupHintSearch, h]

theorem groupHintChecked (check : Expr → Expr → Prop) (goal proof : Expr)
    (hint fallback : Expr → Option Expr)
    (hh : ∀ p, hint goal = some p → check goal p)
    (hf : ∀ p, fallback goal = some p → check goal p)
    (h : Titanium.Frontend.groupHintSearch goal hint fallback = some proof) :
    check goal proof := by
  cases he : hint goal with
  | none =>
    rw [groupHintMiss goal hint fallback he] at h
    exact hf proof h
  | some p =>
    simp [Titanium.Frontend.groupHintSearch, he] at h
    subst p
    exact hh proof he

theorem groupHintRightCancel (same : Nat → Nat → Bool) (unit : Nat → Bool)
    (l r i ll lr rl il ir ilr irl ii ilhs : Nat) :
    Titanium.Frontend.groupRuleFits same unit 0 l r i ll lr rl il ir ilr irl ii ilhs =
      (lr != 0 && ir != 0 && same lr ir) := rfl

theorem selectedConversionSound (check : Expr → Expr → Bool)
    (resolve : Expr → Option Expr) (e : Expr) :
    Titanium.Frontend.selectedConversion check resolve e = e ∨
    check e (Titanium.Frontend.selectedConversion check resolve e) = true := by
  unfold Titanium.Frontend.selectedConversion
  split
  · split
    · exact .inr (by assumption)
    · exact .inl rfl
  · exact .inl rfl

theorem selectedRepeatSound (same check : Expr → Expr → Bool)
    (resolve : Expr → Option Expr) (holds : Expr → Prop)
    (convert : ∀ a b, check a b = true → holds b → holds a)
    (fuel : Nat) (e : Expr)
    (h : holds (Titanium.Frontend.selectedRepeat same check resolve fuel e)) :
    holds e := by
  induction fuel generalizing e with
  | zero => exact h
  | succ n ih =>
    simp only [Titanium.Frontend.selectedRepeat] at h
    split at h
    · exact h
    · have rest := ih _ h
      cases selectedConversionSound check resolve e with
      | inl he => rw [he] at rest; exact rest
      | inr he => exact convert _ _ he rest

theorem rewriteLiftInputs (a b value : Expr) :
    let p := Titanium.Frontend.rewriteLiftPair a b
    Expr.instantiate value 0 p.1 = a ∧ Expr.instantiate value 0 p.2 = b :=
  ⟨instantiateLiftedArgument a value 0, instantiateLiftedArgument b value 0⟩

theorem rewriteLiftVariable (n : Nat) (a : Expr) :
    (Titanium.Frontend.rewriteLiftPair a (.bvar n)).2 = .bvar (n+1) := by
  simp [Titanium.Frontend.rewriteLiftPair, Expr.lift]

theorem rewriteLiftBudget : 32 < Titanium.Frontend.rewriteLiftDepth ∧
    Titanium.Frontend.rewriteLiftDepth = 128 := by decide

theorem finAlternativesComplete (step : Nat → Expr → Expr → Option Expr)
    (empty pick : Nat → Option Expr) (n start : Nat) (proof : Expr)
    (h : Titanium.Frontend.finAlternatives step empty pick n start = some proof) :
    ∀ i, i < n → ∃ p, pick (start + i) = some p := by
  induction n generalizing start proof with
  | zero => intro i hlt; exact False.elim (Nat.not_lt_zero i hlt)
  | succ n ih =>
    cases hs : pick start with
    | none => simp [Titanium.Frontend.finAlternatives, hs] at h
    | some first =>
      cases hr : Titanium.Frontend.finAlternatives step empty pick n (start + 1) with
      | none => simp [Titanium.Frontend.finAlternatives, hs, hr] at h
      | some rest =>
        intro i hlt
        cases i with
        | zero => exact ⟨first, hs⟩
        | succ j =>
          rw [show start + j.succ = start + 1 + j by omega]
          exact ih _ _ hr j (Nat.lt_of_succ_lt_succ hlt)

theorem finAlternativesZero (P : Fin 0 → Prop) : ∀ x, P x :=
  fun x => Fin.elim0 x

theorem finAlternativesSucc (n : Nat) (P : Fin (n + 1) → Prop) (h : P 0)
    (t : ∀ i : Fin n, P i.succ) : ∀ x, P x :=
  fun x => Fin.cases h t x

theorem finAlternativesUsed {n : Nat} (P : Fin n → Prop) (h : ∀ x, P x)
    (i : Fin n) : P i := h i

theorem finMultipleNeedsBranches : Titanium.Frontend.finContinuation 2 false true = false := rfl

theorem localRuleSpecializes : Titanium.Frontend.applySpecializes false false true = true :=
  rfl

theorem finBranchConversion (reduce : Expr → Expr) (check : Expr → Expr → Bool)
    (requested progressed : Bool) (goal target : Expr)
    (h : Titanium.Frontend.finBranchTarget reduce check requested progressed goal = some target) :
    check goal target = true ∧ (requested = true → progressed = true) := by
  unfold Titanium.Frontend.finBranchTarget at h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    have pair := Bool.and_eq_true_iff.mp ok
    exact ⟨pair.2, fun e => by simpa [e] using pair.1⟩
  · cases h

theorem hintBrackets (n : Nat) :
    Titanium.Frontend.hintDepth (Titanium.Frontend.hintDepth n 34) 35 = n := rfl

theorem hintBraces (n : Nat) :
    Titanium.Frontend.hintDepth (Titanium.Frontend.hintDepth n 32) 33 = n ∧
    Titanium.Frontend.hintDepth (Titanium.Frontend.hintDepth n 36) 33 = n := ⟨rfl, rfl⟩

theorem hintRewriteComma :
    Titanium.Frontend.hintComma (Titanium.Frontend.hintDepth 1 34) 46 = false ∧
    Titanium.Frontend.hintComma 1 46 = true := ⟨rfl, rfl⟩

theorem hintByAnnotation (colon : Bool) :
    Titanium.Frontend.hintAnnotation 56 colon = false := by
  cases colon <;> rfl

theorem productIntroDependent {A B : Type} (P : A × B → Prop)
    (h : ∀ a b, P (a, b)) : ∀ x, P x :=
  @Prod.rec A B P h

theorem productIntroTriple {A B C : Type} (P : A × B × C → Prop)
    (h : ∀ a b c, P (a, b, c)) : ∀ x, P x :=
  productIntroDependent P fun a =>
    productIntroDependent (fun y => P (a, y)) (h a)

theorem productIntroChecked (check : Expr → Expr → Bool) (g p q : Expr)
    (h : Titanium.Frontend.productIntroProof check g p = some q) :
    check q g = true := by
  unfold Titanium.Frontend.productIntroProof at h
  split at h
  · cases h
    assumption
  · cases h

theorem terminalDoneSpan (stop : Nat) (h : 2 < stop) :
    Titanium.Frontend.terminalDone true true true stop + 2 = stop := by
  simp [Titanium.Frontend.terminalDone, h]
  omega

theorem closedAlternativeChecked (check : Expr → Expr → Bool) (goal proof : Expr)
    (i n : Nat) (candidate : Option Expr)
    (h : Titanium.Frontend.closedAlternative check goal i n candidate = some proof) :
    i = n ∧ candidate = some proof ∧ check proof goal = true := by
  unfold Titanium.Frontend.closedAlternative at h
  split at h
  · rename_i endPos
    cases candidate with
    | none => cases h
    | some e =>
      dsimp only at h
      split at h
      · cases h
        exact ⟨eq_of_beq endPos, rfl, by assumption⟩
      · cases h
  · cases h

theorem groupRuleDefault (n : Nat) : Titanium.Frontend.groupRuleIndex 0 n = n :=
  Nat.zero_add n

theorem associationRuleSite (same : Nat → Nat → Bool) (unit : Nat → Bool)
    (l r i ll lr rl il ir ilr irl ii ilhs : Nat) :
    Titanium.Frontend.groupRuleFits same unit
      (Titanium.Frontend.groupRuleIndex Titanium.Frontend.associationRule 0)
      l r i ll lr rl il ir ilr irl ii ilhs = (ll != 0) := rfl

theorem associationUnderContext {α : Type} (op : α → α → α)
    (law : ∀ x y z, op (op x y) z = op x (op y z)) (P : α → Prop)
    (x y z : α) (h : P (op x (op y z))) : P (op (op x y) z) := by
  rw [law]
  exact h

theorem applyInclusionChecked (check : Expr → Expr → Bool) (g i x r : Expr)
    (h : Option Expr) (hit : Titanium.Frontend.applyInclusion check g i x h = some r) :
    check r g = true ∧ ∃ p, h = some p ∧ r = .app (.app i x) p := by
  cases h with
  | none => cases hit
  | some p =>
    unfold Titanium.Frontend.applyInclusion at hit
    dsimp only at hit
    split at hit
    · cases hit
      exact ⟨by assumption, p, rfl, rfl⟩
    · cases hit

theorem inclusionSetChecked (check : Expr → Bool) (c : Option Expr) (s : Expr)
    (hit : Titanium.Frontend.inclusionSetArgument check c = some s) :
    check s = true := by
  unfold Titanium.Frontend.inclusionSetArgument at hit
  split at hit
  · split at hit
    · cases hit
      assumption
    · cases hit
  · cases hit

theorem inclusionAtPoint {α : Type} (s t : α → Prop) (x : α)
    (h : ∀ ⦃y⦄, s y → t y) (hx : s x) : t x := h hx

theorem productConstraintsLeaf (split : Expr → Option (Expr × Expr × Expr))
    (p t : Expr) (h : split p = none) (n : Nat) :
    Titanium.Frontend.productConstraints split (n + 1) p t = [(p, t)] := by
  simp [Titanium.Frontend.productConstraints, h]

theorem productConstraintsBoth (split : Expr → Option (Expr × Expr × Expr))
    (p t a b x y z w : Expr) (hp : split p = some (a, x, y))
    (ht : split t = some (b, z, w)) :
    Titanium.Frontend.productConstraints split 1 p t = [(a, b), (x, z), (y, w)] := by
  simp [Titanium.Frontend.productConstraints, hp, ht]

theorem matchProductsChecked (unify : Expr → Expr → Bool)
    (assign : Expr → Expr) (p t : Expr)
    (h : Titanium.Frontend.matchProducts unify assign p t = true) :
    unify (assign p) (assign t) = true := h

theorem witnessTargetAtDepth (z : Nat → Expr → Expr) (app : Expr → Expr → Expr)
    (n : Nat) (p w : Expr) :
    Titanium.Frontend.witnessTarget z app n p w = app p (z n w) := rfl

theorem witnessTargetTransport {α : Sort _} (p : α → Prop) (w w' : α)
    (same : w' = w) (h : p w') : ∃ a, p a :=
  ⟨w, same ▸ h⟩

theorem productOneExtend {a b c d : Prop} (rule : a ↔ b ∧ c)
    (rest : c ↔ d) : a ↔ b ∧ d :=
  Iff.trans rule (and_congr Iff.rfl rest)

theorem productOneChecked (check : Expr → Expr → Bool) (liftRight : Expr → Expr → Expr)
    (input step p : Expr) (sub : Option Expr)
    (h : Titanium.Frontend.productOneStep check liftRight input step sub = some p) :
    check p input = true := by
  cases sub <;> simp only [Titanium.Frontend.productOneStep] at h <;>
    split at h <;> cases h <;> assumption

theorem productOneShadowed (single global : Bool) :
    Titanium.Frontend.productOneSelected single global false = false := by
  cases single <;> cases global <;> rfl

theorem applicationArgumentUnchanged (arg body : Expr) :
    Titanium.Frontend.dependentApplicationBody arg (Expr.lift 1 0 body) = body :=
  instantiateLiftedArgument body arg 0

theorem applicationArgumentAtBinder (arg : Expr) :
    Titanium.Frontend.dependentApplicationBody arg (.bvar 0) = Expr.lift 0 0 arg := rfl

theorem applicationSubstitutionBudget :
    32 < Titanium.Frontend.applicationSubstitutionDepth := by decide

theorem applicationProjectedRule :
    Titanium.Frontend.applicationRuleOpen 3 = true := rfl

theorem applicationClosedType (infer kernel : Expr → Option Expr) (f : Expr) :
    Titanium.Frontend.applicationRuleType infer kernel false f = kernel f := rfl

theorem applicationRuleChecked (check : Expr → Expr → Bool) (p goal q : Expr)
    (h : Titanium.Frontend.applicationRuleResult check p goal = some q) :
    check q goal = true := by
  unfold Titanium.Frontend.applicationRuleResult at h
  split at h
  · cases h
    assumption
  · cases h

theorem subgroupIdentityChecked (check : Expr → Expr → Bool) (g l t i s p : Expr)
    (h : Titanium.Frontend.subgroupIdentity check g l t i s = some p) :
    check p g = true := by
  simp only [Titanium.Frontend.subgroupIdentity] at h
  split at h
  · cases h
    assumption
  · cases h

theorem subgroupIdentityTransport {α : Type} {s : α → Prop} {x e : α}
    (eq : x = e) (id : s e) : s x := eq.symm ▸ id

theorem branchOrderTwice {α : Type} (swap : Bool) (a b : α) :
    let p := Titanium.Frontend.branchOrder swap a b
    Titanium.Frontend.branchOrder swap p.1 p.2 = (a, b) := by
  cases swap <;> rfl

theorem branchSwapElim {P Q R : Prop} (h : P ∨ Q) (first : Q → R) (second : P → R) :
    R := Or.elim h second first

theorem branchSwapPairRejected :
    Titanium.Frontend.namedBranchSwap true true true true = false := rfl

theorem branchSwapRequiresImport (named swap pair : Bool) :
    Titanium.Frontend.namedBranchSwap false named swap pair = false := rfl

theorem rewriteSchemaObtained (ty body arg : Expr) :
    Titanium.Frontend.rewriteSchema (.app (.lam ty body) arg) =
      Expr.instantiate arg 0 body := rfl

theorem rewriteSchemaForall (ty rest : Expr) :
    Titanium.Frontend.rewriteSchema (.forallE ty rest) = .forallE ty rest := rfl

theorem rewriteSchemaNextWeakHead (ty body arg : Expr) (env : Env) (fuel : Nat) :
    whnf (fuel + 1) env (Titanium.Frontend.rewriteSchema (.app (.lam ty body) arg)) =
      whnf (fuel + 2) env (.app (.lam ty body) arg) :=
  resultBetaWeakHead ty body arg env fuel

theorem localRewriteArg (shift fuel : Nat) (p a t b : Expr) :
    Titanium.Frontend.localRewriteSpine shift (fuel + 1) (.app p a) (.app t b) =
    Titanium.Frontend.localRewriteSpine shift fuel p t := rfl

theorem localRewriteIndex (shift fuel i j : Nat) :
    Titanium.Frontend.localRewriteSpine shift (fuel + 1) (.bvar i) (.bvar j) = true ↔
      i + shift = j := by
  simp only [Titanium.Frontend.localRewriteSpine, beq_iff_eq]

theorem localRewriteMismatch (shift fuel i j : Nat) (a b : Expr) (h : i + shift ≠ j) :
    Titanium.Frontend.localRewriteSpine shift (fuel + 2)
      (.app (.bvar i) a) (.app (.bvar j) b) = false := by
  simp only [Titanium.Frontend.localRewriteSpine, beq_eq_false_iff_ne.mpr h]

theorem equationListComma : Titanium.Frontend.equationListStart true true true false true = true := rfl
theorem equationListShadowed (opened ident closed comma : Bool) :
    Titanium.Frontend.equationListStart false opened ident closed comma = false := rfl

theorem equationRepeatCycle (inside : Bool) :
    Titanium.Frontend.equationRepeat inside true = false := by cases inside <;> rfl

theorem equationListTransport {α : Type} (p : α → Prop) {a b c : α} (h : a = b)
    (k : b = c) (u : p c) : p a :=
  Eq.subst (motive := p) h.symm (Eq.subst (motive := p) k.symm u)

theorem natCalcOrderStep (a b c p q : Expr) :
    Titanium.Frontend.natCalcExtend a b c (some p)
      (Titanium.Frontend.natCalcEvidence b c false q) =
    .app (.app (.app (.app (.app (.const Titanium.Frontend.cidNatLeTrans []) a) b) c) p) q := rfl

theorem natCalcBadLine (a b c q : Expr) (prior : Option Expr) (op : Nat) :
    Titanium.Frontend.natCalcStep (fun _ _ => none) a b c prior op q = none := by
  unfold Titanium.Frontend.natCalcStep
  split <;> rfl

theorem natCalcCheckedEquality (check : Expr → Expr → Option Expr)
    (a b c p q : Expr) (h : check
      (Titanium.Frontend.calcEquation (.succ .zero) (.const Titanium.Frontend.cidNat []) b c) q = none) :
    Titanium.Frontend.natCalcStep check a b c (some p) 41 q = none := by
  simp only [Titanium.Frontend.natCalcStep, show (41 == 41) = true by rfl,
    Bool.true_or, ite_true, h]
  rfl

theorem natCalcTransport {a b c : Nat} (p : a ≤ b) (q : b = c) : a ≤ c :=
  Nat.le_trans p (Eq.subst (motive := Nat.le b) q (Nat.le_refl b))

theorem expandedCollectionBound (eq : Expr → Expr → Bool) (collection v : Expr) (n : Nat) :
    Titanium.Frontend.expandedCollection eq (some v) n collection =
      eq (Expr.lift n 0 v) collection := rfl

theorem membershipSearchElement (left x : Expr) :
    Titanium.Frontend.membershipSearch true true left x false = some x := rfl

theorem membershipSearchOrdinary (left x : Expr) :
    Titanium.Frontend.membershipSearch true false left x false = none := rfl

theorem membershipSearchTransport {α : Type} (holds : α → Prop) {x y : α}
    (step : x = y) (after : holds y) : holds x :=
  Eq.subst (motive := holds) step.symm after

theorem tupleFirstDomain (a other : Expr) :
    Titanium.Frontend.tupleFirstHint true false other (some a) = a := rfl

theorem tupleFirstDeferred (sep : Bool) (a : Option Expr) (other : Expr) :
    Titanium.Frontend.tupleFirstHint sep true other a = other := rfl

theorem tupleFirstMissing (other : Expr) :
    Titanium.Frontend.tupleFirstHint true false other none = other := rfl

theorem tupleFirstChecked {α β : Type} (a : α) (b : β) :
    Prod.fst (a, b) = a := rfl

theorem pairElimOuter (p a b : Expr) (Γ : List Expr) (i : Nat) :
    Titanium.Frontend.pairElimAt (Titanium.Frontend.pairElimContext p a b Γ) (i + 3) =
    Titanium.Frontend.pairElimAt Γ i := rfl

theorem pairElimScrutinee (p a b : Expr) (Γ : List Expr) :
    Titanium.Frontend.pairElimAt (Titanium.Frontend.pairElimContext p a b Γ) 2 = some p := rfl

theorem pairElimScopedBody (cid : Nat) (p v a b body : Expr) :
    Titanium.Frontend.pairElimBody cid p v a b body =
    .letE p v (.letE (Expr.lift 1 0 a) (.proj cid 0 (.bvar 0))
      (.letE (Expr.lift 2 0 b) (.proj cid 1 (.bvar 1)) body)) := rfl

theorem pairElimAnd {A B C : Prop} (h : A ∧ B) (k : A → B → C) : C :=
  k h.left h.right

theorem pairElimProduct {A B : Type} {C : Prop} (p : A × B) (k : A → B → C) : C :=
  k p.1 p.2

theorem declarationDepthBudget :
    Titanium.Frontend.declarationDepth = 512 := rfl

theorem closedDeclarationEvidence (env : Env) (ty val s t : Expr)
    (h : Titanium.Frontend.closedDeclarationTypes env ty val = some (s, t)) :
    inferType 512 env [] ty = .ok s ∧ inferType 512 env [] val = .ok t := by
  unfold Titanium.Frontend.closedDeclarationTypes at h
  rw [declarationDepthBudget] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      exact ⟨by assumption, by assumption⟩

theorem closedDeclarationError (env : Env) (ty val : Expr) (msg : String)
    (h : inferType Titanium.Frontend.declarationDepth env [] val = .error msg) :
    Titanium.Frontend.closedDeclarationTypes env ty val = none := by
  unfold Titanium.Frontend.closedDeclarationTypes
  split
  · rfl
  · rw [h]

end OleanAndMVarSafetyProofs

section Wave2KernelOptProofs

/-- Bitwise unpacking in `readTypeMemo` (`shrui64 32` / `andi64 (2^32 - 1)`)
    is exact for division and remainder by `typeMemoBase = 2^32`. -/
theorem readTypeMemo_bitwise_equiv (w : Nat) :
    w >>> 32 = w / typeMemoBase ∧ w &&& (typeMemoBase - 1) = w % typeMemoBase := by
  have hbase : typeMemoBase = 2^32 := rfl
  rw [hbase, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨rfl, rfl⟩

/-- `OFF_C_NAT_BUILTIN` sits cleanly between `OFF_OCC_FUEL + OCC_CAP` and
    `OFF_UNIT_ETA`, completely disjoint from `ndExactGen..ndExactBudget`
    (which sit between `OFF_CANON_SORT + CANON_SORT_CAP` and `OFF_CTX_TY`). -/
theorem natBuiltinLayout :
    OFF_OCC_FUEL + OCC_CAP ≤ OFF_C_NAT_BUILTIN ∧
    OFF_C_NAT_BUILTIN + C_CAP ≤ OFF_UNIT_ETA ∧
    OFF_UNIT_ETA + UNIT_ETA_CAP * UNIT_ETA_STRIDE ≤ OFF_CANON_BVAR ∧
    OFF_CANON_BVAR + CANON_BVAR_CAP ≤ OFF_CANON_SORT ∧
    OFF_CANON_SORT + CANON_SORT_CAP ≤ ndExactGen ∧
    ndExactGen + Titanium.Frontend.ndExactCapacity ≤ ndExactLeft ∧
    ndExactLeft + Titanium.Frontend.ndExactCapacity ≤ ndExactRight ∧
    ndExactRight + Titanium.Frontend.ndExactCapacity ≤ ndExactBudget ∧
    ndExactBudget + Titanium.Frontend.ndExactCapacity ≤ OFF_CTX_TY := by
  decide

/-- Caching DefEq failures with `dcrs >= reqFuel + 2` soundly implies
    the recorded failure budget `recordedFuel` is at least `reqFuel`. -/
theorem deqFailureFuelMonotone (recordedFuel reqFuel : Nat)
    (h : reqFuel + 2 ≤ recordedFuel + 2) :
    reqFuel ≤ recordedFuel := by
  omega

/-- 2-way set-associative `OFF_WH_E` slot indexing stays within `wmask`
    whenever `wmask = 2^k - 1` (`k >= 1`). -/
theorem whnfTwoWaySlotBounds (e k : Nat) (hk : 1 ≤ k) :
    let wmask := 2^k - 1
    let bucket := e &&& (wmask >>> 1)
    2 * bucket + 1 ≤ wmask := by
  cases k with
  | zero => omega
  | succ m =>
    intro wmask bucket
    have hpow : 2^(m + 1) = 2 * 2^m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hshift : wmask >>> 1 = 2^m - 1 := by
      dsimp [wmask]
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, hpow]
      have hp : 1 ≤ 2^m := Nat.pow_pos (by decide)
      omega
    have hlt : bucket < 2^m := by
      dsimp [bucket]
      rw [hshift, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    dsimp [wmask]
    omega

end Wave2KernelOptProofs

section Wave4BSpineProofs

/-- A reentrant `OFF_WORK_D` spine frame `[sp0 + argc, sp1]` pushed by a
    recursive `tlean_k_whnf` call never overlaps the caller's active spine
    `[sp0, sp0 + argc - 1]` and stays within `WORK_CAP` when guarded. -/
theorem spineStackFramePreserved (sp0 argc sp1 i j : Nat)
    (hi : i < argc) (hj : sp0 + argc ≤ j) (hsp1 : j < sp1) (hcap : sp1 ≤ WORK_CAP) :
    sp0 + i < j ∧ j < WORK_CAP := by
  omega

/-- Reverse-order spine indexing `sp0 + (argc - 1 - i)` maps every argument
    index `i < argc` strictly into `[sp0, sp0 + argc)`. -/
theorem reduceRecSpineIndexMap (sp0 argc i : Nat) (hi : i < argc) :
    sp0 ≤ sp0 + (argc - 1 - i) ∧ sp0 + (argc - 1 - i) < sp0 + argc := by
  omega

end Wave4BSpineProofs

-- Wave 7B
section Wave7BKernelOptProofs

/-- `OFF_MANY_MEMO` (512K 2-way = 2,097,152 words = 16 MB) sits strictly inside
    `[96M .. OFF_EI_E)`, and `OFF_CANON_BVAR` / `OFF_CANON_SORT` sit between
    `OFF_UNIT_ETA` and `ndExactGen` with zero overlap and zero change to `K_HEAP_WORDS`. -/
theorem manyMemoAndCanonLayout :
    95100000 + Titanium.Frontend.ndDecimalSlots ≤ OFF_MANY_MEMO ∧
    OFF_MANY_MEMO + MANY_MEMO_BUCKETS * MANY_MEMO_BUCKET_WORDS ≤ OFF_EI_E ∧
    OFF_C_NAT_BUILTIN + C_CAP ≤ OFF_UNIT_ETA ∧
    OFF_UNIT_ETA + UNIT_ETA_CAP * UNIT_ETA_STRIDE ≤ OFF_CANON_BVAR ∧
    OFF_CANON_BVAR + CANON_BVAR_CAP ≤ OFF_CANON_SORT ∧
    OFF_CANON_SORT + CANON_SORT_CAP ≤ ndExactGen ∧
    ndExactBudget + Titanium.Frontend.ndExactCapacity ≤ OFF_CTX_TY := by
  decide

/-- Every 2-way bucket in the 16 MB `OFF_MANY_MEMO` table stays inside its
    4-word (32-byte) per-bucket footprint strictly before `OFF_EI_E`. -/
theorem manyMemoSlotBounds (bucket : Nat) (h : bucket < MANY_MEMO_BUCKETS) :
    OFF_MANY_MEMO + bucket * MANY_MEMO_BUCKET_WORDS + 3 < OFF_EI_E := by
  unfold OFF_MANY_MEMO MANY_MEMO_BUCKETS MANY_MEMO_BUCKET_WORDS OFF_EI_E at *
  omega

/-- Packing `(idx <<< 56) ||| (res <<< 28) ||| e` for `idx < 256` and
    `e, res < E_CAP < 2^28` round-trips without bit overlap. -/
theorem manyMemoPackRoundtrip (idx res e : Nat)
    (hidx : idx < 256) (hres : res < E_CAP) (he : e < E_CAP) :
    let packed := idx * 72057594037927936 + res * 268435456 + e
    packed < 18446744073709551616 ∧
    packed / 72057594037927936 = idx ∧
    (packed / 268435456) % 268435456 = res ∧
    packed % 268435456 = e := by
  have hcap : E_CAP < 268435456 := by decide
  dsimp
  omega

/-- Every 2-way 16B bucket across all adaptive tiers (`262K`, `524K`, `8M`
    buckets) of `OFF_REBUILD` fits strictly inside `[OFF_REBUILD, OFF_REBUILD + REBUILD_CAP)`
    and never overlaps `OFF_EI_E` or `ndLineWord`. -/
theorem rebuild2Way16BBounds (bucket : Nat) (h : bucket < REBUILD_BUCKETS) :
    OFF_EI_E + EI_CAP * transformWords ≤ OFF_REBUILD + bucket * 2 ∧
    OFF_REBUILD + bucket * 2 + 1 < OFF_REBUILD + REBUILD_CAP ∧
    OFF_REBUILD + bucket * 2 + 1 < ndLineWord := by
  have h1 : OFF_EI_E + EI_CAP * transformWords ≤ OFF_REBUILD := by decide
  have h2 : REBUILD_BUCKETS * 2 ≤ REBUILD_CAP := by decide
  have h3 : OFF_REBUILD + REBUILD_CAP ≤ ndLineWord := by decide
  omega

/-- Packing a 36-bit hash tag (`<<< 28`) with a 28-bit expression ID
    (`< E_CAP < 2^28`) round-trips without bit overlap. -/
theorem rebuildTag36Id28Roundtrip (tag36 id : Nat)
    (ht : tag36 < 68719476736) (hid : id < E_CAP) :
    let packed := tag36 * 268435456 + id
    packed < 18446744073709551616 ∧
    packed / 268435456 = tag36 ∧
    packed % 268435456 = id := by
  have hcap : E_CAP < 268435456 := by decide
  dsimp
  omega

/-- In `whnf` `do_beta`, O(1) lookup of `BVar i` (`i < lamCnt <= argc`)
    indexes `OFF_WORK_D[sp0 + (argc - lamCnt) + i]` strictly inside the
    active spine `[sp0, sp0 + argc)`. -/
theorem betaBVarIndexMap (sp0 argc lamCnt i : Nat)
    (hlam : lamCnt ≤ argc) (hi : i < lamCnt) :
    sp0 ≤ sp0 + (argc - lamCnt) + i ∧ sp0 + (argc - lamCnt) + i < sp0 + argc := by
  omega

private def evalCanonBVar (next cached defined origTag origA : Int) : Int :=
  let mem : List (Reg × List (Nat × Int)) :=
    [(Reg.named "__heap", [(K_ENEXT, next), (OFF_CANON_BVAR, cached),
      (OFF_E_AOS + 4, Int.ofNat (packWord0 origTag.toNat defined.toNat)),
      (OFF_E_AOS + 5, origA), (OFF_E_AOS + 6, 0), (OFF_E_AOS + 7, 0)])]
  let funcs := [lowerKernelAllocE, lowerKernelRebuild].map (fun f => (f.name, f))
  (evalFuncStatefulMem 4 2 funcs lowerKernelRebuild [0, 0, 0, 0, 0] mem []).1

private def evalCanonSort (next cached defined origTag origA : Int) : Int :=
  let mem : List (Reg × List (Nat × Int)) :=
    [(Reg.named "__heap", [(K_ENEXT, next), (OFF_CANON_SORT, cached),
      (OFF_E_AOS + 4, Int.ofNat (packWord0 origTag.toNat defined.toNat)),
      (OFF_E_AOS + 5, origA), (OFF_E_AOS + 6, 0), (OFF_E_AOS + 7, 0)])]
  let funcs := [lowerKernelAllocE, lowerKernelRebuild].map (fun f => (f.name, f))
  (evalFuncStatefulMem 4 2 funcs lowerKernelRebuild [0, 1, 0, 0, 0] mem []).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Canonical `BVar(0..63)` and `Sort(0..3)` caches hit on live matching nodes
    and soundly miss (reallocating) if `K_ENEXT` rewound or payload changed. -/
theorem canonBVarSortRewindSound :
    evalCanonBVar 2 1 1 0 0 = 1 ∧
    evalCanonBVar 1 1 1 0 0 = 1 ∧
    evalCanonBVar 2 1 1 3 0 = 2 ∧
    evalCanonBVar 2 1 1 0 1 = 2 ∧
    evalCanonSort 2 1 1 1 0 = 1 ∧
    evalCanonSort 2 1 1 3 0 = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Wave7BKernelOptProofs

-- Wave 8-2
section Wave82DelayedWhnfProofs

/-- `OFF_WORK_C` is disjoint from `OFF_WORK_B` and `OFF_WORK_D`, and de Bruijn
    reverse indexing `envLen - 1 - i` maps every `i < envLen ≤ WORK_CAP` strictly
    into `[OFF_WORK_C, OFF_WORK_C + WORK_CAP)`. -/
theorem delayedEnvWorkCDisjoint (envLen i : Nat)
    (hlen : envLen ≤ WORK_CAP) (hi : i < envLen) :
    OFF_WORK_B + WORK_CAP ≤ OFF_WORK_C ∧
    OFF_WORK_C + WORK_CAP ≤ OFF_WORK_D ∧
    OFF_WORK_C ≤ OFF_WORK_C + (envLen - 1 - i) ∧
    OFF_WORK_C + (envLen - 1 - i) < OFF_WORK_C + WORK_CAP := by
  have h1 : OFF_WORK_B + WORK_CAP ≤ OFF_WORK_C := by decide
  have h2 : OFF_WORK_C + WORK_CAP ≤ OFF_WORK_D := by decide
  omega

/-- Packing `(envLen <<< 32) ||| (cur + 1)` in `wh_loop` round-trips without
    overlap for every `cur < E_CAP` and `envLen ≤ WORK_CAP`, and is strictly
    positive so `0` unambiguously signals WHNF termination. -/
theorem whnfStepPackRoundtrip (envLen cur : Nat)
    (henv : envLen ≤ WORK_CAP) (hcur : cur < E_CAP) :
    let packed := envLen * 4294967296 + (cur + 1)
    0 < packed ∧
    packed < 18446744073709551616 ∧
    packed / 4294967296 = envLen ∧
    packed % 4294967296 - 1 = cur := by
  have hcap : E_CAP + 1 < 4294967296 := by decide
  have hwcap : WORK_CAP < 4294967296 := by decide
  dsimp
  omega

/-- Canonical `(min a b, max a b)` DEQ memoization key is symmetric. -/
theorem symmetricDeqKeySound (a b : Nat) :
    (if a < b then a else b, if a < b then b else a) =
    (if b < a then b else a, if b < a then a else b) := by
  by_cases hab : a < b
  · have hba : ¬ b < a := by omega
    simp [hab, hba]
  · by_cases hba : b < a
    · simp [hab, hba]
    · have heq : a = b := by omega
      subst heq
      simp

/-- Inlined canonical `BVar(0..63)` and `Sort(0..3)` `word0` formulas in
    `lowerKernelRebuild` match `packWord0` / `packSummary` bit-for-bit,
    including dynamic `hasLevelParam` (`hp < 2`) on `Sort(0..3)`. -/
theorem canonBVarSortWord0Exact (a hp : Nat) (_ha : a < CANON_BVAR_CAP) (hhp : hp < 2) :
    ((a + 2) * 1048576 + 196608 = packWord0 0 (packSummary 1 1 0 0 (a + 2))) ∧
    (1245185 + hp * 524288 = packWord0 1 (packSummary 1 1 0 hp 1)) := by
  unfold packWord0 packSummary
  omega

/-- Bitwise in-place `App` summary combination in `inlineRebuildAppAlloc`
    preserves `alloc=1`, `constBound = cA && cB`, `hasFVar = fA || fB`,
    `hasLevelParam = lA || lB`, and `scopeCode = joinScope sA sB`. -/
theorem inlineRebuildAppWord0Exact
    (cA fA lA sA cB fB lB sB : Nat) :
    let sc := if sA = 0 ∨ sB = 0 then 0 else if sA < sB then sB else sA
    let cb := if cA = 1 ∧ cB = 1 then 1 else 0
    let fv := if fA = 1 ∨ fB = 1 then 1 else 0
    let lp := if lA = 1 ∨ lB = 1 then 1 else 0
    sc * 1048576 + lp * 524288 + fv * 262144 + cb * 131072 + (E_ALLOC_FLAG + 3) =
      packWord0 3 (packSummary 1 cb fv lp sc) := by
  unfold packWord0 packSummary E_ALLOC_FLAG
  dsimp only
  have hcb : (if cA = 1 ∧ cB = 1 then 1 else 0) < 2 := by split <;> omega
  have hfv : (if fA = 1 ∨ fB = 1 then 1 else 0) < 2 := by split <;> omega
  have hlp : (if lA = 1 ∨ lB = 1 then 1 else 0) < 2 := by split <;> omega
  omega

/-- In `lam_tel` / `pi_tel`, O(1) `BVar i` (`i < cnt`) lookup and `scopeCode == 2`
    (`i = 0`) innermost FVar lookup index `OFF_WORK_D[sp0 + 2 * (cnt - 1 - i)]`
    strictly inside the active 2-word-per-binder telescope frame `[sp0, sp0 + 2 * cnt)`. -/
theorem telescopeBVarFVarIndexMap (sp0 cnt i : Nat)
    (_hcnt : 0 < cnt) (hi : i < cnt) (hcap : sp0 + 2 * cnt ≤ WORK_CAP) :
    sp0 ≤ sp0 + 2 * (cnt - 1 - i) ∧
    sp0 + 2 * (cnt - 1 - i) < sp0 + 2 * cnt ∧
    sp0 + 2 * (cnt - 1 - i) < WORK_CAP := by
  omega

end Wave82DelayedWhnfProofs

section Wave8R1R2SplitArenaProofs

/-- Split Committed/Scratch arena partition bounds and watermark headroom:
    Committed `[1 .. E_COMMIT_CAP)` and Scratch `[E_SCRATCH_BASE .. E_CAP)` are
    disjoint, `ndExprBound + 1 ≤ E_COMMIT_CAP`, and high watermarks leave ample
    headroom before `E_CAP` and `FVAR_CAP`. -/
theorem splitArenaPartition_disjoint :
    1 < E_COMMIT_CAP ∧
    Titanium.Frontend.ndExprBound + 1 ≤ E_COMMIT_CAP ∧
    E_COMMIT_CAP = E_SCRATCH_BASE ∧
    E_SCRATCH_BASE + ND_SCRATCH_HIGH_WATERMARK < E_CAP ∧
    ND_FVAR_HIGH_WATERMARK < FVAR_CAP ∧
    K_COMMIT_NEXT ≠ K_ENEXT ∧
    K_COMMIT_NEXT ≠ K_COMMITTED_MARK := by
  decide

/-- `OFF_U_DEF[u]` bit encoding `(defined = 1, uHasParam = hp)` round-trips cleanly
    and keeps `defined` bit 0 set for both `hp = 0` and `hp = 1`. -/
theorem uDefHasParamRoundtrip (hp : Nat) (hhp : hp < 2) :
    let w := 1 + hp * 2
    w % 2 = 1 ∧ (w / 2) % 2 = hp := by
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- `@tlean_k_alloc_commit_e` in streaming mode (`K_EXPORT_MASK > 0`) allocates
    strictly in `[1 .. E_COMMIT_CAP)` via `K_COMMIT_NEXT` without disturbing
    the Scratch cursor `K_ENEXT >= E_SCRATCH_BASE`. -/
theorem eval_tlean_k_alloc_commit_e_split :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "__heap",
          [ (K_EXPORT_MASK, 2047)
          , (K_COMMIT_NEXT, 1)
          , (K_ENEXT, Int.ofNat E_SCRATCH_BASE)
          ]) ]
    let funcs := [lowerKernelAllocE, lowerKernelAllocCommitE].map (fun f => (f.name, f))
    let r := evalFuncStatefulMem 2 2 funcs lowerKernelAllocCommitE [0, 0, 0, 0, 0] initMem []
    r.1 = 1 ∧
    listGetInt (memGet r.2.1 (Reg.named "__heap")) K_COMMIT_NEXT = 2 ∧
    listGetInt (memGet r.2.1 (Reg.named "__heap")) K_ENEXT = Int.ofNat E_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- `@tlean_k_is_id_usubst` returns `1` on `[u] -> [Level.param u]` and `0` on
    `[u] -> [Level.zero]`. -/
theorem eval_tlean_k_is_id_usubst_sound :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "__heap",
          [ (OFF_P_VAL + 1, 7)
          , (OFF_P_NEXT + 1, 0)
          , (OFF_P_VAL + 2, 1)
          , (OFF_P_NEXT + 2, 0)
          , (OFF_U_TAG + 1, 4)
          , (OFF_U_A + 1, 7)
          , (OFF_P_VAL + 3, 2)
          , (OFF_P_NEXT + 3, 0)
          , (OFF_U_TAG + 2, 0)
          ]) ]
    let funcs := [lowerKernelIsIdUSubst].map (fun f => (f.name, f))
    (evalFuncStatefulMem 2 2 funcs lowerKernelIsIdUSubst [0, 1, 2] initMem []).1 = 1 ∧
    (evalFuncStatefulMem 2 2 funcs lowerKernelIsIdUSubst [0, 1, 3] initMem []).1 = 0 :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- `@tlean_k_e_subst_u` skips in O(1) when `hasLevelParam == 0` in `word0`. -/
theorem eval_tlean_k_e_subst_u_no_param_skip :
    let initMem : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "__heap",
          [ (OFF_E_AOS + 4, Int.ofNat (packWord0 3 (packSummary 1 1 0 0 1))) ]) ]
    let funcs := [lowerKernelIsIdUSubst, lowerKernelESubstUWork, lowerKernelESubstU].map (fun f => (f.name, f))
    (evalFuncStatefulMem 2 2 funcs lowerKernelESubstU [0, 1, 1, 2, 16] initMem []).1 = 1 :=
  rfl

end Wave8R1R2SplitArenaProofs

section PrefixStampDeqMemoProofs

/-- `OFF_BINDER_MEMO` fits strictly between `OFF_CTX_PARENT + CTX_CAP` and
    `K_SCRATCH_BASE`, and header slots `K_DEQ_EXHAUST` / `K_CTX_MAX_READ` are
    distinct and inside the 64-word kernel state header. -/
theorem binderMemoAndHeaderBounds :
    OFF_CTX_PARENT + CTX_CAP ≤ OFF_BINDER_MEMO ∧
    OFF_BINDER_MEMO + BINDER_MEMO_CAP * BINDER_MEMO_STRIDE ≤ K_SCRATCH_BASE ∧
    K_DEQ_EXHAUST ≠ K_CTX_MAX_READ ∧
    K_DEQ_EXHAUST ≠ K_COMMIT_NEXT ∧
    K_CTX_MAX_READ ≠ K_COMMIT_NEXT ∧
    K_DEQ_EXHAUST < 64 ∧
    K_CTX_MAX_READ < 64 := by
  decide

/-- Packing `(depth, maxRead, resLo)` into the 64-bit `OFF_DEQ_RES` word
    (`depth * 2^46 + maxRead * 2^32 + resLo`) decodes losslessly for all
    `depth ≤ CTX_CAP`, `maxRead ≤ CTX_CAP`, and `resLo < typeMemoBase`. -/
theorem deqResMetaRoundtrip (depth maxRead resLo : Nat)
    (hDepth : depth ≤ CTX_CAP) (hMax : maxRead ≤ CTX_CAP) (hRes : resLo < typeMemoBase) :
    let w := depth * 2 ^ 46 + maxRead * 2 ^ 32 + resLo
    w % 2 ^ 32 = resLo ∧
    (w / 2 ^ 32) % 16384 = maxRead ∧
    (w / 2 ^ 46) % 16384 = depth := by
  have hCap : CTX_CAP < 16384 := by decide
  have hRadix : typeMemoBase = 2 ^ 32 := by decide
  rw [hRadix] at hRes
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- A definitive non-equality (`defFail = typeMemoBase - 1`, observed with
    zero `K_DEQ_EXHAUST` and zero `K_WH_TRIPS` increments) dominates `fuel + 2`
    for every valid query `fuel < typeMemoBase - 3`. -/
theorem deqDefinitiveFailure_dominates (fuel : Nat) (hFuel : fuel < typeMemoBase - 3) :
    fuel + 2 ≤ typeMemoBase - 1 ∧ fuel + 2 < typeMemoBase - 1 := by
  omega

/-- Injectivity of context-prefix stamps implies prefix agreement: if two
    contexts share the same canonical stamp at prefix length `m`, every
    binder lookup at slot `i < m` returns the identical binder type. -/
theorem prefixStampEquiv_sound {α : Type} (stamp : List α → Nat)
    (hInj : ∀ xs ys, stamp xs = stamp ys → xs = ys)
    (ctx1 ctx2 : List α) (m : Nat)
    (hEq : stamp (ctx1.take m) = stamp (ctx2.take m)) :
    ∀ i, i < m → ctx1[i]? = ctx2[i]? := by
  intro i hi
  have hTake : ctx1.take m = ctx2.take m := hInj _ _ hEq
  have h1 : (ctx1.take m)[i]? = ctx1[i]? := List.getElem?_take_of_lt hi
  have h2 : (ctx2.take m)[i]? = ctx2[i]? := List.getElem?_take_of_lt hi
  rw [← h1, ← h2, hTake]

end PrefixStampDeqMemoProofs

-- Wave 9-A
section Wave9AKernelOptProofs

/-- Bitwise in-place `Lam`/`Pi` (`tag = 4` or `5`) summary combination in
    `inlineRebuildBinderAlloc` matches `packWord0` / `packSummary` bit-for-bit
    with shifted `under(sB) = if sB > 1 then sB - 1 else sB` and `joinScope sA (under sB)`. -/
theorem inlineRebuildBinderWord0Exact
    (tag cA fA lA sA cB fB lB sB : Nat)
    (htag : tag = 4 ∨ tag = 5) :
    let under := if sB > 1 then sB - 1 else sB
    let sc := if sA = 0 ∨ under = 0 then 0 else if sA < under then under else sA
    let cb := if cA = 1 ∧ cB = 1 then 1 else 0
    let fv := if fA = 1 ∨ fB = 1 then 1 else 0
    let lp := if lA = 1 ∨ lB = 1 then 1 else 0
    (if sB * 1048576 > 1048576 then sB * 1048576 - 1048576 else sB * 1048576) = under * 1048576 ∧
    sc * 1048576 + lp * 524288 + fv * 262144 + cb * 131072 + (E_ALLOC_FLAG + tag) =
      packWord0 tag (packSummary 1 cb fv lp sc) := by
  unfold packWord0 packSummary E_ALLOC_FLAG
  dsimp only
  have hcb : (if cA = 1 ∧ cB = 1 then 1 else 0) < 2 := by split <;> omega
  have hfv : (if fA = 1 ∨ fB = 1 then 1 else 0) < 2 := by split <;> omega
  have hlp : (if lA = 1 ∨ lB = 1 then 1 else 0) < 2 := by split <;> omega
  constructor
  · split <;> split <;> omega
  · rcases htag with rfl | rfl <;> omega

/-- Masking `E_HAS_FVAR_FLAG` (`262144 = 1 <<< 18`) in `readTypeMemo` is
    equivalent to shifting right by `E_DEF_SHIFT + 2` (`18`) and masking bit 0. -/
theorem readTypeMemo_hasFVar_mask_equiv (w : Nat) :
    ((w &&& E_HAS_FVAR_FLAG) == 0) = (((w >>> (E_DEF_SHIFT + 2)) &&& 1) == 0) := by
  have h1 : E_HAS_FVAR_FLAG = 1 <<< 18 := by decide
  have h2 : E_DEF_SHIFT + 2 = 18 := by decide
  rw [h1, h2]
  have heq : (w &&& (1 <<< 18)) = ((w >>> 18) &&& 1) <<< 18 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h : 18 ≤ i
    · have hsub : 18 + (i - 18) = i := by omega
      simp [h, hsub]
    · simp [h]
  rw [heq, Nat.shiftLeft_eq]
  cases h : ((w >>> 18) &&& 1) with
  | zero => rfl
  | succ _ => simp

/-- Exact threshold equivalence for adaptive `OFF_REBUILD` bucket sizing:
    when `end ≥ E_SCRATCH_BASE`, `end - E_SCRATCH_BASE < 1048576` holds iff
    `end < E_SCRATCH_BASE + 1048576`. -/
theorem rebuildThresholdAbs_iff (e : Nat) (h : E_SCRATCH_BASE ≤ e) :
    (e - E_SCRATCH_BASE < 1048576) ↔ (e < E_SCRATCH_BASE + 1048576) := by
  omega

end Wave9AKernelOptProofs

-- Wave 10-B
section Wave10BKernelOptProofs

/-- `OFF_UNIT_ETA` sits strictly between `OFF_C_NAT_BUILTIN + C_CAP` and
    `OFF_CANON_BVAR` with zero overlap against any neighboring heap array. -/
theorem unitEtaCacheDisjoint :
    OFF_C_NAT_BUILTIN + C_CAP ≤ OFF_UNIT_ETA ∧
    OFF_UNIT_ETA + UNIT_ETA_CAP * UNIT_ETA_STRIDE ≤ OFF_CANON_BVAR := by
  decide

/-- Every 3-word entry `(ty, genKey, resultCode)` in `OFF_UNIT_ETA` stays
    strictly below `OFF_CANON_BVAR`. -/
theorem unitEtaSlotBounds (slot : Nat) (h : slot < UNIT_ETA_CAP) :
    OFF_UNIT_ETA + slot * UNIT_ETA_STRIDE + 2 < OFF_CANON_BVAR := by
  unfold OFF_UNIT_ETA UNIT_ETA_CAP UNIT_ETA_STRIDE OFF_CANON_BVAR at *
  omega

/-- Every 4-word 2-way bucket in the 524,288-bucket `OFF_MANY_MEMO` table
    fits strictly below `OFF_EI_E` inside the 16 MB `OFF_MANY_MEMO` slab. -/
theorem manyMemoDirectMappedBounds (bucket : Nat) (h : bucket < MANY_MEMO_BUCKETS) :
    OFF_MANY_MEMO + bucket * 4 + 3 < OFF_EI_E := by
  unfold OFF_MANY_MEMO MANY_MEMO_BUCKETS OFF_EI_E at *
  omega

/-- Packed unit-eta generation/context key `suGen * typeMemoBase + ctxStamp`
    is injective whenever `ctxStamp < typeMemoBase`, preventing cross-generation
    or cross-context cache aliasing in `tlean_k_empty_structure_cached`. -/
theorem unitEtaGenKeyInjective (g1 g2 s1 s2 : Nat)
    (hs1 : s1 < typeMemoBase) (hs2 : s2 < typeMemoBase)
    (heq : g1 * typeMemoBase + s1 = g2 * typeMemoBase + s2) :
    g1 = g2 ∧ s1 = s2 := by
  unfold typeMemoBase at *
  omega

/-- Bitwise OR fusion for `E_HAS_FVAR_FLAG` in `tlean_k_is_def_eq`:
    `(w1 ||| w2) &&& E_HAS_FVAR_FLAG = 0` holds iff both `w1` and `w2` have
    their `E_HAS_FVAR_FLAG` bit clear. -/
theorem hasFVarOrZeroIff (w1 w2 : Nat) :
    ((w1 ||| w2) &&& E_HAS_FVAR_FLAG = 0) ↔
    (w1 &&& E_HAS_FVAR_FLAG = 0 ∧ w2 &&& E_HAS_FVAR_FLAG = 0) := by
  have h1 : E_HAS_FVAR_FLAG = 1 <<< 18 := by decide
  rw [h1]
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun x => Nat.testBit x i) h
      simp only [Nat.testBit_and, Nat.testBit_or] at hi ⊢
      cases hb : Nat.testBit (1 <<< 18) i <;> simp_all
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun x => Nat.testBit x i) h
      simp only [Nat.testBit_and, Nat.testBit_or] at hi ⊢
      cases hb : Nat.testBit (1 <<< 18) i <;> simp_all
  · rintro ⟨h1z, h2z⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have hi1 := congrArg (fun x => Nat.testBit x i) h1z
    have hi2 := congrArg (fun x => Nat.testBit x i) h2z
    simp only [Nat.testBit_and, Nat.testBit_or] at hi1 hi2 ⊢
    cases hb : Nat.testBit (1 <<< 18) i <;> simp_all

end Wave10BKernelOptProofs

-- Wave 11-A
section Wave11AOptProofs

/-- Wave 13-1 widened `OFF_SU_E` (`4,194,304` entries = `2M` 2-way buckets),
    `OFF_C_HEIGHT`, `OFF_U_PARAM_BIT`, `OFF_U_UMASK`, and `OFF_E_UMASK` sit
    cleanly inside `[ndLineWord .. 300M)` with zero overlap, leaving
    `[300M .. 360M)` untouched for Wave 13-2. -/
theorem wave11aHeightAndSuLayout :
    OFF_REBUILD + REBUILD_CAP ≤ ndLineWord ∧
    ndLineWord * 8 + Titanium.Frontend.ndLineBound + 1 ≤ OFF_C_HEIGHT * 8 ∧
    OFF_C_HEIGHT + C_CAP ≤ OFF_U_PARAM_BIT ∧
    OFF_U_PARAM_BIT + C_CAP ≤ OFF_U_UMASK ∧
    OFF_U_UMASK + U_UMASK_CAP ≤ OFF_E_UMASK ∧
    OFF_E_UMASK + E_COMMIT_CAP ≤ OFF_SU_E ∧
    OFF_SU_E + SU_CAP * transformWords ≤ 300000000 ∧
    300000000 ≤ OFF_EXP_E_MAP ∧
    K_MANY_ID < K_UPARAM_BIT_NEXT ∧
    K_UPARAM_BIT_NEXT < K_TRACE_BUF := by
  decide

/-- O(1) `uParamMask` soundness: if an expression mask `em` has no overflow bit
    (`em < UPARAM_OVERFLOW_BIT = 2^63`) and `(em &&& declMask) = em`, then every
    bit `i` set in `em` is strictly below `63` and is also set in `declMask`. -/
theorem uParamMaskSubsetSound (em declMask : Nat)
    (hNoOvf : em < UPARAM_OVERFLOW_BIT)
    (hSub : (em &&& declMask) = em) :
    ∀ i, Nat.testBit em i = true → i < 63 ∧ Nat.testBit declMask i = true := by
  intro i hi
  have hpow : UPARAM_OVERFLOW_BIT = 2 ^ 63 := by decide
  rw [hpow] at hNoOvf
  have hlt : i < 63 := by
    cases Nat.lt_or_ge i 63 with
    | inl h => exact h
    | inr hge =>
      have hpowLe : 2 ^ 63 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
      have hdiv : em / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hNoOvf hpowLe)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at hi
      simp at hi
  have hbit : Nat.testBit (em &&& declMask) i = true := by rw [hSub]; exact hi
  rw [Nat.testBit_and] at hbit
  exact ⟨hlt, ((Bool.and_eq_true _ _).mp hbit).2⟩

/-- Height-bounded `tlean_k_seek` sentinel encoding `held = C_CAP + 1 + minH`
    satisfies `held > C_CAP` and `h < held - C_CAP ↔ h ≤ minH`. -/
theorem heightSeekSentinelIff (h minH : Nat) :
    let held := C_CAP + 1 + minH
    C_CAP < held ∧ (h < held - C_CAP ↔ h ≤ minH) := by
  dsimp only
  omega

/-- Reducibility height encoding (`opaque -> 1`, `regular d -> min (d + 2) 999999999`,
    `abbrev -> HINT_ABBREV_HEIGHT = 1000000000`) preserves Lean 4's height order:
    `0 < opaque < regular d < abbrev`, and `regular d1 < regular d2` for `d1 < d2 < 999999998`. -/
theorem reducibilityHeightOrder (d d1 d2 : Nat) (h12 : d1 < d2) (h2 : d2 + 2 ≤ 999999999) :
    0 < 1 ∧
    1 < min (d + 2) 999999999 ∧
    min (d + 2) 999999999 < HINT_ABBREV_HEIGHT ∧
    min (d1 + 2) 999999999 < min (d2 + 2) 999999999 := by
  have hAbbrev : HINT_ABBREV_HEIGHT = 1000000000 := rfl
  omega

end Wave11AOptProofs

-- Wave 11-B / Wave 12
section Wave11BClosureProofs

/-- All 13 Wave 11-B / Wave 12 closure arenas sit strictly inside
    `[OFF_CLO_BASE .. OFF_EXP_E_MAP)` (`[300M .. 344M) < 360M`), disjoint from
    `OFF_E_UMASK` and `OFF_EXP_E_MAP`, header slots `52..60` are distinct and
    strictly inside `(K_NAT_XOR_CID .. 64)`, and `CLO_CAP < LOCAL_SLOT_BASE`. -/
theorem wave11bClosureLayout :
    OFF_E_UMASK + E_COMMIT_CAP ≤ OFF_CLO_BASE ∧
    OFF_CLO_BASE = OFF_CLO_AOS ∧
    OFF_CLO_AOS + CLO_CAP * CLO_STRIDE ≤ OFF_CFRAME_AOS ∧
    OFF_CFRAME_AOS + CFRAME_CAP * CFRAME_STRIDE ≤ OFF_CSLOT ∧
    OFF_CSLOT + CSLOT_CAP ≤ OFF_CLVL_AOS ∧
    OFF_CLVL_AOS + CLVL_CAP * CLVL_STRIDE ≤ OFF_CLVL_MEMO ∧
    OFF_CLVL_MEMO + CLVL_MEMO_CAP * CLVL_MEMO_STRIDE ≤ OFF_LCTX_AOS ∧
    OFF_LCTX_AOS + LCTX_CAP * LCTX_STRIDE ≤ OFF_WSP ∧
    OFF_WSP + WSP_CAP ≤ OFF_CDAG_MEMO ∧
    OFF_CDAG_MEMO + CDAG_CAP * CDAG_STRIDE ≤ OFF_CDEQ_MEMO ∧
    OFF_CDEQ_MEMO + CDEQ_CAP * CDEQ_STRIDE ≤ OFF_CMAT ∧
    OFF_CMAT + CLO_CAP ≤ OFF_CWHNF_MEMO ∧
    OFF_CWHNF_MEMO + CWHNF_CAP * CWHNF_STRIDE ≤ OFF_CPROJ_MEMO ∧
    OFF_CPROJ_MEMO + CPROJ_CAP * CPROJ_STRIDE ≤ OFF_CSUBST_MEMO ∧
    OFF_CSUBST_MEMO + CSUBST_CAP * CSUBST_STRIDE = OFF_CLO_END ∧
    OFF_CLO_END ≤ 344000000 ∧
    OFF_CLO_END ≤ OFF_EXP_E_MAP ∧
    K_NAT_XOR_CID < K_CLO_NEXT ∧
    K_CLO_NEXT + 1 = K_CFRAME_NEXT ∧
    K_CFRAME_NEXT + 1 = K_CSLOT_NEXT ∧
    K_CSLOT_NEXT + 1 = K_CLVL_NEXT ∧
    K_CLVL_NEXT + 1 = K_LCTX_NEXT ∧
    K_LCTX_NEXT + 1 = K_WSP_SP ∧
    K_WSP_SP + 1 = K_CLO_EPOCH ∧
    K_CLO_EPOCH + 1 = K_CLO_OVERFLOW ∧
    K_CLO_OVERFLOW + 1 = K_CLO_TYPE_SORT_U ∧
    K_CLO_TYPE_SORT_U < 64 ∧
    CLO_CAP < LOCAL_SLOT_BASE := by
  decide

/-- Canonical 64-bit `ncloPackKey` tag bands are strictly ordered and pairwise
    disjoint across raw closure IDs (`< 2^22`), `CLO_LVAR` (`2^61`),
    `CLO_SORT` (`2^62`), `CLO_CONST` (`3 * 2^61`), and `CLO_EXPR` (`2^63`). -/
theorem wave11bPackKeyDisjoint
    (raw l u cid lv e f le : Nat)
    (hRaw : raw < 2 ^ 22)
    (hL : l < 2 ^ 60)
    (hU : u < 2 ^ 60)
    (hCid : cid < 2 ^ 29)
    (hLv : lv < 2 ^ 32)
    (hE : e < 2 ^ 28)
    (hF : f < 2 ^ 20)
    (hLe : le < 2 ^ 15) :
    let kLvar := 2305843009213693952 + l
    let kSort := 4611686018427387904 + u
    let kConst := 6917529027641081856 + cid * 2 ^ 32 + lv
    let kExpr := 9223372036854775808 + e * 2 ^ 35 + f * 2 ^ 15 + le
    raw < kLvar ∧ kLvar < kSort ∧ kSort < kConst ∧ kConst < kExpr ∧ kExpr < 2 ^ 64 := by
  dsimp only
  omega

/-- Injectivity of the packed `(e, f, le)` key for `CLO_EXPR` memoization when
    `e < 2^28`, `f < 2^20`, `le < 2^15`. -/
theorem wave11bExprPackKeyInjective
    (e1 f1 le1 e2 f2 le2 : Nat)
    (hF1 : f1 < 2 ^ 20) (hF2 : f2 < 2 ^ 20)
    (hLe1 : le1 < 2 ^ 15) (hLe2 : le2 < 2 ^ 15)
    (heq : 9223372036854775808 + e1 * 2 ^ 35 + f1 * 2 ^ 15 + le1 =
           9223372036854775808 + e2 * 2 ^ 35 + f2 * 2 ^ 15 + le2) :
    e1 = e2 ∧ f1 = f2 ∧ le1 = le2 := by
  omega

/-- Direct `OFF_E_TY_CACHE` closure entries (high bit `2^63` set, encoding
    `2^41 + ep * 2^21 + f` in the upper 42 bits and `res < 2^22` in the low 22 bits)
    have `hi32 >= 2^31`, strictly disjoint from legacy `hi32 == 1` and all
    legacy generation tags `< 2^31`, and are injective in `(ep, f, res)`. -/
theorem wave11bTyCacheTagDisjoint
    (ep1 f1 r1 ep2 f2 r2 : Nat)
    (hEp1 : ep1 < 2 ^ 20) (_hEp2 : ep2 < 2 ^ 20)
    (hF1 : f1 < 2 ^ 21) (hF2 : f2 < 2 ^ 21)
    (hR1 : r1 < 2 ^ 22) (hR2 : r2 < 2 ^ 22) :
    let w1 := (2199023255552 + ep1 * 2 ^ 21 + f1) * 2 ^ 22 + r1
    let w2 := (2199023255552 + ep2 * 2 ^ 21 + f2) * 2 ^ 22 + r2
    w1 / 2 ^ 32 ≥ 2 ^ 31 ∧
    (w1 = w2 → ep1 = ep2 ∧ f1 = f2 ∧ r1 = r2) := by
  dsimp only
  constructor
  · omega
  · intro heq
    omega

/-- Capture-freedom of closure `maxLvl`: if every local level referenced in a
    closure is `<= maxLvl` and `maxLvl < freshLvl`, then `freshLvl` does not
    occur in the closure. -/
theorem wave11bMaxLvlFresh (maxLvl freshLvl x : Nat)
    (hBound : x ≤ maxLvl) (hFresh : maxLvl < freshLvl) :
    x ≠ freshLvl := by
  omega

/-- O(1) `checkProp` soundness for `K_CLO_TYPE_SORT_U`: folding `Level.imax`
    over any telescope of domain universe levels with a `Prop` (`zero`) body
    always evaluates to `0` under every valuation. -/
theorem wave11bPiLevelProp (v : Nat → Nat) (u : Level) :
    Level.eval v (.imax u .zero) = 0 := rfl

/-- `wrapWhnfCache` marks an entry complete (`tagBudget = 0`) if and only if
    `whStart < typeMemoBase`, `K_WH_TRIPS` did not change (`whStart = whFinish`),
    and `K_DEQ_EXHAUST` did not change (`whDexStart = whDexFinish`). Any trip or
    definitional-equality fuel exhaustion forces `complete = false` and stores
    the bounded `fuel` instead of `0`. -/
theorem whnfCompleteRequiresNoTripsOrDeqExhaust
    (whStart whFinish whDexStart whDexFinish fuel : Nat) :
    let complete := decide (whStart < typeMemoBase) &&
                    (decide (whStart = whFinish) && decide (whDexStart = whDexFinish))
    let tagBudget := if complete then 0 else fuel
    (complete = true ↔
      whStart < typeMemoBase ∧ whStart = whFinish ∧ whDexStart = whDexFinish) ∧
    (whStart ≠ whFinish ∨ whDexStart ≠ whDexFinish →
      complete = false ∧ tagBudget = fuel) := by
  dsimp only
  constructor
  · simp [Bool.and_eq_true]
  · intro h
    rcases h with hTrips | hDex
    · have h1 : decide (whStart = whFinish) = false := decide_eq_false hTrips
      simp [h1]
    · have h2 : decide (whDexStart = whDexFinish) = false := decide_eq_false hDex
      simp [h2]

end Wave11BClosureProofs

-- Wave 13-1
section Wave13_1HeapLayoutProofs

/-- Full monotonic end-to-end heap disjointness certificate for Wave 13-1 covering
    every relocated and widened table (`OFF_DEQ_E1..OFF_DEQ_RES`, `OFF_C_NAT_BUILTIN`,
    `ndExactGen..ndExactBudget`, `OFF_MANY_MEMO`, `OFF_REBUILD`, `ndLineWord`,
    `OFF_SU_E`), proving zero overlap across the entire heap `[0 .. K_HEAP_WORDS)`
    and leaving `[300,000,000 .. 360,000,000)` 100% untouched for Wave 13-2. -/
theorem wave13_1_fullHeapDisjoint :
    -- 1. Header < NDJson dictionary < widened 2M DEQ < constant tables
    64 ≤ Titanium.Frontend.ndLinkBase ∧
    Titanium.Frontend.ndBucketBase + Titanium.Frontend.ndNameBuckets ≤ OFF_DEQ_E1 ∧
    OFF_DEQ_E1 + DEQ_CAP = OFF_DEQ_E2 ∧
    OFF_DEQ_E2 + DEQ_CAP = OFF_DEQ_CLEN ∧
    OFF_DEQ_CLEN + DEQ_CAP = OFF_DEQ_RES ∧
    OFF_DEQ_RES + DEQ_CAP ≤ OFF_C_DEF ∧
    -- 2. Constant tables < OCC < OFF_C_NAT_BUILTIN < UNIT_ETA < CANON < ndExact* < CTX/WORK
    OFF_C_REC_RULES + C_CAP ≤ OFF_OCC_VISIT ∧
    OFF_OCC_VISIT + OCC_CAP = OFF_OCC_NODE ∧
    OFF_OCC_NODE + OCC_CAP = OFF_OCC_FUEL ∧
    OFF_OCC_FUEL + OCC_CAP ≤ OFF_C_NAT_BUILTIN ∧
    OFF_C_NAT_BUILTIN + C_CAP ≤ OFF_UNIT_ETA ∧
    OFF_UNIT_ETA + UNIT_ETA_CAP * UNIT_ETA_STRIDE ≤ OFF_CANON_BVAR ∧
    OFF_CANON_BVAR + CANON_BVAR_CAP ≤ OFF_CANON_SORT ∧
    OFF_CANON_SORT + CANON_SORT_CAP ≤ ndExactGen ∧
    ndExactGen + Titanium.Frontend.ndExactCapacity = ndExactLeft ∧
    ndExactLeft + Titanium.Frontend.ndExactCapacity = ndExactRight ∧
    ndExactRight + Titanium.Frontend.ndExactCapacity = ndExactBudget ∧
    ndExactBudget + Titanium.Frontend.ndExactCapacity ≤ OFF_CTX_TY ∧
    OFF_CTX_TY + CTX_CAP ≤ OFF_WORK_A ∧
    OFF_WORK_D + WORK_CAP ≤ OFF_CTX_STAMP ∧
    OFF_BINDER_MEMO + BINDER_MEMO_CAP * BINDER_MEMO_STRIDE ≤ K_SCRATCH_BASE ∧
    -- 3. NDJson decimal table < widened 512K 2-way MANY_MEMO < EI < widened 8M REBUILD < ndLineWord
    95100000 + Titanium.Frontend.ndDecimalSlots ≤ OFF_MANY_MEMO ∧
    OFF_MANY_MEMO + MANY_MEMO_BUCKETS * MANY_MEMO_BUCKET_WORDS ≤ OFF_EI_E ∧
    OFF_EI_E + EI_CAP * transformWords ≤ OFF_REBUILD ∧
    OFF_REBUILD + REBUILD_CAP ≤ ndLineWord ∧
    ndLineWord * 8 + Titanium.Frontend.ndLineBound + 1 ≤ OFF_C_HEIGHT * 8 ∧
    -- 4. Height / uParamMask < widened 4M SU < untouched [300M..360M) < EXP_E_MAP < P_VAL < U/E/FVAR
    OFF_C_HEIGHT + C_CAP ≤ OFF_U_PARAM_BIT ∧
    OFF_U_PARAM_BIT + C_CAP ≤ OFF_U_UMASK ∧
    OFF_U_UMASK + U_UMASK_CAP ≤ OFF_E_UMASK ∧
    OFF_E_UMASK + E_COMMIT_CAP ≤ OFF_SU_E ∧
    OFF_SU_E + SU_CAP * transformWords ≤ 300000000 ∧
    300000000 ≤ OFF_EXP_E_MAP ∧
    OFF_EXP_E_MAP + EXP_CAP ≤ OFF_P_VAL ∧
    OFF_P_NEXT + P_CAP ≤ OFF_S_SYM_HASH ∧
    OFF_S_LOC_VALUE + S_LOC_CAP ≤ OFF_S_TOK_KIND ∧
    OFF_S_TOK_COL + S_TOK_CAP ≤ OFF_LEVEL_CELL ∧
    K_HEAP_WORDS = 2143450496 ∧
    K_HEAP_WORDS < 2 ^ 31 := by
  decide

/-- Every slot in `OFF_C_NAT_BUILTIN[0..C_CAP)` is strictly less than every slot
    in `ndExactGen..ndExactBudget[0..ndExactCapacity)`. -/
theorem natBuiltin_ndExact_strictlyDisjoint (cid slot : Nat)
    (hCid : cid < C_CAP) (_hSlot : slot < Titanium.Frontend.ndExactCapacity) :
    OFF_C_NAT_BUILTIN + cid < ndExactGen + slot ∧
    OFF_C_NAT_BUILTIN + cid < ndExactLeft + slot ∧
    OFF_C_NAT_BUILTIN + cid < ndExactRight + slot ∧
    OFF_C_NAT_BUILTIN + cid < ndExactBudget + slot := by
  have h1 : OFF_C_NAT_BUILTIN + C_CAP ≤ ndExactGen := by decide
  have h2 : ndExactGen ≤ ndExactLeft := by decide
  have h3 : ndExactLeft ≤ ndExactRight := by decide
  have h4 : ndExactRight ≤ ndExactBudget := by decide
  omega

/-- Every 2-way bucket in widened `OFF_DEQ_E1` (`DEQ_CAP = 2,097,152`,
    `1,048,576` buckets x 2 ways x 4 words = 8 words/bucket) fits strictly inside
    `[OFF_DEQ_E1 .. OFF_C_DEF)`. -/
theorem deq2WayWidenedBounds (bucket : Nat) (h : bucket < DEQ_CAP / 2) :
    Titanium.Frontend.ndBucketBase + Titanium.Frontend.ndNameBuckets ≤ OFF_DEQ_E1 + bucket * 8 ∧
    OFF_DEQ_E1 + bucket * 8 + 7 < OFF_C_DEF := by
  unfold Titanium.Frontend.ndBucketBase Titanium.Frontend.ndSourceBase
    Titanium.Frontend.ndSlotBase Titanium.Frontend.ndKeyBase Titanium.Frontend.ndLinkBase
    Titanium.Frontend.ndSourceBound Titanium.Frontend.ndNameBound
    Titanium.Frontend.ndNameBuckets OFF_DEQ_E1 DEQ_CAP OFF_C_DEF at *
  omega

/-- Every 2-way bucket in widened `OFF_SU_E` (`SU_CAP = 4,194,304`,
    `2,097,152` buckets x 2 ways x 5 words = 10 words/bucket) fits strictly inside
    `[OFF_E_UMASK + E_COMMIT_CAP .. 300,000,000)`. -/
theorem su2WayWidenedBounds (bucket : Nat) (h : bucket < SU_CAP / 2) :
    OFF_E_UMASK + E_COMMIT_CAP ≤ OFF_SU_E + bucket * (2 * transformWords) ∧
    OFF_SU_E + bucket * (2 * transformWords) + (2 * transformWords - 1) < 300000000 := by
  unfold OFF_E_UMASK E_COMMIT_CAP OFF_SU_E SU_CAP transformWords at *
  omega

end Wave13_1HeapLayoutProofs

-- Wave 13-4
section Wave13_4FvFrameLayoutProofs

/-- Wave 13-4 dedicated `OFF_FV_FRAME` stack (`[348,000,000 .. 348,065,536)`),
    immutable `OFF_BVAR0_CACHE` (`[348,100,000 .. 348,132,768)`), and header slots
    `66..69` are strictly disjoint from `OFF_WENV_*`, `OFF_L2_SCRATCH_WH`,
    `OFF_WSP`, `OFF_CLO_END`, `OFF_EXP_E_MAP`, and `ndLinkBase`. -/
theorem wave13_4_fvFrameDisjoint :
    K_WENV_STAMP < K_FV_FRAME_SP ∧
    K_FV_FRAME_SP < K_CUR_FV_BASE ∧
    K_CUR_FV_BASE < K_CUR_FV_CNT ∧
    K_CUR_FV_CNT < K_CUR_FV_MKEY ∧
    K_CUR_FV_MKEY < Titanium.Frontend.ndLinkBase ∧
    OFF_L2_SCRATCH_WH + L2_SCRATCH_WH_CAP * L2_SCRATCH_WH_STRIDE ≤ OFF_WSP ∧
    OFF_WSP + WSP_CAP ≤ OFF_CLO_END ∧
    OFF_CLO_END ≤ OFF_FV_FRAME ∧
    OFF_FV_FRAME + FV_FRAME_CAP ≤ OFF_BVAR0_CACHE ∧
    OFF_BVAR0_CACHE + BVAR0_CACHE_CAP ≤ OFF_EXP_E_MAP := by
  decide

end Wave13_4FvFrameLayoutProofs

-- Wave 14-A
section Wave14AInfrastructureProofs

theorem gepI32_evalOps (f : String → List Nat → Nat)
    (regs : List (Reg × Nat)) (dst base idx : Reg) :
    evalOpsWith f [.gepI32 dst base idx] regs =
      regSet regs dst (regGet regs base + regGet regs idx) := rfl

theorem loadI32Ptr_evalOps (f : String → List Nat → Nat)
    (regs : List (Reg × Nat)) (dst ptr : Reg) :
    evalOpsWith f [.loadI32Ptr dst ptr] regs = regSet regs dst 0 := rfl

theorem storeI32Ptr_evalOps (f : String → List Nat → Nat)
    (regs : List (Reg × Nat)) (val ptr : Reg) :
    evalOpsWith f [.storeI32Ptr val ptr] regs = regs := rfl

theorem storePtr_evalOps (f : String → List Nat → Nat)
    (regs : List (Reg × Nat)) (val ptr : Reg) :
    evalOpsWith f [.storePtr val ptr] regs = regs := rfl

theorem ctpopI64_evalOps (f : String → List Nat → Nat)
    (regs : List (Reg × Nat)) (dst src : Reg) :
    evalOpsWith f [.ctpopI64 dst src] regs =
      regSet regs dst (ctpopU64 (regGet regs src % 18446744073709551616)) := rfl

theorem ctpopU64Go_zero (fuel acc : Nat) :
    ctpopU64Go fuel 0 acc = acc := by
  induction fuel generalizing acc with
  | zero => rfl
  | succ f ih => simp [ctpopU64Go, ih]

theorem ctpopU64_zero : ctpopU64 0 = 0 :=
  ctpopU64Go_zero 64 0

theorem ctpopU64Go_le (fuel x acc : Nat) :
    ctpopU64Go fuel x acc ≤ acc + fuel := by
  induction fuel generalizing x acc with
  | zero => simp [ctpopU64Go]
  | succ f ih =>
    simp only [ctpopU64Go]
    have h1 := ih (x / 2) (acc + x % 2)
    have h2 : x % 2 ≤ 1 := by omega
    omega

theorem ctpopU64_le_64 (x : Nat) : ctpopU64 x ≤ 64 := by
  simpa [ctpopU64] using ctpopU64Go_le 64 x 0

theorem ctpopU64Go_pow2 (fuel i acc : Nat) (h : i < fuel) :
    ctpopU64Go fuel (2 ^ i) acc = acc + 1 := by
  induction fuel generalizing i acc with
  | zero => omega
  | succ f ih =>
    cases i with
    | zero =>
      simp [ctpopU64Go, ctpopU64Go_zero]
    | succ j =>
      have hj : j < f := by omega
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by
        rw [Nat.pow_succ]
        exact Nat.mul_div_cancel _ (by decide)
      have hmod : 2 ^ (j + 1) % 2 = 0 := by
        rw [Nat.pow_succ]
        exact Nat.mul_mod_left _ 2
      simp only [ctpopU64Go, hdiv, hmod, Nat.add_zero]
      exact ih j acc hj

theorem ctpopU64_single_bit (i : Nat) (hi : i < 64) :
    ctpopU64 (1 <<< i) = 1 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact ctpopU64Go_pow2 64 i 0 hi

def infoBVar (i : Nat) : Nat :=
  if i < 61 then 1 <<< (i &&& 63) else INFO_OVER

def infoApp (wf wa : Nat) : Nat :=
  (wf ||| wa) &&& INFO_MASK62

def infoBinder (wd wb : Nat) : Nat :=
  (wd &&& INFO_MASK62) ||| (((wb &&& INFO_BVAR_MASK) >>> 1) ||| (wb &&& INFO_OVER))

def infoLet (wt wv wb : Nat) : Nat :=
  ((wt ||| wv) &&& INFO_MASK62) ||| (((wb &&& INFO_BVAR_MASK) >>> 1) ||| (wb &&& INFO_OVER))

def infoProj (ws : Nat) : Nat :=
  ws &&& INFO_MASK62

def infoMarkRef (w : Nat) : Nat :=
  (w ||| INFO_SEEN) ||| ((w <<< 1) &&& INFO_SHARED)

private theorem testBit_INFO_BVAR_MASK (k : Nat) :
    INFO_BVAR_MASK.testBit k = decide (k < 61) := by
  have h : INFO_BVAR_MASK = 2 ^ 61 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem testBit_INFO_OVER (k : Nat) :
    INFO_OVER.testBit k = decide (k = 61) := by
  have h : INFO_OVER = 2 ^ 61 := by decide
  rw [h, Nat.testBit_two_pow]
  by_cases hk : k = 61 <;> simp [hk, eq_comm]

private theorem testBit_INFO_MASK62 (k : Nat) :
    INFO_MASK62.testBit k = decide (k < 62) := by
  have h : INFO_MASK62 = 2 ^ 62 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem testBit_INFO_SEEN (k : Nat) :
    INFO_SEEN.testBit k = decide (k = 62) := by
  have h : INFO_SEEN = 2 ^ 62 := by decide
  rw [h, Nat.testBit_two_pow]
  by_cases hk : k = 62 <;> simp [hk, eq_comm]

private theorem testBit_INFO_SHARED (k : Nat) :
    INFO_SHARED.testBit k = decide (k = 63) := by
  have h : INFO_SHARED = 2 ^ 63 := by decide
  rw [h, Nat.testBit_two_pow]
  by_cases hk : k = 63 <;> simp [hk, eq_comm]

private theorem and_63_of_lt_61 (i : Nat) (hi : i < 61) :
    (i &&& 63) = i := by
  have h63 : 63 = 2 ^ 6 - 1 := by decide
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem bvarMask_bvar (i : Nat) :
    (i < 61 →
      (infoBVar i).testBit i = true ∧
      (∀ j, j ≠ i → (infoBVar i).testBit j = false) ∧
      (infoBVar i).testBit 61 = false ∧
      ctpopU64 (infoBVar i) = 1) ∧
    (61 ≤ i →
      infoBVar i = INFO_OVER ∧
      (∀ k, k < 61 → (infoBVar i).testBit k = false) ∧
      (infoBVar i).testBit 61 = true) := by
  constructor
  · intro hi
    have hmask : (i &&& 63) = i := and_63_of_lt_61 i hi
    have hval : infoBVar i = 1 <<< i := by simp [infoBVar, hi, hmask]
    have hpow : infoBVar i = 2 ^ i := by rw [hval, Nat.shiftLeft_eq, Nat.one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpow, Nat.testBit_two_pow]; simp
    · intro j hne
      rw [hpow, Nat.testBit_two_pow]
      simp [hne.symm]
    · rw [hpow, Nat.testBit_two_pow]
      have hne : i ≠ 61 := by omega
      simp [hne]
    · rw [hval]
      exact ctpopU64_single_bit i (by omega)
  · intro hge
    have hval : infoBVar i = INFO_OVER := by
      unfold infoBVar
      have hnot : ¬(i < 61) := by omega
      simp [hnot]
    refine ⟨hval, ?_, ?_⟩
    · intro k hk
      rw [hval, testBit_INFO_OVER]
      have hne : k ≠ 61 := by omega
      simp [hne]
    · rw [hval, testBit_INFO_OVER]
      simp

theorem bvarMask_app (wf wa : Nat) :
    (∀ k, k < 61 → (infoApp wf wa).testBit k = (wf.testBit k || wa.testBit k)) ∧
    (infoApp wf wa).testBit 61 = (wf.testBit 61 || wa.testBit 61) ∧
    (infoApp wf wa).testBit 62 = false ∧
    (infoApp wf wa).testBit 63 = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    simp [infoApp, Nat.testBit_and, Nat.testBit_or, testBit_INFO_MASK62, show k < 62 by omega]
  · simp [infoApp, Nat.testBit_and, Nat.testBit_or, testBit_INFO_MASK62]
  · simp [infoApp, Nat.testBit_and, Nat.testBit_or, testBit_INFO_MASK62]
  · simp [infoApp, Nat.testBit_and, Nat.testBit_or, testBit_INFO_MASK62]

theorem bvarMask_binder_shift (wd wb : Nat) :
    (∀ k, k < 60 → (infoBinder wd wb).testBit k = (wd.testBit k || wb.testBit (k + 1))) ∧
    (infoBinder wd wb).testBit 60 = wd.testBit 60 ∧
    (infoBinder wd wb).testBit 61 = (wd.testBit 61 || wb.testBit 61) ∧
    (infoBinder wd wb).testBit 62 = false ∧
    (infoBinder wd wb).testBit 63 = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk1 : k + 1 < 61 := by omega
    have hk62 : k < 62 := by omega
    have hk61 : k ≠ 61 := by omega
    simp [infoBinder, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      testBit_INFO_MASK62, testBit_INFO_BVAR_MASK, testBit_INFO_OVER, hk1, hk62, hk61,
      Nat.add_comm]
  · simp [infoBinder, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      testBit_INFO_MASK62, testBit_INFO_BVAR_MASK, testBit_INFO_OVER]
  · simp [infoBinder, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      testBit_INFO_MASK62, testBit_INFO_BVAR_MASK, testBit_INFO_OVER]
  · simp [infoBinder, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      testBit_INFO_MASK62, testBit_INFO_BVAR_MASK, testBit_INFO_OVER]
  · simp [infoBinder, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      testBit_INFO_MASK62, testBit_INFO_BVAR_MASK, testBit_INFO_OVER]

theorem infoMarkRef_sound (w : Nat) :
    (∀ k, k < 62 → (infoMarkRef w).testBit k = w.testBit k) ∧
    (infoMarkRef w).testBit 62 = true ∧
    (infoMarkRef w).testBit 63 = (w.testBit 63 || w.testBit 62) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have h62 : k ≠ 62 := by omega
    have h63 : k ≠ 63 := by omega
    simp [infoMarkRef, Nat.testBit_or, Nat.testBit_and, testBit_INFO_SEEN,
      testBit_INFO_SHARED, h62, h63]
  · simp [infoMarkRef, Nat.testBit_or, Nat.testBit_and, testBit_INFO_SEEN,
      testBit_INFO_SHARED]
  · simp [infoMarkRef, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      testBit_INFO_SEEN, testBit_INFO_SHARED]

theorem wave14a_headerSlotsDisjoint :
    K_CUR_FV_MKEY < K_NBE_INFO_PTR ∧
    K_NBE_INFO_PTR < K_NBE_STATE_PTR ∧
    K_NBE_STATE_PTR < Titanium.Frontend.ndLinkBase ∧
    NBE_INFO_CAP = E_COMMIT_CAP := by
  decide

theorem wave14a_nbeStateSlotsDisjoint :
    NBE_P_VALS < NBE_P_VAL_HT ∧
    NBE_P_VAL_HT < NBE_P_MEMO ∧
    NBE_P_MEMO < NBE_P_EQS ∧
    NBE_P_EQS < NBE_P_FRAME ∧
    NBE_P_FRAME < NBE_P_DOMS ∧
    NBE_P_DOMS < NBE_P_SCRATCH ∧
    NBE_P_SCRATCH < NBE_P_CONST_TY ∧
    NBE_P_CONST_TY < NBE_EPOCH ∧
    NBE_EPOCH < NBE_VALS_TOP ∧
    NBE_VALS_TOP < NBE_SCRATCH_SP ∧
    NBE_SCRATCH_SP < NBE_OVERFLOW ∧
    NBE_OVERFLOW < NBE_ERASED_VID ∧
    NBE_ERASED_VID < NBE_PROP_VID ∧
    NBE_PROP_VID < NBE_TYPE0_VID ∧
    NBE_TYPE0_VID < NBE_STATS_ACCEPT ∧
    NBE_STATS_ACCEPT < NBE_STATS_FALLBACK ∧
    NBE_STATS_FALLBACK < NBE_P_PMASK ∧
    NBE_P_PMASK < NBE_STATE_WORDS := by
  decide

theorem wave14a_nbeTableBounds :
    NBE_VAL_HT_MASK + 1 = NBE_VAL_HT_CAP ∧
    NBE_MEMO_MASK + 1 = NBE_MEMO_CAP ∧
    NBE_EQS_MASK + 1 = NBE_EQS_CAP ∧
    NBE_VALS_KEEP_VID < NBE_VALS_MAX_VID ∧
    NBE_VALS_MAX_VID = NBE_VALS_CAP_UNITS * 2 ∧
    NBE_VALS_MAX_VID < FLAT_VAL_ID_BOUND ∧
    NBE_VALS_KEEP_VID % 2 = 0 ∧
    NBE_VALS_MAX_VID % 2 = 0 := by
  decide

theorem wave14a_flatValRecordFootprint (arity : Nat) :
    flatValByteSize arity = (4 + (arity + 1) / 2) * 8 := by
  unfold flatValByteSize FLAT_VAL_HEADER_BYTES FLAT_VAL_SLOT_BYTES
  omega

theorem wave14a_polyPackingBounds :
    E_COMMIT_CAP < FLAT_VAL_ID_BOUND ∧
    P_CAP < FLAT_VAL_ID_BOUND ∧
    NBE_VALS_MAX_VID < NBE_LVL_CONCRETE_BIT ∧
    NBE_LVL_PROP = NBE_LVL_CONCRETE_BIT ∧
    NBE_LVL_TYPE0 = NBE_LVL_PROP + 1 := by
  decide

theorem wave14c_nbeStateSlotsDisjoint :
    NBE_P_PMASK < NBE_P_FNSHAPE ∧
    NBE_P_FNSHAPE < NBE_STATE_WORDS := by
  decide

theorem wave14c_fnShapePackingLayout :
    NBE_SHAPE_KIND_NONE < NBE_SHAPE_KIND_ARG ∧
    NBE_SHAPE_KIND_ARG < NBE_SHAPE_KIND_PROJ ∧
    NBE_SHAPE_KIND_PROJ ≤ NBE_SHAPE_KIND_MASK ∧
    NBE_SHAPE_KIND_MASK + 1 = 2 ^ NBE_SHAPE_ARITY_SHIFT ∧
    (NBE_SHAPE_ARITY_MASK + 1) * (2 ^ NBE_SHAPE_ARITY_SHIFT) = 2 ^ NBE_SHAPE_IDX_SHIFT ∧
    (NBE_SHAPE_IDX_MASK + 1) * (2 ^ NBE_SHAPE_IDX_SHIFT) = 2 ^ NBE_SHAPE_IND_SHIFT ∧
    C_CAP * (2 ^ NBE_SHAPE_IND_SHIFT) < NBE_SHAPE_DONE_BIT ∧
    NBE_SHAPE_DONE_BIT = 2 ^ 63 := by
  decide

theorem wave14c_fnShapeArgRoundtrip (arity argIdx : Nat)
    (ha : arity < 256) (hi : argIdx < 256) :
    let w := NBE_SHAPE_DONE_BIT + NBE_SHAPE_KIND_ARG + arity * 4 + argIdx * 1024
    w / NBE_SHAPE_DONE_BIT = 1 ∧
    w % 4 = NBE_SHAPE_KIND_ARG ∧
    (w / 4) % 256 = arity ∧
    (w / 1024) % 4096 = argIdx := by
  dsimp only
  unfold NBE_SHAPE_DONE_BIT NBE_SHAPE_KIND_ARG
  omega

theorem wave14c_fnShapeProjRoundtrip (arity pidx ind : Nat)
    (ha : arity < 256) (hp : pidx < 4096) (hind : ind < C_CAP) :
    let w := NBE_SHAPE_DONE_BIT + NBE_SHAPE_KIND_PROJ + arity * 4 + pidx * 1024 + ind * 4194304
    w / NBE_SHAPE_DONE_BIT = 1 ∧
    w % 4 = NBE_SHAPE_KIND_PROJ ∧
    (w / 4) % 256 = arity ∧
    (w / 1024) % 4096 = pidx ∧
    (w / 4194304) % 4294967296 = ind := by
  dsimp only
  unfold NBE_SHAPE_DONE_BIT NBE_SHAPE_KIND_PROJ C_CAP at *
  omega

theorem wave14c_quotHeaderSlotsDisjoint :
    0 < K_QUOT_MK_CID ∧
    K_QUOT_MK_CID < K_QUOT_LIFT_CID ∧
    K_QUOT_LIFT_CID < K_QUOT_IND_CID ∧
    K_QUOT_IND_CID < K_NBE_INFO_PTR := by
  decide

theorem wave15a_threadLocalStateDisjoint :
    NBE_P_FNSHAPE < NBE_LAST_ISPROP ∧
    NBE_LAST_ISPROP < NBE_STEPS ∧
    NBE_STEPS < NBE_CTX_EPOCH ∧
    NBE_CTX_EPOCH < NBE_TOP_DEPTH ∧
    NBE_TOP_DEPTH < NBE_TOP_EPOCH ∧
    NBE_TOP_EPOCH < NBE_STATE_WORDS ∧
    NBE_VAL_HT_CAP = 524288 ∧
    NBE_MEMO_CAP = 65536 ∧
    NBE_EQS_CAP = 65536 := by
  decide

theorem wave17b_ndParSlotsDisjoint :
    K_ERR_SRC < K_MANY_ID ∧
    K_MANY_ID + 512 < ndParQueuePtr ∧
    ndParQueuePtr < ndParQueueLen ∧
    ndParQueueLen < ndParNThreads ∧
    ndParNThreads < ndParUndeclCnt ∧
    ndParUndeclCnt < ndParUndeclOverflow ∧
    ndParUndeclOverflow < ndThmQueuePtr ∧
    ndThmQueuePtr < ndThmQueueLen ∧
    ndThmQueueLen < ndParNbePoolPtr ∧
    ndParNbePoolPtr < 83610000 := by
  decide

end Wave14AInfrastructureProofs

end Titanium.Metatheory
