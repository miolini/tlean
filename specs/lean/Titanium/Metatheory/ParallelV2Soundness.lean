import Titanium.Kernel.V2.ParallelPlan

namespace Titanium.Metatheory

open Titanium.Kernel.V2

theorem combineVerdict_comm (a b : CheckVerdict) :
    combineVerdict a b = combineVerdict b a := by
  cases a <;> cases b <;> rfl

theorem combineVerdict_assoc (a b c : CheckVerdict) :
    combineVerdict (combineVerdict a b) c = combineVerdict a (combineVerdict b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem combineVerdict_accept_left (a : CheckVerdict) :
    combineVerdict .accept a = a := rfl

theorem combineVerdict_reject_left (a : CheckVerdict) :
    combineVerdict .reject a = .reject := rfl

theorem combineVerdict_accept_iff (a b : CheckVerdict) :
    combineVerdict a b = .accept ↔ a = .accept ∧ b = .accept := by
  cases a <;> cases b <;> simp [combineVerdict]

theorem combineVerdict_reject_iff (a b : CheckVerdict) :
    combineVerdict a b = .reject ↔ a = .reject ∨ b = .reject := by
  cases a <;> cases b <;> simp [combineVerdict]

theorem combineAll_accept_iff (vs : List CheckVerdict) :
    combineAll vs = .accept ↔ ∀ v ∈ vs, v = .accept := by
  induction vs with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; rfl
  | cons hd tl ih =>
    simp only [combineAll, combineVerdict_accept_iff, ih]
    constructor
    · rintro ⟨rfl, htl⟩ v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv'
      · rfl
      · exact htl v hv'
    · intro h
      exact ⟨h hd (List.Mem.head _), fun v hv => h v (List.Mem.tail _ hv)⟩

theorem combineAll_reject_of_mem (vs : List CheckVerdict) (h : CheckVerdict.reject ∈ vs) :
    combineAll vs = .reject := by
  induction vs with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.mem_cons] at h
    simp only [combineAll, combineVerdict_reject_iff]
    rcases h with rfl | htl
    · exact Or.inl rfl
    · exact Or.inr (ih htl)

theorem checkSequential_accept_iff (checkOne : WorkItem → CheckVerdict) (items : List WorkItem) :
    checkSequential checkOne items = .accept ↔ ∀ it ∈ items, checkOne it = .accept := by
  induction items with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; rfl
  | cons hd tl ih =>
    simp only [checkSequential, combineVerdict_accept_iff, ih]
    constructor
    · rintro ⟨hHd, hTl⟩ it hit
      simp only [List.mem_cons] at hit
      rcases hit with rfl | hit'
      · exact hHd
      · exact hTl it hit'
    · intro h
      exact ⟨h hd (List.Mem.head _), fun it hit => h it (List.Mem.tail _ hit)⟩

theorem checkSequential_reject_of_mem (checkOne : WorkItem → CheckVerdict)
    (items : List WorkItem) (it : WorkItem)
    (hMem : it ∈ items) (hRej : checkOne it = .reject) :
    checkSequential checkOne items = .reject := by
  induction items with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.mem_cons] at hMem
    simp only [checkSequential, combineVerdict_reject_iff]
    rcases hMem with rfl | htl
    · exact Or.inl hRej
    · exact Or.inr (ih htl)

/-- Acyclic DAG soundness: every item in a well-formed `EnvDag` only references
    strictly earlier committed declarations `Env[0..cid-1]`. -/
theorem dagItemsWellFormed_mem (numDecls : Nat) (items : List WorkItem)
    (hWF : dagItemsWellFormed numDecls items = true) :
    ∀ it ∈ items, it.maxDep < it.cid ∧ it.cid < numDecls := by
  induction items with
  | nil =>
    intro _ h
    cases h
  | cons hd tl ih =>
    simp only [dagItemsWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
    intro it hMem
    simp only [List.mem_cons] at hMem
    rcases hMem with rfl | htl
    · exact ⟨hWF.1.1, hWF.1.2⟩
    · exact ih hWF.2 it htl

theorem dagWellFormed_acyclic (dag : EnvDag) (hWF : dagWellFormed dag = true) :
    ∀ it ∈ dag.items, it.maxDep < it.cid ∧ it.cid < dag.numDecls :=
  dagItemsWellFormed_mem dag.numDecls dag.items hWF

/-- Linear scratch exclusivity: two distinct worker threads `w1 ≠ w2` never alias
    in the flat linear scratch arena within `stride`. -/
theorem workerScratch_nonOverlapping (stride w1 w2 o1 o2 : Nat)
    (hw : w1 ≠ w2) (ho1 : o1 < stride) (ho2 : o2 < stride) :
    workerScratchAddr stride w1 o1 ≠ workerScratchAddr stride w2 o2 := by
  unfold workerScratchAddr
  intro hEq
  have hpos : 0 < stride := Nat.lt_of_le_of_lt (Nat.zero_le o1) ho1
  have h1 : (w1 * stride + o1) / stride = w1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt ho1, Nat.add_zero]
  have h2 : (w2 * stride + o2) / stride = w2 := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt ho2, Nat.add_zero]
  exact hw (by rw [← h1, ← h2, hEq])

/-- Parallel batch acceptance characterization: `checkParallel` accepts if and only if
    every item in every worker shard is accepted. -/
theorem checkParallel_accept_iff (checkOne : WorkItem → CheckVerdict)
    (shards : List (List WorkItem)) :
    checkParallel checkOne shards = .accept ↔
      ∀ s ∈ shards, ∀ it ∈ s, checkOne it = .accept := by
  unfold checkParallel
  rw [combineAll_accept_iff]
  constructor
  · intro h s hs it hit
    have hSeq : checkSequential checkOne s = .accept :=
      h (checkSequential checkOne s) (List.mem_map.mpr ⟨s, hs, rfl⟩)
    exact (checkSequential_accept_iff checkOne s).mp hSeq it hit
  · intro h v hv
    rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
    exact (checkSequential_accept_iff checkOne s).mpr (h s hs)

/-- Sound reject propagation: if any worker rejects any item in its shard, the
    combined parallel batch verdict MUST be `.reject`. -/
theorem parallel_reject_propagation (checkOne : WorkItem → CheckVerdict)
    (shards : List (List WorkItem)) (s : List WorkItem) (it : WorkItem)
    (hs : s ∈ shards) (hit : it ∈ s) (hRej : checkOne it = .reject) :
    checkParallel checkOne shards = .reject := by
  unfold checkParallel
  apply combineAll_reject_of_mem
  have hSeq : checkSequential checkOne s = .reject :=
    checkSequential_reject_of_mem checkOne s it hit hRej
  exact List.mem_map.mpr ⟨s, hs, hSeq⟩

/-- Parallel batch soundness: for any work-stealing shard partition covering `items`,
    `checkParallel` produces the exact same verdict as `checkSequential` and accepts
    iff every declaration in `items` is valid. -/
theorem parallel_batch_soundness (checkOne : WorkItem → CheckVerdict)
    (items : List WorkItem) (shards : List (List WorkItem))
    (hCover : ∀ it, it ∈ items ↔ ∃ s ∈ shards, it ∈ s) :
    checkParallel checkOne shards = checkSequential checkOne items ∧
    (checkParallel checkOne shards = .accept ↔ ∀ it ∈ items, checkOne it = .accept) := by
  have hAccept : checkParallel checkOne shards = .accept ↔ ∀ it ∈ items, checkOne it = .accept := by
    rw [checkParallel_accept_iff]
    constructor
    · intro h it hit
      rcases (hCover it).mp hit with ⟨s, hs, hits⟩
      exact h s hs it hits
    · intro h s hs it hits
      exact h it ((hCover it).mpr ⟨s, hs, hits⟩)
  refine ⟨?_, hAccept⟩
  cases hPar : checkParallel checkOne shards with
  | accept =>
    have hAll := hAccept.mp hPar
    exact ((checkSequential_accept_iff checkOne items).mpr hAll).symm
  | reject =>
    cases hSeq : checkSequential checkOne items with
    | reject => rfl
    | accept =>
      have hAll := (checkSequential_accept_iff checkOne items).mp hSeq
      have hParAcc := hAccept.mpr hAll
      rw [hPar] at hParAcc
      cases hParAcc

/-- Read-only Env invariance: if a declaration checker depends only on the committed
    prefix `Env[0..cid-1]`, checking against the full frozen `Env` produces the exact
    same verdict as checking against `Env[0..cid-1]`. -/
theorem parallel_readOnly_env_invariance
    (checkAgainst : List Nat → WorkItem → CheckVerdict)
    (env : List Nat) (dag : EnvDag) (hWF : dagWellFormed dag = true)
    (hPrefix : ∀ (e : List Nat) (it : WorkItem),
      it.maxDep < it.cid → checkAgainst e it = checkAgainst (envPrefix e it.cid) it)
    (shards : List (List WorkItem))
    (hCover : ∀ it, it ∈ dag.items ↔ ∃ s ∈ shards, it ∈ s) :
    checkParallel (checkAgainst env) shards =
    checkSequential (fun it => checkAgainst (envPrefix env it.cid) it) dag.items := by
  have hParEq := (parallel_batch_soundness (checkAgainst env) dag.items shards hCover).1
  rw [hParEq]
  have hAll := dagWellFormed_acyclic dag hWF
  have hCongr : ∀ (xs : List WorkItem),
      (∀ it ∈ xs, it.maxDep < it.cid) →
      checkSequential (checkAgainst env) xs =
      checkSequential (fun it => checkAgainst (envPrefix env it.cid) it) xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [checkSequential]
      rw [hPrefix env hd (hxs hd (List.Mem.head _))]
      rw [ih (fun it hit => hxs it (List.Mem.tail _ hit))]
  exact hCongr dag.items (fun it hit => (hAll it hit).1)

end Titanium.Metatheory
