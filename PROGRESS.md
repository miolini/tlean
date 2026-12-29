# TitaniumLEAN Progress Log

> **Append-Only Rule**: Never rewrite, reorder, or delete existing entries. Append a new entry after each small completed task, then commit.

## 2026-12-16 — Task 1: Initialize Repository, `.gitignore`, and `PROGRESS.md`
- **Changes**:
  - Initialized Git repository on branch `main`.
  - Created `.gitignore` excluding Lake/Lean build artifacts (`.lake/`, `*.olean`, `*.ilean`, `*.c`, `*.o`, `*.ir`), deterministically generated IR (`generated/`), native build outputs (`build/`, `dist/`, `*.bc`, `*.s`, `*.out`, `*.dylib`, `*.a`), and editor/OS files.
  - Created append-only `PROGRESS.md`.
- **Verification**: `git status` verified clean staging of `.gitignore` and `PROGRESS.md`.
- **Commit**: `chore: initialize TitaniumLEAN repository, .gitignore, and PROGRESS.md`

## 2026-12-16 — Task 2: Author `AGENTS.md` SDD Constitution
- **Changes**:
  - Created `AGENTS.md` defining the 5 Iron Laws, planned repository layout, toolchain commands (Official Lean `4.37.0-rc2`, IronTLA `irontla`, LLVM/MLIR 23), 8-step Hardened SDD Loop, and strict prohibitions.
  - Appended Task 2 entry to `PROGRESS.md`.
- **Verification**: Reviewed all sections against Spec-Driven Development requirements (Lean 4 + IronTLA + generated-only LLVM IR/MLIR).
- **Commit**: `docs: add AGENTS.md hardened spec-driven development constitution`

## 2026-12-16 — Task 3: Author `README.md`
- **Changes**:
  - Created `README.md` covering TitaniumLEAN's mission, 4 core pillars, Mermaid architecture pipeline, 5-phase roadmap, toolchain requirements, and links to `AGENTS.md` and `PROGRESS.md`.
  - Appended Task 3 entry to `PROGRESS.md`.
- **Verification**: Verified links, toolchain versions (`leanprover/lean4:v4.37.0-rc2`, `irontla`, LLVM 23), and alignment with `AGENTS.md`.
- **Commit**: `docs: add README.md project overview, architecture, and roadmap`

## 2026-12-16 — Task 4: Ignore macOS AppleDouble Files in `.gitignore`
- **Changes**:
  - Added `._*` to `.gitignore` under `# OS & editor files` so macOS resource-fork files do not pollute `git status`.
  - Appended Task 4 entry to `PROGRESS.md`.
- **Verification**: Verified `.gitignore` change; `git status` will confirm zero untracked `._*` files.
- **Commit**: `chore: ignore macOS AppleDouble files in .gitignore`

## 2026-12-16 — Task 5: Create `docs/TRUST_MODEL.md`
- **Changes**:
  - Created `docs/TRUST_MODEL.md` specifying the staged TCB (Stage 0/1/2), strict Lean 4 axiom allowlist and `Audit.lean` enforcement, IronTLA anti-vacuity & mutation check policy, Assurance Taxonomy (`[PROVED: Lean 4]`, `[MODEL-CHECKED: IronTLA]`, `[VERIFIED-IR: LLVM 23]`, `[DIFF-TESTED: Lean 4]`), Kernel-vs-Frontend isolation, adversarial negative differential testing, deterministic build rules, and the independent community audit checklist.
  - Appended Task 5 entry to `PROGRESS.md`.
- **Verification**: Verified zero machine-specific `/Users/` paths and full alignment with SDD Iron Laws.
- **Commit**: `docs: add TRUST_MODEL.md defining TCB, axiom policy, and community audit guarantees`

## 2026-12-16 — Task 6: Harden `AGENTS.md`
- **Changes**:
  - Updated `AGENTS.md` to enforce the strict Lean 4 axiom allowlist and `Audit.lean` automation, ban `native_decide`/`Lean.ofReduceBool`/`Lean.trustCompiler`/`unsafe`/`implemented_by`/`@[extern]`/`partial` in kernel specs, add TLA+ anti-vacuity (`distinct states > 1`) and mutation check rules, mandate deterministic SHA-256 provenance without timestamps or host paths, add Law 6 (Kernel TCB Isolation & Honest Claim Discipline), and make toolchain paths portable.
  - Appended Task 6 entry to `PROGRESS.md`.
- **Verification**: Verified alignment with `docs/TRUST_MODEL.md` and zero machine-specific `/Users/` paths.
- **Commit**: `docs: harden AGENTS.md with axiom allowlist, TLA+ anti-vacuity, TCB isolation, and portable tooling`

## 2026-12-16 — Task 7: Harden `README.md`
- **Changes**:
  - Added "Why the Community Can Trust TitaniumLEAN" section covering the shrinking Stage 0/1/2 TCB, strict axiom allowlist + `Audit.lean`, anti-vacuity IronTLA checking, Kernel-vs-Frontend isolation, positive + adversarial negative differential testing, and Assurance Taxonomy.
  - Updated toolchain requirements to use portable `${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}` / `PATH` and `${IRONTLA:-irontla}`, and linked `docs/TRUST_MODEL.md`.
  - Appended Task 7 entry to `PROGRESS.md`.
- **Verification**: Verified links and zero machine-specific `/Users/` paths.
- **Commit**: `docs: harden README.md with community trust guarantees, TCB summary, and portable tooling`

## 2026-12-16 — Task 8: Strictly Prohibit Hand-Written LLVM IR / MLIR
- **Changes**:
  - Added `*.ll` and `*.mlir` to `.gitignore` so generated IR is never committed.
  - Hardened `AGENTS.md` Law 3 and Section 5 to strictly forbid all hand-written `.ll`/`.mlir` (including stubs, shims, and manual patches), mandate `AUTO-GENERATED FROM MODEL SPECS — DO NOT EDIT` SHA-256 provenance headers, and enforce `git ls-files '*.ll' '*.mlir'` is empty.
  - Hardened `docs/TRUST_MODEL.md` Sections 7 & 8 and `README.md` to reflect 100% spec-only auto-generated IR enforcement.
  - Appended Task 8 entry to `PROGRESS.md`.
- **Verification**: Verified `git ls-files '*.ll' '*.mlir'` is empty and `git status` is clean after commit.
- **Commit**: `docs: strictly prohibit hand-written LLVM IR/MLIR; enforce spec-only auto-generation`

## 2026-12-16 — Task 9: Set Project Short Name (`TLEAN`) and CLI Name (`tlean`)
- **Changes**:
  - Updated `AGENTS.md`, `README.md`, and `docs/TRUST_MODEL.md` to establish `TLEAN` as the project short name and `tlean` (`build/tlean`) as the CLI binary name.
  - Appended Task 9 entry to `PROGRESS.md`.
- **Verification**: Verified zero remaining `titanium-lean` references and clean `git status`.
- **Commit**: `docs: set project short name to TLEAN and CLI binary name to tlean`

## 2026-12-16 — Task 10: Document TLEAN as Drop-In Replacement for Official Lean 4
- **Changes**:
  - Updated `AGENTS.md`, `README.md`, and `docs/TRUST_MODEL.md` to explicitly state that TLEAN (`tlean`) is a drop-in replacement for official Lean 4 (`lean`), including drop-in CLI/module compatibility and differential acceptance/rejection parity.
  - Appended Task 10 entry to `PROGRESS.md`.
- **Verification**: Verified clean `git status` and commit history.
- **Commit**: `docs: document TLEAN as a drop-in replacement for official Lean 4`

## 2026-12-16 — Task 11: Scaffold Lean 4 Lake Project and Kernel Core (`Level`, `Expr`, `Env`)
- **Changes**:
  - Created `specs/lean/lean-toolchain` (`leanprover/lean4:v4.37.0-rc2`) and `specs/lean/lakefile.toml`.
  - Created constructive kernel specs `Titanium/Kernel/Level.lean` (`Level`, `eval`, `mkMax`, `normalize`), `Titanium/Kernel/Expr.lean` (`Expr`, `lift`, `instantiate`, `hasLooseBVar`), and `Titanium/Kernel/Env.lean` (`Decl`, `Env`, `contains`, `addDecl`), plus `Titanium.lean`.
  - Appended Task 11 entry to `PROGRESS.md`.
- **Verification**: `cd specs/lean && lake build` completed successfully (11 jobs, zero errors/warnings).
- **Commit**: `feat(spec): scaffold Lean 4 Lake project and Kernel core (Level, Expr, Env)`

## 2026-12-16 — Task 12: Kernel Metatheory Soundness Proofs & Automated `Audit.lean`
- **Changes**:
  - Created `specs/lean/Titanium/Metatheory/LevelSoundness.lean` proving `eval_imax_zero`, `eval_max_comm`, `eval_max_idem`, `eval_mkMax`, `eval_normalize`, `addDecl_rejects_dup`, and `addDecl_rejects_self_cycle` (`[PROVED: Lean 4]`, zero `sorry`).
  - Refined `Titanium/Kernel/Level.lean` (`eqb`, `isZero`, `mkMax`, `normalize`) to eliminate multi-arm wildcard `Classical.choice` leaks caught by `Audit.lean`.
  - Created `specs/lean/Titanium/Audit.lean` enforcing 0 axioms on all 8 constructive kernel targets and allowlist-only axioms (`propext`, `Quot.sound`, `Classical.choice`) on all 7 metatheory theorems during `lake build`.
  - Appended Task 12 entry to `PROGRESS.md`.
- **Verification**: `cd specs/lean && lake build` completed successfully (15 jobs); `Audit.lean` output: `Verified 8 constructive targets (0 axioms) and 7 theorems (allowlist only)`.
- **Commit**: `feat(proof): add Kernel metatheory soundness proofs and automated Audit.lean`

## 2026-12-16 — Task 13: `KernelEnvLifecycle` TLA+ Spec & IronTLA Anti-Vacuity Check
- **Changes**:
  - Created `specs/tla/KernelEnvLifecycle.tla` and `specs/tla/KernelEnvLifecycle.cfg` (`MaxDecls = 3, MaxArena = 3`) modeling declaration commit guards (`NoDuplicateOrSelfCycle`, `DepsExist`) and arena RC lifecycle (`NoUseAfterFree`, `BoundedArena`).
  - Created `specs/tla/KernelEnvLifecycle_Mutant.tla` and `specs/tla/KernelEnvLifecycle_Mutant.cfg` for negative mutation sanity checking.
  - Appended Task 13 entry to `PROGRESS.md`.
- **Verification**:
  - `[MODEL-CHECKED: IronTLA]` (`IronTLA 0.18.0`, `KernelEnvLifecycle.cfg`): 30,017 total states, 4,864 distinct states, diameter 17, 0 errors (18.616 ms).
  - Negative mutation (`KernelEnvLifecycle_Mutant.cfg`): Caught `Invariant NoUseAfterFree is violated` (exit 12, 13 total states, 4 distinct states).
- **Commit**: `feat(tla): add KernelEnvLifecycle TLA+ spec and IronTLA anti-vacuity mutation check`

## 2026-12-16 — Task 14: Spec-Driven Deterministic MLIR Emitter, LLVM 23 Pipeline & `TRACEABILITY.md`
- **Changes**:
  - Created `specs/lean/Titanium/Codegen/MLIREmitter.lean` and `specs/lean/Titanium/Codegen/Main.lean` (`tlean-emit` executable in `lakefile.toml`), plus `docs/TRACEABILITY.md`.
  - Updated `Titanium/Audit.lean` to also audit `fnv1a64Bytes` and `emitKernelMLIR` against disallowed axioms.
  - Appended Task 14 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (23 jobs); `Audit.lean` verified 8 constructive targets (0 axioms) and 9 allowlist targets.
  - `[VERIFIED-IR: LLVM 23]`: `tlean-emit` produced bit-for-bit identical `generated/tlean_kernel.mlir` across 2 runs (SHA-256 `089eedacb964dc61e6e3d12b8d008668073da52dd7a4a16b75eeaa4078baa4db`, FNV64 `b995e980b81881eb`); `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2` compiled `build/tlean`, which exited 0; `git ls-files '*.ll' '*.mlir'` is empty.
- **Commit**: `feat(codegen): add spec-driven deterministic MLIR emitter and TRACEABILITY.md`

## 2026-12-16 — Task 15: Positive & Adversarial Negative Differential Test Suite
- **Changes**:
  - Created `tests/positive/level_and_env.lean`, `tests/negative/bad_universe_and_dup.lean`, and `tests/run_diff_tests.sh` orchestrating all 8 SDD gates end-to-end.
  - Appended Task 15 entry to `PROGRESS.md`.
- **Verification**:
  - `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` passed all gates (exit 0): zero tracked `.ll`/`.mlir`, `lake build` + `Audit.lean` (8 constructive 0-axiom + 9 allowlist targets), IronTLA `0.18.0` (30,017 total / 4,864 distinct / depth 17 + mutant caught), deterministic `tlean-emit` (`SHA-256: 089eedacb964dc61e6e3d12b8d008668073da52dd7a4a16b75eeaa4078baa4db`), LLVM 23 lowering & `./build/tlean` exit 0, Official Lean `4.37.0-rc2` accepted positive test and rejected negative test.
- **Commit**: `test: add positive and adversarial negative differential test suite`

## 2026-12-16 — Task 16: Typed MLIR AST, Verified Lowering, `ult` Fix, and SHA-256 Provenance
- **Changes**:
  - Replaced hardcoded MLIR string templates with typed MLIR AST & bounded-fuel operational semantics (`Titanium/Codegen/MLIR.lean`), pure Lean 4 FIPS 180-4 SHA-256 (`Titanium/Codegen/SHA256.lean`), and typed lowering (`Titanium/Codegen/Lower.lean`, fixing `slt` -> unsigned `ult` and adding CLI dispatch on `argc` 1..5).
  - Created `Titanium/Metatheory/CodegenSoundness.lean` proving semantic preservation (`eval_lowerLevelMax`, `eval_lowerLevelIMax`, `eval_lowerEnvCanCommit_*`).
  - Appended Task 16 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (34 jobs).
  - `[VERIFIED-IR: LLVM 23]`: `tlean-emit` SHA-256 self-test passed and emitted `Spec-SHA256` headers matching `shasum -a 256` bit-for-bit; `mlir-opt`, `mlir-translate`, `opt -passes=verify`, and `clang -O2 -Wno-override-module` built `build/tlean` cleanly (`argc=1..5` returned `0, 0, 3, 0, 1`).
- **Commit**: `feat(codegen): replace MLIR templates with typed MLIR AST, verified lowering, and SHA-256 provenance`

## 2026-12-16 — Task 17: Automatic Namespace-Wide `Audit.lean`
- **Changes**:
  - Replaced the manual name list in `specs/lean/Titanium/Audit.lean` with dynamic scanning of all `Titanium.*` declarations via `env.constants`, enforcing 0 unsafe declarations, strict allowlist-only axioms across all namespaces, and strictly 0 axioms for `Titanium.Kernel.*`.
  - Appended Task 17 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (34 jobs); `Audit.lean` output: `Namespace-wide audit passed: 44 Kernel (0 axioms), 13 Metatheory, 74 Codegen targets (allowlist only, 0 unsafe)`.
- **Commit**: `feat(audit): upgrade Audit.lean to automatic namespace-wide axiom and safety scan`

## 2026-12-16 — Task 18: Harden TLA+ Acyclicity, SHA-256 Provenance Check, and Differential Tests
- **Changes**:
  - Added `NoTwoCycles` and `NoThreeCycles` transitive acyclicity invariants to `specs/tla/KernelEnvLifecycle.tla` and `specs/tla/KernelEnvLifecycle.cfg`.
  - Fixed linter warning in `tests/positive/level_and_env.lean` (`theorem idUniv`), updated `docs/TRACEABILITY.md`, and hardened `tests/run_diff_tests.sh` with mechanical `distinct states > 1` assertion, `Spec-SHA256` verification against `shasum -a 256`, `-Wno-override-module`, and `build/tlean` CLI dispatch checks (`argc=1..5`).
  - Appended Task 18 entry to `PROGRESS.md`.
- **Verification**:
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` verified `KernelEnvLifecycle.cfg` (`30,017` total states, `4,864` distinct states > 1, depth `17`, 0 errors) and caught mutant violation.
  - `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 with zero warnings across all gates (`Deterministic MLIR SHA-256: 406b9e1f1014b4411741f69edde6979650b59fa62d581c508c81cdf418881ac4`).
- **Commit**: `test: harden TLA+ acyclicity, SHA-256 provenance check, and real differential tests`

## 2026-12-16 — Task 19: Codify Phase 1 Lessons Learned & Recursive Self-Improvement Gate
- **Changes**:
  - Created append-only `docs/LESSONS_LEARNED.md` recording Phase 1 root causes and mechanized preventions.
  - Hardened `AGENTS.md` (default-deny namespace-wide `Audit.lean` rule, Law 3 typed-AST + `CodegenSoundness.lean` proof rule banning raw MLIR templates, Step 9 Adversarial Retrospective & Gate Hardening, and No Prose-Only Rules / Zero-Warning Policy).
  - Added default-deny uncategorized-namespace rejection to `specs/lean/Titanium/Audit.lean` and `-DwarningAsError=true` / `-Werror` to `tests/run_diff_tests.sh`.
  - Appended Task 19 entry to `PROGRESS.md`.
- **Verification**:
  - `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 with zero warnings across all gates (`44 Kernel (0 axioms), 13 Metatheory, 74 Codegen`, IronTLA `4864` distinct states > 1, `Spec-SHA256` verified, `./build/tlean` & Official `lean` differential checks passed).
- **Commit**: `docs: codify Phase 1 lessons learned, typed-AST codegen rule, default-deny audit, and zero-warning gates`

## 2026-12-16 - Task 20: Ban AI Slop and Em-Dashes in `AGENTS.md`
- **Changes**:
  - Removed all Unicode em-dashes and hype phrasing from `AGENTS.md`, added Law 7 (Direct Technical Writing: No AI Slop, No Em-Dashes), and added the matching prohibition in Section 5.
  - Appended Task 20 entry to `PROGRESS.md`.
- **Verification**: Verified `AGENTS.md` contains zero `U+2014` or `U+2013` characters.
- **Commit**: `docs: ban AI slop and em-dashes in AGENTS.md`

## 2026-12-16 — Task 20: Constructive Kernel Reduction (`Reduce.lean`) & Bidirectional Type Checker (`TypeCheck.lean`)
- **Changes**:
  - Extended `Titanium/Kernel/Env.lean` with `Decl.value : Option Expr := none` and `Env.find`.
  - Created `Titanium/Kernel/Reduce.lean` (`whnf` with β/δ/ζ reduction, `listLevelEqb`, `isDefEq` with η-expansion).
  - Created `Titanium/Kernel/TypeCheck.lean` (`ctxGet`, `ensureSort`, `inferType` for all `Expr` constructors including impredicative `imax` on `forallE`, `checkDecl`).
  - Registered both modules in `Titanium.lean` and `Titanium/Audit.lean`.
  - Appended Task 20 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (38 jobs); `Audit.lean` verified `61 Kernel (0 axioms), 13 Metatheory, 74 Codegen targets (allowlist only, 0 unsafe)`.
- **Commit**: `feat(kernel): add constructive WHNF reduction, definitional equality, and bidirectional type checker`

## 2026-12-16 — Task 21: `ReduceSoundness` & `TypeCheck` Metatheory Proofs
- **Changes**:
  - Created `specs/lean/Titanium/Metatheory/ReduceSoundness.lean` proving `lift_zero`, `whnf_beta_step`, `whnf_zeta_step`, `inferType_sort`, `inferType_forallE_impredicative_prop`, `inferType_poly_id`, `inferType_rejects_non_fn_app`, and `checkDecl_rejects_ill_typed_def` (`Prop : Prop` rejection).
  - Registered `ReduceSoundness` in `Titanium.lean` and `Titanium/Audit.lean`.
  - Appended Task 21 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (40 jobs); `Audit.lean` verified `132 Kernel (0 axioms), 21 Metatheory, 74 Codegen targets (allowlist only, 0 unsafe)`.
- **Commit**: `feat(proof): add ReduceSoundness and TypeCheck metatheory proofs`

## 2026-12-16 — Task 22: `ParallelTypeChecker` TLA+ Concurrency Spec & IronTLA Mutation Check
- **Changes**:
  - Created `specs/tla/ParallelTypeChecker.tla` and `specs/tla/ParallelTypeChecker.cfg` (`NumWorkers = 2, MaxTasks = 3`, diamond DAG `1 -> {}, 2 -> {}, 3 -> {1, 2}`) with invariants `TypeOK`, `NoRaceOnTask`, `DepsCommittedBeforeRun`, `CommittedMatchesState`, and `RunningHasOwner`.
  - Created `specs/tla/ParallelTypeChecker_Mutant.tla` and `.cfg` for negative mutation sanity checking.
  - Appended Task 22 entry to `PROGRESS.md`.
- **Verification**:
  - `[MODEL-CHECKED: IronTLA]` (`IronTLA 0.18.0`, `ParallelTypeChecker.cfg`): 74 total states, 33 distinct states (> 1), diameter 10, 0 errors.
  - Negative mutation (`ParallelTypeChecker_Mutant.cfg`): Caught `Invariant DepsCommittedBeforeRun is violated` (exit 12, 4 total states, 4 distinct states).
- **Commit**: `feat(tla): add ParallelTypeChecker concurrency spec and IronTLA mutation check`

## 2026-12-16 - Task 21: Remove AI Slop and Em-Dashes from `README.md` and `docs/TRUST_MODEL.md`
- **Changes**:
  - Removed all 14 em-dashes and AI-slop/hype phrasing from `README.md` and linked `docs/TRACEABILITY.md` and `docs/LESSONS_LEARNED.md`.
  - Removed all 7 em-dashes from `docs/TRUST_MODEL.md` and updated Section 2 (`Audit.lean`) to describe dynamic namespace-wide scanning.
  - Appended Task 21 entry to `PROGRESS.md`.
- **Verification**: Verified 0 `U+2014` and 0 `U+2013` characters across `AGENTS.md`, `README.md`, `docs/LESSONS_LEARNED.md`, `docs/TRACEABILITY.md`, and `docs/TRUST_MODEL.md`; pushed `main` to `origin`.
- **Commit**: `docs: remove AI slop and em-dashes from README.md and TRUST_MODEL.md`

## 2026-12-16 — Task 23: `Level` AST Compiler, `TypeCheck` MLIR Lowering & Phase 2 Differential Suite
- **Changes**:
  - Extended `Titanium/Codegen/Lower.lean` with `lowerSortType`, `lowerForallSort`, general recursive `Level` AST compiler (`lowerLevelExpr`, `compileLevelFunc`, `compiledLevelExample`), CLI dispatch `argc=1..7`, and 6-file `Spec-SHA256` provenance.
  - Updated `MLIREmitter.lean`, `Main.lean`, and `docs/TRACEABILITY.md`.
  - Extended `Titanium/Metatheory/CodegenSoundness.lean` with `eval_lowerSortType`, `eval_lowerForallSort`, and `eval_compiledLevelExample`.
  - Added `tests/positive/kernel_typecheck.lean`, `tests/negative/ill_typed_app.lean`, and updated `tests/run_diff_tests.sh`.
  - Appended Task 23 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (41 jobs); `Audit.lean` verified `132 Kernel (0 axioms), 24 Metatheory, 79 Codegen targets (allowlist only, 0 unsafe)`.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 7894b08c90903e59a28c27a579d18814171ed7732118b78ebf8628e3caea7c9d`), all 6 `Spec-SHA256` headers verified, zero-warning `mlir-opt`/`opt`/`clang -Werror` build of `build/tlean`.
  - `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` passed all gates (`argc=1..7` -> `0, 0, 3, 0, 1, 1, 0`; Official Lean `4.37.0-rc2` accepted both positive tests with `-DwarningAsError=true` and rejected both negative tests).
- **Commit**: `feat(codegen): add Level AST compiler, TypeCheck MLIR lowering, and Phase 2 differential tests`

## 2026-12-16 - Task 24: Fix Em-Dash in Generated IR Header, Clean .git AppleDouble Files, & Add Law 7 Gate
- **Changes**:
  - Removed macOS AppleDouble `._*` files under `.git/` and verified `git fsck --full` passes with zero warnings.
  - Replaced Unicode em-dash in `specs/lean/Titanium/Codegen/Lower.lean` provenance header with ASCII `-`.
  - Added mechanical Gate 0b (Law 7 Unicode-dash check) and generated-IR Unicode-dash check to `tests/run_diff_tests.sh`.
  - Appended Task 24 entry to `PROGRESS.md`.
- **Verification**:
  - `git fsck --full` exited 0 cleanly.
  - `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 with zero warnings and zero Unicode dashes (`Deterministic MLIR SHA-256: 95932e87b15103d98776bf61c3ce994be474f1b88e155304ab1e2e394ed6cb3c`).
- **Commit**: `chore: fix em-dash in generated IR header, clean .git AppleDouble pack files, and add Law 7 gate`

## 2026-12-16 - Task 25: Universe Level Instantiation, Arity Checks, & Neutral-Head Eta Restriction
- **Changes**:
  - Added `lookupLevelParam` and `Level.subst` in `Titanium/Kernel/Level.lean`, `Expr.substLevels` in `Titanium/Kernel/Expr.lean`, and `Decl.levelParams` in `Titanium/Kernel/Env.lean`.
  - Updated `whnf` and `inferType` (`.const name ls`) to enforce universe parameter arity and instantiate `d.levelParams -> ls` on `d.value` and `d.type`.
  - Restricted eta-expansion in `isDefEq` (`Titanium/Kernel/Reduce.lean`) to neutral heads (`.bvar`, `.const`, `.app`) only; `.lam` vs `.sort`/`.forallE`/`.letE` returns `false` immediately.
  - Added 6 theorems in `Titanium/Metatheory/ReduceSoundness.lean` (`level_subst_nil`, `expr_substLevels_nil`, `isDefEq_lam_sort_false`, `isDefEq_sort_lam_false`, `inferType_const_arity_mismatch`, `inferType_const_level_subst`).
  - Appended Task 25 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (41 jobs); `Audit.lean` verified `146 Kernel (0 axioms), 30 Metatheory, 79 Codegen targets (allowlist only, 0 unsafe)`.
- **Commit**: `feat(kernel): add universe level instantiation, arity checks, and neutral-head eta restriction`

## 2026-12-16 - Task 26: Unbounded Level-to-MLIR Compiler Soundness & Universal `env_can_commit` Proofs
- **Changes**:
  - Refactored `Titanium/Codegen/MLIR.lean` to use disjoint typed SSA registers (`Reg.named`, `Reg.param`, `Reg.tmp`) and structural `evalOpsWith` semantics; updated `Titanium/Codegen/Lower.lean`.
  - Upgraded `Titanium/Metatheory/CodegenSoundness.lean` with universally quantified theorems `eval_lowerEnvCanCommit`, `eval_lowerEnvCanCommit_rejects_any_{dup,self_cycle,missing_dep,cap_overflow}`, `evalOpsWith_append`, `eval_lowerLevelExpr_sound` (over all `l : Level`), and `eval_compileLevelFunc`.
  - Updated `docs/TRACEABILITY.md` and appended Task 26 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (41 jobs, zero warnings); `Audit.lean` verified `146 Kernel (0 axioms), 36 Metatheory, 93 Codegen targets (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct states > 1) and `ParallelTypeChecker` (`33` distinct states > 1) + mutants caught.
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 with zero warnings (`Deterministic MLIR SHA-256: 39e7cdfa5f1b0e8af3bc4f472d1a8e3f934bd14f24c148a28315db8675a08509`).
- **Commit**: `feat(proof): prove unbounded Level-to-MLIR compiler soundness and universal env_can_commit correctness`

## 2026-12-16 - Task 27: Inductive Rules (`Inductive.lean`), Quotient Reduction, & Proof Irrelevance
- **Changes**:
  - Created `specs/lean/Titanium/Kernel/Inductive.lean` (`CtorInfo`, `RecRule`, `RecInfo`, `occursConst`, `isStrictlyPositiveArg`, `isStrictlyPositive`, `allowLargeElim`, `findRecRule`, `reduceRec`, `reduceQuotLift`).
  - Extended `specs/lean/Titanium/Kernel/TypeCheck.lean` with `isPropType` and `isDefEqCtx` (context-aware definitional equality with `Prop` proof irrelevance).
  - Registered `Inductive` in `Titanium.lean` and `Titanium/Audit.lean`.
  - Appended Task 27 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (43 jobs); `Audit.lean` verified `177 Kernel (0 axioms), 36 Metatheory, 93 Codegen targets (allowlist only, 0 unsafe)`.
- **Commit**: `feat(kernel): add Inductive strict positivity, large-elim guard, iota/quotient reduction, and proof irrelevance`

## 2026-12-16 - Task 28: `InductiveSoundness` & Proof-Irrelevance Metatheory Proofs
- **Changes**:
  - Created `specs/lean/Titanium/Metatheory/InductiveSoundness.lean` proving `isStrictlyPositive_accepts_nat_succ`, `isStrictlyPositive_rejects_negative`, `allowLargeElim_type_ind`, `allowLargeElim_false_prop`, `allowLargeElim_into_prop`, `allowLargeElim_rejects_or_into_type`, `isDefEqCtx_proof_irrel`, `isDefEq_distinct_bvars_false`, and `reduceQuotLift_eq`.
  - Registered `InductiveSoundness` in `Titanium.lean` and `Titanium/Audit.lean`.
  - Appended Task 28 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (45 jobs); `Audit.lean` verified `181 Kernel (0 axioms), 45 Metatheory, 93 Codegen targets (allowlist only, 0 unsafe)`.
- **Commit**: `feat(proof): add InductiveSoundness and proof-irrelevance metatheory proofs`

## 2026-12-16 - Task 29: `InductiveKernelSafety` TLA+ Spec & IronTLA Mutation Check
- **Changes**:
  - Created `specs/tla/InductiveKernelSafety.tla` and `.cfg` (`MaxInds = 2`) modeling strict-positivity gating, inductive/ctor/recursor registration order, quotient initialization, and `NoUnsoundLargeElim`.
  - Created `specs/tla/InductiveKernelSafety_Mutant.tla` and `.cfg` for negative mutation sanity checking.
  - Appended Task 29 entry to `PROGRESS.md`.
- **Verification**:
  - `[MODEL-CHECKED: IronTLA]` (`IronTLA 0.18.0`, `InductiveKernelSafety.cfg`): 131 total states, 60 distinct states (> 1), diameter 10, 0 errors.
  - Negative mutation (`InductiveKernelSafety_Mutant.cfg`): Caught `Invariant NoUnsoundLargeElim is violated` (exit 12, 16 total states, 13 distinct states).
- **Commit**: `feat(tla): add InductiveKernelSafety TLA+ spec and IronTLA mutation check`

## 2026-12-16 - Task 30: Verified MLIR Lowering for Inductive Large-Elim, Proof Irrelevance, & Phase 3 Diff Suite
- **Changes**:
  - Added `ori1` (`arith.ori ... : i1`) to `Titanium/Codegen/MLIR.lean`.
  - Added `lowerAllowLargeElim`, `lowerProofIrrelRule`, CLI dispatch `argc=8..9`, and 8-file `Spec-SHA256` provenance in `Lower.lean`, `MLIREmitter.lean`, and `Main.lean`.
  - Proved universal `eval_lowerAllowLargeElim`, `eval_lowerAllowLargeElim_rejects_multi_ctor_prop`, and `eval_lowerProofIrrelRule` in `Titanium/Metatheory/CodegenSoundness.lean`.
  - Added `tests/positive/inductive_and_prop_irrel.lean`, `tests/negative/bad_positivity_and_elim.lean`, `tests/negative/bad_prop_large_elim.lean`, and updated `tests/run_diff_tests.sh` and `docs/TRACEABILITY.md`.
  - Appended Task 30 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (45 jobs, zero warnings); `Audit.lean` verified `181 Kernel (0 axioms), 48 Metatheory, 97 Codegen targets (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct), `ParallelTypeChecker` (`33` distinct), `InductiveKernelSafety` (`60` distinct) + 3 mutants caught.
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 with zero warnings (`Deterministic MLIR SHA-256: 0d71c35e93110fceef476bbeb04890170123a2d2b3c981c86abda6a25c9e0d06`; `./build/tlean` `argc=1..9` -> `0, 0, 3, 0, 1, 1, 0, 1, 0`; Official Lean `4.37.0-rc2` accepted all 3 positive tests with `-DwarningAsError=true` and rejected all 4 negative tests).
- **Commit**: `feat(codegen): add verified MLIR lowering for inductive large-elim, proof irrelevance, and Phase 3 diff tests`


## 2026-12-16 - Task 31: Harden Kernel Semantics (Strict Positivity, Iota/Quot WHNF, Recursive Proof Irrelevance)
- **Changes**:
  - Moved `RecRule`/`RecInfo` to `Titanium/Kernel/Env.lean` and added `recs`, `quotLiftName`, `quotMkName`, `Env.findRec`, and `Env.addRec`.
  - Hardened `Titanium/Kernel/Inductive.lean`: added `isValidIndApp`, rejected negative occurrences inside `.app`/`.lam`/`.letE` in `isStrictlyPositiveArg`, and required `indName` return head in `isStrictlyPositive`.
  - Integrated spine-unwrapping iota-reduction and `Quot.lift` computation (`reduceAppHead`) into `whnf` in `Titanium/Kernel/Reduce.lean`.
  - Replaced `inferType`/`isDefEqCtx` in `Titanium/Kernel/TypeCheck.lean` with structurally-recursive `kernelStep`, wiring recursive `ctx`-aware `isDefEqCtx` (including proof irrelevance) into `inferType` (`.app`, `.letE`) and `checkDecl`.
  - Updated `inferType_forallE_impredicative_prop` in `ReduceSoundness.lean` to `rfl`.
  - Appended Task 31 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (45 jobs, zero warnings); `Audit.lean` verified `136 Kernel (0 axioms), 48 Metatheory, 97 Codegen targets (allowlist only, 0 unsafe)`.
- **Commit**: `feat(kernel): wire recursive proof irrelevance, harden strict positivity, and integrate iota/quotient WHNF`


## 2026-12-16 - Task 32: Metatheory Soundness Proofs for Positivity, Recursive Proof Irrelevance, Iota, & Quotient Lift
- **Changes**:
  - Added 11 `[PROVED: Lean 4]` theorems in `Titanium/Metatheory/InductiveSoundness.lean`:
    - `isStrictlyPositive_rejects_nested_app_negative`, `isStrictlyPositive_rejects_bad_return_sort`, `isStrictlyPositive_rejects_wrong_return_ind`, `isStrictlyPositive_accepts_indexed_app`
    - `isDefEqCtx_proof_irrel_under_app`, `isDefEqCtx_proof_irrel_under_lam`
    - `inferType_app_uses_proof_irrel`, `inferType_app_rejects_type_irrel`
    - `whnf_iota_nat_rec_zero`, `whnf_iota_nat_rec_succ`, `whnf_quot_lift_mk`
  - Appended Task 32 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (45 jobs, zero warnings); `Audit.lean` verified `136 Kernel (0 axioms), 59 Metatheory, 97 Codegen targets (allowlist only, 0 unsafe)`.
- **Commit**: `feat(proof): add metatheory proofs for strict positivity, recursive proof irrelevance, iota, and quotient reduction`


## 2026-12-16 - Task 33: Close Codegen Axiom Audit & Provenance Gaps, Align Docs, & Verify All SDD Gates
- **Changes**:
  - Added `specs/lean/Titanium/Kernel/Expr.lean` (`exprSpec`) to `Spec-SHA256` provenance in `Lower.lean`, `MLIREmitter.lean`, and `Main.lean` (9 spec files total).
  - Updated `specs/lean/Titanium/Audit.lean` to enforce 0 axioms on all `Titanium.Codegen.*` lowering/AST declarations outside `codegenStdlibBoundary` (with `.eq_def` filtered in `isCompilerAux`).
  - Added `Spec-SHA256` completeness verification for all `specs/lean/Titanium/Kernel/*.lean` and non-mutant `specs/tla/*.tla` files in `tests/run_diff_tests.sh`.
  - Updated `AGENTS.md`, `docs/TRUST_MODEL.md`, `docs/TRACEABILITY.md`, and appended Phase 3 Retrospective (lessons 5-6) to `docs/LESSONS_LEARNED.md`.
  - Cleaned macOS `._*` AppleDouble files under `.git/` (`git fsck --full` passed).
  - Appended Task 33 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (45 jobs, zero warnings); `Audit.lean` verified `131 Kernel (0 axioms), 59 Metatheory, 65 Codegen lowering (0 axioms), 27 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct, `30017` generated, depth `17`), `ParallelTypeChecker` (`33` distinct, `74` generated, depth `10`), `InductiveKernelSafety` (`60` distinct, `131` generated, depth `10`) + 3 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 with zero warnings (`Deterministic MLIR SHA-256: 91cd189e81c9c6ab76a5c210e19a755d4327f294d4a291a1da9926f8735f3a32`, 9/9 `Spec-SHA256` headers verified, `./build/tlean` `argc=1..9` -> `0, 0, 3, 0, 1, 1, 0, 1, 0`, Official Lean `4.37.0-rc2` accepted 3 positive tests with `-DwarningAsError=true` and rejected 4 negative tests).
- **Commit**: `chore(audit): enforce 0-axiom codegen lowering, Expr.lean provenance completeness, and aligned trust docs`


## 2026-12-16 - Task 34: Kernel Scoping/Validation, Dead-Stub Cleanup, & Audit Tightening
- **Changes**:
  - Added constructive `natInList`, `natListUnique`, `Level.paramsIn` (`Level.lean`) and `listLevelParamsIn`, `Expr.levelParamsIn`, `Expr.constsIn` (`Expr.lean`).
  - Replaced unvalidated `Env.addRec` with `Env.addRecChecked` (`Env.lean`) and added `addInductive` (`Inductive.lean`), removing unused `reduceRec`/`reduceQuotLift` stubs.
  - Added `Quot.lift` (`ls.length == 2`) and `Quot.mk` (`mLs.length == 1`) universe arity checks in `reduceAppHead` (`Reduce.lean`) and removed duplicate `isDefEq` (now aliased in `TypeCheck.lean`).
  - Hardened `checkDecl` (`TypeCheck.lean`) for unique `levelParams`, declared `.param`s, and `deps` coverage of `.const` references; added `isSortOrForall` fast-path in `kernelStep`.
  - Tightened `Audit.lean` to import `Titanium.Codegen.Main`, check `isUnsafe` before `isCompilerAux` (excluding only `.ctorIdx._impl`), and audit `main`.
  - Added 7 `[PROVED: Lean 4]` theorems in `InductiveSoundness.lean` (`whnf_quot_lift_bad_arity`, `checkDecl_rejects_*`, `addInductive_*`).
  - Appended Task 34 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (44 jobs, zero warnings); `Audit.lean` verified `138 Kernel (0 axioms), 65 Metatheory, 65 Codegen lowering (0 axioms), 28 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `feat(kernel): validate Env.addRecChecked/addInductive/checkDecl scoping and tighten Audit.lean`


## 2026-12-16 - Task 35: Formal Kernel Check Bytecode Spec (`Bytecode.lean`) & Unbounded Soundness Proofs
- **Changes**:
  - Created `specs/lean/Titanium/Kernel/Bytecode.lean` (0 axioms): fixed-width 2-byte `(opcode, arg)` instruction set (`halt`, `push`, `levelSucc`, `levelMax`, `levelIMax`, `envCanCommit`, `indLargeElim`, `proofIrrel`, `assertEq`), constructive `natBitAnd`, `stepBytecode`, `runBytesFrom`, `runBytecodeBytes`, `compileLevelToBytecode`, and 6 positive/adversarial negative test programs.
  - Created `specs/lean/Titanium/Metatheory/BytecodeSoundness.lean`: proved all 6 test programs and the unbounded `compileLevelToBytecode_sound` compiler-correctness theorem over arbitrary `Level` ASTs.
  - Imported `Bytecode` and `BytecodeSoundness` in `Titanium.lean` and `Audit.lean`.
  - Appended Task 35 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (48 jobs, zero warnings); `Audit.lean` verified `205 Kernel (0 axioms), 80 Metatheory, 65 Codegen lowering (0 axioms), 28 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `feat(kernel): add formal 0-axiom kernel check bytecode VM spec and unbounded compiler soundness`


## 2026-12-16 - Task 36: Typed MLIR Control-Flow & Buffer AST (`scf.while`/`memref`) + Lowered Native Bytecode VM
- **Changes**:
  - Extended `Titanium/Codegen/MLIR.lean` with `.slt`, `Reg.proj`, `ExternDecl`, `subi64`, `callExternI32`, `extsi32to64`, `bufAlloca`, `bufLoad`, `bufStore`, `MLIRStmt.whileI64`, and bounded stateful semantics (`evalFuncStateful`).
  - Added `lowerBytecodeVM` (`@tlean_run_bytecode() -> i64` over `memref<257xi64>` + `scf.while` + `@getchar()`), `bc_guard` dispatch (`argc=10`) in `lowerMainCLI`, and 10-spec `Spec-SHA256` provenance in `Lower.lean`, `MLIREmitter.lean`, and `Main.lean`.
  - Updated `codegenStdlibBoundary` in `Audit.lean` for stateful evaluator helpers while keeping `MLIRStmt`, `MLIROp`, and `lowerBytecodeVM` strictly 0-axiom.
  - Added 5 `[PROVED: Lean 4]` theorems in `CodegenSoundness.lean` (`eval_lowerBytecodeVM_{empty_eof,validPushHalt,rejectBadOpcode,rejectTruncatedEOF,rejectStackUnderflow}`).
  - Appended Task 36 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (48 jobs, zero warnings); `Audit.lean` verified `205 Kernel (0 axioms), 85 Metatheory, 90 Codegen lowering (0 axioms), 46 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `feat(codegen): add scf.while/memref typed MLIR AST and verified lowerBytecodeVM`


## 2026-12-16 - Task 37: Shared-Input `.tkbc` Differential Testing, LLVM 23 `scf`/`memref` Lowering, & Full Gate Pass
- **Changes**:
  - Updated `Titanium/Codegen/Main.lean` to emit and self-verify 6 spec-generated `.tkbc` binary test files (`generated/tests/*.tkbc`) alongside `generated/tlean_kernel.mlir`.
  - Updated `tests/run_diff_tests.sh` Gate 5 (`--convert-scf-to-cf --convert-cf-to-llvm --convert-arith-to-llvm --finalize-memref-to-llvm --convert-func-to-llvm --reconcile-unrealized-casts`) and Gate 7 (shared-input `.tkbc` stdin differential tests on `./build/tlean`).
  - Updated `docs/TRACEABILITY.md` and appended Phase 4 Retrospective (lessons 7-8) to `docs/LESSONS_LEARNED.md`.
  - Cleaned macOS `._*` AppleDouble files under `.git/` (`git fsck --full` passed).
  - Appended Task 37 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (49 jobs, zero warnings); `Audit.lean` verified `205 Kernel (0 axioms), 85 Metatheory, 90 Codegen lowering (0 axioms), 46 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct, `30017` generated, depth `17`), `ParallelTypeChecker` (`33` distinct, `74` generated, depth `10`), `InductiveKernelSafety` (`60` distinct, `131` generated, depth `10`) + 3 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 with zero warnings (`Deterministic MLIR SHA-256: a48a9000464f8966400834cc75215a72367e877a623c57db042f2ef5f0f0d90b`, 10/10 `Spec-SHA256` headers verified, `./build/tlean` `argc=1..9` -> `0, 0, 3, 0, 1, 1, 0, 1, 0`, `./build/tlean` `.tkbc` stdin -> `0, 0, 0, 1, 1, 1`, Official Lean `4.37.0-rc2` accepted 3 positive tests with `-DwarningAsError=true` and rejected 4 negative tests).
- **Commit**: `feat(tests): emit spec-verified .tkbc files, lower scf/memref via LLVM 23, and pass shared-input diff tests`


## 2026-12-16 - Task 38: Phase 4 Soundness Tightening (64-Bit `evalPredInt`, `callFuel`, Clean Sink `256`, Single-Step Proofs)
- **Changes**:
  - Updated `evalPredInt` `.ugt`/`.ult` in `Titanium/Codegen/MLIR.lean` to use `intToU64Nat` (64-bit two's-complement mod `2^64`, matching LLVM `icmp ugt`/`ult` on `-1`).
  - Added `callFuel` threading in `evalOpsStateful`/`evalFuncStatefulFuel` while keeping pure `g.stmts.isEmpty` callees free of `stdin` threading.
  - Updated `natBitAnd` in `Titanium/Kernel/Bytecode.lean` to 64 bits (`natBitAndAux 64`) with early zero-termination.
  - Extracted `lowerBytecodeStepOps` and added `actual_wval := selectI64 (R "do_write") (R "wval") (R "c0")` in `Lower.lean` so sink slot `256` remains `0`.
  - Updated `Audit.lean` `codegenStdlibBoundary` and proved `evalPredInt_ult_neg_one`, `eval_lowerBytecodeStep_eof`, `eval_lowerBytecodeStep_halt`, and `eval_lowerBytecodeStep_push` in `CodegenSoundness.lean`.
  - Appended Task 38 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (49 jobs, zero warnings); `Audit.lean` verified `205 Kernel (0 axioms), 89 Metatheory, 91 Codegen lowering (0 axioms), 49 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `fix(codegen): align 64-bit unsigned evalPredInt, preserve sink slot 256, and prove lowerBytecodeStepOps`


## 2026-12-16 - Task 39: Flat `Expr` Arena Spec (`ExprArena.lean`), Kernel Correspondence Proofs, & `ExprArenaSafety.tla`
- **Changes**:
  - Created `specs/lean/Titanium/Kernel/ExprArena.lean` (0 axioms): flat `ArenaNode` pool (`Sort`, `BVar`, `App`, `Lam`, `ForallE`, `LetE`), `arenaDecode`, 4-byte `TEBC v1` instruction set (`halt`, `allocNode`, `allocLet`, `pushCtx`, `popCtx`, `checkWhnf`, `checkType`), `stepArena`, `runArenaFrom`, `runArenaBytes`, and 7 positive/adversarial negative test programs.
  - Created `specs/lean/Titanium/Metatheory/ExprArenaSoundness.lean`: proved all 7 `.tebc` test programs and correspondence theorems (`exprArena_betaId_corresponds_to_kernel`, `exprArena_zetaLet_corresponds_to_kernel`) linking `arenaDecode` directly to `whnf` and `inferType`.
  - Created `specs/tla/ExprArenaSafety.{tla,cfg}` (`MaxNodes = 4, MaxCtx = 2`) and `specs/tla/ExprArenaSafety_Mutant.{tla,cfg}`.
  - Imported `ExprArena` and `ExprArenaSoundness` in `Titanium.lean` and `Audit.lean`.
  - Appended Task 39 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (53 jobs, zero warnings); `Audit.lean` verified `249 Kernel (0 axioms), 98 Metatheory, 91 Codegen lowering (0 axioms), 49 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `ExprArenaSafety.tla` (`1470` generated, `680` distinct states > 1, depth `8`, 0 errors); `ExprArenaSafety_Mutant.tla` caught.
- **Commit**: `feat(kernel): add flat 0-axiom ExprArena WHNF/typecheck spec, correspondence proofs, and ExprArenaSafety TLA+`


## 2026-12-16 - Task 40: Lower `lowerExprArenaChecker` (`@tlean_check_expr_arena`) to MLIR + Soundness Proofs
- **Changes**:
  - Added strict-forcing `strictStore` in `Titanium/Codegen/MLIR.lean` to prevent call-by-name thunk blowup during kernel reduction.
  - Added `lowerExprArenaStepOps` and `lowerExprArenaChecker` (`@tlean_check_expr_arena() -> i64` over `memref<257xi64>` node/type/whnf/ctx arrays with sink slot `256` clamped to `0`), guarded `argc=11` dispatch (`arena_guard`) in `lowerMainCLI`, and 12-spec `Spec-SHA256` provenance in `Lower.lean`, `MLIREmitter.lean`, and `Main.lean`.
  - Added 6 `[PROVED: Lean 4]` theorems in `CodegenSoundness.lean` (`eval_lowerExprArenaChecker_{empty_eof,rejectBadOpcode,validSort0,rejectUnboundBVar}` and `eval_lowerExprArenaStep_{allocSort0,checkTypeOOB}`).
  - Appended Task 40 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (53 jobs, zero warnings); `Audit.lean` verified `249 Kernel (0 axioms), 104 Metatheory, 93 Codegen lowering (0 axioms), 49 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `feat(codegen): lower flat ExprArena checker to MLIR scf.while/memref with strict-forced soundness proofs`


## 2026-12-16 - Task 41: Shared-Input `.tebc` ExprArena Differential Tests, Docs, & Full Gate Verification
- **Changes**:
  - Updated `Titanium/Codegen/Main.lean` to emit and self-verify 7 spec-generated `.tebc` files (`generated/tests/arena_*.tebc`).
  - Updated `tests/run_diff_tests.sh` Gate 3 (`ExprArenaSafety` + `ExprArenaSafety_Mutant`) and Gate 7 (shared-input `.tebc` stdin checks on `./build/tlean` via `argc=11`).
  - Updated `docs/TRACEABILITY.md` and appended Phase 5 Retrospective (lesson 9) to `docs/LESSONS_LEARNED.md`.
  - Restored `specs/tla/InductiveKernelSafety.cfg` after transient filesystem I/O error and cleaned AppleDouble `._*` files.
  - Appended Task 41 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (59 jobs, zero warnings); `Audit.lean` verified `249 Kernel (0 axioms), 104 Metatheory, 93 Codegen lowering (0 axioms), 49 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct, `30017` generated, depth `17`), `ParallelTypeChecker` (`33` distinct, `74` generated, depth `10`), `InductiveKernelSafety` (`60` distinct, `131` generated, depth `10`), `ExprArenaSafety` (`680` distinct, `1470` generated, depth `8`) + 4 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 with zero warnings (`Deterministic MLIR SHA-256: 1ab375062f46ea701a105bade99740dfaf8db29a6095a49d4f7de9b578a62a6e`, 12/12 `Spec-SHA256` headers verified, `./build/tlean` `argc=1..9` -> `0, 0, 3, 0, 1, 1, 0, 1, 0`, `.tkbc` stdin -> `0, 0, 0, 1, 1, 1`, `.tebc` stdin -> `0, 0, 0, 0, 1, 1, 1`, Official Lean `4.37.0-rc2` accepted 3 positive tests with `-DwarningAsError=true` and rejected 4 negative tests).
- **Commit**: `feat(tests): emit spec-verified .tebc ExprArena tests and verify all Phase 5 SDD gates`



## 2026-12-16 - Task 42: Harden `ExprArena` Scope-Tree Soundness, WHNF Domain Matching, & `Const` Table
- **Changes**:
  - Updated `specs/lean/Titanium/Kernel/ExprArena.lean`: added `scope` tracking on `ArenaNode`, `curScope`/`nextScope`/`ctxScopes`/`scopeParents`/`scopeDoms`/`consts` to `ExprArenaState`, `scopeAccessible`, `bodyScopeValid`, `domMatchesType`, `typeSummaryOfNode` (resolving `ForallE` codomains and WHNF `Sort u`), `Const` (`tag = 2`) & `commitConst` (`op = 7`), closed-scope enforcement on `checkWhnf`/`checkType`/`commitConst`, and 4 new test programs (`progArenaWhnfDomBeta`, `progArenaConstApp`, `progArenaRejectBinderForge`, `progArenaRejectEscapedBVar`).
  - Updated `specs/lean/Titanium/Metatheory/ExprArenaSoundness.lean`: proved all 4 new `.tebc` programs and `exprArena_constApp_corresponds_to_kernel`.
  - Appended Task 42 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (59 jobs, zero warnings); `Audit.lean` verified `266 Kernel (0 axioms), 109 Metatheory, 93 Codegen lowering (0 axioms), 49 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `fix(kernel): enforce ExprArena binder scope tree, WHNF domain matching, and Const table`


## 2026-12-16 - Task 43: Fix `.andi64` Two's-Complement Semantics & Lower Upgraded `ExprArena` to MLIR
- **Changes**:
  - Updated `evalOpsStatefulWith` `.andi64` in `specs/lean/Titanium/Codegen/MLIR.lean` to use 64-bit two's-complement `intToU64Nat`.
  - Parameterized `lowerExprArenaStepOpsWith (readByteOp : Reg -> MLIROp)` and updated `lowerExprArenaStepOps` / `lowerExprArenaChecker` in `specs/lean/Titanium/Codegen/Lower.lean` with `n_c`, `n_sc`, `ctx_sc`, `sc_par`, `sc_dom`, `const_ty`, scope-tree accessibility/binder checks, WHNF domain matching, `Const` (`tag = 2`) & `commitConst` (`op = 7`), and closed-scope checks on `op = 5, 6, 7`.
  - Added `evalOpsStateful_andi64_neg_one`, `eval_lowerExprArenaChecker_rejectEscapedBVar`, and `eval_lowerExprArenaStep_rejectBinderForge` in `specs/lean/Titanium/Metatheory/CodegenSoundness.lean`.
  - Appended Task 43 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (59 jobs, zero warnings); `Audit.lean` verified `266 Kernel (0 axioms), 109 Metatheory, 94 Codegen lowering (0 axioms), 49 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct), `ParallelTypeChecker` (`33` distinct), `InductiveKernelSafety` (`60` distinct), `ExprArenaSafety` (`680` distinct) + 4 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 (`Deterministic MLIR SHA-256: 04545d383e9e7fbbaca776c76a7511f8fb4064ee8a42fcc72b5a8e32ae97107a`, 12/12 `Spec-SHA256` headers verified, all `argc=1..9`, `.tkbc`, `.tebc`, and Lean 4 diff suites passed).
- **Commit**: `feat(codegen): fix andi64 two's-complement and lower scope-tree/Const ExprArena to MLIR`


## 2026-12-16 - Task 44: Upgrade `ExprArenaSafety.tla` (and Mutant) with Scope Tree, `BinderScopeSound`, & `ClosedConsts`
- **Changes**:
  - Upgraded `specs/tla/ExprArenaSafety.tla` and `.cfg` (`MaxNodes = 3, MaxScopes = 2, MaxConsts = 1`) with scope-tree allocation (`PushCtx`/`PopCtx`/`AllocBinder`), `CommitConst`, and invariants `ScopeTreeAcyclic`, `BinderScopeSound`, and `ClosedConsts`.
  - Upgraded `specs/tla/ExprArenaSafety_Mutant.tla` and `.cfg` to inject a forged binder (`scopeDom[nodeScope[body]] != child1`) violating `BinderScopeSound`.
  - Appended Task 44 entry to `PROGRESS.md`.
- **Verification**:
  - `[MODEL-CHECKED: IronTLA]` (`IronTLA 0.18.0`, `ExprArenaSafety.cfg`): `41847` generated, `22522` distinct states (> 1), depth `10`, 0 errors (`52.872 ms` GPU).
  - Negative mutation (`ExprArenaSafety_Mutant.cfg`): Caught `BinderScopeSound` violation as expected.
  - `[PROVED: Lean 4]` `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 (`Deterministic MLIR SHA-256: 7148e3a4160a6b8358f98a91e5ba8ccada03b5c47c361f05671d24c08a583986`).
- **Commit**: `feat(tla): upgrade ExprArenaSafety with scope tree, BinderScopeSound, and ClosedConsts`


## 2026-12-16 - Task 45: Phase 6 Real Drop-In CLI (`--version`, `--check-tebc`, `--check-tkbc`) via `!llvm.ptr` & `scf.if`
- **Changes**:
  - Extended `specs/lean/Titanium/Codegen/MLIR.lean` with `MLIRType.{i8,ptr}`, `GlobalStr`, pointer/extern `MLIROp`s (`addrOf`, `nullPtr`, `ptrEq`, `ptrNe`, `gepPtr`, `loadPtr`, `callExtern`), and `MLIRStmt.ifI64` (nested `scf.if` printer and evaluator).
  - Parameterized `lowerBytecodeStepOpsWith` and added `lowerBytecodeFileVM`, `lowerExprArenaFileChecker` (`@fopen`/`@fgetc`/`@fclose`), and real `argv` flag dispatch in `lowerMainCLI` (`--version`, `--check-tebc <file>`, `--check-tkbc <file>`, preserving `argc=1..11` compatibility) in `specs/lean/Titanium/Codegen/Lower.lean`.
  - Added `evalStmtStateful_ifI64_true` and `evalStmtStateful_ifI64_false` in `specs/lean/Titanium/Metatheory/CodegenSoundness.lean`.
  - Appended Task 45 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (59 jobs, zero warnings); `Audit.lean` passed namespace-wide 0-axiom check on Kernel & Codegen lowering.
  - `[MODEL-CHECKED: IronTLA]`: All 4 TLA+ specs (`KernelEnvLifecycle` `4864`, `ParallelTypeChecker` `33`, `InductiveKernelSafety` `60`, `ExprArenaSafety` `22522`) + 4 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 (`Deterministic MLIR SHA-256: 5acc0a5b0601f170743d3eee5f55ac419a5cdcb0641a7b90e2df0c3716defde3`); `./build/tlean --version` printed `TitaniumLEAN (tlean) 0.1.0 (Lean 4.37.0-rc2 compatible)` (`0`), `./build/tlean --check-tebc generated/tests/arena_sort0.tebc` exited `0`, and missing file exited `2`.
- **Commit**: `feat(cli): add typed llvm.ptr, scf.if, --version, and file-checking --check-tebc/--check-tkbc`


## 2026-12-16 - Task 46: Wire New `.tebc` Tests, Real CLI Differential Checks, & Docs (`TRACEABILITY.md`, `LESSONS_LEARNED.md`)
- **Changes**:
  - Updated `specs/lean/Titanium/Codegen/Main.lean` to emit and self-verify 4 new `.tebc` tests (`arena_whnf_dom_beta.tebc`, `arena_const_app.tebc`, `arena_reject_binder_forge.tebc`, `arena_reject_escaped_bvar.tebc`).
  - Updated `tests/run_diff_tests.sh` Gate 7 with the 4 new `.tebc` stdin checks (`argc=11`), `./build/tlean --version`, `./build/tlean --check-tebc <file>` (all 11 `.tebc` files + missing file exit `2`), and `./build/tlean --check-tkbc <file>` (all 6 `.tkbc` files + missing file exit `2`).
  - Updated `docs/TRACEABILITY.md` and appended Phase 6 Retrospective (lesson 10) to `docs/LESSONS_LEARNED.md`.
  - Appended Task 46 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (59 jobs, zero warnings); `Audit.lean` verified `266 Kernel (0 axioms), 114 Metatheory, 118 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct, `30017` generated, depth `17`), `ParallelTypeChecker` (`33` distinct, `74` generated, depth `10`), `InductiveKernelSafety` (`60` distinct, `131` generated, depth `10`), `ExprArenaSafety` (`22522` distinct, `41847` generated, depth `10`) + 4 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 (`Deterministic MLIR SHA-256: 5acc0a5b0601f170743d3eee5f55ac419a5cdcb0641a7b90e2df0c3716defde3`, 12/12 `Spec-SHA256` headers verified, `./build/tlean --version` -> `TitaniumLEAN (tlean) 0.1.0 (Lean 4.37.0-rc2 compatible)`, `--check-tebc` `0,0,0,0,0,0,1,1,1,1,1` + missing `2`, `--check-tkbc` `0,0,0,1,1,1` + missing `2`).
- **Commit**: `feat(tests): wire scope-tree/Const .tebc tests, CLI file-I/O diff checks, and Phase 6 docs`


## 2026-12-16 - Task 47: Canonical Type-Node Representation in `ExprArena.lean` & `ExprArenaSoundness.lean`
- **Changes**:
  - Replaced lossy `(tyTag, tyA, tyB, tyC)` flattening in `specs/lean/Titanium/Kernel/ExprArena.lean` with canonical `(tyKind, tyVal, tyCodKind, tyCodVal)` (`0` = `Sort`, `1` = `NodeRef`, `2` = `LamPi`), added `typeOfTypeNode`, `nodeShallowEq`, `domMatchesType` (handling higher-order `ForallE` vs `LamPi`/`NodeRef`), `BVar 0` codomain substitution in `App` and `LetE`, closed-codomain checks, and `checkType` support for `Sort`/`ForallE`/`NodeRef`.
  - Added 5 new test programs (`progArenaCurriedConst`, `progArenaRejectCurriedForge`, `progArenaHigherOrder`, `progArenaRejectHigherOrderMismatch`, `progArenaDepApp`).
  - Proved all 5 programs and `exprArena_{curriedConst,depApp}_corresponds_to_kernel` in `specs/lean/Titanium/Metatheory/ExprArenaSoundness.lean`.
  - Appended Task 47 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (59 jobs, zero warnings); `Audit.lean` verified `273 Kernel (0 axioms), 121 Metatheory, 118 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `fix(kernel): replace ExprArena type flattening with canonical TypeRef for curried/HO/dep soundness`


## 2026-12-16 - Task 48: Lower Canonical Type-Node `ExprArena` to MLIR, Step Proofs, & 16 `.tebc` Tests
- **Changes**:
  - Updated `specs/lean/Titanium/Codegen/Lower.lean`: added `emitNodeEqOps` and `emitDomMatchesOps` (0-axiom, pure `i1` boolean multiplexing shared between `App` and `LetE`), loaded `b_tc` from `t_c`, lowered canonical `(tyKind, tyVal, tyCodKind, tyCodVal)` into `t_tag..t_c`, `BVar 0` codomain substitution, closed-codomain enforcement, and canonical `checkType`.
  - Updated `specs/lean/Titanium/Metatheory/CodegenSoundness.lean`: added `eval_lowerExprArenaStep_{rejectEscapedBVar,commitConst,allocConst,rejectHigherOrderMismatch}` (`0` axioms).
  - Updated `specs/lean/Titanium/Codegen/Main.lean` and `tests/run_diff_tests.sh` to emit, self-verify, and diff-test all 16 `.tebc` files via both stdin (`argc=11`) and `--check-tebc <file>`.
  - Appended Task 48 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (59 jobs, zero warnings); `Audit.lean` verified `273 Kernel (0 axioms), 124 Metatheory, 118 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct), `ParallelTypeChecker` (`33` distinct), `InductiveKernelSafety` (`60` distinct), `ExprArenaSafety` (`22522` distinct) + 4 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 (`Deterministic MLIR SHA-256: 033fe298f4b274b00187bc84cf61ebef4752f5a2678f05bf11bc07141ea8a9e7`, `16/16` `.tebc` stdin + `--check-tebc` matched Lean 4 `ExprArena.runArenaBytes`).
- **Commit**: `feat(codegen): lower canonical TypeRef ExprArena to MLIR and verify 16 .tebc differential tests`


## 2026-12-17 - Task 49: Verified 0-Axiom `lean4export` Frontend (`Titanium/Frontend/Export.lean` & `ExportSoundness.lean`)
- **Changes**:
  - Created `specs/lean/Titanium/Frontend/Export.lean` (strictly 0-axiom constructive `List Char` parser & translator supporting `#NS`, `#US`, `#UM`, `#UIM`, `#ES`, `#EV`, `#EC`, `#EA`, `#EL`, `#EP`, `#EZ`, `#AX`, `#DEF`, `checkExportChars` delegating to trusted kernel `checkDecl`, and `compileExportCharsToTeBc` targeting `TEBC` `ExprArena`).
  - Created `specs/lean/Titanium/Metatheory/ExportSoundness.lean`: proved `checkExportText_{validPropId,validUnivDef,rejectIllTypedDef,rejectUnboundBVar}` and `compileExportToTeBc_validPropId_passes_arena`.
  - Updated `specs/lean/Titanium/Audit.lean` with an explicit `Titanium.Frontend.` 0-axiom / 0-`unsafe` check, and registered both modules in `specs/lean/Titanium.lean`.
  - Appended Task 49 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (63 jobs, zero warnings); `Audit.lean` verified `273 Kernel (0 axioms), 9 Frontend (0 axioms), 132 Metatheory, 118 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `feat(frontend): add 0-axiom lean4export parser, kernel checker bridge, and ExportSoundness proofs`


## 2026-12-17 - Task 50: Native MLIR `lean4export` Text Checker (`--check-export <file>`)
- **Changes**:
  - Added `lowerExportStepOpsWith` and `lowerExportFileChecker` (`@tlean_check_export_file(%path: !llvm.ptr) -> i64`, 0 axioms) in `specs/lean/Titanium/Codegen/Lower.lean`: ASCII `scf.while` state machine over `@fopen`/`@fgetc`/`@fclose` parsing version headers, `#NS`, `#US`, `#UM`, `#UIM`, `#ES`, `#EC`, `#EP`, `#EA`, `#AX`, and `#DEF` (reusing `@tlean_tc_sort_type`, `@tlean_level_max`, `@tlean_level_imax`), fail-closed on unsupported tags, duplicate defs, OOB IDs, unbound `#EC`, or type mismatches.
  - Wired `--check-export <file>` into `lowerMainCLI` (`argc == 3`) and registered `str_flag_check_export` + `lowerExportFileChecker` in `buildKernelModule`.
  - Added `eval_lowerExportStep_rejectDefMismatch` in `specs/lean/Titanium/Metatheory/CodegenSoundness.lean`.
  - Appended Task 50 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (63 jobs, zero warnings); `Audit.lean` verified `273 Kernel (0 axioms), 9 Frontend (0 axioms), 132 Metatheory, 119 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct), `ParallelTypeChecker` (`33` distinct), `InductiveKernelSafety` (`60` distinct), `ExprArenaSafety` (`22522` distinct) + 4 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 (`Deterministic MLIR SHA-256: 2223fe9138595998f0f37051f1dc912b5af44a517cd31faf234c22d696bb8eb1`).
- **Commit**: `feat(cli): lower native MLIR lean4export ASCII checker (--check-export) with CodegenSoundness proof`


## 2026-12-17 - Task 51: `.export` Differential Fixtures, End-to-End CLI Checks, & Docs (`TRACEABILITY.md`, `LESSONS_LEARNED.md`)
- **Changes**:
  - Created 4 `tests/export/*.export` fixtures (`valid_univ_def.export`, `valid_const_app.export`, `reject_ill_typed_def.export`, `reject_unbound_const.export`).
  - Updated `specs/lean/Titanium/Codegen/Main.lean` to compile `Frontend.Export.exportValidPropId` to `generated/tests/export_prop_id.tebc` and self-verify it against `ExprArena.runArenaBytes`.
  - Updated `tests/run_diff_tests.sh` Gate 7 with `--check-tebc generated/tests/export_prop_id.tebc` (`0`) and `--check-export` checks on all 4 `.export` fixtures (`0, 0, 1, 1`) plus missing file (`2`).
  - Updated `docs/TRACEABILITY.md` and appended Phase 6b Retrospective (lesson 11) to `docs/LESSONS_LEARNED.md`.
  - Appended Task 51 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (64 jobs, zero warnings); `Audit.lean` verified `273 Kernel (0 axioms), 9 Frontend (0 axioms), 133 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct, `30017` generated, depth `17`), `ParallelTypeChecker` (`33` distinct, `74` generated, depth `10`), `InductiveKernelSafety` (`60` distinct, `131` generated, depth `10`), `ExprArenaSafety` (`22522` distinct, `41847` generated, depth `10`) + 4 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 (`Deterministic MLIR SHA-256: 2223fe9138595998f0f37051f1dc912b5af44a517cd31faf234c22d696bb8eb1`, `16/16` `.tebc`, `export_prop_id.tebc`, `6/6` `.tkbc`, `--check-export` `0,0,1,1` + missing=`2`, Official Lean `4.37.0-rc2` 3 positive / 4 negative tests).
- **Commit**: `feat(tests): add lean4export differential fixtures, Frontend->TEBC check, and Phase 6b docs`


## 2026-12-17 - Task 52: Add `op = 8: checkHasType` to `ExprArena` & Harden `Frontend.Export`
- **Changes**:
  - Updated `specs/lean/Titanium/Kernel/ExprArena.lean` (0 axioms): added `ArenaInstr.checkHasType` (`op = 8`) verifying closed `tyNode` (`tyKind == 0`) matches `valNode` via `domMatchesType`, plus `progArenaCheckHasType` (`0`) and `progArenaRejectCheckHasType` (`1`).
  - Updated `specs/lean/Titanium/Metatheory/ExprArenaSoundness.lean`: proved `runArena_progArenaCheckHasType` and `runArena_progArenaRejectCheckHasType`.
  - Updated `specs/lean/Titanium/Frontend/Export.lean` (0 axioms): enforced write-once `levels`/`exprs` (protecting level `0`), duplicate `#AX`/`#DEF` rejection, strict line-1 version-token checks, bare-integer line rejection, `nid -> constIdx` remapping in `compileExprToArena`/`compileDeclsToTeBc`, and `#DEF` `checkHasType` emission.
  - Updated `specs/lean/Titanium/Metatheory/ExportSoundness.lean`: proved `compileExportToTeBc_validConstApp_passes_arena`, `compileExportToTeBc_rejectIllTypedDef_fails_arena`, and 4 negative parser theorems (`rejectOverwriteExpr`, `rejectOverwriteLevel`, `rejectDotBypassAfterLine1`, `rejectBareIntLine`).
  - Appended Task 52 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (64 jobs, zero warnings); `Audit.lean` verified `276 Kernel (0 axioms), 11 Frontend (0 axioms), 140 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `feat(kernel,frontend): add checkHasType (op 8) to ExprArena and harden Export.lean parser/compiler`


## 2026-12-17 - Task 53: Split `CodegenSoundness.lean` into Parallel Soundness Modules
- **Changes**:
  - Split `specs/lean/Titanium/Metatheory/CodegenSoundness.lean` into 3 parallel-compiled modules:
    - `CodegenSoundness.lean` (pure function proofs + `BytecodeVMProofs`)
    - `CodegenArenaSoundness.lean` (`ExprArenaVMProofs` + `evalStmtStateful_ifI64_*`)
    - `CodegenExportSoundness.lean` (`eval_lowerExportStep_*` proofs)
  - Registered `CodegenArenaSoundness` and `CodegenExportSoundness` in `specs/lean/Titanium.lean` and `specs/lean/Titanium/Audit.lean`.
  - Appended Task 53 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (68 jobs, zero warnings); `Audit.lean` verified `276 Kernel (0 axioms), 11 Frontend (0 axioms), 140 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `refactor(metatheory): split CodegenSoundness into Core/Bytecode, Arena, and Export soundness modules`


## 2026-12-17 - Task 54: Lower `op = 8: checkHasType` & Harden `lowerExportFileChecker` (`#EV`/`#EL`/`#EZ`, Write-Once, OOB)
- **Changes**:
  - Updated `specs/lean/Titanium/Codegen/Lower.lean`:
    - Lowered `ExprArena` `op = 8` (`checkHasType`) sharing `emitDomMatchesOps` and requiring closed `tyNode` (`tyKind == 0`) and `valNode`.
    - Fixed `#DEF` OOB stack write (`t0_lt` conjoined into `def_ok`, all table writes clamped to `rt0`/`256`), enforced write-once `u_def`/`e_def` immutability (protecting level `0`), restricted `.` version headers strictly to line 0, failed closed on unexpected ASCII bytes (outside `#NS` strings), and saturated `cur_num` at `256` against 64-bit wraparound.
    - Extended `lowerExportStepOpsWith` / `lowerExportFileChecker` with `e_tc` buffer and native `#EV 0`, `#EL`, `#EZ`, dependent `#EP`, `LamPi` `#EA`, and `LamPi`-against-`ForallE` `#DEF` checking.
  - Added `eval_lowerExprArenaStep_checkHasType_{ok,reject}` in `CodegenArenaSoundness.lean` and `eval_lowerExportStep_{rejectDefOOB,rejectOverwriteExpr,rejectDotBypass,acceptLamDef}` in `CodegenExportSoundness.lean`.
  - Appended Task 54 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (68 jobs, zero warnings); `Audit.lean` verified `276 Kernel (0 axioms), 11 Frontend (0 axioms), 146 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `fix(codegen): lower checkHasType, fix #DEF OOB & mutable overwrite, and add #EV/#EL/#EZ checking`


## 2026-12-17 - Task 55: Fix MLIR Lowering Bugs & Add IronTLA `ExportCheckerSafety` + Provenance
- **Changes**:
  - Fixed `specs/lean/Titanium/Codegen/Lower.lean`: replaced `.cmpi64 (R "cod_tt") .eq (R "e_tt") (R "rcod")` with `.bufLoad (R "cod_tt") (R "e_tt") (R "rcod") 257 "ex_codtt"`, gated `cod_is_bv0` by `e2_tt0` (`cod_bv0_ok`), and added `.constI64 (R "c6") 6` in `lowerExportFileChecker` (and `(Reg.named "c6", 6)` in `CodegenExportSoundness.lean`).
  - Created `specs/tla/ExportCheckerSafety.{tla,cfg}` (`MaxU = 1, MaxLvl = 2, MaxE = 2, MaxC = 1`, invariants `TypeOK`, `LevelZeroDefined`, `ConstTypesValidAndClosed`, `NoOpenBVarAsConstType`, `ConstTypeSlotImmutable`) and `specs/tla/ExportCheckerSafety_Mutant.{tla,cfg}` (omits `~eDef[id]` guard in `DefineExprBVar`).
  - Wired `tlaExportSpec` (`specs/tla/ExportCheckerSafety.tla`) into `Spec-SHA256` provenance headers (`13/13`) across `Lower.lean`, `MLIREmitter.lean`, and `Main.lean`.
  - Appended Task 55 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded (68 jobs, zero warnings); `Audit.lean` verified `276 Kernel (0 axioms), 11 Frontend (0 axioms), 146 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]` (`IronTLA 0.18.0`, `ExportCheckerSafety.cfg`): `315` generated, `130` distinct states (> 1), depth `6`, 0 errors (`31.222 ms` GPU).
  - Negative mutation (`ExportCheckerSafety_Mutant.cfg`): Caught `ConstTypesValidAndClosed` violation (`100` generated, `18` distinct).
- **Commit**: `feat(tla): add ExportCheckerSafety + mutant, fix MLIR lowering bugs, and wire 13-spec provenance`


## 2026-12-17 - Task 56: Wire Adversarial Fixtures, Zero-Init Fix, Docs, & Full SDD Gate Verification
- **Changes**:
  - Added `exinit` zero-initialization `scf.while` loop for `u_def`, `e_def`, and `c_def` (with `u_def[0] = 1` set post-loop) in `specs/lean/Titanium/Codegen/Lower.lean` so stack `memref.alloca` write-once checks are deterministic.
  - Updated `specs/lean/Titanium/Codegen/Main.lean` to emit and self-verify 4 new `.tebc` files (`arena_check_has_type.tebc`, `arena_reject_check_has_type.tebc`, `export_const_app.tebc`, `export_reject_ill_typed_def.tebc`).
  - Created 9 `tests/export/*.export` fixtures: 2 positive (`valid_prop_id.export`, `valid_zeta_let.export`) and 7 adversarial negative (`reject_def_oob.export`, `reject_overwrite_expr.export`, `reject_dot_bypass.export`, `reject_garbage_char.export`, `reject_num_overflow.export`, `reject_ill_typed_lam.export`, `reject_dangling_bvar.export`).
  - Updated `tests/run_diff_tests.sh` Gate 3 (`ExportCheckerSafety` + `_Mutant`) and Gate 7 (`18/18` `.tebc`, `3` `Frontend.Export -> TEBC`, `13` `.export` fixtures + missing=`2`), and updated `docs/TRACEABILITY.md` and `docs/LESSONS_LEARNED.md` (lesson 12).
  - Appended Task 56 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (68 jobs, zero warnings); `Audit.lean` verified `276 Kernel (0 axioms), 11 Frontend (0 axioms), 146 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct, `30017` generated, depth `17`), `ParallelTypeChecker` (`33` distinct, `74` generated, depth `10`), `InductiveKernelSafety` (`60` distinct, `131` generated, depth `10`), `ExprArenaSafety` (`22522` distinct, `41847` generated, depth `10`), `ExportCheckerSafety` (`130` distinct, `315` generated, depth `6`) + 5 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 (`Deterministic MLIR SHA-256: 68984530d7778ae9a5c9b38cf2c7bcb562d828b8c1e2c82163be15afe3c9a28c`, `13/13` `Spec-SHA256` headers verified, `18/18` `.tebc`, `export_{prop_id,const_app,reject_ill_typed_def}.tebc`, `6/6` `.tkbc`, `4` valid + `9` negative `.export` fixtures + missing=`2`, Official Lean `4.37.0-rc2` 3 positive / 4 negative tests).
- **Commit**: `feat(tests): add zero-init fix, adversarial .export/.tebc suites, and Phase 6c docs`


## 2026-12-17 - Task 57: Optimize `MLIR.lean` Stateful Evaluator (`RegTrie` + In-Place `memSet`)
- **Changes**:
  - Updated `specs/lean/Titanium/Codegen/MLIR.lean`: replaced linear association-list register scanning inside `evalOpsStatefulWith` / `evalWhileLoopWith` with a private 64-bucket fixed-depth binary trie (`RegTrie`, `strHash64`, `regHash64`, `evalOpsTrieWith`, `evalWhileLoopTrieWith`) and updated `memSet` in-place so `mem` stays bounded.
  - Preserved all public `evalOpsStatefulWith` and `evalWhileLoopWith` signatures.
  - Appended Task 57 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded in `1m25s` (down from `2m49s`, 68 jobs, zero warnings); `Audit.lean` verified `276 Kernel (0 axioms), 11 Frontend (0 axioms), 146 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `perf(codegen): add 64-bucket RegTrie and in-place memSet to MLIR stateful evaluator`


## 2026-12-17 - Task 58: Close Export Checker Findings & Add `#NI` / `#BD`/`#BI`/`#BS`/`#BC` Support
- **Changes**:
  - Updated `specs/lean/Titanium/Frontend/Export.lean` (0 axioms): added `isValidBinderInfo` (`#BD`/`#BI`/`#BS`/`#BC` and `0..3`), `#NI` validation, binder-info validation on `#EL`/`#EP`, and fail-closed `#EC` arity (`tNid :: []`, rejecting universe-polymorphic `#EC`).
  - Updated `specs/lean/Titanium/Codegen/Lower.lean`:
    - Zero-initialized all 12 stack `memref<257xi64>` buffers (`tok`, `u_val`, `u_def`, `e_tag`, `e_a`, `e_b`, `e_tt`, `e_tc`, `e_ta`, `e_def`, `c_ty`, `c_def`) in `exinit`.
    - Enforced `nt_eq1` on `ver_ok`, `tag_pos` (`0` for `#AX`/`#DEF`, `1` for `#NS`/`#NI`/`#U*`/`#E*`), `any_allow_hash`-gated tag capture, `nt_eq2` on `#EC`, and added `#NI` plus `#BD`/`#BI`/`#BS`/`#BC` binder-info lexing.
  - Added 3 proofs in `ExportSoundness.lean` and 4 proofs in `CodegenExportSoundness.lean` (`rejectEcUnivArgs`, `rejectBadTagPos`, `rejectVerExtraTok`, `acceptBinderInfoBD`).
  - Appended Task 58 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded in `1m21s` (68 jobs, zero warnings); `Audit.lean` verified `276 Kernel (0 axioms), 11 Frontend (0 axioms), 153 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- **Commit**: `fix(frontend,codegen): zero-init all 12 export buffers, enforce tag_pos/EC arity, and add #NI/#B*`


## 2026-12-17 - Task 59: Add `#NI`/`#B*` Fixtures, Spec-vs-Native Export Parity, Docs, & Full SDD Gate Run
- **Changes**:
  - Created 5 new `tests/export/*.export` fixtures: 2 positive (`valid_lean4_bi_ni.export`, `valid_dep_pi_app.export`) and 3 adversarial negative (`reject_ec_univ_args.export`, `reject_bad_tag_pos.export`, `reject_ver_extra_tok.export`).
  - Added `verifyExportFixture` in `specs/lean/Titanium/Codegen/Main.lean` to cross-check `Titanium.Frontend.Export.checkExportChars` against all 16 unbounded semantic `.export` fixtures during Gate 4.
  - Updated `tests/run_diff_tests.sh` Gate 7 (`6` valid `0`, `12` adversarial negative `1`, missing=`2`), `docs/TRACEABILITY.md`, and `docs/LESSONS_LEARNED.md` (lesson 13).
  - Appended Task 59 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (68 jobs, zero warnings); `Audit.lean` verified `276 Kernel (0 axioms), 11 Frontend (0 axioms), 153 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `KernelEnvLifecycle` (`4864` distinct, `30017` generated, depth `17`), `ParallelTypeChecker` (`33` distinct, `74` generated, depth `10`), `InductiveKernelSafety` (`60` distinct, `131` generated, depth `10`), `ExprArenaSafety` (`22522` distinct, `41847` generated, depth `10`), `ExportCheckerSafety` (`130` distinct, `315` generated, depth `6`) + 5 mutants caught (`IronTLA 0.18.0`).
  - `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 in `33s` (`Deterministic MLIR SHA-256: 5792e76265a06dff47be6bd1293ee1f278e98425926c50c3c21955f43fbdff7d`, `13/13` `Spec-SHA256` headers verified, `16/16` Lean-spec `Export.checkExportChars` parity checks passed, `18/18` `.tebc`, `3` `Frontend.Export -> TEBC`, `6/6` `.tkbc`, `6` valid + `12` negative `.export` fixtures + missing=`2`, Official Lean `4.37.0-rc2` 3 positive / 4 negative tests).
- **Commit**: `feat(tests): add #NI/#B* export fixtures, Lean-spec parity check, and Phase 6d docs`


## 2026-12-17 - Task 60: Public CLI UX, 4,096-Slot `--check-export` Scaling, & `#QUOT` Support
- **Changes**:
  - Updated `specs/lean/Titanium/Frontend/Export.lean` (0 axioms): added `quotInit` tracking and `#QUOT` parsing/duplicate rejection.
  - Updated `specs/lean/Titanium/Codegen/Lower.lean`:
    - Scaled `lowerExportStepOpsWith` and `lowerExportFileChecker` from 256 to 4,096 slots (`memref<4097xi64>`, saturation/bounds `< 4096`, `exinit` loop `0..4095`, sink `4096`).
    - Added `#QUOT` (`c579060`, `quot_init`, `do_quot`, `quot_init_next`) to `lowerExportStepOpsWith` / `lowerExportFileChecker`.
    - Added public CLI UX to `lowerMainCLI` and `buildKernelModule`: `--help`/`-h`, `--version`/`-v`, `--self-test`, legacy `"imax0"`/`"imax32"` differential sentinels, and strict usage errors (`exit 2`).
  - Updated `ExportSoundness.lean`, `CodegenExportSoundness.lean` (`eval_lowerExportStep_{acceptQuot,rejectDupQuot}`, `t0 = 5000` in `rejectDefOOB`), and `specs/tla/ExportCheckerSafety.tla` (`quotInit`, `InitQuot`).
  - Appended Task 60 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `cd specs/lean && lake build` succeeded in `1m24s` (68 jobs, zero warnings); `Audit.lean` verified `276 Kernel (0 axioms), 12 Frontend (0 axioms), 157 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]` (`IronTLA 0.18.0`, `ExportCheckerSafety.cfg`): `694` generated, `260` distinct states (> 1), depth `7`, 0 errors (`81.152 ms` GPU); `ExportCheckerSafety_Mutant.cfg` caught (`100` generated, `18` distinct).
- **Commit**: `feat(cli,codegen): add --help/-v/--self-test UX, 4096-slot export checker, and #QUOT`


## 2026-12-17 - Task 61: Live Official Lean 4 Export Round-Trip Oracle, `#QUOT` & 4,096-Slot Stress Fixtures
- **Changes**:
  - Created `tests/positive/live_export_oracle.lean`: elaborates real Lean 4 declarations (`myPropId`, `myAxiomP`, `myAxiomF`, `myConstApp`, `myDepAx`, `myDepApp`, `myLet`) under `-DwarningAsError=true` and emits `lean4export` v0.1.0 text (`#QUOT`, `#NS`, `#NI`, `#US`, `#ES`, `#EV`, `#EC`, `#EA`, `#EL #BD`, `#EP #BD`, `#EZ`, `#AX`, `#DEF`).
  - Created `tests/export/valid_quot.export`, `tests/export/reject_dup_quot.export`, and `tests/export/valid_large_300.export` (310+ IDs exercising the 4,096-slot checker), and updated `tests/export/reject_def_oob.export` to `#DEF 5000 2 1`.
  - Updated `specs/lean/Titanium/Codegen/Main.lean` (`18` Lean-spec `Export.checkExportChars` parity checks) and `tests/run_diff_tests.sh` Gate 7 (CLI UX flags `--help`/`-h`/`--version`/`-v`/`--self-test`/`exit 2` errors, `8` valid + `13` negative `.export` fixtures + missing=`2`, and live Official Lean 4 export round-trip + tampered `#DEF` rejection).
  - Appended Task 61 entry to `PROGRESS.md`.
- **Verification**:
  - `[PROVED: Lean 4]` `[MODEL-CHECKED: IronTLA]` `[VERIFIED-IR: LLVM 23]` `[DIFF-TESTED: Lean 4]`: `IRONTLA=... bash tests/run_diff_tests.sh` exited 0 in `14s` (`Deterministic MLIR SHA-256: a9d02b421f1adaa436e55fd4a6a9418d32727996cab157100738570951256d56`, `13/13` `Spec-SHA256` headers verified, `18/18` Lean-spec parity checks, CLI UX `--help`/`-v`/`--self-test`/`exit 2`, `8` valid + `13` negative `.export` fixtures, live Official Lean `4.37.0-rc2` export round-trip `0` / tampered `1`, 4 positive / 4 negative Lean 4 tests).
- **Commit**: `feat(tests): add live Lean 4 export round-trip oracle, 4096-slot stress test, and CLI UX checks`

### Task 62: Add Apache-2.0 LICENSE, Makefile, GitHub Actions CI, and Gate 0c
- **Date**: 2026-12-17
- **Changes**:
  - Added [`LICENSE`](LICENSE) (Apache License 2.0).
  - Added [`Makefile`](Makefile) with `all`, `build`, `verify`, `test`, `audit`, `install`, and `clean` targets invoking the Lean 4 emitter, LLVM 23 lowering/compilation, and `tests/run_diff_tests.sh`.
  - Added [`.github/workflows/ci.yml`](.github/workflows/ci.yml) for Ubuntu 24.04 CI with LLVM 23, `leanprover/lean4:v4.37.0-rc2`, `miolini/irontla`, and full `bash tests/run_diff_tests.sh` execution.
  - Updated [`tests/run_diff_tests.sh`](tests/run_diff_tests.sh) to include `Makefile`, `CONTRIBUTING.md`, `SECURITY.md`, `CHANGELOG.md`, and `.github/workflows/*.yml` in Gate 0b, and added Gate 0c forbidding hardcoded `/Users/` or `/home/` paths in tracked files (exempting documented platform-path references and append-only `PROGRESS.md`).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `276 Kernel (0 axioms), 12 Frontend (0 axioms), 157 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `260`/`694` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: a9d02b421f1adaa436e55fd4a6a9418d32727996cab157100738570951256d56`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` (`bash tests/run_diff_tests.sh`) exited `0`; Gate 0, 0b, 0c, and all Gate 7 differential suites passed.
- **Commit**: `feat(ci,build): add Apache-2.0 LICENSE, Makefile, GitHub Actions CI, and Gate 0c`

### Task 63: Public Release Documentation Overhaul
- **Date**: 2026-12-17
- **Changes**:
  - Updated [`README.md`](README.md) with Quick Start (`make build`/`audit`/`verify` and `./build/tlean` CLI usage), Verified Status (`v0.1.0`) table with exact Assurance Taxonomy tags, honest Current Scope (`v0.1.0`) vs. Roadmap, and links to community/release files.
  - Updated [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md) to codify `Titanium.Frontend.*` 0-axiom enforcement, the live Official Lean 4 `v4.37.0-rc2` export round-trip oracle (`tests/positive/live_export_oracle.lean`), and `make audit` / `make verify` audit commands.
  - Updated [`docs/TRACEABILITY.md`](docs/TRACEABILITY.md) with CLI UX flags, 4,096-slot `--check-export`, `#QUOT`, `12` Frontend (`0` axioms), `18` parity checks, `8` positive / `13` negative fixtures, `live_export_oracle.lean`, and `ExportCheckerSafety` (`260` distinct / `694` generated / depth `7`).
  - Added [`CONTRIBUTING.md`](CONTRIBUTING.md), [`SECURITY.md`](SECURITY.md), [`CHANGELOG.md`](CHANGELOG.md), and appended Lesson 14 to [`docs/LESSONS_LEARNED.md`](docs/LESSONS_LEARNED.md).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `276 Kernel (0 axioms), 12 Frontend (0 axioms), 157 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `260`/`694` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: a9d02b421f1adaa436e55fd4a6a9418d32727996cab157100738570951256d56`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` (`bash tests/run_diff_tests.sh`) exited `0`; Gate 0, 0b, 0c, and all Gate 7 differential suites passed.
- **Commit**: `docs: prepare public release documentation (README, TRUST_MODEL, TRACEABILITY, CONTRIBUTING, SECURITY, CHANGELOG, Lesson 14)`

### Task 64: Final v0.1.0 Release Audit, CLI Smoke Tests, and Gate Verification
- **Date**: 2026-12-17
- **Changes**:
  - Executed final public-release audit (`make audit`, `make verify`), interactive `./build/tlean` CLI smoke tests, and repository hygiene checks (`git ls-files '*.ll' '*.mlir'` empty).
- **Verification**:
  - `[PROVED: Lean 4]`: `make audit` and `make verify` (`lake build` `68` jobs, `0` warnings); `Audit.lean` verified `276 Kernel (0 axioms), 12 Frontend (0 axioms), 157 Metatheory, 120 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `260`/`694` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: a9d02b421f1adaa436e55fd4a6a9418d32727996cab157100738570951256d56`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; interactive `./build/tlean` smoke tests passed (`--help`: `0`, `--version`: `0`, `-v`: `0`, `--self-test`: `0`, `--unknown`: `2`, `--check-export tests/export/valid_large_300.export`: `0`, `--check-export generated/tests/lean4_live_export.export`: `0`, `--check-export generated/tests/lean4_live_export_tampered.export`: `1`); `git ls-files '*.ll' '*.mlir'` empty.
- **Commit**: `chore(release): record final v0.1.0 audit and verification in PROGRESS.md`

### Task 65: Production CLI Hardening, Stdin Piping (`-`), and Explicit Diagnostics
- **Date**: 2026-12-17
- **Changes**:
  - Added `lowerExportStdinChecker` (`@tlean_check_export_stdin`) in [`specs/lean/Titanium/Codegen/Lower.lean`](specs/lean/Titanium/Codegen/Lower.lean) sharing `lowerExportStepOpsWith` with `lowerExportFileChecker`.
  - Overhauled `lowerMainCLI` in [`specs/lean/Titanium/Codegen/Lower.lean`](specs/lean/Titanium/Codegen/Lower.lean) to remove all legacy positional-`argc` trapdoors (`argc = 4..11`), bump version strings to `0.2.0`, add `-` stdin piping for `--check-export`, `--check-tebc`, and `--check-tkbc`, add `--internal-diff <mode>`, print explicit diagnostics (`[tlean] error: ...`), and exit `2` on bare `tlean` or any invalid flag/argument count.
  - Updated [`tests/run_diff_tests.sh`](tests/run_diff_tests.sh) to test `--internal-diff <mode>`, `-` stdin piping for all three checkers, strict exit `2` on invalid `argc`/`flags`, and diagnostic messages.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `276 Kernel (0 axioms), 12 Frontend (0 axioms), 157 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `260`/`694` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 9335ce880588ad0953b64bd878c6ff73c61224da7da865f0742ad83868468090`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; Gate 0, 0b, 0c, and all Gate 7 CLI/stdin/diagnostic/export tests passed.
- **Commit**: `feat(cli): harden CLI dispatch, add stdin piping (-), and emit diagnostics`

### Task 66: Multi-Binder Curried Lambdas and Polymorphic Dependent Identity in Native `--check-export`
- **Date**: 2026-12-17
- **Changes**:
  - Extended `lowerExportStepOpsWith` in [`specs/lean/Titanium/Codegen/Lower.lean`](specs/lean/Titanium/Codegen/Lower.lean) to support `#EV 1`, curried 2-binder lambdas (`LamPi2`, `OpenLamBv1`, `def_m3`), and polymorphic dependent identity `(A : Sort u) -> A -> A` (`OpenDepArrow`, `OpenDepIdLam`, `DepIdLam`, `def_m4`) while keeping all open expressions strictly rejected by `#AX` and `#DEF`.
  - Updated [`specs/tla/ExportCheckerSafety.tla`](specs/tla/ExportCheckerSafety.tla) with `DefineExprBVar1`, `DefineExprOpenDepPi`, and `CloseDepPi` actions and extended `NoOpenBVarAsConstType` to cover `bvar1` and `open_dep_pi`.
  - Added 5 `[PROVED: Lean 4]` single-step theorems in [`specs/lean/Titanium/Metatheory/CodegenExportSoundness.lean`](specs/lean/Titanium/Metatheory/CodegenExportSoundness.lean) (`eval_lowerExportStep_acceptBVar1`, `eval_lowerExportStep_acceptDefK`, `eval_lowerExportStep_acceptDefPolyId`, `eval_lowerExportStep_rejectOpenDepAx`, `eval_lowerExportStep_rejectPolyIdWrongLevel`).
  - Extended [`tests/positive/live_export_oracle.lean`](tests/positive/live_export_oracle.lean) with `myK`, `mySecond`, `myPolyId`, and `myPolyIdProp` (`thmInfo` export) for live Official Lean 4 `v4.37.0-rc2` round-trip checking.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `276 Kernel (0 axioms), 12 Frontend (0 axioms), 162 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `348`/`946` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: ec034c31923ea29a053189eb3e4e50f3b0ada2c669157a296f2886506d4fc36c`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; live Official Lean 4 export round-trip including `myK`, `mySecond`, `myPolyId`, and `myPolyIdProp` accepted (`0`) and tampered `#DEF` rejected (`1`).
- **Commit**: `feat(export,codegen): support multi-binder curried lambdas and polymorphic dependent identity`

### Task 67: Portable LLVM Auto-Detection, Clean-Build + Staged Install Verification, and Hardened CI
- **Date**: 2026-12-17
- **Changes**:
  - Updated [`Makefile`](Makefile) and [`tests/run_diff_tests.sh`](tests/run_diff_tests.sh) to auto-detect `LLVM_BIN` portably across `/opt/homebrew/opt/llvm/bin`, `/usr/local/opt/llvm/bin`, `/usr/lib/llvm-23/bin`, and `PATH` (`mlir-opt`) while preserving explicit `LLVM_BIN` overrides.
  - Hardened [`.github/workflows/ci.yml`](.github/workflows/ci.yml) by removing `|| true` from LLVM 23 installation, verifying `mlir-opt --version` and `clang --version`, running `make verify`, and testing staged `DESTDIR` installation (`make install`).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `276 Kernel (0 axioms), 12 Frontend (0 axioms), 162 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `348`/`946` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: `make clean && make build` produced deterministic MLIR (`SHA-256: ec034c31923ea29a053189eb3e4e50f3b0ada2c669157a296f2886506d4fc36c`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: Staged `DESTDIR=/tmp/tlean-stage make install` (`--self-test`: `OK`, `--version`: `0.2.0`) and `make verify` exited `0`.
- **Commit**: `build(ci): make LLVM_BIN auto-detection portable and harden CI + install checks`

### Task 68: Edge-Case and Adversarial Public Robustness Suite (Empty/Directory Fail-Closed)
- **Date**: 2026-12-17
- **Changes**:
  - Updated `parseLinesGo` in [`specs/lean/Titanium/Frontend/Export.lean`](specs/lean/Titanium/Frontend/Export.lean) to reject empty input (`"export: empty input"`) and proved `parseExportChars_rejectEmpty` in [`specs/lean/Titanium/Metatheory/ExportSoundness.lean`](specs/lean/Titanium/Metatheory/ExportSoundness.lean).
  - Updated `lowerExportFileChecker`, `lowerExportStdinChecker`, and `buildKernelModule.externs` in [`specs/lean/Titanium/Codegen/Lower.lean`](specs/lean/Titanium/Codegen/Lower.lean) to require non-empty input (`past_l0 == 1`) and check `ferror(fp) == 0` before `fclose(fp)` so directories return `2` (`cannot open file`) and empty files return `1` (`export kernel check rejected`).
  - Added 8 new `.export` fixtures (`valid_k_and_poly_id`, `valid_crlf`, `valid_no_trailing_nl`, `reject_k_wrong_type`, `reject_poly_id_wrong_ret`, `reject_open_lam_bv1_def`, `reject_open_dep_pi_ax`, `reject_empty`), registered all 8 in [`specs/lean/Titanium/Codegen/Main.lean`](specs/lean/Titanium/Codegen/Main.lean) (`26` parity checks), and added file/stdin/directory assertions in [`tests/run_diff_tests.sh`](tests/run_diff_tests.sh).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `276 Kernel (0 axioms), 12 Frontend (0 axioms), 163 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `348`/`946` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 1db0603e4995b457295ddc1f28e38f3b8a69665d76874d29b35490382b6aab27`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; `26/26` `tlean-emit` parity checks and native `--check-export <file|->` (`11` valid, `18` adversarial negative, stdin, `dir=2`, `missing=2`) passed.
- **Commit**: `test(export): add curried/dependent, CRLF, EOF, empty, dir, and stdin robustness checks`

### Task 69: `v0.2.0` Documentation Sync, Lesson 15, and Final Clean-Room Release Audit
- **Date**: 2026-12-17
- **Changes**:
  - Updated [`README.md`](README.md), [`CHANGELOG.md`](CHANGELOG.md), [`SECURITY.md`](SECURITY.md), [`docs/TRACEABILITY.md`](docs/TRACEABILITY.md), and [`docs/LESSONS_LEARNED.md`](docs/LESSONS_LEARNED.md) (Lesson 15) for `v0.2.0`.
  - Executed clean-room `make clean && make audit` and staged `DESTDIR` `make install` + stdin live-export verification.
- **Verification**:
  - `[PROVED: Lean 4]`: `make clean && make audit` (`lake build` `68` jobs, `0` warnings); `Audit.lean` verified `276 Kernel (0 axioms), 12 Frontend (0 axioms), 163 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `348`/`946` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 1db0603e4995b457295ddc1f28e38f3b8a69665d76874d29b35490382b6aab27`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0` (`26/26` `.export` parity checks, `11` positive + `18` negative `.export` fixtures, live Official Lean 4 export round-trip over file & stdin); staged `make install` (`--version`: `0.2.0`, `--self-test`: `OK`, `lean4_live_export.export` via `--check-export -`: `0`) passed; `git ls-files '*.ll' '*.mlir'` empty.
- **Commit**: `docs(release): update docs to v0.2.0, append Lesson 15, and record final audit`

### Task 70: Full 9-Constructor Lean 4 Kernel `Expr` Parity (`.lit`, `.proj`, `StructInfo`, Projection Reduction, Structure Eta)
- **Date**: 2026-12-17
- **Changes**:
  - Extended [`specs/lean/Titanium/Kernel/Expr.lean`](specs/lean/Titanium/Kernel/Expr.lean) to all 9 Lean 4 `Expr` constructors by adding `Literal` (`natVal`, `strVal` with constructive 0-axiom `Literal.eqb`), `.lit`, and `.proj`, updating `lift`, `instantiate`, `hasLooseBVar`, `substLevels`, `levelParamsIn`, and `constsIn`.
  - Extended [`specs/lean/Titanium/Kernel/Env.lean`](specs/lean/Titanium/Kernel/Env.lean) with `StructInfo`, `structs`, `natTypeName`, `stringTypeName`, `natZeroName`, `natSuccName`, `findStruct`, `findStructByCtor`, and `addStructChecked`.
  - Extended [`specs/lean/Titanium/Kernel/Inductive.lean`](specs/lean/Titanium/Kernel/Inductive.lean) positivity checks and [`specs/lean/Titanium/Kernel/Reduce.lean`](specs/lean/Titanium/Kernel/Reduce.lean) `whnf` (projection reduction & `Nat` literal unfolding).
  - Extended [`specs/lean/Titanium/Kernel/TypeCheck.lean`](specs/lean/Titanium/Kernel/TypeCheck.lean) with `.lit`/`.proj` type inference, the `Prop`-structure projection guard (`illegal projection from Prop structure`), and structure eta in `isDefEqCtx`.
  - Updated [`specs/lean/Titanium/Frontend/Export.lean`](specs/lean/Titanium/Frontend/Export.lean) and proved `whnf_proj_ctor`, `inferType_nat_lit`, `inferType_str_lit`, `inferType_proj_pair`, `inferType_proj_prop_guard_rejects_type_field`, and `isDefEq_struct_eta` in [`specs/lean/Titanium/Metatheory/ReduceSoundness.lean`](specs/lean/Titanium/Metatheory/ReduceSoundness.lean).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `315 Kernel (0 axioms), 12 Frontend (0 axioms), 169 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `348`/`946` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: e60e70d2186f46ec92efa5b9c0b99d2121ce2bfadd9cad96e8fb7fed96e17200`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; all Gate 7 differential and live Official Lean 4 export round-trip tests passed.
- **Commit**: `feat(kernel): add Expr.lit, Expr.proj, StructInfo, projection reduction, and structure eta`

### Task 71: Full `lean4export` Feature Parity in `Frontend/Export.lean` (`#UP`, Polymorphic `#AX`/`#DEF`/`#EC`, `#IND`, `#EJ`, `#EN`)
- **Date**: 2026-12-17
- **Changes**:
  - Extended [`specs/lean/Titanium/Frontend/Export.lean`](specs/lean/Titanium/Frontend/Export.lean) (0 axioms) with `ExportItem`, `#UP` universe parameters, universe-polymorphic `#AX`/`#DEF`/`#EC` (with `#EC` arity validation), `#IND` (strict positivity + `StructInfo` registration for 1-constructor structures), `#EJ` primitive projections, `#EN` `Nat` literals, and `Nat`/`String` `#NS` detection.
  - Updated [`specs/lean/Titanium/Metatheory/ExportSoundness.lean`](specs/lean/Titanium/Metatheory/ExportSoundness.lean) (`checkExportChars_rejectEcUnivArityMismatch`) and proved `checkExportChars_validUnivPoly`, `checkExportChars_validIndAndProj`, `checkExportChars_rejectNonPositiveInd`, `checkExportChars_validNatLit`, and `checkExportChars_rejectProjOOB`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `315 Kernel (0 axioms), 20 Frontend (0 axioms), 174 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `348`/`946` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: e60e70d2186f46ec92efa5b9c0b99d2121ce2bfadd9cad96e8fb7fed96e17200`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; `26/26` `tlean-emit` parity checks and all Gate 7 differential tests passed.
- **Commit**: `feat(export): add #UP, universe-polymorphic #AX/#DEF/#EC, #IND, #EJ, and #EN to Export.lean`


### Task 72: Lower `#UP`, Polymorphic `#AX`/`#DEF`/`#EC`, Delta Aliases, `#IND`, `#EJ`, and `#EN` to Native MLIR/LLVM 23
- **Date**: 2026-12-17
- **Changes**:
  - Updated [`specs/lean/Titanium/Codegen/Lower.lean`](specs/lean/Titanium/Codegen/Lower.lean): bumped version strings to `0.3.0`, added 9 `memref<4097xi64>` tables (`u_is_param`, `c_nparams`, `c_val`, `c_hasval`, `s_def`, `s_nfields`, `s_f0`, `s_f1`, `s_isprop`) and `nat_nid`/`ns_word` loop registers across `lowerExportFileChecker` and `lowerExportStdinChecker`, and lowered `#UP`, universe-polymorphic `#AX`/`#DEF`/`#EC` (with arity check and `u_is_param` instantiation), 1-step delta type aliases, `#IND` (0/1/2 constructors, negative self-occurrence check, `StructInfo` extraction), `#EJ` (bounds + `Prop`-structure projection guard), and `#EN` (`Nat` literal typing) inside `lowerExportStepOpsWith`.
  - Updated [`specs/tla/ExportCheckerSafety.tla`](specs/tla/ExportCheckerSafety.tla) with `cNParams`, `sDef`, `sNFields`, `DefineExprConstPoly`, `CommitAxPoly`, `DefineIndStruct`, `DefineProj`, `ProjFieldInBounds`, and `ConstArityPreserved`.
  - Updated [`specs/lean/Titanium/Metatheory/CodegenExportSoundness.lean`](specs/lean/Titanium/Metatheory/CodegenExportSoundness.lean) (`exportInitRegs`, `exportInitMem`) and proved 8 single-step theorems (`eval_lowerExportStep_acceptUp`, `acceptPolyEc`, `rejectPolyEcMissingArg`, `rejectNonPositiveInd`, `rejectProjOOB`, `rejectProjPropToType`, `rejectNatLitUndeclared`, `acceptDeltaAliasDef`).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `315 Kernel (0 axioms), 20 Frontend (0 axioms), 182 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `668`/`1834` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 2d29fee291965a90277a550d08dd9b392f23a3a4c9b88ea1fa227b28c2ea0799`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; `26/26` `tlean-emit` parity checks, CLI UX/stdin/diagnostic checks, `11` valid + `18` adversarial negative `.export` fixtures, and live Official Lean 4 export round-trip passed.
- **Commit**: `feat(codegen): lower #UP, polymorphic #AX/#DEF/#EC, delta aliases, #IND, #EJ, and #EN to MLIR`


### Task 73: Live Official Lean 4 Feature-Parity Oracle, Forward-`#EC` for `#IND`, & 9 `.export` Fixtures
- **Date**: 2026-12-17
- **Changes**:
  - Updated [`specs/lean/Titanium/Codegen/Lower.lean`](specs/lean/Titanium/Codegen/Lower.lean) to support forward `#EC <indNid>` (`FwdConst`, `e_tt = 10`) in `#EC`, `#EP`, `#AX`/`#DEF`, and `#IND` constructor types (matching `Frontend/Export.lean` while still rejecting unresolved forward constants in `#AX`/`#DEF`), and proved `eval_lowerExportStep_acceptFwdEc` and `eval_lowerExportStep_rejectUnboundFwdAx` in [`specs/lean/Titanium/Metatheory/CodegenExportSoundness.lean`](specs/lean/Titanium/Metatheory/CodegenExportSoundness.lean).
  - Extended [`tests/positive/live_export_oracle.lean`](tests/positive/live_export_oracle.lean) to emit `#UP`, `#UM`, `#UIM`, polymorphic `#EC`/`#AX`/`#DEF`, `#IND`, `#EJ`, and `#EN` from live Official Lean 4 declarations (`myUnivAx`, `myUnivMaxAx`, `myUnivImaxAx`, `myUnivSortId`, `myUnivInst`, `myAliasProp`, `myAliasP`, `myAliasFn`, `myAliasId`, `MyEmpty`, `MyUnit`, `MyBool`, `MyPair`, `MyAndProp`, `myPairFst`, `myAndLeft`, `Nat`, `myNat42`).
  - Added 9 `.export` fixtures under `tests/export/` (`valid_univ_poly`, `valid_delta_alias`, `valid_ind_bool_nat_lit`, `valid_struct_proj`, `reject_univ_arity_missing`, `reject_non_positive_ind`, `reject_proj_oob`, `reject_proj_prop_to_type`, `reject_nat_lit_undeclared`) and registered them in [`specs/lean/Titanium/Codegen/Main.lean`](specs/lean/Titanium/Codegen/Main.lean) (`35` parity checks) and [`tests/run_diff_tests.sh`](tests/run_diff_tests.sh) (`15` valid, `23` adversarial negative).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `315 Kernel (0 axioms), 20 Frontend (0 axioms), 184 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `668`/`1834` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 98f2263d755a65c05ae115a73e1b7a368eaea409f68f461a1b5364866ec1c4de`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; `35/35` `tlean-emit` parity checks, `15` valid + `23` adversarial negative `.export` fixtures, and expanded live Official Lean 4 export round-trip passed over file & stdin.
- **Commit**: `feat(tests): add v0.3.0 live Lean 4 feature-parity oracle and 9 .export fixtures`


### Task 74: Triple-Oracle Live Parity Check (Official Lean 4 vs. `tlean-emit --check-export-spec` vs. `build/tlean --check-export`)
- **Date**: 2026-12-17
- **Changes**:
  - Updated [`specs/lean/Titanium/Codegen/Main.lean`](specs/lean/Titanium/Codegen/Main.lean) so `tlean-emit --check-export-spec <file>` evaluates `Titanium.Frontend.Export.checkExportChars 40` on any `.export` file (`0` on accept, `1` on reject).
  - Updated [`tests/positive/live_export_oracle.lean`](tests/positive/live_export_oracle.lean) to emit universe parameter name IDs (`emitName`) on polymorphic `#AX`/`#DEF` declarations (`#AX 41 24 42`, `#DEF 45 26 24 42`), matching real `lean4export` and catching an oracle discrepancy via the new spec checker.
  - Updated [`tests/run_diff_tests.sh`](tests/run_diff_tests.sh) Gate 7 to run BOTH `tlean-emit --check-export-spec` and `build/tlean --check-export` on live Official Lean 4 export output (`0`) and tampered `#DEF` output (`1`).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `315 Kernel (0 axioms), 20 Frontend (0 axioms), 184 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `668`/`1834` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 98f2263d755a65c05ae115a73e1b7a368eaea409f68f461a1b5364866ec1c4de`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; triple-oracle live parity (`Official Lean 4` -> `tlean-emit --check-export-spec` -> `build/tlean --check-export`) passed (`0` accept, `1` tampered reject).
- **Commit**: `feat(tests): add triple-oracle live parity check (Lean 4 vs Frontend.Export vs native tlean)`


### Task 75: `v0.3.0` Documentation Sync, Lesson 16, and Clean-Room Release Audit
- **Date**: 2026-12-17
- **Changes**:
  - Updated [`README.md`](README.md) with `v0.3.0` Verified Status, Feature Parity Matrix, and Current Scope (`0.3.0`).
  - Updated [`CHANGELOG.md`](CHANGELOG.md) (`[0.3.0]`), [`SECURITY.md`](SECURITY.md) (`0.3.0`), [`docs/TRACEABILITY.md`](docs/TRACEABILITY.md), and appended Lesson 16 to [`docs/LESSONS_LEARNED.md`](docs/LESSONS_LEARNED.md).
  - Executed clean-room `make clean && make verify`, staged `DESTDIR=/tmp/tlean-stage make install` CLI smoke tests, and `git ls-files '*.ll' '*.mlir'` hygiene verification.
- **Verification**:
  - `[PROVED: Lean 4]`: `make clean && make verify` (`lake build` `68` jobs, `0` warnings); `Audit.lean` verified `315 Kernel (0 axioms), 20 Frontend (0 axioms), 184 Metatheory, 121 Codegen lowering (0 axioms), 56 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `668`/`1834` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 98f2263d755a65c05ae115a73e1b7a368eaea409f68f461a1b5364866ec1c4de`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; `35/35` `.export` parity checks, `15` positive + `23` adversarial negative `.export` fixtures, triple-oracle live parity (`Official Lean 4` vs. `tlean-emit --check-export-spec` vs. `build/tlean --check-export`), and staged `make install` (`--version`: `0.3.0`, `--self-test`: `OK`, `valid_struct_proj.export` & `lean4_live_export.export` via `--check-export -`: `0`) passed; `git ls-files '*.ll' '*.mlir'` empty.
- **Commit**: `docs(release): update docs to v0.3.0, append Lesson 16, and record clean-room audit`


### Task 76: Typed MLIR Heap Pointer & Nested Control-Flow Infrastructure (`MLIR.lean` + `CodegenSoundness.lean`)
- **Date**: 2026-12-17
- **Changes**:
  - Updated [`specs/lean/Titanium/Codegen/MLIR.lean`](specs/lean/Titanium/Codegen/MLIR.lean): added `MLIRType.void`, `MLIROp.{mulI64, callVoidExtern, extui8to64, trunci64to8, gepI64, loadI64Ptr, storeI64Ptr, gepI8, loadI8Ptr, storeI8Ptr}`, and `MLIRStmt.whileStmts` (nested `MLIRStmt` loop body).
  - Updated the stateful MLIR evaluator (`evalOpsTrieWith`, `evalWhileStmtsWith`, `evalStmtMemWith`, `evalStmtsMemWith`, `evalFuncStatefulMem`) to model `__heap` pointer loads/stores and thread heap memory across `callI64` calls to stateful helpers while keeping all existing `evalOpsStatefulWith`/`evalFuncStateful` signatures intact; updated `Audit.lean` `codegenStdlibBoundary`.
  - Proved `evalFuncStateful_heap_gep_store_load`, `evalFuncStateful_whileStmts_nested_if`, and `evalFuncStateful_call_mutates_heap` in [`specs/lean/Titanium/Metatheory/CodegenSoundness.lean`](specs/lean/Titanium/Metatheory/CodegenSoundness.lean).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `315 Kernel (0 axioms), 20 Frontend (0 axioms), 187 Metatheory, 134 Codegen lowering (0 axioms), 70 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `668`/`1834` depth `7`) + 5 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 98f2263d755a65c05ae115a73e1b7a368eaea409f68f461a1b5364866ec1c4de`), `13/13` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; all Gate 7 differential and triple-oracle checks passed.
- **Commit**: `feat(codegen): add heap pointer ops, whileStmts, and mem-threading MLIR evaluator`


### Task 77: Modular Heap-Backed Native Kernel (`KernelLower.lean`), `NativeKernelSafety.tla`, & `CodegenKernelSoundness.lean`
- **Date**: 2026-12-17
- **Changes**:
  - Created [`specs/tla/NativeKernelSafety.tla`](specs/tla/NativeKernelSafety.tla), [`NativeKernelSafety.cfg`](specs/tla/NativeKernelSafety.cfg), and [`NativeKernelSafety_Mutant.tla`](specs/tla/NativeKernelSafety_Mutant.tla)/[`.cfg`](specs/tla/NativeKernelSafety_Mutant.cfg) modeling arena, pool, 256-deep context stack, and write-once constant safety (`TypeOK`, `ArenaCapacityBounded`, `ConstWriteOnce`).
  - Created [`specs/lean/Titanium/Codegen/KernelLower.lean`](specs/lean/Titanium/Codegen/KernelLower.lean) (0 axioms, `Reg.tmp` offset helpers) lowering 20 modular heap-backed kernel functions (`@tlean_k_init`, `alloc_u`, `alloc_e`, `pool_cons`/`len`/`nth`, `u_is_zero`/`subst`/`norm`/`eq_rec`/`eq`, `e_lift`/`inst`/`subst_u`, `whnf`, `is_def_eq`, `infer_type`, `has_neg_occ`, `check_ind`, `init_quot`) onto `%st : !llvm.ptr` (`calloc(524288, 8)`).
  - Wired `KernelLower.lean`, `@calloc`/`@free`, and `NativeKernelSafety.tla` (`14/14` `Spec-SHA256` provenance headers) into [`Lower.lean`](specs/lean/Titanium/Codegen/Lower.lean), [`MLIREmitter.lean`](specs/lean/Titanium/Codegen/MLIREmitter.lean), [`Main.lean`](specs/lean/Titanium/Codegen/Main.lean), and [`tests/run_diff_tests.sh`](tests/run_diff_tests.sh).
  - Created [`specs/lean/Titanium/Metatheory/CodegenKernelSoundness.lean`](specs/lean/Titanium/Metatheory/CodegenKernelSoundness.lean) (`eval_tlean_k_u_norm_imax_zero`, `u_eq_rec_succ`, `e_inst_bvar0`, `whnf_zeta`, `infer_type_sort0`) and registered it in [`Titanium.lean`](specs/lean/Titanium.lean) and [`Audit.lean`](specs/lean/Titanium/Audit.lean).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`73` jobs, `0` warnings); `Audit.lean` verified `315 Kernel (0 axioms), 20 Frontend (0 axioms), 197 Metatheory, 206 Codegen lowering (0 axioms), 70 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 6 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `668`/`1834` depth `7`; `NativeKernelSafety`: `3888`/`15445` depth `12`) + 6 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 2aa1e870a2fc6c1bf49263121c0ab548c781600c6e9f13cf1e981fe23984ff23`), `14/14` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; all Gate 7 differential and triple-oracle checks passed.
- **Commit**: `feat(codegen,tla): add modular heap-backed @tlean_k_* native kernel and NativeKernelSafety`


### Task 78: Full Native `--check-export` (`ExportLower.lean`) & Expanded Parity Suite
- **Date**: 2026-12-17
- **Changes**:
  - Created [`specs/lean/Titanium/Codegen/ExportLower.lean`](specs/lean/Titanium/Codegen/ExportLower.lean) (0 axioms) implementing `@tlean_exp_process_line`, `@tlean_check_export_full_stream`, `@tlean_check_export_full_file`, and `@tlean_check_export_full_stdin` backed directly by the 20 `@tlean_k_*` heap-allocated kernel functions (general `#NS`, `#NI`, `#QUOT`, `#UP`/`#US`/`#UM`/`#UIM`, `#ES`/`#EC`/`#EA`/`#EL`/`#EP`/`#EV`/`#EZ`/`#EJ`/`#EN`, `#AX`, `#DEF`, `#IND`).
  - Wired `ExportLower.lean` into [`Lower.lean`](specs/lean/Titanium/Codegen/Lower.lean) so `--check-export <file|->` executes the general native kernel checker instead of bounded fixtures.
  - Expanded [`tests/positive/live_export_oracle.lean`](tests/positive/live_export_oracle.lean) with 4 additional cases (`myCompose3`, `myPairType`, `MyOption`, `myBetaZeta`) and added 6 new `.export` fixtures (`valid_multi_binder_beta`, `valid_poly_option_ind`, `valid_proof_irrel_def`, `valid_multi_univ_uv`, `reject_nested_neg_ind`, `reject_bad_beta_def`), bringing [`Main.lean`](specs/lean/Titanium/Codegen/Main.lean) to 41 parity checks and [`tests/run_diff_tests.sh`](tests/run_diff_tests.sh) Gate 7 to 19 valid + 25 adversarial negative `.export` checks.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`76` jobs, `0` warnings); `Audit.lean` verified `315 Kernel (0 axioms), 20 Frontend (0 axioms), 197 Metatheory, 218 Codegen lowering (0 axioms), 70 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 6 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `668`/`1834` depth `7`; `NativeKernelSafety`: `3888`/`15445` depth `12`) + 6 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: fd6ac3c3a59a5422f836c6d6423b46500aa460efcddf53ca8dcfaef386b5aa29`), `14/14` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` exited `0`; `41/41` `.export` spec parity checks, `19` valid + `25` negative native `--check-export` checks, and triple-oracle live parity passed.
- **Commit**: `feat(codegen): replace bounded --check-export with full native ExportLower checker`


### Task 79: Constructive 0-Axiom `.lean` Surface Frontend (`Frontend/Surface.lean`) & `SurfaceSoundness.lean`
- **Date**: 2026-12-17
- **Changes**:
  - Created [`specs/lean/Titanium/Frontend/Surface.lean`](specs/lean/Titanium/Frontend/Surface.lean) (0 axioms, 1-level pattern matches, zero `partial`, zero `String` ops) implementing UTF-8 surface lexing (`--`, `/- ... -/`, keywords, `∀`, `→`, `=>`, `∨`, `∧`, `·`, `:=`, `.{`), recursive-descent parsing (`universe`, `axiom`, `def`, `theorem`, `inductive`, `structure`, `#check`), constructive `preludeEnv` (`Nat`, `String`, `PUnit`, `True`, `False`, `Or`, `And`, `Prod`, `Eq`, `rfl`, `congrArg`, `Quot`), and bidirectional elaboration gated exclusively by `Titanium.Kernel.TypeCheck` and `Titanium.Kernel.Inductive` (Law 6 TCB isolation).
  - Created [`specs/lean/Titanium/Metatheory/SurfaceSoundness.lean`](specs/lean/Titanium/Metatheory/SurfaceSoundness.lean) proving `surface_prelude_valid`, `surface_kernel_gating`, `surface_accepts_valid_decl`, `surface_rejects_bad_positivity`, `surface_rejects_dup_def`, `surface_rejects_ill_typed_app`, and `surface_rejects_prop_large_elim`.
  - Registered both modules in [`Titanium.lean`](specs/lean/Titanium.lean) and [`Audit.lean`](specs/lean/Titanium/Audit.lean) so `Audit.lean` mechanically enforces 0 axioms across `Frontend.Surface`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` (`80` jobs, `0` warnings); `Audit.lean` verified `315 Kernel (0 axioms), 306 Frontend (0 axioms), 204 Metatheory, 218 Codegen lowering (0 axioms), 70 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.18.0` passed all 6 specs (`KernelEnvLifecycle`: `4864`/`30017` depth `17`; `ParallelTypeChecker`: `33`/`74` depth `10`; `InductiveKernelSafety`: `60`/`131` depth `10`; `ExprArenaSafety`: `22522`/`41847` depth `10`; `ExportCheckerSafety`: `668`/`1834` depth `7`; `NativeKernelSafety`: `3888`/`15445` depth `12`) + 6 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: fd6ac3c3a59a5422f836c6d6423b46500aa460efcddf53ca8dcfaef386b5aa29`), `14/14` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `Surface.checkLeanSourceDetailed` accepted `3/3` positive `.lean` tests and rejected `4/4` adversarial negative `.lean` tests matching Official Lean 4 `4.37.0-rc2`; `make verify` exited `0`.
- **Commit**: `feat(frontend): add constructive 0-axiom Surface.lean frontend spec and SurfaceSoundness`

## 2026-12-16 - Task 80: Native `.lean` Surface Compiler & `v1.0.0` Drop-In CLI Parity

- **What changed**:
  - Extended `specs/lean/Titanium/Codegen/KernelLower.lean` with `Nat.succ` and `Nat.add` literal folding in `@tlean_k_whnf` and fixed `Quot.lift` reduction (`r_qlift`) to apply `f` (`fna_b`) rather than `beta`.
  - Added `specs/lean/Titanium/Codegen/SurfaceLower.lean` (17 MLIR functions: prelude initializer `@tlean_k_init_prelude`, symbol/local/universe tables, lexer, and universe level parser) and `specs/lean/Titanium/Codegen/SurfaceParseLower.lean` (`@tlean_surf_parse_atom`, `@tlean_surf_parse_app`, `@tlean_surf_parse_add`, `@tlean_surf_parse_eq`, `@tlean_surf_parse_expr`, `@tlean_surf_check_decl`, `@tlean_check_lean_stream`, `@tlean_check_lean_file`, `@tlean_check_lean_stdin`).
  - Wired `surfaceLowerFuncs` and `surfaceSpec` provenance into `specs/lean/Titanium/Codegen/Lower.lean`, `specs/lean/Titanium/Codegen/MLIREmitter.lean`, and `specs/lean/Titanium/Codegen/Main.lean`.
  - Upgraded `lowerMainCLI` and added `@tlean_cli_check_lean_args` in `Lower.lean` to `v1.0.0` drop-in CLI parity (`-V`/`--short-version`, `--features`, `--stdin`, `-q`/`--quiet`, `--stats`, `-D...`, `<file.lean>`).
  - Expanded `Main.lean` with 7 `.lean` parity checks and `tests/run_diff_tests.sh` Gate 7b with native `./build/tlean` differential tests against Official Lean 4.
- **Verification**:
  - `[PROVED: Lean 4]` `lake build` (87 jobs, 0 warnings) + `Audit.lean`: `315 Kernel (0 axioms), 306 Frontend (0 axioms), 204 Metatheory, 310 Codegen lowering (0 axioms), 70 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]` IronTLA `0.18.0`: `KernelEnvLifecycle` (`4864` distinct, `30017` total, depth `17`), `ParallelTypeChecker` (`33` distinct, `74` total, depth `10`), `InductiveKernelSafety` (`60` distinct, `131` total, depth `10`), `ExprArenaSafety` (`22522` distinct, `41847` total, depth `10`), `ExportCheckerSafety` (`668` distinct, `1834` total, depth `7`), `NativeKernelSafety` (`3888` distinct, `15445` total, depth `12`), all 6 mutants caught.
  - `[VERIFIED-IR: LLVM 23]` Deterministic MLIR SHA-256 `88d3a6c4a577ce1066c65ee3df1903140c16c47dccd44ae5b1ae2679b0e7a2e1`; `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, `clang -O2 -Werror` passed.
  - `[DIFF-TESTED: Lean 4]` `Main.lean` verified 41 `.export` + 7 `.lean` parity checks; Gate 7 & 7b verified `./build/tlean` directly on all 3 positive and 4 negative `.lean` files, `--stdin`, `-V`, `--short-version`, `--features`, `-q`, `-DwarningAsError=true`, missing file (`2`), and `--check-export` (19 valid + 25 negative + live triple-oracle).
- **Commit scope**: `Task 80: native .lean surface compiler and v1.0.0 drop-in CLI parity`.

## 2026-12-16 - Task 81: `v1.0.0` Documentation Sync, Lesson 17, Clean-Room Verification & Staged Install

- **What changed**:
  - Updated `README.md`, `CHANGELOG.md` (`[1.0.0]`), `SECURITY.md`, `docs/TRACEABILITY.md`, and `docs/TRUST_MODEL.md` to reflect `v1.0.0` (native `.lean` surface compiler, full heap-backed `.export` checker, drop-in Lean 4 CLI flags, `6/6` IronTLA models, `15/15` `Spec-SHA256` provenance headers, and updated `Audit.lean` counts).
  - Appended Lesson 17 (stack-indexed `OFF_S_LOC_TY`, multi-identifier binder lifting, expected-type threading, and `r_qlift` `fna_b` fix) to `docs/LESSONS_LEARNED.md`.
- **Verification**:
  - `[PROVED: Lean 4]` Clean-room `make clean && make verify`: `lake build` (`87` jobs, `0` warnings) + `Audit.lean`: `315 Kernel (0 axioms), 306 Frontend (0 axioms), 204 Metatheory, 310 Codegen lowering (0 axioms), 70 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]` `IronTLA 0.18.0`: `KernelEnvLifecycle` (`4864` distinct, `30017` total, depth `17`), `ParallelTypeChecker` (`33` distinct, `74` total, depth `10`), `InductiveKernelSafety` (`60` distinct, `131` total, depth `10`), `ExprArenaSafety` (`22522` distinct, `41847` total, depth `10`), `ExportCheckerSafety` (`668` distinct, `1834` total, depth `7`), `NativeKernelSafety` (`3888` distinct, `15445` total, depth `12`), all 6 mutants caught.
  - `[VERIFIED-IR: LLVM 23]` Deterministic MLIR SHA-256 `88d3a6c4a577ce1066c65ee3df1903140c16c47dccd44ae5b1ae2679b0e7a2e1`; `mlir-opt --verify-diagnostics`, `mlir-translate`, `opt -passes=verify`, `clang -O2 -Werror` passed; `git ls-files '*.ll' '*.mlir'` empty.
  - `[DIFF-TESTED: Lean 4]` `41/41` `.export` + `7/7` `.lean` parity checks, Gate 7 + Gate 7b passed, and staged `DESTDIR=/tmp/tlean-stage make install` smoke test passed (`-v`, `-V`, `--features`, positive `.lean`, negative `.lean`, `--check-export`).
- **Commit scope**: `Task 81: v1.0.0 release documentation, Lesson 17, and clean-room verification`.

## 2026-12-16 - Task 82: Bitwise/Division/Trunc32 MLIR Ops & Native FIPS 180-4 SHA-256 (`SHA256Lower.lean`)

- **What changed**:
  - Extended `specs/lean/Titanium/Codegen/MLIR.lean` with 7 typed `MLIROp`s (`ori64`, `xori64`, `shli64`, `shrui64`, `divui64`, `remui64`, `trunci64to32`), their operational semantics in `evalOpsWith` and `evalOpsTrieWith`, and MLIR serialization in `printOp`.
  - Created `specs/lean/Titanium/Codegen/SHA256Lower.lean` (0 axioms) implementing native FIPS 180-4 SHA-256 (`@tlean_sha256_rotr32`, `@tlean_sha256_buf`, `@tlean_sha256_stream`, `@tlean_sha256_file`).
  - Wired `sha256LowerFuncs`, `fputc` extern, `str_wb`, and `--sha256 <file|->` CLI dispatch into `specs/lean/Titanium/Codegen/Lower.lean`.
  - Added `[PROVED: Lean 4]` theorems `eval_mlir_bitwise_div_trunc_ops` and `eval_tlean_sha256_rotr32_vec` in `specs/lean/Titanium/Metatheory/CodegenKernelSoundness.lean`.
  - Added Gate 7c differential SHA-256 tests in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]` `lake build` (`90` jobs, `0` warnings) + `Audit.lean`: `315 Kernel (0 axioms), 306 Frontend (0 axioms), 206 Metatheory, 322 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]` `IronTLA 0.18.0`: all 6 specs (`KernelEnvLifecycle` `4864`/`30017`/`17`, `ParallelTypeChecker` `33`/`74`/`10`, `InductiveKernelSafety` `60`/`131`/`10`, `ExprArenaSafety` `22522`/`41847`/`10`, `ExportCheckerSafety` `668`/`1834`/`7`, `NativeKernelSafety` `3888`/`15445`/`12`) + all 6 mutants caught.
  - `[VERIFIED-IR: LLVM 23]` Deterministic MLIR SHA-256 `538ca47f498ded5acf15019fde699c49fddf2f966d1f18679547a70022aad4a5`; `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, `clang -O2 -Werror` passed.
  - `[DIFF-TESTED: Lean 4]` Gate 7c verified `./build/tlean --sha256` against FIPS 180-4 vectors (`""`, `"abc"`, 56-byte vector) and `shasum -a 256` on `Level.lean` and `Lower.lean` (plus Gate 7 & 7b).
- **Commit scope**: `Task 82: bitwise/div/trunc32 MLIR ops and native FIPS 180-4 SHA-256`.

## 2026-12-16 - Add `VERSION` File (`1.0.0`)

- **What changed**:
  - Added root `VERSION` file containing `1.0.0`.
- **Verification**:
  - Verified `VERSION` contents match `1.0.0` in `README.md`, `CHANGELOG.md`, `SECURITY.md`, and `Lower.lean`.
- **Commit scope**: `Add VERSION file (1.0.0)`.

## 2026-12-16 - Task 83: Stage-2 Self-Hosting Formal Spec, Soundness Proofs & `SelfHostSafety` IronTLA Model

- **What changed**:
  - Created `specs/lean/Titanium/Codegen/SelfHost.lean` (0 axioms): constructive `SBinOp`/`SVal`/`SExpr` AST, deterministic fuel-bounded evaluator (`evalSExpr`), module import DAG cycle/topological-order checker (`hasImportCycle`, `topoOrderValid`), and byte-level project auditor (`auditSourceBytes`).
  - Created `specs/lean/Titanium/Metatheory/SelfHostSoundness.lean`: 13 `[PROVED: Lean 4]` theorems covering `evalSExpr` determinism/zero-fuel/arithmetic/`let`/`match`/projection, import DAG cycle detection, and `auditSourceBytes` rejection of `sorry`, `unsafe`, Unicode em-dash, and `/Users/` host paths.
  - Created `specs/tla/SelfHostSafety.{tla,cfg}` and `specs/tla/SelfHostSafety_Mutant.{tla,cfg}` modeling Stage 0 -> Stage 3 bootstrap fixed-point, audit gating, heap bounds, and monotone module loading.
  - Wired `SelfHost` and `SelfHostSoundness` into `Titanium.lean` and `Audit.lean`, added `SelfHostSafety.tla` `Spec-SHA256` provenance to `Lower.lean`/`MLIREmitter.lean`/`Main.lean`, and added `SelfHostSafety` + mutant to `tests/run_diff_tests.sh` Gate 3.
- **Verification**:
  - `[PROVED: Lean 4]` `lake build` (`94` jobs, `0` warnings) + `Audit.lean`: `315 Kernel (0 axioms), 306 Frontend (0 axioms), 219 Metatheory, 482 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]` `IronTLA 0.18.0`: all 7 specs (`KernelEnvLifecycle` `4864`/`30017`/`17`, `ParallelTypeChecker` `33`/`74`/`10`, `InductiveKernelSafety` `60`/`131`/`10`, `ExprArenaSafety` `22522`/`41847`/`10`, `ExportCheckerSafety` `668`/`1834`/`7`, `NativeKernelSafety` `3888`/`15445`/`12`, `SelfHostSafety` `34`/`65`/`12`) + all 7 mutants caught.
  - `[VERIFIED-IR: LLVM 23]` Deterministic MLIR SHA-256 `4f31ecd86f8fe7a1b75ecfd923d088aa593087ac25cc1d992d2066161cc8d3bc`; `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, `clang -O2 -Werror` passed.
  - `[DIFF-TESTED: Lean 4]` All Gate 7, 7b, and 7c differential tests passed.
- **Commit scope**: `Task 83: Stage-2 self-hosting spec, soundness proofs, and SelfHostSafety TLA+ model`.

## 2026-12-17 - Task 84: Native Multi-File Lean 4 Lexer, Module Loader & `--audit-project` CLI

- **What changed**:
  - Created `specs/lean/Titanium/Codegen/SelfHostParseLower.lean` (0 axioms): shared 32 MB `SH_HEAP_WORDS` + 32 MB `SH_SBUF_BYTES` arena layout and 12 lowered `MLIRFunc`s (`tlean_sh_hash_slice`, `tlean_sh_hash_tok`, `tlean_sh_append_tok`, `tlean_sh_skip_string`, `tlean_sh_skip_sstring`, `tlean_sh_skip_block_comment`, `tlean_sh_read_file`, `tlean_sh_audit_buf`, `tlean_sh_lex_buf`, `tlean_sh_index_module`, `tlean_sh_load_module`, `tlean_audit_project`).
  - Wired `--audit-project <dir>` into `specs/lean/Titanium/Codegen/Lower.lean` (`lowerMainCLI`, `buildKernelModule`, `str_flag_audit_project`, `str_audit_ok`, `str_err_audit`, updated help/usage strings).
  - Removed literal host-path strings from doc comments in `specs/lean/Titanium/Codegen/SelfHost.lean` and `specs/lean/Titanium/Metatheory/SelfHostSoundness.lean`.
  - Added `[PROVED: Lean 4]` theorems `shHashBytes_deterministic_distinct` and `selfHostParseLowerFuncs_contains_audit_project` in `specs/lean/Titanium/Metatheory/SelfHostSoundness.lean`.
  - Added Gate 7d in `tests/run_diff_tests.sh` verifying `./build/tlean --audit-project specs/lean` (exit `0`), nonexistent path (exit `2`), and 6 negative mutation tests (`sorry`, `unsafe`, `partial`, UTF-8 em-dash, absolute user-home path, and import cycle, all exit `1`).
- **Verification**:
  - `[PROVED: Lean 4]` `lake build` (`94` jobs, `0` warnings) + `Audit.lean`: `315 Kernel (0 axioms), 306 Frontend (0 axioms), 221 Metatheory, 588 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
  - `[MODEL-CHECKED: IronTLA]` `IronTLA 0.18.0`: all 7 specs + all 7 mutants caught (`KernelEnvLifecycle` `4864`/`30017`/`17`, `ParallelTypeChecker` `33`/`74`/`10`, `InductiveKernelSafety` `60`/`131`/`10`, `ExprArenaSafety` `22522`/`41847`/`10`, `ExportCheckerSafety` `668`/`1834`/`7`, `NativeKernelSafety` `3888`/`15445`/`12`, `SelfHostSafety` `34`/`65`/`12`).
  - `[VERIFIED-IR: LLVM 23]` Deterministic MLIR SHA-256 `aa4f3d5fe53f15a8494870146209ad5bbbe16f6b778e28c1a471bb75ad5741ab`; `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, `clang -O2 -Wno-override-module -Werror` passed.
  - `[DIFF-TESTED: Lean 4]` `IRONTLA=... make verify` exited `0` (Gates 0-7d all passed).
- **Commit scope**: `Task 84: native multi-file Lean 4 lexer, module loader, and --audit-project CLI`.

## 2026-12-17 - Docs: Rewrite `README.md` for Compact Readability

- **What changed**:
  - Rewrote `README.md` (59 lines) into a compact, scannable overview covering Quick Start, CLI usage, how the SDD pipeline works, current verified status (`[PROVED: Lean 4]`, `[MODEL-CHECKED: IronTLA]`, `[VERIFIED-IR: LLVM 23]`, `[DIFF-TESTED: Lean 4]`), scope, requirements, and documentation links.
- **Verification**:
  - Verified Gate 0 (`git ls-files '*.ll' '*.mlir'` empty), Gate 0b (zero Unicode em-dashes or en-dashes in `README.md`), and Gate 0c (zero hardcoded user-home paths in `README.md`).
- **Commit scope**: `Docs: rewrite README.md for compact readability`.

## 2026-12-17 - Docs: Simplify `README.md` to Plain Table-Free Style

- **What changed**:
  - Rewrote `README.md` in plain, casual, table-free language without complex formatting.
- **Verification**:
  - Verified Gate 0 (`git ls-files '*.ll' '*.mlir'` empty), Gate 0b (no Unicode em/en dashes in `README.md`), and Gate 0c (no user-home paths in `README.md`).
- **Commit scope**: `Docs: simplify README.md to plain table-free style`.

## 2026-12-17 - Task 85: Native Self-Hosting Lean 4 Evaluator, `--self-host`, & `--run`

- **What changed**:
  - Added `specs/lean/Titanium/Codegen/SelfHostEvalLower.lean` implementing the native Lean 4 AST/value/environment arena, layout-sensitive expression/pattern/definition parser (`EH_MIN_COL`), equational match & constructor/record/interpolated-string evaluator, `tlean_self_host`, and `tlean_run_lean_file`.
  - Enhanced `specs/lean/Titanium/Codegen/SelfHostParseLower.lean` (`SH_CTOR_QHASH`, `SH_CTOR_ARITY`, `SH_STRUCT_*`/`SH_SFIELD_*`, `cur_ns` tracking, `SH_SBUF_BYTES = 64 MB`) and wired `--self-host <root> <out.mlir>` and `--run <file.lean>` into `specs/lean/Titanium/Codegen/Lower.lean`.
  - Added `selfHostEvalLowerFuncs_contains_self_host` in `specs/lean/Titanium/Metatheory/SelfHostSoundness.lean`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed with 0 axioms on `selfHostEvalLowerFuncs` and `selfHostParseLowerFuncs`, zero warnings.
  - `[MODEL-CHECKED: IronTLA]`: `SelfHostSafety.tla` passed (`65` total states, `34` distinct states > 1) and `SelfHostSafety_Mutant.tla` was caught.
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `opt -passes=verify`, and `clang -O2 -Werror` compiled `build/tlean` cleanly.
  - `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-7d) exited `0`; `./build/tlean --self-host . generated/stage2/tlean_kernel.mlir` produced bit-for-bit identical SHA-256 (`8534800cc6e0c7055ac01b7012ca2ed1076e1c133befac670c571737b429c731`) matching Stage 1 `generated/tlean_kernel.mlir`.
- **Commit scope**: `Task 85: implement native --self-host and --run with Stage 1 == Stage 2 MLIR parity`.

## 2026-12-17 - Task 86: Stage 1 == Stage 2 == Stage 3 Bootstrap & Anti-Quine Gate 8

- **What changed**:
  - Added `stage2` build target to `Makefile` compiling `generated/stage2/tlean_kernel.mlir` to `build/tlean_stage2` via LLVM 23.
  - Added **Gate 8** to `tests/run_diff_tests.sh` (automatically exercised by `make verify` and `.github/workflows/ci.yml`): strips `lean`/`lake`/`elan` from `PATH`, verifies `Stage 1 == Stage 2 == Stage 3` MLIR SHA-256 bit-for-bit parity, runs a live source-mutation anti-quine check proving Stage 2 re-parses and hashes modified specs (`Spec-SHA256` updates for mutated `Level.lean`), and tests `build/tlean_stage2` on `--self-test`, `--audit-project`, `--run`, and positive/negative `.lean` kernel checks.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (315 Kernel, 306 Frontend, 222 Metatheory, 690 Codegen lowering 0 axioms, 77 Codegen stdlib-boundary allowlist only, 0 unsafe).
  - `[MODEL-CHECKED: IronTLA]`: All 7 TLA+ specs (`KernelEnvLifecycle` 4864 distinct, `ParallelTypeChecker` 33, `InductiveKernelSafety` 60, `ExprArenaSafety` 22522, `ExportCheckerSafety` 668, `NativeKernelSafety` 3888, `SelfHostSafety` 34) + 7 mutants passed.
  - `[VERIFIED-IR: LLVM 23]` & `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`.
- **Commit scope**: `Task 86: add make stage2 and Gate 8 Stage 1==2==3 bootstrap & anti-quine verification`.

## 2026-12-17 - Task 87: Public Lean 4 Surface Parity (`namespace`/`section`/`open`/`Bool`/`if`/`by` Tactics)

- **What changed**:
  - Extended `specs/lean/Titanium/Frontend/Surface.lean`, `specs/lean/Titanium/Codegen/SurfaceLower.lean`, `specs/lean/Titanium/Codegen/SurfaceParseLower.lean`, and `specs/lean/Titanium/Codegen/KernelLower.lean` with:
    - `namespace`, `end`, `section`, `open`, `private`, and `protected` declaration handling;
    - `Bool` (`true`, `false`, `Bool.rec` with constructive `RecInfo` rules and native `tlean_k_whnf` `Bool.rec` iota-reduction) plus `if <cond> then <t> else <e>`;
    - `by` tactic mode supporting `rfl`, `exact`, `assumption`, `intro`, and `apply` (including newline-separated multi-step tactic blocks).
  - Added `tests/positive/surface_parity.lean` and `tests/negative/bad_tactic_and_if.lean`, wired them into `specs/lean/Titanium/Codegen/Main.lean` (9 `.lean` parity checks) and `tests/run_diff_tests.sh` (Gate 7, Gate 7b, and Gate 8 on `build/tlean_stage2`), and proved `surface_accepts_if_and_tactics` and `surface_rejects_bad_rfl_tactic` in `specs/lean/Titanium/Metatheory/SurfaceSoundness.lean`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (315 Kernel 0 axioms, 335 Frontend 0 axioms, 224 Metatheory, 698 Codegen lowering 0 axioms, 77 Codegen stdlib-boundary allowlist only, 0 unsafe).
  - `[MODEL-CHECKED: IronTLA]`: All 7 TLA+ specs (`KernelEnvLifecycle` 4864 distinct, `ParallelTypeChecker` 33, `InductiveKernelSafety` 60, `ExprArenaSafety` 22522, `ExportCheckerSafety` 668, `NativeKernelSafety` 3888, `SelfHostSafety` 34) + 7 mutants passed.
  - `[VERIFIED-IR: LLVM 23]` & `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, confirming `Stage 1 == Stage 2 == Stage 3` parity and 3-oracle agreement (Official Lean 4 `4.37.0-rc2`, `Frontend.checkLeanSource`, `./build/tlean`, `./build/tlean_stage2`) on `surface_parity.lean` (0) and `bad_tactic_and_if.lean` (1).
- **Commit scope**: `Task 87: add namespace/open/Bool/if/by-tactic surface parity across Lean spec and native codegen`.

## 2026-12-17 - Task 88: `v2.0.0` Release Polish & Clean-Room Verification

- **What changed**:
  - Bumped `VERSION` and `specs/lean/Titanium/Codegen/Lower.lean` CLI strings (`--version`, `-V`, `--short-version`, `--features`, `--help`, usage error) to `2.0.0` (`stage2-self-hosted`, `--run`, `--self-host`), and updated `tests/run_diff_tests.sh` Gate 7b version assertions.
  - Updated `README.md`, `CHANGELOG.md`, `SECURITY.md`, `docs/TRACEABILITY.md`, `docs/TRUST_MODEL.md`, and `docs/LESSONS_LEARNED.md` (Lesson 18 retrospective) for `v2.0.0` self-hosting and public `.lean` surface parity.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (315 Kernel 0 axioms, 335 Frontend 0 axioms, 224 Metatheory, 698 Codegen lowering 0 axioms, 77 Codegen stdlib-boundary allowlist only, 0 unsafe).
  - `[MODEL-CHECKED: IronTLA]`: All 7 TLA+ specs (`KernelEnvLifecycle` 4864 distinct, `ParallelTypeChecker` 33, `InductiveKernelSafety` 60, `ExprArenaSafety` 22522, `ExportCheckerSafety` 668, `NativeKernelSafety` 3888, `SelfHostSafety` 34) + 7 mutants passed.
  - `[VERIFIED-IR: LLVM 23]` & `[DIFF-TESTED: Lean 4]`: Clean-room `make verify` (Gates 0-8) exited `0` including `Stage 1 == Stage 2 == Stage 3` parity without `lean`/`lake` in `PATH`, and `DESTDIR=/tmp/tlean-stage make install` verified `/usr/local/bin/tlean --version` (`2.0.0`), `--self-test`, and `--features`.
- **Commit scope**: `Task 88: release v2.0.0 self-hosted polish, docs, and clean-room verification`.

## 2026-12-17 - Task 89: Multi-File `import` Resolution, `-I <dir>`, & Generic `--audit-project`

- **What changed**:
  - Extended `specs/lean/Titanium/Frontend/Surface.lean` with `kwImport` (`60`), `SDecl.importDecl`, and constructive `0`-axiom `checkLeanModules` / `checkLeanProject` (cycle detection + missing-import rejection + deduplication), and proved `surface_project_accepts_import`, `surface_project_rejects_cycle`, and `surface_project_rejects_missing_import` in `specs/lean/Titanium/Metatheory/SurfaceSoundness.lean`.
  - Lowered multi-file `import` resolution and `-I <dir>` search-path registration in `specs/lean/Titanium/Codegen/SurfaceLower.lean`, `specs/lean/Titanium/Codegen/SurfaceParseLower.lean`, and `specs/lean/Titanium/Codegen/Lower.lean` (`@tlean_surf_import_mod`, `@tlean_surf_add_inc_dir`, `@tlean_surf_reg_parent_dir`, `@tlean_check_lean_stream_args`, `@tlean_check_lean_file_args`), including automatic entry-file parent-directory registration and cycle/dedup state tracking.
  - Generalized `lowerAuditProject` in `specs/lean/Titanium/Codegen/SelfHostParseLower.lean` to fall back cleanly from `Titanium.lean` to standalone `.lean` files or `Main.lean` when auditing external projects.
  - Added multi-file import fixtures under `tests/imports/` (`ImportLib.lean`, `import_main.lean`, `import_missing.lean`, `import_cycle_a.lean`, `import_cycle_b.lean`) and wired Gate 7b, Gate 7d, and Gate 8 assertions into `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed with 0 axioms on `checkLeanProject` and all Kernel/Frontend/non-boundary Codegen declarations.
  - `[MODEL-CHECKED: IronTLA]`: All 7 TLA+ specs (`KernelEnvLifecycle` 4864 distinct, `ParallelTypeChecker` 33, `InductiveKernelSafety` 60, `ExprArenaSafety` 22522, `ExportCheckerSafety` 668, `NativeKernelSafety` 3888, `SelfHostSafety` 34) + 7 mutants passed.
  - `[VERIFIED-IR: LLVM 23]` & `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, including `Stage 1 == Stage 2 == Stage 3` parity without `lean`/`lake` in `PATH`, multi-file import acceptance/cycle/missing rejection on both `build/tlean` and `build/tlean_stage2`, and `--audit-project tests/imports/import_main.lean`.
- **Commit scope**: `Task 89: add multi-file import resolution, -I search paths, and generic --audit-project`.

## 2026-12-17 - Task 90: Native `.olean` v2/v4 Binary Module Reader (`--check-olean` & `.olean` Import Loading)

- **What changed**:
  - Added constructive `0`-axiom `.olean` binary format specification `specs/lean/Titanium/Frontend/Olean.lean` (`parseOleanHeader`, `derefOleanPtr`, `validateOleanArray`, `validateOleanBytes` for `ver = 1, 2, 4`) and `[PROVED: Lean 4]` soundness theorems in `specs/lean/Titanium/Metatheory/OleanSoundness.lean` (`olean_rejects_empty`, `olean_rejects_bad_magic`, `olean_deref_bounds`, `olean_accepts_minimal_v2`), wired into `specs/lean/Titanium.lean` for `Audit.lean`.
  - Added `specs/tla/OleanLoaderSafety.{tla,cfg}` and `specs/tla/OleanLoaderSafety_Mutant.tla` (`[MODEL-CHECKED: IronTLA]`: `34` total states, `22` distinct states, depth `7`; mutant caught via `NoOutOfBoundsDeref`), wired into `Spec-SHA256` provenance across `MLIREmitter.lean`, `Lower.lean`, `Main.lean`, and `SelfHostEvalLower.lean`.
  - Implemented `specs/lean/Titanium/Codegen/OleanLower.lean` (`@tlean_olean_u64`, `@tlean_olean_u32`, `@tlean_olean_deref`, `@tlean_olean_hash_name`, `@tlean_olean_validate_buf`, `@tlean_check_olean_file`, `@tlean_olean_load_into_surf`), wired `--check-olean <file.olean>` into `Lower.lean`, and added `.olean` fallback import loading to `lowerSurfImportMod` in `SurfaceParseLower.lean`.
  - Added `--check-olean` and `.olean` import tests (covering `Level.olean` v4, corrupted/non-`.olean` rejection, missing file exit `2`, and `Mathlib.olean` / `RiemannZeta.olean` v2) to `tests/run_diff_tests.sh` Gates 7b & 8.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed with 0 axioms on `Frontend.Olean` and `OleanLower`.
  - `[MODEL-CHECKED: IronTLA]`: All 8 TLA+ specs (including `OleanLoaderSafety`: `22` distinct states > 1) + 8 mutants passed.
  - `[VERIFIED-IR: LLVM 23]` & `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, including `Stage 1 == Stage 2 == Stage 3` parity and `--check-olean` on both `build/tlean` and `build/tlean_stage2`.
- **Commit scope**: `Task 90: add native .olean v2/v4 validator, --check-olean CLI, and .olean import fallback`.

## 2026-12-17 - Task 91: UTF-8 Unicode Math Lexer, Extended Lean 4 Surface Syntax, and Parametric `.proj` Typing

- **What changed**:
  - Extended `specs/lean/Titanium/Frontend/Surface.lean` (constructive `0`-axiom) with full UTF-8 Unicode math tokens (`∀`, `∃`, `→`, `↦`, `↔`, `¬`, `∧`, `∨`, `≠`, `≤`, `≥`, `×`, `⟨`, `⟩`, `λ`, `·`, `ℕ`, Greek identifiers) and ASCII equivalents (`!=`, `<=`, `>=`, `<->`, `~`, `*`, `/`, `<`, `>`, `-`, `@`), extended surface syntax (`lemma`, `abbrev`, `noncomputable`/`scoped`/`local`, `open ... in`, `set_option`, `⟨a, b⟩` anonymous constructors, postfix `.1`/`.2` projections, `Not`/`Iff`/`Exists`/`Nat.{sub,mul,div,lt,le}`), `StructInfo` for `And`/`Prod`, and `[PROVED: Lean 4]` soundness regression theorems in `specs/lean/Titanium/Metatheory/SurfaceSoundness.lean`.
  - Fixed parametric `.proj` type inference in `specs/lean/Titanium/Codegen/KernelLower.lean` (`tlean_k_infer_type`) by walking the target type's app spine, substituting universe parameters, and instantiating both inductive parameters and prior projections before type checking.
  - Lowered all Task 91 prelude constants (`SCID_NOT`..`SCID_NAT_LE`, `StructInfo` for `SCID_AND`/`SCID_PROD`), UTF-8/ASCII lexer dispatch, and parser/elaborator rules in `specs/lean/Titanium/Codegen/SurfaceLower.lean` and `specs/lean/Titanium/Codegen/SurfaceParseLower.lean` (keeping comparisons tighter than logical connectives).
  - Added `tests/positive/unicode_and_syntax.lean` and `tests/negative/bad_unicode_syntax.lean`, and wired both into `tests/run_diff_tests.sh` Gates 7b & 8.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel 0 axioms, `398` Frontend 0 axioms, `742` Codegen lowering 0 axioms), including `surface_accepts_unicode_and_extended_syntax` and `surface_rejects_bad_unicode_ne`.
  - `[MODEL-CHECKED: IronTLA]`: All 8 TLA+ specs (`KernelEnvLifecycle` 4864, `ParallelTypeChecker` 33, `InductiveKernelSafety` 60, `ExprArenaSafety` 22522, `ExportCheckerSafety` 668, `NativeKernelSafety` 3888, `SelfHostSafety` 34, `OleanLoaderSafety` 22 distinct states) + 8 mutants passed.
  - `[VERIFIED-IR: LLVM 23]` & `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, including `Stage 1 == Stage 2 == Stage 3` parity and `unicode_and_syntax.lean` / `bad_unicode_syntax.lean` differential checks on official Lean 4, `build/tlean`, and `build/tlean_stage2`.
- **Commit scope**: `Task 91: add UTF-8 Unicode math lexer, extended Lean 4 surface syntax, and parametric proj typing`.


## 2026-12-17 - Task 92: Implicit `{x}` Arguments, First-Order Unification, `_` Holes, `@f`, and Typeclasses (`class`/`instance`/`[Inst]`)

- **What changed**:
  - Created `specs/tla/ElaboratorSafety.{tla,cfg}` and `specs/tla/ElaboratorSafety_Mutant.{tla,cfg}` modeling metavariable allocation, occurs-check, unification, backtracking snapshots, and the `NoMVarEscapesToKernel` invariant; wired `ElaboratorSafety.tla` into `Spec-SHA256` provenance across `Main.lean`, `MLIREmitter.lean`, `Lower.lean`, `SelfHostEvalLower.lean`, and `tests/run_diff_tests.sh`.
  - Extended `specs/lean/Titanium/Frontend/Surface.lean` (constructive `0`-axiom) with `{x}`/`[x]`/`[T]` binder info, `_` holes, `@f` explicit mode, `(e : T)` type ascription, `MVarState`, constructive `exprEqb` + `unifyExpr`, `synthInstance` (local context + global instance backtracking), `elabAppWithImplicits`, `class`/`instance` (`:=` / `where`), and `elabClassFieldProjs`; added `[PROVED: Lean 4]` theorems `surface_accepts_implicits_and_typeclasses`, `surface_rejects_missing_instance`, and `surface_rejects_unification_mismatch` in `specs/lean/Titanium/Metatheory/SurfaceSoundness.lean`.
  - Lowered all elaborator and typeclass features to MLIR in `specs/lean/Titanium/Codegen/SurfaceLower.lean` and `specs/lean/Titanium/Codegen/SurfaceParseLower.lean` (`@tlean_surf_mvar_{alloc,deref}`, `@tlean_surf_has_mvar`, `@tlean_surf_zonk`, `@tlean_surf_infer_m`, `@tlean_surf_unify`, `@tlean_surf_synth_inst`, `@tlean_surf_resolve_insts`, `@tlean_surf_is_pi_binder`, `@tlean_surf_check_inst`, `class` field projections, `structure`/`class` `.mk` implicit params, and `NoMVarEscapesToKernel` guards before kernel commit).
  - Added `tests/positive/implicits_and_typeclasses.lean`, `tests/negative/bad_missing_instance.lean`, and `tests/negative/bad_unify_mismatch.lean` and wired them into `tests/run_diff_tests.sh` Gates 7b & 8.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel 0 axioms, `470` Frontend 0 axioms, `229` Metatheory, `778` Codegen lowering 0 axioms, `77` stdlib-boundary, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `ElaboratorSafety.tla` (`4612` total states, `1747` distinct states, depth `15`; mutant caught `NoMVarEscapesToKernel`; `irontla 0.20.1`) + all 8 prior TLA+ specs and mutants passed.
  - `[VERIFIED-IR: LLVM 23]` & `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, including `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity and differential tests on official Lean 4 (`4.37.0-rc2`), `build/tlean`, and `build/tlean_stage2`.
- **Commit scope**: `Task 92: add implicit {x} arguments, MVar unification, _/@, and typeclass resolution`.


## 2026-12-17 - Task 93: Expanded `by` Tactic Engine (`have`, `let`, `constructor`, `left`/`right`, `use`/`exists`, `refine`, `trivial`, `contradiction`, `cases`, `rw`, `simp`, `ext`, multi-`intro`)

- **What changed**:
  - Extended `specs/lean/Titanium/Frontend/Surface.lean` (constructive `0`-axiom) with `Tok.larrow` (`←` / `<-`), `?_` hole tokenization, `Not` unfolding (`lam Prop (forall bvar0 False)`), `Eq.symm`, `Eq.subst`, and `funext` in `preludeEnv`/`preludeSyms`, `replaceExpr`, `tacFindFalse`, `tacFindContra`, `tacTrivialBody`, and 13 expanded `by` tactics (`have`, `let`, `constructor`, `left`/`right`, `use`/`exists`, `refine`, `trivial`, `contradiction`, `cases`, `rw`, `simp`, `ext`, multi-`intro`).
  - Added `[PROVED: Lean 4]` soundness theorems `surface_accepts_expanded_tactics`, `surface_rejects_bad_rw_tactic`, and `surface_rejects_bad_cases_tactic` in `specs/lean/Titanium/Metatheory/SurfaceSoundness.lean`.
  - Lowered all expanded tactic combinators, prelude constants (`SCID_EQ_SYMM`, `SCID_EQ_SUBST`, `SCID_FUNEXT`), `←`/`<-`/`?_` lexer tokens, and `letE` (`tag 6`) vs `natVal` (`tag 7`) handling in `specs/lean/Titanium/Codegen/SurfaceLower.lean` and `specs/lean/Titanium/Codegen/SurfaceParseLower.lean` (`@tlean_surf_{skip_tac_sep,is_tac_start,e_eq,replace_expr,find_assumption,find_false,find_contra}`, `@tlean_surf_tac_{trivial,contradiction,intro_loop,refine_subs,ext,rw_loop,rw,cases}`).
  - Added `tests/positive/tactics_suite.lean` and `tests/negative/bad_expanded_tactics.lean`, wired both into `tests/run_diff_tests.sh` Gates 7b & 8, and updated `docs/TRACEABILITY.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `538` Frontend `0` axioms, `235` Metatheory, `797` Codegen lowering `0` axioms, `77` stdlib-boundary, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.20.1` passed all 9 TLA+ specs (`KernelEnvLifecycle` `4864`, `ParallelTypeChecker` `33`, `InductiveKernelSafety` `60`, `ExprArenaSafety` `22522`, `ExportCheckerSafety` `668`, `NativeKernelSafety` `3888`, `SelfHostSafety` `34`, `OleanLoaderSafety` `22`, `ElaboratorSafety` `1747` distinct states) + all 9 mutants caught.
  - `[VERIFIED-IR: LLVM 23]` & `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, including `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity and differential checks on official Lean 4 (`4.37.0-rc2`), `build/tlean`, and `build/tlean_stage2`.
- **Commit scope**: `Task 93: expand by tactic engine (have, let, constructor, left/right, use, refine, trivial, contradiction, cases, rw, simp, ext)`.


## 2026-12-17 - Task 94: Mathlib-Scale Kernel Arenas, Closed-Expr DAG Memoization, General `#REC` Iota Reduction, & Live `data/riemann_proof` Export Verification

- **What changed**:
  - Extended `specs/lean/Titanium/Frontend/Export.lean` (constructive `0`-axiom) with `ExportItem.recursor`, `parseRecRulesGo`, `recRulesCtorsOk`, and `#REC` parsing/kernel validation.
  - Extended `specs/tla/NativeKernelSafety.{tla,cfg}` with `tyCache`, `CacheClosedType`, and `TyCacheValid` invariants.
  - Scaled `specs/lean/Titanium/Codegen/KernelLower.lean` (`K_HEAP_WORDS = 27262976`, `U_CAP = 262144`, `E_CAP = 2097152`, `C_CAP = 262144`, `P_CAP = 2097152`, `CTX_CAP = 1024`, `WORK_CAP = 16384`, `OFF_E_TY_CACHE`), added `K_CTX_LEN == 0` DAG type-cache memoization in `tlean_k_infer_type`, added `@tlean_k_reg_rec` and `@tlean_k_reduce_rec` (hooked into `tlean_k_whnf`), and fixed `tlean_k_u_norm` (`max(succ a, succ b)` distribution and `imax(x, succ y)` delegation so `imax(1, 1) = 1`); shifted `SurfaceLower.lean` scratch offsets to `K_SCRATCH_BASE` (`22100000`) and updated `ExportLower.lean` `#REC` dispatch + `2M`/`256K` bounds.
  - Added `eval_tlean_k_infer_type_memo_hit`, `eval_tlean_k_reg_rec_ok`, `eval_tlean_k_reduce_rec_iota`, and `eval_tlean_k_u_eq_imax_1_1` in `specs/lean/Titanium/Metatheory/CodegenKernelSoundness.lean`.
  - Added `tests/export/valid_rec_iota.export` and `tests/export/reject_rec_bad_ctor.export` (updating `reject_def_oob.export` to `#DEF 300000 2 1` and `Main.lean` to `43` parity checks), extended `tests/positive/live_export_oracle.lean` with `MyBool.rec` and `myRecIota`, and added a 30k-node/5k-const $2^{35}$ DAG stress test plus live `data/riemann_proof` (`Batteries.Logic`, Lean `4.33.1`) `.export` kernel verification in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `539` Frontend `0` axioms, `241` Metatheory, `807` Codegen lowering `0` axioms, `77` stdlib-boundary, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.20.1` passed all 9 TLA+ specs (`NativeKernelSafety`: `59293` total states, `14580` distinct states, depth `15`; `KernelEnvLifecycle` `4864`, `ParallelTypeChecker` `33`, `InductiveKernelSafety` `60`, `ExprArenaSafety` `22522`, `ExportCheckerSafety` `668`, `SelfHostSafety` `34`, `OleanLoaderSafety` `22`, `ElaboratorSafety` `1747` distinct states) + all 9 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 5c9b23b1e9164b2a69761c8a7b7cc50ae5977a64b0bb70c2a9ba700efbf23904`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, including `43` `tlean-emit` parity checks, `20` valid + `26` negative `.export` fixtures, live `MyBool.rec` triple-oracle parity, 30k-node/5k-const DAG stress test, live `Batteries.Logic` `.export` slice (`0` accept / `1` tampered), and `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity.
- **Commit scope**: `Task 94: scale kernel arenas, add DAG type memoization, general #REC iota, and Riemann/Mathlib export verification`.


## 2026-12-17 - Task 95: `v3.0.0` Release Polish, End-to-End `data/riemann_proof` & Stage-2 Parity, Lesson 19, and Clean-Room Audit

- **What changed**:
  - Bumped CLI version strings to `3.0.0` in `specs/lean/Titanium/Codegen/Lower.lean` (`str_version`, `str_short_version`, `str_features`, `str_help_1`).
  - Expanded `tests/run_diff_tests.sh` Gate 7b (`Mathlib/NumberTheory/LSeries/Dirichlet.olean`, `Batteries.olean`, `3.0.0` version assertions) and Gate 8 (`tlean_stage2` on `tactics_suite.lean`, `bad_expanded_tactics.lean`, `valid_rec_iota.export`, `reject_rec_bad_ctor.export`, and `generated/tests/riemann_env_live.export`).
  - Updated `README.md`, `CHANGELOG.md` (`[3.0.0]`), `SECURITY.md`, and appended `Lesson 19` (Step 9 retrospective on tag collisions, Frontend axiom hygiene, direct sparse-heap `rfl` proofs, and universe `imax`/`max` normalization) to `docs/LESSONS_LEARNED.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: Clean-room `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `539` Frontend `0` axioms, `241` Metatheory, `807` Codegen lowering `0` axioms, `77` stdlib-boundary, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.20.1` passed all 9 TLA+ specs (`KernelEnvLifecycle` `4864`/`30017` depth `17`, `ParallelTypeChecker` `33`/`74` depth `10`, `InductiveKernelSafety` `60`/`131` depth `10`, `ExprArenaSafety` `22522`/`41847` depth `10`, `ExportCheckerSafety` `668`/`1834` depth `7`, `NativeKernelSafety` `14580`/`59293` depth `15`, `SelfHostSafety` `34`/`65` depth `12`, `OleanLoaderSafety` `22`/`43` depth `12`, `ElaboratorSafety` `1747`/`4612` depth `15`) + all 9 mutants caught.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 9770d999e6a593d7ca6611a388458401f5b867c5007ec6d3133bad93ecd9fb58`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: Clean-room `make verify` (Gates 0-8) exited `0`, including `Stage 1 == Stage 2 == Stage 3` parity; staged `DESTDIR` `make install` smoke test (`--version` `3.0.0`, `--self-test`, `tactics_suite.lean`, `unicode_and_syntax.lean`, `implicits_and_typeclasses.lean`, `valid_rec_iota.export`, `riemann_env_live.export`, and `RiemannZeta.olean`) passed; `git ls-files '*.ll' '*.mlir'` empty.
- **Commit scope**: `Task 95: release v3.0.0, expand Stage-2 and Riemann verification, append Lesson 19, and complete clean-room audit`.


## 2026-12-17 - Task 96: Riemann-Syntax Parity, Dotted Projections, & Parser Non-Hang Progress Guards

- **What changed**:
  - Extended `specs/tla/ElaboratorSafety.{tla,cfg}` and `specs/tla/ElaboratorSafety_Mutant.{tla,cfg}` with `parsePos`, `parseStuck`, `ParserAdvance`, `ParserStop`, and the `ParserNoNonAdvancingLoop` invariant (`[MODEL-CHECKED: IronTLA]`: `19544` total states, `5241` distinct states, depth `17`; mutant caught).
  - Extended `specs/lean/Titanium/Frontend/Surface.lean` (constructive `0`-axiom) with `Tok.kwFrom` (`81`), `parseBareIdents` and bare typed binders in `parseForallBody`, `¬∃`/`¬∀` prefix chaining and unary `-` (`Neg.neg`) in `parseAtom`, `show T from e`, `open scoped` (handling `open`/`section`/`end` vs `variable` lookahead), `variable (...)`, and dotted field/method projection (`lookupSymByCid`, `splitLastDotGo`, `headConstCid?`), plus `[PROVED: Lean 4]` theorem `surface_accepts_riemann_syntax` in `specs/lean/Titanium/Metatheory/SurfaceSoundness.lean`.
  - Fixed stale scratch offsets in `specs/lean/Titanium/Codegen/SurfaceLower.lean` (`OFF_S_TMP_U`, `OFF_S_C_NAME_HASH`, `kwCheckOp` for `"from"` -> `81` with `lowerSurfClassify.retVal := R "k37"`) and `specs/lean/Titanium/Codegen/SurfaceParseLower.lean` (`S_NO_IMPL`, `OFF_S_IAP_SCRATCH`), lowered `@tlean_surf_dot_proj`, `@tlean_surf_resolve_dotted`, `show ... from ...`, `¬∃`/`¬∀`, unary `-`, `.field` projection, `open scoped`, `variable (...)`, `r_fa` bare binders, and monotonic `S_POS` progress guards in `fnb`, `fab`, `pib`, and `db`.
  - Added `tests/positive/riemann_syntax_parity.lean` and `tests/negative/bad_riemann_syntax.lean`, wired both plus unary `-` stdin check, malformed `∀` anti-hang check, and `data/riemann_proof/src/Statements.lean` non-hang check into `tests/run_diff_tests.sh` Gate 7b, and updated `docs/TRACEABILITY.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `546` Frontend `0` axioms, `242` Metatheory, `811` Codegen lowering `0` axioms, `77` stdlib-boundary, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.20.3` passed all 9 TLA+ specs (`ElaboratorSafety`: `19544` total states, `5241` distinct states, depth `17`, plus `KernelEnvLifecycle`, `ParallelTypeChecker`, `InductiveKernelSafety`, `ExprArenaSafety`, `ExportCheckerSafety`, `NativeKernelSafety`, `SelfHostSafety`, `OleanLoaderSafety`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 3731928cd1fe401e7f04e060eb075a4e70d99ff53fac2997159fb090c7960383`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, including `8` positive + `10` negative `.lean` parity checks, unary `-` and malformed `∀` anti-hang checks, `Statements.lean` non-hang check, and `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity.
- **Commit scope**: `Task 96: fix forall bare-binder loop, add Riemann surface syntax parity and dotted projections`.


## 2026-12-17 - Task 97: True `.olean` v2/v4 Compacted-Region Deserializer, Transitive Imports, & `--inspect-olean` / `--verify-olean-kernel`

- **What changed**:
  - Extended `specs/tla/OleanLoaderSafety.{tla,cfg}` and `specs/tla/OleanLoaderSafety_Mutant.tla` with `MaxImportDepth = 2`, `MaxExprNodes = 4`, `LoadImport`, `DecodeExprNode`, `DecodeExprMemoHit`, `ImportDepthBounded`, and `ExprNodesBounded` (`[MODEL-CHECKED: IronTLA]`: `33924` total states, `514` distinct states, depth `15`; mutant caught).
  - Extended `specs/lean/Titanium/Frontend/Olean.lean` (constructive `0`-axiom: `decodeOleanString`, `decodeOleanName`, `decodeOleanLevel`, `decodeOleanLevelList`, `decodeOleanExpr`, `OleanModuleSummary`, `inspectOleanBytes`, `oleanNatToAsciiBytes`) and `specs/lean/Titanium/Metatheory/OleanSoundness.lean` (`[PROVED: Lean 4]`: `olean_inspect_minimal_v2`, `olean_inspect_rejects_bad_magic`, `olean_inspect_axiom_const`).
  - Scaled `specs/lean/Titanium/Codegen/SurfaceLower.lean` and `SurfaceParseLower.lean` to `S_SYM_CAP = 65536`, added `O(1)` open-addressing symbol hash table (`OFF_S_SYM_HT`, `131072` slots), scaled `S_IMP_CAP = 1024`, and added `.olean` DAG memoization cache (`S_OL_GEN`, `OFF_S_OL_MEMO_{K,V,GEN}`).
  - Implemented full v2/v4 `.olean` compacted-region deserializer and CLI tools in `specs/lean/Titanium/Codegen/OleanLower.lean` and `Lower.lean` (`fread` up to `32` MB, `Name.num`, `Level`, `Expr` tags `0..11`, all `ConstantInfo` tags `0..7` including `rec` rules, binder info/arity extraction, transitive `ModuleData.imports` resolution, `--inspect-olean`, and `--verify-olean-kernel`).
  - Added Stage 1 & Stage 2 tests in `tests/run_diff_tests.sh` Gates 7b & 8 for `--inspect-olean`, `--verify-olean-kernel`, corrupted/missing `.olean` rejection, and `import Titanium.Kernel.Level` typechecking, plus conditional v2 Mathlib/Batteries checks (`Batteries/Logic.olean`, `Mathlib/NumberTheory/LSeries/RiemannZeta.olean`), and updated `docs/TRACEABILITY.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `546` Frontend `0` axioms, `242` Metatheory, `834` Codegen lowering `0` axioms, `77` stdlib-boundary, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.20.3` passed all 9 TLA+ specs (`OleanLoaderSafety`: `33924` total states, `514` distinct states, depth `15`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 335c96b1b500eb746a98172e9928ed540cdc3b613886918f15edf0d4490fcdc8`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, including `v4` `Level.olean` (`consts=87`, `exprs=2867`, `levels=112`), `v2` `Batteries/Logic.olean` (`consts=34`, `exprs=755`, `levels=65`), `v2` `RiemannZeta.olean` (`consts=39`, `exprs=936`, `levels=13`), and `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity.
- **Commit scope**: `Task 97: implement true v2/v4 .olean compacted-region deserializer, transitive imports, and --inspect-olean / --verify-olean-kernel`.

## 2026-12-17 - Task 98: Mathlib-Grade Tactics (`obtain`, `rcases`, `unfold`, `show`, `rw/simp at h`, `by_cases`, `by_contra`, `push_neg`, `subst`, `congr`, `specialize`, `clear`, `exfalso`, `norm_num`, `omega`, `linarith`, `ring`)

- **What changed**:
  - Extended `specs/lean/Titanium/Frontend/Surface.lean` (constructive `0`-axiom) and `specs/lean/Titanium/Codegen/SurfaceLower.lean` with 12 standard prelude constants (`CID 44..55`: `Exists.elim`, `Classical.em`, `Classical.byContradiction`, `congr`, `Eq.trans`, `Nat.le_refl`, `Nat.le_trans`, `Nat.lt_irrefl`, `Nat.add_comm`, `Nat.add_assoc`, `Nat.add_zero`, `Nat.zero_add`).
  - Added constructive `asNot?`/`asNotWhnf?`, `elabRwAtRules`, `elabSpecializeArgs`, `tacDecisionBody`, and elaboration for `obtain`, `rcases`, `unfold`, `show`, `rw [...] at h`, `simp [...] at h`, `by_cases`, `by_contra`, `push_neg` (goal and `at h`), `subst`, `congr`, `specialize`, `clear`, `exfalso`, `norm_num`, `omega`, `linarith`, and `ring` in `Surface.lean`, plus `[PROVED: Lean 4]` theorems `surface_accepts_mathlib_tactics` and `surface_rejects_bad_clear_and_omega` in `specs/lean/Titanium/Metatheory/SurfaceSoundness.lean`.
  - Lowered all 16 tactics and `@tlean_surf_unwrap_not` in `specs/lean/Titanium/Codegen/SurfaceParseLower.lean`, and added a Pi/MVar type guard to `@tlean_surf_parse_app` to prevent multi-line tactic blocks from consuming subsequent tactics as function arguments.
  - Added `tests/positive/mathlib_tactics_suite.lean`, `tests/negative/bad_mathlib_tactics.lean`, and inline positive (`by_contra`, `push_neg`, `norm_num`, `ring`, `linarith`) + 7 adversarial negative checks to `tests/run_diff_tests.sh` Gates 7b & 8, and updated `docs/TRACEABILITY.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `591` Frontend `0` axioms, `244` Metatheory, `856` Codegen lowering `0` axioms, `77` stdlib-boundary, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.20.3` passed all 9 TLA+ specs (`KernelEnvLifecycle`: `30017`/`4864` depth `17`, `ParallelTypeChecker`: `74`/`33` depth `10`, `InductiveKernelSafety`: `131`/`60` depth `10`, `ExprArenaSafety`: `41847`/`22522` depth `10`, `ExportCheckerSafety`: `1834`/`668` depth `7`, `NativeKernelSafety`: `59293`/`14580` depth `15`, `SelfHostSafety`: `65`/`34` depth `12`, `ElaboratorSafety`: `19544`/`5241` depth `17`, plus `OleanLoaderSafety`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: bf1df5e7ec5742f03539474ba2ba82e2ded5e810182a2f5785eefac98fa7f97f`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, including `lean -DwarningAsError=true` vs `./build/tlean` & `./build/tlean_stage2` on `mathlib_tactics_suite.lean`, `bad_mathlib_tactics.lean`, inline positive/negative tactic checks, and `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity.
- **Commit scope**: `Task 98: implement Mathlib-grade tactics (obtain, rcases, unfold, show, rw/simp at h, by_cases, by_contra, push_neg, subst, congr, specialize, clear, exfalso, norm_num, omega, linarith, ring)`.

## 2026-12-17 - Task 99: Exact-Size `.olean` Loader & End-to-End `data/riemann_proof` Verification

- **What changed**:
  - Declared `malloc`, `fseek`, and `ftell` libc externs in `specs/lean/Titanium/Codegen/Lower.lean` and added `@tlean_olean_file_size` in `specs/lean/Titanium/Codegen/OleanLower.lean`, replacing the 4 fixed `calloc(33554432, 1)` + `fread` allocations with exact-size `malloc(fsz)` reads.
  - Added `tests/positive/riemann_proof_kernel_check.lean` (mirroring the `Statements.lean` -> `MainTheorems.lean` -> `Main.lean` Riemann Hypothesis theorem dependency chain with Mathlib-style tactics) and `tests/negative/bad_riemann_proof.lean`.
  - Extended `tests/run_diff_tests.sh` Gates 7b & 8 with `riemann_proof_kernel_check.lean`, `bad_riemann_proof.lean`, conditional `--inspect-olean` + `--verify-olean-kernel` checks on live `data/riemann_proof` Mathlib `.olean` modules (`RiemannZeta.olean`, `DirichletContinuation.olean`, `DirichletCharacter/Basic.olean`, `Complex/Basic.olean`, `Mathlib.olean`), and live transitive `import Mathlib.Init`, and updated `docs/TRACEABILITY.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `591` Frontend `0` axioms, `244` Metatheory, `857` Codegen lowering `0` axioms, `77` stdlib-boundary, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.20.6` passed all 9 TLA+ specs (`KernelEnvLifecycle`: `30017`/`4864` depth `17`, `ParallelTypeChecker`: `74`/`33` depth `10`, `InductiveKernelSafety`: `131`/`60` depth `10`, `ExprArenaSafety`: `41847`/`22522` depth `10`, `ExportCheckerSafety`: `1834`/`668` depth `7`, `NativeKernelSafety`: `59293`/`14580` depth `15`, `SelfHostSafety`: `65`/`34` depth `12`, plus `OleanLoaderSafety` and `ElaboratorSafety`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 408e3a7c23a6261309d7de09e619302aca0aaa8983ec2b44f03058631e5e26c0`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0`, including `lean -DwarningAsError=true` vs `./build/tlean` & `./build/tlean_stage2` on `riemann_proof_kernel_check.lean` and `bad_riemann_proof.lean`, live `data/riemann_proof` Mathlib `.olean` kernel verification (`RiemannZeta`: `259`/`1048`/`14`, `DirichletContinuation`: `269`/`1673`/`27`, `DirichletCharacter/Basic`: `380`/`4115`/`214`, `Complex/Basic`: `745`/`4685`/`170`, `Mathlib.olean`: `ver=2 imports=8315`), live `import Mathlib.Init` (`0.523s`), and `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity.
- **Commit scope**: `Task 99: exact-size .olean I/O and end-to-end data/riemann_proof kernel & Mathlib verification`.

## 2026-12-17 - Task 100: `v4.0.0` Release Polish, Lesson 20, & Clean-Room Self-Hosting Verification

- **What changed**:
  - Bumped `tlean` version metadata to `4.0.0` (`str_version`, `str_short_version`, `str_features`, `str_help_1`) in `specs/lean/Titanium/Codegen/Lower.lean` and updated `tests/run_diff_tests.sh` assertions to `4.0.0`.
  - Updated `README.md` (`--inspect-olean`, `--verify-olean-kernel`, `v4.0.0` capabilities), `CHANGELOG.md` (`[4.0.0]` release notes for Tasks 96-100), and appended `Lesson 20` to `docs/LESSONS_LEARNED.md` (Step 9 Adversarial Retrospective & Gate Hardening).
- **Verification**:
  - `[PROVED: Lean 4]`: Clean-room `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `591` Frontend `0` axioms, `244` Metatheory, `857` Codegen lowering `0` axioms, `77` stdlib-boundary, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.20.6` passed all 9 TLA+ specs (`KernelEnvLifecycle`: `30017`/`4864`, `ParallelTypeChecker`: `74`/`33`, `InductiveKernelSafety`: `131`/`60`, `ExprArenaSafety`: `41847`/`22522`, `ExportCheckerSafety`: `1834`/`668`, `NativeKernelSafety`: `59293`/`14580`, `SelfHostSafety`: `65`/`34`, plus `OleanLoaderSafety` and `ElaboratorSafety`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Clean-room deterministic MLIR (`SHA-256: 70a4b49cdd846eabcee1a9f11c27014194e587360e76dd47c2af75b16c9d8958`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean, `git ls-files '*.ll' '*.mlir'` empty.
  - `[DIFF-TESTED: Lean 4]`: Clean-room `make verify` (Gates 0-8) exited `0` with `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity, and `make install DESTDIR=... PREFIX=/usr/local` installed `tlean` `4.0.0` passing `--self-test`.
- **Commit scope**: `Task 100: release TitaniumLEAN v4.0.0 with clean-room verification and Lesson 20`.

## 2026-12-17 - Task 101: Full-Mathlib `.olean` Scaling, `O(1)` Import Hash Table, Opaque-Theorem Fast Path, & `LEAN_PATH`

- **What changed**:
  - Extended `specs/tla/OleanLoaderSafety.{tla,cfg}` with `verifyMode`, `thmDecoded`, `impHTCount`, `LoadOpaqueThm`, `OpaqueThmSkipped`, and `ImportHTConsistent` (`[MODEL-CHECKED: IronTLA]`: `35208` total states, `1028` distinct states, depth `15`; mutant caught).
  - Scaled heap and surface arenas across `KernelLower.lean`, `ExportLower.lean`, `SurfaceLower.lean`, and `SurfaceParseLower.lean` to `K_HEAP_WORDS = 92000000` (`512K` universes/consts/symbols, `8M` exprs/pools, `16K` imports, `256K` `.olean` memo, `4K` instances) and updated `tests/export/reject_def_oob.export` to `#DEF 600000 2 1`.
  - Added `@tlean_surf_imp_{lookup,insert}` (`O(1)` open-addressing import hash table) in `SurfaceLower.lean`, `@tlean_surf_add_lean_path` (`getenv("LEAN_PATH")`) in `Lower.lean`/`SurfaceParseLower.lean`, and opaque-theorem fast path (`%decode_thm`), `c55` prelude protection, and `OFF_S_C_NAME_HASH` population in `OleanLower.lean`.
  - Wired `LEAN_PATH` and live transitive `import Mathlib.NumberTheory.LSeries.RiemannZeta` into `tests/run_diff_tests.sh` Gates 7b & 8, and updated `docs/TRACEABILITY.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `591` Frontend `0` axioms, `244` Metatheory, `863` Codegen lowering `0` axioms, `77` stdlib-boundary, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 0.20.6` passed all 9 TLA+ specs (`OleanLoaderSafety`: `35208` total states, `1028` distinct states, depth `15`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 7a7b36a34b9a9d0e542590ffa87e2bca055e653b8726b102935c060d6b9fed86`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: Live transitive `import Mathlib.NumberTheory.LSeries.RiemannZeta` (`1.26s` user / `1.59s` sys, `rc=0`), `import Mathlib.NumberTheory.LSeries.DirichletContinuation` (`2.46s` user / `2.12s` sys, `rc=0`), `LEAN_PATH` `import Mathlib.Init` (`1.561s`, `rc=0`), and full `make verify` (Gates 0-8, `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity) passed.
- **Commit scope**: `Task 101: scale arenas for full Mathlib, add O(1) import HT, opaque-theorem fast path, and LEAN_PATH`.

## 2026-12-17 - Task 102: Polymorphic `OfNat`/Ops/`Coe`, Unicode `ℂ`/`ℝ`/`ℤ`/`ℚ` Aliases, & `attribute`/`run_cmd` Support

- **What changed**:
  - Extended `specs/lean/Titanium/Frontend/Surface.lean` and `specs/lean/Titanium/Metatheory/SurfaceSoundness.lean` with core prelude classes `OfNat`, `Add`, `Sub`, `Mul`, `Div`, `Neg`, `LT`, `LE`, `Coe` (`cidOfNat := 56` .. `cidCoeCoe := 82`), polymorphic literal/operator/coercion elaboration, `ℂ`/`ℝ`/`ℤ`/`ℚ` -> `Complex`/`Real`/`Int`/`Rat` aliases, `attribute`/`run_cmd` skipping (`isTopDeclStartTok`/`skipToNextDecl`), and `surface_accepts_polymorphic_riemann_ops` / `surface_rejects_missing_add_instance`.
  - Lowered `SCID_OF_NAT := 56` .. `SCID_COE_COE := 82` in `specs/lean/Titanium/Codegen/SurfaceLower.lean`, updated `keep_pre <= 82` in `specs/lean/Titanium/Codegen/OleanLower.lean`, added `@tlean_surf_synth_poly_op` plus `OfNat`/`Coe`/polymorphic ops/`attribute`/`run_cmd` lowering and `tlean_surf_zonk` mvar-safe type checks in `specs/lean/Titanium/Codegen/SurfaceParseLower.lean`, and doubled self-host evaluation arenas (`SH_SBUF_BYTES = 134217728`, `EBUF_WORDS = 67108864`) in `SelfHostParseLower.lean`/`SelfHostEvalLower.lean`.
  - Added `tests/positive/mathlib_polymorphic_riemann.lean`, `tests/negative/bad_polymorphic_ops.lean`, and Unicode `ℂ`/`ℝ`/`ℤ`/`ℚ` + `run_cmd` + `attribute` checks to `tests/run_diff_tests.sh` (Gates 7b & 8), and updated `docs/TRACEABILITY.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `246` Metatheory, `891` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.0` passed all 9 TLA+ specs (`KernelEnvLifecycle`: `30017`/`4864`, `ParallelTypeChecker`: `74`/`33`, `InductiveKernelSafety`: `131`/`60`, `ExprArenaSafety`: `41847`/`22522`, `ExportCheckerSafety`: `1834`/`668`, `NativeKernelSafety`: `59293`/`14580`, `SelfHostSafety`: `65`/`34`, `ElaboratorSafety`: `19544`/`5241`, plus `OleanLoaderSafety`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 13ae335ee40e5a721e879d7730d41526907f86889c87bca95ee15a0ca8f8688a`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean, `git ls-files '*.ll' '*.mlir'` empty.
  - `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0` with `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity (no `lean`/`lake` in `PATH`) and all positive/negative differential tests matching Official Lean 4.
- **Commit scope**: `Task 102: add polymorphic OfNat/ops/Coe, Unicode number aliases, and attribute/run_cmd support`.

## 2026-12-17 - Task 103: Guarded Live Mathlib Symbol Resolution & `data/riemann_proof` Audit Gates

- **What changed**:
  - Wired guarded live `Mathlib.Data.Complex.Basic` symbol checks (`#check @Complex`, `#check @Real`, `#check @Complex.re`, `#check @NeZero`) via `LEAN_PATH` and guarded `data/riemann_proof/src` `--audit-project` verification into `tests/run_diff_tests.sh` Gate 7b, and documented them in `docs/TRACEABILITY.md`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `246` Metatheory, `891` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.0` passed all 9 TLA+ specs (`KernelEnvLifecycle`: `30017`/`4864`, `ParallelTypeChecker`: `74`/`33`, `InductiveKernelSafety`: `131`/`60`, `ExprArenaSafety`: `41847`/`22522`, `ExportCheckerSafety`: `1834`/`668`, `NativeKernelSafety`: `59293`/`14580`, `SelfHostSafety`: `65`/`34`, `ElaboratorSafety`: `19544`/`5241`, plus `OleanLoaderSafety`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 13ae335ee40e5a721e879d7730d41526907f86889c87bca95ee15a0ca8f8688a`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0` with `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity, live `Mathlib.Data.Complex.Basic` `#check` symbols (`rc=0`), `Complex/Basic.olean` `--verify-olean-kernel` (`consts=729 exprs=4803 levels=172`), `data/riemann_proof/src` `--audit-project` (`rc=0`), and live `import Mathlib` (`rc=0`).
- **Commit scope**: `Task 103: add guarded live Mathlib symbol checks and data/riemann_proof audit gates`.

## 2026-12-17 - Task 104: Release TitaniumLEAN `v5.0.0` with Clean-Room Verification & Lesson 21

- **What changed**:
  - Bumped `tlean` version metadata (`str_version`, `str_short_version`, `str_features` with `tlean-5.0.0` and `polymorphic-ops`, `str_help_1`) in `specs/lean/Titanium/Codegen/Lower.lean` and updated version assertions in `tests/run_diff_tests.sh`.
  - Appended Lesson 21 (Tasks 101-104, `v5.0.0`) to `docs/LESSONS_LEARNED.md` documenting the five root causes and mechanized gates (`OFF_C_NPARAMS` universe-param count, `tlean_surf_synth_inst` depth vs fuel, `Const`-wrapped MVar checks + `tlean_surf_zonk`, `Coe` `Type 0` default level, and self-host arena scaling).
- **Verification**:
  - `[PROVED: Lean 4]`: Clean-room `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `246` Metatheory, `891` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.0` passed all 9 TLA+ specs (`KernelEnvLifecycle`: `30017`/`4864`, `ParallelTypeChecker`: `74`/`33`, `InductiveKernelSafety`: `131`/`60`, `ExprArenaSafety`: `41847`/`22522`, `ExportCheckerSafety`: `1834`/`668`, `NativeKernelSafety`: `59293`/`14580`, `SelfHostSafety`: `65`/`34`, `ElaboratorSafety`: `19544`/`5241`, plus `OleanLoaderSafety`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Clean-room deterministic MLIR (`SHA-256: cddc0784f93c19e7020ef52c22efe4d782017635d91b24c518ced79668736ab1`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean, `git ls-files '*.ll' '*.mlir'` empty.
  - `[DIFF-TESTED: Lean 4]`: Clean-room `make verify` (Gates 0-8) exited `0` with `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity, and staged `make install DESTDIR=... PREFIX=/usr/local` installed `tlean` `5.0.0` passing `--version`, `--short-version`, and `--self-test`.
- **Commit scope**: `Task 104: release TitaniumLEAN v5.0.0 with clean-room verification and Lesson 21`.

## 2026-12-17 - Task 105: Enforce Patch-Only Auto-Versioning in `AGENTS.md` & Set Version `0.1.5`

- **What changed**:
  - Added Law 8 (Strict Semantic Versioning Policy: Patch-Only Auto-Increment) and matching Strict Prohibition to `AGENTS.md`, forbidding automatic `MAJOR` or `MINOR` increments without explicit user approval or order.
  - Synchronized version `0.1.5` (`tlean-0.1.5`) across `specs/lean/lakefile.toml`, `specs/lean/Titanium/Codegen/Lower.lean`, and `tests/run_diff_tests.sh` (including a mechanical check matching `lakefile.toml` against `./build/tlean --short-version`).
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `246` Metatheory, `891` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.0` passed all 9 TLA+ specs (`KernelEnvLifecycle`: `30017`/`4864`, `ParallelTypeChecker`: `74`/`33`, `InductiveKernelSafety`: `131`/`60`, `ExprArenaSafety`: `41847`/`22522`, `ExportCheckerSafety`: `1834`/`668`, `NativeKernelSafety`: `59293`/`14580`, `SelfHostSafety`: `65`/`34`, `ElaboratorSafety`: `19544`/`5241`, plus `OleanLoaderSafety`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 6e1db8a9448422e2cf995d74e79da7403789476a866207a8497c1ab0ac20bc73`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean, `git ls-files '*.ll' '*.mlir'` empty.
  - `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0` with `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity, `./build/tlean --version` / `--short-version` reporting `0.1.5`, and `specs/lean/lakefile.toml` synchronized.
- **Commit scope**: `Task 105: enforce patch-only auto-versioning in AGENTS.md and set version 0.1.5`.

## 2026-12-18 - Task 106: Fix MVar/CID Collision, Deep `.olean` Import DAG, `U`/`E`/`P` Scaling, & Level Memoization

- **What changed**:
  - Raised `S_MVAR_BASE` from `8000` to `900000` in `specs/lean/Titanium/Codegen/SurfaceLower.lean` (matching `Titanium.Frontend.mvarBase`, strictly above `C_CAP = 524288`) and added `C_CAP` bounds guards to `OFF_C_*` lookups in `KernelLower.lean` (`tlean_k_whnf`, `tlean_k_infer_type`, `tlean_k_reduce_rec`) and `SurfaceParseLower.lean` (`lowerSurfParseAtom`).
  - Added `S_IMP_MAX_DEPTH = 256` (up from `32`) in `SurfaceLower.lean`, `OleanLower.lean`, and `SurfaceParseLower.lean` so Mathlib's deep transitive `.olean` import DAG (`RiemannZeta`, `DirichletContinuation`) loads completely.
  - Set `OFF_C_STRUCT` on single-constructor `.olean` inductives in `OleanLower.lean` (`lowerOleanLoadConst`), enforced `K_ERR == 0` in `SurfaceParseLower.lean` (`lowerCheckLeanStreamArgs`), expanded `U_CAP = 4194304`, `E_CAP = 33554432`, `P_CAP = 33554432` (`K_HEAP_WORDS = 376000000`), and added `1048576`-slot `.olean` DAG memoization to `tlean_olean_decode_level` and `tlean_olean_decode_level_list`.
  - Proved 9 new safety and heap-disjointness theorems in `specs/lean/Titanium/Metatheory/CodegenSoundness.lean` (`mvar_cid_disjoint`, `mvar_range_below_sentinel`, `mvar_base_matches_spec`, `imp_max_depth_deep_dag`, `heap_inst_before_u`, `heap_u_before_e`, `heap_e_before_p`, `heap_p_before_ol_memo`, `heap_ol_memo_within_cap`) and added the 9-symbol live Mathlib `#check` gate (`@riemannZeta`, `@HurwitzZeta.hurwitzZeta`, `@Complex`, `@Real`, `@Complex.re`, `@NeZero`, `@DirichletCharacter`, `@DirichletCharacter.LFunction`, `@DirichletCharacter.IsPrimitive`) to `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `lake build` + `Titanium.Audit` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `255` Metatheory, `892` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.0` passed all 9 TLA+ specs (`KernelEnvLifecycle`: `30017`/`4864`, `ParallelTypeChecker`: `74`/`33`, `InductiveKernelSafety`: `131`/`60`, `ExprArenaSafety`: `41847`/`22522`, `ExportCheckerSafety`: `1834`/`668`, `NativeKernelSafety`: `59293`/`14580`, `SelfHostSafety`: `65`/`34`, `ElaboratorSafety`: `19544`/`5241`, plus `OleanLoaderSafety`) and caught all 9 mutants.
  - `[VERIFIED-IR: LLVM 23]`: Deterministic MLIR (`SHA-256: 8c1cce5b77605129dc803d03654a274e61e43f178aeb40ee36b93b4a05384c46`), `18/18` `Spec-SHA256` headers verified, `mlir-opt`/`mlir-translate`/`opt -passes=verify`/`clang -O2 -Werror` clean, `git ls-files '*.ll' '*.mlir'` empty.
  - `[DIFF-TESTED: Lean 4]`: Full `make verify` (Gates 0-8) exited `0` with `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity and live 9-symbol Mathlib `RiemannZeta`/`DirichletContinuation`/`DirichletCharacter.Basic` `#check` passing (`rc=0`).
- **Commit scope**: `Task 106: fix MVar/CID collision, deep olean import DAG, U/E/P scaling, and level memoization`.

## 2026-12-18 - Fix GitHub Actions CI IronTLA Build for Linux x86_64

- **What changed**:
  - Updated `.github/workflows/ci.yml` (`Build IronTLA from source`) to pass `LLVM_BIN=/usr/lib/llvm-23/bin`, detected `LD_LLD`, and `TARGET=x86_64-linux` when building IronTLA on `ubuntu-24.04` (fixing the prior `/opt/homebrew/opt/llvm/bin/llvm-link: No such file or directory` / `arm64-darwin` default failure across runs `49995251465`..`50378698729`).
  - Symlinked `/tmp/irontla/build/irontla-x86_64-linux` to `/tmp/irontla/build/irontla` and added a `/tmp/irontla/build/irontla -version` smoke check before adding `/tmp/irontla/build` to `GITHUB_PATH`.
- **Verification**:
  - Parsed `.github/workflows/ci.yml` with Ruby YAML (`5` steps), confirmed zero Unicode dashes (`U+2013`/`U+2014`) and zero `/Users/` or `/home/` paths, and confirmed `irontla -version` exits `0`.
  - GitHub Actions push run pending verification.
- **Commit scope**: `Fix GitHub Actions CI IronTLA Linux x86_64 build`.

## 2026-12-18 - Simplify README.md to Plain English

- **What changed**:
  - Rewrote `README.md` into a plain-English overview with no code blocks, CLI flag lists, version numbers, or implementation jargon.
  - Aligned current status and in-progress sections with `PROGRESS.md` through Task 106 (core checking, file/library support, self-hosting, and ongoing Mathlib testing).
- **Verification**:
  - Verified `README.md` contains zero Unicode dashes (`U+2013`/`U+2014`) and zero machine-specific host paths.
  - Doc-only commit; no code/spec changes staged.
- **Commit scope**: `docs: simplify README.md to plain-English overview`.

## 2026-12-18 - Enable GitHub Sponsors Button for miolini

- **What changed**:
  - Added `.github/FUNDING.yml` (`github: miolini`) to enable the native GitHub repository Sponsor button.
  - Added a GitHub Sponsors badge button linking to `https://github.com/sponsors/miolini` at the top of `README.md`.
- **Verification**:
  - Parsed `.github/FUNDING.yml` as valid YAML and verified `.github/FUNDING.yml`, `README.md`, and the appended `PROGRESS.md` entry contain zero Unicode dashes (`U+2013`/`U+2014`) and zero machine-specific host paths.
  - Metadata/doc-only commit; no code/spec changes staged.
- **Commit scope**: `docs: enable GitHub Sponsors button for miolini`.

## 2026-12-18 - Add CI Status Badge to README.md

- **What changed**:
  - Added the GitHub Actions status badge for `.github/workflows/ci.yml` (`TitaniumLEAN SDD Verification`, branch `main`) next to the Sponsors badge at the top of `README.md`.
- **Verification**:
  - Verified `README.md` and the appended `PROGRESS.md` entry contain zero Unicode dashes (`U+2013`/`U+2014`) and zero machine-specific host paths.
  - Doc-only commit; no code/spec changes staged.
- **Commit scope**: `docs: add CI status badge to README.md`.

## 2026-12-18 - Task 107: Live Mathlib Instance/Projection Elaboration, Sharing, and isDefEq Memoization

- **What changed**:
  - `specs/lean/Titanium/Codegen/SurfaceLower.lean`: Fixed `OFF_S_SUBGOAL_TY` overlap (`77770700`), expanded `S_INST_CAP = 65536` with per-class linked list (`OFF_S_INST_HEAD_FIRST`) and `tlean_surf_reg_inst`, scaled `S_MVAR_CAP = 1024` (`376300000..376306000`), and replaced raw integer `1` with proper 1-element field-type pool lists in builtin `OFF_C_SFIELDS` (`OfNat`, `Add`, `Sub`, `Mul`, `Div`, `Neg`, `LT`, `LE`, `Coe`).
  - `specs/lean/Titanium/Codegen/OleanLower.lean`: Added `tlean_olean_load_instances` for `Lean.Meta.instanceExtension`, and populated `OFF_C_ISPROP` (from `InductiveVal`) and `OFF_C_SFIELDS` (from `ConstructorVal` when `cidx == 0`) for imported `.olean` structures and classes.
  - `specs/lean/Titanium/Codegen/KernelLower.lean`: Added `K_NO_TY_CACHE` gating on `OFF_E_TY_CACHE`, structural fast path in `tlean_k_is_def_eq`, `NatLit` vs `Nat.zero`/`Nat.succ` definitional equality with `f64` WHNF fuel, pointer-identity sharing in `tlean_k_e_{lift,inst,subst_u}`, and a `262144`-slot `(e1, e2, clen)` `isDefEq` memoization cache (`OFF_DEQ_*`, `K_HEAP_WORDS = 378100000`) with `K_ERR == 0` guard.
  - `specs/lean/Titanium/Codegen/SurfaceParseLower.lean`: Added 2-pass per-class `tlean_surf_synth_inst` with arena and `K_ERR` rollback and `4096` step budget, scoped `tlean_surf_resolve_insts_from` before `pop_locs`, `[T]` anonymous instance binders, symmetric expected-type propagation in `<`/`<=`/`>`/`>=`/`=`/`!=`, `Sort`-aware `keep_nat`, `structure`/`class` field projections, and `OFF_S_SYM_BINFO`/`OFF_S_SYM_NARGS` registration for local `structure`/`class` type constructors.
  - `specs/lean/Titanium/Metatheory/CodegenSoundness.lean`: Added `[PROVED: Lean 4]` heap-disjointness theorems for `OFF_S_INST_*`, `OFF_S_MVAR_*`, and `OFF_DEQ_*`.
  - `tests/positive/riemann_statements_elab.lean`, `tests/negative/bad_riemann_statements_elab.lean`, `tests/run_diff_tests.sh`: Added positive and adversarial negative differential tests mirroring `Statements.lean` elaboration patterns.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `268` Metatheory, `906` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.7` passed all specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` distinct / `30017` generated / depth `17`; `ParallelTypeChecker`: `33` / `74` / depth `10`; `InductiveKernelSafety`: `60` / `131` / depth `10`; `ExprArenaSafety`: `22522` / `41847` / depth `10`; `ExportCheckerSafety`: `668` / `1834` / depth `7`; `NativeKernelSafety`: `14580` / `59293` / depth `15`; `SelfHostSafety`: `34` / `61` / depth `12`; `OleanLoaderSafety`: `1028` distinct / depth `15`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity). Live Mathlib checks: `RiemannZetaZerosOnLine` (`stmt1=0`), `dc_prim=0`, `dc_ne1=0`, `complex_all_rc=0`, `a3_nos=0`, `s3_imp_nz=0`, `stmt3_exp=0`, and local `MyNeZero` class binfo (`rc=0`).
  - Open follow-up (Task 107b): `s3_imp_chi` and `data/riemann_proof/src/Statements.lean` still reject (`rc=1`) when unifying synthesized `CommMonoidWithZero Complex` in `(chi : DirichletCharacter Complex N)` against `DirichletCharacter.LFunction`'s `Complex.instField`-derived path.
- **Commit scope**: `feat: add olean struct fields, sharing, and isDefEq memoization for Mathlib`.

## 2026-12-18 - Task 107b: Postponed Binder-Type Resolution and MVar-Aware Sort Level (All 4 Statements Pass)

- **What changed**:
  - `specs/lean/Titanium/Codegen/SurfaceParseLower.lean`:
    - Removed eager `fab_bt_ri` / `pib_bt_ri` calls inside `forall`/`->` binder lists (keeping `fa_ri`/`pi_ri` before `pop_locs`) so binder instance metavariables (`DirichletCharacter Complex ?m N`) unify directly with the body (`DirichletCharacter.LFunction`'s `Complex.instField`-derived instance).
    - Added `tlean_surf_has_mvar` guard before eager `OfNat` synthesis in `lowerSurfParseAtom`, deferring `One.one` / `OfNat.ofNat` instance metavariables when the expected type contains unsolved metavariables, plus a deferred fallback when all eager syntheses fail.
    - Fixed `tlean_surf_sort_level` (`SurfaceParseLower.lean:46`) to call `tlean_surf_infer_m` instead of `tlean_k_infer_type` so types containing unsolved metavariables do not falsely set `S_ERR = 1`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `268` Metatheory, `906` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.7` passed all specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` / depth `17`; `ParallelTypeChecker`: `33` / `74` / depth `10`; `InductiveKernelSafety`: `60` / `131` / depth `10`; `ExprArenaSafety`: `22522` / `41847` / depth `10`; `ExportCheckerSafety`: `668` / `1834` / depth `7`; `NativeKernelSafety`: `14580` / `59293` / depth `15`; `SelfHostSafety`: `34` / `61` / depth `12`; `OleanLoaderSafety`: `1028` / depth `15`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `f283f8bda16c91d7d5013af181519e286df434bb67308899f3a9a4b3c91a9e63`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib: `DC_VS_FIELD_RC=0`, `S3_IMP_CHI_RC=0`, `STMT3_MIN_RC=0`, `DC_NE1_RC=0`, `STMT2_RC=0`, `ALL_4_TOGETHER_RC=0` (all 4 statements of `data/riemann_proof/src/Statements.lean` passed together in 28s with `Mathlib.NumberTheory.LSeries.RiemannZeta` + `DirichletContinuation`).
  - Remaining: `data/riemann_proof/src/Statements.lean` via umbrella `import Mathlib` still returns `1` (needs umbrella import check), and Task 108/109 (`Formalism/Statement.lean` syntax + `0.1.6` patch release).
- **Commit scope**: `fix: postpone binder instance resolution and use infer_m in sort_level`.

## 2026-12-18 - Task 109: Patch Release 0.1.6, Lesson 22 Retrospective, and Clean Verification

- **What changed**:
  - Synchronized patch-only version bump `0.1.5` -> `0.1.6` (Law 8) across `specs/lean/lakefile.toml`, `specs/lean/Titanium/Codegen/Lower.lean`, and `tests/run_diff_tests.sh`.
  - Appended Lesson 22 to `docs/LESSONS_LEARNED.md` covering Tasks 106-107b root causes and mechanized prevention gates.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `268` Metatheory, `906` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.7` passed all specs + anti-vacuity + mutants.
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean.
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`), and staged `DESTDIR` `make install` smoke test printed `0.1.6` (`INSTALL_SMOKE_OK`).
- **Commit scope**: `release: bump patch version to 0.1.6 and record Lesson 22`.

## 2026-12-19 - Task 110: Expand Heap Arenas for Umbrella Mathlib and Fix S_INST_STEPS/S_NO_IMPL Alias

- **What changed**:
  - Diagnosed why `data/riemann_proof/src/Statements.lean` passed with targeted imports (`36s`) but failed with umbrella `import Mathlib`: `DUMMY_C=0`, `T2_NEG=0`, `T4_NE=0` (earlier in `Mathlib.lean`, line 3842) passed while `T3_DC=1` (line 5760) and `T1_RZ=1` (line 5812) failed because `C_CAP = S_SYM_CAP = 524288` filled during umbrella import, and `S_INST_STEPS` (`SurfaceLower.lean`) and `S_NO_IMPL` (`SurfaceParseLower.lean`) aliased scratch slot `77700030`.
  - Expanded demand-paged heap arenas (`K_HEAP_WORDS = 666000000`): `C_CAP = 2097152` (`OFF_C_*` at `40M..73.6M`), `E_CAP = 67108864`, `P_CAP = 67108864`, `S_SYM_CAP = 2097152`, `S_SYM_HT_CAP = 4194304`, `S_IMP_CAP = 32768`, `S_IMP_HT_CAP = 65536`, `S_INST_CAP = 262144`, `S_MVAR_BASE = 3000000`, and updated parser/lookup failure sentinel `999999` -> `9999999` across `Surface.lean`, `SurfaceLower.lean`, `OleanLower.lean`, and `SurfaceParseLower.lean`.
  - Moved `S_NO_IMPL` to scratch slot `77700031` (disjoint from `S_INST_STEPS = 77700030`).
  - Added `[PROVED: Lean 4]` disjointness theorems in `CodegenSoundness.lean` (`heap_c_before_ctx`, `sym_cap_covers_c_cap`, `scratch_inst_no_impl_disjoint`, `heap_p_before_sym`, `heap_sym_before_imp`, `heap_imp_before_ol_memo`) and updated `mvar_range_below_sentinel` to `< 9999999`.
  - Updated `tests/export/reject_def_oob.export` from `#DEF 600000 2 1` to `#DEF 2200000 2 1` to remain strictly above `C_CAP = 2097152`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `272` Metatheory, `906` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.7` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` distinct states).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `11ae5082c638421dbec30640b9087a18584cffd2b8573a2525f9373be0a1db95`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib: `./build/tlean data/riemann_proof/src/Statements.lean` passed verbatim with umbrella `import Mathlib` (`STATEMENTS_VERBATIM_RC=0`, `1:42.05` total over NFS).
- **Commit scope**: `fix: expand heap arenas for umbrella Mathlib and decouple S_NO_IMPL slot`.

## 2026-12-19 - Task 111: Active open / open...in Namespace Stack, Dotted UTF-8 Idents, and Import Hygiene

- **What changed**:
  - Added active `open` namespace stack (`S_NOPEN`, `S_OPEN_IN_ACTIVE`, `S_OPEN_IN_SAVED`, `S_OPEN_CAP = 64`, `OFF_S_OPEN_DOT_H = 77770900`), `@tlean_surf_push_open` (skipping `scoped`/`variable`), and `@tlean_surf_lookup_sym_open` in `SurfaceLower.lean`, wired into `lowerSurfResolveDotted`, `lowerSurfParseAtom`, `lowerSurfParseApp`, and `lowerSurfCheckDecl` (`SurfaceParseLower.lean`) so `open A B` and scoped/nested `open A in` resolve unqualified names via associative rolling hash concatenation `h(ns) * 131 + '.'`.
  - Fixed `b1_ist` in `lowerSurfLex` (`SurfaceLower.lean`) to keep dotted UTF-8 identifiers joined (such as `ZMod.χ₄` and `GaloisCohomology₂`) while excluding special UTF-8 operators and `λ` after `.`.
  - Expanded `S_TOK_CAP` (`8192` -> `131072`) and `S_STR_CAP` (`16384` -> `1048576`) into `665.2M..666.8M` (`K_HEAP_WORDS = 668000000`), and saved/restored `S_STR_LEN`, `S_NOPEN`, `S_OPEN_IN_ACTIVE`, `S_OPEN_IN_SAVED` across recursive `.lean` imports in `tlean_surf_import_mod`.
  - Added `[PROVED: Lean 4]` disjointness theorems `scratch_open_disjoint` and `heap_tok_str_within_cap` in `CodegenSoundness.lean`.
  - Added differential tests `tests/positive/open_namespace_parity.lean` and `tests/negative/bad_open_in_scope.lean`, wired into `tests/run_diff_tests.sh` (Stage 1, Official Lean 4, and Stage 2).
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `274` Metatheory, `913` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.7` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` distinct states).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `ac81b1834ad78c1e30b3fc84a4b7d1e9155c6a7c2f7532606695e4ab0bf02cd5`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib: `OPEN_LFUNC_LIVE=0` (`open Complex DirichletCharacter` -> `LFunction χ s = 0 → s.re = 1 / 2`) and `ZMOD_CHI4_REAL=0` (`ZMod.χ₄ = ZMod.χ₄`).
- **Commit scope**: `feat: add open/open...in namespace stack and dotted UTF-8 identifiers`.

## 2026-12-19 - Task 112: Power Operator (^ / HPow), Scoped Lambda, and Generalized Anonymous Constructors

- **What changed**:
  - Added `.caretOp` (`^`, token tag `82`) in `Frontend/Surface.lean` and `lowerSurfLex` (`SurfaceLower.lean`), plus `@tlean_surf_synth_hpow` (`HPow`/`HPow.hPow` synthesis with `Nat.pow` fallback) and right-associative `@tlean_surf_parse_pow` placed between `parse_app` and `parse_add` (`SurfaceParseLower.lean`) so `-C * x ^ σ₀` parses as `(-C) * (x ^ σ₀)`.
  - Added `@tlean_surf_lookup_scoped_lam` in `SurfaceLower.lean` resolving `Λ` to `ArithmeticFunction.vonMangoldt` only when `ArithmeticFunction` is active on the `open` stack.
  - Extracted `@tlean_surf_parse_anon_body` in `SurfaceParseLower.lean` supporting arbitrary right-nested `⟨a, b, c, ...⟩` tuples (`And`/`Prod`/`Exists`), `⟨a, ⟨b, c⟩⟩`, `⟨a, p⟩`, and single-constructor `.olean` structures/classes via `OFF_C_STRUCT` + `OFF_C_CTORS` (e.g., `Fact.mk`).
  - Added `tests/positive/pow_and_anon_ctor.lean`, `tests/negative/bad_anon_ctor.lean`, and standalone `^` and scoped `Λ` positive/negative checks in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `622` Frontend `0` axioms, `274` Metatheory, `917` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.7` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` distinct states).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `1860a29ebdb47e446ddf485d689fd397bb1197261c46e39c41c6fc6b0ed381da`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib: `RPOW_LIVE=0` (`∀ (x y : ℝ), x ^ y = x ^ y`), `FACT7_H=0`, `FP7_DEF=0`, `VM_CHECK=0`. Remaining gaps isolated for Task 113: `VM_APP=1` (`CoeFun`/`DFunLike.coe` coercion), `FACT7_MK_NN=1` (`norm_num` for `Nat.Prime`), `ANON_STRUCT_LOCAL=1` (`OFF_S_CLASS_CTOR` fallback), plus `∑ ... ∈ ...` and `⌊...⌋₊`.
- **Commit scope**: `feat: add HPow caret operator, scoped Lambda, and generalized anon ctors`.

## 2026-12-19 - Task 113: CoeFun/DFunLike Coercions, Big-Op Sum, Floor Notation, Universe-Matched Instance Synthesis, and Named Instances

- **What changed**:
  - Added tokens `83..87` (`.sumOp`, `.memOp`, `.lfloorOp`, `.rfloorOp`, `.subPlus` for `∑`, `∈`, `⌊`, `⌋`, `₊`) in `Frontend/Surface.lean` and `lowerSurfLex` (`SurfaceLower.lean`), excluding `b2 == 140` in `b1_ist` so floor brackets tokenize separately from identifiers.
  - Added `OFF_S_CLASS_CTOR` fallback in `lowerSurfParseAnonBody` (`SurfaceParseLower.lean`) so local `structure`/`class` anonymous constructors `⟨...⟩` elaborate directly.
  - Added `@tlean_surf_apply_implicit_const`, `@tlean_surf_parse_floor` (`⌊x⌋₊` -> `Nat.floor`, `⌊x⌋` -> `Int.floor`), and `@tlean_surf_parse_sum` (`∑ x ∈ s, body` -> `Finset.sum s (fun x => body)`) resolving `s`'s instance metavariables and zonking `s` before inferring `elem_ty`, wired into `lowerSurfParseAtom` and `lowerSurfCanStartAtom`.
  - Added `@tlean_surf_try_coe_fun` wired into `lowerSurfParseApp`'s application loop (using `su1` rather than stripping `Succ` so `Type 0` maps to `CoeFun.{1, 1}`), added `@tlean_surf_find_u_match` and `@tlean_surf_inst_upool` in `lowerSurfSynthInst` to match `Sort`-polymorphic instance universe parameters against goal head levels (e.g., `DFunLike.toCoeFun.{1, 1, 1}` matching `CoeFun.{1, 1}`), and added `@tlean_olean_reg_inst_unfold` in `OleanLower.lean` so `abbrev`-headed instances (such as `FunLike` -> `DFunLike`) also register under their unfolded class head.
  - Fixed the inverted `has_nm` check in `lowerSurfCheckInstance` (`SurfaceParseLower.lean`) so named instances (`instance name : ...`, `instance name.{u} : ...`, `instance name (x) : ...`, `instance name := ...`) parse and register properly.
  - Added `tests/positive/struct_anon_and_named_inst.lean`, `tests/negative/bad_coefun_missing.lean`, inline `Init.Coe` `CoeFun` positive/negative checks, and live Mathlib checks (`SUM_ICC_NOT`, `LAM_APP`, `FLOOR_INT_TONAT`, `EM_DERIV_CHK`) in `tests/run_diff_tests.sh` (using `lean +leanprover/lean4:v4.33.1 --print-libdir` when present for `RIEMANN_LP`).
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `274` Metatheory, `924` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.7` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` distinct states).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `186f8c57918969e502d1aa5dbe86e3292a585a1b5e8fc6f8a46c098654111cf3`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib verified: `SUM_ICC_NOT=0` (`∑ n ∈ Finset.Icc 1 m, f n`), `LAM_APP=0` (`Λ n` via live `CoeFun` -> `DFunLike.toCoeFun.{1,1,1}` -> `ArithmeticFunction.instFunLike`), `FLOOR_INT_TONAT=0` (`⌊x⌋` and `Int.toNat ⌊x⌋`), `EM_DERIV_CHK=0` (`Real.eulerMascheroniConstant` in `Mathlib.NumberTheory.Harmonic.EulerMascheroni`, `@deriv`), `ANON_STRUCT_LOCAL=0`, `CF_LOCAL_NAMED=0`, `CF_LOCAL_ANON=0`, `BINST_EXP=0`. Remaining `Formalism/Statement.lean` barriers queued for Task 114+: `CHI_APP_ZMOD`/`CHI_APP_NAT` (`DirichletCharacter` `DFunLike` search performance / `MulChar.instFunLike`), `FLOOR_NAT` (`FloorRing.toFloorSemiring` diamond unification), `deriv` instance synthesis, `fact_prime_seven` (`norm_num` for `Nat.Prime 7`), and `quadraticCharFour/Three/Mod7`.
- **Commit scope**: `feat: add CoeFun/DFunLike coercions, sum/floor syntax, and named instances`.

## 2026-12-19 - Task 114: Diamond-Free Two-Pass Instance Resolution and Postponed Named-Binder Synthesis

- **What changed**:
  - Updated `lowerSurfResolveInstsFrom` (`SurfaceParseLower.lean`) to run a guarded reverse first pass over `OFF_S_MVAR_INST == 1` metavariables whose application arguments are concrete or instance metavariables (`has_inst_arg == 1 && non_inst_mv == 0`, non-strict) before the standard forward pass, preventing superclass/subclass diamonds such as `FloorSemiring ℝ ?sem ?po` vs `FloorRing.toFloorSemiring`.
  - Updated `lowerSurfCheckDecl` and `lowerSurfCheckInstance` (`SurfaceParseLower.lean`) to resolve `[inst]` anonymous binder types immediately, postpone named-binder instance resolution until declaration end (preventing eager `CommMonoidWithZero ℂ` diamonds against `.olean` definitions such as `DirichletCharacter.LFunction`), and call `tlean_surf_zonk` on every binder type `wty` inside `in_w`, `axw`, `dfw`, and `dfw2`.
  - Added `tests/positive/binder_diamond_inst.lean` and upgraded live Mathlib checks in `tests/run_diff_tests.sh` (`FLOOR_NAT`, `FLOOR_NAT_EXP`, `S_BOTH`, `D_NZ`, `GF_DIV_CRE`, `RH2A`).
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `274` Metatheory, `924` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.7` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` distinct states).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `d8e2354397c8ab74f25a19db25bd3da105b186c39d735cdb94c5d2f1a344f1ba`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib verified: `FLOOR_NAT=0` (`⌊x⌋₊`), `FLOOR_NAT_EXP=0` (`Nat.floor x`), `S_BOTH=0` (`∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (x / (n : ℝ) - 1)`), `D_NZ_DC=0`, `GF_D_1=0`, `GF_LF_S=0`, `GF_LF_1=0`, `GF_DIV=0`, `GF_DIV_CRE=0`, `RH_BD=0`, `RH_HALF=0`, `RH2A=0`. Remaining `Formalism/Statement.lean` barriers queued for Task 115+: `(e).re` dot-proj on unzonked/app exprs (`GF_LF_SRE=1`), `∧` RHS `∀` precedence (`RH2_FULL=1`), `NatCast` coercion (`x / n` and `χ n`), `MulChar.instFunLike` `DFunLike` search performance (`CHI_Z=124`), `→+*` token (`Q4B=1`), `deriv` instance synthesis (`GF_DERIV=1`), `ZMod.χ₄` / `quadraticChar` (`Q4F=124`), and `fact_prime_seven` (`norm_num` for `Nat.Prime 7`).
- **Commit scope**: `fix: add diamond-free two-pass instance resolution and binder zonking`.

## 2026-12-19 - Task 115: Context Zonking, Nat.cast Coercion, BVar Inference, and Logical-RHS Precedence

- **What changed**:
  - Added `@tlean_surf_sync_ctx` (`SurfaceParseLower.lean`) to zonk `OFF_S_LOC_TY[0..S_NLOC-1]` into `OFF_CTX_TY`, called before `tlean_k_infer_type` in `let`, `dfw2` (inferred-return `def`), and `lowerSurfDotProj` (which also zonks `bt`), fixing stale metavariables in kernel context lookups when named-binder instances are postponed.
  - Handled `tag == 0` (`BVar`) directly inside `lowerSurfInferM` by lifting `OFF_S_LOC_TY[nloc - 1 - a]` and zonking the result.
  - Added `@tlean_surf_try_nat_cast` (`SurfaceParseLower.lean`) to synthesize `NatCast` / `Nat.cast` coercions when a `Nat` term meets a non-`Nat`, non-mvar target type (saving/restoring `S_ERR`, `K_ERR`, `S_NMVAR`), wired into `lowerSurfSynthPolyOp` (`a` and binary `b`) and `lowerSurfParseApp`'s unification-fallback branch.
  - Updated `lowerSurfParseEq` (`SurfaceParseLower.lean`) to parse the RHS of `∧`/`∨`/`↔` via `tlean_surf_parse_expr` when the next token starts `fun`/`λ` (`17`), `let` (`18`), `forall`/`∀` (`19`), or `exists`/`∃` (`61`), and via `tlean_surf_parse_eq` otherwise (preserving `¬p ∨ q → (p ↔ q)` precedence).
  - Added `tests/positive/and_forall_and_infer.lean` and updated live Mathlib checks in `tests/run_diff_tests.sh` (`S_NOCAST`, `LF_NO_TY`, `G_LIVE`, `RH2_FULL`, `RHOFG_LIVE`).
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `274` Metatheory, `926` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.7` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` distinct states).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `b226ddf0b4f489466ca94cd4bc1648cde328d186074970801852d4119d75f83b`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib verified: `S_NOCAST=0` (`∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (x / n - 1)`), `G_LIVE=0` (`S χ x - x * Real.log x + (1 + gammaF χ) * x`), `RHOFG_LIVE=0` (verbatim `RHofG`), `RH2_FULL=0`, `LF_NO_TY=0`. Remaining `Formalism/Statement.lean` barriers queued for Task 116+: `GF_LF_SRE=1` / `GF_DIV_RE=1` / `LF_LET_TY=1`, `CHI_Z=124` / `LamF` (`MulChar.instFunLike` `DFunLike` search performance), `→+*` token + `ZMod.χ₄` / `quadraticChar`, `deriv` instance synthesis (`GF_DERIV=1`), and `fact_prime_seven` (`norm_num` for `Nat.Prime 7`).
- **Commit scope**: `feat: add context zonking, Nat.cast coercion, and quantifier RHS precedence`.

## 2026-12-19 - Task 116: Rigid arg0 Instance Filtering and Paren-Projection Expected-Type Drop

- **What changed**:
  - Added `@tlean_surf_arg0_cid` (`SurfaceParseLower.lean`) to return `0` (wildcard/reducible) or the rigid (`OFF_C_DEF` in `{1, 3}`) head constant ID of `arg0` of a class type (calling `tlean_k_whnf` with depth `16` on the goal when `do_whnf = 1`, and no `whnf` on candidate types). Wired it into `lowerSurfSynthInst`'s candidate loop to skip provably disjoint rigid-`arg0` candidates in `O(1)` before mvar snapshots, `whnf`, `unify`, or `S_INST_STEPS`.
  - Added balanced-paren lookahead (`lps` loop, max 256 tokens) in `lowerSurfParseAtom` (`SurfaceParseLower.lean`) so `(e).field` and `(e) : T` drop the outer expected type (`exp = 0`) when parsing `e`, preventing outer `ℝ` expected types from constraining inner `ℂ` expressions such as `(DirichletCharacter.LFunction χ s).re`.
  - Added `tests/positive/paren_proj_and_arg0.lean` and registered live Mathlib checks (`gf_lf_sre`, `lf_1_re`, `lf_asc_re`, `gf_div_re`) in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `274` Metatheory, `927` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` / `19544`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `b3007b8ff2d889a42389bedf2a4385bc773a4bf7a3095831bf1fac73c16b83f5`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib verified: `GF_LF_SRE=0` (`(DirichletCharacter.LFunction χ s).re : ℝ`), `LF_1_RE=0`, `LF_ASC_RE=0`, `GF_DIV_RE=0`, `GF_DIV_CRE=0`. Timeouts eliminated (`rc=124` -> fast `rc=1`): `CHI_Z` (7.18s), `CHI_NAT` (18.14s), `ZMOD_CM` (13.04s), `DV_RR` (19.02s), `Q4F` (18.68s). Remaining `Formalism/Statement.lean` barriers queued for Task 117+: `MC_ID` / `ZMOD_CM` / `CHI_Z` / `CHI_NAT` (`LamF`, `S`, `LandauStep`, `LandauStepEps`), `DV_RR` / `GF_DERIV` (`gammaF`), `Q4F` / `ringHomComp` / `quadraticChar` (`quadraticCharFour`, `quadraticCharThree`, `quadraticCharacterMod7`), `fact_prime_seven` (`norm_num` for `Nat.Prime 7`), and `LF_LET_TY=1`.
- **Commit scope**: `feat: add rigid arg0 instance filtering and paren-projection lookahead`.

## 2026-12-19 - Task 117: Metavariable Local-Context Depth Tracking

- **What changed**:
  - Added `OFF_S_MVAR_NLOC` (`SurfaceLower.lean`) and recorded `S_NLOC` on metavariable allocation in `tlean_surf_mvar_alloc` (`SurfaceParseLower.lean`).
  - Added `@tlean_surf_mvar_deref_ctx` and `@tlean_surf_e_lower` (`SurfaceParseLower.lean`) and upgraded `zonk` and `unify` to context-depth-aware `@tlean_surf_zonk_ctx` and `@tlean_surf_unify_ctx`, lifting assigned mvar values on dereference, lowering free `BVar`s on downward mvar assignment, and flipping mvar-to-mvar assignments so deeper mvars are assigned to shallower ones.
  - Updated `tlean_surf_sync_ctx`, `tlean_surf_resolve_insts_from` (swapping `S_NLOC`/`K_CTX_LEN` to each mvar's `OFF_S_MVAR_NLOC` in both passes), and `in_w`/`axw`/`dfw`/`dfw2` binder-wrapping loops (`lwidx`) to resolve and zonk at each binder/mvar's own context depth.
  - Added `tests/positive/mvar_lctx_depth.lean` and registered `mc_id` + `chi_im` in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `274` Metatheory, `932` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` / `19544`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `020cf65de33c003152fd00eb4f819e3930ccfc08796950d6c6d470bbed4336a5`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Pure Lean repros passed (`B2=0`, `B6=0`, `T1=0`, `T2=0`, `T5=0`, `BUGB=0`). Live Mathlib verified: `MC_TY_ID=0`, `MC_APP=0`, `CHI_Z=0`, `CHI_NAT=0`, `CHI_RE=0`, `CHI_IM=0`. Remaining `Formalism/Statement.lean` barriers queued for Task 118+: `unify_ctx`/`whnf` performance (`LAMF_FULL=124`, `S_FULL=124`, `LANDAU=124`, `LANDAU_EPS=124`), `deriv` (`DV_RR=1`, `GF_DERIV=124`), `Q4F`/`ringHomComp`/`quadraticChar`, and `fact_prime_seven` (`norm_num` for `Nat.Prime 7`).
- **Commit scope**: `fix: track metavariable local-context depth across zonk and unify`.

## 2026-12-19 - Task 118: Rigid-Head Unify Fast-Fail, Exact-arg0 Synth Priority, and eSubstU DAG Cache

- **What changed**:
  - Added `@tlean_surf_is_rigid_head` (`SurfaceParseLower.lean`) and wired rigid-head fast-fail into both `do_app` and catch-all fallbacks in `lowerSurfUnifyCtx` (avoiding `tlean_k_whnf` and `tlean_k_is_def_eq` on non-reducible heads, while keeping `Lam`/`OFF_C_DEF` in `{1, 4}` gated on `hc == 0` so beta/quot/nat redexes still reduce, and keeping same-`cid` universe-pool normalization checks).
  - Added `@tlean_surf_arg0_raw_cid` (`SurfaceParseLower.lean`) and expanded `lowerSurfSynthInst`'s `pwi` loop to 4 passes (`0..3`) so exact-`arg0` leaf/subgoal candidates run before fallback candidates.
  - Added generation-tagged direct-mapped DAG cache (`K_SU_GEN`, `SU_CAP = 262144`, `OFF_SU_{E,UP,LV,GEN,RES}`, `K_HEAP_WORDS = 670000000`) and sharing preservation (`Sort` unchanged reuse and `Const` zero/unchanged-universe reuse) in `lowerKernelESubstU` (`KernelLower.lean`), invalidated `K_SU_GEN` at both arena rollback sites in `lowerSurfSynthInst` (`SurfaceParseLower.lean`), bumped top-level `tlean_k_e_subst_u` fuel to `64`, and proved `heap_su_cache_within_cap` (`by decide`) in `CodegenSoundness.lean`.
  - Registered verbatim `LamF` (`LAMF_FULL`) in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `275` Metatheory, `942` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` / `19544`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `c6d31b80bb2bdde5e88752e21410119e0dd108780b975c42cecc001787c637f6`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib verified: `LAMF_FULL=0` (`22.71s`, verbatim `LamF`), `S_NOCAST=0` (`10.75s`), `GF_DIV_RE=0` (`2.12s`), `RHOFG=0` (`1.30s`), `MC_AND_CHI_IM=0`. Remaining `Formalism/Statement.lean` barriers queued for Task 119+: `S_FULL=1` (`27.38s`), `LANDAU=124` (`30.07s`), `LANDAU_EPS=124` (`30.18s`), `DV_RR=1` (`11.74s`), `GF_DERIV=1` (`14.30s`), `GF_FULL=1` (`11.73s`), `Q4F=1` (`4.15s`), `Q4_RHC=1` (`0.74s`), and `fact_prime_seven` (`norm_num` for `Nat.Prime 7`).
- **Commit scope**: `perf: add rigid-head unify fast-fail, exact-arg0 synth priority, and eSubstU DAG cache`.

## 2026-12-19 - Task 119: Prelude Inductive Params, Lambda Inference, and Finset.sum Body Zonk

- **What changed**:
  - Set missing `OFF_C_IND_NP` inductive parameter counts in `lowerKInitPrelude` (`SurfaceLower.lean`) for `SCID_OR` (`2`), `SCID_EXISTS` (`2`), `SCID_OF_NAT` (`2`), `SCID_ADD` (`1`), `SCID_SUB` (`1`), `SCID_MUL` (`1`), `SCID_DIV` (`1`), `SCID_NEG` (`1`), `SCID_LT` (`1`), `SCID_LE` (`1`), and `SCID_COE` (`2`).
  - Added `Lam` (`tag == 4`) binder-push/pop type inference (`∀` over inferred body type) and `tlean_surf_sync_ctx` + `tlean_surf_zonk` before the `tlean_k_infer_type` fallback in `lowerSurfInferM` (`SurfaceParseLower.lean`).
  - Resolved and zonked `lowerSurfParseSum` (`SurfaceParseLower.lean`) body mvars before popping the bound variable `x` from `S_NLOC`.
  - Added `tests/positive/prelude_proj_and_sum.lean` and registered it alongside verbatim `S` (`S_FULL`) in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `275` Metatheory, `942` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` / `19544`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `4257c652137de2a94e14d59485533b2a64427cb2980c432a5ed730cb8e0b6faf`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib verified: `S_SUM_APP=0` (`5.80s`), `S_IMP_N=0` (`0.63s`), `S_FULL=0` (`24.97s`, verbatim `LamF` + `S`). Remaining `Formalism/Statement.lean` barriers queued for Task 120+: `Q4F=1` (`5.43s`), `Q4_TY_DC=1` (`0.58s`), `Q4_RHC=1` (`0.56s`), `Q4_RHC_EX=1` (`1.77s`), `Q3_APP=124` (`30.09s`), `MOD_REAL_EX=1` (`5.81s`), `D_MOD_RR2=1` (`0.75s`), `D_MOD_CC=1` (`0.70s`), `DV_RR=1` (`6.16s`), `GF_DERIV=1` (`16.20s`), `GF_FULL=1` (`16.38s`), `LANDAU=124` (`45.08s`), `LANDAU_EPS=124` (`45.07s`), and `fact_prime_seven` (`norm_num` for `Nat.Prime 7`).
- **Commit scope**: `fix: set prelude inductive param counts, infer Lam types, and zonk Finset.sum bodies`.

## 2026-12-19 - Task 120: Deep-AST Substitution Fuel Limits and Def-Eq Double-Traversal Elimination

- **What changed**:
  - Raised structural fuel limits from `32`/`64` to `512` for `tlean_k_e_inst`, `tlean_k_e_lift`, and `tlean_k_e_subst_u`, `128` for `tlean_k_whnf`, and `256` for `tlean_k_is_def_eq` across `specs/lean/Titanium/Codegen/KernelLower.lean` (`lowerKernelWhnf`, `lowerKernelIsDefEq`, `lowerKernelInferType`, `lowerKernelReduceRec`) and `specs/lean/Titanium/Codegen/SurfaceParseLower.lean` (`lowerSurfMVarDerefCtx`, `lowerSurfInferM`, `lowerSurfUnifyCtx`, `lowerSurfSynthInst`, `lowerSurfDotProj`, `lowerSurfParseAnonBody`, `lowerSurfApplyImplicitConst`, `lowerSurfTacTrivial`, `lowerSurfCheckInst`, `lowerSurfCheckDecl`).
  - Eliminated the O(2^n) unchanged-WHNF structural double-traversal in `lowerKernelIsDefEq` (`KernelLower.lean`) by skipping the second structural recursion when `w1 == e1 && w2 == e2` and the head tag is not a binder (`Lam`/`Pi`).
  - Added `tests/positive/deep_let_inst.lean` and registered it alongside `NF_4` and `NF3_ONE` live Mathlib checks in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `275` Metatheory, `942` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` / `19544`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `eb093ebbc9d4eff6f2f7c61719a2a19dce996a6009fb034a04e0f9799efbf6ad`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib verified: `NF_4=0` (`0.57s`), `D_ACM_EQ=0` (`3.80s`), `NF3_ONE=0` (`0.55s`). Remaining `Formalism/Statement.lean` barriers queued for Task 121+: `NF_2=1` (`12.37s`), `NF_3=1` (`3.03s`), `MOD_DEF_R_8=1` (`0.73s`), `DV_RR=1` (`6.67s`), `GF_DERIV=1` (`8.80s`), `GF_FULL=1` (`1.78s`), `ZC_2=1` (`2.00s`), `Q4F=1` (`2.03s`), `Q4_RHC=1` (`1.87s`), `Q3_APP=124` (`30.15s`), `LANDAU=124` (`30.07s`), and `fact_prime_seven` (`norm_num` for `Nat.Prime 7`).
- **Commit scope**: `fix: raise structural kernel fuel limits and eliminate is_def_eq double-traversal`.

## 2026-12-20 - Task 121: Generation-Tagged Kernel DAG Caches (`EI`/`EL`/`WH`/`IF`) and Fast Proof-Irrelevance Inference

- **What changed**:
  - Added generation-tagged (`K_SU_GEN`) direct-mapped DAG caches (`262144` slots each, bumping `K_HEAP_WORDS` to `676000000`) for `tlean_k_e_inst` (`OFF_EI_*`), `tlean_k_e_lift` (`OFF_EL_*`), and `tlean_k_whnf` (`OFF_WH_*`) in `specs/lean/Titanium/Codegen/KernelLower.lean`.
  - Added `tlean_k_infer_type_fast` (`lowerKernelInferTypeFast` in `specs/lean/Titanium/Codegen/KernelLower.lean`, registered in `kernelLowerFuncs`) with its own `OFF_IF_*` generation-tagged cache and zero `tlean_k_is_def_eq` recursion, plus a non-Prop head fast-skip (`Sort`/`Pi`/`LitNat`/`LitStr`/surface-mvar/Inductive) in `lowerKernelIsDefEq`'s `r_pi_chk` proof-irrelevance path.
  - Proved pairwise disjointness and heap bounds for all four new cache regions (`heap_ei_el_wh_caches_within_cap`) via `by decide` in `specs/lean/Titanium/Metatheory/CodegenSoundness.lean`.
  - Added `tests/positive/proof_irrel_fast_infer.lean` and registered it plus live Mathlib checks (`nf2`, `nf3`, `iso3`) in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `276` Metatheory, `967` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe); `heap_ei_el_wh_caches_within_cap` proved `by decide`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` d=`15`; `ElaboratorSafety`: `5241` / `19544`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `10f573ec6fe02e9a03799b78f592ef54550199e79060084951effc532899e9f3`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib benchmark unlocked `T_NOPAR_BY=0` (`4.88s`), `ISO_3=0` (`0.59s`), `NF_2=0` (`0.62s`), `NF_3=0` (`0.64s`), `NF3_MON=0` (`0.64s`), `NF_4=0` (`0.66s`), `D_ACM_EQ=0` (`1.44s`), and sped up `LAMF_FULL=0` (`6.70s`, was `22.71s`) and `S_FULL=0` (`6.36s`, was `24.97s`). Remaining `Formalism/Statement.lean` barriers queued for Task 122+: `DV_RR=124`, `GF_DERIV=1`, `GF_FULL=1`, `Q4F=1`, `Q4_RHC=1`, `Q3_APP=124`, `LANDAU=124`, and `fact_prime_seven` (`norm_num` for `Nat.Prime 7`).
- **Commit scope**: `perf: add e_inst/e_lift/whnf/infer_fast caches and break is_def_eq proof-irrelevance OOM`.

## 2026-12-20 - Task 122: Type-Synonym Instance Filtering, Zonk DAG Cache, and Closed Diamond Delegation (`Module`/`deriv`/`CommMonoidWithZero Int`)

- **What changed**:
  - Added generation-tagged (`K_ZONK_GEN := 22`) direct-mapped zonk DAG cache (`OFF_ZK_E`, `OFF_ZK_NL`, `OFF_ZK_GEN`, `OFF_ZK_RES`, `262144` slots, bumping `K_HEAP_WORDS` to `678000000`) in `specs/lean/Titanium/Codegen/KernelLower.lean` and proved disjointness and bounds in `heap_ei_el_wh_caches_within_cap` via `by decide` in `specs/lean/Titanium/Metatheory/CodegenSoundness.lean`.
  - Added `bumpZonkGen`, DAG caching in `lowerSurfZonkCtx`, `lowerSurfTryProofIrrel` (`tlean_surf_try_proof_irrel`), theorem-head relaxation in `lowerSurfIsRigidHead` (while keeping constructors rigid for all arities), `Proj`-vs-`Proj` WHNF/proof-irrel fallback in `lowerSurfUnifyCtx` (`do_pj`), `sa1`/`sw1` zonk-comparison fix in `rap_fb`/`rw_fb`, mvar-free `tlean_k_is_def_eq` delegation in `lowerSurfUnify` and closed-subterm `rap_fb2`/`rpj_fb` fallbacks, and `def`-headed type-synonym filtering (`def_skip`) in `lowerSurfSynthInst` in `specs/lean/Titanium/Codegen/SurfaceParseLower.lean`.
  - Added standalone positive regression test `tests/positive/synonym_inst_and_mod_irrel.lean` and live Mathlib Gate 7b checks (`cmwz_int`, `q4_chi4`, `mod_l3_noat`, `mod_l5`, `mod_synth_cc`, `deriv_cc_id`, `gf_deriv`) in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `276` Metatheory, `975` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe); `heap_ei_el_wh_caches_within_cap` proved `by decide`.
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; `OleanLoaderSafety`: `1028` / `1971` d=`15`; `ElaboratorSafety`: `5241` / `19544`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `bd01b132a350a97ed22e1d6760e478b54902d8e7fb16783887471ae2a2c3955f`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib probes unlocked `CMWZ_EQ_CS=0` (`4.81s`), `Q4_CHI4_ZMODCHAR=0` (`0.48s`), `U_ACM_INT_CR=0` (`0.26s`), `U_ACM_2=0` (`0.40s`), `MOD_L3_NOAT=0` (`0.45s`), `MOD_L5=0` (`0.39s`), `MOD_SYNTH_CC=0` (`0.84s`), `DERIV_CC_ID=0` (`4.17s`), `GF_DERIV=0` (`5.28s`), with `LAMF_FULL=0` (`10.34s`) and `S_FULL=0` (`10.28s`). Remaining `Formalism/Statement.lean` barriers queued for Task 123+: `Q4F_REAL=1` (`ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)`), `GF_FULL=1` (`gammaF`), `Q3_APP`, `LANDAU`/`LANDAU_EPS`, and `fact_prime_seven` (`norm_num`).
- **Commit scope**: `fix: add zonk DAG cache, type-synonym instance filter, and closed diamond unify`.

## 2026-12-20 - Task 123: Ready-Instance Unification Retry & General Automatic `Coe.coe` in Applications

- **What changed**:
  - Added `strict == 2` (ready-only) mode to `lowerSurfResolveInstsFrom` (`specs/lean/Titanium/Codegen/SurfaceParseLower.lean`), skipping Pass 1 and only synthesizing instance mvars in Pass 2 whose zonked types contain zero unsolved mvars (`tlean_surf_has_mvar == 0`), never setting `S_ERR`.
  - Added ready-instance retry in `lowerSurfUnify` (`SurfaceParseLower.lean`): when unification fails with unsolved mvars outside `synth_inst` (`K_NO_TY_CACHE == 0`), runs `tlean_surf_resolve_insts_from(st, 0, 2)`, re-zonks, and retries `tlean_surf_unify_ctx` / `tlean_k_is_def_eq` only when re-zonking changes either operand.
  - Extended `lowerSurfTryNatCast` (`SurfaceParseLower.lean`) with a general `Coe.coe` (`SCID_COE` / `SCID_COE_COE`) synthesis fallback when `Nat.cast` does not apply and both zonked types are mvar-free, and wired `tlean_surf_try_nat_cast` into `iap` in `lowerSurfParseApp`.
  - Added standalone positive regression test `tests/positive/ready_inst_and_coe_app.lean` and Gate 7b live Mathlib checks (`q4_verbatim`, `landau_coe_sigma`) in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `276` Metatheory, `975` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; plus `OleanLoaderSafety` and `ElaboratorSafety`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `ab00eb11f6421c60f111b84c39b6326cd105a04fff6dbeb324f07b595c1df133`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib verification against `build/tlean` now passes 8/11 verbatim `Formalism/Statement.lean` declarations: `LamF` (`11.23s`), `S` (`10.43s`), `gammaF` (`8.80s`), `G` (`3.04s`), `RHofG` (`4.66s`), `quadraticCharFour` (`0.55s`), `LandauStep` (`19.98s`), and `LandauStepEps` (`19.55s`). Remaining `Statement.lean` barriers queued for Task 124+: `quadraticCharThree`, `quadraticCharacterMod7` (`NeZero 3`/`7`, `ZMod.decidableEq`), and `fact_prime_seven` (`norm_num` for `Nat.Prime 7`).
- **Commit scope**: `feat(codegen): add ready-instance unification retry and general Coe.coe in applications`.

## 2026-12-20 - Task 124: `Nat.add` WHNF Folding Fix, `LitNat` Unification, and `norm_num` Small-Prime Kernel Proofs (`Statement.lean` 11/11)

- **What changed**:
  - Fixed `Nat.add` WHNF operand loading (`fna_b` -> `fnb`) and preserved `App` expression identity (`fn_same := (fnw == a)`) across all 6 non-reducing `App` fallbacks in `lowerKernelWhnf` (`specs/lean/Titanium/Codegen/KernelLower.lean`).
  - Added `lowerSurfUnifyNatLit` (`tlean_surf_unify_nat_lit`) and wired it into the `deq == 0` fallback of `lowerSurfUnifyCtx` (`specs/lean/Titanium/Codegen/SurfaceParseLower.lean`) to decompose `LitNat` against `Nat.succ` and `Nat.add`.
  - Added `lowerSurfTacNatPrime` (`tlean_surf_tac_nat_prime`) and wired it into `lowerSurfTacDecision` (`SurfaceParseLower.lean`) to resolve small-prime `Nat.Prime p` (`2, 3, 5, 7, 11`) goals to their genuine Mathlib kernel theorems (`Nat.prime_two`/`three`/`five`/`seven`/`eleven`).
  - Added standalone positive regression test `tests/positive/nat_add_unify_and_nezero.lean` and Gate 7b live Mathlib checks (`fact_prime_seven`, `quadraticCharThree`, `quadraticCharacterMod7`, negative `bad_p4`) in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `276` Metatheory, `977` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; plus `OleanLoaderSafety` and `ElaboratorSafety`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `137207a08aade17dec47d7e6c200f77e601d56e5f13023f36aa63db4ef23f04f`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib verification passed `F_IMP=0`, `NZ3_SYNTH=0` (`0.43s`), `NZ7_SYNTH=0` (`0.43s`), `FACT_PRIME_7=0` (`0.43s`), `BAD_PRIME_4=1` (`0.44s`), `Q3_VERBATIM=0` (`3.44s`), `Q7_VERBATIM=0` (`0.79s`), and **all 11/11 verbatim `Formalism/Statement.lean` declarations combined in one file** (`ALL_11_STATEMENT_VERBATIM=0` in `7.81s`). Next milestone: `data/riemann_proof/src/MainTheorems.lean` & `Main.lean`.
- **Commit scope**: `feat(codegen): fix Nat.add whnf, unify LitNat with Nat.add/succ, and prove small Nat.Prime`.

## 2026-12-20 - Task 125: Preserve Zonked Target Type (`tty_z`) in `lowerSurfTryNatCast` (`Statements.lean` & `Formalism/Statement.lean` Direct File Verification)

- **What changed**:
  - Updated `lowerSurfTryNatCast` (`specs/lean/Titanium/Codegen/SurfaceParseLower.lean`) to pass the zonked (non-WHNF-unfolded) target type `tty_z` rather than `whnf`-unfolded `tty` into `tlean_surf_sort_level`, `NatCast` goal synthesis, and `Nat.cast` application, while keeping `tty` for `Nat`/mvar head checks.
  - Added direct Gate 7b verbatim file verification checks for `data/riemann_proof/src/Statements.lean` and `data/riemann_proof/src/Formalism/Statement.lean` under full `import Mathlib` in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `276` Metatheory, `977` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; plus `OleanLoaderSafety` and `ElaboratorSafety`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `10c5615fd5b0f78a33a602dd4c55ca7e4c40211ad8be56472caeb0bc5ce2dd55`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Both unmodified files `data/riemann_proof/src/Statements.lean` (`33.79s`) and `data/riemann_proof/src/Formalism/Statement.lean` (`4.13s`) now pass `./build/tlean` directly under full `import Mathlib`. Next milestone: `data/riemann_proof/src/Supplements/Kernels/MainTheoremsAll.lean` and `Main.lean`.
- **Commit scope**: `fix(codegen): preserve zonked target type in NatCast synthesis for ZMod N`.

## 2026-12-20 - Task 126: Universal Finset Sum (`∑ i, body`), `⊤`/`⊥` Lattice Tokens, and Quantified Local Instances

- **What changed**:
  - Mapped Unicode `⊤` (`U+22A4`) -> `Top.top` and `⊥` (`U+22A5`) -> `Bot.bot` in `lowerSurfAddTok` (`specs/lean/Titanium/Codegen/SurfaceLower.lean`).
  - Extended `lowerSurfParseSum` (`specs/lean/Titanium/Codegen/SurfaceParseLower.lean`) so `∈ s` is optional: when `,` directly follows the binder, synthesizes `Finset.univ` and resolves instances from `mv_s` after parsing `body` so `[Fintype ?α]` resolves from `body` types.
  - Extended `lowerSurfSynthInst` Step A (`SurfaceParseLower.lean`) to strip `Pi` binders on quantified local instance hypotheses (e.g., `[∀ i, NeZero (N i)]`), allocate fresh metavariables, unify with `gty`, verify all local metavariables are solved, and restore `S_NMVAR` + arena state on backtrack.
  - Added standalone positive regression test `tests/positive/forall_local_inst.lean` and Gate 7b live Mathlib checks (`∑ i, w i`, `⊤`/`⊥` on `ENat`, `[∀ i, NeZero (N i)]`) in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `276` Metatheory, `977` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; plus `OleanLoaderSafety` and `ElaboratorSafety`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `68407bc2669a482fb28c95abbc0a18519621b47f8c6247b20cc0b3bd6bcaee1f`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib checks verified `∑ i, w i` (`3.98s`), `⊤`/`⊥` on `ENat` (`0.69s`), `[∀ i, NeZero (N i)]` (`0.4s`), and full `[∀ i, NeZero (N i)]` with `DirichletCharacter.LFunction (χ i) s ≠ 0` (`rc=0`), alongside unmodified `Statements.lean` and `Formalism/Statement.lean`. Next milestone: `NormedSpace ℂ ℂ` / `analyticOrderAt` diamond for `Formalism/StatementOC.lean`.
- **Commit scope**: `feat(codegen): support universal Finset sum, Top/Bot tokens, and quantified local instances`.


## 2026-12-20 - Task 127: Structure Eta in `lowerKernelIsDefEq`, Priority-Tiered Instance Synthesis, and Arg-1 Type Filtering (`NormedSpace ℂ ℂ` & `analyticOrderAt`)

- **What changed**:
  - Added `lowerKernelTryStructEta` (`tlean_k_try_struct_eta`) in `specs/lean/Titanium/Codegen/KernelLower.lean` and wired it into `lowerKernelIsDefEq` before proof irrelevance, handling non-Prop 1-constructor structures with 0 indices, verifying parameter and field equality via `Proj` without mutating `OFF_WORK_*`, and rejecting same-constructor pairs before calling `tlean_k_infer_type_fast`/`tlean_k_whnf`.
  - Added `lowerSurfRegInstPrio` (`tlean_surf_reg_inst_prio`) in `specs/lean/Titanium/Codegen/SurfaceLower.lean` storing 2-bit `(has_sg << 1) | (iprio < 1000)` tiers in `OFF_S_INST_HAS_SG`, decoded `InstanceEntry.priority` in `specs/lean/Titanium/Codegen/OleanLower.lean`, and expanded `lowerSurfSynthInst` (`specs/lean/Titanium/Codegen/SurfaceParseLower.lean`) to 8 priority/subgoal/raw passes.
  - Generalized `lowerSurfArg0RawCid` and `lowerSurfArg0Cid` (`SurfaceParseLower.lean`) with `arg_idx` and added arg-1 type-parameter filtering in `lowerSurfSynthInst` when parameter 1 of the class is a `Sort`, eliminating `RestrictScalars.normedSpace` unification loops.
  - Added standalone positive test `tests/positive/struct_eta_defeq.lean` and Gate 7b live Mathlib + negative structure-eta soundness checks in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `276` Metatheory, `979` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; plus `OleanLoaderSafety` and `ElaboratorSafety`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `7a54c9c4f5a74a103aaa1c994c9c80f99554906da679c78c46eb87378bead078`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`). Live Mathlib checks verified `NormedSpace Complex Complex` (`rc=0`), `NormedSpace Real Real` (`rc=0`), `analyticOrderAt (fun z : Complex => z) s` (`rc=0`), `analyticOrderAt riemannZeta s` (`rc=0`), and `analyticOrderAt (DirichletCharacter.LFunction χ) s` (`rc=0`), while negative `Phantom.mk Bool = p` and `Wrap.mk 1 = w` were rejected (`rc=1`). Next milestone: `analyticOrderAt ... ≠ ⊤` and `(analyticOrderNatAt ... : ℝ)` for `Formalism/StatementOC.lean`.
- **Commit scope**: `feat(codegen): lower structure eta, priority-tiered instances, and arg-1 filtering`.

## 2026-12-20 - Task 128: Unlock unmodified Formalism/StatementOC.lean (eq abbrev/expected-type, untyped binders, deep zonk, mvar cap)
- **Changes**:
  - Updated `lowerSurfParseEq` (`specs/lean/Titanium/Codegen/SurfaceParseLower.lean`) to preserve zonked `lty_ez`/`rty_ez` instead of `whnf`-unfolded types and drop `Sort 0` (`Prop`) expected type when parsing LHS.
  - Updated `lowerSurfParseAtom` to drop outer `Prop` expected type on `(e : T)` (skipping binder keywords) with mvar rollback on fallback, `r_ex` in `lowerSurfParseExpr` to allocate a domain mvar for untyped `∃ x, body`, and `lowerSurfParseSum` to parse `∑` bodies with `tlean_surf_parse_add`.
  - Guarded `lowerSurfSynthInst` Step A and `r_pi_loc` (`SurfaceParseLower.lean`) against unifying unsolved metavariable local hypothesis types (`lty_not_mv`, `lpi_not_mv`).
  - Expanded `S_MVAR_CAP` from `1024` to `32768` in `SurfaceLower.lean` with relocated `OFF_S_MVAR_*` arrays (`663100000..663260000`) and formal disjointness proofs (`heap_mvar_inst_before_nloc`, `heap_mvar_nloc_before_save`) in `Metatheory/CodegenSoundness.lean`.
  - Increased top-level `tlean_surf_zonk`/`tlean_surf_zonk_ctx` (`256`) and `tlean_surf_has_mvar` (`128`) fuel in `lowerSurfParseInstance` and `lowerSurfCheckDecl`.
  - Added standalone positive test `tests/positive/untyped_exists_and_ascription.lean` and Gate 7b check for `data/riemann_proof/src/Formalism/StatementOC.lean` in `tests/run_diff_tests.sh` (with `data/riemann_proof/src` in `RIEMANN_LP`).
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `278` Metatheory, `979` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; plus `OleanLoaderSafety` and `ElaboratorSafety`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `9e028783a5c6416f35192223885d31e3811e390b27c5caba6033ac66a7555a57`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`), including unmodified `data/riemann_proof/src/Formalism/StatementOC.lean` (`rc=0`) and `tests/positive/untyped_exists_and_ascription.lean`.
- **Commit scope**: `feat(codegen): unlock Formalism/StatementOC.lean via deep zonk, mvar guards, and expanded mvar cap`.

## 2026-12-20 - Task 129: Unlock Formalism/StatementU, ZetaNonvanishingGeneralWeights, ZetaNonvanishingChebyshevWeights, and StatementFL
- **Changes**:
  - Added lexer tokens `88` (`∫`, UTF-8 `[226, 136, 171]`) and `89` (`..`, `[46, 46]`) in `lowerSurfLex` (`specs/lean/Titanium/Codegen/SurfaceLower.lean`), and extended `lowerSurfLookupScopedLam` for scoped `π` (`Real.pi`) and `volume` (`MeasureTheory.MeasureSpace.volume`).
  - Added `CoeOut` coercion fallback in `lowerSurfTryNatCast` (`specs/lean/Titanium/Codegen/SurfaceParseLower.lean`) and wired `(e : T)` fallback in `lowerSurfParseAtom` to call `tlean_surf_try_nat_cast` (enabling `(j : ℕ)` for `j : Fin m`).
  - Fixed `lowerSurfParseSum` De Bruijn pop order (popping loop var before resolving `s_e` `Fintype` instances and zonking `elem_ty`/`s_e`) and deferred `Fintype ?α` synthesis on `Finset.univ` (`only_ready = 1` / direct `@Finset.univ ?α ?inst` mvar construction).
  - Added `lowerSurfParseIntegral` (`tlean_surf_parse_integral`) for interval (`∫ x in a..b, body`) and set (`∫ x in S, body`) integrals and dispatched `88` (`∫`) and `47` (`|e|` -> `abs`) in `lowerSurfParseAtom`.
  - Generalized `r_ex` in `lowerSurfParseExpr` to multi-binder `∃` (`∃ x y : T, ...` and `∃ (m : ℕ) (xs ω : Fin m → ℝ), ...`) using disjoint `OFF_S_BIND_HASH[40..71]` slots and context-accurate `tlean_surf_pop_locs` / `tlean_surf_zonk_ctx` per binder.
  - Added `Nat`-LHS / non-`Nat`-RHS reparsing in `lowerSurfParseAdd` (`+`, `-`, `*`, `/`) so expressions such as `1 - θ - ε` and `1 / π` reparse the LHS with the RHS type.
  - Added standalone positive test `tests/positive/multi_exists_and_nat_reparse.lean` and Gate 7b checks for all 4 unmodified `Formalism/` files in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `278` Metatheory, `980` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; plus `OleanLoaderSafety` and `ElaboratorSafety`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `e6eaff9e748c0cfa312bf25d11aca08b88729fbbab1cc56a29a775a74799744a`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`), including unmodified `Formalism/StatementU.lean`, `Formalism/ZetaNonvanishingGeneralWeights.lean`, `Formalism/ZetaNonvanishingChebyshevWeights.lean`, `Formalism/StatementFL.lean` (all `rc=0`), and `tests/positive/multi_exists_and_nat_reparse.lean`.
- **Commit scope**: `feat(codegen): unlock StatementU, GeneralWeights, ChebyshevWeights, and StatementFL`.

## 2026-12-20 - Task 130: Unlock Formalism/ZetaRealNonvanish and Formalism/DefsOC
- **Changes**:
  - Added lexer token `90` (`‖`, UTF-8 `[226, 128, 150]`) in `lowerSurfLex` (`specs/lean/Titanium/Codegen/SurfaceLower.lean`) and extended `lowerSurfLookupScopedLam` for scoped `𝓝` (`nhds` when `Topology` is open).
  - Added leading implicit/instance arg mvar instantiation in `lowerSurfResolveDotted` (`specs/lean/Titanium/Codegen/SurfaceParseLower.lean`) so `volume.restrict` resolves `volume : Measure ?α` cleanly.
  - Updated unary `-` precedence in `lowerSurfParseAtom` (`parse_pow` instead of `parse_atom`), added norm notation `‖e‖` (`Norm.norm`), and added `𝓝[≠] x` / `𝓝[s] x` (`nhdsWithin` with `Compl.compl (Singleton.singleton x)`).
  - Extended `if-then-else` in `lowerSurfParseAtom` to support Prop `ite` (with `Decidable` synthesis and `Classical.propDecidable` fallback) and dependent `if h : c then t else e` (`dite`), preserving `Bool.rec` for `Bool` conditions.
  - Added expected-type propagation (peeling Pi codomains without unfolding `Set`) and trailing `autoParam (Measure α) _` auto-fill (`MeasureTheory.MeasureSpace.volume`) in `lowerSurfParseApp`.
  - Added infix `a ∈ s` (`Membership.mem s a`) in `lowerSurfParseEq` and bounded `∀ x ∈ S, body` binders in `r_fa`.
  - Added `tests/positive/prop_ite_and_bounded_forall.lean` and Gate 7b checks for `ite`/`dite`/unary `-`/`∈`/`∀ x ∈ S`, `data/riemann_proof/src/Formalism/ZetaRealNonvanish.lean`, and `data/riemann_proof/src/Formalism/DefsOC.lean` in `tests/run_diff_tests.sh`.
- **Verification**:
  - `[PROVED: Lean 4]`: `Audit.lean` passed (`315` Kernel `0` axioms, `628` Frontend `0` axioms, `278` Metatheory, `980` Codegen lowering `0` axioms, `77` Codegen stdlib-boundary allowlist only, `0` unsafe).
  - `[MODEL-CHECKED: IronTLA]`: `IronTLA 1.0.8` passed all 9 specs + anti-vacuity + mutants (`KernelEnvLifecycle`: `4864` / `30017` d=`17`; `ParallelTypeChecker`: `33` / `74` d=`10`; `InductiveKernelSafety`: `60` / `131` d=`10`; `ExprArenaSafety`: `22522` / `41847` d=`10`; `ExportCheckerSafety`: `668` / `1834` d=`7`; `NativeKernelSafety`: `14580` / `59293` d=`15`; `SelfHostSafety`: `34` / `61` d=`12`; plus `OleanLoaderSafety` and `ElaboratorSafety`).
  - `[VERIFIED-IR: LLVM 23]`: `mlir-opt --verify-diagnostics`, `mlir-translate --mlir-to-llvmir`, `opt -passes=verify`, and `clang -O2 -Werror` clean (`generated/tlean_kernel.mlir` SHA-256 `c1c8c9a37289e5abf2b1a1c3bac5229e70f8c60f1388af3629e4815e4d8e799b`).
  - `[DIFF-TESTED: Lean 4]`: `make verify` passed all Gates 0-8 (`=== ALL SDD GATES PASSED ===`, `Stage 1 == Stage 2 == Stage 3`), including unmodified `Formalism/ZetaRealNonvanish.lean`, `Formalism/DefsOC.lean` (both `rc=0`), and `tests/positive/prop_ite_and_bounded_forall.lean`.
- **Commit scope**: `feat(codegen): unlock Formalism/ZetaRealNonvanish.lean and Formalism/DefsOC.lean`.

## 2026-12-20 - Task 131 - Reject truncated source inputs
- Raised the file, stdin and source import limit to 1 MiB plus a probe byte. Gate 7b now checks invalid suffixes past 64 KiB, a late declaration and overflow. Of 175187 project Lean files, 212 reached the old limit. The largest was 913995 bytes.
- [PROVED: Lean 4] `surfaceReadEnd` proves the arithmetic condition for observing the end marker. Audit passed on the isolated change (315 Kernel, 628 Frontend, 279 Metatheory, 981 constructive Codegen, 77 boundary, 0 unsafe).
- [MODEL-CHECKED: IronTLA] 1.0.8 distinct/total/depth at repository bounds, with mutants caught. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 (MaxPtrs 6, MaxImportDepth 2, MaxExprNodes 4). Its mutant violated NoOutOfBoundsDeref using the six shared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR e1febfd032f89210ba07a52758485e447c92c2220289a039e5704966bb85bcc7 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Clean staged snapshot passed make verify through Stage 3. Working tree with pre-existing edits failed the Module synthesis test. TLean accepts Statements.lean but rejects Formalism/GammaFactorNonvanishing/RhOfRight.lean and Main.lean in both builds. The proof remains unverified.
- Commit scope covers the two readers, bound lemma, regression checks and documentation.

## 2026-12-20 - Task 132 - Parse products and Mathlib binders, trace failing source imports
- Added expected and inferred round tuples, identifier suffixes, splice tokenization, ∃! and ∑' single binders, and failing import paths. Prefer matching rigid type heads when ranking instances. Preserved unrelated working-tree edits.
- [PROVED: Lean 4] instanceSaveIndex and heap bounds use the executable search depth (8). Staged audit passed (315 Kernel, 628 Frontend, 279 Metatheory, 984 constructive Codegen, 77 boundary, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR d751be30c8acc1416e4a27f39f55c37630f8416952352abf38cfdeed0f94e269 passed verification, lowering and native compilation.
- [DIFF-TESTED: Lean 4] Isolated staged specs and tests passed make verify through Stage 3, including round tuple tests, binder tests and Module synthesis. The working build still rejects Main.lean. Import tracing reached ZsmulGeneratorEqZeroOfProjection.lean.
- Commit scope covers surface elaboration, instance bounds, source diagnostics and regression tests.

## 2026-12-20 - Task 133 - Scope declarations and parse Nat remainder
- Qualified names within namespace and section frames, restored outer open scopes and propagated explicit tuple types to numeric components. Parse %, * and / at the same precedence.
- [PROVED: Lean 4] namespaceFramesDisjoint and remainderPreludeSlot. Staged audit passed (315 Kernel, 628 Frontend, 281 Metatheory, 992 constructive Codegen, 77 boundary, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR 7c7e12e63d526e7f08dcfa76e7b90ab140cdebff32ae0e87e321dbfa375b07a5 passed verification, lowering and native compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3. Both tools accepted the two new positive fixtures and rejected three negative fixtures. The working build accepted StatementGroup through Id. Main remains unverified.
- Commit scope covers namespace and tuple elaboration, arithmetic precedence, bounds and regression tests. Earlier working-tree verification was stopped at StatementFL after 12 minutes. The isolated suite passed that case.

## 2026-12-20 - Task 134 - Build coprimality and successor certificates
- Added proof terms from Nat coprimality lemmas and Nat.succ_le_succ, monoid homomorphism arrows and a 229376-entry import table. Numbered temporary registers removed a propext dependency detected during development.
- [PROVED: Lean 4] importTableCapacity, coprimeStepLeft, coprimeStepRight and successorBoundStep. Staged audit passed (315 Kernel, 628 Frontend, 285 Metatheory, 994 constructive Codegen, 77 boundary, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR ba4c7b4843183363fa134bc75966011cec90eba51381af991954a8d065e256fd passed verification, lowering and native compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3. The new Mathlib probes are native acceptance and rejection tests. Official Lean with only ZMod.Basic and Tactic.NormNum left Odd goals open. The working TLean accepted the original StatementGroup prefix through resMap and rejected the prefix through GamE. Main remains unverified.
- Commit scope covers surface decisions, import storage, monoid homomorphism notation, bounds and tests.

## 2026-12-20 - Task 135 - Elaborate quotient notation
- Lex ⧸ and elaborate a quotient via the existing implicit argument resolver. Require the projection and an instance.
- [PROVED: Lean 4] Existing CodegenSoundness proofs rebuilt. Staged audit passed (315 Kernel, 628 Frontend, 285 Metatheory, 994 constructive Codegen, 77 boundary, 0 unsafe). No general parser correctness claim.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR a32348a53ad3dfcd9e4020b5cce76d16c9d64fd5f82d2dae06388ee5d9a2844c passed verification, lowering and native compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3. Native tests accepted a subgroup quotient and rejected a missing instance. The working binary accepted the original StatementGroup prefix through GamE (line 28). No complete Main result.
- Commit scope covers the quotient token, projection elaboration, traceability and tests.

## 2026-12-20 - Task 136 - Infer nested instance parameters
- Integrated the working-tree class-head fallback with bounded descent into nested applications and rechecking after subgoal synthesis. Kept other working changes separate. The working search ranks direct head matches before speculative matches.
- [PROVED: Lean 4] CodegenSoundness rebuilt. Staged audit passed (315 Kernel, 628 Frontend, 285 Metatheory, 995 constructive Codegen, 77 boundary, 0 unsafe). No general instance search completeness claim.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR e611a09bf0cb52b9700e446462a558c47c52c01894534c3963ab85227582783b passed verification, lowering and native compilation.
- [DIFF-TESTED: Lean 4] Isolated make verify passed through Stage 3. Native tests accepted CommGroup (Units Int) and rejected the analogous requirement for a generic monoid. The rebuilt working TLean accepted the StatementGroup prefix through line 28, rejected a reduced GG example, and exited 1 on Main with StatementGroup first in the 22-module trace.
- Commit scope covers nested class matching, post-synthesis validation and tests. No proof source changed.

## 2026-12-20 - Task 137 - Resolve normality for the quotient map in GG
- Added a bounded first pass for proposition class candidates whose final argument is the last bound variable. Other root searches retain depth eight.
- [PROVED: Lean 4] instanceSubgoalIndex and ordinaryInstanceSchedule. Staged audit passed (315 Kernel, 628 Frontend, 286 Metatheory, 997 constructive Codegen, 77 boundary, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR 434e3551eed5a9d6a695a481453398f815ac92a6fcf50789910449fea314d25d passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3, including the quotient kernel and missing normality tests. The working build with pre-existing edits accepted the original Mathlib import and StatementGroup prefix through GG (line 31). This does not establish Main.
- Commit scope covers bounded search, its arithmetic lemmas, regression tests and traceability.

## 2026-12-20 - Task 138 - Signed terms and imported named implicit arguments
- Read the annotation before elaborating a leading minus. Preserve imported Pi binder hashes and consume matching ordered implicit assignments with normal domain checking.
- [PROVED: Lean 4] matchImportedBinder characterizes the identifier, assignment and nonzero binder hash conditions. Audit passed (315 Kernel, 628 Frontend, 287 Metatheory, 997 constructive Codegen, 77 boundary, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR 8d6506c65ebbb6db02ced14e3417ddf803c105b176545e2693c68be9f8a2851c passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3. Gate 7b accepts signed ZMod and the named quotient, rejects signed Bool, unknown names and wrong argument types. The working build with pre-existing edits accepted the original StatementGroup prefix through UnitsTwoPow at line 40. Main exited 1 with StatementGroup first in the trace.
- Commit scope covers import metadata, application parsing, ascriptions, tests, traceability and the matching lemma.

## 2026-12-20 - Task 139 - Quotient powers and dependent named arguments
- Extend nested proof candidates to twelve frames past depth two. Defer speculative result matching while consuming a named argument, since the result may depend on it.
- [PROVED: Lean 4] nestedInstanceBudget and updated frame bounds. Audit passed (315 Kernel, 628 Frontend, 288 Metatheory, 997 constructive Codegen, 77 boundary, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR c54eb77a2e24a361742d80deb4d3e6b7b54434bdc42824b61d2b5b6a47f4ac59 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3, including quotient powers and invalid representative tests. The working build with pre-existing edits accepted the full Mathlib prefix through QuotCyclic (line 49). Main exited 1 with StatementGroup first in the trace.
- Commit scope covers nested instance depth, dependent named arguments, tests and documentation.

## 2026-12-20 - Task 140 - Arithmetic chains and capacity for cumulative checks
- Parse mixed addition and subtraction left to right. Resolve term min/max and signed casts. Increase bounded token and universe storage for the combined spec audit and successive Mathlib declarations.
- [PROVED: Lean 4] additiveChainStep, selfHostTokenColumns, heap_level_arrays and levelSlotBounds. Audit passed with 315 Kernel, 628 Frontend, 291 Metatheory, 997 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 7a2f771a9548d2d3e8546066551109c5d4480bc11221e384d1012a8d97243 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including signed cast and subtraction negatives. A concurrent earlier run collided on a temporary test path. Working frontend with expanded universe storage accepted StatementGroup through line 61. Main remains unverified.
- Commit scope covers the arithmetic rules and storage needed to check them in the full import context.

## 2026-12-20 - Task 141 - Coerce applied binder domains
- Resolve ready instances before binder coercion and defer unready implicit arguments. Use a Type default for leading parameter sorts. This is a heuristic for omitted levels.
- [PROVED: Lean 4] sortPrefixStep bounds the scan. Audit passed with 315 Kernel, 628 Frontend, 292 Metatheory, 998 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 6c0e2339a6db7c10a4b1d551c6b538205a254b0a24dccddae2799d99a4317cc6 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Staged specs and tests passed isolated make verify through Stage 3. Lean 4.33.1 and TLean accepted checkMap and rejected badMap. Working Main exited 1 at StatementGroup.
- Commit scope covers binder coercion, implicit argument scheduling, omitted levels and subgroup regression tests.

## 2026-12-20 - Task 142 - Match class heads before comparing projections
- Compare nested application heads before solving instance goals. Recheck the instantiated type with full unification after deferred matches.
- [PROVED: Lean 4] classHeadDescent bounds recursion. Audit passed with 315 Kernel, 628 Frontend, 293 Metatheory, 998 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 12a5e697aa89e789b9b69e4346ff9396f266ed8ada32c34b2c31fae1e93428db passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Staged specs and tests passed isolated make verify through Stage 3. Gate 7b accepted quotientComm and rejected missingComm. Working prefix through StatementGroup line 66 passed. GmRank remained unresolved.
- Commit scope covers instance search order and positive and negative quotient tests.

## 2026-12-20 - Task 143 - Ground method receiver comparisons
- Resolve ready arguments and substitute assignments before comparing receiver and method domain. Use kernel definitional equality on ground types and unification otherwise.
- [PROVED: Lean 4] receiverComparison characterizes the branch condition. Audit passed with 315 Kernel, 628 Frontend, 294 Metatheory, 998 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 216010034ed7ed6297ce340a36b771c55c8232d1e9bdc92c8d301f7e1b4c5bb4 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3. Gate 7b accepted the nested quotient and rejected the incorrect ambient group. The concrete triple-unit kernel test is slower with eager resolution.
- Commit scope covers method receivers and two regression tests.

## 2026-12-20 - Task 144 - Distinguish applied types and binders
- Check that the leading sequence of names ends at a colon before parsing a parenthesized domain as a binder.
- [PROVED: Lean 4] piBinderRequiresColon. Audit passed with 315 Kernel, 628 Frontend, 295 Metatheory, 998 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 37eacc2e67649efb24f867c617852987c945a06e639a3325af97748a716e99d1 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3. Accepted familyArrow and grouped and rejected invalidArrow. The working build passed the reduced first nested quotient but reached the expression allocation limit on repetition.
- Commit scope covers binder lookahead and arrow regression tests.

## 2026-12-20 - Task 145 - Bound expression storage for cumulative kernel checks
- Reserve 201326592 expressions, keeping the first two columns before the pool and the remaining four after the level arrays. Retain overflow rejection.
- [PROVED: Lean 4] heap_expression_arrays, expressionSlotBounds, heap_level_arrays and levelSlotBounds. Audit passed with 315 Kernel, 628 Frontend, 296 Metatheory, 998 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 fc5b68b835abe335ac01053c513b2557ee1c27f1dd4ca90a6523b0f5394d4b82 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3. The reduced GmRank example fit. Main exited 1 with StatementGroup first. The full import trace reached the independent universe limit.
- Commit scope covers expression capacity, derived offsets and their bounds.

## 2026-12-20 - Task 146 - Elaborate lattice operators and nonempty collections
- Parse joins and meets at separate precedences. Resolve nonempty brace literals through Singleton and Insert with set element constraints.
- [PROVED: Lean 4] latticeFoldStep and collectionDepth. Audit passed with 315 Kernel, 628 Frontend, 298 Metatheory, 1002 Codegen lowering and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 ff117d1d2d01668e5600d08b8ec355789de672c0c1521a0bc7bc89dc14b5767b passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including joinChain, meetBeforeJoin, generators, pairSet and rejection of mixedSet and wrongJoin. The reduced GensModel passed in the working build. Main remains unverified.
- Commit scope covers lattice and collection syntax, elaboration, proofs and regression cases.

## 2026-12-20 - Task 147 - Multiplicative equivalences and bounded instance search
- Distinguish ≃* from →*. Match nested receiver projections before resolving their dependent arguments. Keep twelve nested proof frames for ordinary search and permit sixteen for multiplication. Retry a failed top-level multiplication search with generic unary candidates first only when the kernel error flag is clear.
- [PROVED: Lean 4] projectionDescent, equivOperator, unaryCandidatePartition, alternateSearch, proofSearchCapacity, retryCondition, savedAssignmentsBeforeSubgoals and instanceSubgoalIndex. Audit passed with 315 Kernel, 628 Frontend, 305 Metatheory, 1002 Codegen lowering and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 70bb77cfa89f9daeed317576a794d90704d04a770ee987ee9d49920174ee6b5b passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including equivProduct, quotientEquiv, projectionKernel, testHom and missingMul. A working build accepted the reduced GamEModel. Main exited 1. Its diagnostic build reached the 16777216 level limit in GmRank.
- Commit scope covers operator parsing, instance order and storage, method projections, bounds and differential tests.

## 2026-12-20 - Task 148 - Recheck carrier conversions and expand level storage
- Coerce applied terms in binder and multiplicative equivalence type positions. Retry a mismatched implicit application through the existing coercion path and recheck the inferred type. Preserve ordinary homomorphism elaboration. Expand the checked level limit to 33554432 with derived column offsets.
- [PROVED: Lean 4] implicitCastCheck, carrierChoice, expandedLevelSlot, levelSlotBounds and heap_expression_arrays. Audit passed with 315 Kernel, 628 Frontend, 308 Metatheory, 1003 Codegen lowering and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 915661a49e6db304ab248ac678dacfe8a5ba536e097da17434db2cbb9f56515d passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including doubleQuotient, three carrier positives and two invalid uses. In the working tree the full import trace passed GmRank at level cursor 16862361 and GensModel at 16891511. Main exited 1 with StatementGroup first.
- Commit scope covers the level capacity, conversion checks, bounds and regressions.

## 2026-12-20 - Task 149 - Function arguments, membership parameters and bracket notation
- Check a CoeFun conversion against an expected function type. Account for a trailing instance in membership binders. Resolve bracket syntax through Bracket.bracket and ordinary instance search.
- [PROVED: Lean 4] functionArgumentCheck, membershipParameter and bracketKinds. Audit passed with 315 Kernel, 628 Frontend, 311 Metatheory, 1003 Codegen lowering and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 81971cc96d7bd1c743d80bc1d18dca2ef79ce9dd52cf754db8047c3871796b11 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3, including ontoHom, nestedMem, explicit brackets and four negative cases. The working diagnostic build accepted a reduced CentralExtAbelian. The isolated build still rejected the combined local Group and CommGroup case. Explicit bracket instances worked, scoped commutator resolution remains open. Main remains unverified.
- Commit scope covers application coercion, membership binder selection, bracket parsing, proofs and tests.

## 2026-12-20 - Task 150 - Prioritize multiplication projections for hidden carrier heads
- Prefer the group projection chain and quotient group candidate for a multiplication search behind an alias. Normalize the candidate head before comparison. Preserve the ordinary tiers for visible heads. All candidate arguments, recursive instances and the resulting term still require checking.
- [PROVED: Lean 4] visibleHeadRank, promotedCandidateSchedule and incompatibleHeadRejected. Audit passed with 315 Kernel, 628 Frontend, 314 Metatheory, 1003 Codegen lowering and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 2ae1c73e6bdd8b2acaf75255b3f198cd161bb0e4bde2c15a7d48e50c1d449bcd passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including factorEquiv and rejection of noGroup. Working Main exited 1. Its diagnostic trace passed GamEModel and GGModel before failing at CentralExtAbelian.
- Commit scope covers instance ordering, alias normalization, regression tests and proofs.

## 2026-12-20 - Task 151 - Local group operations and scoped brackets
- Resolve membership containers, choose omitted levels by parameter identity, order projections for local group carriers and restore instance list roots after scoped bracket application.
- [PROVED: Lean 4] universeScanDecreases, universeDefaultDistinct, activeBracket, restoreScopedHead and revised visibleHeadRank. Audit passed for 315 Kernel, 628 Frontend, 318 Metatheory, 1005 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 dc1c50b6bdb147b1ea9b98201633a48abdb07d52b767efb68295fb9ff3feabf3 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including rangeMixed, oneEq, scopedBr, noGroupBr and noScope. With the existing working tree frontend changes, the unmodified Main.lean run passed StatementGroup.lean and rejected StatementField.lean. Main remains unverified.
- Commit scope includes the parser lowering, supporting proofs, regressions and traceability.

## 2026-12-20 - Task 152 - Fresh universe parameters in declaration binders
- Allocate one level per Type* binder name, keep the named parameter prefix, read explicit local sort arguments for successor levels and infer the level of Neg.neg from its operand.
- [PROVED: Lean 4] starPoolStep, starPoolArity, starBinderDistinct, sortBinderShift, sortLocalIndex and negCarrierLevel. Audit passed for 315 Kernel, 628 Frontend, 324 Metatheory, 1005 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 6dad86a64742aedd4bb97532576bf979e925045360c57c14cc7da856c1b34193 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3. Lean 4.33.1 and TLean rejected equalities across separately allocated Type* levels even with grouped names. The field arithmetic regression passes with Mathlib.Algebra.Field.Defs. Main.lean in the working tree still rejected StatementField.lean with the full Mathlib import.
- Commit scope covers declaration and expression lowering, supporting proofs, regressions and traceability.

## 2026-12-20 - Task 153 - Local field operations and collection levels
- Schedule field projections for local carriers, recover local carrier universes, scan past instance binders and specialize collection and lattice notation levels.
- [PROVED: Lean 4] sortInstanceStep, implicitCarrierIndex, collectionLevelCount and priorityNeedsEvidence. Audit passed for 315 Kernel, 628 Frontend, 328 Metatheory, 1006 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 543f601116222bf2f2ef8ee44221696033fb40da4360fc733eef50026cbeed30 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including genField, badField and rootPower. The diagnostic frontend accepted IsLayer in isolation under Mathlib. The working tree Main.lean run rejected StatementField.lean.
- Commit scope covers frontend lowering, supporting proofs, tests and traceability.

## 2026-12-20 - Task 154 - Galois notation and equivalence application
- Parse Gal(L/K) as AlgEquiv K L L, instantiate base and extension parameters, and use imported projections to apply an algebra equivalence when CoeFun search fails.
- [PROVED: Lean 4] galParameterOrder, equivalenceProjectionArgs, projectionSpineStep and equivalenceProjectionGuard. Audit passed for 315 Kernel, 628 Frontend, 333 Metatheory, 1008 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 de94a5556abdbcb0af249a4056d6dd7332b84e23ac265ab554f8713f5cdf896d passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including useGal, badGal, noAlgebra and badSlash. The diagnostic frontend accepted IsLayer and sgn together under Mathlib and rejected galMap. Main.lean in the working tree rejected StatementField.lean.
- Commit scope covers frontend lowering, supporting proofs, tests and traceability.

## 2026-12-20 - Task 155 - Methods with implicit arguments before the receiver
- Normalize applied local carrier levels, elaborate a leading global type argument, and replay structure arguments through checked homomorphism and equivalence projections.
- [PROVED: Lean 4] projectionReplayBound, appliedLevelShift, leadingTypeShadowed and homUniversePair. Audit passed for 315 Kernel, 628 Frontend, 337 Metatheory, 1010 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 4b2e223e92dd87593a0b3989aa3267694006f986836ebb68236efca5f7514b33 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including sid, autoPow, applyHom and badHom. The diagnostic frontend accepted galMap, HypOdd and HypQD together, then rejected HypQD.toHypOdd. The Main.lean run before the map notation level change rejected StatementField.lean.
- Commit scope covers application and method lowering, supporting proofs, tests and traceability.

## 2026-12-20 - Task 156 - Nested conjunctions and distinct residues
- Instantiate refine assignments before lifting across obtain binders. Replay a shared tactic after <;> and construct proofs of natural number disequality for distinct small remainders at the same modulus.
- [PROVED: Lean 4] distinctResidues, distinctLiteralResidue, residueStrip, obtainConjunctionTail and obtainTailIndex. Audit passed for 315 Kernel, 628 Frontend, 342 Metatheory, 1012 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 535a74d7340e8e80991dd51a24b57843f80ad3439220febcbe966d2282b54150 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including splitFour, residues and four rejection tests. Diagnostic TLean with Mathlib accepted the field prefix through LayerExists and rejected LayerGalois. The working tree Main.lean run exited 1 at StatementField.lean.
- Commit scope covers tactic lowering, supporting proofs, tests and traceability.

## 2026-12-20 - Task 157 - Projection context and modules over a field
- Synchronize the local context before selecting a numbered projection. Prioritize Semiring.toAddCommMonoid and Algebra.toModule for local targets in bounded search.
- [PROVED: Lean 4] projectionContextIndex, projectionContextLookup and moduleRankBound. Audit passed for 315 Kernel, 628 Frontend, 345 Metatheory, 1012 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 cfb5c8044b17fcacdbef999a8c3ccc586ed0de654c9c644a17ce2f38a08f9ca5 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including testRoot, fieldDegree and noModule. Diagnostic TLean with Mathlib accepted the field prefix through LayerGalois and rejected LayerConj. The working tree Main.lean run exited 1 at StatementField.lean.
- Commit scope covers frontend lowering, supporting proofs, tests and traceability.

## 2026-12-20 - Task 158 - Ring homomorphisms returned by implicit applications
- Parse ring map arrows, coerce application results before applying further arguments and prioritize algebra modules for applied types. Capture the initial metavariable count in the application routine itself.
- [PROVED: Lean 4] ringArrowShape, coercedApplication and moduleRankAllTargets. Audit passed for 315 Kernel, 628 Frontend, 348 Metatheory, 1012 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 248dc87e88fbedd43cda5b8db7e9f3c51699b96c0542c1a950d658fc7550931e passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including toComplex, wrongRing, realDegree and badReturn. Diagnostic TLean with Mathlib accepted the field prefix through LayerReal. The working tree Main.lean run exited 1 at StatementField.lean.
- Commit scope covers frontend lowering, supporting proofs, tests and traceability.

## 2026-12-20 - Task 159 - Scoped ideal actions and ring of integers notation
- Resolve the scoped ring of integers name during token lookup, parse scalar action at product precedence and restore scoped action instance state after search. Follow SemigroupAction when ranking scalar action projections.
- [PROVED: Lean 4] scopeScanStep, scopeScanProgress, scalarBytes, scopedInstanceRollback and scalarApplication. Audit passed for 315 Kernel, 628 Frontend, 353 Metatheory, 1013 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 c2943a92de07daa197598c4abb3d08538d6108f71d99300a5b500790dd07e711 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including isPrimeIdeal and testAction in open and closed scopes. The isolated build excludes pre-existing units notation edits. The working tree Main.lean run exited 1 at StatementField.lean.
- Commit scope covers frontend lowering, supporting proofs, tests and traceability.

## 2026-12-20 - Task 160 - Consistent semiring projections for stabilizers
- Try direct projections from the commutative ring of integers before unfolded candidates. Prefer the integer algebra and verify every candidate against its goal.
- [PROVED: Lean 4] carrierIndexBound, carrierPriorityPass and carrierCandidateGuard. Audit passed for 315 Kernel, 628 Frontend, 356 Metatheory, 1013 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 d8045eff6d2fa07446582a3b071007fd501da4f33d50b4ebe20cae4fc33b07c1 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including stableAt and its incorrect ascription. Diagnostic TLean with the working frontend and Mathlib accepted the field prefix through LayerInertiaTame and rejected LayerFrob. The working tree Main.lean run exited 1 at StatementField.lean.
- Commit scope covers frontend lowering, supporting proofs, tests and traceability.

## 2026-12-20 - Task 161 - Complete type applications and resolve unit projections
- Insert trailing instance metavariables after explicit type arguments in ordinary applications. Resolve projections before ascribing unit values. Rank scalar actions and match the working tree search budget of 16384 steps.
- [PROVED: Lean 4] trailingInstanceStep, trailingInstanceReplay, unitProjectionCheck and scalarPriorityMembership. Audit passed for 315 Kernel, 628 Frontend, 360 Metatheory, 1014 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 f54a68f08c31b781febd1333806100f2e4796bbbf59043c1c2748aa8170c764d passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including the arithmetic Frobenius, unit projection and dot method tests with invalid counterparts. The Mathlib diagnostic excerpt passed through LayerEFGTwo. The working tree Main.lean run failed in StatementField.lean. A diagnostic run with the imports exhausted the expression arena in LayerFrob.
- Commit scope covers frontend lowering, supporting proofs, tests and traceability.

## 2026-12-20 - Task 162 - Transport natural number residues to smaller moduli
- Parse trailing discard patterns in obtain. Build proofs using Nat.dvd_add and Nat.mod_mod_of_dvd for small literal moduli, with an explicit bound on the divisibility loop.
- [PROVED: Lean 4] remainderAtDivisor, divisorLoopStep, divisorLoopProgress and distinctRemaindersAtDivisor. Audit passed for 315 Kernel, 628 Frontend, 364 Metatheory, 1015 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 1318ee18e5c89d007c1ab82f3c1c368b800785617938010e459686540b06a190 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including remSmall and remDiff and rejection of remWrong and remFail. A diagnostic excerpt of both HostHyp implications passed. Main.lean remains blocked at the expression allocation bound.
- Commit scope covers frontend lowering, supporting proofs, tests and traceability.

## 2026-12-20 - Task 163 - Extend the expression arena across the pool boundary
- Move the first payload after universe levels and grow the tag column and payload columns to 260046848 slots each. The initial larger layout failed the 31-bit heap bound and was discarded.
- [PROVED: Lean 4] heap_level_arrays, levelSlotBounds, heap_expression_arrays, expressionSlotBounds and expandedLevelSlot. Audit passed for 315 Kernel, 628 Frontend, 364 Metatheory, 1015 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 e157ca19d5e3a538102078adafc974d225222e00795e9f571910537bbd54be50 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. A diagnostic Main.lean run with the working frontend passed StatementField.lean and reached sg in FrobeniusOrbits/Statement.lean. Full verification is pending.
- Commit scope covers arena layout, bounds proofs and traceability.

## 2026-12-20 - Task 164 - Resolve identity instances and construct forward equivalences
- Retain the named carrier of the literal one and prioritize checked class projections on product and quotient aliases. Compose the unfold and rewrite steps using Iff.trans and Iff.rfl.
- [PROVED: Lean 4] fixedAliasPolicy, unitSearchFrames, unitCandidateOrder, unitSearchGuard, literalCarrierSelection, annotationReplay, checkedOccurrence, unfoldedIffRewrite. Audit passed for 315 Kernel, 628 Frontend, 372 Metatheory, 1016 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 a41faa62416053eaf89106067c3d2daadccc5a73ec56ce3e83fcfe3d3f17fbb0 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Official project Lean also accepted the positive UnitFactors, testMem and corrected noncomputable degree cases. The working frontend passed a reduced mem_Psi_iff but the full run was stopped after a slowdown on GmRank. Full verification remains pending.
- Commit scope covers identity search, equivalence rewriting, proofs, regression tests and traceability.

## 2026-12-20 - Task 165 - Elaborate field sections, inverses and intermediate field notation
- Replay one parameter group with trailing instances when its leading name occurs in the signature. Save the active token range on scope entry and isolate imports. Use operand levels for postfix terms and lattice operations. Prioritize additive parent projections and narrow early ascription resolution to signed terms.
- [PROVED: Lean 4] sectionFrameLayout, sectionTokenBound, sectionReplay, sectionBinderPrefix, postfixTokens, postfixInversion, adjoinCollection, latticeUniverse, additiveParentPath. Audit passed for 315 Kernel, 628 Frontend, 381 Metatheory, 1020 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 1a1988b8ca68e5e90d358adf68803395485b5741044dd695c282a3553628e6fa passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. A separate full Mathlib fixture passed F1, Kd, E0 and hostE. The diagnostic working frontend passed both GG declarations and mem_Psi_iff. Full Main.lean verification remains pending.
- Commit scope covers section replay, field notation, class ordering, proofs, regression tests and traceability.

## 2026-12-20 - Task 166 - Bound transparent unfolding in application conversion
- Compare application heads and try unfolding the newer transparent definition within traversal and fuel limits. Check universe arity and compare the expanded term recursively. Preserve the fallback on mismatch.
- [PROVED: Lean 4] deltaSpineWhnf, deltaSpineComparison, deltaTraversalBound, deltaHeadSelection. Audit passed for 367 Kernel, 628 Frontend, 396 Metatheory, 1023 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 a89a5b2ec2f5ff68d1c91b5c5c67adcc35f4ebdeb643a72897160ce55b563307 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Both alias orientations passed and exchanged arguments failed. The diagnostic frontend passed a reduced field inclusion. Full Main.lean remains pending.
- Commit scope covers kernel conversion, metatheory, regression tests and traceability.

## 2026-12-20 - Task 167 - Infer membership arguments through inclusions
- Distinguish a following typed binder from a parenthesized argument. Use expected universe levels for order and membership applications. Project a trailing explicit argument when the codomain ends in its bound variable. Try kernel conversion on resolved membership goals before structural unification.
- [PROVED: Lean 4] projectedResultArgument, appliedHeadExact, membershipHead, membershipLevels, orderInclusion, membershipComparison, followingBinder. Audit passed for 367 Kernel, 628 Frontend, 407 Metatheory, 1025 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 d36ac8d44801ab2379025e2764e0cdb9ca427ca8495e966fb83c3454762a43ca passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The working diagnostic build passed both GG declarations, mem_Psi_iff and theta_mem before rejecting a_mem in the unchanged Main import chain.
- Commit scope covers application inference, metatheory, regression tests and traceability.

## 2026-12-20 - Task 168 - Infer set inclusions and prove membership in finite insertions
- Match the expected membership with a set inclusion. Check the types of arguments inferred from the container and element. For simp, construct and check terms from Set.mem_insert, Set.mem_insert_of_mem and Set.mem_singleton.
- [PROVED: Lean 4] subsetCarrier, subsetStep, insertSearchSound, insertSearchFuel. Audit passed for 367 Kernel, 628 Frontend, 415 Metatheory, 1028 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 9169afc33cafcc8f6a1191cce6c45d112613e293fc328100399dd8f5cabcb3fd passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The diagnostic frontend with pending CoeSort support passed 72 declarations through bE before rejecting hostF in the unchanged Main import chain.
- Commit scope covers set inclusion inference, finite membership proofs, metatheory, tests and traceability.

## 2026-12-20 - Task 169 - Resolve sort coercions and dependent structure fields
- Elaborate applied carriers through CoeSort. Infer the level of a grouped type argument from a local value. Reduce the predicate application before checking a dependent field. Defer early membership result inference for a local argument.
- [PROVED: Lean 4] constructorFieldBeta, sortCoercionHead, checkedCarrierElement, typeArgumentScope, localArgumentOrder. Audit passed for 367 Kernel, 628 Frontend, 420 Metatheory, 1029 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 229aa2227bd96e3f8a5b678f0d4521e048f9a3123202b198cdacfed205a2a12e passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The reduced diagnostic file passed thE, aE, bE and hostF. Full Main verification remains pending.
- Commit scope covers CoeSort and dependent field elaboration, metatheory, tests and traceability.

## 2026-12-20 - Task 170 - Elaborate algebra equivalences and infer predicates for choice
- Parse algebra equivalences with distinct carrier levels, project subtype values at checked annotations and solve eta-shaped predicate constraints at the outer binder depth.
- [PROVED: Lean 4] instantiateLiftedArgument, etaPredicateApplication, threeArgumentOrder, repeatedThirdArgument, projectedSubtypeValue. Audit passed for 367 Kernel, 628 Frontend, 424 Metatheory, 1031 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 528300b5cb9385edf7e91044fa38cfd9d644666b9485b6f9f2fe7f4324d58fcc passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. A separate diagnostic run on Main passed hPart and stopped in galE.
- Commit scope covers algebra equivalences and predicate inference, metatheory, tests and traceability.

## 2026-12-20 - Task 171 - Infer carrier universes after preceding local arguments
- Infer a leading hidden type level from a local argument whose domain refers to that type. Stop on compound arguments or exhausted binder information.
- [PROVED: Lean 4] carrierPositionCounts, carrierPositionBound, leadingCarrierIndex. Audit passed for 367 Kernel, 628 Frontend, 430 Metatheory, 1032 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 54a2404d723cf7a4a7155320e94b836ee1541aee83cf99e41f85143bb6b61e89 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. A reduced hPart call passed in the diagnostic build. Full Main verification remains pending.
- Commit scope covers universe inference, metatheory, tests and traceability.

## 2026-12-20 - Task 172 - Check set predicates and applications of ring homomorphisms
- Elaborate set predicates, defer premature tuple and carrier hints, coerce carrier types in homomorphisms and follow the underlying function of a ring homomorphism.
- [PROVED: Lean 4] setBuilderApplication, setBuilderMembership, tupleHintDeferred, carrierHintDeferred, ringHomProjectionOrder. Audit passed for 367 Kernel, 628 Frontend, 435 Metatheory, 1033 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 3a9e58fb6f1f28b49e2a48aa770f2857c0b6a00d7f9c89fadc332af0dccb83a3 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. A reduced diagnostic run passed galE and cmType. Full Main verification remains pending.
- Commit scope covers set predicates, carrier hints and ring homomorphisms, metatheory, tests and traceability.

## 2026-12-20 - Task 173 - Infer arguments for returned equivalences and indexed annotations
- Infer the argument type of a returned equivalence and solve implicit indices in applied annotations before coercion.
- [PROVED: Lean 4] projectedEquivalenceApplication, resolvedAnnotationArgument, explicitAnnotationPreserved. Audit passed for 367 Kernel, 650 Frontend, 438 Metatheory, 1033 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 e4b3cc78fc53bbc69dc5e7c7fbb410992a59faf6d81ce42f75884df1ea97c2ed passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The reduced equivalence and HostOrders examples passed. The staged fixture uses Units because postfix notation depends on existing working tree changes. The full diagnostic run still rejected a HostGroup instance.
- Commit scope covers equivalence application and type annotation inference, metatheory, tests and traceability.

## 2026-12-20 - Task 174 - Reuse identical live expressions during substitution and lifting
- Add a direct lookup table for rebuilding immutable expressions in the gap between the instantiation and lift caches. Keep the allocator and all kernel type checks unchanged.
- [PROVED: Lean 4] rebuildSameNode, rebuildSlotBounds, rebuildHitAndMiss. Audit passed for 367 Kernel, 650 Frontend, 441 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 9b693bfd3151cd35ad5f350ddad19359fe8be162087ed8354c95dee61cb81eae passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The same reduced file reached the HostGalSpec failure at expression index 30517163 instead of 49873094. This measures allocation, not elapsed time. Main remains unverified.
- Commit scope covers kernel expression rebuilding, metatheory, evaluator tests and traceability.

## 2026-12-20 - Task 175 - Prioritize group projections and check quantified subtype arguments
- Order instance search on hidden group carriers and integer powers. Apply sort coercions to explicitly typed bare quantifiers and check a projected subtype argument against the function domain.
- [PROVED: Lean 4] signedPowerHead, commutativeCandidateCoverage, quantifiedSubtypeArgument, quantifiedCarrierLift. Audit passed for 367 Kernel, 650 Frontend, 445 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 1aa2419da9b2f9cdea4da78c04f8c22326e14962008aaa4c7d401f6224f6ee9c passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. All 15 declarations in a reduced group fixture passed. Full Main rejected HostGroup after 77 accepted declarations.
- Commit scope covers instance ordering, binder elaboration and subtype application, metatheory, tests and traceability.

## 2026-12-20 - Task 176 - Resolve adjoined fields and bounded membership domains
- Coerce adjoined fields when a sort is required. Resolve the membership element type and walk trailing instances in universal binders.
- [PROVED: Lean 4] adjoinAsSortSelection, resolvedMembershipLift, membershipArgumentSpine. Audit passed for 367 Kernel, 650 Frontend, 448 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 9307c55ecf6d4498496fc5e77507b31dc8de7feaff3909368a301312c9e9f13e passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. A 28-declaration fixture passed through TwoPowerCyclotomicLayerRealSubfieldCharacterization. A separate inline adjoin as a bounded quantifier domain still failed kernel checking. Full Main remains unverified.
- Commit scope covers adjoin and membership elaboration, metatheory, tests and traceability.

## 2026-12-20 - Task 177 - Prioritize multiplication on product and quotient aliases
- Extend the hidden group carrier policy to multiplication for equivalences.
- [PROVED: Lean 4] hiddenMultiplicationPolicy. Audit passed for 367 Kernel, 650 Frontend, 449 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 a02536740034459c62e0e9ab7500e0339d94dcdbf343fbb171074984cf8ed46c passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The reduced HostGroup and HostOrders fixture passed with the full Mathlib import. The full diagnostic run passed HostGroup and HostOrders through HostFixed. Full Main remains unverified.
- Commit scope covers multiplication instance priority, metatheory, tests and traceability.

## 2026-12-20 - Task 178 - Separate lift and substitution results by recursion budget
- Key lifting and substitution by exact fuel and binder position. Check the packed key fits and test generated cache hits and misses with the stateful evaluator.
- [PROVED: Lean 4] substitutionKeyExact, substitutionKeyFits, fuelKeyHitAndMiss. Audit passed for 367 Kernel, 650 Frontend, 452 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 ecdfccd5830a7b220565fc818e427f22ab839364540e2595a33ab43545363577 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The reduced field fixture passed all 32 declarations. Full Main remains unverified.
- Commit scope covers kernel cache keys, metatheory, tests and traceability.

## 2026-12-20 - Task 179 - Check ring homomorphism ascriptions of algebra equivalences
- Replay AlgEquiv.toAlgHom and AlgHom.toRingHom in ascriptions with codomain validation.
- [PROVED: Lean 4] ringHomProjectionSpine, ringHomProjectionLift. Audit passed for 367 Kernel, 650 Frontend, 454 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 9c335b575539d2c8b945f545b0706102579aa0681da0f114cd50e1b36147f20d passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The standalone conversion passed and the mismatched codomain was rejected. Full Main remains unverified.
- Commit scope covers checked algebra equivalence conversion, metatheory, tests and traceability.

## 2026-12-20 - Task 180 - Preserve DecidableEq when indexing checked instances
- Register checked DecidableEq declarations under the unreduced class identifier.
- [PROVED: Lean 4] instanceHeadSelection, instanceHeadPreservesType. Audit passed for 367 Kernel, 650 Frontend, 454 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 4090dd168a9dce992d62d01ab9bbdf4b87a92b2055be6c0872531ac417310ba6 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The first two instance declarations in the reduced Idx fixture passed. An unrelated Bool instance was rejected. Full Main remains unverified.
- Commit scope covers DecidableEq registration, metatheory, tests and traceability.

## 2026-12-20 - Task 181 - Protect dependent projection receivers under field substitution
- Use the remaining binder depth when constructing the receiver of an earlier field.
- [PROVED: Lean 4] pendingFieldReceiver, pendingFieldSpine. Audit passed for 367 Kernel, 650 Frontend, 456 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 f195d3b385af268ccb9db873850580e18b1147cefecdf1cf9d331297888f0b10 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The Tagged fixture checks an item indexed by width and rejects the same item indexed by tag. Full Main remains unverified.
- Commit scope covers dependent projection receivers, metatheory, regressions and traceability, metatheory, tests and traceability.

## 2026-12-20 - Task 182 - Check nested constructor expressions and reject exhausted occurrence scans
- Check constructor types and scan for negative occurrences with 256 steps of recursion depth. Reject exhausted scans.
- [PROVED: Lean 4] nestedOccurrenceGuards, generatedNestedOccurrenceGuards. Audit passed for 367 Kernel, 650 Frontend, 458 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 684b4b82282ffa43c36e6342638e601bcf3c446fb752c2166ce93e701a5072f5 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Typed evaluator probes cover a safe let, exhaustion, nested occurrences and projection identifiers. Full Main remains unverified.
- Commit scope covers constructor checks, metatheory and traceability, metatheory, tests and traceability.

## 2026-12-20 - Task 183 - Resolve local instances in dependent additive map fields
- Parse anonymous letI and additive homomorphisms. Prefer group instances for transported additive structures. Resolve and check each structure field before emitting dependent projections.
- [PROVED: Lean 4] localInstanceFieldReduction, homFieldHead, resolvedFieldGuard, implicitFieldBoundary. Audit passed for 367 Kernel, 650 Frontend, 462 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 5aa0c3dd83cf5c040ae876745b5fbad875d8e081a5d8c0df83e1cfb45ce562a4 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The PairMap structure passes and the surjectivity claim applied to its group dictionary fails. Full Main remains unverified.
- Commit scope covers dependent fields, additive maps, metatheory, tests and traceability, metatheory, tests and traceability.

## 2026-12-20 - Task 184 - Retain quotient carriers during natural power synthesis
- Include the working tree postfix Units lexer and projection changes needed by Fiber. Retain the original quotient base when synthesizing HPow and rank natural power candidates alongside signed powers.
- [PROVED: Lean 4] unitsSuffixBytes, unitsSuffixHead, quotientPowerHead, quotientPowerCarrier, naturalPowerPriority. Audit passed for 367 Kernel, 650 Frontend, 467 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 833f32cb37f1e10f528664e3550709bc59bd306a9604b2e2cbebbcf35d230db0 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The reduced existential over quotient powers passed. HostDecomp still failed at deferred instance resolution. Full Main remains unverified.
- Commit scope covers postfix Units, quotient powers, metatheory, tests and traceability.

## 2026-12-20 - Task 185 - Resolve zero on additive quotient carriers
- Use beta reduction at a zero literal over a quotient. Try the zero projection on additive aliases before unrelated numeric classes.
- [PROVED: Lean 4] zeroExpectedBeta, aliasIdentityNumerals, transportedZeroOrder. Audit passed for 367 Kernel, 650 Frontend, 470 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 3d4e8642efb9bfe2142e43839700e04038a4bf844d4e1c020d99a192b205fe09 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. A reduced seven-field Frame passed and a malformed final equality failed. Full Main remains unverified.
- Commit scope covers zero literals, metatheory, tests and traceability.

## 2026-12-20 - Task 186 - Detect section variables in dotted receiver syntax
- Share section variable detection across declaration and instance parsing. Match exact names or receivers before a dot.
- [PROVED: Lean 4] sectionReceiverPrefix, sectionReceiverByteBound, shadowedSectionBinder. Audit passed for 367 Kernel, 650 Frontend, 473 Metatheory, 1036 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 aeb88a1c35038117dac0b6dc602390b16772b8597f53df81e6f58d9780b77d1b passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The reduced Frame input passed A.ofVal. Full Main remains unverified.
- Commit scope covers section variables, metatheory, tests and traceability.

## 2026-12-20 - Task 187 - Register checked simp facts for exact goals
- Parse the simp attribute on theorems. Support exact matches for closed facts. Reject unknown attributes and invalid proofs.
- [PROVED: Lean 4] simpTableBounds, simpRegistrationRequiresProof, simpExactFact. Audit passed for 367 Kernel, 650 Frontend, 476 Metatheory, 1039 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 27827517230f254f48965034bafc3d4feeaa2df5a0017bb582acb25cd17b6ac9 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. A reduced attributed theorem passed and an invalid fact failed. General simplification and full Main verification remain open.
- Commit scope covers checked simp facts, metatheory, tests and traceability.

## 2026-12-20 - Task 188 - Infer subgroup carriers from membership before leaving binder scope
- Unify a missing subgroup carrier with the membership element type before typeclass synthesis. Keep the existing final instance and kernel checks.
- [PROVED: Lean 4] subgroupMembershipHead, subgroupCarrierAssignment, subgroupMembershipFailure. Audit passed for 367 Kernel, 650 Frontend, 479 Metatheory, 1039 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 29e977a1c7732a3425111737d86fd231f46e7bbfd32d35c4fa5f0984c2f2270c passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The diagnostic input passed HostDecomp through HostSplitK. HostCMType still failed instance synthesis. Full Main remains unverified.
- Commit scope covers subgroup membership, metatheory, tests and traceability.

## 2026-12-20 - Task 189 - Specialize bare rewrite lemmas against equality goals
- Instantiate missing arguments to a rewrite lemma using the goal and recheck the resulting substitution.
- [PROVED: Lean 4] rewriteBinderShiftBound, instantiateRewriteRequiresClosure, rewriteMatchedLeft. Audit passed for 367 Kernel, 650 Frontend, 481 Metatheory, 1039 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 38ab7b6fff9bbaeb60edfa52c4126af1a5d0c97ed9b0c3bc971eda1ae3ffc025 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers specialize bare rewrite lemmas against equality goals, metatheory, tests and traceability.

## 2026-12-20 - Task 190 - Prioritize natural scalar action projections
- Prefer NSMul.toSMul and AddMonoid.toNSMul for natural scalar actions.
- [PROVED: Lean 4] naturalActionPrepass, naturalActionRanking. Audit passed for 367 Kernel, 650 Frontend, 483 Metatheory, 1039 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 6c0cec3626ebdcf55b8de46d03718320b506b422215ff84f6c7cdd774cb83b6c passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers natural scalar action projections, metatheory, tests and traceability.

## 2026-12-20 - Task 191 - Apply named arguments and specialize injectivity proofs
- Parse explicit names in apply and specialize Function.Injective on an equality before checking the premise.
- [PROVED: Lean 4] applyArgumentBoundary, applyInjectionEndpoints, applyInjectionShape. Audit passed for 367 Kernel, 650 Frontend, 486 Metatheory, 1039 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 418442b19b52c163e85c3a8aa069625894dc1ed291b33a03abec5ede4f7d9b9f passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers explicit apply arguments and injectivity, metatheory, tests and traceability.

## 2026-12-20 - Task 192 - Reclaim transient expressions at typed declaration boundaries
- Add bounded declaration retention and release checker scratch space. Derive the self-hosted argument count from the input list. Preserve type inference, instance closure, metavariable checks and definitional equality.
- [PROVED: Lean 4] retainWriteBound, retainRootDenotation, retainKernelJudgment, releaseCheckPrefix, releaseFreshCache. Audit passed for 367 Kernel, 650 Frontend, 491 Metatheory, 1041 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 for N = 3 with the missing-edge mutant violating Closure. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 e2b2ab7c2f743dce150e0e2650b3bc2e4aad0897b10c1a13981871fecf3feea8 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The reduced HostCMType case passed in a diagnostic build with additional frontend changes. Full Main verification remains pending.
- Commit scope covers typed declaration memory management, metatheory, tests and traceability.

## 2026-12-20 - Task 193 - Reduce natural multiplication within the literal range
- Reduce natural products and leave overflowing successor, sum and product terms unreduced.
- [PROVED: Lean 4] checkedNatBinaryExact, checkedNatProductBound, checkedNatSumBound. Audit passed for 368 Kernel, 650 Frontend, 494 Metatheory, 1042 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 696e41d2e0aebd79197173894c42dc3dbf761fc862e40d61dca591a3c761cf5e passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The reduced cardinality proof of four elements passed. Full Main verification remains pending.
- Commit scope covers bounded natural arithmetic, metatheory, tests and traceability.

## 2026-12-20 - Task 194 - Reuse structurally identical live universe levels
- Update the sort inference evaluator environment and the expression slot bound. Cache derived universe nodes in a separate bounded table with live identifier and complete payload checks.
- [PROVED: Lean 4] rebuildLevelPayload, levelRebuildBounds, rebuildLevelHitAndMiss. Audit passed for 368 Kernel, 650 Frontend, 497 Metatheory, 1045 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 db26a59521e295c049b47000c58ac94505bcc98850411606b79c5917e3a714fe passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. In diagnostics the level count after declaration 21 fell from 11298742 to 204512. Full Main verification remains pending.
- Commit scope covers universe level reuse, metatheory, tests and traceability.

## 2026-12-20 - Task 195 - Infer membership for applied Set carriers
- Reapply the imported Set membership constructor to the type spine. Accept only a candidate whose inferred type matches the complete goal.
- [PROVED: Lean 4] structureSpineApplication, membershipInstanceGuard. Audit passed for 368 Kernel, 650 Frontend, 499 Metatheory, 1046 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 a4d31d7edab40097ad0d3bdcaec7cb65b59cf39e9dc17f4f408c066954258882 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers mapsIn and wrongMaps regression coverage, metatheory, tests and traceability.

## 2026-12-20 - Task 196 - Resolve applied multiplicative aliases and tag projections
- Expose the multiplicative carrier of a unary goal by checked delta reduction. Resolve toAdd and toMul through the imported equivalence.
- [PROVED: Lean 4] transportGoalCarrier, tagEquivApplication, transportAliasIndex. Audit passed for 368 Kernel, 650 Frontend, 502 Metatheory, 1048 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 d89ddc670614df8501221925453126d88a92e85174b415734ca330700d094534 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers unwrapAdd and taggedProduct regression coverage, metatheory, tests and traceability.

## 2026-12-20 - Task 197 - Preserve carrier aliases for additive instance search
- Preserve an applied left operand type when resolving addition and prioritize additive parent projections on aliases.
- [PROVED: Lean 4] additiveProjectionRanking, additiveOperandCarrier. Audit passed for 368 Kernel, 650 Frontend, 504 Metatheory, 1048 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 1589d8503a6dec7c989c80a07e7278af3791bd4cd5b65f678f84965730d9f7c8 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers plusAt and plusAtDef regression coverage, metatheory, tests and traceability.

## 2026-12-20 - Task 198 - Stop application parsing at declaration attributes
- Distinguish a new attribute from an explicit application by looking ahead for the opening bracket.
- [PROVED: Lean 4] attributeStopsApplication. Audit passed for 368 Kernel, 650 Frontend, 505 Metatheory, 1048 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 763ee4281227ee6956a9649e4dd12f9a48f83adb5a62b4cdd6f1235a14e14ec7 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers firstId and nextId regression coverage, metatheory, tests and traceability.

## 2026-12-20 - Task 199 - Defer open expected types until arguments are known
- Delay result unification for an unresolved variable codomain. Infer open exact terms against the goal and zonk their arguments.
- [PROVED: Lean 4] deferOpenTarget, exactResolvedGoal. Audit passed for 368 Kernel, 650 Frontend, 507 Metatheory, 1048 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 1d254bd0b385e4f679348188d29b9898ffb94c270d9f8f376b9554b968017d74 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers bijTag regression coverage, metatheory, tests and traceability.

## 2026-12-20 - Task 200 - Infer equality placeholders from the active goal
- Keep the left carrier for a placeholder and resolve the right endpoint against the active equality. Require definitional equality before continuing.
- [PROVED: Lean 4] showEqualityHole, keepLeftCarrier. Audit passed for 368 Kernel, 650 Frontend, 509 Metatheory, 1048 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 6c0c827527942edd75ae953bead1de9c7efcb26a67ea6b64bbc365afb7847383 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers showRight regression coverage, metatheory, tests and traceability.

## 2026-12-20 - Task 201 - Match nested rewrite operands and close completed goals
- Find a candidate beneath applications, check the instantiated rule and use the matched operand when constructing the motive. Attempt early closure only for equality targets when a tactic follows.
- [PROVED: Lean 4] nestedRewriteMotive, rewriteTacticBoundary. Audit passed for 368 Kernel, 650 Frontend, 511 Metatheory, 1049 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 fa0d1f29f8cb5bec51c0514f47b3c6224e322e8adebce24c30b4e8625d600c00 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers nestedCard regression coverage, metatheory, tests and traceability.

## 2026-12-20 - Task 202 - Elaborate multiplicative homomorphism fields and additive map laws
- Check constructor fields against their imported types and use additive homomorphism projections to prove map laws.
- [PROVED: Lean 4] homFieldApplication, homZeroLaw, homAddLaw. Audit passed for 368 Kernel, 650 Frontend, 514 Metatheory, 1053 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 d1f2bd48b33ede23273fe23a76306a09610d25848ff1894d5ddb93cac8117c49 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers identityMap regression coverage, metatheory, tests and traceability.

## 2026-12-20 - Task 203 - Preserve multiplicative tags when elaborating products
- Inspect the unfolded head of an applied left operand type before choosing a multiplication instance. Keep the original alias for Multiplicative.
- [PROVED: Lean 4] taggedProductChoice, taggedProductSpine. Audit passed for 368 Kernel, 650 Frontend, 516 Metatheory, 1053 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 12ff88255e6d22c2571a74b1e0c22ef052a197f8efc88909148ce7c0350c22d3 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Full Main verification remains pending.
- Commit scope covers taggedSum regression coverage, metatheory, tests and traceability.

## 2026-12-20 - Task 204 - Locate the remaining Main import failure
- Rebuilt the workspace binary at 1f9fc15 with the pre-existing local frontend changes. With the project source tree and Lean 4.33.1 dependency libraries on LEAN_PATH, `./build/tlean data/riemann_proof/src/Main.lean` exited 1 after 3h26m35s. The first reported path in build/riemann-main.log is Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/EvalFrameOrd.lean. The proof tree was unchanged. Main remains unverified.
- A separate diagnostic build reported 141 successful typed declaration checks through natCard_GG, including HostDecomp, before rejecting the positivity extension. The workspace binary also accepted the reduced input through natCard_GG and rejected it with evalFrameOrd appended.
- [DIFF-TESTED: Lean 4] Isolated probes against the project's Lean 4.33.1 accepted a PositivityExt identity function in both checkers. Only Lean accepted the probes for an extension body using throwError, Option pattern matching and Qq quotation. Supporting the attribute alone will not elaborate the body.
- Log-only commit. The preceding isolated specification checks, Audit, IronTLA metrics, LLVM verification and regression results are in Task 203. No new specification or model changes.

## 2026-12-20 - Task 205 - Elaborate exhaustive nondependent Option matches
- Use Option.elim with the scrutinee universe, result sort and a scoped binder for the some branch. Require both constructors in order.
- [PROVED: Lean 4] optionMatchElim, optionMatchSpine. Audit passed for 368 Kernel, 650 Frontend, 518 Metatheory, 1054 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 84c2dbfc31745075d08a66f4b5ef86391a9801e62619f187a50e5a4513b0c914 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Lean 4.33.1 and TLean agree on six Option probes. The inner Qq match and full Main verification remain pending.
- Commit scope covers casesMaybe regression coverage, metatheory, tests and traceability.

## 2026-12-21 - Task 206 - Distinguish source and imported string literals by their bytes
- Intern exact prefix and byte pairs for source and imported strings. Validate imported string bounds and terminators. Reject unsupported source escapes. Include the model path in both emitters.
- [PROVED: Lean 4] stringEdgeBounds, stringKeyWidth, stringEdgeInjective, stringEdgeStable, stringEdgeAccept, stringByteBounds. Audit passed for 368 Kernel, 650 Frontend, 524 Metatheory, 1058 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. StringPool 199/443/13 at three slots and four keys. The overwrite mutant violates Stable. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 fe7fb8c4ae7acafffddf0900506fa57de8e5f3a07baa2ed18ee6e204dc40b473 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. A Lean 4.33.1 module defining a string agreed with the matching source literal and rejected a different one. Main remains unverified.
- Commit scope covers literal identity, model provenance, metatheory, tests and traceability.

## 2026-12-21 - Task 207 - Quote closed monomorphic global constants
- Build a Lean.Expr.const term for a resolved monomorphic global with its hierarchical name and an empty level list. Respect local q bindings.
- [PROVED: Lean 4] quoteNameSpine, quoteClosedConstant, quoteNatDenotation. Audit passed for 368 Kernel, 650 Frontend, 527 Metatheory, 1059 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. StringPool 199/443/13 at three slots and four keys. The overwrite mutant violates Stable. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 45c2702e853c89678c11deb19491ba2c370a0a18103cc0f193005df4a372b331 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The probes compare Nat quotation to explicit construction and reject unknown names and incorrect equalities. Main remains unverified.
- Commit scope covers constant quotation, metatheory, tests and traceability.

## 2026-12-21 - Task 208 - Check positivity extension fields and dependent Option matches
- Apply the imported PositivityExt constructor to its checked eval field. Use Option.casesOn to specialize the result type in each branch. Resolve exported Option constructors after local lookup.
- [PROVED: Lean 4] optionDependentMatch, extensionFieldSpine, extensionFieldScopes. Audit passed for 368 Kernel, 650 Frontend, 530 Metatheory, 1060 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. StringPool 199/443/13 at three slots and four keys. The overwrite mutant violates Stable. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 11c41c9b341066db39729afb666248fefd3dbf57d89789acedc849badbff8eda passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Tested dependentChoice and an evaluator with two error branches, with mutated result types rejected. Positivity registration and Qq pattern execution remain unsupported. Main remains unverified.
- Commit scope covers record fields and dependent matching, metatheory, tests and traceability.

## 2026-12-21 - Task 209 - Check typed splices in unary constant quotations
- Check the quoted domain of a local splice against the monomorphic function domain. Construct a Lean.Expr.app only after checking the quoted name and empty level list.
- [PROVED: Lean 4] quotedByteRecovery, quotedHashStep, quotedUnaryApplication. Audit passed for 368 Kernel, 650 Frontend, 533 Metatheory, 1062 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. StringPool 199/443/13 at three slots and four keys. The overwrite mutant violates Stable. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 a3d94e446f53104e8929d716cdcd498dac59a13b5156193ac9621f9cd1d97ddc passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Lean 4.33.1 and TLean accepted Nat.succ with a quoted Nat and rejected a quoted Bool and a raw Expr. The pattern matcher and Main remain pending.
- Commit scope covers unary quotation and splice checking, metatheory, tests and traceability.

## 2026-12-21 - Task 210 - Elaborate single return and Option match actions in do blocks
- Require an expected application and a synthesized Pure instance. Elaborate a terminal return with the expected element type or check both branches of a terminal Option match.
- [PROVED: Lean 4] doReturnPure, doReturnSpine, doMatchAction. Audit passed for 368 Kernel, 650 Frontend, 536 Metatheory, 1063 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. StringPool 199/443/13 at three slots and four keys. The overwrite mutant violates Stable. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 3dadb2b156a94b7b2b4330f9daa86b85e39a5ffbb7c226f86b0083f594ca81fc passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. Tested return in MetaM and Option, reduction to some and rejection of none. Multiple actions, the quoted pattern matcher and Main remain pending.
- Commit scope covers single-action do notation, metatheory, tests and traceability.

## 2026-12-21 - Task 211 - Isolate the Stage 2 run fixture in a unique directory
- Use a fresh temporary directory per Stage 2 run test. Keep the exact result check and cleanup.
- [PROVED: Lean 4] Unchanged metatheory. Audit passed for 368 Kernel, 650 Frontend, 536 Metatheory, 1063 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. StringPool 199/443/13 at three slots and four keys. The overwrite mutant violates Stable. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 3dadb2b156a94b7b2b4330f9daa86b85e39a5ffbb7c226f86b0083f594ca81fc passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The Stage 2 run fixture printed 42. Main remains unverified.
- Commit scope covers test isolation and regression notes.

## 2026-12-21 - Task 212 - Defer unresolved instance arguments after result unification
- Use the existing ready-only resolver on the current application after unifying the expected result. Leave undetermined instance goals for the strict pass and restrict synthesis to the original binder context.
- [PROVED: Lean 4] readyCallRange, readyCallContext. Audit passed for 368 Kernel, 650 Frontend, 538 Metatheory, 1063 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 with finite repository bounds and mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17. DeclRetention 704/768/11 at N = 3. StringPool 199/443/13 at three slots and four keys. The overwrite mutant violates Stable. Separately checked OleanLoaderSafety 1028/35208/15 at 6 pointers, import depth 2, 4 expression nodes with the six shared invariants for its mutant.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 529634f6b4dc563f020d5b4cc683eece67571147c044f264cb37513c6a1e4cba passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated staged make verify passed through Stage 3 including import checks and adversarial kernel tests. The return value of keep agreed with Lean on positive and negative reflexivity tests. Main remains unverified.
- Commit scope covers instance resolution, metatheory, tests and traceability.

## 2026-12-21 - Task 213 - Verify the integrated build and isolate two positivity failures
- The working tree includes local frontend changes beyond commit 7045b53. The integrated specs and tests matched the working tree. The installed binary matched the tested binary, SHA-256 47e64392971c8a8b2d301e2ce106e158bf24761c21b12ea4be77c8168cfef8c5.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built the specifications including readyCallRange and readyCallContext. Audit passed for 368 Kernel, 650 Frontend, 538 Metatheory, 1069 pure Codegen and 77 boundary declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref.
- [VERIFIED-IR: LLVM 23] Integrated deterministic MLIR SHA-256 a5d7aef1ba5bba168adde6570fb49a9e68295bd0764f4060fd115014e901d825 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Integrated make verify passed through Stage 3 including StatementFL. Lean 4.33.1 accepted three independent examples in build/riemann-repro. TLean accepted an unregistered PositivityExt with both Option branches throwing. It rejected registration with the positivity attribute and separately rejected an unregistered quoted Nat.succ match with assertInstancesCommute and a positive return.
- Running ./build/tlean data/riemann_proof/src/Main.lean with the project import path exited 1 after 3h22m16s. The first failing module in build/riemann-main.log was EvalFrameOrd.lean. Main is unverified. The committed-only build tested before the resolver change stopped earlier at StatementGroup.lean.
- Commit scope covers the verification record. No proof files changed.

## 2026-12-21 - Task 214 - Register checked unary positivity extensions
- Publish the checked declaration CID under its explicit pattern head. Refuse invalid records and full tables.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built posRegistryLookup, posRegistryDistinct, posRegistryPublish, posRegistryBounds. Namespace-wide audit passed: 368 Kernel (0 axioms), 650 Frontend (0 axioms), 542 Metatheory, 1070 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 d94c10b8701bad7caa0466254aeb9e63aa2227f64ce9773268c745921c0fc1ad and integrated cfbca6a3d0b78c5b4b1ceb2e62788584aef2d07e6c3abd5949c616dcb3c2b014 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. Five registration cases agreed with Lean 4.33.1. This implements storage and lookup for unary wildcard patterns. General tactic dispatch remains outside this change.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-21 - Task 215 - Elaborate unary quoted Nat positivity matches
- Check quoted function and proof domains before erasure. Lower the match, instance comparisons, success and failure branches.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built quoteMatchDepth, quoteAppLowering, quoteLambdaLowering, unaryQuotedPositive The first Stage 2 comparison lost nested applications and operands. Give the evaluator explicit arguments, direct recursive calls and distinct local names. Require exact Stage 3 parity.. Namespace-wide audit passed: 368 Kernel (0 axioms), 650 Frontend (0 axioms), 548 Metatheory, 1097 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 9f75007c4be9b9856bfe75c703e034e40a38db1933f59691038557da83b3451b and integrated 49465987f22991e0398ef64f7b456ce733162d979938d396a9614172b52e98e7 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. Six isolated tests agreed with Lean 4.33.1. The integrated binary accepted a reduced example through evalFrameOrd. This handles one quoted pattern and does not implement arbitrary Qq matches.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-21 - Task 216 - Resolve inherited fields of monomorphic structures
- Prepend the parent field. Resolve inherited fields through the local binder or the first checked projection. Index the parent after projection checks.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built parentRegistryBounds, parentBinderIndex, inheritedFieldInstantiation, inheritedFieldProjection. Namespace-wide audit passed: 368 Kernel (0 axioms), 650 Frontend (0 axioms), 552 Metatheory, 1107 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 1fc78851d6d6ee0dfa9e51d7c9ba22e7d19323e58ea2e8552a331eb1fab5c777 and integrated adc8f54dc0de0d74e620de4b5396307fd981d7d7738f29094a427767487283a0 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. The single-parent fixture and three negatives agreed with Lean. A reduced Ranks example reached sigW. Parameterized parents and multiple inheritance remain unsupported here.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-21 - Task 217 - Check symbolic addition by one and finite index bounds
- Reduce an open natural addition by one to successor. Construct explicit arithmetic proofs of direct, shifted and final index bounds.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built symbolicAddOneGuard, symbolicAddOneSound, finWeakenBound, finOffsetBound, positiveLastBound. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 557 Metatheory, 1109 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 acd47e3809cd66ba49f015e0eb466710ee4bc0ebc696db3da61f09e2643f4030 and integrated 37e5de0f1271f8bf516b4304c5b91ae2a0d8c3c015e111086f8097ba71c0d4e6 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. The four index tests agreed with Lean 4.33.1. A reduced HCParam example passed through gap_eb. The arithmetic tactic covers these bound forms only.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-21 - Task 218 - Elaborate integer casts in rational sums and nonnegativity of natural casts
- Check the expected rational type before coercing the initial integer operand. Use the actual cast argument and expected proposition to elaborate Nat.cast_nonneg.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built castBeforeSum, castBeforeEquality, castNonnegApplication. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 560 Metatheory, 1110 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 53518363234edb4fd06c8a92677f3bc41e38e143f09b5b726b2a23a718b6f858 and integrated 8cd386c8ce9e38be794ad391d3dbfbb756c69046833cded1984cd465846053d8 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. The reduced example passed through FactHCMono. Its final theorem still required further tactics. The positivity step targets Nat.cast_nonneg.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-21 - Task 219 - Restore local binders for refine goals and infer anonymous have types
- Snapshot local names and types on explicit holes. Require matching outer scopes, restore missing binders and pop them after the subgoal.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built holeSnapshotBounds, holeRestore, holeLeave, holeLocalIndex, anonymousHaveBeta. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 565 Metatheory, 1113 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 8373f61dc23b6849b98ce0a5a2c11dbf1cca9ced2a25d11dc01277f64415aeee and integrated a0ab6d36b36eb5ba7d5e7933ce75f14c0f1515ec6e0efabca976298fac302716 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. Tested sibling lambda holes and the scoped this binding. General tactic support remains incomplete.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-21 - Task 220 - Build inequality proofs for negation and positive difference bounds
- Apply order lemmas to reverse an inequality of negations. Use local bounds and recursively build positivity proofs for small numerals, sums and quotients.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built orderReverseCertificate, orderPositiveCertificate. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 567 Metatheory, 1117 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 655704e54fab61d894b1dfeac391ab72553a3624a2c7b3adb1b1ca7817be148f and integrated a6d741538d6165e3d448cc28e7037be25377354a599c1dc723582f705393a625 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. A reduced example including both linarith branches passed. The proof search covers these order arguments only. The integrated binary also accepted the longer example through evalFrameOrd and the full body of Params.lean with reduced imports. Its SHA-256 is c4e8538e1da45850bcbe2509f20d67002b646c7b3a9742ef22f0da56a4633ec3.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-21 - Task 221 - Elaborate local instance proofs and extended natural notation
- Resolve the extended natural identifier to ENat. Parse named or anonymous have and haveI with inferred or declared types. Resolve continuation instances before popping the local context and check the full lambda application.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built localInstanceApplication, extendedNatIdentifier. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 569 Metatheory, 1117 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 71276d28c65ee92ff3eb9b7d41db6cd6b179da7e42651a7811852c37cde493e7 and integrated 95786e7a42f69f80abe4ead9ede81d200d55683e6f1f64da75c680edaa75b869 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. The task 215 integrated binary ran Main.lean for 6h47m17s and exited 1 at Params.lean. The task 220 integrated binary ran for 6h00m05s and exited 1 at CentralOrderTwo/TwoAdic.lean after passing EvalFrameOrd.lean and Params.lean. The updated frontend accepted vEq and vNat in a reduced-import probe.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-21 - Task 222 - Preserve integer operands and resolve reverse disequality on natural bounds
- Keep Nat and Int terms when both normalized carrier constants coincide. Resolve the reverse disequality field on Nat.lt through Nat.ne_of_gt when an ordinary field is unavailable.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built strictNatReverseNe, sameNumericCarrier. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 571 Metatheory, 1117 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 da13840204e59a980b08b6b3f91b0eaef3786f34e2e3251c2265af831e7cc894 and integrated 299c7a583f52fa7a91fb4767bbf774731799e5537b48369de8bbe7c9593865af passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. A combined reduced-import probe passed vEq, vNat and pow_sub_one_ne. The rewrite matcher is unchanged.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-21 - Task 223 - Check natural induction branches with the imported Nat recursor
- For induction on the newest natural variable, hide its name, check the zero branch, introduce the predecessor and induction hypothesis, then restore the context. Build a Nat.rec application at the proposition universe.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built natInductionCertificate, natInductionMotive, natInductionStepBinding. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 574 Metatheory, 1118 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 dcdc764e21a6bc6dea42d8ba93e4e08a4a52c9207b0c9a19192e5b38b9b6f016 and integrated 67169df4c893aca127d4195bc281bdb1e45d217a71768be2e5adf4459c6719e4 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. The explicit recursor and induction syntax passed. Four malformed variants were rejected by official Lean and TLean. The tactic handles the zero then succ branch order with two names in the step.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-21 - Task 224 - Parse predicate applications and relations under negation
- Parse the operand of negation through relation precedence. Keep the following conjunction, disjunction or equivalence outside that operand.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built negationStopsBeforeLogic, negatedPredicateApplication. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 576 Metatheory, 1118 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 207829b74a09d134c89bf5739cc9f455163f838e8c0e8a48048a8eb7b7d141f6 and integrated 3b0184518077bb98c3520f8619bd558f04210e9047fdf96d6b87c6558d6d5240 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated and integrated make verify passed through Stage 3. The reduced negated Even proof using Odd.pow passed. This does not establish the full parity induction.
- Commit scope covers the listed specifications, tests and verification records. Existing local frontend edits are excluded. Main.lean remains unverified. No proof files changed.

## 2026-12-22 - Task 225 - Verify Formalism/StatementCM and scale self-host evaluator arenas
- `SurfaceLower.lean`: lex `∉` (token 91) and `ˣ` (token 92), add unconditional `insert` -> `Insert.insert` scoped lookup fallback, and allocate failed-instance memoization cache (`S_INST_FAIL_GEN`, `OFF_S_IFAIL_{HASH,GEN,DEPTH}`).
- `SurfaceParseLower.lean`: add postfix `ˣ` (`Units`), infix `∉` and `Nat`-literal `lhs` reparsing for `∈`/`∉`, 2nd-arg dot projection (`Finset.image`, `Finset.filter`), layout `let` without `;`, 2-arg `DecidablePred` matching with `Classical.propDecidable` fallback, expected-type propagation into `∑`/`∫` and `dite`, `lowerSurfUnifyClassHead` restricted to instance-implicit class parameters, `lowerSurfExprHash` with ground failed-instance memoization (depth 10, budget 16384), `def_skip` WHNF retry refinement, and `lowerSurfInstReadyOutParam` for `outParam` classes in ready-only instance resolution.
- `SelfHostParseLower.lean` & `SelfHostEvalLower.lean`: double self-host evaluator arenas (`EBUF_WORDS = 134217728`, `E_AST_CAP = 4000000`, `E_VAL_CAP = 16000000`, `E_ENV_CAP = 16000000`) and `SH_SBUF_BYTES = 268435456`.
- `CodegenSoundness.lean`: prove `selfHostEvalArenaBounds`, `heap_ifail_cache_within_cap`, and `outParamReadyDeferral`.
- `tests/run_diff_tests.sh`: add unmodified `data/riemann_proof/src/Formalism/StatementCM.lean` and reduced unit snippet (`cmDualTest`, `cmMemTest`, `cmFilterTest`, `cmLetTest`) to Gate 7b.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all specs cleanly. `Audit.lean` namespace-wide audit passed: `369 Kernel (0 axioms)`, `650 Frontend (0 axioms)`, `579 Metatheory`, `1125 Codegen lowering (0 axioms)`, `77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.11 at repository configuration bounds with mutants (distinct/total/depth): KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 (all mutants caught).
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 `aae264439fb7e962b430cabc593ce7b12d14009dfda1c1d38f0479584ad4a00a` passed `mlir-opt --verify-diagnostics`, lowering, `opt -passes=verify`, and `clang -Werror`.
- [DIFF-TESTED: Lean 4] Full `make verify` (Gates 0 through 8) passed, including all top-level `data/riemann_proof/src/Formalism/*.lean` files unmodified (`Statement.lean`, `StatementOC.lean`, `StatementU.lean`, `ZetaNonvanishingGeneralWeights.lean`, `ZetaNonvanishingChebyshevWeights.lean`, `StatementFL.lean`, `ZetaRealNonvanish.lean`, `DefsOC.lean`, `StatementCM.lean`) and Stage 1 == Stage 2 == Stage 3 self-host bit-for-bit parity. `Main.lean` remains unverified (next target).
- Commit scope covers the listed specifications, tests, and `PROGRESS.md` (excluding `.gitignore` and `data/`).

## 2026-12-22 - Task 226 - Support Iff rewriting, negated/Prop simp rules, and TwoAdic geom_odd
- `SurfaceParseLower.lean`:
  - `lowerSurfRewriteTarget`: add backtracking `S_NMVAR` / `OFF_S_MVAR_SAVE` unification check when `closed == 0` so open patterns only match subterms that actually unify.
  - `lowerSurfTacRwLoop`: generalize specialization and matching to `Iff` (`↔`) lemmas and non-`Eq` goals, lower `Iff`, `Not P`, and `P : Prop` simp rules to `Eq` via `propext` / `Iff.intro`, search `goal` via `tlean_surf_rewrite_target` on non-`Eq` goals, and restore `S_NMVAR` when `requiresMatch` fails.
  - `lowerSurfTacTrivial`: close reflexive `Iff` (`Iff.rfl`), `(P ↔ False) ↔ ¬ P`, `(P ↔ True) ↔ P`, and `¬ False`.
  - `lowerSurfSimpZero`: add bare `simp` fallback for `Finset.sum_range_zero`, `Nat.not_odd_zero`, and `Int.not_odd_zero` (with `S_NMVAR` restoration on Phase A miss and guarded `OFF_S_SYM_CID` indices), wired into `lowerSurfTacRw`.
  - `lowerSurfCheckDecl`, `lowerSurfParseAtom` (`is_by`), `lowerSurfParseTactic` (`have`): resolve ready instances and zonk declaration types, local binder types, `by`-goals, and `have` types before entering tactic checking.
- `CodegenSoundness.lean`: prove `iffRewriteViaPropext`, `notToEqFalse`, `propToEqTrue`, `iffFalseTautology`, and `iffOfBothFalse`.
- `tests/run_diff_tests.sh`: add positive tests (`iffRwFwd`, `iffRwRev`, `simpHp`, `simpOddZero`, `simpSumZero`, `geom_odd`) and negative rejections (`badOddZero`, `badIffSimp`) to Gate 7b.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all specs cleanly. `Audit.lean` namespace-wide audit passed: `369 Kernel (0 axioms)`, `650 Frontend (0 axioms)`, `584 Metatheory`, `1126 Codegen lowering (0 axioms)`, `77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.11 at repository configuration bounds with mutants (distinct/total/depth): KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 (all mutants caught).
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 `e86d3c44989c4f854ee24e192e7fba87ab02940c3754b70731b21c969ede4e00` passed `mlir-opt --verify-diagnostics`, lowering, `opt -passes=verify`, and `clang -Werror`.
- [DIFF-TESTED: Lean 4] Full `make verify` (Gates 0 through 8) passed, including `geom_odd` from `TwoAdic.lean` and Stage 1 == Stage 2 == Stage 3 self-host bit-for-bit parity. `Main.lean` remains unverified (next target: `sq_split` in `TwoAdic.lean`).
- Commit scope covers the listed specifications, tests, and `PROGRESS.md` (excluding `.gitignore` and `data/`).

## 2026-12-22 - Task 227 - Support show-by, algebraic/linear/ring closers, and TwoAdic sq_split
- `SurfaceParseLower.lean`:
  - `lowerSurfCanStartAtom` & `lowerSurfParseApp`: remove `by` (token 56) from atom starters, keep expected types on numeric/string literals, skip the application loop after bare `by` blocks, and stop `Pi`-typed application loops when the expected type is already satisfied and the next token starts a tactic.
  - `lowerSurfParseAtom` (`r_show`): support `show T by tac` alongside `show T from e`, resolving ready instances and zonking `T` before checking the proof term or tactic block.
  - `lowerSurfTryLemma`: add zero-leak speculative lemma application (`S_NMVAR` and `S_ERR` always saved/restored, kernel `infer_type` + `is_def_eq` verified).
  - `lowerSurfEqAlg` wired into `lowerSurfTacDecision`: kernel-verified equality closers for `one_pow`, `neg_one_sq`, `add_zero`/`zero_add` (both orientations), `add_sub_cancel_right`, difference-of-squares factoring (`sq_sub_sq`, `congrArg`, `mul_comm`, `Eq.trans`), and local-equality linear cancellation (`eq_neg_of_add_eq_zero_left`, `eq_neg_of_add_eq_zero_right`, `eq_of_sub_eq_zero`).
- `CodegenSoundness.lean`: prove `eq_trans_congrArg_sound`, `int_sq_sub_one_factor`, `int_add_eq_zero_left`, `int_sub_eq_zero`, `int_neg_one_sq`, and `int_one_pow_succ`.
- `tests/run_diff_tests.sh`: add positive tests (`showByRfl`, `nnOneSq`, `nnNegOneSq`, `nnZeroAdd`, `linAddNegL`, `linAddNegR`, `linSubEq`, `ringSqSubOne`, `ringSqSubSq`, `ringAddSubCancel`, `sq_split`) and negative rejections (`badNnOneSq`, `badLin`, `badRingSq`, `badShowBy`) to Gate 7b.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all specs cleanly. `Audit.lean` namespace-wide audit passed: `369 Kernel (0 axioms)`, `650 Frontend (0 axioms)`, `591 Metatheory`, `1128 Codegen lowering (0 axioms)`, `77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.11 at repository configuration bounds with mutants (distinct/total/depth): KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 (all mutants caught).
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 `65812767a50233dc53dcb9cc77e5fa8ca2e6149d2357b74cc7ab18363d898533` passed `mlir-opt --verify-diagnostics`, lowering, `opt -passes=verify`, and `clang -Werror`.
- [DIFF-TESTED: Lean 4] Full `make verify` (Gates 0 through 8) passed, including `sq_split` from `TwoAdic.lean` and Stage 1 == Stage 2 == Stage 3 self-host bit-for-bit parity. `Main.lean` remains unverified (next target: remaining lemmas in `TwoAdic.lean`).
- Commit scope covers the listed specifications, tests, and `PROGRESS.md` (excluding `.gitignore` and `data/`).

## 2026-12-22 - Task 228 - Support divides notation, exact_mod_cast, Nat/polymorphic op rewriting, and TwoAdic val_odd
- `SurfaceLower.lean`: lex Unicode divides `∣` (`U+2223`, UTF-8 `226, 136, 163`) as token kind `108`.
- `SurfaceParseLower.lean`:
  - `lowerSurfParseEq`: parse infix `∣` (`k0 == 108`) into `Dvd.dvd` with `Nat`-literal `lhs` reparsing and carrier level extraction.
  - `lowerSurfIsTacStart` & `lowerSurfParseTactic`: support `exact_mod_cast` tactic alongside `exact`.
  - `lowerSurfParseApp`: zonk `bfty` and `efty` before `WHNF`, and zonk `bftyz` / `exp` in `ap_stop_i` so `Int.not_even_iff_odd.mpr hs ⟨0, by norm_num⟩` and `have` followed by tactics elaborate cleanly.
  - `lowerSurfUnifyNatLit`, `lowerSurfHeadsCompat`, `lowerSurfUnifyNatOp`, `lowerSurfUnifyCtx`: match `OfNat.ofNat α (Lit k) _` with `Lit k`, treat `Nat.*` and `(HAdd, Add)`/`(HSub, Sub)`/`(HMul, Mul)`/`(HDiv, Div)` heads as compatible for subterm rewriting, and unify `Nat.*` ops against polymorphic operator applications.
  - `lowerSurfParseAdd`: require `v1 > 0` for `Nat.succ` folding so `n + 0` stays `Nat.add n 0` for `rw [add_zero]` / `Nat.add_zero`.
  - `lowerSurfRewriteTarget`, `lowerSurfTacRwLoop`, `lowerSurfTacRwAtLoop`: invalidate zonk cache on speculative rollback, restrict `rw` auto-closure before another tactic (`has_t == 1`) to `rfl` only (never `find_assumption`), and find defeq redexes via `tlean_surf_rewrite_target` in `rw [...] at h`.
- `CodegenSoundness.lean`: prove `nat_add_zero_defeq`, `nat_ofNat_lit_eq`, `iff_mpr_not_elim`, and `int_dvd_two_sub_one`.
- `tests/run_diff_tests.sh`: add positive tests (`dvdType`, `dvdNeg`, `iffMprHigherOrder`, `rwAddZeroNat`, `rwAddCommNat`, `exactModCastDvd`, `val_odd`) and negative rejections (`badDvd`, `badExactModCast`, `badRwAddZeroNat`) to Gate 7b.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all specs cleanly. `Audit.lean` namespace-wide audit passed: `369 Kernel (0 axioms)`, `650 Frontend (0 axioms)`, `595 Metatheory`, `1130 Codegen lowering (0 axioms)`, `77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.11 at repository configuration bounds with mutants (distinct/total/depth): KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 (all mutants caught).
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 `0d24bc36ee685cf91468a0c137856eecef15334b6aafcb3ce95167dab54874a5` passed `mlir-opt --verify-diagnostics`, lowering, `opt -passes=verify`, and `clang -Werror`.
- [DIFF-TESTED: Lean 4] Full `make verify` (Gates 0 through 8) passed, including `val_odd` from `TwoAdic.lean` and Stage 1 == Stage 2 == Stage 3 self-host bit-for-bit parity. `Main.lean` remains unverified (next target: remaining lemmas in `TwoAdic.lean`).
- Commit scope covers the listed specifications, tests, and `PROGRESS.md` (excluding `.gitignore` and `data/`).

## 2026-12-22 - Task 229 - Transport local rewrites and normalize natural casts
- Elaborate obtain with equality substitution, specialize local rewrites at matching sites and normalize finite ENat sums.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built rewriteAtTransport, obtainSubstitute, normalizeCastEquality and commuteNatPair. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 621 Metatheory, 1137 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 8aaa97e1e89af338af353bad04a0e36e1f1e0a0d5c2e6bbfe6fae722a871c735 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated make verify passed through Stage 3. The first seven declarations of TwoAdic.lean passed with original imports. The full file failed.
- Commit scope covers the listed specifications, tests and verification records. Main.lean remains unverified. No proof files changed.

## 2026-12-22 - Task 230 - Elaborate push_cast on goals and local hypotheses
- Recognize the turnstile and use imported cast equalities and local definitional conversion for push_cast.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built castGoalTransport, castPowerTransport, castLocalConversion and turnstileBytes. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 626 Metatheory, 1140 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 47cf72516292aafeec41c50edde989b77943017fd6565333c943f40d4621dc79 passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated make verify passed through Stage 3. The first eight declarations passed with reduced imports only. An additional Mathlib lint check on the fixture flagged haveI.
- Commit scope covers the listed specifications, tests and verification records. Main.lean remains unverified. No proof files changed.

## 2026-12-22 - Task 231 - Resolve relative opens and elaborate conditional bounds
- Scope relative opens, replay conjunction tactics and derive bounds with checked natural number lemmas.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built openCheckpoint, conjunctionReplay, conditionalRewrite and boundByMonotonicity. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 634 Metatheory, 1145 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 027de4591eee6110f633c0134767e01cead2b2c1c061456a30a9838106daeb5a passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated make verify passed through Stage 3. Adjusted test instance binders to satisfy the Mathlib style linter. Reduced-import tests cover the first nine declarations.
- Commit scope covers the listed specifications, tests and verification records. Main.lean remains unverified. No proof files changed.

## 2026-12-22 - Task 232 - Check conditional case splits and local rewrite closure
- Elaborate split_ifs with a named hypothesis and close rwa at a hypothesis using assumption.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built conditionalSplit and rewriteAtAssumption. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 636 Metatheory, 1146 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 7189f6766e02d7c225f826eeb0f880aadc3c4931a6bc90d4f7e174f997bde8bf passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated make verify passed through Stage 3. Tests cover split_ifs and rwa at a named hypothesis. The reduced twoAdicOrder test still failed.
- Commit scope covers the listed specifications, tests and verification records. Main.lean remains unverified. No proof files changed.

## 2026-12-22 - Task 233 - Prefer modular ring projections for unit literals
- Rank unit and monoid projections early for modular rings. Every candidate still requires instance synthesis.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built projectionPreference. Namespace-wide audit passed: 369 Kernel (0 axioms), 650 Frontend (0 axioms), 637 Metatheory, 1146 Codegen lowering (0 axioms), 77 Codegen stdlib-boundary (allowlist only, 0 unsafe).
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 at repository configuration bounds with mutants, distinct/total/depth. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, DeclRetention 704/768/11 at N = 3, StringPool 199/443/13 at three slots and four keys. The overwrite mutant violated Stable. OleanLoaderSafety separately reached 1028/35208/15 at 6 pointers, import depth 2 and 4 expression nodes. Its mutant violated NoOutOfBoundsDeref. ExtensionRegistry used Capacity = 3 and Heads = 2, reaching 15/61/4. The PublishInvalid mutant violated Checked. HoleContext at Depth = 3 reached 196/280/8. Its leak mutant violated Restored.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 c811e9f571fa89199f20a09890ece1e79b316d5ba7890c29767d80fc5c6dae9f passed verification, lowering and compilation.
- [DIFF-TESTED: Lean 4] Isolated make verify passed through Stage 3. The first order branch passed with reduced imports. The cast identity still failed under the full Mathlib import.
- Commit scope covers the listed specifications, tests and verification records. Main.lean remains unverified. No proof files changed.

## 2026-12-22 - Task 234 - Verify full unmodified TwoAdic.lean and close remaining surface elaboration gaps
- `SurfaceLower.lean`, `SurfaceParseLower.lean`:
  - Support `set ... with h`, `clear_value`, `rcases` / `obtain` with type annotations and existential witness bounds, `positivity` on power/strict terms, `omega` successor/difference/strict-difference arithmetic, `rwa`, `split_ifs`, `push_cast` / zero cast carrier conversions, and projection chains so the entire unmodified `TwoAdic.lean` elaborates and type-checks.
- `CodegenSoundness.lean`: prove `setIntroduction`, `setTransport`, `naturalComparison`, `nestedConstructorComma`, `positiveLiteralPower`, and `literalCarrierConversion`.
- `tests/run_diff_tests.sh` & `tests/imports/`: add 32 positive and negative differential tests covering projection chains, apply/rewrite ordering, strict reduction, `omega` bounds, power chains, `cases`, `obtain`, `set`/`clear_value`, and cast-zero conversions.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all specs cleanly. `Audit.lean` namespace-wide audit passed: `369 Kernel (0 axioms)`, `650 Frontend (0 axioms)`, `657 Metatheory`, `1156 Codegen lowering (0 axioms)`, `77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.11 at repository configuration bounds with mutants (distinct/total/depth): KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 (all mutants caught).
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 `6fd7fc625de5597e95c3975f7add6431dfa42724c23fe13c30906c1dab905b84` passed `mlir-opt --verify-diagnostics`, lowering, `opt -passes=verify`, and `clang -Werror`.
- [DIFF-TESTED: Lean 4] Full `make verify` (Gates 0 through 8) passed, including Stage 1 == Stage 2 == Stage 3 self-host bit-for-bit parity. Unmodified `data/riemann_proof/src/Formalism/TameInertiaTowers/CentralOrderTwo/TwoAdic.lean` passed (`rc=0`). `Main.lean` remains unverified (next target: remaining `CentralOrderTwo` files toward `FinalGroup.lean`).
- Commit scope covers the listed specifications, tests, and `PROGRESS.md` (excluding `.gitignore` and `data/`).

## 2026-12-23 - Task 235 - Kernel Nat primitives, reentrant recursors, and OrderOfThreeUnitsTwoPow L9-40
- `KernelLower.lean`, `SurfaceLower.lean`, `OleanLower.lean`:
  - Add kernel primitive slots `K_NAT_SUB_CID`..`K_NAT_BLE_CID` with `lowerKernelReduceNat`, generalize symbolic `Nat.add x (Lit k)` in `lowerKernelWhnf`, rewrite `lowerKernelReduceRec` to be reentrant via immutable pool lists and `Expr.lit` major-premise support, and defer delta-unfolding binary Nat primitives at 0 args.
  - Register `Nat.sub`/`Nat.div`/`Nat.mod` in `lowerKInitPrelude` and dynamically register `Nat.pow`/`Nat.beq`/`Nat.ble` slots on `.olean` load.
- `SurfaceParseLower.lean`:
  - Canonicalize `CoeFun.coe` backed by `DFunLike.toCoeFun` into `@DFunLike.coe`, unfold `abbrev` class heads (`FunLike` -> `DFunLike`) in `lowerSurfInstReadyOutParam`, run reverse Pass 1 before forward `rp1` in `lowerSurfResolveInstsFrom`, and reject ground typeclass candidates with unsolved metavariables in `lowerSurfSynthBounded`.
  - Add `lowerSurfTacDecide` (`by decide`), power-factoring Step 2b in `lowerSurfEqAlg` (`by ring` on `2 ^ (n + k) = 2^k * 2 ^ n`), `congrArg` `CoeFun` coercion + codomain WHNF, and `lowerSurfTacRwLoop` `explicitClose` checks for `;` and closing tactics (`rfl`, `decide`, `norm_num`, `ring`, `linarith`, `omega`, `simp`).
- `CodegenSoundness.lean`, `CodegenKernelSoundness.lean`, `tests/run_diff_tests.sh`:
  - Prove `natPrimitivePreludeSlots`, `natLitArithSound`, `powAddMulCommTwoPow`, `ofDecideEqSound`, and `natAddLitSuccStep`; update `reduceRecFnEnv`; add positive and negative differential tests for Nat/Fin/ZMod/NeZero and `OrderOfThreeUnitsTwoPow.lean` L9-40 (`r4`, `r8`, `mod_four_reduction_*`, `mod_eight_reduction_*`, `neg_one_ne_one`).
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all specs cleanly. `Audit.lean` namespace-wide audit passed: `369 Kernel (0 axioms)`, `650 Frontend (0 axioms)`, `662 Metatheory`, `1165 Codegen lowering (0 axioms)`, `77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- [MODEL-CHECKED: IronTLA] IronTLA 1.1.1 at repository configuration bounds with mutants (distinct/total/depth): KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/65/12, ElaboratorSafety 5241/19544/17 (all mutants caught).
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 `f9160b7d44d2dd69a93289cfa9b0fcbd3858cf4c200b9a84f4b32838250511ec` passed `mlir-opt --verify-diagnostics`, lowering, `opt -passes=verify`, and `clang -Werror`.
- [DIFF-TESTED: Lean 4] Full `make verify` (Gates 0 through 8) passed, including Stage 1 == Stage 2 == Stage 3 self-host bit-for-bit parity. `OrderOfThreeUnitsTwoPow.lean` L9-40 passed (`rc=0`). `Main.lean` remains unverified (next target: `OrderOfThreeUnitsTwoPow.lean` L42+).
- Commit scope covers the listed specifications, tests, and `PROGRESS.md` (excluding `.gitignore` and `data/`).

## 2026-12-23 - Task 236 - Iff projections, alias loading, Type* universe inference, rw-at beta, and OrderOfThreeUnitsTwoPow L42-103
- `SurfaceLower.lean`, `OleanLower.lean`:
  - Register `SCID_IFF` as a Prop structure (`OFF_C_STRUCT = 1`, `OFF_C_SFIELDS = [Pi eb1 eb1, Pi eb1 eb3_iff]`, `OFF_C_IND_NP = 2`) and load `Lean.aliasExtension` entries in `lowerOleanLoadInstances` via `tlean_surf_reg_sym`.
- `SurfaceParseLower.lean`:
  - Add `Expr.proj` (`tag == 9`) inference in `lowerSurfInferM`, numeric `.1`/`.2` projection in `lowerSurfDotProj`, and `r_uex` postfix-projection guard in `lowerSurfParseAtom`.
  - Add on-demand `tlean_surf_resolve_insts_from` in `lowerSurfUnifyCtx`, `def`/`lemma`/untyped-`have`/`exact` open-mvar instance resolution, and fresh metavariables in `ep_pl` (`lowerSurfParseApp`).
  - Add Prop-head universe extraction in `lowerSurfAppliedLevel` and direct `Sort u` / postfix `.2 h` / `_`-hole `Type u` inference in `lowerSurfSortDefault`.
  - Add RHS fallback in `lowerSurfTacRwLoop`, `c2`-then-`c0` subterm search in `specializeRewrite`, full `Iff` specialization and whole-hyp `Iff` rewriting + outermost beta reduction in `lowerSurfTacRwAtLoop`, `lowerSurfSimpNatExpr`/`lowerSurfSimpNatGoal` (including `Nat.succ` -> `Nat.add_sub_cancel`), and `lowerSurfDvdContra` (including `Nat.succ (2 * m)` in `by omega`).
- `CodegenSoundness.lean`, `tests/run_diff_tests.sh`:
  - Prove `iffStructFieldTypesSound`, `natSimpCancelMulOneSound`, `natSimpPowZeroAddSound`, and `twoNotDvdTwoMulAddOne`; add Init-only and Mathlib-backed positive and negative differential tests covering `OrderOfThreeUnitsTwoPow.lean` L42-103 (`mem_zpowers_nat`, `neg_not_mem_five`, `card_units`, `natCast_one_add_two_pow_mul_eq_one`, `natCast_one_add_two_pow_odd_ne_one`, `unitOfCoprime_pow_eq_one_iff`).
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all specs cleanly. `Audit.lean` namespace-wide audit passed: `369 Kernel (0 axioms)`, `650 Frontend (0 axioms)`, `666 Metatheory`, `1168 Codegen lowering (0 axioms)`, `77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- [MODEL-CHECKED: IronTLA] IronTLA 1.1.1 at repository configuration bounds with mutants (distinct/total/depth): KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/65/12, ElaboratorSafety 5241/19544/17 (all mutants caught).
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 `2b0c340d0db98db98ea42bc4dedfebaba4275c46a2ba67ad907fea9727993544` passed `mlir-opt --verify-diagnostics`, lowering, `opt -passes=verify`, and `clang -Werror`.
- [DIFF-TESTED: Lean 4] Full `make verify` (Gates 0 through 8) passed, including Stage 1 == Stage 2 == Stage 3 self-host bit-for-bit parity. 6 of 7 declarations in `OrderOfThreeUnitsTwoPow.lean` L42-103 passed (`rc=0`); `Main.lean` remains unverified (next target: `neg_not_mem_three` `rcases` `<m, rfl | rfl>` and `OrderOfThreeUnitsTwoPow.lean` L74-160 in Task 237).
- Commit scope covers the listed specifications, tests, and `PROGRESS.md` (excluding `.gitignore` and `data/`).

## 2026-12-25 - Task 237 - Beta-reducing unfold/refine, nested rcases ⟨x, y1 | y2⟩, reverse rfl subst, and Type* rw retry
- `SurfaceParseLower.lean`:
  - Add `lowerSurfBetaReduce` (`tlean_surf_beta_reduce`) and wire it into `lowerSurfTacUnfold` (both goal and `at h` branches) and `lowerSurfTacRefineSubs` (subgoal type).
  - Fix `lowerSurfTacUnfold` to resolve namespace-open symbols via `tlean_surf_lookup_sym_open` with guarded `S_POS` token offset loads.
  - Extend `lowerSurfTacObtain` (`mode == 1`, `is_la`) to elaborate nested `rcases e with ⟨x, y1 | y2⟩` (including `⟨m, rfl | rfl⟩`) via `Exists.elim` + `Or.elim` + `tlean_surf_tac_congr_subst`.
  - Extend `lowerSurfTacCongrSubst` (`op == 6`) to support reverse `rfl` equations (`expr = x`) via direct `Eq.subst` without `Eq.symm`.
  - Add 2-pass `Type*` universe retry (`rwu`) with `tlean_k_infer_type` gating and `S_ERR`/`K_ERR` rollback in `lowerSurfTacRwLoop`, plus on-demand `tlean_surf_resolve_insts_from` fallback when `sboth == 1` in `lowerSurfUnifyCtx`.
- `CodegenSoundness.lean`, `tests/run_diff_tests.sh`:
  - Prove `betaUnfoldDefEqSound`, `existsOrElimRflSound`, `eqSubstReverseRflSound`, and `polyRewriteGoalUniverseSound` (0 axioms); add Init-only positive/negative tests and extend the Mathlib `OrderOfThreeUnitsTwoPow.lean` slice (`Formalism.TwoAdicCyclotomicDecomposition.AdmissibleUnits`) with `mod_eight_reduction_three`, `mod_eight_reduction_neg_one`, `neg_not_mem_three`, and `zpowers_sq`.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all specs cleanly. `Audit.lean` namespace-wide audit passed: `369 Kernel (0 axioms)`, `650 Frontend (0 axioms)`, `670 Metatheory`, `1169 Codegen lowering (0 axioms)`, `77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- [MODEL-CHECKED: IronTLA] IronTLA 1.4.0 at repository configuration bounds with mutants (distinct/total/depth): KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety, NativeKernelSafety, SelfHostSafety, ElaboratorSafety (all anti-vacuity checks and mutants passed).
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 `3ed8aed9f97348d09dcac25abfa383793dcd2f73da28e8d20a5ee50ecd954e93` passed `mlir-opt --verify-diagnostics`, lowering, `opt -passes=verify`, and `clang -Werror`.
- [DIFF-TESTED: Lean 4] Full `make verify` (Gates 0 through 8) passed, including Stage 1 == Stage 2 == Stage 3 self-host bit-for-bit parity. `neg_not_mem_three`, `zpowers_sq`, and namespaced `unfold` in `OrderOfThreeUnitsTwoPow.lean` passed (`rc=0`). `Main.lean` remains unverified (next target: `exists_one_add_two_pow_odd_pow_two_pow_eq`, `orderOf_five_units_two_pow`, `orderOf_three_units_two_pow`, and L140-245).
- Commit scope covers the listed specifications, tests, and `PROGRESS.md` (excluding `.gitignore` and `data/`).

## 2026-12-26 - Task 238 - Nat/Bool cases, dependent reversion, Int-LHS reparse, rewrite shape guards, and OrderOfThreeUnitsTwoPow L104-155
- `SurfaceParseLower.lean`:
  - Add `lowerSurfCasesBoolBranch`, `lowerSurfCasesBool`, and `lowerSurfTacCases` supporting `Nat` `cases n with | zero => ... | succ k => ...` (via `Nat.rec`), dependent `Bool.rec` with visible-only `Prop`-hypothesis reversion, bare `cases c` bullets, and `cases b <;> cases b'` combinator.
  - Extend `lowerSurfParseTactic` branch 5 (`apply`) bare-rule detection to `;` and following tactics, and add `apply` to `explicitClose` in `lowerSurfTacRwLoop` `rflClose`.
  - Propagate `if c then t else e` then-branch type into else-branch parsing; extend `lowerSurfArithmeticStep` with `Int`-LHS reparse, discarded-LHS mvar synthesis clearing (`clmv`), and `Int * NatLit` RHS reparse.
  - Restrict `lowerSurfRewriteShape` constant-head mismatch rejection to Mul, Pow, `Bool.rec`, and `OfNat.ofNat` (with `Expr.lit` tag-7 equality checks), and add `closed == 0` fallback (`rstFb`) in `specializeRewrite` plus `lowerSurfTacDecide` mvar-counter save/restore.
- `CodegenSoundness.lean`, `tests/run_diff_tests.sh`:
  - Prove `natCasesRecSound`, `boolCasesDepRevertSound`, `boolCasesCombinatorSound`, and `bareApplyInstSound` (0 axioms); add Init-only positive/negative tests and extend the Mathlib `OrderOfThreeUnitsTwoPow.lean` slice (`Formalism.TwoAdicCyclotomicDecomposition.AdmissibleUnits`) with `orderOf_five_units_two_pow`, `orderOf_three_units_two_pow`, and `sign_eq`.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all specs cleanly. `Audit.lean` namespace-wide audit passed: `369 Kernel (0 axioms)`, `650 Frontend (0 axioms)`, `674 Metatheory`, `1171 Codegen lowering (0 axioms)`, `77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- [MODEL-CHECKED: IronTLA] IronTLA 1.4.2 at repository configuration bounds with mutants (distinct/total): KernelEnvLifecycle 4864/30017, ParallelTypeChecker 33/74, InductiveKernelSafety 60/131, ExprArenaSafety 22522/41847, DeclRetention 704/768, StringPool 199/443, ExtensionRegistry 15/61, HoleContext 196/280, ExportCheckerSafety 668/1834, NativeKernelSafety 14580/59293, SelfHostSafety 34/65, ElaboratorSafety 5241/19544 (all anti-vacuity checks and mutants passed).
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 `e55e25b62d807dd69e64439356152ca5e61d9d5ef6d7673bb8593d639133ac0a` passed `mlir-opt --verify-diagnostics`, lowering, `opt -passes=verify`, and `clang -Werror`.
- [DIFF-TESTED: Lean 4] Full `make verify` (Gates 0 through 8) passed, including Stage 1 == Stage 2 == Stage 3 self-host bit-for-bit parity. `orderOf_five_units_two_pow`, `orderOf_three_units_two_pow`, and `sign_eq` passed (`rc=0`, with `hex`/`h4` parameters). `Main.lean` remains unverified (next target: Task 239 `Nat` ring/power normalizer for `exists_one_add_two_pow_odd_pow_two_pow_eq` and `4 ∣ 2 ^ (n + 3)`).
- Commit scope covers the listed specifications, tests, and `PROGRESS.md` (excluding `.gitignore` and `data/`).

## 2026-12-26 - Task 239 - Kernel-verified Nat commutative semiring + power-splitting ring normalizer and OrderOfThreeUnitsTwoPow L1-155 verbatim
- `SurfaceParseLower.lean`:
  - Add `S_RING_NATOMS` (`77700046`), `S_RING_RES_E` (`77700047`), `OFF_S_RING_ATOMS` (`77772000`), `OFF_S_RING_LIDS` (`77772100`), and 11 `MLIRFunc`s (`lowerSurfNRingEqOp`, `lowerSurfNRingAtomId`, `lowerSurfNRingCmpMon`, `lowerSurfNRingMulMon`, `lowerSurfNRingMulTerm`, `lowerSurfNRingAddTerm`, `lowerSurfNRingAddPoly`, `lowerSurfNRingMulTermPoly`, `lowerSurfNRingMulPoly`, `lowerSurfNRingNorm`, `lowerSurfNRingEq`) implementing a kernel-verified `Nat` commutative semiring + power-splitting polynomial normalizer (`tlean_surf_nat_ring_eq`), wired as Step 2c in `lowerSurfEqAlg`.
  - Normalize `Nat` literals, `Nat.succ`, `Nat.add`, `Nat.mul`, and `Nat.pow` (`k <= 8` expansion, `a ^ (m + n) = a ^ m * a ^ n`, `a ^ (m + 1) = a ^ m * a`, `OfNat.ofNat` literal canonicalization) into sorted sum-of-products normal forms with full `Eq.refl`/`Eq.symm`/`Eq.trans`/`congrArg`/`congr` kernel proof terms verified by `tlean_k_infer_type` and `tlean_k_is_def_eq`.
- `CodegenSoundness.lean`, `tests/run_diff_tests.sh`:
  - Prove `natRingMulTermSound`, `natRingAddLikeTermSound`, `natRingPowSplitSound`, and `natRingNormalizeEqSound` constructively (0 axioms).
  - Add Init-only positive (`tRingPow4Shift`, `tRingPow2Shift`, `tRingPowBinom`, `tRingOddPowStep`) and negative (`badRingPowShift`, `badRingBinom`) `Nat` `ring` tests, and upgrade the Mathlib `Formalism.TwoAdicCyclotomicDecomposition.AdmissibleUnits` block (`OrderOfThreeUnitsTwoPow.lean` L1-155) to verify `exists_one_add_two_pow_odd_pow_two_pow_eq`, `orderOf_five_units_two_pow`, `orderOf_three_units_two_pow`, and `sign_eq` 100% verbatim without temporary `hex`/`h4` parameters.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all specs cleanly. `Audit.lean` namespace-wide audit passed: `369 Kernel (0 axioms)`, `650 Frontend (0 axioms)`, `678 Metatheory`, `1186 Codegen lowering (0 axioms)`, `77 Codegen stdlib-boundary (allowlist only, 0 unsafe)`.
- [MODEL-CHECKED: IronTLA] IronTLA 1.4.2 at repository configuration bounds with mutants (distinct/total): KernelEnvLifecycle 4864/30017, ParallelTypeChecker 33/74, InductiveKernelSafety 60/131, ExprArenaSafety 22522/41847, DeclRetention 704/768, StringPool 199/443, ExtensionRegistry 15/61, HoleContext 196/280, ExportCheckerSafety 668/1834, NativeKernelSafety 14580/59293, SelfHostSafety 34/65, ElaboratorSafety 5241/19544 (all anti-vacuity checks and mutants passed).
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 `400d8a4908ac687c1b65292b0412083496a2ae270e81157243f7c3e09cde838c` passed `mlir-opt --verify-diagnostics`, lowering, `opt -passes=verify`, and `clang -Werror`.
- [DIFF-TESTED: Lean 4] Full `make verify` (Gates 0 through 8) passed, including Stage 1 == Stage 2 == Stage 3 self-host bit-for-bit parity. `exists_one_add_two_pow_odd_pow_two_pow_eq`, `orderOf_five_units_two_pow`, `orderOf_three_units_two_pow`, and `sign_eq` passed 100% verbatim (`rc=0`). `Main.lean` remains unverified (next target: Task 240 `OrderOfThreeUnitsTwoPow.lean` L157-245: `inj`, `orderOf_mk_eq`, `card_quot`, `unitsTwoPow`, `quotCyclic`).
- Commit scope covers the listed specifications, tests, and `PROGRESS.md` (excluding `.gitignore` and `data/`).

## 2026-12-26 - Elaborate quotient order and cyclicity arguments
- Infer shared universe parameters from named arguments, carrier arguments and expected results. Use the selected direction of an equivalence for local rewrites. Handle a following negative premise, compare Ne against a negated equality and visit only the remaining holes in a refined term.
- [PROVED: Lean 4] The pinned lake build and namespace audit passed with 373 kernel, 657 frontend, 687 metatheory, 1190 pure codegen and 77 boundary declarations. The kernel, frontend and pure codegen used no axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used each finite specs/tla/*.cfg configuration. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. All 12 suite mutants failed as expected. The separate OleanLoaderSafety check used MaxPtrs 6, MaxImportDepth 2 and MaxExprNodes 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 411c254a02a7501939e20fa79463edb2360044b7c9072237952135a3d275479a. IR verification, compilation and Stage 1, 2 and 3 byte equality passed.
- [DIFF-TESTED: Lean 4] The isolated staged candidate passed make verify through the mutation and bootstrap checks. Gate 7b includes quotient order, disequality and cyclicity examples with altered equalities, missing premises and extra tactics. These are focused tests. Complete Main.lean verification remains open.
- Commit scope covers the frontend, typed lowering, preservation proofs, regression fixtures, traceability and lessons. Concurrent changes to rintro and subst were kept out of the staged candidate.

## 2026-12-26 - Preserve scope and isolate tactic alternatives
- Use constructor fields and the expected equality to infer a function and the arguments of its injectivity proof. Keep assignments and local names separate between first alternatives. Construct positive-power disequalities from a checked bound.
- Record a four-bit bound on loose indices when allocating an expression. Copy the bound with its node through declaration compaction. Lift and substitution reuse the node only when the bound proves that the walk is the identity.
- [PROVED: Lean 4] The pinned lake build and namespace audit passed for the staged tree with 391 kernel, 664 frontend, 700 metatheory, 1204 pure codegen and 77 boundary declarations. The kernel, frontend and pure codegen used no axioms. The integrated candidate also passed with 703 metatheory and 1205 pure codegen declarations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used each finite specs/tla/*.cfg configuration. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 12 suite mutants failed as expected. At N = 3 the additional DeclRetention mutant with DropScope set violated ScopePreserved. The separate OleanLoaderSafety check used MaxPtrs 6, MaxImportDepth 2 and MaxExprNodes 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 a82b20e7d3a142e7f7bce47670d3f0189b69786a5348aa2407ba2107136ed206 for the staged tree and f9c64f86c504a3dfff69c6f2f76ad509fbde34ef21eb21caf1711b196a9f36f7 with concurrent changes. Verification, compilation and all three bootstrap stages passed.
- [DIFF-TESTED: Lean 4] Both candidates passed make verify, including invalid alternatives, scope capture, swapped variables and altered bounds. Full Main.lean checking remains open.
- Commit scope covers the expression specification, frontend, typed lowering, preservation proofs, retention model and mutants, regression tests, traceability and lessons. Concurrent rintro and subst changes remain unstaged.

## 2026-12-26 - Require the whole rewrite sequence to check
- Reduce applications of class arguments. Simplify product fields with projection equations, product extensionality and unit laws. Respect the next case marker after rewriting a power. Check occurrences and the remaining rules after unfolding a definition.
- [PROVED: Lean 4] The pinned lake build and namespace audit passed with 391 kernel, 664 frontend, 712 metatheory, 1210 pure codegen and 77 boundary declarations. The kernel, frontend and pure codegen used no axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used each finite specs/tla/*.cfg configuration. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 12 suite mutants failed as expected. At N = 3 the additional DeclRetention mutant with DropScope set violated ScopePreserved. The separate OleanLoaderSafety check used MaxPtrs 6, MaxImportDepth 2 and MaxExprNodes 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 4d301bead8d91c736cae687c4fbceeebb0fd0978512e614c3805d120d3299e1c. Verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including cast_rewrite, simp_product, simp_zpow, simp_units, unfold_kernel and their rejection cases. The full Main.lean run has no successful result yet.
- Commit scope covers typed lowering, preservation proofs, regression tests, traceability and lessons.

## 2026-12-26 - Keep rewrite matches in scope
- Discard disjoint local class heads before lifting. Test candidate independence by lowering and lifting through each binder. Try the natural power split in either product order. Separate a named case split from a global argument and lift shared lambda domains.
- [PROVED: Lean 4] The pinned lake build and namespace audit passed with 406 kernel, 664 frontend, 719 metatheory, 1211 pure codegen and 77 boundary declarations. The kernel, frontend and pure codegen used no axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used each finite specs/tla/*.cfg configuration. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 12 suite mutants failed as expected. At N = 3 the additional DeclRetention mutant with DropScope set violated ScopePreserved. The separate OleanLoaderSafety check used MaxPtrs 6, MaxImportDepth 2 and MaxExprNodes 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 6c3843a5abf981bff993171e390142a049dd2364134ed2d2a119e5438fd792a1. Verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including binder capture, product ordering, named case splits and shared domains. Main.lean remains under test.
- Commit scope covers expression operations, typed elaboration, preservation proofs, regression tests, traceability and lessons.

## 2026-12-26 - Check repeated rewrite sites and class head reuse
- Re-elaborate a rewrite at the goal after changing a hypothesis. Track the expected subtype for binder domains and method receivers. Index lift and instantiation caches by fuel. Invalidate normalized argument heads when an instance slot is reused. Separate module assembly from the lowering primitives.
- [PROVED: Lean 4] The pinned lake build and namespace audit passed for 406 kernel, 664 frontend, 729 metatheory, 1220 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms. The audit caught the dependencies of Nat.xor. The replacement uses constructive bit recursion with transformXorWord and transformSlotWord for agreement with the machine operation.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used each finite specs/tla/*.cfg configuration. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 13 suite mutants failed as expected. InstanceHeadSafety used TypeCount 2 and MaxHead 2. DropReset violated NoStaleHead. At N = 3 the additional DeclRetention mutant with DropScope set violated ScopePreserved. The separate OleanLoaderSafety check used MaxPtrs 6, MaxImportDepth 2 and MaxExprNodes 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 548e793146fd5a593be541a2fdd4ed2ab2712caaeb7319bb592357b2dde2b76e. The provenance check includes InstanceHeadSafety.tla. Compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including rw_at_not, rw_at_goal, subtype_method, subtype_receiver and unit_span with rejection cases. Main.lean remains unverified.
- Commit scope covers verified lowering, module assembly, bootstrap inputs, the registry model, tests, traceability and lessons.

## 2026-12-26 - Check dependent Nat cases and modular notation
- Elaborate congruence operands after the modulus. Preserve dependent local facts across nested Nat eliminators with explicit motives. Reduce product projections, check contradictions and lift factor bounds through multiplication.
- [PROVED: Lean 4] The pinned lake build checked modEqElaboration, nestedNatComputation, restoreNatCaseFact and factorProductBound. Audit.lean passed for 406 kernel, 666 frontend, 740 metatheory, 1230 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 13 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. With N = 3, DropScope violated ScopePreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 ed91958331841edd96748c9435e0c908b3f00be012c6124752948fc333f1e288. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including modular notation, nested Nat cases, product projections, local contradictions and literal factor bounds with rejection cases. Main.lean remains unverified.
- Commit scope covers surface specifications, verified lowering, metatheory, traceability, regression tests and lessons.

## 2026-12-26 - Keep rewrite assignments separate from instance search
- Account for binder positions and the universe of the element in a membership rewrite. Give a rewrite probe a separate assignment snapshot from class search. Check simplifier applications for unit powers and maps of negation.
- [PROVED: Lean 4] The pinned lake build checked membershipRewriteCarrier, rewriteBinderTail, rewriteProbeIsolation and simpImportTransport. Audit.lean passed for 406 kernel, 666 frontend, 745 metatheory, 1233 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 704/768/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 14 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. With N = 3, DropScope violated ScopePreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 d123b8184951d1c22631f6ee424e27b614e66fb8a4990add126b0eac76293c30. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including rw_mem_factors, rw_quotient_early, simp_unit_pow and simp_map_neg with rejection cases. Main.lean remains unverified.
- Commit scope covers surface lowering, metatheory, RewriteIsolation, deterministic provenance, tests, traceability and lessons.

## 2026-12-26 - Track constant bounds through declaration retention
- Record a packed bound for expression constants and projection names. Preserve the bit through retention and inspect terms without the bound. Try polynomial equality first for known Nat carriers and validate the result.
- [PROVED: Lean 4] The pinned lake build checked constBoundStorage, constBoundStable, constBoundWordUpdate and naturalPolynomialFirst. Audit.lean passed for 422 kernel, 666 frontend, 749 metatheory, 1237 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 14 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 a7ef47dbede6e31765c912a650b30e0000f0b853cf984b1e5cb5b8b5c67c3693. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including pair_implicit and nat_binomial with rejection cases. Main.lean remains unverified.
- Commit scope covers expression specifications, checked lowering, metatheory, DeclRetention, tests, traceability and lessons.

## 2026-12-26 - Use local arguments to specialize iff projections
- Pass a local equality or its symmetry to a projected implication. Constrain a nondependent premise from a later local argument. Build the left or right summand bound and compare it with the original inequality.
- [PROVED: Lean 4] The pinned lake build checked projectedIffForward, projectedIffBackward, subsequentLocalHint and naturalSummandBound. Audit.lean passed for 422 kernel, 666 frontend, 755 metatheory, 1242 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 14 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 4425978630cd1eb9d84d4a419f7fddbb6d5da2dde794367b964c009abe6ceed5. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including iff_mod_dvd, iff_dvd_mod, power_cancel_dvd and sum_lower_bound with rejection cases. Main.lean remains unverified.
- Commit scope covers tactic lowering and metatheory, tests, traceability and lessons.

## 2026-12-26 - Expand local set values in the correct context
- Store transparent local values in their original contexts. Lift across the binding and any later locals when reading it. Reset reused slots and preserve the checks for clear_value.
- [PROVED: Lean 4] The pinned lake build checked bindingPlain, bindingExpansion, bindingSlot and transparentBinding. Audit.lean passed for 422 kernel, 667 frontend, 759 metatheory, 1245 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 15 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 002f9a03ac5959ab3aedcbeac3bd75e5f48d8b69e865e0934efad0749dad9eb6. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including set_closure and set_shadow with rejection cases. Main.lean remains unverified.
- Commit scope covers local binding semantics, checked lowering, BindingAlias, provenance, tests, traceability and lessons.

## 2026-12-26 - Resolve branch assignments before lifting and check restored sums
- Resolve inferred arguments before a case branch crosses a recursor binder. Recognize a chain of successors on a subtraction and verify both endpoints and the lower bound before applying Nat.sub_add_cancel.
- [PROVED: Lean 4] The pinned lake build checked caseBranchAcrossIH, caseAssignmentCapture, successorChainAdd and restoreNumeral. Audit.lean passed for 422 kernel, 667 frontend, 766 metatheory, 1245 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 15 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 2831a224c35ba69da467d6b60a35784f39dc0e9a53384c6297575400e379be47. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including lift_branch, restore_sum and restore_obtain with rejection cases. Main.lean remains unverified.
- Commit scope covers case and arithmetic lowering, proofs, tests, traceability and lessons.

## 2026-12-26 - Check equality transport and tactic argument boundaries
- Use the lookahead position when deciding if a tactic starts. Register the implicit carrier for Eq.refl. Build an oriented Eq.subst application for equality transport and validate the resulting term.
- [PROVED: Lean 4] The pinned lake build checked headHintLookahead, reflElaboration, transportConstructed and transportOrientations. Audit.lean passed for 422 kernel, 670 frontend, 773 metatheory, 1247 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 15 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 3a2ff5662a8866be56c3776fdc05fcf99ce272161733460841f096c646aa359d. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including refl_tactic, refl_implicit, set_shared, transport, transport_reverse and transport_member with rejection cases. Main.lean remains unverified.
- Commit scope covers term syntax and lowering, metatheory, tests, traceability and lessons.

## 2026-12-26 - Retain solved application arguments before elaborating premises
- Match the rule conclusion against the goal, preserve binder modes through explicit arguments and trim only the unresolved suffix. Check the remaining premises in the ordinary tactic elaborator.
- [PROVED: Lean 4] The pinned lake build checked solvedPrefixKeepsClosed and solvedPrefixRebuild. Audit.lean passed for 422 kernel, 671 frontend, 775 metatheory, 1247 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 15 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 f284bd181435ad9be19e588f0b0e7cc652008ef969905e644de248e1c362ec14. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including apply_prefix, apply_prefix_nat and apply_card with rejection cases. Main.lean remains unverified.
- Commit scope covers surface specification and lowering, proofs, tests, traceability and lessons.

## 2026-12-26 - Transport local natural number bounds through commutativity
- Carry both endpoints of a local bound through a checked commutation and transitivity proof. Support addition and multiplication on either side of the inequality.
- [PROVED: Lean 4] The pinned lake build checked commuteNatBound and commuteNatOperations. Audit.lean passed for 422 kernel, 671 frontend, 777 metatheory, 1248 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 15 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 3a83e4f120c3293612b4f8dc71c8db97626ddc0b2923f59e24a5ca22ade9e3cd. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including commute_bound_mul, commute_bound_add and commute_bound_right with rejection cases. Main.lean remains unverified.
- Commit scope covers natural number proof rules, tactic lowering, regression cases, traceability and lessons.

## 2026-12-26 - Check family extensionality with the inferred pointwise premise
- Specialize a family extensionality theorem to the members in the goal. Elaborate the remaining proof under the inferred binder and check the complete application.
- [PROVED: Lean 4] The pinned lake build checked pointwiseExtSuffix, pointwiseExtSpine, pointwiseExtBound and pointwiseExtSound. Audit.lean passed for 422 kernel, 672 frontend, 781 metatheory, 1249 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 15 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 3d0f1309057aaadf2772bc152e0085204da783dc2414c865db1d5229c9e66994. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including ext_group and ext_monoid with rejection cases. Main.lean remains unverified.
- Commit scope covers extensionality rules, lowering, regression tests, traceability and lessons.

## 2026-12-26 - Elaborate a trailing lambda under its argument type
- Let applications consume a trailing fun expression. Pass the parameter type through both argument paths, including proof holes under local binders.
- [PROVED: Lean 4] The pinned lake build checked trailingLambdaArgument and trailingLambdaFailure. Audit.lean passed for 422 kernel, 831 frontend, 783 metatheory, 1250 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 15 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 3fbf4cc913dbe22be03e67787cc7acc093a903499ec32817c69c55b3dba0a321. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including trailing_fun, trailing_hole and trailing_subgroup with rejection cases. Main.lean remains unverified.
- Commit scope covers expression grammar, application lowering, proof and rejection cases, traceability and lessons.

## 2026-12-26 - Continue long rewrite lists after unfolding an equivalence
- Check for a closing bracket before selecting the short equivalence step. Keep the recursive rewrite path available for longer lists.
- [PROVED: Lean 4] The pinned lake build checked unfoldedIffLookahead and unfoldedIffChain. Audit.lean passed for 422 kernel, 831 frontend, 785 metatheory, 1250 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 15 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 cb4083a46052c450342ae3536037737a5d73ce18122b658387fcd7c9dbcc00cc. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including unfold_chain and unfold_both with rejection cases. Main.lean remains unverified.
- Commit scope covers rewrite dispatch, metatheory, differential tests, traceability and lessons.

## 2026-12-26 - Build disjunction proofs from both branches of a local hypothesis
- Extend tauto with disjunction elimination and injection. Check the assembled term against the original target.
- [PROVED: Lean 4] The pinned lake build checked disjunctStepSound, disjunctIntroSpine and disjunctCasesSpine. Audit.lean passed for 422 kernel, 833 frontend, 797 metatheory, 1252 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 15 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 f521c498e0a31eac830422d35b3bd67131796fe2ae12f5ffd9a70a3ec6c1b54d. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including or_grow, or_permute and or_equalities with rejection cases. Main.lean remains unverified.
- Commit scope covers disjunction rules, lowering, proofs, differential cases, traceability and lessons.

## 2026-12-26 - Elaborate explicit set membership simplifications at selected locations
- Construct equivalences for insertion and singletons under simp only. Use the selected rules at the hypothesis and target and preserve the source proposition when discharging the simplified goal.
- [PROVED: Lean 4] The pinned lake build checked extendMembershipSound, simplifyAtBothSound, selectedRuleIdempotent and focusMembershipBoth. Audit.lean passed for 422 kernel, 837 frontend, 805 metatheory, 1257 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 15 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 b37630dfae915bc0b84e7aee9904d3d6a3897b82a98e69194bd4ac3e3dd80b35. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including or_set, or_flip, single_eq and single_local with rejection cases. Main.lean remains unverified.
- Commit scope covers set membership specifications, scoped elaboration, proofs, differential cases, traceability and lessons.

## 2026-12-26 - Share live universe lists during kernel substitution
- Intern immutable pool cells used to construct substituted level lists. Check the full head and tail and require the address to be below the pool frontier. Preserve the checked allocator on misses.
- [PROVED: Lean 4] The pinned lake build checked levelCellReuseSound, rolledBackLevelCell, levelCellBounds and levelCellHitAndMiss. Audit.lean passed for 424 kernel, 837 frontend, 809 metatheory, 1260 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 16 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 bd904a07efec4a3d6f3023beb2275731cbc43bc4924ea3416985ab1de432468c. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including level_cell and level_cell_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers kernel specifications, list construction, metatheory, LevelListReuse, provenance, differential tests, traceability and lessons.

## 2026-12-26 - Check both directions of equivalence constructors
- Elaborate constructor on an equivalence using a separate lifted implication for each branch. Check the assembled Iff.intro against the original target.
- [PROVED: Lean 4] The pinned lake build checked iffConstructorScope, iffConstructorDirections and iffConstructorSound. Audit.lean passed for 424 kernel, 839 frontend, 812 metatheory, 1260 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 16 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 bde689fcfe9d38a04d0c6f3f59ab4e3b09fb18fb4b9c7f7c7efc7d00d3f3473d. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including ctor_iff, ctor_iff_mem and ctor_iff_repeat with rejection cases. Main.lean remains unverified.
- Commit scope covers constructor specifications, lowering, proofs, acceptance and rejection cases, traceability and lessons.

## 2026-12-26 - Prioritize compatible group projections on quotients and local carriers
- Order instance candidates by the unfolded quotient head, the source of a local group and the structure behind a sort coercion. Keep the ordinary passes and all candidate and subgoal checks.
- [PROVED: Lean 4] The pinned lake build checked projectionCandidatesMembership, projectionCandidateChecked, projectionSearchFallback, localParentContext, projectionPriorities and groupPreferenceLocal. Audit.lean passed for 424 kernel, 841 frontend, 822 metatheory, 1261 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 16 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 951aca6d26ce3361c11c72618d5ae2d7ac6125359712d7fae48d89f34fe4522d. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including projected_order, nested_quotient and local_comm with rejection cases. Main.lean remains unverified.
- Commit scope covers instance search ordering, local carrier checks, metatheory, differential cases, traceability and lessons.

## 2026-12-26 - Simplify products through named and primitive projections
- Recognize fully applied product projections when extracting multiplication factors. Handle multiplication on either side and check the equality proof for each leaf.
- [PROVED: Lean 4] The pinned lake build checked productComponentCases, factorProjectionSelection, projectedPairOperation, plainSimpProduct, plainSimpNegUnits and projectedUnitProduct. Audit.lean passed for 424 kernel, 843 frontend, 828 metatheory, 1261 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 16 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 26f424b00ad5613a4129caa27425435d60204d86d3c2a508d2a9e992061acef4. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including pair_project, plain_simp_neg_unit, plain_simp_neg_pair and plain_simp_neg_nested with rejection cases. Main.lean remains unverified.
- Commit scope covers surface specifications, product simplification, proofs, tests, traceability and lessons.

## 2026-12-26 - Use both product factors to elaborate numeral components
- Build a component type hint from the opposite factor and replay both factors through their original token endpoints. Retain explicit annotations and check both factors.
- [PROVED: Lean 4] The pinned lake build checked literalHintRequiresEvidence, productReplayConservesTokens, pairCarrierSpine and inferredProductFactors. Audit.lean passed for 424 kernel, 846 frontend, 832 metatheory, 1263 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 16 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 c17d6feb684d3e5bca3dd81b4ca06d19c05c59e0e78553a5162ed45418308470. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including pair_left_default, pair_right_default and pair_default_nested with rejection cases. Main.lean remains unverified.
- Commit scope covers product inference, elaboration, proofs, positive and negative cases, traceability and lessons.

## 2026-12-26 - Invalidate inferred types by generation after arena cleanup
- Tag closed type entries with an independent generation. Advance it after retention and temporary releases, including failed retention scans. Leave caching disabled at saturation. Preserve the scratch range initialization and equality table invalidation. Give each self-host input a separate block of SSA names for its result, controls and copied path bytes. Open the kernel namespace so both emitters resolve the cache radix from the same definition.
- [PROVED: Lean 4] The pinned lake build checked typeMemoGeneration, typeMemoRoundTrip, typeMemoAfterRelease, typeMemoForwardsMiss, typeMemoSaturates and typeMemoLowered, selfHostSpecPathsFit, shPathRegisterLayout and shPathRegisterDisjoint. Audit.lean passed for 428 kernel, 846 frontend, 841 metatheory, 1270 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 24a713a1c956c021cf9f2a3a68aba9f1422d2d46b6cd551b8f1d4a7187fcffa0. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including memo_scope, memo_scope_bad and memo_context_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers expression and cache specifications, inference, declaration cleanup, TypeMemoLifetime, provenance, self-host input layout, metatheory, regressions, traceability and lessons.

## 2026-12-26 - Eliminate nested existential and conjunction patterns under the witness
- Use the instantiated predicate in recursive obtain and rintro branches. Check trailing equality substitution before closing the enclosing elimination.
- [PROVED: Lean 4] The pinned lake build checked nestedWitnessScope, nestedIntroLambda, nestedPatternSubstLast and nestedIntroTransport. Audit.lean passed for 428 kernel, 849 frontend, 845 metatheory, 1271 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 25357a8c315634005ffb5833048f08f7f5eb5e75e5d3a69547f042d68182988a. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including intro_nested, intro_witness, intro_witness_eq, z_witness and z_same with rejection cases. Main.lean remains unverified.
- Commit scope covers nested patterns, elimination, metatheory, differential tests, traceability and lessons.

## 2026-12-26 - Replay checked arguments when inferring universe levels
- Infer omitted sort parameters from supplied types. Preserve explicit levels and require the rebuilt head to accept the earlier arguments.
- [PROVED: Lean 4] The pinned lake build checked inferTypeParameter, reviseLevelsAgrees, replayLevelsSpine and replayLevelFailure. Audit.lean passed for 428 kernel, 856 frontend, 849 metatheory, 1274 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 7656306c6d2519310b628255de1cc874fe0d413e23a1da7e9f9e3ed720815905. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including level_spines and level_spines_first and three rejection cases. Main.lean remains unverified.
- Commit scope covers universe argument inference, spine replay, metatheory, differential tests, traceability and lessons.

## 2026-12-26 - Validate and replay dependent section binders
- Use the declaration grammar for variable commands. Check all domains before recording a bounded prefix. Compute dependencies in reverse order and replay selected names in source order, preserving binder visibility and scope. Include consecutive variable commands. Reject empty or malformed groups and prevent proof-only hypotheses from escaping into theorem signatures.
- [PROVED: Lean 4] The pinned lake build checked sectionPrefixChecked, sectionKeepsDependency, sectionDropsIndependent, sectionReplaySelected, sectionReplayExtra, sectionReplayEnd, sectionReplayInside, sectionValidationAll, sectionGroupSelection, sectionMissingDependency, sectionAvailable, sectionAdjacent and sectionDisconnected. Audit.lean passed for 428 kernel, 864 frontend, 862 metatheory, 1283 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 562382cf2f743e492a50e8353be50f44fabe1fd1d0724a501e0cddfc764e1643. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including sec_later, sec_prefix, sec_shadow, sec_independent, sec_dotted, sec_step, sec_tail, sec_other, sec_consecutive and sec_lift with rejection cases. Main.lean remains unverified.
- Commit scope covers section command and binder specifications, metatheory, typed lowering, differential cases, traceability and lessons.

## 2026-12-26 - Infer universes and validate inherited field instances
- Infer a carrier sort from the owning field, respect local instances and check algebra, module and ring projections. Match the first explicit input against the declared domain to infer omitted levels. Replay earlier arguments after a level change. Reject an exact cycle on a closed class goal.
- [PROVED: Lean 4] The pinned lake build checked localCarrierFilter, scalarPriorityRetainsChecks, sortArgumentChecked, binderSortInferred, checkedCarrierInstanceSound, carrierSearchLocal, directInstanceCycleExact, directInstanceCycleNoProof, directInstanceSearchOrigin, returnedSortUsesTarget, ringParentValidated, scalarExtensionSpine, validateClassPathSound, validateClassPathFailure, setLikeChecked, implicitLevelRigid, implicitLevelChanged, replayResultRechecked, firstVisibleStep, firstVisibleBound, localArgumentLevelPrior, localArgumentLevelMismatch and localArgumentLevelMatched. Audit.lean passed for 428 kernel, 929 frontend, 912 metatheory, 1290 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 a2acf9b009704be80399a48392b0e93ee1da638f628c34002f1869acd9f9a516. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including applied_field, field_carrier, field_rank, field_smul, carrier_choice, cycle_step, cycle_mark, obj_chain, sort_class, inherited_mod, inherited_alg and inherited_apply with rejection cases. Main.lean remains unverified.
- Commit scope covers carrier levels, local and inherited instances, typed lowering, semantic proofs, differential tests, traceability and lessons.

## 2026-12-26 - Preserve coerced carriers in powers and check numeral instances
- Keep the original carrier of a power on a quotient or coerced type. Derive zero, one and nonassociative parents from typed projections, respecting local instances. Check each candidate against the whole class goal.
- [PROVED: Lean 4] The pinned lake build checked powerCarrierCoerced, powerCarrierOrdinary, identityLiteralLocal, identityLiteralChecked, directParentLocal, directParentDerived, directParentNone and directParentValid. Audit.lean passed for 428 kernel, 933 frontend, 920 metatheory, 1292 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 57102e055e0030a98c9b0f1628fc73dba037f849e73aa0a145bc782d7ba32e1d. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including in_muOne, in_muZero, in_muEqu, in_muElem, in_muInst, in_muOf, nar_base, nar_comm, nar_semi and nar_hom with rejection cases. Main.lean remains unverified.
- Commit scope covers carrier expressions, numeral and parent selection, metatheory, differential cases, traceability and lessons.

## 2026-12-26 - Check instantiated proofs across disjunction branches
- Separate shared rewrite syntax from branch continuations, unpack right-hand pairs and witnesses under their binders, resolve pending arguments before kernel validation and stop simp at sibling bullets.
- [PROVED: Lean 4] The pinned lake build checked sharedRewriteScope, rewriteContinuationBounds, distributedRewriteSound, finishBranchSound, finishBranchReject, rightPairPattern, rightBranchScope, rightPairElimination, rightWitnessElimination, simpStopsAtBullet and simpWithinBranch. Audit.lean passed for 428 kernel, 939 frontend, 931 metatheory, 1294 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 bcc3c29df320dee53ee482c6fe1c65b112ed4f089bea8ebb0c36948e5671f504. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including distrib_rewrite, distrib_branch, distrib_close, pair_factors, simp_bullets, mem_split, right_pair, right_rule and right_witness with rejection cases. Main.lean remains unverified.
- Commit scope covers local proof validation, disjunction patterns, continuation parsing, semantic proofs, branch tests, traceability and lessons.

## 2026-12-26 - Check finite vector literals and their equality transports
- Elaborate vectors at the expected element type and track indentation for local definitions. Reduce equality transport using the registered reflexivity rule after comparing both endpoints, both proof types and the proofs. Preserve the original major premise on guard failure. Infer omitted motive levels from result sorts under matching binders. Replay all earlier arguments and validate the full type.
- [PROVED: Lean 4] The pinned lake build checked vectorOpeningTag, vectorLiteralEmpty, vectorLiteralStep, vectorLiteralLength, vectorLiteralApps, columnPreservesPending, columnCountsGreek, letValueStopsAtLayout, letValueBounded, letValueSkipsGroup, tokenColumnLayout, reflMajorRuleUnique, checkedReflMajorSound, checkedReflMajorReject, recursorReflComputation, reflMajorLoweredGuards, familyLevelBinder, familyLevelArityMismatch, familyLevelAtMotive, familyLevelFuel, explicitApplicationOmitted, explicitApplicationLocked and explicitApplicationLocal. Audit.lean passed for 430 kernel, 967 frontend, 954 metatheory, 1299 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 5bd92316775566a82ee352c68436ba40032061db1c6e7faf9f26ad97106c8930. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including vec_apply, vec_local, vec_empty, let_inline, let_layout, let_deep, rec_self, rec_family, motive_result, rec_eq_tok and rec_eq_def with rejection cases. Main.lean remains unverified.
- Commit scope covers vector and local binding syntax, recursor reduction, typed lowering, metatheory, positive and negative cases, traceability and lessons.

## 2026-12-26 - Check concrete application arguments in their original context
- Compare certified application pairs directly in the kernel at the ambient depth. Recover missing type arguments from solved parameters of the same call after validating the inferred sort. Retain recursive unification for unresolved terms.
- [PROVED: Lean 4] The pinned lake build checked groundUnificationStable, groundUnificationPostpone, implicitTypeRangeLocal, implicitTypeNoOverwrite and implicitTypeHintChecked. Audit.lean passed for 430 kernel, 972 frontend, 959 metatheory, 1300 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 f5f470c1be3a61c094879be52a294c63cf07ef09163bc42800d3bada4af9a1e9. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including compare_spine, compare_binder, compare_hole, compare_sort and compare_scope with rejection cases. Main.lean remains unverified.
- Commit scope covers frontend matching, implicit argument inference, kernel calls, metatheory, regressions, traceability and lessons.

## 2026-12-26 - Check closed nonzero and non-divisibility premises in norm_num
- Check closed numerical disequalities by decision. Derive non-divisibility from a nonzero remainder with the imported divisibility implication, then validate the proof at the original proposition.
- [PROVED: Lean 4] The pinned lake build checked numericNegationShape, applyContraScope and numericNondivisor. Audit.lean passed for 430 kernel, 974 frontend, 962 metatheory, 1301 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 34ddd162f2e45cdab812fd7ebb41d9477f46587f614960a37bcefa6036fc22c6. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including nat_pow_nonzero, nat_not_dvd, nat_mul_show and nat_value with rejection cases. Main.lean remains unverified.
- Commit scope covers numerical negation, proof construction, valuation rewrite tests, traceability and lessons.

## 2026-12-26 - Preserve constructor annotations and count expression nesting
- Use the annotated carrier when parsing anonymous constructors and reserve nesting frames for recursive expressions. Retain the depth limit and the checks on dependent fields.
- [PROVED: Lean 4] The pinned lake build checked constructorAnnotationStart, constructorAnnotationRequiresType, constructorFieldUsesCarrier, precedenceFrameConserves, parserFrameProgress, precedenceChainBudget and parserFrameLimit. Audit.lean passed for 430 kernel, 978 frontend, 969 metatheory, 1301 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 b6b0696fd72650063a1409417b26edf1a12262bba33f3e0c33bc29901fd095da. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including ann_sub, ann_element, ann_prod, prec_chain, prec_eq, prec_sum, paired rejections and tw_alias with rejection cases. Main.lean remains unverified.
- Commit scope covers expression depth, constructor typing, metatheory, regressions, traceability and lessons.

## 2026-12-26 - Build checked proofs for group and unit reductions
- Continue a group tactic after a rewrite. Apply local cancellation lemmas in either orientation. Normalize nested products with associativity and retain general rewriting as a fallback. Check the transported proof at the original goal.
- [PROVED: Lean 4] The pinned lake build checked groupRewriteSearchSound, groupRewriteTransport, simpIdentityPreservesProof, simpIdentityOrigin, groupContinuation, groupContinuationRejects, groupPairLawApplied, groupLawMissing, groupLawChecked, associateLeftProduct, associateRightProduct, associateAtoms, groupProofSearchFallback and groupProofSearchChecked. Audit.lean passed for 430 kernel, 988 frontend, 983 metatheory, 1307 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 9f928a73e4b90f70970b802b32a52323197931be70a3d6a6fe053efecb9d97c5. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including group_cancel, group_conjugate, group_tail, group_rotate, group_flip, complex_conj, complex_inv, grp_assoc and grp_rw with rejection cases. Main.lean remains unverified.
- Commit scope covers group and identity simplification, continuation parsing, checked laws, differential cases, traceability and lessons.

## 2026-12-26 - Check prefix casts and natural operands of equalities
- Preserve the result type when parsing the operand of a prefix cast. Infer and validate the converted term. Coerce a natural right operand of equality or disequality when the left type is known.
- [PROVED: Lean 4] The pinned lake build checked explicitCastToken, explicitCastChecked, explicitCastRejects, castHeadPreservesTarget, ordinaryHeadWithArgument, equalityNaturalOperand, equalityOperandUnresolved, equalityOperandIdentity and equalityCarrierRetained. Audit.lean passed for 430 kernel, 995 frontend, 992 metatheory, 1308 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 ac661ea9190517500381ca69d146ec06c97d4ae1d62954a207d4fc63b1aa7976. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including cast_real, cast_arrow, cast_wrap, cast_power, cast_fun, cast_inv, cast_int, cast_paren, cast_ann and cast_neq with rejection cases. Main.lean remains unverified.
- Commit scope covers prefix casts, checked equality operands, lexer and parser lowering, differential cases, traceability and lessons.

## 2026-12-26 - Elaborate bounded existentials in the witness context
- Infer a provisional domain from the collection and check the collection again with the witness in scope. Construct an existential with a membership conjunct and the body. Reject outer-name capture and mismatched witnesses.
- [PROVED: Lean 4] The pinned lake build checked memberBinderTokens, boundedExistsScope, boundedExistsReject and boundedExistsElim. Audit.lean passed for 430 kernel, 997 frontend, 996 metatheory, 1310 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 941919442209fc161f1d5cbac23faa2ade9ae8e140e27bc723410859d41a9bbe. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including exists_member, exists_set, exists_nested, exists_center, exists_scope, exists_shadow_bad and exists_unknown_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers member binders, scope handling, lowering, differential tests, traceability and lessons.

## 2026-12-26 - Check each step and both endpoints of an equality calculation
- Bound each line proof by indentation. Carry its right endpoint into the next line. Apply transitivity to the proofs and check the final expression against the original goal.
- [PROVED: Lean 4] The pinned lake build checked calcLineFirst, calcLineTrans, calcLineEvidence, calcEndpoints and nextCalcLineShape. Audit.lean passed for 430 kernel, 1001 frontend, 1001 metatheory, 1311 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 7642abf651c8d323763a0e17cb0626342f2a288daf3c56efa5de777438a1c008. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including calc_chain, calc_single, calc_middle_bad, calc_source_bad, calc_target_bad, calc_product, calc_lift and calc_layout_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers equality calculations, layout, typed lowering, metatheory, differential examples, traceability and lessons.

## 2026-12-26 - Resolve cardinality premises for subgroups and subtypes
- Rank matching cardinality instances before general search. Recognize a fresh predicate applied to its nearest binder and match a function of the same domain in the outer context. Keep the usual type and scope checks.
- [PROVED: Lean 4] The pinned lake build checked cardinalityOnSubgroup, cardinalityOnUnits, cardinalityOtherCarrier, cardinalityCandidateChecked, subtypeFiniteActive, subtypeFiniteUnrelated, subtypeFiniteOther, etaPredicatePairHere, etaPredicatePairScope, etaPredicatePairDomain, etaPredicatePairMissing and etaPredicatePairExt. Audit.lean passed for 430 kernel, 1005 frontend, 1013 metatheory, 1311 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 8ef9fa692dd1583b548d2b6bccb234497696a6dd7a273f6ac8384ff9caf8865f. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including cd_closure, cd_one, cd_finite, cd_sub, cd_small, cd_pow and cd_unit with rejection cases. Main.lean remains unverified.
- Commit scope covers instance search, predicate matching, metatheory, differential examples, traceability and lessons.

## 2026-12-26 - Check group reassociation on elaborated products
- Recognize full multiplication spines, prefer the local inverse projection and instantiate associativity using the local semigroup projection. Verify the equation and its orientation before composing the proof.
- [PROVED: Lean 4] The pinned lake build checked groupMulOperand, groupHMulOperand, groupOperandsIncomplete, groupInverseRankLocal, groupInverseRankOther, tripleProductNested, tripleProductLeaf, applyAssociativityArgs, associativeOrientation and associativeCandidateChecked. Audit.lean passed for 430 kernel, 1010 frontend, 1024 metatheory, 1313 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 85ba99dd6390b3e90fc61816ceb627444650ca25a6afa8f10e18265de854fb72. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including grp_loc, grp_split, grp_triple and grp_split_eq with rejection cases. Main.lean remains unverified.
- Commit scope covers group operations, associativity proof construction, projection order, differential examples, traceability and lessons.

## 2026-12-26 - Limit local tactic proofs to their indented blocks
- Capture the position of the local fact. Parse a tactic proof with its own indentation limit, restore the enclosing token range and preserve ordinary term elaboration.
- [PROVED: Lean 4] The pinned lake build checked haveProofLimit, haveProofBlock, haveTermLimit and haveProofDispatch. Audit.lean passed for 430 kernel, 1012 frontend, 1028 metatheory, 1313 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 58226f91d6e3358ac8e4e6edf8846545692d9a81820a5cc7d2f290ccc5188c0e. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including hv_block, hv_clause, hv_noescape, hv_block_bad and hv_wrong_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers local tactic block scoping, parser lowering, layout proofs, differential cases, traceability and lessons.

## 2026-12-26 - Resolve membership types before applying an order proof
- Compare resolved membership and domain types before inserting the implicit element of a reduced order relation. Preserve ordinary application on mismatch.
- [PROVED: Lean 4] The pinned lake build checked orderMemberResolved, orderMemberFallback and applyMembershipOrder. Audit.lean passed for 430 kernel, 1013 frontend, 1031 metatheory, 1313 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 52abfc170a4ca26c98a1e15d933f0fe6994e3533f1fbbfcd4f64b5d7bf7f4a44. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including ct_fun, ct_ctr, ct_simple, ct_mem, ct_le, cc_extra, cc_type, cc_via, cc_mem, br_hc, bc_hc, ct_le_bad and cc_extra_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers order application, type resolution, membership proofs, differential examples, traceability and lessons.

## 2026-12-26 - Reduce applied lambdas before comparing function spines
- Defer raw application congruence on an immediate lambda. Compare the complete terms after reduction and retain the existing proof and type checks.
- [PROVED: Lean 4] The pinned lake build checked betaCompareLeft, betaCompareRight, betaCompareCongruent, betaComparePreservesCheck and betaCompareReduces. Audit.lean passed for 432 kernel, 1013 frontend, 1036 metatheory, 1313 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 68f839767e3982120dbc4baa53a5389dafabc8e93d624d1395f120ea6742291b. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including bt_same, bt_other, bt_cl and their rejection cases. Main.lean remains unverified.
- Commit scope covers kernel application reduction, proof of the fast path condition, native lowering, differential examples, traceability and lessons.

## 2026-12-26 - Check single equation simplification and its continuation
- Resolve a visible equation in a singleton simp only list. Use checked rewrite transport for the following proof. Preserve the membership path for its supported lists.
- [PROVED: Lean 4] The pinned lake build checked singleEquationShadowed, singleEquationSelected, selectedEquationChecked and selectedEquationTransport. Audit.lean passed for 432 kernel, 1015 frontend, 1040 metatheory, 1314 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 e4a31bb5e87b5b46c07d452b9967d306baaf06343c4a85e3bc5dd858ef7b3084. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including br_def, ct_pow, br_conj, sc_expand_bad, sc_unknown_bad, sc_wrong_bad and sc_inv_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers single equation elaboration, proof transport, parser lowering, differential examples, traceability and lessons.

## 2026-12-26 - Prove strict positivity of resolved natural literals
- Read the right operand of a strict bound after resolving assignments. For a positive natural literal construct Nat.succ_pos with its predecessor, infer its type and compare both operands with the original goal.
- [PROVED: Lean 4] The pinned lake build checked literalSuccessorZero, literalSuccessorAccepted, literalSuccessorChecked and positiveFactorCancellation. Audit.lean passed for 432 kernel, 1016 frontend, 1044 metatheory, 1315 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 8330d8d3e416312c0f03a1927de62a16b5a1dd0a420084e8461e86a72c03ea2e. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including ca_sym, ca_no, ca_27, ca_rw, ca_pos, ca_zero_bad, ca_bound_bad, ca_v_bad and ca_sym_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers natural positivity, checked tactic lowering, cancellation examples, traceability and lessons.

## 2026-12-26 - Expose the codomain of a coerced function before matching
- Instantiate the immediately applied lambda in a result type. Keep the outer type constructor and its arguments visible when matching the expected type.
- [PROVED: Lean 4] The pinned lake build checked resultBetaApplication, resultBetaHead and resultBetaWeakHead. Audit.lean passed for 432 kernel, 1017 frontend, 1047 metatheory, 1315 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 d9e03c9c88e7597fe5637abde878402fe63ebd6ce07ee70cbbd2bec31435d876. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including mq_cast, mq_given, mq_hom, mq_pair, mq_anon and mq_given_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers coercion result matching, beta reduction proof, native lowering, differential examples, traceability and lessons.

## 2026-12-26 - Elaborate subgroup records through their parent constructors
- Infer the submonoid and subsemigroup domains of a subgroup. Check inherited fields at their actual constructor domains, compose all three records and check the final term.
- [PROVED: Lean 4] The pinned lake build checked subgroupConstructorOrder, subgroupConstructorChecked and subgroupConstructorRejected. Audit.lean passed for 432 kernel, 1019 frontend, 1050 metatheory, 1316 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 22c39213f6ce579095bf1d13b68f6775439e753360be8ddedea30207cd3d9cae. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including sg_self, sg_local, sg_top, sg_wrong_bad, sg_label_bad, sg_dup_bad, sg_miss_bad and sg_inv_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers subgroup constructor elaboration, typed lowering, proofs, positive and adverse records, traceability and lessons.

## 2026-12-26 - Instantiate an applied motive before rewriting its body
- Expose the immediate binder application before specializing rewrite rules. Retain the original proposition for checking the proof term.
- [PROVED: Lean 4] The pinned lake build checked rewriteGoalMotive, rewriteProjectedMotive and rewriteMotiveProof. Audit.lean passed for 432 kernel, 1020 frontend, 1053 metatheory, 1317 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 551ac3ed9777906dd7cd9eb7e06d747eb5f26aed9be41f677ee5e0a4bfa6faa8. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including rw_pow_intro, rw_motive, rw_pow_intro_bad and rw_motive_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers rewrite specialization, motive instantiation, semantic proofs, native lowering, positive and adverse witnesses, traceability and lessons.

## 2026-12-26 - Simplify set predicates in goals and local facts
- Check an instantiated membership equation and conversion at each occurrence. Rebind changed local facts to their original proofs in scoped lets and carry the transformed goal under each binder.
- [PROVED: Lean 4] The pinned lake build checked predicateBodyChecked, predicateLocalLet, predicateTransport, predicateContext and predicateNoChange. Audit.lean passed for 432 kernel, 1023 frontend, 1058 metatheory, 1320 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 d076b68cc8a7ffd3d9228f36fe50e5e3a8db5334b59ca55a2621e3d8dd0ed68c. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including ofp_var, ofp_all, ofp_mul, ofp_one, ofp_all_bad, ofp_mul_bad, ofp_unrelated_bad, ofp_one_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers predicate simplification, local proof scope, typed lowering, metatheory, positive and adverse examples, traceability and lessons.

## 2026-12-26 - Isolate declaration parameter names from their quantified types
- Separate the 64 pending declaration names from the slots used by quantifiers in an argument type. Prove that the nested writes preserve those names.
- [PROVED: Lean 4] The pinned lake build checked pendingBinderRead, pendingBinderLayout and pendingBinderPreserved. Audit.lean passed for 432 kernel, 1025 frontend, 1061 metatheory, 1321 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 d2a9c3070e5685be5ba4d582e4497e30a06910b1e7f9cb616b8899469818bbd5. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including bn_lemma, bn_names, bn_shadow and bn_collision_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers declaration storage and replay, bounds, preservation, differential scope tests, traceability and lessons.

## 2026-12-26 - Run explicit tactic alternatives after a rewrite
- Use syntactic reflexivity before an explicit first block. Let the ordinary branch checker handle goals requiring conversion. Keep automatic closing for a final rewrite.
- [PROVED: Lean 4] The pinned lake build checked rewriteBeforeFirst, rewriteBeforeFirstRefl and rewriteNoCloser. Audit.lean passed for 432 kernel, 1026 frontend, 1064 metatheory, 1321 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 173c1aee5f9e62efb271670bd49cfe7b56239f2bb93cbf2fc3bff78cb2afc98c. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including fc_rw, fc_rev, fc_bad and fc_first_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers rewrite continuation, typed lowering, proofs, forward and reverse cases, rejection tests, traceability and lessons.

## 2026-12-26 - Select group cancellations and repeat converting equations
- Use operand hints to find group equations and retain the ordinary rewrite search on a miss. Repeat a selected simplification only through checked conversion.
- [PROVED: Lean 4] The pinned lake build checked groupHintMatches, groupHintMiss, groupHintChecked, groupHintRightCancel, selectedConversionSound and selectedRepeatSound. Audit.lean passed for 432 kernel, 1033 frontend, 1070 metatheory, 1328 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 60be5c31293043410dfbb80f7294dc74e6bf2dd210e03e3067a3f3af2d17c196. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including gn_nested, gn_repeat, gn_nested_bad and gn_repeat_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers group search, repeated equation conversion, typed lowering, proofs, differential examples, traceability and lessons.

## 2026-12-26 - Lift both rewrite inputs through deep application spines
- Use 128 levels when lifting the goal and the redex for an equality motive and when moving the search pattern and replacement across binders.
- [PROVED: Lean 4] The pinned lake build checked rewriteLiftInputs, rewriteLiftVariable and rewriteLiftBudget. Audit.lean passed for 432 kernel, 1035 frontend, 1073 metatheory, 1328 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 af0aa5300a41a10353337b786e6f0d485538796dc2bdb9d0460e217f56a0a328. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including dp_f15, dp_f20, dp_f15_bad and dp_f20_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers binder shifts, typed rewrite lowering, substitution proof, nested positive and negative tests, traceability and lessons.

## 2026-12-26 - Eliminate finite indices through checked universal proofs
- Lift a goal over a finite index. Use the zero and successor equivalences and replay the shared tactic on every branch. Specialize the universal proof back at the original local.
- [PROVED: Lean 4] The pinned lake build checked finAlternativesComplete, finAlternativesZero, finAlternativesSucc, finAlternativesUsed and finMultipleNeedsBranches. Audit.lean passed for 432 kernel, 1038 frontend, 1078 metatheory, 1331 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 5fef8f0220432859b0cb8fbec00a29e75079aa208a7805d7e8746105a7c987f0. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including cf_fin, cf_single, cf_false_bad, cf_empty, cf_id, cf_two and cf_mixed_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers finite elimination specification, proofs, typed lowering, single and nested indices, rejection tests, traceability and lessons.

## 2026-12-26 - Check explicit reductions before replaying finite branches
- Expose the applied motive for dsimp only followed by a shared tactic. Require progress and conversion for that step. Let apply infer explicit dependent arguments of a local rule from its conclusion.
- [PROVED: Lean 4] The pinned lake build checked localRuleSpecializes and finBranchConversion. Audit.lean passed for 432 kernel, 1040 frontend, 1080 metatheory, 1331 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 b36cda7c99e5b420a33ee45401bf536bcf8d4687adb674428a14018bb95eae82. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including cf_ds, cf_ds_bad, cf_apply_bad, cf_rfl and cf_last with rejection cases. Main.lean remains unverified.
- Commit scope covers finite branch reduction, local rule specialization, typed lowering, proofs, positive and adverse tests, traceability and lessons.

## 2026-12-26 - Preserve expected types through nested tactic separators
- Track brackets and braces in parenthesized lookahead. Pass the expected type through a tactic block containing local declarations or rewrite lists.
- [PROVED: Lean 4] The pinned lake build checked hintBrackets, hintBraces, hintRewriteComma and hintByAnnotation. Audit.lean passed for 432 kernel, 1043 frontend, 1084 metatheory, 1331 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 002262e4a4b5b3562142ab5ae59891c8c7d284eb9f6508cf997e1f454ad9be80. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including pa_rw, pa_have, pa_pair, pa_rw_bad, pa_have_bad and pa_pair_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers expected types in parenthesized proofs, typed lowering, proofs, positive and adverse tests, traceability and lessons.

## 2026-12-26 - Introduce nested products under dependent premises
- Use the motive of the original goal with Prod.rec. Introduce names in constructor order and check the reconstructed dependent function.
- [PROVED: Lean 4] The pinned lake build checked productIntroDependent, productIntroTriple and productIntroChecked. Audit.lean passed for 432 kernel, 1046 frontend, 1087 metatheory, 1332 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 d83a69998bc2c6e620c6c5b5fd7c51f900c83b75ccd8a34b1cefedf33a1f371c. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including pi_triple, pi_display, pi_in, pi_swap_bad and pi_dom_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers product introduction, typed lowering, proofs, positive and adverse cases, traceability and lessons.

## 2026-12-26 - Require complete proofs before terminal done in first alternatives
- Recognize a final semicolon and done in a grouped first alternative. Require exact prefix consumption, a checked result and successful replay on every finite branch.
- [PROVED: Lean 4] The pinned lake build checked terminalDoneSpan and closedAlternativeChecked. Audit.lean passed for 432 kernel, 1048 frontend, 1089 metatheory, 1332 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 dba4dd29b0c1f5d3025d96af4e1cea98c7de1529b317352091d56cf7478d259c. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including fd_first, fd_last, fd_four, fd_unsolved_bad, fd_wrong_bad and fd_short_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers terminal done specification, typed lowering, proofs, first alternatives, adverse tests, traceability and lessons.

## 2026-12-27 - Match associativity at eligible product sites
- Preserve the mul_assoc index in a restricted rule table. Search left-nested products, specialize the original theorem and check the resulting proof term.
- [PROVED: Lean 4] The pinned lake build checked groupRuleDefault, associationRuleSite and associationUnderContext. Audit.lean passed for 432 kernel, 1050 frontend, 1092 metatheory, 1332 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 73111a89f2da73192a539a2ffbf1b571ee19bb186127a0d30316a289617b9af5. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including as_chain, as_order_bad, gn_nested, gn_nested_bad and br_conj with rejection cases. Main.lean remains unverified.
- Commit scope covers associativity rule selection, typed lowering, proofs, long products, rejection test, traceability and lessons.

## 2026-12-27 - Specialize subset inclusions at the membership point
- Use the container argument to infer the smaller set. Apply the implicit point before elaborating the membership premise and verify the complete term.
- [PROVED: Lean 4] The pinned lake build checked applyInclusionChecked, inclusionSetChecked and inclusionAtPoint. Audit.lean passed for 432 kernel, 1052 frontend, 1095 metatheory, 1333 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 f7e8c9e92af8456569d5cbba8fb1df5e5eeeb0ecb72604b4d9c967decea135b9. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including is_closure and is_closure_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers inclusion application, typed lowering, proofs, positive and adverse tests, traceability and lessons.

## 2026-12-27 - Infer operands before matching product rewrite rules
- Constrain corresponding operands of Mul.mul and HMul.hMul before resolving instances. Require complete unification of the products and check the rewrite proof.
- [PROVED: Lean 4] The pinned lake build checked productConstraintsLeaf, productConstraintsBoth and matchProductsChecked. Audit.lean passed for 432 kernel, 1058 frontend, 1098 metatheory, 1335 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 8f2370b5f5dcb8754788f283e1336b5ce2406fc21b850e99e89f1733ed19833a. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including mx_hom, mx_interchange, mx_hom_bad and mx_interchange_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers heterogeneous product matching, typed lowering, proofs, homomorphism and permutation rewrites, adverse tests, traceability and lessons.

## 2026-12-27 - Resolve witness assignments before applying a dependent predicate
- Resolve solved metavariables at the witness depth before substituting in a dependent predicate. Retain the original witness and check the full constructor application.
- [PROVED: Lean 4] The pinned lake build checked witnessTargetAtDepth and witnessTargetTransport. Audit.lean passed for 432 kernel, 1059 frontend, 1100 metatheory, 1335 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 80577a7dfbee6495ac9d17b20c12dc1eca7f55441e133f7921a55e9d99f75ac0. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including wt_exist, wt_bound, wt_wrong_bad and wt_proof_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers witness scope, typed lowering, proofs, positive and adverse dependent witnesses, traceability and lessons.

## 2026-12-27 - Simplify nested product equalities to the identity
- Specialize the imported product equivalence with its identity instances. Check the left side and recursively lift the right component through conjunction before using the result at the selected location.
- [PROVED: Lean 4] The pinned lake build checked productOneExtend, productOneChecked and productOneShadowed. Audit.lean passed for 432 kernel, 1061 frontend, 1103 metatheory, 1336 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 aadec64c1e41f3a0ef8ce7b0b03490e387a81b0a07bf7632e13a83653d478301. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including po_pair, po_tail, po_split, po_reverse_bad, po_missing_bad and po_rhs_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers product identity simplification, typed lowering, proofs, positive and adverse cases, traceability and lessons.

## 2026-12-27 - Lift deeply nested arguments in dependent application results
- Use 128 levels for substitutions into the result of an application. Preserve local variables under the two binders of a homomorphism law, including variables in carrier and instance arguments.
- [PROVED: Lean 4] The pinned lake build checked applicationArgumentUnchanged, applicationArgumentAtBinder and applicationSubstitutionBudget. Audit.lean passed for 432 kernel, 1063 frontend, 1106 metatheory, 1336 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 1993c1f0b3285db07a8c238d1b9492a1d5d38c1a7945a95ad5c2977aec7bb74a. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including da_first, da_triple, da_first_bad and da_triple_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers dependent substitution budget, typed lowering, binder proofs, positive and adverse cases, traceability and lessons.

## 2026-12-27 - Infer residual arguments of projected apply rules
- Resolve assigned arguments in rule expressions. Infer the schema of an open application, match its conclusion against the goal and require all remaining premises.
- [PROVED: Lean 4] The pinned lake build checked applicationProjectedRule, applicationClosedType and applicationRuleChecked. Audit.lean passed for 432 kernel, 1066 frontend, 1109 metatheory, 1336 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 086182ae226984f901733ebf4a7a6b8af7c3c49de28dbc9c020aaf0dca45204d. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including aq_local, aq_qual, aq_app, aq_un, aq_ex, aq_goal_bad, aq_arg_bad and aq_qual_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers rule specialization, typed lowering, proofs, subgroup methods, adverse cases, traceability and lessons.

## 2026-12-27 - Close rewritten identity membership with the subgroup theorem
- Extract the group parameters of the membership container and apply Subgroup.one_mem at its universe. Accept only a result convertible to the rewritten proposition.
- [PROVED: Lean 4] The pinned lake build checked subgroupIdentityChecked and subgroupIdentityTransport. Audit.lean passed for 432 kernel, 1067 frontend, 1111 metatheory, 1337 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 cc8c4db133ce72963a2b47be6abf7f6a86e1d3f26f4a9118d0def81bc95ed840. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including im_one, im_chain, im_element_bad and im_missing_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers identity membership, typed lowering, proofs, positive and adverse cases, traceability and lessons.

## 2026-12-27 - Respect swap when checking two named rcases branches
- Require the imported Batteries tactic, swap both names and propositions and restore proof order for Or.elim. Keep the ordinary order without the tactic.
- [PROVED: Lean 4] The pinned lake build checked branchOrderTwice, branchSwapElim, branchSwapPairRejected and branchSwapRequiresImport. Audit.lean passed for 432 kernel, 1069 frontend, 1115 metatheory, 1337 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 b6519b742b4dc5639e796f9a3b455d779a011d7d7b2f914194f1ed4f3f3ca709. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including sw_named, sw_same, sw_plain, sw_order_bad, sw_tail_bad and sw_no_import_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers branch ordering, import check, typed lowering, proofs, positive and adverse cases, traceability and lessons.

## 2026-12-27 - Match quantified rewrite rules on local functions
- Expose the type of the theorem after an existential elimination and after each specialization. Compare the arities and shifted binder indices of local applications before unifying their arguments.
- [PROVED: Lean 4] The pinned lake build checked rewriteSchemaObtained, rewriteSchemaForall, rewriteSchemaNextWeakHead, localRewriteArg, localRewriteIndex and localRewriteMismatch. Audit.lean passed for 432 kernel, 1113 frontend, 1121 metatheory, 1337 pure codegen and 77 boundary declarations. Kernel, frontend and pure lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in each matching specs/tla/*.cfg. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. The 17 suite mutants failed as expected. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved. DropBelow violated BoundPreserved. The separate OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 20dd17ee4cd71d2807602420b779e7a81c45af8130581e26edf8f860eb244241. Provenance, verification, compilation, three bootstrap stages and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including ab_use, ab_vs, ab_nested, ab_two, ab_two_bad, ab_miss_bad, ab_wrong_bad and ab_wrong_index_bad with rejection cases. Main.lean remains unverified.
- Commit scope covers rewrite theorem specialization, local head matching, typed lowering, proofs, quantified and nested rules, adverse cases, traceability and lessons.

## 2026-12-27 - Apply equation lists to nested product terms
- Select visible global equations in a simp only list. Distinguish a repeated operator on a component from the original redex, and transport the conclusion with checked equalities.
- [PROVED: Lean 4] The pinned lake build checked equationListComma, equationListShadowed, equationRepeatCycle, equationListTransport. Audit.lean passed for 432 kernel, 1115 frontend, 1125 metatheory, 1337 lowering and 77 stdlib boundary declarations. Kernel, frontend and lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in the corresponding specs/tla/*.cfg files. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. All 17 suite mutants were caught. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved and DropBelow violated BoundPreserved. The additional OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 e2f95357817d713e955bf76dc25a6b58ea2f0799f7e4674e59ccc42e1ad14a2a. Provenance, verification, compilation, bootstrap parity and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including ml_missing_bad, ml_pair, ml_pair_bad, ml_proj, ml_sq, ml_sq_bad. Main.lean remains unverified.
- Commit scope includes the specification, typed lowering, metatheory, regression cases, traceability and lesson for this change.

## 2026-12-27 - Check mixed equality and natural number inequality chains
- Check adjacent natural number inequalities and equalities in calc. Lift equality with Eq.subst, compose bounds with Nat.le_trans and check the endpoints against the goal.
- [PROVED: Lean 4] The pinned lake build checked natCalcOrderStep, natCalcBadLine, natCalcCheckedEquality, natCalcTransport. Audit.lean passed for 432 kernel, 1118 frontend, 1129 metatheory, 1338 lowering and 77 stdlib boundary declarations. Kernel, frontend and lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in the corresponding specs/tla/*.cfg files. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. All 17 suite mutants were caught. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved and DropBelow violated BoundPreserved. The additional OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 11156860269b2131b7ac2bcc100c16e0e936ba607af07d322457ddb96a855f2e. Provenance, verification, compilation, bootstrap parity and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including nl_bad_eq_bad, nl_bad_le_bad, nl_bad_target_bad, nl_miss_bad, nl_unknown_bad, nl_begin, nl_end, nl_round, nl_steps. Main.lean remains unverified.
- Commit scope includes the specification, typed lowering, metatheory, regression cases, traceability and lesson for this change.

## 2026-12-27 - Prefer a visible member when rewriting a named collection
- Compare an expanded collection with its lifted local value. Search the member first for a rewrite site when this comparison succeeds. Retain full search, unification and equality transport.
- [PROVED: Lean 4] The pinned lake build checked expandedCollectionBound, membershipSearchElement, membershipSearchOrdinary, membershipSearchTransport. Audit.lean passed for 432 kernel, 1120 frontend, 1133 metatheory, 1338 lowering and 77 stdlib boundary declarations. Kernel, frontend and lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in the corresponding specs/tla/*.cfg files. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. All 17 suite mutants were caught. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved and DropBelow violated BoundPreserved. The additional OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 18a086866a5599002dcdfc4a97946dc94d18276dfc3d3144bfc98d20a8b0b1b3. Provenance, verification, compilation, bootstrap parity and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including am_direct, am_element_bad, am_inv, am_tail_bad. Main.lean remains unverified.
- Commit scope includes the specification, typed lowering, metatheory, regression cases, traceability and lesson for this change.

## 2026-12-27 - Use product domains when parsing signed powers in tuples
- When lookahead finds a tuple and a known product type, supply its first domain while parsing the first expression. Check all components with the constructor parser.
- [PROVED: Lean 4] The pinned lake build checked tupleFirstDomain, tupleFirstDeferred, tupleFirstMissing, tupleFirstChecked. Audit.lean passed for 432 kernel, 1121 frontend, 1137 metatheory, 1338 lowering and 77 stdlib boundary declarations. Kernel, frontend and lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in the corresponding specs/tla/*.cfg files. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. All 17 suite mutants were caught. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved and DropBelow violated BoundPreserved. The additional OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 805bd83089cf8560c5c210744f3249d2112992efdf3054f4e8fd2715e7297bf5. Provenance, verification, compilation, bootstrap parity and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including fp_exp_bad, fp_factor_bad, fp_field_bad, fp_nested, fp_pair. Main.lean remains unverified.
- Commit scope includes the specification, typed lowering, metatheory, regression cases, traceability and lesson for this change.

## 2026-12-27 - Use a common depth bound for nested tactics and terms
- Share a 256 frame budget across nested parser calls and fail at exhaustion.
- [PROVED: Lean 4] The pinned lake build checked parserFrameClosed, parserFrameBelow, parserFrameTransition, parserFrameBudgetMatches. Audit.lean passed for 432 kernel, 1122 frontend, 1141 metatheory, 1339 lowering and 77 stdlib boundary declarations. Kernel, frontend and lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in the corresponding specs/tla/*.cfg files. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. All 17 suite mutants were caught. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved and DropBelow violated BoundPreserved. The additional OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 6bb33984efc56fbad1e56b65f02abe45abfd35fcab46ca8e3952953de00fc6c1. Provenance, verification, compilation, bootstrap parity and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including ln_deep_bad, ln_n25_bad, dp_shift, ln_t15, ln_t25. Main.lean remains unverified.
- Commit scope includes the specification, typed lowering, metatheory, regression cases, traceability and lesson for this change.

## 2026-12-27 - Keep pair references in scope through closed declaration checking
- Elaborate the continuation of a pair elimination in the same three-binder context in which it will be checked. Reserve two expression frames per parser frame during declaration closure. Require inference and conversion in the empty local context.
- [PROVED: Lean 4] The pinned lake build checked pairElimOuter, pairElimScrutinee, pairElimScopedBody, pairElimAnd, pairElimProduct, declarationDepthBudget, closedDeclarationEvidence, closedDeclarationError. Audit.lean passed for 432 kernel, 1127 frontend, 1149 metatheory, 1339 lowering and 77 stdlib boundary declarations. Kernel, frontend and lowering used zero axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in the corresponding specs/tla/*.cfg files. Distinct states / total states / depth were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17 and OleanLoaderSafety 1028/35208/15. All 17 suite mutants were caught. InstanceHeadSafety used TypeCount = 2 and MaxHead = 2. DropReset violated NoStaleHead. RewriteIsolation used MaxValue = 2. Alias violated ProbeKept. BindingAlias used Capacity = 2 and MaxValue = 2. AliasParent violated ValuePreserved. LevelListReuse used Capacity = 2 and MaxLevel = 1. IgnoreTail violated Payload. TypeMemoLifetime used Radix = 3. SkipAdvance violated NoStaleHit. With N = 3, DropScope violated ScopePreserved and DropBelow violated BoundPreserved. The additional OleanLoaderSafety check used MaxPtrs = 6, MaxImportDepth = 2 and MaxExprNodes = 4. Its older mutant violated NoOutOfBoundsDeref with its six declared invariants.
- [VERIFIED-IR: LLVM 23] Deterministic MLIR SHA-256 dab209a1d1f669469b0d8fe6a1dd55d671d13a1f3eef464a5fc239d15b4f6224. Provenance, verification, compilation, bootstrap parity and the anti-quine test passed.
- [DIFF-TESTED: Lean 4] make verify passed including ds_cross_bad, ds_early_bad, ds_late_bad, ds_wrong_bad, ln_h65_bad, ln_inv70_bad, ds_coherent, ds_final, ds_first, ds_outer, ln_h30, ln_h65, ln_l30, ln_l70. Main.lean remains unverified.
- Commit scope includes the specification, typed lowering, metatheory, regression cases, traceability and lesson for this change.

## 2026-12-27 Missing proof input diagnostic

- Scope limited to ordinary file arguments. Print the supplied path after the open error and preserve exit `2`. Both quiet flags suppress both lines. Added `tests/cli_missing_file.sh` to `make verify` and updated the README and traceability matrix. No commit requested.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all 107 jobs including `Audit.lean` without warnings. `cliInputPath`, `cliInputPathLowering`, `cliInputPathVerbatim` and `cliInputPathStatus` use no axioms.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 checked `SelfHostSafety` (MaxMods, MaxNodes, MaxStage each 3) with 34 distinct of 61 generated states and diameter 12. The mutant violated `BootstrapFixedPoint` at depth 7 (13 distinct of 17). `ElaboratorSafety` (MaxMVar and MaxDepth each 2) had 5241 distinct of 19544 generated states and diameter 17. The mutant violated `NoMVarEscapesToKernel` at depth 3 (4 distinct of 5).
- [VERIFIED-IR: LLVM 23] Isolated `make stage2` used LLVM 23.1.7. Both builds passed `mlir-opt --verify-diagnostics` and `opt -passes=verify`. The original emission and both self-hosted emissions matched byte for byte.
- [DIFF-TESTED: Lean 4] Both TLean 0.1.6 binaries matched Lean 4.37.0-rc2 on files and stdin for addition and implication (exit 0) and false equality (exit 1). Both passed all five missing-file cases. The README example printed `0` in Bash and Zsh. Only the focused CLI suite ran against the isolated build from `b7c1b64` plus these changes.

## 2026-12-28 - Check rintro patterns and dependent substitutions

- Commit scope covers `rintro` patterns, dependent hypothesis transport for `subst`, tactic regressions, traceability and the local `data/` ignore rule. The preceding commit records the missing-file CLI change.
- [PROVED: Lean 4] Lean 4.37.0-rc2 completed all 107 build jobs including `Audit.lean`. The three new tactic theorems `rintroProdRecSound`, `rintroAndRecSound` and `substFactTransportSound` and the four CLI declarations have no axiom dependencies.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 used the finite bounds in the corresponding `specs/tla/*.cfg` files. All 17 checks passed and their mutants failed as expected. Distinct states / total states / diameter were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified the deterministic emission with SHA-256 `f63c9f80d066b1c099401e8ba497b977d416620bed58733ada2a06ea86a76bc0`. Stage 1, 2 and 3 MLIR matched byte for byte and the anti-quine check passed.
- [DIFF-TESTED: Lean 4] `make verify` passed in a checkout of the staged files. Lean accepted 115 positive fixtures and rejected 116 negative fixtures. Both native builds matched Lean on seven additional valid tactic examples and two invalid ones and passed all five missing-input cases. Optional tests requiring ignored `data/` fixtures did not run.

## 2026-12-28 - Read Lean NDJSON exports in TLean

- Commit scope covers native file and stdin dispatch, versioned records, declaration checks, numeric literals, the typed lowering and provenance, tests and documentation. Legacy text still uses the previous export command. No version change.
- [PROVED: Lean 4] Lean 4.37.0-rc2 built all 115 jobs, including `Audit.lean`. The audit covered 530 kernel, 1,162 frontend, 1,184 metatheory, 1,348 lowering and 77 stdlib boundary declarations. Kernel, frontend and pure lowering used zero axioms. The audit found zero unsafe declarations. Proofs cover selected mappings, sticky failure, the decimal cutoff and identity, positivity modes and equal universe valuations under two bounds. The traceability matrix identifies the claims and the lowered cases.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed all 18 finite configurations and caught their mutants. Bounds follow the corresponding specs/tla/*.cfg files. NDJsonStream used MaxLines=5, MaxExpr=2 and ClearOnSuccess=FALSE. Setting ClearOnSuccess=TRUE violated Acceptance at 57 distinct / 156 total / depth 7. Distinct states / total states / diameter were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 54/162/7.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified and compiled the deterministic IR. Stage 1, 2 and 3 MLIR matched byte for byte at SHA-256 `a55317946f99d376ba2d563db73dfa560904115182e164bd038048b3ac2d9c77`. The self-host mutation check passed.
- [DIFF-TESTED: Lean 4] `make verify` passed on the staged project. Official Lean accepted 115 positive fixtures and rejected 116 negative fixtures. Both native stages checked 33 accepted and 47 rejected NDJSON fixtures through files and stdin. Both matched Doppio on eight separate 3.1 numeral cases. The native checker matched the expected outcomes on 48 legacy exports. The Stage 0 reference accepted `reject_def_oob.export`, whose name 2,200,000 exceeds the native limit. A complete `Init.Prelude` export still fails at `USize.size_eq` on both 3.1 and 3.2.

## 2026-12-28 - Compare the TLean and Doppio export checkers

- Commit scope covers the benchmark report, the 24-file manifest, raw observations, summary and fixture, timing and reporting scripts. The comparison used TLean dcd3e0d and Doppio 83734e6 on the same x86-64 Linux guest under QEMU 10.2.1 TCG.
- [PROVED: Lean 4] The repeated build and `Audit.lean` check on Lean 4.37.0-rc2 passed. Kernel, frontend and pure lowering declarations used zero axioms. This commit changes only measurement tools, documentation and results.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed the 18 finite configurations in `specs/tla/*.cfg` and caught their mutants. NDJsonStream used MaxLines=5 and MaxExpr=2. Its ClearOnSuccess mutant violated Acceptance at 57/156/7. Distinct states / total states / diameter were KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 54/162/7.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verification and Stage 1, 2 and 3 parity passed with unchanged MLIR SHA-256 `a55317946f99d376ba2d563db73dfa560904115182e164bd038048b3ac2d9c77`. The benchmark used a static Linux build of the same verified LLVM IR.
- [DIFF-TESTED: Lean 4] `make verify` passed. The corpus used Lean 4.37.0-rc2 and 4.38.0-rc1. The checkers agreed on 22 of 24 inputs. Both rejected all four invalid files. Doppio accepted both complete Prelude exports and TLean stopped at `USize.size_eq`. Both TLean stages reproduced every timed verdict with file and stdin input. Verified all 96 warm-up and 576 measured launches and recomputed the report from the raw CSV. Doppio ran faster in 202 of 216 pairs accepted by both checkers. The median per-file TLean/Doppio ratio was 1.93 under emulation. These timings include process startup.

## 2026-12-29 - Reduce NDJSON I/O and sparse heap costs

- Buffer file reads, compare complete name components, limit sparse memo table writes and request base pages on Linux. Extend the provenance path table and synchronize version 0.1.7.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 530 Kernel (0 axioms), 1175 Frontend (0 axioms), 1192 Metatheory, 1351 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). ndPageRange, ndPageAligned, ndReadNext and ndReadEnd cover alignment and abstract read steps. NDJsonBuffer bounds use 7 input bytes and 3 bytes per read.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 54/162/7, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 57/156/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `af0b7b6ea9b653d69f106c0eb8bf0936bee6af59a9d682a1492de8f23061bc55`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. File and stdin checks include 64 KiB boundaries, a split UTF-8 character, a malformed tail, hash bucket collisions and a repeated name. Both complete Prelude streams still stop at USize.size_eq in this commit.

## 2026-12-29 - Check exported arithmetic equations and reduce large naturals

- Validate the Bool constructors, primitive operation types, dependencies and defining equations on open terms. Add bounded decimal successor, addition, multiplication, power and comparison for checked NDJSON declarations.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 538 Kernel (0 axioms), 1175 Frontend (0 axioms), 1202 Metatheory, 1351 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). The registered operation theorems show uniqueness under the checked equations. Decimal lemmas prove the column formula, carry bounds, positional step and power recurrence.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 54/162/7, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 57/156/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `126b974c2efe738c86470b2d5ae4605c1caccba8077d13b3a4127f8d367d2ca1`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted the new arithmetic fixtures and rejected the mutated results. Renamed functions kept their original behavior. The two complete Prelude files advanced from USize.size_eq to BitVec.noConfusion.

## 2026-12-29 - Normalize small impredicative domains and nested successors

- Cancel paired successor offsets within a larger bound and reduce imax 1 u for both zero and positive universes.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 542 Kernel (0 axioms), 1175 Frontend (0 axioms), 1204 Metatheory, 1351 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). eval_covers and eval_normalize prove the updated rules for all level assignments. imaxOneValuation and summandSuccessor check the specific identities.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 54/162/7, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 57/156/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `aec14c76c07d7fc7966d67aa9df3b1920608869010226f7f683b14cb73d9102b`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted Fin.noConfusion, BitVec.noConfusion, List.below and two direct universe tests. Raising the domain in impredDomain was rejected. Both full Prelude files advanced to BitVec.decEq._proof_1.

## 2026-12-29 - Check NDJSON logical primitives and reduce neutral structures

- Validate the four quotient kinds and the three standard logical signatures. Quarantine a declared placeholder and reject every reference. Reduce a neutral structure major through checked field projections. Model placeholder records in NDJsonStream with MaxLines=5 and MaxExpr=2.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 545 Kernel (0 axioms), 1186 Frontend (0 axioms), 1213 Metatheory, 1352 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). Checked binder shapes, minor selection, field order and eligibility for structure expansion.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 72/224/7, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 77/215/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `7e94ddb8a9435157cb4bc1a404d6675af7423fa41ffe46471612ca1bec106c10`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted product elimination, BitVec.decEq._proof_1, quotient applications and the standard primitives. They rejected swapped kinds, altered types, unsafe flags, renamed prerequisites and all marker-use controls. Both full Prelude exports next stopped at DecidableRel.

## 2026-12-29 - Normalize impredicative maxima with positive composite bounds

- Recognize a positive maximum on the right of imax with the existing constructive bound checker. Keep zero and unknown bounds separate.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 545 Kernel (0 axioms), 1186 Frontend (0 axioms), 1213 Metatheory, 1352 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). Extended eval_normalize with the valuation argument for a positive composite right operand.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 72/224/7, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 77/215/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `03fb9a43cd0303e4b6877d4c5efff0a7d2fc597f406899f1e8c3a0de42537b22`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both native stages accepted the official DecidableRel export and rejected the raised-domain control. Both complete Prelude files reached Nat.modCore_lt.

## 2026-12-29 - Preserve opaque heads and compare partially reduced applications

- Require a present value before delta reduction. Generate a separate targeted weak head reducer with a call-local stop parameter and contract immediate beta redexes before comparing functions.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 548 Kernel (0 axioms), 1186 Frontend (0 axioms), 1219 Metatheory, 1354 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). Proved that a constant without a body stays folded, targeted results do not qualify for the WHNF cache, and head alignment still requires conversion.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 72/224/7, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 77/215/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `f0a825006cfab468b78b1e502ff7069e8412e395af83022ba209ddba6c902fd8`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted Nat.modCore_lt, proofParameter and distinctSeals. They rejected distinct_opaque, a mismatched Eq.refl argument that the earlier build accepted. The complete 3.1 Prelude reached Lean.Syntax and 3.2 reached Quot.

## 2026-12-29 - Check exported strings, byte arrays and versioned quotient universes

- Build the ordinary constructor expansion for each decoded literal and check its type. Compare decoded values directly, including the type and full length. Update 3.2 quotient universes and certify subtraction from predecessor and subtraction equations.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 548 Kernel (0 axioms), 1192 Frontend (0 axioms), 1227 Metatheory, 1354 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). Proved the list order, payload equality, hexadecimal byte bounds and uniqueness, quotient level formulas and subtraction characterization.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 72/224/7, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 77/215/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `939274a69569b30257c5a2c0b205e65c7480d70f9e602b451b84bfe1634ff9c4`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted fresh Unicode, empty string, string comparison and truncated subtraction exports, plus 4.38.0-rc1 fixtures for Quot.sound and bytes 00ff04. They rejected an altered scalar or byte, odd-length and noncanonical hex, and changed quotient result sorts. Both complete Prelude exports reached Lean.Syntax.

## 2026-12-29 - Check mutual data and nested List and Array recursors as a group

- Stage nonindexed inductive headers, check positivity across members, validate shared signatures and typed constructor equations, and publish all rules together. Track the parameter count of the major separately. Repartition the 1 GiB self-host buffer for the larger evaluator workload.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 556 Kernel (0 axioms), 1192 Frontend (0 axioms), 1240 Metatheory, 1361 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). Theorems cover header identity, variance conditions, motive and minor positions, pending versus ready rule columns and disjoint evaluator storage.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `aa521eff37504d895496a2122e3d0bb5057785bacb5cf96762ec54501914f16b`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted Tree, Grove, GroveA and their computations, and Lean.Syntax.getHeadInfo?. They rejected changed group names, rule bodies, fields, universes, counts and computed results. Both complete Prelude probes now reach Trans.noConfusion.

## 2026-12-29 - Bound both arguments of impredicative universe maxima

- Compare aligned imax operands using monotonicity and require both directions of the final comparison. Refresh the two exact Level.olean count assertions for the extra compiled pattern match.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 565 Kernel (0 axioms), 1192 Frontend (0 axioms), 1241 Metatheory, 1361 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). The valuation proof covers zero and positive right operands. The lowering theorem checks the short-circuit branch.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `39a1ff1f668d60adb43b6dbf325e84e0fd060f18c9418e65aeefb100e8fc37b7`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages passed groupedImp and Trans.noConfusion and rejected the changed domain and zero condition. Stage 1 accepted all 20 valid benchmark exports, including both complete Init.Prelude versions, and rejected all four altered proofs.

## 2026-12-29 - Store scope and constant bounds in the expression live word

- Store the 32-bit loose-variable bound and the constant certificate in the existing allocation word. Copy both with a retained expression. Keep unknown summaries on the recursive path.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 566 Kernel (0 axioms), 1192 Frontend (0 axioms), 1242 Metatheory, 1355 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). Theorems cover scope preservation, lossless field reads, the live bit, the slot bounds and zero-filled entries.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance. NDJsonBuffer DropLast 11/11/2 violated NoByteLost. DeclRetention at N = 3 caught DropScope 3089/3089/7 and DropBelow 3091/3091/7.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `cc7fcb259251257e966f21961b30da637d9c347a93c039c46d92fdf9931e2eee`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted the substitution through 17 binders, rejected the neighboring variable and passed the NDJSON controls. Both full Prelude files still pass.

## 2026-12-29 - Decode compact export expressions without a JSON node tree

- Recognize exact app, constant and binder spellings, with complete byte consumption, dense indices and bounds on every reference. Route every match through the shared token checker and every miss through the unchanged general reader.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 566 Kernel (0 axioms), 1197 Frontend (0 axioms), 1248 Metatheory, 1355 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). Theorems cover token order, scope of references, digit bounds and fixed row capacity.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `28d6f289ceedf00e3b812835b82ab5e30e51c1accde57e981949e95de7daf8f0`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted compact, spaced, reordered and escaped copies of the same DAG, rejected self-references and malformed fields, and passed all NDJSON comparisons. Both Prelude versions passed on stage 1.

## 2026-12-29 - Instantiate checked application arguments in one traversal

- Check each dependent application domain against the inferred argument type. Substitute a prefix of up to 32 arguments in one walk and discharge pending arguments before exposing the next function type.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 574 Kernel (0 axioms), 1197 Frontend (0 axioms), 1258 Metatheory, 1356 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). spineSerial proves simultaneous substitution equals the sequence of individual substitutions. Further proofs cover lookup, lifting, domain checking and the cache key.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 19 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `7fb64299efa19ebd1d9da0ed73d866cdbf854a5f0e7e6cd046388a152ed05da1`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages passed dependentArgs, revealedTail and splitArgs and rejected wrong_ignored and wrong_split. Both full Prelude files passed. A separate sibling-context probe reproduced an existing conversion-cache false acceptance on this build and its parent. A context-key correction is pending.

## 2026-12-29 - Isolate conversion and stream type caches by binder identity

- Replace the depth-only conversion key with generation and a fresh stamp for each pushed binder. Restore parent stamps on pop and disable open hits on saturation. Keep nonstream open comparisons uncached. A fresh stream uses the root stamp for certified closed types.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 579 Kernel (0 axioms), 1197 Frontend (0 axioms), 1265 Metatheory, 1358 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). Key uniqueness, saturation, bounds and the closed-root identity are checked. ConversionContext uses MaxDepth = 2, MaxPushes = 5 and Limit = 4.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `901688ce9aed0d56f330d288644e9cbf5f5aeb0dca4e8167ccd7027d7ba8e9cd`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Three valid sibling scopes pass. Both stages and Doppio reject the altered natural equality after a proof equality and in isolation. Both complete Prelude exports pass on Stage 1.

## 2026-12-29 - Reduce visible lambda telescopes in one substitution

- Reuse the checked spine substitution on up to 32 consecutive lambdas. Return a neutral variable or data head unchanged. Fall back to ordinary weak head reduction on a hidden binder.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 603 Kernel (0 axioms), 1197 Frontend (0 axioms), 1268 Metatheory, 1358 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). A successful batch agrees with sequential beta reductions. Neutral spines are stable under the stated head and computation hypotheses.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `c7b5ff69766b5e612ec007f8bb120410e168b0b4086a2b85ee06f44d2450d8ce`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. New direct and scoped beta examples pass. Both stages reject a changed argument in each example. Both Prelude files pass on Stage 1. In six paired arm64 runs the 4.37 Prelude median fell from 131.15 ms to 87.58 ms relative to 089bf41. This measurement compares TLean builds only.

## 2026-12-29 - Normalize universe offsets and check deeper exported definitions

- Expose each maximum summand when comparing offsets. Collapse trivial imax nodes during inference. Restore the outer successor for surface Type parameter matching. Use 512 steps for both export declaration inference and scope. Refresh the exact Level.olean declaration inventory.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 612 Kernel (0 axioms), 1197 Frontend (0 axioms), 1281 Metatheory, 1359 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). Both successor transformations preserve valuation. The specialized function sorts agree with normalization.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `c911a93fae1cbb9acafe924f849ffd05fc464b138aae2a659904b71024f2c09f`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Two complete Prelude exports and 16 of 18 further Lean modules pass. Both String.Basic modules still stop at UInt8.size_dvd_usizeSize. Doppio accepted all 18 modules. Both stages reject a missing universe summand and a deep unbound variable. The first export fix broke the surface level_spines fixture. Both surface variants now pass.

## 2026-12-29 - Check division and remainder recursion before numeric reduction

- Verify the five worker binders and both branches of each Boolean guard on fresh variables. Check the recursive decrement with the actual proof argument and check the public remainder wrapper. Activate word operations only on success.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 617 Kernel (0 axioms), 1197 Frontend (0 axioms), 1285 Metatheory, 1359 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). The equations determine the quotient and remainder by induction on the worker counter. Proof argument independence and dependent Boolean case analysis are checked.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `78d8f09e01efc241f97056f4290c2d152a7e1aea351c7da0717d94976af63d6d`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages check ten division and remainder examples and reject two changed results, two changed definitions and two changed workers. Stage 1 also accepted all ten Lean 4.38 exports and all 24 extra exports accepted by Doppio. Doppio rejected both incorrect numbers and both changed definitions. Arithmetic beyond word size remains a separate task.

## 2026-12-29 - Reduce natural subtraction and division across the word boundary

- Use a separate decimal remainder buffer, bounded quotient digits and in-place subtraction. Preserve truncated subtraction and the Lean zero-divisor conventions.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 619 Kernel (0 axioms), 1197 Frontend (0 axioms), 1290 Metatheory, 1361 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). The proofs cover digit bounds, borrow, the division invariant, quotient and remainder uniqueness, and the remainder buffer boundary.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `71aa2569ce9fad7e465da2cdba758552e939091870e7c2aab06fc9c22c22b133`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted eight wide arithmetic exports and UInt8.size_dvd_usizeSize and rejected all eight incorrect result literals. Stage 1 also accepted all eight Lean 4.38 cases. Of 42 larger Init exports, 26 passed. Five other distinct declarations remain across both versions.

## 2026-12-29 - Reject incomplete self-host emission before opening the output

- Require the evaluator error flag to be clear in addition to a string result. Test a non-string interpolation in a temporary copy during the anti-quine gate.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 619 Kernel (0 axioms), 1197 Frontend (0 axioms), 1291 Metatheory, 1362 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). selfHostEmissionGuard characterizes the conjunction of the value tag and clear error flag.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. SelfHostSafety_Mutant 13/17/7 violated BootstrapFixedPoint. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `e2354a90626eb3ee99f00f7318fcd2f80fee2dac7fdfa6619a35e8e4bc6b6d02`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. The unchanged source reproduced the emitter output. Before the fix the damaged source emitted an incomplete file with exit 0. After the fix both native stages return 1 and leave the destination absent.

## 2026-12-29 - Compare neutral values of checked zero-field structures

- Use the verified structure and constructor metadata to require full parameter application, zero fields and matching types. Compare two neutral terms without relying on a constructor at either head.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 620 Kernel (0 axioms), 1197 Frontend (0 axioms), 1293 Metatheory, 1362 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). emptyStructEta follows from unique expansion and uniqueInhabitantGuard requires type conversion. The kernel audit rejects wildcard elimination that introduces classical dependencies.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `0337ae7e4df09b41e2f1f2c2ebf8ca70e567558a506dc57f367f7b20751ede48`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accept PUnit.ext_iff, a parametric marker and the polymorphic empty structure. Both reject the corresponding equality between unrelated variables of an enumeration or data record. Stage 1 accepted the two full Init.Data.List.Lemmas exports, bringing the larger comparison to 28 of the 42 accepted by Doppio.

## 2026-12-29 - Batch type recovery and isolate its cache by expression scope

- Substitute up to 32 arguments when recovering the type of an already typed term. Use a packed epoch and expression index in the recovery cache in addition to the generation. Keep this cache separate from checked inference.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 622 Kernel (0 axioms), 1197 Frontend (0 axioms), 1295 Metatheory, 1362 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). recoveryCodomain proves equivalence with serial substitution. recoveryKeyExact proves key uniqueness for in-bounds expressions.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `c6ca0147ec3936b55fbe645826f88b4f57af6a9b55af5acf3ac53f27ad3a2906`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages passed the dependent telescope and hidden function cases and rejected the two mutated data equalities. All eight individual 3.1 and 3.2 cases passed on Stage 1. In six alternating native runs, median Int.emod_add_mul_ediv time changed from 985 ms to 753 ms, Prelude from 79.1 to 79.6 ms and Steps5000 from 16.3 to 17.0 ms.

## 2026-12-29 - Compare complete applications before unfolding distinct partial functions

- For distinct nonzero heads in an export, try the checked reduction on the entire application before comparing proper prefixes. Permit 512 steps on a reduction path. Keep the source checker budget intact.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 625 Kernel (0 axioms), 1197 Frontend (0 axioms), 1298 Metatheory, 1362 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). wholeApplicationEvidence and differentHeadsRequireConversion restrict successful comparisons to conversion evidence, and streamHeadBudget fixes both limits.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `03758899d3e50e30a20a75894a4d328cd94549d529378863be806f690531c790`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages passed Int.emod_add_mul_ediv, Fin.reverseInduction and Nat.mul_lt_mul_left. The integer proof used 344,444 expression allocations instead of 6,946,234. Stage 1 accepted 36 of 42 larger exports. The separate 492-file Lean Kernel Arena run accepted 195 of 258 positive cases, accepted 41 of 234 negative cases incorrectly, and hit five 15-second timeouts. These include failures of the existing inductive checks. Parity is incomplete.

## 2026-12-29 - Validate the constructor equations of single inductive recursors

- Require the primary recursor name, the correct minor and all field arguments. Check each recursive application against its field, local telescope, indices and shared prefix. Permit field domains to reduce transparent wrappers.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 630 Kernel (0 axioms), 1197 Frontend (0 axioms), 1303 Metatheory, 1362 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). `primaryRecursorChecked`, `ruleSpineChecked`, `ruleMajorIsField`, `ruleDomainKeepsEarlier` and `ruleDomainLowering` cover the name relation, binder arithmetic and domain lifting.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `fc8614a9488bda265bfb70f4e4abd90d75a933a2d371ddfe10070829e2d8cba3`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages rejected a renamed recursor, an ignored field and a recursive call on a constant. Both Prelude exports and 36/42 larger module exports passed. The focused Arena run rejected four previously accepted invalid recursors.

## 2026-12-29 - Check inductive elimination and projection permissions in NDJSON

- Validate requested projections, eta, impredicativity, K, large elimination, motive sort and universe parameters for single inductives. Use registered eta constructors for stream conversion. Support eligible 3.2 proposition majors.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 636 Kernel (0 axioms), 1197 Frontend (0 axioms), 1309 Metatheory, 1362 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). `featuresK`, `featuresEta`, `featuresLarge`, `impredicativeInProp`, `streamEtaLowering` and `levelOfMotiveLowering` cover the eligibility conditions and the separate eta gate.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `e0d5b02641ed14520ccb46197e33ebb60c5dffd8bb01850cd4c3471cacb8641d`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages passed the new positive and negative capability tests and both Prelude exports passed. Compared with 81ec303 the 435-file focused Arena run corrected 33 invalid and two valid outcomes with no regressions.

## 2026-12-29 - Check constructor field universes and split unresolved imax bounds

- Check each field in its open telescope, bound its universe, validate result levels and parameters, and test direct indices in legacy large elimination. Try both zero and successor specializations for a stuck imax. Restrict the new conversion path to 3.2.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 650 Kernel (0 axioms), 1197 Frontend (0 axioms), 1320 Metatheory, 1363 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). `eval_specialize`, `eval_casesLE`, `fieldUniverseBound`, `constructorParamInScope` and `guardCaseLowering` establish the branch rule, field bound and binder arithmetic.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `cd996c2b8cb0cdc15dc8df9aefba450cef166557eac78189e98698faf1dfbdab`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Official Lean readModuleData reported 125 Level constants with 104 definitions and no axioms. Both stages checked these counts, accepted Guards38 and rejected the zero-case, successor-case, legacy and lowered-universe mutations. The full 492-file Arena run accepted 206/258 valid files, rejected 233/234 invalid files and timed out on one of each at 25 seconds.

## 2026-12-29 - Reduce wide Nat recursor majors and bounded power remainders

- Reconstruct the exact predecessor of a wide natural at recursor demand. Evaluate zero and one powers directly. Use repeated squaring for a checked power followed by a checked remainder with a divisor in 1 through 2^32.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 654 Kernel (0 axioms), 1197 Frontend (0 axioms), 1328 Metatheory, 1363 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). `wideMajorExact`, `smallBasePowerExact`, `residueStepPreserves`, `residueFactorFits`, `residueStartLowering` and `residueEndLowering` cover the predecessor and the loop invariant.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `bfe5fd80dcb22ff063af1c9cb9875d5b89b37e660e677f5f6d14b405a32d510c`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages passed eleven arithmetic examples and rejected nine altered right sides. The focused Arena run recovered four more valid exports, including 2^8388610 modulo 3. The expanded module run accepted 40/42 across 4.37 and 4.38.

## 2026-12-29 - Check K majors and missing eta arguments in export conversion

- Register K constructors after checking the single inductive block. Verify all instantiated indices, enter missing constructor and recursor arguments with fresh stamps, and compare units under binders. Memoize only monomorphic closed unit-like families.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 663 Kernel (0 axioms), 1197 Frontend (0 axioms), 1334 Metatheory, 1363 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). `allFieldsUnique`, `cacheUniqueClosed`, `kMajorPremises`, `etaBindsRemaining`, `openEtaLowering` and `etaResultLowering` cover the field, binder and conversion conditions.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 20 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `ce2611dfa46d8595fa36809502324c6e961caf98ac363bb9c65886663f0a94af`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted Eta38 and rejected disabled-eta and changed-result variants. The 435-file focused Arena run recovered nine valid cases without new failures. The separate 22-level nested unit-like case passed.

## 2026-12-29 - Allocate the sparse export heap privately on Linux

- Reserve zero-filled address space on Linux without charging unused columns to the swap budget. Keep the zero-filled allocator on other systems. Return 2 for failed allocations and releases. Add ExportLower and the one-stream heap protocol to the provenance gate.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 663 Kernel (0 axioms), 1201 Frontend (0 axioms), 1339 Metatheory, 1365 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). `ndMappingFailures`, `ndHeapAccept`, `ndHeapPreservesVerdict`, `exportHeapFlagsLowering` and `exportMappingLowering` cover address checks, protection flags and status propagation.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 21 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12, ExportHeap 11/18/4. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `2b9da885c0439198fd8acb953b4161cf12f7f5d48961a51d448ab4114f7d30af`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both bootstrap stages passed the NDJSON suite. Two static x86-64 Linux builds matched at SHA-256 `e6848561efeac04486d025e92afd1f936ac9df6d1e45b70e05c76a878ea19be4`. The executable checked Init.Prelude on an 8 GiB guest. A separate Linux system VM with a 1 GiB address limit returned 2 for that valid file.

## 2026-12-29 - Check anonymous names and mutual projections in NDJSON exports

- Reserve the highest symbol slot only when the export uses an anonymous symbol. Validate projection requests against the members of a mutual group independently of eta.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 663 Kernel (0 axioms), 1205 Frontend (0 axioms), 1344 Metatheory, 1365 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). `ndAnonDistinct`, `ndAnonRoom`, `ndGroupProjectsOnly`, `exportAnonLowering` and `exportProjectionLowering` cover the symbol and projection constraints.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 21 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12, ExportHeap 11/18/4. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `6895df34cb2dd00f1d57572598406d2f5ace91560325655f712aeb7e0bea4ccb`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted the Lean 4.38 Group38 fixture through file and stdin, and rejected a duplicate declaration, a changed anonymous value and both invalid projection controls. In 435 local Arena tests, two more valid files passed and all 221 invalid files were rejected.

## 2026-12-29 - Recheck transparent field applications for strict positivity

- Allow a changed weak head of a field application to be checked again in field mode. Keep constructor results, negative domains and ordinary application arguments in their original modes. Expose the field result when checking recursive equations and indices.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 665 Kernel (0 axioms), 1205 Frontend (0 axioms), 1348 Metatheory, 1365 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). `retryOnlyField`, `retryStillPositive`, `rejectHiddenNegativeDomain` and `fieldRetryLowering` cover the retry and the exposed domain check.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 21 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 278/419/12, ExportHeap 11/18/4. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast 11/11/2 violated NoByteLost.
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `6dddb43e3964e1129944ce8a7757c483ff44bb920d48d16e59a153dadfca252f`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted the direct and function fields of AliasCtor and rejected negative_alias. Official Lean rejected the matching negative source. The focused Arena run accepted 203 of 214 valid inputs and rejected all 221 invalid inputs. The two-version module run accepted 40 of 42 exports. Both remaining rejections were at UInt8.not_neg_one in Init.Data.String.Basic.

## 2026-12-29 - Copy newline-free export bytes in bounded batches

- Batch eight bytes using byte-aligned loads and stores. Leave the final byte of a file block and all newlines to the scalar reader. Extend the buffer model to 0 to 10 bytes, blocks of 1 to 9 bytes and both transfer widths.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 665 Kernel (0 axioms), 1211 Frontend (0 axioms), 1353 Metatheory, 1365 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). `ndAnyLF_eq`, `ndBatchBounds`, `ndBatchPreserves`, `batchBytesLowering` and `batchStorageLowering` cover byte equality, room, order and disjoint storage.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 21 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `2cbddf0e3f7e62abeac668e7581fe898b860e38430921742aac4952eddab5fb8`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted every newline lane and rejected every split key through file and stdin. All 435 focused Arena verdicts matched the previous build. Nine alternating native samples reduced median elapsed times from 61.81 to 53.20 ms on Init.Prelude and from 20.71 to 13.79 ms on Steps5000.

## 2026-12-29 - Track incomplete reductions and verify natural shift equations

- Tag incomplete heads and failed comparisons with the exact budget. Raise the stream head budget to 1,024. Keep unrepresentable closed powers folded. Check the base and successor equations of natural shifts before using their numeric reductions. Include HeadBudget in both emitters and the provenance gate.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 675 Kernel (0 axioms), 1211 Frontend (0 axioms), 1368 Metatheory, 1369 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). The proofs include boundedHeadMatch, headMemoWordLowering, shiftEquationsExact and decimalShiftLimitLowering.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 22 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `1014af821a47461951930dd1824c01b9963f4c2b122a5b5c5de2854c0edf3b32`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both native stages accepted the UInt8 complement and six shift exports. They rejected altered shift bodies, changed results and the oversized false power through file and stdin.

## 2026-12-29 - Compare word literals with natural constructors by predecessor

- Match the registered zero or successor with an empty universe list before comparing a word literal to a constructor. Recur on its strictly smaller predecessor. Avoid rebuilding a successor that folds back into the original literal.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 677 Kernel (0 axioms), 1211 Frontend (0 axioms), 1373 Metatheory, 1370 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). literalConstructorLowering links the typed comparison operations to the kernel specification. zeroConstructorChecked, successorConstructorChecked and predecessorCongruence establish their obligations.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 22 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `a51a09c189f1b40a428dd7edf355092d87ee882ddf500a3a59ec1c9e1e44861c`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages checked constructor comparisons in both directions, rejected the four altered results and accepted the four-byte decoding theorem. The 435 focused Arena cases retained all verdicts.

## 2026-12-29 - Compare constant application prefixes by congruence

- Avoid speculative unfolding of a partially applied function when both applications have the same constant head. Check corresponding arguments and the heads, then use full application reduction on a miss.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 712 Kernel (0 axioms), 1211 Frontend (0 axioms), 1376 Metatheory, 1370 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). prefixCongruence requires evidence for both the prefix and each corresponding argument. prefixLowering and prefixLeafLowering cover the recursive and leaf cases.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 22 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `554fe2d5eab243558df8f9ae9149b829e3d5b8ee92035b42dfc7da5ebfd17804`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. The Int32 width proof and equalPrefix passed on both native stages. The altered first argument failed. The 435 focused Arena verdicts were unchanged.

## 2026-12-29 - Match recursors after reducing the function

- Pass the reduced function applied to the original argument into both ordinary and targeted recursor reduction. Keep the same application on a miss.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 712 Kernel (0 axioms), 1211 Frontend (0 axioms), 1378 Metatheory, 1370 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). exposedRecursorLowering and exposedRecursorMiss follow the weak head rule in Kernel/Reduce.lean.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 22 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `7a7207b5ca9c2685b5fa0ef094388f5850a89158b1c3297404eddc87e8d350a5`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. The native stages accepted nextAtTwo, nextOpen and the exported linear expression conversion and rejected wrong_nextAtTwo. Both full Init files reached expression index 2097151.

## 2026-12-29 - Expand the stream expression table and check decimal indices

- Use a separate map for up to 134217727 expression entries. Keep the compact scanner sentinel out of range. Reject oversized legacy indices without aliasing the last entry, and allow a full word in natural literals and numeric names.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 712 Kernel (0 axioms), 1215 Frontend (0 axioms), 1387 Metatheory, 1369 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). expressionMapLayout, expressionMapLowering, ndCompactSentinel, ndCompactDigitBound, legacyPayloadLowering, legacyDigitLowering and legacyDigitFits cover the layout and bounds.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 22 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `7c9b0aa7c1a11894a2d4dd1890cf19902902e026dd8ca1b4479ca7104e6a51af`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages passed the stream crossing 2^21 entries, the last sparse ID, an official live export and the word payload tests. Both rejected missing, duplicate and oversized IDs and overflowing words. Both Init streams advanced past the former limit to the Char ordinal proof.

## 2026-12-29 - Compare selected branches without unfolding their values

- Keep a bare target or the head of an application folded while reducing the opposite branch. Compare all levels or check the whole application. Defer congruence for constant functions with a closed body.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 725 Kernel (0 axioms), 1215 Frontend (0 axioms), 1395 Metatheory, 1369 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). heldConstantNeedsCheck, seekDeltaLowering, seekThroughBindingLowering and discardedArgumentConversion cover the search guards.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 22 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `af3cfe95cf9fadecb8a26c739febea9d4b980287a31ec2cc06e3955d3065e4f2`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted the two selections, recursor agreement, foldValues and dropInput. Both rejected the changed outcomes, wrong fold argument and ill-typed discarded argument. The native checker completed the valid Arena discarded input, selected branch and list fold. The 435 focused verdicts stayed unchanged.

## 2026-12-29 - Reuse live nodes during reduction

- Use complete payload and frontier checks for application, natural reduction and recursor nodes. Share immutable argument cells. Add the cell constructor to the iota evaluator environment.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 727 Kernel (0 axioms), 1215 Frontend (0 axioms), 1397 Metatheory, 1369 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). reduceNodeLowering and ruleSpineLowering show that a hit preserves the decoded node or the rule's remaining arguments. eval_tlean_k_reduce_rec_iota passed with the same call depth and expected result.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 22 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `55a51dd67baf26ab57ccbe96039f0401ef9cabad4d26fe895ad031a1eeddccb4`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages passed the positive and negative stream cases. The isolated UTF-8 export used 151 MB peak RSS and the 435 focused verdicts stayed unchanged. The isolated ordinal export still timed out at 30 seconds.

## 2026-12-29 - Compare complete applications selected by iota

- Compare an application returned by a recursor rule with the other term when their heads agree. A matching head alone is insufficient for conversion.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 728 Kernel (0 axioms), 1215 Frontend (0 axioms), 1399 Metatheory, 1369 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). selectedApplicationLowering and selectedApplicationSound require ordinary conversion of the selected term.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 22 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `077a5f7450a02c9c187d1a4b130422fb07ecd907e169974b6505ebb198c8be77`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted chosenPair and rejected its argument swap. The isolated ordinal proof completed in 0.42 seconds. Full Init advanced to line 3004239 in 3.1 and 3154898 in 3.2. The 3.1 stream exhausted its expression arena.

## 2026-12-29 - Compare nested natural offsets without forcing the common base

- After exposing the registered Nat.add, compare concrete right offsets of identical bases. Check both orientations, the exact argument nodes, and overflow before accepting.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 729 Kernel (0 axioms), 1215 Frontend (0 axioms), 1401 Metatheory, 1369 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). offsetPairLowering proves the unsigned bound. offsetPairConversion equates the corresponding iterations of successor.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 22 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `e78efe0b40b28f49b7d7bf27629a0a0f8d23116922c28ec934d7cddfac71b411`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages checked raw and overloaded additions and folded list addition. Wrong offsets and wrapping were rejected. Arena's valid list-sum fallback completed in 0.04 seconds and the 435 focused verdicts were unchanged.

## 2026-12-29 - Reclaim temporary expressions after stream declarations

- Rewind only the expression suffix of a successful check with both retained roots below its mark. Advance the conversion generation and issue closed and open type stamps from the same monotone supply.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 730 Kernel (0 axioms), 1218 Frontend (0 axioms), 1405 Metatheory, 1369 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). retainedStreamRoots, releasePreservesStreamInput, releaseStreamTypeStamp and streamStampLowering cover retention and type memo freshness.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 23 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, StreamRelease 317/874/15, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. StreamRelease ReuseBinder=TRUE (Mark=3, Limit=4, Rounds=3) 51/105/7 violated NoReleasedHit. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `2be9e054d8c6bfc84e904c28c40d621f368bc166911d1e1d5655608fd2f59dfc`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted scratchUse after multiple releases and rejected its changed final proof. The focused Arena verdicts stayed unchanged. The isolated UTF-8 proof used 91 MB, down from 151 MB.

## 2026-12-29 - Extend stream reduction through 64-bit complements

- Allow every positive weak head budget to use the existing completion tags. Raise the stream budget to 2048 and retain the source checker budget.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 730 Kernel (0 axioms), 1218 Frontend (0 axioms), 1406 Metatheory, 1369 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). positiveHeadCache, noTargetMemo and streamHeadBudget cover the lookup policy and stream limit.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 23 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, StreamRelease 317/874/15, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. StreamRelease ReuseBinder=TRUE (Mark=3, Limit=4, Rounds=3) 51/105/7 violated NoReleasedHit. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `063973bfd7ab10abf3f0397acc9797b573786347300012ca30cf876223fe6abe`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted UInt8.not_neg_one and UInt64.not_neg_one and rejected changing either result to one. The focused 435 Arena verdicts stayed unchanged.

## 2026-12-29 - Compare whole applications before mixed head prefixes

- When one stream application has a constant head and the other has no known constant, defer speculative prefix comparison. Keep full conversion and immediate beta reduction.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 730 Kernel (0 axioms), 1218 Frontend (0 axioms), 1407 Metatheory, 1369 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). distinctHeadsLowering and differentHeadsRequireConversion cover the mixed head case.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 23 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, StreamRelease 317/874/15, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. StreamRelease ReuseBinder=TRUE (Mark=3, Limit=4, Rounds=3) 51/105/7 violated NoReleasedHit. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `84a5904186a0ad084ec346639fdcfbd6f5c03a9bd203ced01a69d75503b070bc`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted the merge-sort equation and rejected the beta argument mutations. All 435 focused Arena outcomes were unchanged. The native build also checked the complete Lean 4.37 Init export (6888849 records). The Lean 4.38 Init export still rejected at record 3211053.

## 2026-12-29 - Share negative occurrence checks within a constructor

- Memoize successful negative traversals by visit, node and depth. Use stamped binders to infer constructor field sorts. A fresh visit separates different owners and groups.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 732 Kernel (0 axioms), 1218 Frontend (0 axioms), 1412 Metatheory, 1375 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). occurrenceKeyLowering, occurrenceVisitFresh, occurrenceReusePreserves, occurrenceTableLayout and fieldStampLowering check the keys, slot bounds and field context.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 23 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, StreamRelease 317/874/15, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. StreamRelease ReuseBinder=TRUE (Mark=3, Limit=4, Rounds=3) 51/105/7 violated NoReleasedHit. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `6505938ff2ef58dd701f1aaec7d00c09de69517e6252125024742a2057fc7f4b`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Official Lean built the 36-layer SharedDomain DAG. Both stages accepted it and rejected moving the family under a negative domain. All 435 focused Arena results remained unchanged. The nested family in shared-type-nested now reaches the higher-order recursive argument check, which still rejects it.

## 2026-12-29 - Expose paired lets before unfolding application heads

- Contract an immediate lambda opposite a let, then compare instantiated let bodies. Reuse an exact live bound variable outside a discharged spine.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 733 Kernel (0 axioms), 1218 Frontend (0 axioms), 1416 Metatheory, 1375 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). betaBeforeLet, compareLetBodiesLowering and compareLetBodiesEvidence relate the reduction order to substitution. spineOutsideReuse preserves the variable index.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 23 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, StreamRelease 317/874/15, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. StreamRelease ReuseBinder=TRUE (Mark=3, Limit=4, Rounds=3) 51/105/7 violated NoReleasedHit. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `2bd587947d8bf97f71ed489d041e1b97a13337cd03a3e8ce6f532b81eb3fe0ea`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted letPair and wrapLet and rejected argument changes. The native build accepted complete Init from Lean 4.37.0-rc2 (6888849 records, 67.93 s) and 4.38.0-rc1 (7368427 records, 69.85 s). Single local runs with other jobs active. All 435 focused Arena verdicts stayed unchanged.

## 2026-12-29 - Check local arguments of nested recursive fields

- Check the complete local telescope against the field domain and require the major to apply the field to its local arguments in order. Memoize exact comparisons by generation, expression pair and depth.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 735 Kernel (0 axioms), 1220 Frontend (0 axioms), 1420 Metatheory, 1379 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). lowerRecursiveFieldAt, lowerRecursiveFieldCall, exactSignatureReuse and exactSignatureLayout cover field bounds, evidence and memo reuse.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 23 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, StreamRelease 317/874/15, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. StreamRelease ReuseBinder=TRUE (Mark=3, Limit=4, Rounds=3) 51/105/7 violated NoReleasedHit. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `5f534731d606f5416993a78f60f4da60bac2a33b7aacd07023d02bee0d0067e7`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted BranchArrow and rejected repeating the first argument of its two-argument field. The native checker now accepts nested-pi-arg-nested and shared-type-nested, the latter in 0.09 s. The 221 focused invalid cases still rejected.

## 2026-12-29 - Preserve natural operations as conversion targets

- Prefer a registered natural operation as the first conversion target and retain reverse search. Avoid forcing the operands of a type class projection during head selection.
- [PROVED: Lean 4] Lean 4.37.0-rc2 and Audit.lean passed with 736 Kernel (0 axioms), 1220 Frontend (0 axioms), 1421 Metatheory, 1379 Codegen lowering (0 axioms), 78 Codegen stdlib-boundary (allowlist only, 0 unsafe). orderedSeekLowering proves the selected search order.
- [MODEL-CHECKED: IronTLA] IronTLA 1.0.8 passed 23 bounded models under their checked-in configurations and caught all mutants. Distinct/total/diameter for each model follows. KernelEnvLifecycle 4864/30017/17, ParallelTypeChecker 33/74/10, InductiveKernelSafety 60/131/10, ExprArenaSafety 22522/41847/10, DeclRetention 5632/6144/11, StringPool 199/443/13, ExtensionRegistry 15/61/4, InstanceHeadSafety 19/151/4, RewriteIsolation 102/174/5, BindingAlias 13/25/3, LevelListReuse 41/131/7, StreamRelease 317/874/15, HeadBudget 130/346/9, ConversionContext 253/706/12, TypeMemoLifetime 38/286/5, HoleContext 196/280/8, ExportCheckerSafety 668/1834/7, NativeKernelSafety 14580/59293/15, SelfHostSafety 34/61/12, ElaboratorSafety 5241/19544/17, NDJsonStream 96/280/8, NDJsonBuffer 1220/1893/14, ExportHeap 11/18/4. StreamRelease ReuseBinder=TRUE (Mark=3, Limit=4, Rounds=3) 51/105/7 violated NoReleasedHit. HeadBudget MarkHit=FALSE (Limit=2, MaxFuel=3) 91/143/7 violated PartialBudget. ExportHeap IgnoreFailure 2/2/2 violated CanRead. ConversionContext UseDepth 23/43/5 violated NoSiblingReuse. NDJsonStream ClearOnSuccess 96/244/7 violated Acceptance and NDJsonBuffer DropLast violated NoByteLost on the first refill (11 distinct, 78 total, truncated search).
- [VERIFIED-IR: LLVM 23] LLVM 23.1.7 verified both lowerings. Stages 1, 2 and 3 produced identical MLIR with SHA-256 `86aac738b2c9ac861e4a4be0bea5c8e7ee5664ada2018b4deccdd9d581446d38`. The anti-quine mutation failed as expected.
- [DIFF-TESTED: Lean 4] `make verify` passed. Both stages accepted foldedPrimitive and openPrimitive and rejected wrong_openPrimitive. The native checker accepted let-fold in 0.04 s with all 221 focused invalid inputs still rejected.
