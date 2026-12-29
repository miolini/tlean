# TitaniumLEAN Lessons Learned (`docs/LESSONS_LEARNED.md`)

> **Append-Only Rule**: Record root causes of review findings and the exact **mechanized prevention** added to prevent recurrence. Never leave a lesson as prose-only.

---

## Phase 1 Retrospective (2026-12-16)

1. **MLIR String Templates ("Spec-Washing")**
   - *Root Cause*: `MLIREmitter.lean` embedded raw MLIR text templates without a typed IR AST or semantic-preservation proof.
   - *Lean/IR Pitfall*: Raw text emission allows silent bugs (e.g., signed `slt` instead of unsigned `ult` on `Nat` capacity).
   - *Mechanized Prevention*: Typed `MLIR` AST + bounded-fuel semantics in `Titanium/Codegen/MLIR.lean`, lowering in `Lower.lean`, and `[PROVED: Lean 4]` preservation theorems in `Titanium/Metatheory/CodegenSoundness.lean`. Raw MLIR templates outside `MLIR.printModule` are banned in `AGENTS.md` Law 3.

2. **Opt-In `Audit.lean` & Multi-Arm Wildcard `Classical.choice` Leakage**
   - *Root Cause*: `Audit.lean` checked a hardcoded list of 17 symbols; meanwhile, multi-arm wildcard `match` patterns in Lean 4 (`| _, _ => false`) quietly leaked `Classical.choice` into `Level.mkMax` and `Level.normalize`.
   - *Mechanized Prevention*: `Audit.lean` now dynamically scans all `Titanium.*` declarations via `env.constants` with default-deny on uncategorized namespaces and 0-axiom enforcement on `Titanium.Kernel.*`. Use explicit nested constructor matches (no multi-arm wildcards) in constructive kernel code.

3. **Provenance Hash Drift (FNV-64 vs. SHA-256)**
   - *Root Cause*: `AGENTS.md` mandated SHA-256 in prose, but no script checked the emitted header against `shasum -a 256`.
   - *Mechanized Prevention*: Pure Lean 4 FIPS 180-4 SHA-256 (`Titanium/Codegen/SHA256.lean`) with runtime KAT self-test (`""`, `"abc"`), plus mechanical `Spec-SHA256` verification in `tests/run_diff_tests.sh`.

4. **Uncoupled Differential Testing & Prose-Only Anti-Vacuity**
   - *Root Cause*: `build/tlean` and Official `lean` ran separate checks, IronTLA `distinct states > 1` was only checked visually, and `lean`/`clang` warnings were not fatal.
   - *Mechanized Prevention*: `tests/run_diff_tests.sh` now parses IronTLA stdout to assert `distinct states > 1`, tests `build/tlean` CLI dispatch (`argc=1..5`), and enforces zero warnings (`-DwarningAsError=true` on `lean`, `-Werror` on `clang`).


## Phase 3 Retrospective (2026-12-16)

5. **Helper-Only Rules Not Wired Into Main Checker**
   - *Root Cause*: `isDefEqCtx`, `reduceRec`, and `reduceQuotLift` existed and had standalone unit theorems, while `inferType`, `checkDecl`, and `whnf` still bypassed them; `isStrictlyPositiveArg` also returned `true` on `.app`/`.lam`/`.letE` without checking nested negative occurrences.
   - *Mechanized Prevention*: Wired recursive `ctx`-aware `isDefEqCtx` via `kernelStep` into `inferType`/`checkDecl` and integrated `reduceAppHead` into `whnf`, paired with end-to-end theorems (`inferType_app_uses_proof_irrel`, `inferType_app_rejects_type_irrel`, `whnf_iota_nat_rec_*`, `whnf_quot_lift_mk`, `isStrictlyPositive_rejects_nested_app_negative`).

6. **Unchecked Codegen Axiom Scope & Incomplete Provenance Header List**
   - *Root Cause*: `Audit.lean` allowed `Classical.choice` across all `Titanium.Codegen.*` symbols (hiding whether pure lowering definitions remained constructive), and `buildKernelModule` omitted `Expr.lean` from `Spec-SHA256` headers.
   - *Mechanized Prevention*: `Audit.lean` now enforces 0 axioms on all `Titanium.Codegen.*` declarations outside `codegenStdlibBoundary`, and `tests/run_diff_tests.sh` Gate 4 verifies `Spec-SHA256` coverage for every `specs/lean/Titanium/Kernel/*.lean` and non-mutant `specs/tla/*.tla` file.


## Phase 4 Retrospective (2026-12-16)

7. **`Audit.lean` `isUnsafe` Ordering & Unaudited Executable Entrypoint**
   - *Root Cause*: `Audit.lean` filtered `isCompilerAux` before checking `cinfo.isUnsafe` and did not import `Titanium.Codegen.Main`, so an `unsafe` declaration behind an auxiliary suffix or inside `main` would have escaped detection.
   - *Mechanized Prevention*: `Audit.lean` now imports `Titanium.Codegen.Main`, checks `cinfo.isUnsafe` before `!isCompilerAux nm` (excluding only Lean's `.ctorIdx._impl`), and audits `main`.

8. **Branchless `memref` Sink for Verified Stack VM Lowering**
   - *Root Cause*: Lowering a stack VM cleanly to `scf.while` + `memref` without nested `scf.if` control flow requires safe out-of-bounds read/write guarding so invalid or halting opcodes never trigger undefined memory behavior in LLVM IR.
   - *Mechanized Prevention*: `lowerBytecodeVM` allocates `memref<257xi64>` with slot `256` as a clamped read/dead-write sink (`select` on `do_write && ok_step`), validated by `mlir-opt` + `opt -passes=verify`, proved on error/base cases in `CodegenSoundness.lean`, and differentially tested via spec-generated `.tkbc` stdin inputs in `tests/run_diff_tests.sh`.


## Phase 5 Retrospective (2026-12-16)

9. **Call-by-Name Thunk Blowup in Kernel `rfl` & 64-Bit Unsigned Comparison Alignment**
   - *Root Cause*: `evalOpsStatefulWith` stored unevaluated `Int` thunks in `regs` during kernel `rfl` reduction, creating an exponential thunk tree across 200+ MLIR ops (`exit 137` OOM); additionally `evalPredInt` `.ugt`/`.ult` initially used `Int.toNat` (mapping `-1` to `0` instead of `2^64 - 1`).
   - *Mechanized Prevention*: `MLIR.lean` now forces `Int` values via `strictStore` before recursing and uses `intToU64Nat` (mod `2^64`, proved via `evalPredInt_ult_neg_one`), cutting `CodegenSoundness` compilation with full `ExprArena` proofs to under 60s.


10. **Phase 6 Retrospective (Task 42-46 - Binder Scope-Tree Forging & Signed Bitwise Semantics)**:
   - *Root Cause 1*: Checking `BVar` nodes at allocation time without recording each node's lexical scope and binding domain allowed `Lam`/`ForallE`/`LetE` to wrap a `BVar` checked under a popped incompatible `pushCtx` domain (`ScopeLeak / BinderForge`), and `ExprArenaSafety.tla` initially only checked DAG acyclicity rather than binder-scope correspondence.
   - *Mechanized Prevention*: Added lexical scope-tree tracking (`scope`, `scopeParents`, `scopeDoms`) and closed-scope checks (`op = 5, 6, 7`) in `ExprArena.lean` + `Lower.lean`, formalized `BinderScopeSound` and `ClosedConsts` in `ExprArenaSafety.tla` (plus forged-binder mutant `ExprArenaSafety_Mutant.tla`), and added adversarial negative tests `arena_reject_binder_forge.tebc` and `arena_reject_escaped_bvar.tebc` to Gate 7.
   - *Root Cause 2*: `.andi64` in `MLIR.lean` used `Int.toNat` (which clamps negative `Int`s to `0`) instead of 64-bit two's-complement `intToU64Nat`, and `bv_c` in `Lower.lean` read from the zero sink instead of `n_c`.
   - *Mechanized Prevention*: Switched `.andi64` to `intToU64Nat` with `evalOpsStateful_andi64_neg_one` in `CodegenSoundness.lean`, added `n_c` to `lowerExprArenaChecker` / `lowerExprArenaFileChecker`, and verified real CLI file I/O (`--version`, `--check-tebc`, `--check-tkbc`) end-to-end in `tests/run_diff_tests.sh`.


11. **Phase 6b Retrospective (Task 47-51 - Canonical TypeRef, 0-Axiom Frontend Isolation, & `lean4export` Bridge)**:
   - *Root Cause 1*: Flattening compound types into a 4-tuple `(tyTag, tyA, tyB, tyC)` in `ExprArena` truncated curried `ForallE` codomains, confused node IDs (`domN.b`) with expression tags (`argN.tyB`), ignored `tyC`, and leaked uninstantiated `BVar 0` dependent codomains. Also, omitting `bufLoad` for `b_tc` went undetected until `eval_lowerExprArenaStep_rejectHigherOrderMismatch` evaluated it.
   - *Mechanized Prevention*: Replaced type flattening with canonical `(tyKind, tyVal, tyCodKind, tyCodVal)` in `ExprArena.lean` and `Lower.lean`, added `BVar 0` codomain substitution and closed-codomain checks, added 5 curried/higher-order/dependent `.tebc` differential tests (`16/16`), and added `eval_lowerExprArenaStep_{commitConst,allocConst,rejectHigherOrderMismatch}` in `CodegenSoundness.lean`.
   - *Root Cause 2*: Stdlib `String.toList`, `String.append`, multi-scrutinee `match`, and overlapping `| [] => ... | cs => ...` patterns pull `[propext, Classical.choice, Quot.sound]` in Lean 4.37.
   - *Mechanized Prevention*: `Audit.lean` now enforces strict 0-axiom and 0-`unsafe` policy across `Titanium.Frontend.*` as well as `Titanium.Kernel.*` and pure `Titanium.Codegen.*`; `Export.lean` operates purely on `List Char` with disjoint constructor patterns and single-level `match`es.

12. **Phase 6c (`--check-export` Hardening, Uninitialized Stack `memref`, Missing SSA Ops, & Parallel Proof Splits)**:
   - *Root Cause*: Review of `lowerExportFileChecker` and `Export.lean` uncovered 4 soundness/safety bugs: `#DEF` omitted `t0_lt` (OOB stack write), `#US`/`#UM`/`#UIM`/`#ES`/`#EC`/`#EA`/`#EP` allowed overwriting committed IDs, `.` anywhere on a line bypassed validation (`lt_mid = 99`), and `compileDeclsToTeBc` dropped `#DEF` value-type checks and used sparse `nid`s instead of 0-based `constIdx`. During lowering fixes, missing `e2_tt2` / `cod_tt` / `c6` definitions and uninitialized stack `memref.alloca` (`u_def`/`e_def`/`c_def`) surfaced when testing `#US` + write-once guards.
   - *Mechanized Prevention*:
     - Added `ExportCheckerSafety.tla` (`ConstTypesValidAndClosed`, `ConstTypeSlotImmutable`) + `_Mutant.tla` to IronTLA Gate 3.
     - Added deterministic zero-initialization loop (`exinit`) for `u_def`/`e_def`/`c_def` in `lowerExportFileChecker`, clamped all table writes to `rt0`/`256`, and split `CodegenSoundness.lean` into `CodegenSoundness`, `CodegenArenaSoundness`, and `CodegenExportSoundness` so single-step `rfl` proofs run fast in parallel.
     - Added adversarial `.export` fixtures (`reject_def_oob`, `reject_overwrite_expr`, `reject_dot_bypass`, `reject_garbage_char`, `reject_num_overflow`, `reject_ill_typed_lam`, `reject_dangling_bvar`) and `checkHasType` (`op = 8`) `.tebc` fixtures to `tests/run_diff_tests.sh`.

13. **Phase 6d (Full 12-Buffer Zero-Init, Spec-vs-Native Export Parity, & `RegTrie` Evaluator Speedup)**:
    - *Root Cause*: Branchless speculative loads in `lowerExportStepOpsWith` read all 12 stack `memref<257xi64>` buffers before `*_def == 1` gating, exposing 9 buffers (`tok`, `u_val`, `e_*`, `c_ty`) to LLVM `undef`/`poison` under `-O2`; meanwhile `#EC` silently dropped trailing universe args (`nt_ge2`), `ver_ok` allowed extra tokens on line 0, and `tag_pos` was unchecked. Additionally, linear `List (Reg × Int)` lookup in `evalOpsStatefulWith` slowed `CodegenArenaSoundness` rebuilds to ~2m49s.
    - *Mechanized Prevention*:
      - Extended `exinit` in `lowerExportFileChecker` to zero-initialize all 12 stack buffers, enforced `nt_eq2` on `#EC`, `nt_eq1` on `ver_ok`, `tag_pos` on all tags, and `any_allow_hash`-gated tag capture.
      - Added `verifyExportFixture` in `Main.lean` to cross-check `Export.checkExportChars` on all 16 unbounded semantic `tests/export/*.export` files during Gate 4, ensuring continuous Lean-spec vs native `--check-export` parity.
      - Replaced linear register association lists in `evalOpsStatefulWith`/`evalWhileLoopWith` with a 64-bucket `RegTrie` and in-place `memSet`, halving full `lake build` time (`2m49s` -> `1m21s`).

14. **Phase 7 (Public Readiness, CLI Hardening, & Live Export Oracle)**:
    - *Root Cause*: Prior to public release, `--check-export` was capped at 256 ID slots without `#QUOT` support, CLI flag handling lacked `--help`/`--version`/`--self-test` and strict exit-`2` error handling, export differential tests relied only on static hand-written fixtures rather than live `lean` output, and `Gate 0c` needed an explicit exemption for historical append-only `PROGRESS.md` entries.
    - *Mechanized Prevention*:
      - Expanded `lowerExportStepOpsWith` to 4,096 ID slots (`memref<4097xi64>`) with `#QUOT` support, added `lowerMainCLI` (`--help`/`-h`, `--version`/`-v`, `--self-test`, exit `2` on invalid arguments), and proved corresponding bounds/semantics in `ExportSoundness.lean` and `CodegenExportSoundness.lean`.
      - Added `tests/positive/live_export_oracle.lean` to `tests/run_diff_tests.sh` to compile live Lean 4 `v4.37.0-rc2` declarations, emit `lean4export` output, verify native `tlean --check-export` acceptance (`0`), and verify tampered `#DEF` rejection (`1`).
      - Added Gate 0c in `tests/run_diff_tests.sh` to reject hardcoded machine-specific home-directory paths in tracked files while preserving append-only `PROGRESS.md` history.

15. **Phase 8 (`v0.2.0` CLI Hardening, Multi-Binder/Dependent Export, & POSIX Directory `ferror` Fix)**:
    - *Root Cause*: Legacy `argc = 4..11` positional dispatch in `lowerMainCLI` caused arbitrary multi-argument invocations (e.g., `tlean a b c ...`) to run internal tests or block on stdin instead of exiting `2`; `--check-export` only handled single-binder `bvar 0`; and on POSIX, `fopen(dir, "rb")` succeeds while `fgetc` immediately returns `EOF` (`EISDIR`), causing directory paths and 0-byte files to exit `0` instead of failing closed.
    - *Mechanized Prevention*:
      - Eliminated positional-`argc` trapdoors in `lowerMainCLI`, added `-` stdin piping (`@tlean_check_export_stdin`) and explicit `--internal-diff <mode>`, and asserted `Usage:` + exit `2` for bare `tlean` and multi-arg junk in `tests/run_diff_tests.sh`.
      - Extended `lowerExportStepOpsWith`, `ExportCheckerSafety.tla` (`348` distinct states), `CodegenExportSoundness.lean` (5 new theorems), and `live_export_oracle.lean` to cover `#EV 1`, curried 2-binder lambdas (`LamPi2`), and polymorphic dependent identity (`DepIdLam`).
      - Added `ferror(fp)` check in `lowerExportFileChecker` (`dir -> exit 2`), `past_l0 == 1` non-empty check (`empty -> exit 1`), and `parseExportChars_rejectEmpty` in `ExportSoundness.lean`, verified by `26/26` `tlean-emit` parity checks.


16. **Phase 9 (`v0.3.0` Kernel & Export Feature Parity, Forward `#EC` for `#IND`, & Triple-Oracle Catch)**:
    - *Root Cause*: Reaching `v0.3.0` feature parity exposed three subtle specification-to-IR gaps: (a) `BEq String` and multi-discriminant/wildcard pattern matches in `Kernel/` and `Frontend/` pull `[propext, Classical.choice]` and violate `Audit.lean`'s 0-axiom rule; (b) `lean4export` emits `#EC <indNid>` inside constructor types before the `#IND` line declares `indNid`, which `Lower.lean`'s eager `c_def[t1] == 1` check rejected; and (c) `live_export_oracle.lean` initially emitted `#UP` level IDs instead of universe parameter name IDs on polymorphic `#AX`/`#DEF`, which `Lower.lean` did not catch until `tlean-emit --check-export-spec` was added as a third oracle.
    - *Mechanized Prevention*:
      - Enforced constructive `List Nat` encodings and exhaustive nested `match`es (`Literal.eqb`) checked automatically by `Audit.lean` (`315` Kernel, `20` Frontend at `0` axioms).
      - Added `FwdConst` (`e_tt = 10`) tracking in `Lower.lean` for `#EC`/`#EP`/`#AX`/`#DEF`/`#IND` (proved in `CodegenExportSoundness.lean`) so `#IND` forward references resolve while unresolved `#AX`/`#DEF` constants remain rejected.
      - Added `tlean-emit --check-export-spec` in `Main.lean` and wired triple-oracle parity (`Official Lean 4` vs. `tlean-emit --check-export-spec` vs. `build/tlean --check-export`) into `tests/run_diff_tests.sh` Gate 7 alongside `35/35` `.export` parity checks.


## Lesson 17 (Task 80, v1.0.0): Stack-Indexed Locals & Expected-Type Threading in Lowered Surface Elaboration
- **Symptom**: During native `./build/tlean` bring-up on `.lean` files, nested `fun` binders clobbered outer declaration binder types stored in a flat `OFF_S_BIND_TY[0..63]` array, multi-identifier binders `(h1 h2 : P)` lacked De Bruijn lifting for `h2`, standalone `rfl` lost its expected type when `parse_app` passed `0`, and `r_qlift` applied `β` (`fn2_b`) instead of `f` (`fna_b`).
- **Root Cause**: Flat scratch arrays (`OFF_S_BIND_TY`) are unsafe across recursive `parse_expr` calls, and missing `mlir-opt` / native smoke tests on multi-binder `.lean` expressions allowed SSA-level and binder-depth bugs to hide behind `.export`-only tests.
- **Mechanized Prevention**: Replaced all 8 `OFF_S_BIND_TY` binder-wrapping loads in `SurfaceParseLower.lean` with stack-indexed `OFF_S_LOC_TY[saved_nloc + i]`, lifted multi-ident binder types by `bpi - bnb`, threaded expected types into `parse_app`/`fun`, fixed `r_qlift` to apply `fna_b`, and added `Main.lean` + Gate 7b (`tests/run_diff_tests.sh`) native `./build/tlean` parity checks over all 7 `.lean` files and drop-in flags.

## Lesson 18 (Tasks 85-87, v2.0.0): Self-Hosting Parity, `RecInfo` Iota Rules, & Prefix-Form `exp` Propagation
- **Symptom**: During Stage-2 self-hosting (`SelfHostEvalLower.lean`) and public `.lean` surface parity (`Surface.lean`, `SurfaceParseLower.lean`, `KernelLower.lean`), three issues surfaced: (a) `Bool.rec` had `name := 9004` and `rules := []` in `Surface.lean` while `KernelLower.lean` lacked `Bool.rec` iota-reduction, causing `if true then 1 else 2 = 1` to fail definitional equality; (b) `lowerSurfParseApp` cleared `fn_exp` to `0` whenever `k1` (the token after `k0`) could start an atom, starving `by rfl` / `by intro` / `by apply` of their expected goal type; and (c) `apply` parsed its operand with `parseExpr` and required `;`, causing newline-separated tactic blocks (`apply f\n  exact h`) to greedily consume `exact h` as arguments to `f`.
- **Root Cause**: Prefix keywords (`by`, `if`) share the `parse_app` entry point with function application, and tactic sequences in `.lean` files separate steps with newlines rather than mandatory semicolons.
- **Mechanized Prevention**:
  - Registered `Bool.rec` (`cidBoolRec`, `levelParams := [100]`, explicit `RecRule`s) in `Surface.lean` and lowered `Bool.rec` iota-reduction into `KernelLower.lean` (`K_BOOL_REC_CID`/`K_BOOL_FALSE_CID`/`K_BOOL_TRUE_CID`), proved `surface_accepts_if_and_tactics` and `surface_rejects_bad_rfl_tactic` in `SurfaceSoundness.lean`, and locked `Stage 1 == Stage 2 == Stage 3` bit-for-bit parity + live `Level.lean` mutation anti-quine testing into Gate 8 (`tests/run_diff_tests.sh`).
  - Preserved `exp` when `k0` is `by` (`56`) or `if` (`57`) in `lowerSurfParseApp`, made `;` optional in `apply`, bounded `apply` operand parsing to `parseAtom`, and enforced `tests/positive/surface_parity.lean` + `tests/negative/bad_tactic_and_if.lean` across Official Lean 4, `Frontend.checkLeanSource`, `./build/tlean`, and `./build/tlean_stage2`.


## Lesson 19 (Tasks 90-94, v3.0.0): Tag Collisions, Frontend Axiom Hygiene, Direct Sparse-Heap Proofs, & Universe `imax`/`max` Normalization
- **Symptom**: Closing Gaps 1-4 for `v3.0.0` exposed four distinct failures: (a) `letE` in `SurfaceLower.lean` used tag `7` (`natVal`) instead of `6` and `SCID_NOT` had `defKind = 0` instead of `2`; (b) `let rec` and multi-element wildcard patterns in `Export.lean` triggered `Classical.choice` in `Audit.lean`; (c) wrapping kernel `rfl` tests in `testFn` calling `tlean_k_init` + multiple `alloc_e` calls exceeded 1.6M `whnf` heartbeats in `CodegenKernelSoundness.lean`; and (d) `lowerKernelUNorm` did not distribute `max(succ a, succ b)` or delegate `imax(x, succ y)` to `is_max`, causing `imax(1, 1)` to stay `max(1, 1)` instead of `1` and rejecting live `MyBool.rec` `.export` checks.
- **Root Cause**: Unverified tag/kind constants in `SurfaceLower.lean`, non-constructive Lean match compilation in `Export.lean`, `RegTrie.ofList`/`toList` overhead per `MLIRStmt` in `whnf` `rfl` proofs, and missing structural `u_eq_rec` + `succ` distribution in `lowerKernelUNorm`.
- **Mechanized Prevention**:
  - Locked `tactics_suite.lean` and `bad_expanded_tactics.lean` into `SurfaceSoundness.lean` and Gates 7b & 8 (`tests/run_diff_tests.sh`).
  - Kept `Audit.lean`'s strict `0`-axiom gate on all `Titanium.Frontend.*` declarations (refactoring `parseRecRulesGo`/`recRulesCtorsOk` to nested constructor matches).
  - Used `evalFuncStatefulMem` with sparse `initMem` in `CodegenKernelSoundness.lean` for fast (`<7s`) kernel `rfl` proofs.
  - Fixed `lowerKernelUNorm` + 1-arg `#REC` fallback in `lowerKernelWhnf`, proved `eval_tlean_k_u_eq_imax_1_1`, and gated `valid_rec_iota.export`, `live_export_oracle.lean` (`MyBool.rec`), 30k-node DAG stress, and live `Batteries.Logic` `.export` slices in Gate 7 & Gate 8.


## Lesson 20 (Tasks 96-100, v4.0.0): `.olean` Compacted-Region Scaling, `Exists.elim` Indices, Delta-Reduced `Not`, & App-Parsing Bounds
- **Symptom**: Scaling TitaniumLEAN from `v3.0.0` to real Mathlib `.olean` artifacts and Mathlib-grade tactics exposed five concrete failure modes: (a) `let rec` / non-advancing binder loops could stall `parseForallBinder`/`parseApp`; (b) `Exists.elim` had off-by-one De Bruijn indices (`bvar 2` instead of `bvar 3`) in both `Surface.lean` and `SurfaceLower.lean`; (c) `push_neg` failed on `¬¬p` because `whnf` delta-reduced `Not p` to `p -> False`, while wildcard `| _ => none` on `Expr` in `asNot?` introduced `[propext, Classical.choice]` in `Audit.lean`; (d) multi-line `by` tactic blocks (`show ...\n  rfl`) consumed the next tactic as an argument in `tlean_surf_parse_app`; and (e) allocating `calloc(32MB)` per `.olean` import caused multi-second zero-fill overhead across transitive Mathlib imports.
- **Root Cause**: Unbounded parser loops without monotonic progress invariants, unverified `Exists.elim` binder depth, syntactic-only `Not` matching + non-exhaustive wildcard matches in `Surface.lean`, missing Pi/MVar type guard in `tlean_surf_parse_app`, and fixed-cap `calloc` I/O in `OleanLower.lean`.
- **Mechanized Prevention**:
  - Added `ParserNoNonAdvancingLoop` to `ElaboratorSafety.tla` (`5,241` distinct states + mutant caught) and monotonic `S_POS` guards in `SurfaceParseLower.lean`.
  - Fixed `Exists.elim` De Bruijn indices (`Surface.lean`, `SurfaceLower.lean`), added constructive exhaustive `asNot?`/`asNotWhnf?` (`0` axioms in `Audit.lean`) + `@tlean_surf_unwrap_not`, and added the Pi/MVar type guard in `@tlean_surf_parse_app`, locked into `SurfaceSoundness.lean` and Gates 7b & 8 (`mathlib_tactics_suite.lean`, `bad_mathlib_tactics.lean`).
  - Replaced `calloc(33554432, 1)` with `@tlean_olean_file_size` (`fseek`/`ftell`/`malloc`) in `OleanLower.lean` and gated live `data/riemann_proof` Mathlib `.olean` checks + `riemann_proof_kernel_check.lean` / `bad_riemann_proof.lean` in `tests/run_diff_tests.sh`.


## Lesson 21 (Tasks 101-104, v5.0.0): Universe-Param Counts, Synthesis Depth, MVar Encoding, `Coe` Default Levels, & Self-Host Arena Scaling
- **Symptom**: Scaling TitaniumLEAN from `v4.0.0` to full-Mathlib `.olean` imports (`Mathlib`, `RiemannZeta`, `Complex.Basic`) and polymorphic Mathlib surface elaboration (`OfNat`, `Add`/`Sub`/`Mul`/`Div`/`Neg`/`LT`/`LE`, `Coe`) exposed five root causes: (a) class projections (`OfNat.ofNat`, `Add.add`, `Coe.coe`, etc.) failed `@Proj` typechecking because `OFF_C_NPARAMS` was given value-arg count instead of universe-parameter count (`1` or `2`); (b) `@tlean_surf_synth_inst` rejected calls passing `depth = 16` (`depth < 8` guard); (c) checking `Exp` / `lhs` against `[S_MVAR_BASE, S_MVAR_BASE + S_MVAR_CAP)` directly misclassified metavariables because metavariables are `Const (S_MVAR_BASE + id)` (`OFF_E_TAG == 2` and `OFF_E_A` in mvar range); (d) `Coe.{u, v}` defaults omitted surface levels to `0` (`Prop`) instead of `succ 0` (`Type 0`); and (e) Stage 2 `--self-host` overflowed the 64 MB string buffer and 4M-slot evaluator arenas once lowered MLIR passed ~39.5k lines.
- **Root Cause**: Unchecked field-meaning assumptions (`OFF_C_NPARAMS`, `depth` vs `fuel`, `Const`-wrapped MVars), `Prop`-level `0` default for `Sort u` params in `Coe`, and fixed self-host arena bounds.
- **Mechanized Prevention**:
  - Corrected `OFF_C_NPARAMS` for all 9 prelude projections in `SurfaceLower.lean` and `tlean_surf_synth_inst` `depth = 0` calls in `SurfaceParseLower.lean`.
  - Added `tlean_surf_zonk` + `OFF_E_TAG == 2` / `OFF_E_A` mvar range checks in `lowerSurfParseAtom`, `lowerSurfParseAdd`, and `lowerSurfParseEq`, gated by `implicits_and_typeclasses.lean`, `mathlib_polymorphic_riemann.lean`, and `bad_polymorphic_ops.lean` in Gates 7b & 8 (`tests/run_diff_tests.sh`).
  - Defaulted omitted `Coe` universe levels to `Level.succ .zero` (`Type 0`) in both `Surface.lean` and `SurfaceParseLower.lean`.
  - Scaled `SH_SBUF_BYTES` (128 MB) and `EBUF_WORDS` (`67108864`, doubling `E_AST_CAP`/`E_VAL_CAP`/`E_ENV_CAP`) in `SelfHostParseLower.lean`/`SelfHostEvalLower.lean`, enforced by Gate 8 (`Stage 1 == Stage 2 == Stage 3`).

## Lesson 22 (2026-12-18) - Mathlib Elaboration, Structure Fields, DAG Sharing, and Deferred Synthesis (Tasks 106-107b)

- **Root causes caught on live Mathlib (`data/riemann_proof/src/Statements.lean`)**:
  1. Synthetic metavariable CIDs collided with expanded `C_CAP = 524288` (`S_MVAR_BASE` fixed to `900000`).
  2. Transitive `.olean` import depth cap truncated deep Mathlib DAGs (`S_IMP_MAX_DEPTH = 256`), and `U`/`E`/`P` arenas needed scaling (`4M`/`32M`/`32M`) with `1M`-slot DAG memoization.
  3. `OFF_S_SUBGOAL_MV` and `OFF_S_SUBGOAL_TY` overlapped, and `S_MVAR_CAP = 64` overflowed on multi-operator statements (`S_MVAR_CAP = 1024`).
  4. Builtin `OFF_C_SFIELDS` stored raw integer `1` instead of pool lists, and `.olean`-imported structures/classes set `OFF_C_STRUCT = 1` without populating `OFF_C_SFIELDS`/`OFF_C_ISPROP` from `ConstructorVal`/`InductiveVal`.
  5. Local `structure`/`class` declarations did not register `OFF_S_SYM_BINFO`/`OFF_S_SYM_NARGS` for the type constructor itself (breaking implicit instance arguments on local classes such as `MyNeZero`).
  6. `tlean_k_e_{lift,inst,subst_u}` unconditionally copied unchanged subtrees, causing an 18M-node `Expr` blowup on shared Mathlib instance DAGs; `tlean_k_is_def_eq` lacked a structural fast path, `NatLit` vs `Nat.zero`/`Nat.succ` equivalence, and memoization.
  7. Eager instance resolution inside `forall`/`->` binder lists (`fab_bt_ri`/`pib_bt_ri`) and eager `OfNat`/`One` synthesis on types containing unsolved metavariables locked incompatible Mathlib diamond paths (e.g. `CommMonoidWithZero Complex` vs `Complex.instField`) before the body could unify them.
  8. `tlean_surf_sort_level` called `tlean_k_infer_type` (which rejects metavariables) instead of `tlean_surf_infer_m`, falsely setting `S_ERR = 1` on `DirichletCharacter Complex ?m N`.
- **Mechanized prevention**:
  - `[PROVED: Lean 4]` heap-disjointness and range proofs in `specs/lean/Titanium/Metatheory/CodegenSoundness.lean` (`mvar_cid_disjoint`, `mvar_range_below_sentinel`, `heap_subgoal_disjoint`, `heap_inst_head_before_mvar`, `heap_mvar_*`, `heap_deq_*`).
  - `[DIFF-TESTED: Lean 4]` positive/negative fixtures `tests/positive/riemann_statements_elab.lean` and `tests/negative/bad_riemann_statements_elab.lean` in `tests/run_diff_tests.sh`.
  - `[DIFF-TESTED: Lean 4]` live Mathlib check confirming all 4 statements of `data/riemann_proof/src/Statements.lean` (`RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`) pass together (`ALL_4_TOGETHER_RC=0`).

## 2026-12-20 - Truncated Lean source

The stream and import readers stopped at 65536 bytes and passed the prefix to the lexer. A valid prefix hid a rejected theorem. Both readers now reserve a probe byte and require the loop's end flag. Gate 7b exercises a declaration after the old boundary, an invalid suffix, and overflow by one byte.

## 2026-12-20 - Instance search and product notation

Increasing recursive instance search depth from 8 to 10 caused the live complex Module example to fail. Keep the depth separate from the local projection limit and use the same constant for the save area bounds. Gate 7b checks Module synthesis. Parenthesized tuples share the expected-type constructor parser with angle brackets, but only products can use round delimiters. Negative fixtures check conjunctions, wrong arity and mixed delimiters.

## 2026-12-20 - Namespace lookup and arithmetic precedence

Registering a declaration by its short name caused a local Id to collide with an imported Id. Gate 7b checks nested lookup, restoration after end, duplicate declarations and leakage into the root scope. Remainder shares a left-associative precedence level with multiplication and division. A negative grouping fixture catches changes to the parse tree.

## 2026-12-20 - Certificate construction and the axiom audit

The generated decision procedure must inspect the goal before unfolding Nat.Coprime to a gcd equality. It builds a proof using the imported lemmas and stops on equal non-unit arguments, zero without a unit argument, missing lemmas or exhausted fuel. Gate 7b rejects a non-coprime pair and a reversed successor inequality. String concatenation for temporary register names introduced a propext dependency. Numbered temporary registers pass the constructive axiom check.

## 2026-12-20 - Quotient notation

The source parser needs the whole three-byte UTF-8 sequence for ⧸. Resolve HasQuotient.Quotient through the imported symbol table. Gate 7b checks a subgroup quotient and rejects a quotient with no instance.

## 2026-12-20 - Nested instance arguments

An explicit Units.instCommGroupUnits term elaborated, but synthesis failed on the instance argument of Units inside CommGroup. The fallback descends up to two nested applications. Deferred arguments with metavariables still require a full type check after subgoals are resolved. Gate 7b includes a missing commutativity case to reject false matches.

## 2026-12-20 - Normality synthesis

Resolving IsMulCommutative for a product of unit groups fit within eight search levels. Resolving it as a subgoal of subgroup normality exhausted that budget. Try candidates that bind the final argument for multi-argument proof classes before reducing a concrete subgroup. These candidates receive up to ten frames and still pass the normal unifier and kernel. Both subgoal arrays reserve sixteen entries per frame. Gate 7b rejects the quotient map of an arbitrary subgroup without a normality proof.

## 2026-12-20 - Ascriptions and named arguments

A leading minus needs the expected type before choosing a negation instance. For imported functions, discarding Pi binder names also made explicit assignments to implicit parameters impossible. Retain the binder hash as Pi metadata and match the entire assignment prefix before consuming tokens. Gate 7b checks an unknown name, an ill-typed argument and a signed Boolean.

## 2026-12-20 - Quotient group powers

A normality goal reached from integer powers starts three frames deeper than the same goal in Group synthesis. Allow twelve frames for nested proof candidates and retain eight at the root. The expected result of a named assignment can depend on the supplied argument. Postpone result matching until the assignment has been elaborated. Gate 7b covers IsCyclic, orderOf and a representative with the wrong type.

## 2026-12-20 - Signed casts and additive chains

A natural successor shortcut returned before consuming a following subtraction. Fold addition and subtraction over products and stop on a parser error. Only retry the first operand with an inferred type. Reserve max for level syntax in the level parser and use the ordinary identifier lookup in terms. Int.cast requires an IntCast instance. Gate 7b rejects a signed cast to Bool and right grouping of a subtraction chain.

The native project audit reached its 524288-token limit on the combined specs. The four columns now occupy the upper half of an 8388608-word heap. The token count guard still rejects overflow.

## 2026-12-20 - Universe allocation across declarations

A full Mathlib import followed by StatementGroup through QuotCyclic left only 466 universe slots. The next declaration reached 4194304 and set K_ERR. Smaller tests did not exercise that cumulative load. The level arrays now follow the final cache and use offsets derived from U_CAP. The allocator retains its strict capacity test and error branch.

## 2026-12-20 - Subgroups in binder domains

A subgroup term used as a lambda domain requires coercion to its carrier type. Resolve ready instances before inspecting the annotation and use the existing coercion path for applied types. Leave unresolved instance arguments pending for expected types. Gate 7b pairs a quotient map from a subgroup with an invalid Bool ascription.

## 2026-12-20 - Quotient instance search

Unifying a quotient instance before resolving its parent class expanded projections during candidate selection. Compare application heads first when there are subgoals. After solving them, compare the instantiated candidate with the original goal. Gate 7b distinguishes a commutative quotient from an arbitrary quotient by a normal subgroup.

## 2026-12-20 - Compare resolved method receiver types

Structural unification of the power map with the range method consumed the remaining expression slots on a generic quotient. Resolve ready instances, substitute assignments on both sides and use kernel definitional equality for ground types. Keep unification for remaining metavariables. Gate 7b rejects a range with the wrong ambient group.

## 2026-12-20 - Distinguish explicit binders from applied types

Two identifiers inside parentheses followed by an arrow were enough to select the dependent binder parser. An applied family such as (F n) then lost its arguments. Scan the leading identifiers and require a colon. Test both an applied family and a grouped binder and reject a term as the codomain.

## 2026-12-20 - Cumulative expression storage

A reduced pair of nested quotient checks consumed 109128607 expression slots. With the full import prefix, the first 60324328 slots were already allocated before GmRank and a capacity of 134217728 still ran out. The first two expression columns fit before the pool. The other four now follow the level arena. Keep the strict allocation guard and propagate kernel errors.

## 2026-12-20 - Join, meet and collections

The two-element closure on the right side of equality received an expected type. The four-element closure on the left did not. When the collection target is a Set, constrain its carrier using the element type. Check each insert and singleton application with the normal instance and kernel rules. Test joins, mixed precedence, nested insertions and incompatible elements.

## 2026-12-20 - Instance projections on method receivers

Eager search before inspecting the method domain repeatedly rebuilt parent instances. Compare matching projection applications before resolving dependent instances, then check the complete receiver type. The quotient kernel and double quotient examples exercise these paths. Multiplicative equivalences require multiplication on both sides.

For a multiplication goal with a local carrier, the raw head may be absent. Retry a failed top-level search with matching generic instances first in that case. Keep successful results and kernel errors unchanged. Each search retains its own depth and step bounds. Nested proof search for multiplication may use sixteen frames. Other classes retain twelve. A wider default caused QuotCyclic to fail under a full Mathlib import. The two subgoal tables now follow the assignment snapshots and precede the equality cache. Keep the second pass for the remaining candidates and require a checked result. The equivProduct test exercises this ordering with local groups.

## 2026-12-20 - Carrier coercions and cumulative level allocation

An implicit application in a type position may return a subgroup. Resolve ready instances, attempt a coercion and check the inferred result against the expected type before accepting it. For multiplicative equivalence operands, reuse the binder carrier conversion. Running that conversion on a homomorphism with an inferred target disturbed the pending instance order in doubleQuotient. Gate 7b covers that case, both equivalence operands and invalid carrier uses.

The import chain used all 16777216 universe levels before reaching the expression limit. Check both limits independently. Moving the level boundary also moves every expression column after it.

## 2026-12-20 - Function conversions and membership parameters

A homomorphism can supply a function argument. Require a function domain, construct the CoeFun application, reduce its result type and compare the arrow before returning the term. A subgroup type ends in a group instance. When the last argument has an applied type and a preceding argument exists, try the preceding parameter for the membership binder. The resulting membership term still requires a valid instance and kernel checking. This heuristic does not cover every container.

## 2026-12-20 - Projected multiplication behind type aliases

With a large import set, an unrelated distributive structure can consume the search budget before the group projections are considered. A projection preference on every goal also displaced direct product instances. Restrict the preference to differing raw and normalized heads in multiplication search, and normalize the candidate carrier before comparing. Keep full argument checks, recursive obligations and the final type comparison. The alias regression and missing-instance rejection exercise both outcomes.

## 2026-12-20 - Scoped brackets and local groups

An imported scoped instance needs both an active scope and a matching class. Save the instance count and class list head before trying the bracket, then restore them after the attempt. Test both missing scope and missing group. A local carrier can have two zero head identifiers. Treating them as a rigid match delayed group projections past the search limit for multiplication and the numeral 1. The mixed Sort and Type binders in Set.range also need independent level defaults.

## 2026-12-20 - Fresh universes in declaration binders

Lean 4.33.1 rejects `A = B` for `(A B : Type*)`. Allocating once for the syntactic group accepted this invalid comparison. Allocate per name, record the new parameters after named ones and check the closing delimiter. A local carrier in Type u must then retain its level when passed to an explicit Type argument and when constructing Neg.neg. The argument lookup covers leading simple identifiers. Other argument forms still need general universe inference.

## 2026-12-20 - Field instances and collections

A reduced import can mask instance search exhaustion. Under full Mathlib, local powers need an early path from HPow through NPow to a monoid. The candidate order still requires recursive evidence. IntermediateField.adjoin has a Field argument between two universe-polymorphic carriers. Advance the binder position across this instance without consuming a source argument. For a local term with a bound variable type, use its original context slot to locate the carrier. The collection regression checks that mixed element types still fail.

## 2026-12-20 - Applying algebra equivalences

Gal(L/K) expands to AlgEquiv K L L. The base universe can differ from the extension universe. A failed CoeFun search on a fully applied AlgEquiv can use the imported projections to Equiv and then to a function. Check the head and all eight arguments, preserve their order, and let normal application and kernel checking reject an incompatible argument. Test missing algebra evidence and malformed notation separately.

## 2026-12-20 - Methods with a leading field argument

The first explicit argument to IsPrimitiveRoot.autToPow is a field. The receiver follows several implicit arguments. Handle an unshadowed monomorphic type constant through the normal application routine with the receiver as the second explicit argument. Normalize the sort of an applied local type before taking its predecessor. A homomorphism can have different source and target universes. Check each projected structure spine and use the inferred intermediate type when selecting the next projection.

## 2026-12-20 - Local references in nested tactic proofs

A proof from refine can contain assigned metavariables that refer to the local context of obtain. Lifting the expression first leaves the indices in those assignments unchanged. Instantiate the assignments before lifting across the new let binder. Test the combined proof and check that a missing hypothesis, excess destructuring name or mismatched modulus still causes rejection.

## 2026-12-20 - Structure selection under new binders

The context used to select a projection can lag behind the frontend after parsing more binders. Synchronize it before inferring the receiver type. Repeating inference after choosing a structure cannot repair a projection built with the wrong structure identifier. For field dimension, test the full Mathlib import because additional candidates change bounded instance search order. A candidate still has to unify and discharge its subgoals.

## 2026-12-20 - Applying a returned homomorphism

An implicit application can consume all parameters of a constant and leave an argument for the returned structure. Resolve ready instances, instantiate the structure and its type, then try function coercion and infer the application result. Keep the kernel check of the entire application. Test the case where the extra argument has the wrong type. Subfields also require module search through an algebra, even when their carrier is an application.

## 2026-12-20 - Scope-dependent notation and ideal actions

The lexer runs before the parser processes open declarations. Resolve the ring of integers at token lookup so a later scope change is visible. Register Ideal.pointwiseDistribMulAction only during a Pointwise search and restore the previous instance list head and count. The path from MulAction to SMul goes through SemigroupAction in the project library. Test the same ideal action in an open and a closed scope.

## 2026-12-20 - Semiring instances in ideal stabilizers

A stabilizer requires a compatible semiring on the ring of integers. Search can find a semiring through the unfolded integral closure and use a different construction in the action. Try the imported commutative ring and its standard projections first. Keep the normal candidate checks, subgoal search and final comparison. Include a prime ideal lying over an integer ideal in the test because that adds an integer algebra requirement.

## 2026-12-20 - Instance arguments after a method's explicit type parameter

A method with a receiver, a second explicit type and two instance parameters can leave a function where the caller expects a number. Walk back to the head constant and count the arguments already applied. Use S_SYM_CAP for the symbol table and limit the two-bit binder lookup to 32 positions. Preserve explicit application mode. Exercise both a valid type and a type with no required instance. For units, infer the projected value's type and compare it with the ascription.

## 2026-12-20 - Remainders with different moduli

An equality modulo a larger number transfers to a divisor when the given residue is below the smaller modulus. Use Nat.dvd_refl and Nat.dvd_add to build evidence of divisibility, then Nat.mod_mod_of_dvd and congrArg to transfer the equality. Keep the local proof when the moduli agree. Check a non-divisor and a compatible pair of residues as negative examples.

## 2026-12-20 - Expression pressure across source imports

An isolated field test passed while the same declarations following the entire group module failed. The diagnostic counters reached exactly 201326592 allocated expression slots during a projection. Moving the first payload after the universe arena leaves room to grow the tag column without overlapping the pool. Exercise the complete import chain when diagnosing allocation failures. The new layout still has a finite capacity.

### Task 164. Preserve the identity carrier and check the rewrite occurrence

Normalizing a carrier before forming an OfNat obligation can hide the named product needed for instance search. Preserve the original carrier for one and bound the extra search to aliases with fixed universe parameters. Definitional equality alone cannot show that a named rewrite changed the target. Compare the transformed term against a control substitution, check conversion and compose the equivalences. Gate 7b rejects unrelated rewrites and a false right side. Resolving every annotation early caused a slowdown on nested quotients in the working frontend. Follow up with a narrower trigger for signed expressions.

### Task 165. Reproduce local field failures with the same imported instances

A small import set let addition on an abstract field succeed. With all of Mathlib loaded, unrelated candidates consumed the search budget. Rank the local additive projections before fallback candidates and still check their premises. Replay the section binder tokens through the declaration parser. Test incomplete inverse exponents, mixed closing delimiters and references after scope exit. Limit early instance resolution in ascriptions to signed terms. The broader trigger stalled on nested quotient ascriptions in GmRank.

### Task 166. Compare applications before reducing both heads

Reducing both sides of an intermediate field inclusion exhausted the arena. A diagnostic comparison allocated over 245 million nodes. Opening a small transparent alias first exposed the common head and reduced that comparison to 262 allocations. Limit traversal before substitution and retry conversion with less fuel. Test the reverse orientation and a negative case with exchanged arguments.

### Task 167. Compare resolved membership types before reducing containers

A membership theorem ending in a placeholder exhausted the expression arena when the frontend replaced the pending binder with Prop and compared the resulting types. Check whether the expected application supplies the final bound argument. Retain the argument type check and final conversion. Comparing closed membership types in the kernel first also avoids eager frontend reduction of transparent field definitions. Test the same inclusion with an explicit unrelated element.

### Task 168. Distinguish a subset proof from its membership premise

Imported set inclusion can use LE.le on Set. Check the carrier and relation arity before inferring a generator set or inserting the implicit element. Build the membership derivation with the imported insertion and singleton rules. Check the resulting term against the goal. A test for an element absent from the pair prevents treating traversal of the set as a proof.

### Task 169. Separate carrier universes from element universes

The first universe hint treated a local type as a value. This selected a level too high for the ring of integers inside Ideal and broke IsArithFrobAt. Restrict the hint to a local whose declared type is a bound variable. Supply both arguments of CoeSort explicitly and compare dependent field predicates after a beta step. Keep the imported Frobenius test and reject a constructor with a proof about another element.

### Task 170. Preserve the scope of predicate metavariables

When comparing two lambda bodies, solving a predicate from a partial application can capture the fresh binder. Recognize an unsolved predicate applied to the innermost variable after comparing domains. Unify the predicate against the full lambda at the outer depth with the usual assignment checks. Keep unequal source and target types in the algebra equivalence regression.

### Task 171. Infer carrier universes after preceding local arguments

An initial natural number argument gave the wrong universe for the field in a later parameter. Scan through instances without consuming tokens. Advance past a local value only when its token and scope are known. Match the domain by its de Bruijn index and bound the scan by the binder metadata width.

### Task 172. Check set predicates and applications of ring homomorphisms

Passing a whole product as the expected type for its first argument triggered a failed unification. Defer the first hint on a direct comma and check components using the constructor. A ring homomorphism can project through MonoidHom before application. Keep the projected function subject to domain checking and reject an argument of the wrong type.

### Task 173. Infer arguments for returned equivalences and indexed annotations

A returned equivalence needs an argument domain before elaborating a numeral. Project its function and infer the type before processing the argument. Resolve annotation holes only for matching type heads. Reject a Boolean supplied to ofAdd and an incompatible explicit modulus.

### Task 174. Reuse identical live expressions during substitution and lifting

Repeated substitutions reconstructed identical immutable nodes. A table slot only supplies a candidate. Check the id against both the live frontier and capacity and compare all four fields. A collision, undefined node or stale id goes to the allocator. The evaluator tests cover hits and all three misses.

### Task 175. Prioritize group projections and check quantified subtype arguments

With number field imports, synthesizing a monoid on a quotient recursed through cyclicity to get commutativity. Rank the direct projections before that route. A Pow goal has two arguments. Read its class head from the inner application and require the integer exponent before selecting the specialized order. Candidate unification and instance checks remain mandatory.

### Task 176. Resolve adjoined fields and bounded membership domains

An intermediate field carries several instance arguments. Peeling one exposed a field instance as the domain. Bound the scan by fuel and require another application at every step. Keep the membership instance and kernel checks.

### Task 177. Prioritize multiplication on product and quotient aliases

With all Mathlib imports, multiplication on a quotient alias exhausted both search orders during equivalence construction. Select the same priority as the existing monoid path under the same carrier guard. Preserve the ordinary fallback and all candidate checks.

### Task 178. Separate lift and substitution results by recursion budget

A minimum fuel threshold did not distinguish results calculated at different recursion budgets. Pack both bounded components into the comparison field, decline caching when either exceeds 32 bits and keep generation, expression, argument and error guards. The evaluator probes seed a sentinel and check both a matching key and a distinct budget.

### Task 179. Check ring homomorphism ascriptions of algebra equivalences

A direct coercion search missed a chain of two maps. Check the source type and arity, replay its parameters at each step, and unify the final type with the requested annotation.

### Task 180. Preserve DecidableEq when indexing checked instances

The weak head form of DecidableEq is a dependent function. Retain the original head after matching the imported symbol. Keep type inference and definitional equality on the complete instance.

### Task 181. Protect dependent projection receivers under field substitution

A projection inserted under pending field binders must use their count as the receiver index. Repeated substitution then reaches the structure receiver without capturing it.

### Task 182. Check nested constructor expressions and reject exhausted occurrence scans

A depth cutoff cannot establish absence of a recursive occurrence. Fail on exhaustion and inspect lambda, let and projection children, including the projection type identifier.

### Task 183. Resolve local instances in dependent additive map fields

An implicit argument loop can consume the next field name after reaching a sort. Stop at the identifier and colon boundary. Resolve pending instances and reject remaining holes inside the current field context.

### Task 184. Retain quotient carriers during natural power synthesis

Reducing a quotient alias hides its power instances. Keep the zonked base for quotients and try the natural power projections early under the alias policy. Require the complete instance term.

### Task 185. Resolve zero on additive quotient carriers

A coerced map can return an application of a lambda. Reduce the application before searching for the zero instance so that the additive carrier remains visible. Check the resulting term and reject holes.

### Task 186. Detect section variables in dotted receiver syntax

Dotted receiver syntax keeps the binder name in the same token as the field. Check the separating dot within the token bounds and respect local shadowing.

### Task 187. Register checked simp facts for exact goals

Attribute syntax does not establish the proposition. Only store facts after checking the declaration. Bound the table and compare the goal with the stored type before applying a fact.

### Task 188. Infer subgroup carriers from membership before leaving binder scope

A subgroup may contain an unresolved carrier even after parsing its explicit arguments. Constrain that carrier while the local element type is available, propagate unification failure and retain instance checking.

### Task 189. Specialize bare rewrite lemmas against equality goals

A bare lemma may still quantify its operands. Restrict matching to equalities and use the same matched expression in the replacement and the substitution motive. The wrong endpoint must still fail.

### Task 190. Prioritize natural scalar action projections

Following the general scalar action search first exhausted the bound on additive groups. The early pass prioritizes the natural action projections while leaving the ordinary search available.

### Task 191. Apply named arguments and specialize injectivity proofs

An identifier after apply can supply a function argument or start the next tactic. Test the boundary and reject an application to the wrong operand.

### Task 192. Reclaim transient expressions at typed declaration boundaries

Elaboration and type inference each allocate large transient graphs. Mark only the reachable suffix, preserve payloads and force type and equality caches to miss after a relocation. Run all declaration checks on the moved roots. Derive the self-hosted emitter argument count from the model path list to avoid omitting provenance inputs.

### Task 193. Reduce natural multiplication within the literal range

A primitive operation over natural numbers cannot use wrapping arithmetic. Test products on either side of the word limit, including zero and the first overflowing square.

### Task 194. Reuse structurally identical live universe levels

Level normalization repeatedly rebuilt identical nodes. A lookup must validate all fields and reject stale identifiers after a rollback. The evaluator tests cover cache collisions and undefined entries.

### Task 195. Infer membership for applied Set carriers

Instance search exhausted its bound on sets of ring homomorphisms. A head match alone cannot justify choosing an instance. Infer and compare the entire candidate type.

### Task 196. Resolve applied multiplicative aliases and tag projections

A carrier alias can hide both an instance and a projection. Check the expanded carrier for definitional equality and validate the resulting application.

### Task 197. Preserve carrier aliases for additive instance search

Reducing an alias too early selected an operation on its representation. Keep the alias through synthesis so its additive group determines addition. Preserving unreduced operand types across all arithmetic broke StatementOC. Limit the change to addition on applied carriers.

### Task 198. Stop application parsing at declaration attributes

Application parsing consumed the next declaration attribute as an argument. Check the bracket in all three argument paths.

### Task 199. Defer open expected types until arguments are known

An early result hint could assign a placeholder before parsing a dependent argument. Wait for the argument, then use the expected goal for missing exact parameters.

### Task 200. Infer equality placeholders from the active goal

The type of a placeholder could trigger an incorrect reparse of a natural operand. Preserve the expected carrier and check both endpoints.

### Task 201. Match nested rewrite operands and close completed goals

A finished inner rewrite consumed a tactic belonging to the enclosing proof. Check residual equality goals before parsing a continuation. Leave other goals open for explicit continuations as required by tactics_suite.

### Task 202. Elaborate multiplicative homomorphism fields and additive map laws

A function field alone does not prove a homomorphism. Check the identity and product fields too, including a mutation that sends one to zero.

### Task 203. Preserve multiplicative tags when elaborating products

Normalizing through a multiplicative tag can select multiplication on the representation instead of transported addition. Restrict the carrier choice to multiplication on tagged aliases and test both taggedSum and StatementOC.

### Task 205. Elaborate exhaustive nondependent Option matches

A match needs a checked eliminator application. Check both branch types, require exhaustive patterns and lift the expected result under the new binder. Compare nested matches and malformed alternatives against Lean.

### Task 206. Distinguish source and imported string literals by their bytes

Both literal paths discarded every byte, so reflexivity accepted distinct strings. Use the same exact interning table on both paths. Probe through collisions and reject unequal strings including proper prefixes.

### Task 207. Quote closed monomorphic global constants

A quoted identifier must denote a resolved constant. Validate the spelling against the canonical name and test the resulting expression against explicit Name.str and Expr.const applications.

### Task 208. Check positivity extension fields and dependent Option matches

The positivity evaluator's result depends on its optional order parameter. Specialize a lifted motive at each constructor and test that a proof for the empty case cannot be used in the other branch.

### Task 209. Check typed splices in unary constant quotations

The runtime representation of a quotation alone cannot determine the splice domain. Inspect the quoted type before reducing it to Expr. Reject raw expressions and unrelated quoted types.

### Task 210. Elaborate single return and Option match actions in do blocks

A terminal return uses Pure.pure with the expected result type. Test reduction against both Option constructors and reject a mismatched element or branch.

### Task 211. Isolate the Stage 2 run fixture in a unique directory

On macOS a mktemp template with a .lean suffix left the X characters literal. Concurrent suites collided on the same file. Create a private directory with mktemp -d and remove it after checking the exact output.

### Task 212. Defer unresolved instance arguments after result unification

An early instance loop in the working tree attempted goals containing unsolved arguments. StatementFL failed with that loop. Use the context-aware ready pass before parsing explicit arguments. Retain strict resolution at the declaration boundary.

### Task 214. Register checked unary positivity extensions

Attribute syntax requires an actual checked closure. Test the registered successor extension, an invalid head, an ill-typed field and a wrong record type.

### Task 215. Elaborate unary quoted Nat positivity matches

Checking just the type of a reflected expression loses its proposition. Require the unary positivity theorem to match the quoted application. Test wrong conclusions, invalid splices and missing assertions. The first Stage 2 comparison failed. Both corrected runs passed with unchanged Stage 1 MLIR.

### Task 216. Resolve inherited fields of monomorphic structures

Parent projections use a local index while parsing fields and a child projection after checking. Test both scopes, a non-record parent, repeated field and reversed proof. Repeated all gates after correcting the quoted expression emitter.

### Task 217. Check symbolic addition by one and finite index bounds

The parser used successor for adding one, while the kernel evaluated addition only for closed literals. Test a symbolic argument with right operand one and a false equality with right operand two. Check the bound under different index types. The first Stage 2 comparison lost instruction lists. Explicit arguments and separate ASCII operation names restored parity.

### Task 218. Elaborate integer casts in rational sums and nonnegativity of natural casts

An omitted coercion affected the additive carrier before equality checking. Test both casts and reject strict positivity at zero, equality to zero and an unjustified equality with an integer. Repeated all gates after correcting the quoted expression emitter.

### Task 219. Restore local binders for refine goals and infer anonymous have types

Saving only the number of binders lost the local names and types of sibling lambda goals. Check distinct names in both branches and reject a reference to the wrong branch.

### Task 220. Build inequality proofs for negation and positive difference bounds

Order reversal needs strict evidence. Reject a weak inequality, a reversed difference, a negative lower bound and a zero numerator offset.

### Task 221. Elaborate local instance proofs and extended natural notation

Resolving a class after the local context has been popped loses the instance required by the continuation. Test the computed projection, rejection of an ill-typed unused instance and rejection outside the declaration.

### Task 222. Preserve integer operands and resolve reverse disequality on natural bounds

An extra Int.cast on integer subtraction hid the operand from nested rewriting. Compare the numeric carrier constants before either cast path. Test a false absolute power conclusion and a false disequality.

### Task 223. Check natural induction branches with the imported Nat recursor

Treat branch labels and local scope as part of induction. Test an invalid base, invalid step, a missing hypothesis in the base branch and a duplicated branch label.

### Task 224. Parse predicate applications and relations under negation

Parsing just one atom after negation detached the argument of an applied predicate. Test application, equality, conjunction and equivalence scope and reject a stronger conclusion from a negated conjunction.

### Task 229. Transport local rewrites and normalize natural casts

Require a real match and check the instantiated equality in context. The wrong-site and missing-site tests reject invalid local rewrites.

### Task 230. Elaborate push_cast on goals and local hypotheses

Check conversion at the named hypothesis and require each requested target. Negative tests cover an unknown hypothesis and an invalid result.

### Task 231. Resolve relative opens and elaborate conditional bounds

Constructing temporary register names with String.append introduced propext. Explicit names restore constructive lowering. Negative fixtures check namespace leakage and reversed conditional branches.

### Task 232. Check conditional case splits and local rewrite closure

Check both branches against their transported goals. Wrong-branch and wrong-result tests require rejection.

### Task 233. Prefer modular ring projections for unit literals

A modular order rewrite worked with One.one and failed with the corresponding literal. Check both valid and invalid results after splitting the conditional.

### Preserve universe parameters when elaborating quotient expressions

Checking only Type missed a level mismatch in a Type* rewrite. Parse the named group before locating the carrier argument. Match declaration levels against the expected constant and use the appropriate side of an Iff when rewriting a hypothesis. The quotient_order test requires both equality and Iff rewrites. The negative tests reject a different element order and a proof of an unrelated proposition inside a nested proof block.

### Unify the propositions inside disequalities

An imported premise used Ne while surface inequality elaborated to Not applied to equality. Comparing the two application spines left the carrier undetermined. Extract the negated proposition before unifying and check the final application. Exercise a direct Sort parameter at a variable universe and require rejection of a different right operand and an incorrect order.

### Distinguish refinement goals from temporary inference variables

Probing a result type allocated temporary variables before the visible tail of a tuple. Refinement consumed the next tactic for the first temporary variable. Follow assignments in the elaborated term to locate pending goals. The completed proof must still pass resolution, closure and kernel checking. Test an inferred cyclicity witness with a final goal, then reject a missing tactic, an extra tactic and a wrong proof.

### Infer the function in a bijection before projecting its components

An unannotated local bijection left the function argument open even with an injectivity proof in the first constructor field. Constrain the open field type before elaborating the second field. Share equality goal specialization between ordinary injectivity calls and apply. Gate 7b checks an inferred unique preimage and rejects reversed image and cardinality equalities.

### Isolate alternatives in first

A syntactically complete tactic can produce a term of the wrong type. Check the result against the original goal after restoring the local context. Check syntax on the remaining alternatives even after one has succeeded. The negative tests cover exhausted choices, a missing term or alternative, an unknown tactic and an unclosed group.

### Check the endpoint of a positivity proof

A strict lower bound on a power proves disequality with zero. The right side must match the lower bound of the checked proof. The negative tests vary the base and the right side. A separate totient regression rejects a bound on a different exponent.

### Track context requirements through compaction

Substitution visited closed children repeatedly. Each expression now carries a four-bit summary. A high index or an unknown child yields zero, which requires the recursive algorithm. Reused slots must replace their previous summary. The scope-copy mutant in DeclRetention omits the move and violates ScopePreserved. Gate 7b checks projection, let and dependent arguments as well as a variable under fifteen binders.

### Preserve carrier names during instance search

After rewriting, a class argument can start with a lambda applied to a term. Inspecting only its syntactic head loses the name of the carrier. Full reduction can expose a different type such as the finite representation of a residue ring. Take head beta steps before ranking candidates. Full Mathlib and reduced imports can provide different candidates, so the positive regression imports Mathlib. Changing the residue still has to fail.

### Check every field after simplifying a product

Simplifying a tuple of units needs separate multiplication proofs on its components. A product can have componentwise negation without a registered distributivity instance for the entire product. Use the field types and the universe arguments of Prod.ext. Gate 7b changes the first field, the second field and the target independently.

### Close only the current case

A case marker introduces a sibling goal. The tactic lookahead walks across separators, so it could consume the next case while simplifying the current one. Check the immediate token before asking for a continuation. The first and second branches in simp_zpow require different power lemmas. A changed or missing branch fails.

### Keep rewriting after an explicit definition

Projection of a product can expose a multiplication by a unit. Recover the projected factors, prove each reduction with a library lemma and compose the proofs. When unfolding a definition before another rule, check for its actual occurrence before replacing it. An unrelated definition in unfold_kernel_name_bad must fail even though the target is true by conversion.

### Keep rewrite arguments in the caller's context

An imported rule can expose a subtype predicate as a lambda. A pattern variable from the caller must never be assigned a variable bound by that lambda. Lower a candidate before unification, require a successful lift back and keep the kernel check of the resulting proof. Gate 7b checks a range calculation, a different homomorphism, a nested constant argument and a dependent argument.

### Check the power shape before searching for identities

A trial of an unrelated monoid identity on a natural power can exhaust the expression arena before the applicable rule is reached. Use the head and exponent to order trials. A rigid type filter may reject distinct inductive heads, but the remaining candidates still require unification. Gate 7b exercises both product orders, an incorrect coefficient and a missing class instance.

### Parse a shared annotation before extending the context

A grouped lambda can refer to an outer type variable. Parse its domain once and lift it past earlier group members. A tactic name can also resolve to a global declaration. Inspect the binder and colon of a named case split before consuming an application argument. Gate 7b checks both forms and rejects a changed binder and a branch with the wrong result.

### Check each rewrite location independently

A rule used on a hypothesis and the goal can need different assignments. Elaborate the list separately under the local proof binder. Under negation, apply the opposite direction of the equivalence. Gate 7b checks both directions and rejects an absent source or an invalid conclusion.

### Inspect binders on both sides of the receiver

The result of applying a method to a subgroup can start with implicit element binders. Supply inference variables before parsing membership proofs. Preserve the distinction between ordinary and instance arguments. Gate 7b rejects interchanged elements and a change of subgroup.

### Separate cache placement from cache validity

Recursive substitutions with different fuel evicted one another from the same slot. Mix fuel into the slot calculation and retain all validity checks. The collision probe writes the wrong fuel into the requested slot and requires a miss.

### Discard class information when a registration changes

Resolving a class repeatedly normalized the same registered type. The first argument head is a scalar and needs no pointer into transient expressions. Store zero for an absent entry and encode a wildcard as one. Clear both fields when a registry slot is filled. Gate 3 checks reuse of a type index with a changed head and requires the missing reset to violate NoStaleHead. Gate 7b checks repeated product instances and rejects a component of the wrong type.
### Keep the self-hosted input list in step with new models

Adding a TLA+ model also changes the inputs to the emitter. Read the same file in Stage 0 and in the native emitter. Gate 4 enumerates the model files and Gate 8 compares the generated bytes. Keep the assembly of functions in MLIREmitter so that parser edits do not invalidate the separate arena and export proofs.

### Keep the word model constructive

The first cache slot model used the library operation Nat.xor. The namespace audit rejected its dependencies on propext and Classical.choice. Model the low bit by parity and recurse on half words with a decreasing width. transformXorWord relates the result to library xor for bounded operands. The original audit, hit, collision and separation checks remain in place.

### Respect universe conversion when generalizing a local fact

A dependent implication can have an imax level that reduces to zero. Comparing the arena index directly with zero lost the fact during a Nat split. Use the kernel level predicate. Gate 7b checks that an implication about zero is available in the zero branch and cannot prove the successor branch.

### Require a proof for every arithmetic simplification

A strict inequality can contradict equality after normalizing a product by zero. Construct the equality and use Nat.ne_of_lt. A disequality supplies the contradiction directly. For a product bound, derive the numeric inequality before applying monotonicity. Gate 7b changes the factor, the nonzero assumption and the projected component separately.

### Keep the modulus in the first argument

Congruence notation places the modulus after the operands. The declaration takes it first. Parse the entire suffix and preserve its expression under lifting. Gate 7b distinguishes the two relations and rejects a changed modulus or an invalid definitional equality.
### Start rewrite matching at the remaining binder

The parser can fill implicit arguments before the rewrite matcher sees a rule. Reading the original binder mask from bit zero then treated an explicit operand as an instance. In a quotient goal, exchanging two local variables changed whether the wrong assignment appeared to work. Consume one two-bit entry for each argument already present. The quotient regression uses the earlier local as the right operand. A second test changes the subgroup.

### Preserve the pre-match assignments through instance search

Class search can run inside a rewrite probe. Reusing its first save area destroyed the values needed to reject the probe. Use a separate range and check the alias mutant against ProbeKept. For membership, read the element universe from the membership constant before specializing a rule.

### Check simplification under both sides of a proposition

Unfolding a unit construction leaves equations about its value, the map and the cast. Each step requires a specialized lemma and a proof of the resulting proposition. Changed signs and changed right sides exercise rejection after the same reduction sequence.

### Preserve constant bounds during expression compaction

Repeated metavariable lookup traversed imported constants with no possible assignments. A nonzero bit certifies that every name is below the first surface metavariable. The word update proof covers preservation of neighboring bits. The retention model uses N = 3 with two possible bit values per slot. Gate 3 requires a missing bit transfer to violate BoundPreserved. Gate 7b tests projection after implicit argument inference and rejects the wrong component.

### Try a checked polynomial before general rewrites

Testing unrelated identities first delayed natural equalities with powers. Retain the general path on failure. Gate 7b changes the coefficient in a binomial expansion to check rejection.

### Supply argument constraints before elaborating a tactic

An iff projection with an implicit relation could leave the first tactic argument unconstrained. An immediately following local, possibly followed by .symm, or a known result side supplies an expected proposition. Verify each theorem application and let the kernel compare its result with the required proposition. Gate 7b changes the modulus relation, the given divisor, the result of cancellation and the lower bound. The self-host comparison caught a suffix calculation that the native evaluator did not implement. The symmetricSuffix theorem checks the two numeral constants used in the lowering.

### Keep a set value in scope until it is cleared

The set tactic previously required a later clear_value even when the proof used the definition throughout. For a transparent name, retain the term from before the binding and lift it by the de Bruijn index plus one. Check the defining equality and the entire continuation. Push resets a reused slot. On exit the value is discarded. Gate 3 makes nested values alias the parent slot and requires ValuePreserved to fail. Gate 7b exercises nested shadowing, the original explicit boundary and a proof about the wrong subgroup.

### Resolve branch assignments in their original context

An inferred exponent in a successor case still named a local when a recursor hypothesis was inserted. Substituting the assignment after lifting captured the hypothesis. Substitute in the branch context first. Gate 7b checks a witness and an inferred divisor under the successor binder. Changing the divisor causes rejection.

### Check both endpoints of a restored sum

Weak head reduction may expose several successors for a numeral addend. Recover the subtraction and compare its proposed restoration with both sides of the required equality. Gate 7b checks a different addend and a lower bound that is too weak.

### Keep tactic boundaries and implicit binders consistent

Looking at the current token while testing the next argument let a proof term consume the following tactic. Gate 7b places exact after a reflexive local proof and tests a set alias across the new local. Direct and explicit applications of Eq.refl check the two binder modes. A different operand must fail.

### Check the direction of equality transport

The substituted expression can match either side of the equality. Construct the motive from the source type and use symmetry for the reverse direction. Gate 7b changes the endpoint and the subgroup to check that an unrelated source or target is rejected.

### Separate inferred parameters from remaining premises

A rule may put an instance binder after an explicit argument that the goal determines. Stopping at the first explicit binder made that argument a new proof obligation. Use the binder modes through the conclusion, then trim only the open suffix within the number of newly applied arguments. Gate 7b checks polymorphic and concrete rules and a subgroup cardinality rule. Invalid premises still fail.

### Retain both endpoints when commuting a natural number bound

A cardinality bound can put a constant on either side of a product. Match the unchanged endpoint and both operands of the commuted expression. Use Nat.le_of_eq and Nat.le_trans to produce the requested inequality. Gate 7b changes the other endpoint in each rejection case.

### Infer the pointwise premise of a family extensionality rule

A subgroup equality has a carrier but no function domain. Specialize the family's extensionality rule and infer the predicate and domain from its next binder. Check the final application against the original equality. Gate 7b uses both subgroup and submonoid equalities and rejects proofs about the wrong member. The bootstrap comparison also checks that the serializer and self-host parser agree on the two constants for the name suffix.

### Preserve the expected type of a trailing lambda

In a term such as `refine rule fun x => ?_`, the binder type comes from the argument position. Refusing the keyword as an argument ends the application too soon. Parse the lambda with the expected type, including when the function has implicit parameters. Gate 7b checks a term, a proof with a hole and a subgroup equality. The rejection cases supply an incorrect result, an incorrect implication and a different subgroup.

### Look ahead to the end of a short rewrite list

A comma after a definition establishes that another rule follows. It gives no upper bound on the number remaining. The specialized equivalence step expects a closing bracket after the next name. Require that bracket before selecting the step. Gate 7b now rewrites both sides of an equivalence using three rules and rejects the same lists with incorrect endpoints.

### Eliminate both branches of a local disjunction

A source leaf can occur at any depth in the target. An injection proves the target only in that branch. Require an elimination proof for each source disjunction and lift the target into each branch. Gate 7b exercises nested propositions and equalities, then removes a necessary leaf in each rejection case.

### Preserve the locations and rule list of simp only

A local proof of membership supplies the forward direction of an equivalence. A proof of a simplified target needs the reverse direction. Build the transformations separately and check the body under the lifted local hypothesis. Gate 7b varies location, insertion order and missing rules.

### Compare both words of a universe argument list

A repeated substitution allocated distinct pointers for equal level lists. That prevented matching otherwise identical constants in the expression table. The list cache checks the current pool frontier, the value and the tail address. LevelListReuse forces a collision in one slot and rolls back allocation. Gate 3 requires IgnoreTail to violate Payload. Gate 7 checks nested polymorphic applications and rejects exchanged factors.

### Lift the target of each implication in constructor

For an equivalence, constructor must present implications in opposite directions. Moving the codomain under a binder changes de Bruijn indices. Lift it before elaborating the proof of each direction, then check the two arguments of Iff.intro together. Gate 7b checks membership, proposition variables and a repeated tactic, including malformed implications.

### Match the carrier when choosing an instance projection

Searching for a monoid on a local variable can exhaust the instance budget exploring unrelated ring classes. Compare the lifted carrier in the local group declaration with the requested variable. Keep the stronger requirement for a commutative parent. For quotients, inspect the carrier before and after unfolding. The priority pass keeps the original candidates and every candidate must still unify and solve its premises. Gate 7b tests both a quotient map and a product with a hidden quotient factor. A changed argument or product must fail.

### Accept both representations of a product projection

An explicit product extensionality argument can have a goal headed by an application of Prod.fst or Prod.snd. The kernel also uses primitive projections. Inspect the head and arity before choosing the field and operand. Preserve the side of the equality that contains the product. Gate 7b asks for both projections, tests signed units in nested pairs, and rejects a changed component.

### Delay numeral defaults inside product factors

When parsing a product without an expected type, a bare one can default to Nat before the opposite factor supplies its type. Use the other component only as an expected type. Reparse both factors through the original endpoints, preserving explicit annotations. Gate 7b rejects incompatible annotations and changed multiplicands.

### Invalidate type entries on release without touching the retained prefix

The type table shares storage with the marks and forwarding addresses used during declaration retention. Clearing the entire prefix dirtied pages proportional to the size of the imported environment. Pack the generation above the type ID and advance it on both cleanup paths. Untagged marks and forwarding addresses cannot hit after that advance. Saturate at the first unrepresentable generation and leave caching disabled. Keep the independent equality cache invalidation and the scratch range initialization. The model mutates generation advance, and the lowering tests exercise old IDs, context restrictions and the live bound.

### Allocate one temporary range for each self-host input

Adding a 27th path put the byte copy at SSA ID 8100, already used for the offset of path 10. The verifier rejected the duplicate definition. Use the same stride for the argument, buffer controls and copied bytes. Prove the actual paths fit their 64-byte slots, that the slots fit the reserved region, and that the temporaries of every earlier path precede the next result. Keep MLIR verification and byte comparison of all bootstrap stages.

### Keep lowering constants visible in both evaluators

The bootstrap emitter resolved a qualified kernel constant. The self-hosted evaluator treated the final name as a projection and emitted four empty constant operands. Open the kernel namespace in the lowering module and reference the same definition by its local name. Compare the complete output after every bootstrap stage. A successful emission exit code alone did not detect the missing operands.

### Keep a nested elimination inside its witness binder

A proof of an existential can supply a conjunction whose type depends on the witness. Instantiate and lift that predicate in the new context. Bind the pair anonymously and split it before closing the outer branch. A trailing equality pattern applies substitution only at its final position. Gate 7b covers both rintro and obtain, including uniqueness and invalid choices of witness.

### Replay a dependent spine when changing a universe parameter

The levels of a constant are ordered by its declaration. A later type argument can determine a level that earlier arguments left open. Replace only the inferred parameter, preserve explicit levels and check each earlier application under the new head. Gate 7b checks nested products, reversed carriers, explicit levels and repeated parameters.

### Validate a section prefix before choosing names

Testing only the first binder in a variable command misses a later dependent name. Replaying the entire command also adds unrelated parameters and can expose hypotheses in theorem proofs. Parse each domain with the declaration grammar before recording the range. Track the dependencies of selected groups, then select individual names within a shared domain. Require a matching local for earlier names in an automatic instance. A declaration signature determines the section variables for a theorem.

Gate 7 checks adjacent commands, shadowing, dependent binders, dotted names and unused siblings. Empty groups, invalid domains, unmatched delimiters, out-of-scope proof hypotheses and extra arguments must fail. Use distinct SSA names when writing the validated range and moving the cursor. Gate 5 detected the duplicate name in the first lowering.

### Use the scalar parameter when ordering local field projections

A class can have arguments after its scalar type. Looking only at the final argument sends synthesis through unrelated global projections. Read the scalar parameter from the spine, retain local carrier applications and try matching field parents first. Check their types and arguments before returning a term. Gate 7b rejects mismatched scalar types and unrelated endomorphism equalities.

### Search local instances before trying carrier projections

An intermediate field can inhabit a higher universe. Inferring the sort of a binder from that field keeps the carrier level and its element types consistent. A projection must use the owner's arguments, including the original levels. A subalgebra can have different arguments, so infer its type before applying the next projection. Search the local context first and compare the projected proof's inferred type with the requested class.

A recursive candidate can ask for the same class on the same carrier. Matching the heads alone would also reject recursion on a smaller parameter. Require two application nodes with identical function and argument ids and a ground parent before returning failure for that candidate. The cycle tests distinguish a self-dependency from descent through a product. The carrier tests cover ordinary binders, instance binders, shadowing, coercion, application and a dependent choice.

### Preserve the universe and scalar action of a carrier

The elaborator selected the correct local instance but applied inferInstance at the default universe. Recover a missing level from the expected sort only when the declared result references the corresponding binder. Preserve explicit universe annotations. Test a polymorphic field and a mismatched fixed universe.

Comparing a subalgebra action against an inherited field action expanded two different semiring projection paths. Build the base scalar action using the field algebra and its tower, then infer and check the complete candidate type. Keep the local parent first. A shadowing local instance and a wrong module action must fail the same equality checks.

### Infer levels before introducing implicit arguments

An equivalence between two carriers can mention independent universes. Filling every level with zero before seeing the first argument forces an invalid constraint on the implicit binders. Match the declared input against the type of the local argument, then check each application as usual. When a sort argument changes a level, recheck earlier arguments and infer the new result type. Keep explicit levels fixed. The inherited application and locked level tests exercise both cases.

### Preserve the carrier of a power

Reducing a coerced field to a subtype obscured the source of the zero and one instances. Keep the original carrier when elaborating powers. Compare the type of the selected instance with the full class goal before using it.

A ring homomorphism can request a nonassociative parent through multiple projections. Use the corresponding associative class and preserve its local instance. The tests include a reversed homomorphism, unequal numerals and a projection that fails definitional equality.

### Validate an instantiated branch before leaving its context

A tactic can solve arguments of a proof term while leaving placeholders in the parsed expression. Substitute assignments in the proof and goal in the same context. The inferred type of the resulting proof must still convert to that goal. The mem_split regression combines a subgroup argument with disjunction cases.

A shared rewrite has a common rule range and two branch continuations. Restore the rule cursor in the second context, then resume after the first continuation. A right-hand pair adds a disjunct binder before its fields. Lift both the disjunct type and the goal there. Reject malformed pairs, out-of-scope names, unmatched branches and invalid second proofs.

### Keep the tail length when constructing a vector

The leading exclamation mark has different meanings before a bracket and an equals sign. Check the next byte before advancing the scanner. The vector constructor takes the tail length, so read elements with the carrier hint and then construct the function from right to left. The tests apply a literal to an index, bind one locally and cover the empty case. Length and carrier mismatches must fail.

A vector can occur as a local definition. An unrestricted value parser consumed the following body as an argument. Record the position of each token, including identifiers with multibyte letters. Limit the value parser only outside grouping delimiters. Restore the token count after either result. Test an indented continuation and a semicolon as well as a body aligned with its binder.

Applying a vector exposes equality transport in finite index elimination. A variable proof of a reflexive equality can prevent a syntactic constructor match. Require convertible endpoints, infer both proofs and check their types and their equivalence before applying the existing rule. Preserve the major premise when the rule shape differs, the indices differ or fuel runs out. Test a dependent family, distinct indices and a different claimed result.

### Infer a family universe from its codomain

A recursor motive can have a function type ending in a sort. Compare the two result sorts after peeling a matching number of binders. The resulting universe proposal still has to type-check with the full binder domains. Keep explicit universe lists fixed. Gate 7 rejects wrong domains, wrong results and incompatible explicit levels.

### Separate the explicit term marker from level annotations

The marker in `@Eq.rec` exposes implicit arguments. Only a following universe list fixes the levels. Look up the actual constant and recheck the typed application after inferring a missing level. Keep the evaluator's recursor environment synchronized with the lowered calls.

### Resolve application arguments in their original local context

The unifier revisited both children of concrete applications before comparing each parent again. Use kernel definitional equality when both name bounds exclude holes and the unifier, local and kernel depths coincide. Keep the recursive path for unresolved arguments.

Matching a predicate application can fix the predicate and its index while leaving the index type unassigned. Limit refinement to a direct reference to an earlier ordinary type parameter in the same call at the same depth. Infer the solution type, check its sort and pass it to the usual unifier. Keep all subsequent term checks. Test mismatches of index, predicate and local binder.

### Check the numerical propositions used by a rewrite

A valuation rewrite supplies nonzero factors and a non-divisibility proof. Evaluating the product alone cannot discharge these premises. Use the decision procedure on closed numerical propositions. For divisibility, apply the remainder implication under the negated hypothesis, then check the resulting proof. Exercise the individual premises and the complete valuation calculation. Reject a zero factor, a true divisibility assertion under negation and a different final value.

### Keep the expected type through parentheses

The parser failed on parenthesized anonymous constructors when the outer expected type differed from the inner annotation. Read a trailing type at the matching delimiter and elaborate fields against the annotated carrier. A mismatched proof of membership must still fail.

Each fixed precedence transition was consuming a nesting frame. Charge the limit when parsing a nested expression and keep the bound of 64. Test nested subgroup operations inside a typed proof and reject incorrect fields at the same depth.

### Close group equations by transport

A tactic token and an applicable rewrite do not prove the goal. Search ordered group equations using the inferred carrier, solve the final equation and transport the proof back through each step. Use the same mechanism for the identity laws in bare simp. Check that changing the order of factors or dropping the unit norm hypothesis prevents closure.

### Keep the target of a group calculation

A rewrite followed by `group` can leave a product associated on just one side. Start with cancellation and associativity on explicit multiplication operands. The full rewrite search remains available if those steps cannot build a proof. Validate the proof against the incoming target, including the reversed orientation. Reordering factors without a commutation proof must fail.

### Preserve the target of a prefix cast

The operand of `↑` belongs to the cast. Clearing the type hint at an application boundary discarded the intended target. Retain that target, infer the type of the converted term and check it. For equality and disequality, wait until the left type is known before converting a natural right operand. Test both distinct operands and an invalid source type.

### Resolve the membership expression under the witness binder

A collection after a membership binder can refer to the new witness. Reusing the outer expression captured a different variable in a shadowing example. Infer a provisional domain, parse the expression under the binder and check its membership proposition. Test a dependent collection, conflicting names and missing membership evidence.

### Check both endpoints of a calculation

Each placeholder inherits the preceding right endpoint. Validate the proof at every line, compose checked equalities with transitivity and check the whole result against the enclosing proposition. Limit line proofs by the column of their starting token. Test incorrect endpoints, a false middle link and a misaligned tactic.

### Elaborate cardinalities before exploring unrelated instances

A subgroup can appear as a coercion to a sort or as a subtype. Match the actual carrier and give its finite or nonempty instance priority. The finite subtype rule can contain `fun x => p x` even when the goal uses a named predicate. Match only a fresh predicate on the nearest binder, check the domain and run the ordinary scope and occurs checks in the outer context. Verify the resulting application. Keep tests with a missing ambient instance and a changed subgroup conclusion.

### Compare complete group applications

After witness substitution, an expression can contain both `Mul.mul` and `HMul.hMul`. Check arity before extracting operands. Instantiate associativity with the semigroup obtained from the local group and compare its inferred type with the oriented equation before applying symmetry. Check the final proof at the original goal. Cover reordered and repeated factors with negative examples.

### Stop local proofs before the enclosing tactic resumes

An unbounded `by` after `have` let a final `simp` consume the next local declaration. That changed the goal at a later `apply`. Parse a local tactic proof with the declaration column as its indentation boundary, then restore the surrounding limit. Test nested tactics, a changed conclusion and an unproved local proposition.

### Resolve membership types before applying an order proof

A nested argument can assign the carrier variable of a membership proof. Comparing its stale type with the domain of a subgroup inclusion misses the implicit element. Resolve assignments on both sides before checking definitional equality. Preserve ordinary application on mismatch. Test applications followed by another argument and reject results with the wrong carrier element or subgroup.

### Compare applied lambdas after substitution

Comparing a lambda body with a partially applied constant can unfold a large definition on an arbitrary bound variable. The actual application can substitute a value that makes the comparison immediate. If either function is a lambda, defer structural application comparison until weak head reduction. A failed fast path cannot establish equality. Test a closure on an explicit set, a local equality proof and unequal endpoints.

### Keep single equation simplification scoped to its rule

A list of membership rules and a single equation have different elaboration paths. Check the delimiters, resolve the declared name and reject an unknown or shadowed identifier before attempting a single equation. Transport the proof of the rewritten goal back through the equation. An invalid residual goal or an unrelated rule must fail.

### Check a positivity premise after resolving its numeral

A later local proof can determine the multiplier of a cancellation lemma. Once the argument is resolved, distinguish a positive natural literal from a symbolic successor or a power. Guard subtraction by a strict nonzero test. A positive right operand alone cannot justify a strict inequality. Compare the inferred type with the complete proposition, including its left operand.

### Preserve type arguments in dependent coercions

Applying a bundled map can expose its result as a lambda applied to the input. Reducing the entire quotient before matching loses the expected subgroup. Instantiate just the immediate binder. Unify the result against the original expected type and check the complete application, including an explicitly supplied subgroup.

### Use parent types to build inherited records

The multiplication and identity fields of a subgroup belong to two different parents. Infer the parent type after applying each constructor to the actual type and instance. Check each named field at its domain and check the final term. Reject duplicate, missing or unknown field names and proofs for the wrong product or inverse.

### Expose the witness before specializing a rewrite

An existential introduction supplies a witness but the expected proposition can still be a lambda application. Instantiate its body before finding rewrite sites. Keep the original expected proposition for the enclosing proof. Check both a power map and a product, including witnesses that leave the rewritten equality open.

### Preserve proofs during predicate simplification

Simplifying a set predicate at all locations can change the target and several hypotheses together. Check the equation at each occurrence. Rebind a changed fact to the old proof in a scoped let, lifting the continuation under the new binder. Exercise multiple facts, an additional rewrite, reversed products, unrelated targets and mismatched elements.

### Keep pending declaration names separate from domain binders

A name in a nested quantified type occupied the same slot as the enclosing parameter. This hid the parameter and made a name from its domain visible outside the quantifier. Store pending parameter names separately, prove separation for the 64 permitted slots and reject use of a nested name outside its scope.

### Preserve explicit alternatives after a rewrite

A goal can be convertible even though rewriting has left a tactic to run. Preserve the continuation for `first` under the same syntactic reflexivity rule used for explicit closing tactics. Test both directions, an impossible equality and a block without a successful alternative.

### Inspect both sides before searching for cancellations

A single simplifier rule can occur with different arguments on both sides. Specialize it again for each additional reduction and check the replacement by conversion. Look for group factors that fit the cancellation rule before elaborating a lemma. Keep the full proof check and the ordinary fallback. Gate 7 changes a factor and the expected inverse product in separate rejection cases.

### Keep the full application depth in a rewrite motive

Lifting at a depth limit of 32 left an outer variable unchanged inside a dependent power, so a new binder captured its reference. Use the same 128 levels as rewrite type inference for both terms of the lift. Check nested binary applications at and beyond the former limit. Changing the innermost variable must still fail.

### Check every branch of finite elimination

A tactic can close the first case and leave later ones false. Prove the zero case by empty elimination. At successor size check the head and the entire smaller tail, using the same script boundaries. Gate 7 checks two nested finite variables and rejects a proposition failing at the final index.

### Match a local rule before requesting its arguments

A universally quantified local rule can determine an index from its conclusion. Specialize its explicit arguments and check the resulting application. Check a finite branch after reducing the applied motive. Require a changing, convertible target for an explicit dsimp step and check the proof against the original branch.

### Keep separators inside tactic arguments local

A lookahead that ignores brackets can mistake a comma in a rewrite list for a tuple. A local type annotation can also hide the expected type of the enclosing proof. Test nested tactics both directly and inside constructors. Reject mismatched goals, annotations and fields.

### Preserve dependencies when destructuring a product

A trailing premise can depend on all three components. Instantiate the product recursor with the original motive before introducing names. Check both the displayed tuple and a premise using the innermost projection. Changing the component order must fail.

### Require a closed goal before accepting done

A final done contributes no proof term. Bound each parenthesized alternative to its prefix and demand complete consumption and a checked result before advancing. Exercise the last alternative and reject an unsolved final branch of a finite split.

### Preserve rule identity in a reduced search table

An entry at index zero of a restricted table can denote rule eleven in the full group tactic. Passing the original index enables the operand matcher on long products. Exercise reassociation through seven factors and reject an exchange of the final two.

### Check the point of a subset inclusion

A subset premise quantifies over a point. Match the set and select the point of the membership goal before solving the premise. A proof about a different point must fail even when its set agrees.

### Check the complete multiplication after operand matching

The two multiplication constants have different implicit parameters. Matching only their heads can miss a homomorphism rewrite. Use corresponding operands to infer the missing parameters, then unify the complete terms. The tests reject a changed factor and a repeated factor.

### Resolve the witness before entering a dependent predicate

Lifting a term with open assignments under a later universal binder can shift the local variables of a solved refinement. Resolve the assignments in their original context. Keep the witness in Exists.intro and check the complete application. Test a pair homomorphism whose multiplication proof uses independent projection subgoals.

### Keep product identity equivalences typed

A product identity can contain another product. Check the input against the specialized left side of the imported equivalence. Compose the nested equivalence under conjunction before introducing the new hypothesis. Reject a nonidentity right side and conclusions about the wrong factor.

### Shift complete arguments when substituting under binders

The remaining depth after reaching a bound variable can be too small to lift its replacement. An application with a product of unit groups exposed an unchanged variable inside an instance argument. Test a dependent product homomorphism with a nonconstant exponent, and reject changing the projected component or the map.

### Infer remaining arguments of projected rules

Field notation can supply the subgroup while leaving its element implicit. Use elaborator inference on the open function, match its conclusion to the goal, and check the finished application. Exercise both field notation and an explicit subgroup argument. A premise about a different element must fail.

### Check identity membership at the rewritten element

A local rewrite can turn a commutator into the identity. The membership theorem needs the subgroup instance of the actual container. Check both a single equation and a chain of two. Reject a different element and an incomplete chain.

### Preserve eliminator order when a tactic swaps the goals

The names and their propositions move together when swap exchanges the pending cases. Restore the original order before applying Or.elim. Test distinct and repeated names, a wrong proof in either branch and an attempt to use the tactic without its imported provider.

### Expose the quantifier of a local rewrite theorem

An existential predicate applied to its witness can produce a universally quantified theorem. Matching the unreduced application misses the binder. Expose that application before inferring the arguments. A local function has no global constant identifier. Compare its binder index and arity before checking the arguments. Test a rewritten hypothesis, a nested witness, and incorrect conclusions and indices.

### Repeated operations on product components

Simplifying a product multiplication exposes multiplication of the components. A test for the same head in the new expression can stop before simplifying the nested pair. Test for the whole source term in the replacement, bound the iteration, and check each equality. Exercise a repeated operation, an incorrect exponent and a missing rule.

### Check every relation in a chain of natural number bounds

A calc line can use equality in a proof of an inequality. Check that line at its own declared type. Transport reflexivity along a checked equality to build the bound, then compose adjacent bounds. Reject a reversed proof, a changed endpoint or an unknown term.

### Keep local collection abbreviations out of the first rewrite search

Expanding the set in a membership goal can expose a second candidate for the same rule. Matching inside a generating set before the visible member changes the inferred arguments. Recognize the lifted local expansion and search the element first. Check the instantiated equality and the complete proof of membership.

### Supply the product domain before parsing the first component

A signed power followed by multiplication needs a base type before the parser reaches the first comma. If the expected type reduces to a product and lookahead indicates a tuple, pass its first type to that expression. Keep deferred annotations and projections on their original paths. Exercise a nested product and mutations to its exponent, multiplier and second component.

### Count parser depth across nested tactic sequences

A tactic that rewrites a hypothesis parses the continuation in a new context. Repeating the tactic can consume many frames before the last term. Use one bounded limit at all parser entries and test repeated rewrites and deep motives with matching and mismatched conclusions.

### Keep pair elimination binders in scope

Inserting a hidden pair after parsing the continuation used a lift with depth 128. A deep reference could point to an adjacent hypothesis, causing a wrong source proof to pass when the kernel checked the generated term. Push the hidden pair before its projections and parse the continuation in that context. Check correct and incorrect neighbors at 72 and 172 nested have bindings.

### Budget for the proof term after elaboration

Each `have` may add a lambda and an application. A long continuation can parse successfully and still exhaust a shorter kernel traversal at declaration closure. Cover both explicit proof blocks and lists of rewrites. Change their final conclusions to check rejection after the entire continuation.

## 2026-12-28 - Check exported bodies and version-specific inductives

### Require a checked declaration before reporting success

An exporter can emit a header and exit zero after a missing declaration. An expression ID of zero is also legitimate in NDJSON. Translate every expression definition and reference by the same offset. Check the header, the body and the final declaration count separately. The stream mutant clears a previous error and must fail `Acceptance`. Gate 7 covers a valid theorem, a wrong body, an empty stream after a header, a repeated header and a late parse error.

### Track the context of a recursive occurrence

Treating every function domain as a forbidden position rejects the type of a successor constructor. The constructor telescope, field types, and the domains inside field types have different positivity requirements. `generatedConstructorGuards` checks direct recursion, a negative field and a result with the wrong head. The 3.2 export tests keep minor premise counts separate from the number of computation rules.

### Test universe equivalence across exporters

A change in the nesting of a maximum can expose a missing conversion. `Level.covers` gives a sufficient bound for removing a redundant operand. The metatheory checks the rule for every valuation. `generatedLevelBounds` includes unrelated parameters and exhausted fuel to guard against overly broad reductions.

### Require the primitive signature before enabling equality reduction

The standalone export of `eq_of_heq` needs the registered reflexivity constructor. A different inductive can have the same arities and the same recursor flag. The reader checks the universe parameter, the domains, the result index and both arguments of the constructor result before registration. The regression suite exports an inductive with a proposition as its index and renames it to `Eq`. The original must check. The renamed copy must fail.

### Compare maxima in both directions

The exporter and the checker can group the same three-level maximum differently. A structural comparison with one swap misses this case. `Level.boundedBy` checks every summand, and `eval_equivalent` proves the two bounds imply the same natural number under every valuation. Gate 7 drops a summand on each side separately. Both mutations must fail.

### Separate the width of a literal from the width of a table reference

The first natural number above the word range occurs in both standard library exports. Retain the numeric overflow check on every index. Once a quoted literal overflows, re-read the entire decimal string into an exact prefix table. A separate tag keeps its identifier out of word arithmetic. Gate 7 repeats the same value under a new expression index and compares it with a neighbor, zero and a different number with the same low word. It also checks both sides of the decimal length limit.

### Measure the cost of touching sparse columns

The guest used transparent huge pages. A small input dirtied many widely separated columns. Check wall time, system time and peak RSS on identical exports. Use bounded cache prefixes with full key checks. Name lookup now follows a dense bucket chain and compares complete decoded components. `shared_bucket` and `bucket_repeat` cover distinct and repeated entries in one chain.

### Check reads on both sides of the block boundary

The selector consumes one byte before the file reader starts. Place a UTF-8 continuation across that boundary, test whole and partial final blocks, and reject a malformed tail. The `NDJsonBuffer` mutant discards one byte and violates `NoByteLost`.

### Reserve the self-host inputs before allocating strings

The larger provenance list reached the old 4 KiB scratch limit. `selfHostSpecPathsFit` now checks the same boundary the emitter uses. The Stage 1 and 2 byte comparison also caught different evaluation of a conditional constant. Both stages now take the three cache sizes directly from the same specification.

### Validate arithmetic operations before accelerating them

A name and a function type can match a primitive even when the body behaves differently. Check the equations with open arguments and register each operation only after its prerequisites pass. The regression suite renames two unrelated definitions to `Nat.add` and `Nat.beq`. Their original proofs must pass and the proofs that depend on primitive behavior must fail.

Crossing the word boundary also needs a common literal representation. Reuse the same decimal prefix table for computed results and imported literals. The suite changes only the expected result in five separate exports.

### Check both branches of an impredicative universe

In `Fin.noConfusion` an inferred motive had universe `imax 1 (imax 0 u)` and the expected universe was `u`. At zero the outer `imax` returns zero. Otherwise the right side is at least one. The regression raises the domain to universe two to rule out a general erasure of the left side. `List.below` separately tests cancellation of successors inside a maximum.

## 2026-12-29 - Distinguish primitive names from checked declarations

A name alone cannot justify a quotient reduction or a logical axiom. Check the signature, kind, dependencies and safety before registration. Keep an unused placeholder out of the environment and reject its use. The NDJSON tests change each primitive type and quotient kind, then try a reference to an unused placeholder.

A recursor can eliminate a neutral structure using projections. Restrict this expansion to a checked nonrecursive single constructor type without indices in a data universe. The tests include an abstract product and a generated bit-vector equality proof.

## 2026-12-29 - Prove positivity inside a maximum

A level with a maximum at the root can still be positive for every assignment. Checking for an outer successor missed the dependent type in `DecidableRel`. Reuse the bound checker to find a lower bound of one. The universe regression suite keeps a negative control with a strictly larger domain.

## 2026-12-29 - Preserve opaque heads during conversion

The export environment retained the definition tag when it cleared the body of a theorem or opaque value. Delta reduction read expression zero as a body. This lost the type of an opaque proof and identified two distinct opaque constants. Require a present value on every delta path. The regression changes one argument of `Eq.refl` from one opaque natural number to another and requires rejection by both stages.

Reducing a conditional before expanding the recursive function on the other side can reveal a common head. Keep the target local to the reduction call and compare every argument afterward. An aligned head alone cannot establish conversion.

## 2026-12-29 - Compare checked literal payloads before unfolding

A changed Unicode scalar forced a long reduction through character conversion and UTF-8 encoding. Keep the type and all decoded values next to the checked expression. The negative tests change one scalar or one byte. The positive tests compare separately parsed copies and exercise ordinary string reduction. The quotient cases cover both result universes and reject an altered result sort.

## 2026-12-29 - Separate a grouped recursor from its major

The nested List recursor for Syntax has no shared type parameter. Its major has one. Carry both counts through reduction and keep each equation pending until all types and rule bodies pass. The group tests change an owner, field, member order, universe, equation or computed result and require rejection on both stages. The larger emitter reached the former 16 million value cap. The evaluator now partitions the same allocation with room for 23 million values. `selfHostEvalArenaBounds` and stage comparisons guard both boundaries.

## 2026-12-29 - Compare maxima below an impredicative maximum

In `Trans.noConfusion` the same maximum appears in two orders under `imax`. Compare the two arguments separately in both directions. A test dropping one summand and a test changing the zero condition both require rejection.

## 2026-12-29 - Keep the scope bound with the expression

Long telescopes exceeded the four-bit scope code and repeatedly traversed unchanged children. The slot's live word has room for both certificates. Test a substitution through 17 binders and reject the adjacent variable. Check scope and identifier bounds on retained expressions and check both dropped-copy mutations.

## 2026-12-29 - Leave the line unchanged until its shape is known

Speculative parsing cannot consume part of a line and then silently accept the remaining bytes. Restrict the short path to exact layouts and compare the consumed byte count with the input length. Retry the full parser from offset zero on a mismatch. The tests preserve an entire expression DAG while changing key order, whitespace and escapes. They also reject trailing data, missing digits, leading zeros, bad binder keys and self-references.

## 2026-12-29 - Check arguments before discarding a telescope

Instantiating a long codomain after each argument copies parts of the expression repeatedly. Batch at most 32 arguments in a traversal and check every argument against its instantiated domain. The tests put an ignored argument in the wrong type and change a variable across the 32-argument split. The first lookup used a library operation whose dependencies exceeded the kernel allowlist. A structurally recursive lookup now has a separate proof of agreement with the library.

## 2026-12-29 - Equal binder depth does not identify a context

The export checker reused equality of two proofs of True when it later compared two unrelated natural variables at depth two. The two comparisons shared the same expression IDs. Removing the earlier theorem made the bad export fail. Store the arena generation and the identity of the last pushed binder. Restore the parent stamp when popping and disable new open-context hits at saturation. The regression checks the altered theorem with and without the earlier equality. The `UseDepth` mutant must fail `NoSiblingReuse`.

## 2026-12-29 - Preserve the surrounding scope during beta reduction

Repeated substitution traversed large lambda bodies once per argument. A single substitution is sound when the checker can peel the entire sequence of lambdas. On any gap the evaluator resumes ordinary reduction. The tests apply a lambda to three open arguments, keep a new binder in the result and change an argument without changing the claimed value. The proof checks any successful batch against sequential beta steps. The axiom audit also checks the generated match lemmas, so the specification lists each constructor explicitly.

## 2026-12-29 - Preserve summands when comparing universe bounds

Factoring a common successor hid a maximum from the two-way comparison in `List.map_eq_mapTR`. Distribute the successor across each visible maximum. Simplify trivial function sorts before a long sequence of binders consumes the comparison budget. Test one missing summand as well as a valid regrouping. The exported representation function for `Simp.Config` also exceeded the old scope depth. Match the scope and inference budgets, and require rejection of a deep unbound argument in that same declaration.

The first version passed the export tests and failed `level_spines.lean`. Source elaboration extracts a parameter from the outer successor in `Type u`. Give those two callers a valuation-preserving operation that exposes the common successor. Retain both the source tests and the export tests.

## 2026-12-29 - Check the entire arithmetic recursion

Division and remainder use a helper with an explicit counter. Matching the outer definition cannot establish the helper's behavior. Check each recursive branch in a fresh context, type-check the recursive call with its evidence, then verify the outer arguments. Mutations now change a worker body and the public definition independently. Both changes leave ordinary type-correct definitions, and both invalidate the expected arithmetic results.

The self-host evaluator resolved a new private helper to the name of an existing source elaborator helper. This changed the Stage 2 output. Use distinct helper names across the lowering modules and retain the byte comparison of all three stages.

## 2026-12-29 - Check wide results independently

A 64-bit platform size can be represented in Lean by the natural number 2^64. This exceeds the largest word even though many quotients and remainders fit. Test both sides of the word boundary, including truncation and zero divisors. A shared result literal can be the dividend itself. Give the altered result a separate expression index to avoid changing both the proposition and its witness.

## 2026-12-29 - Propagate emission errors

An interpolation error can leave a string value containing the rest of the output. The previous emitter accepted that string, so a later verification step had to detect the incomplete file. Check both the result tag and the sticky error flag before opening the output. The anti-quine gate now mutates one hash interpolation and requires exit code 1 and no output file.

## 2026-12-29 - Zero-field structure eta

Neither side of a comparison between two variables has a constructor head. Test eta with two neutral terms. Require complete application of the same checked structure type, and reject the analogous change for a record with data or an enumeration.

An exhaustive wildcard match on `Expr` pulled in `Classical.choice` and `propext` through the match compiler. Listing the remaining constructors explicitly restored the constructive dependency closure. The namespace audit caught the change at the kernel boundary.

## 2026-12-29 - Preserve type-checking boundaries when batching

Conversion repeatedly recovered the type of each prefix of a dependent application. Collect the arguments and substitute them in one pass through a visible codomain. If reduction is needed to expose a function type, apply the pending substitutions before reduction. Check the scope before using the recovery cache. Keep full argument verification in the ordinary inference path. The shared-telescope regression passes through proof and data contexts in one stream and changes the second result.

## 2026-12-29 - Compare complete applications first

Conversion of differently headed partial functions can produce large nested case splits. For `Int.emod_add_mul_ediv`, profiling counted 6,946,234 expression allocations before changing the order and 344,444 afterward. For stream input, defer the prefix comparison until the whole terms have reduced. Do not use the head difference to decide equality. Check `Fin.reverseInduction` and `Nat.mul_lt_mul_left` to cover the deeper reduction of arithmetic tests.

## 2026-12-29 - Check the arguments of a recursor equation

Arity and scope alone cannot distinguish a constructor field from a constant in the same position. Match the minor and every field, then validate the major, parameters, indices and local arguments for each recursive call. Compare field domains at the correct binder depth and allow reduction of wrappers such as `optParam`. The mutation tests replace a field and a recursive major with zero. The positive `Lean.Syntax.getHeadInfo?` export exercises a constructor with a default field.

## 2026-12-29 - Treat export capabilities as claims

A single constructor alone does not authorize eta. In format 3.2 the producer may provide projections and disable eta. Check the flags against the declaration and retain the constructor for eta only after validating all field dependencies. The differential suite holds the record term fixed and turns off eta and projections independently.

## 2026-12-29 - Separate universe bounds from conversion

A field can type-check and still live above its result family. Infer each field under the constructor prefix and check its level, including the impredicativity exception. A structural comparison misses valid bounds such as `imax u v <= max u v`. Specialize one unresolved parameter and require both cases to succeed. The tests force a false bound in each branch and preserve the earlier conversion behavior on 3.1 exports.

## 2026-12-29 - Reduce wide majors on demand

A word-only constructor view left natural recursion stuck at 2^64 even when the predecessor fit in one word. Reuse checked decimal subtraction and encode the exact result before the recursor matches its rule. A separate test checks a power followed by a remainder. Check the two operation registrations and all operand bounds before using repeated squaring. Product bounds and the loop invariant are independent of the exponent size.

## 2026-12-29 - Expand only authorized constructors and recursors

Checking only empty structures misses records of proofs, functions into unit-like types and constructors with missing arguments. Cache a positive result by family only when it takes no parameters or universe arguments. Compare missing arguments in a fresh context and require the complete comparison to succeed. A fieldless K constructor still needs the same type as the major at the supplied indices.

## 2026-12-29 - Separate virtual address space from physical memory

A zero-filled heap can fail before reading the first byte on a Linux machine with less available commit than the sparse reservation. Map the columns privately on Linux and check the mapping sentinel before use. The release status also gates acceptance. The `IgnoreFailure` mutant enters the reader after failed allocation. The Linux CLI test limits address space to 1 GiB and requires exit 2 on an otherwise valid input through both file and stdin. Check the hash of the export lowering itself in each bootstrap stage.

## 2026-12-29 - Separate name and projection permissions

The export uses zero for an anonymous name. The kernel uses zero for a missing declaration. Reserve a disjoint slot when the stream uses an anonymous symbol. An inductive group can have a member with projections even when eta is disabled. Preserve checked field types for that member and test removal of its projection flag and an unsupported request on a second member.

## 2026-12-29 - Check reduced field types consistently

A transparent type abbreviation can hide a direct recursive field or the result family of a function field. A structural check of the original application can fail even when its head reduces to that family. Check the exposed type for strict positivity and use the exposed result in the recursor equation. The negative test changes a valid abbreviation to a well-typed function space with the recursive type in its domain.

## 2026-12-29 - Preserve record boundaries in the buffered reader

Read a batch only within a filled block. Check all eight bytes before writing any of them, and retain a byte for the scalar path. The tests place a legal record boundary and an illegal unescaped newline at each of eight byte offsets. Compare the batch scanner with the scalar stdin reader. The constructive check uses natural-number equality because a generic byte membership test introduces axioms into the executable specification.

## 2026-12-29 - Retry conversion after a bounded reduction

A cached head from a short search stopped a later comparison of `UInt8.not_neg_one` before its arithmetic could reduce. Mark incomplete heads with their exact budget and propagate exhaustion through cache hits. Retrying large literal counts exposed expensive recursive descent through shifts. Check the shift base and successor equations with fresh variables before evaluating closed operands. The negative controls change only the right side of the equality or the body of a well-typed shift that still satisfies its zero equation.

## 2026-12-29 - Compare predecessors only at constructor demand

Expanding a positive literal into a successor during conversion recreated the same literal during weak head reduction. Failed speculative comparisons allocated the same three nodes repeatedly. Match the other head first and use a strictly smaller literal only on a matching successor. The regression suite checks both orientations, wrong predecessors and an exported four-byte decoding theorem that exercises the conversion path.

## 2026-12-29 - Keep reduction at the complete application

A failed prefix comparison of integer sums unfolded subtraction under a binder and compared recursive tables at adjacent large indices. This exhausted the list pool. A constant-headed prefix now requires a comparison of the constants and every argument. On failure, reduce the full applications. The tests check an exported Int32 proof and change the first argument while leaving the last one identical.

## 2026-12-29 - Match a recursor after unfolding its function

The application reducer found the correct function but searched for an iota rule on the original expression. A definition wrapping a partly applied recursor therefore stopped before matching its constructor. Use the reduced function for both the lookup and the fallback. Test a closed constructor, an open major, an incorrect result and an exported linear expression conversion.

## 2026-12-29 - Large expression maps and decimal indices

The earlier legacy scanner saturated an oversized index at a value outside the old table. Increasing capacity made that value a legal reference and allowed distinct indices to alias. Check the decimal prefix and final digit before accumulation. `tests/cli_ndjson.sh` crosses the former 2^21 boundary and checks the last legal legacy index, its successor, a missing reference, a duplicate, and both sides of the unsigned word limit on each stage.

## 2026-12-29 - Conversion of selected terms

Reducing both sides of a branch equation to weak head form can force the same expensive value twice. Keep the target folded during a search and require equality of every level or conversion of the entire resulting application. A closed lambda body permits postponing a speculative argument comparison, never skipping type inference. `tests/cli_ndjson.sh` changes the selected value in both orientations, a projected sum argument and the type of a discarded input.

## 2026-12-29 - Recursor allocation

Rebuilding a recursor application with fresh expression IDs defeats the next reduction cache lookup. Check the allocation frontier and the complete payload before reusing a candidate. Include the cell constructor in `reduceRecFnEnv` so the typed interpreter evaluates the same nested calls in the iota test. The miss and rollback tests still exercise fresh allocation.

## 2026-12-29 - Applications produced by iota reduction

A recursor rule can return an application whose head is already present on the other side. Unfolding both terms before comparing them caused repeated arithmetic reductions in an ordinal proof. Keep the head folded and compare the complete applications. `tests/cli_ndjson.sh` swaps two open arguments of an addition under a Boolean recursor and requires rejection of the resulting reflexivity proof.

## 2026-12-29 - Conversion of successive offsets

A failed comparison of the left arguments can force a large common base. Expose registered addition and compare the concrete successor counts on the right before ordinary congruence. `tests/cli_ndjson.sh` checks both orientations, a folded list, distinct offsets and a counterexample to machine-word wrapping.

## 2026-12-29 - Temporary slots in checked declarations

A complete stream filled the expression arena while the failing declaration passed alone. Keep input nodes and reclaim only the temporary suffix allocated by a successful check. The next root must advance past all binder stamps. Advancing only the previous root can reuse a binder stamp on a recycled slot. `StreamRelease_Mutant.cfg` exposes this collision. `tests/cli_ndjson.sh` checks a stream with multiple releases, reuses earlier definitions under binders, then requires rejection of a changed last theorem.

## 2026-12-29 - Retain small reduction budgets in the cache

The `UInt64.not_neg_one` proof descends through 64 bit operations. A 1,024-step head budget stopped inside the recursion. Retry at a smaller budget repeated work below 32 because those results were never cached. Use 2,048 steps for stream conversion and memoize positive budgets with the same completion check at every depth. The CLI suite checks both word widths and changes only the target of each proof.

## 2026-12-29 - Compare a lambda against the entire recursor application

In `mergeSortTR₂.run._mutual.eq_def`, comparing a partially applied recursor against a partially applied lambda introduced more binders and traversed both branches repeatedly. Test head identifiers before converting the prefix, including zero for a lambda head. Conversion of the complete terms can now contract the lambda with all arguments in place. The CLI suite keeps the merge-sort equation and the swapped-argument beta controls.

## 2026-12-29 - Reuse checks on shared constructor domains

Repeated conjunctions can represent a binary tree with two edges to one node at each level. The positivity traversal and the field sort check both expanded the shared subtrees. Reuse absence of recursive constants only for the same visit, negative mode, expression and remaining depth. Push ordinary stamped binders when checking fields. The fixture builds 36 shared levels in official Lean and moves the family from a direct field into a negative position in the rejection test.

## 2026-12-29 - Expose paired let bodies before forcing definitions

One side of the division loop equation was a let and the other was an applied lambda returning a let. Forcing either side to weak head form unfolded the loop. Contract the immediate lambda first and instantiate both let bodies before comparing again. Variables outside a discharged argument spine keep their adjusted index through exact live-node reuse. The two negative tests change a let value and a lambda argument independently.

## 2026-12-29 - Account for local arguments on grouped fields

A recursive field can return a nested family after taking arguments. The recursive major then applies the field to local variables and the shared prefix starts above both fields and locals. Check the order, domains and universe arguments and retain full equation type checking. The mutation repeats a same-typed argument. Exact comparison caches a successful pair at its original generation and depth to avoid expanding both sides of a shared telescope.

## 2026-12-29 - Target primitives before unfolding their arguments

Declaration order can put natural addition after its type class projection. Trying that direction first evaluated both branches of a large computation. Search the projection for the registered primitive first and retain reverse conversion on a miss. The negative case repeats the first operand.

## 2026-12-29 - Check a deep type through declaration conversion

A larger scope budget let a function reach inference, but the comparison of its inferred type with the declared telescope still stopped at 512. Check both paths on the same 1,100-binder function and reject a reference one slot beyond the outer binder. Unfinished substitutions now set the sticky kernel error flag unless the return is justified by an identity case.

## 2026-12-29 - Separate expression depth from the binder count

A long sequence of constructor applications can exceed the number of live binders by thousands. Use a separate expression limit and preserve the context table bounds. The regression changes the argument of the innermost successor to a type after exporting 10,000 applications with Lean.

## 2026-12-29 - Resume bounded conversion only after progress

Deep beta reductions can exceed a single head budget even when the declaration is small. Continue from a changed root when the counter advances and there is no kernel error. Compare the terms after the last pass. The negative control changes the target to a different local proposition.

## 2026-12-29 - Keep the Arena build reproducible from a checkout

A release checksum identifies one executable but leaves the build outside the Arena job. The Linux development shell pins the Lean toolchain through Elan and provides all four LLVM 23 tools through LLVM_BIN. The Arena can run the normal make build target and the resulting self-test with no per-release URL or digest in the command.

## 2026-12-29 - Keep projections lazy when extending head reduction

Continuing reduction of every subcomparison forced fields discarded by a projection. Match the applied parameters to the projection's lambda telescope and defer speculative comparison of its argument. Still compare the selected fields. For a blocked recursor with no new root, increase depth at most once after a budget event. Changing the selected field or the expected constructor must fail.

## 2026-12-29 - Compare a common producer before projecting

Applying projection reduction unconditionally forced the same expensive operation twice in `Lean.Runtime.Big.subInPlace._unary.eq_def`. Preserve congruence for two inputs with a common head. Test `sameProducer` alongside `projectionCost`. A stalled reduction on an open term can also spend the larger budget on an irrelevant branch, so the increased budget now requires a closed root.

## 2026-12-29 - Check the minors of small predicate recursors

A 3.2 export can omit all equations while retaining one minor premise per constructor. A loop over equations cannot validate those premises. The predicate block checks each domain against the motive applied to the declared constructor. `duplicatePredicateCase` substitutes another constructor of the same family in both signatures. The shared domains still agree, so only checking the shared prefix would miss this case.

## 2026-12-29 - Check impredicativity across the entire block

The first predicate implementation checked the flag of each member separately. A local Arena run exposed a false acceptance when exactly one member was impredicative. Compare each Boolean with that of the first member before installing headers. `mixedImp0` and `mixedImp1` start from a valid block and flip exactly one flag.

## 2026-12-29 - Check every member before granting nested positivity

Being an inductive family with one parameter says nothing about variance. `Contra` stores a function whose domain uses its parameter. The unary checker requires either the parameter itself or a peer applied to the same variable. `negativeContainer` substitutes `Contra` into a nested argument. `wrongStem` changes the expected result of an actual nested reduction. The axiom audit also requires constructive tests for variable indices and heads. The derived expression equality instance introduces `Classical.choice`.

## 2026-12-29 - Distinguish a comparison miss from a demonstrated conflict

Small input files can allocate millions of intermediate terms. At a multi-argument contraction the arena frontier can trigger the full table size. All cache keys, fuel and generation checks stay intact. This change exposed repeated reductions of a shared base after comparing unequal natural offsets. `wrongAnchor` exercises the conflict path. `heldMulOffset` checks that distinct arguments to multiplication by zero can still give equal results.

## 2026-12-29 - Validate nested minors in the absence of computation rules

A predicate recursor can omit every computation rule. Checking those rules alone leaves the minor premises unchecked. The reader specializes the constructor at each closed family, matches the fields and their hypotheses in order, then checks the constructor application. `badDirectHyp` and `badContainerHyp` replace each recursive premise in turn with a different well-typed proposition. `badSmallConstructor` and `badSmallCount` test the constructor and nested count checks.

## 2026-12-29 - Keep positivity under a predicate lambda local to its carrier

A witness constructor stores evidence at an index. Only a checked constructor of that form permits a recursive predicate argument. `negativeWitness` changes the positive body to a function with a recursive domain. `badWitnessHyp` and `badIndexHyp` change well-typed but necessary premises. `Duplex38` checks two fields and a different carrier and index type. The stage comparison also caught an unqualified name collision between specification and lowering functions. Use distinct names in modules consumed by the self-hosted emitter.

## 2026-12-29 - Check the major before traversing a recursive branch

A neutral Boolean recursor can have a recursive minor premise that contains the entire remaining loop. Comparing that premise first expanded hundreds of calls even when the two major arguments already differed. Check both application arities before changing the order. `wrongMajor` and `wrongMinor` each change one comparison. `selectedMajor` checks that reduction can still ignore the unselected branch.

## 2026-12-29 - Avoid rebuilding a shared subtree after a slot collision

One displaced child can give a fresh identifier to every application that contains it. The rebuild table now packs the last two identifiers per slot. This changes candidate selection only. Neither candidate carries a type or proof verdict. Check each ID again before reading its fields. The evaluator tests include a stale first candidate with a valid second one, a changed payload, an undefined node and a stale fallback.

## 2026-12-29 - Defer arithmetic expansion only for closed operands

Unfolding a primitive after a blocked reduction can replicate its recursive worker. Deferring every such expansion lost conversions on variables. `lowerKernelWhnfMode` checks the cached scope code and the head budget counter. Unknown scope still permits the ordinary body. The tests compare a product after a long recursion, mutate the product and keep two open arithmetic identities.

## 2026-12-29 - Count both application nodes of a binary sum

An expression with 20,000 nested additions has a path of at least 40,000 applications. A unary chain alone did not exercise it. Doubling the conversion budget as well overflowed the native stack in a speculative comparison. Only the scope walk gets a larger budget. `kInferSpine` checks siblings at a common depth and `kPrefix` shares the prefix budget with the argument. `discardLarge` covers a discarded 48,000-step term. A negative test replaces the innermost operand with its type. `erasedEq` exercises a transparent definition with a closed result after more than one lambda.

## 2026-12-29 - Account for intermediate expressions in the rebuild cache

A small input can generate millions of nodes during reduction. Collisions in the input-sized table caused repeated allocations and more work for later comparisons. The table grows inside an unused range of the virtual heap. `rebuildExpandedHitAndMiss` runs the typed operations against a high slot just above and below the frontier threshold and changes one payload word.

## 2026-12-29 - Check the recurrence before advancing a projected worker

Reducing each step of a structural lookup independently repeated the traversal during targeted head reduction. A symbolic trial is valid only for the same closed worker, projection, constructor prefix, tail and predecessor. A list update can look like a cell before head reduction. Scanning for a run of eight registered constructor applications first avoids testing that shape. `entryChanged` halves its predecessor and `entryAdded` changes the result. Mutations reject the answers that would have followed from treating those functions as ordinary lookups.

## 2026-12-29 - Carry across the decimal input limit

A shift and a multiplication can produce far more digits than a literal in the input. A sum can cross the same boundary even when both operands still fit. Use the limb reducer before a wide successor, sum or product. Reuse a run only after comparing its parent, endpoint and limb. The `carryAcross` control adds two copies of `2^13606`, shifts by 13,607 and checks both the correct result and an altered result. `MagnitudeRuns` drops the limb comparison in the mutation test.

## 2026-12-29 - Bound the intermediate before choosing a division algorithm

An export timed out after 90 seconds. Sampling showed repeated shifted subtraction, and a debugger identified a 19,307-limb input divided by two. When the divisor is at most 2^32, the preceding remainder and the next digit fit together in a 64-bit word. `limbHalf`, `limbRadixQuot`, `limbRadixMod`, `limbQuotCarry` and `limbShortMod` cover that path. `limbModEdge` checks the complement test for doubling close to the word limit. Check a zero exponent and bases zero or one before bounding the exponent. `limbOneMax` and `limbZeroMax` check the exponent 4,294,967,295. The `LimbScratch` mutant aliases the next square with the live base.

## 2026-12-29 - Check both bitwise branches and isolate name slots

A matching operation name and truth table do not fix the worker equations. Check both zero inputs and the full recursive call in each branch. A counter wrapped in `WellFounded.Nat.eager` needs a check of the discriminant and both branches under their proof binders. The controls alter the table, the worker entry and the odd branch independently. Inductive blocks can also change the temporary group registers between declarations. `limbRegistrationDisjoint` checks their order against every new selector, and `limbRegistrationKeys` checks the names supplied to the emitter.

## 2026-12-29 - Check all words when sharing packed natural values

A run table can spend one slot per limb on irregular values. Store dense values as pairs and compare each occupied word before reusing a record. `magHashExamples` checks three pairs of distinct inputs that choose the same initial slot. The export tests change the first, middle and last pair separately. The `PackedMagnitudes` mutation omits the high word and violates `ExactValue`.

## 2026-12-29 - Restrict iterative reduction to recursors with trailing arguments

Evaluating a returned function one argument at a time used stack depth on each recursive call. A loop over every closed recursor also forced nested computations on the previous `blockedReduction` test. Require at least one argument after the major premise on entry. `spineDriveSkipMajor` checks this boundary. The swapped-argument cases distinguish replay order and `spineNested` exercises a 2,400-step computation under multiplication.

## 2026-12-29 - Check both field offsets and row strides

Five independent arrays made a substitution lookup read up to five cache lines. A row keeps the fields together. The slot calculation must be identical for the read and write paths. `memoRowDisjoint` proves uniqueness for fields within a row, and the lowered probes seed the new physical addresses. `MemoRows` catches a one-word overlap between adjacent rows.

## 2026-12-29 - Check progress with and without fair scheduling

An idle step can repeat before a worker finishes. The earlier configurations had no scheduling assumption. IronTLA 1.6.2 reported a liveness violation at the final unfinished step. Model idling explicitly and require weak fairness for the worker in `Spec`. The `Unfair` controls keep the same transitions and remove only that assumption. They must violate `Done` and `Complete`. CI builds IronTLA 1.6.2 from the checked release commit and reports the checker output on a failed model.

## 2026-12-29 - Compare distinct copies of let expressions under applications

Lifting a field type across a recursor telescope produced a second copy of a `let`. The signature check compared applications and binders but rejected distinct let nodes before looking at their children. Outer weak head reduction kept the application intact. Check the type, value and body in order. The `LetWitness` regression changes only the rule lambda's copy and keeps the constructor signature unchanged.

## 2026-12-29 - Resolving a variable before the substitution cache

A variable has no expression children to visit. Probing and filling a five-word row for it can evict a useful compound substitution. [PROVED: Lean 4] `instantiateLeafSerial` and `instantiateLeafSingle` identify the result with serial and single substitution. The scope and fuel exits still precede the dispatch. [DIFF-TESTED: Lean 4] The file and stdin suites require `leafNested`, `leafCaptured` and `leafOrder` to pass and reject an altered right-hand side for each.

## 2026-12-29 - An instance-name prefix is insufficient for the audit

The earlier auxiliary filter matched every occurrence of `.inst`. This also matched ordinary substitution definitions. A wildcard branch in the first variable-dispatch specification introduced axiom dependencies in Lean's match code. A direct axiom report exposed them. Spell out the other constructors and require instance registration in Lean's environment for the instance filter. The audit now tests an ordinary name beginning with `inst`. [PROVED: Lean 4] The corrected dispatch has no axiom dependencies. The updated audit rejected the earlier wildcard implementation.

## 2026-12-29 - Filtering rebuild candidates before reading the expression

A reduction lookup probes the newest and previous entries. Reading five fields for a collision can fetch unrelated memory. A packed hash fragment can exclude a candidate before those reads. [PROVED: Lean 4] The expression limit fits in 28 bits. The candidate still needs a live ID, a definition flag and exact field equality. [MODEL-CHECKED: IronTLA] `RebuildProbe` explores allocation, rewind and reallocation with a many-to-one hint. Its mutant returns a distinct payload with the same hint. The evaluator tests include a first-entry mismatch with a correct fallback, and a matching hint with a wrong field.

## 2026-12-29 - Check literal suffixes during construction

A valid long string exhausted the depth budget when inference first visited the completed list. Check each suffix before linking it into a longer one so ordinary inference can reuse its checked type. Keep the bound and the final wrapper check. [PROVED: Lean 4] A successful checked list equals the original expansion and each suffix passed the predicate. [MODEL-CHECKED: IronTLA] `LiteralSuffix` covers lengths 0 through 5. Ignoring one failed cell breaks `CheckedSuffix`. [DIFF-TESTED: Lean 4] The differential suite also exercises expanded 2,304-element strings and byte arrays and rejects a change near the head of each list.

## 2026-12-29 - Check proof types before reducing transports

Comparing two proofs of an array bound unfolded a recursive computation on a symbolic argument inside a transport. Try the proof rule before searching two transparent definitions. [PROVED: Lean 4] `earlyProofPairLowering` requires two recovered proposition types and conversion of those types. `proofPairConversion` proves heterogeneous equality of proof terms given equal propositions. [MODEL-CHECKED: IronTLA] `ProofTrial` rejects a skipped type comparison. [DIFF-TESTED: Lean 4] File and stdin controls exercise different transports and reject a changed equality witness and unequal data of the same type.

## 2026-12-29 - Validate variable indices against the binder stack

An exported variable at index 4,096 failed before scope checking because the reader interpreted the index as a row token count. [PROVED: Lean 4] `ndBVarInScope` relates the reader range to actual depth under the context capacity. [DIFF-TESTED: Lean 4] The official export at depth 8,192 reaches the outermost binder. Removing one binder from both type and term leaves a dangling reference. The suite rejects it and the first out-of-range index through files and stdin.

## 2026-12-29 - Avoid evaluating an unused branch during conversion

Congruence compared two large recursive computations in a branch that two empty lists never select. When both final arguments are lambdas, first try a bounded reduction of each full application. [PROVED: Lean 4] `branchAgreementConversion` composes the two reduction witnesses when they reach one live result, assuming a symmetric and transitive conversion relation. [MODEL-CHECKED: IronTLA] `BranchTrial` fails if the right result is ignored. [DIFF-TESTED: Lean 4] The list examples accept both constructors and reject a change to either selected branch.

The first trial used the same control path for a successful comparison and a beta redex. A match whose last argument was a lambda incorrectly triggered substitution on a non-lambda function. [PROVED: Lean 4] `betaDispatchLowering` and `betaOperandLowering` require a lambda in function position. Both the caller and the contraction check the tag.

## 2026-12-29 - Share the domain check for both binder forms

The Lean specification checked domains for both lambdas and dependent function types. The native lambda path only compared bodies. Both now use the dependent function path after verifying matching tags. [PROVED: Lean 4] `equalBindersLowering` recovers the original conjunction and `equalBindersEvidence` requires both comparisons. [DIFF-TESTED: Lean 4] A natural-number domain alias works in the exported equality. Replacing it with `Bool` fails without changing the identity body.

## 2026-12-29 - Preserve embedded zero in decoded literals

An escaped zero in a string literal collided with the scratch buffer terminator. Use an internal marker outside UTF-8 and restore the scalar before constructing the checked list. [PROVED: Lean 4] The byte encoding is injective on 0 through 244 and has no internal terminator. [MODEL-CHECKED: IronTLA] `LiteralZero` detects truncation. [DIFF-TESTED: Lean 4] The tests include an explicit `Char.ofNat 0` expansion, repeated zeros, a change following a zero, invalid raw bytes and a zero inside a key. Official Lean exports a plain name, two names that differ only after zero and another with scalar 255. A duplicate component and an incorrect sum both fail.

## 2026-12-29 - Check let bodies in their own scope

Substituting every checked value into nested bodies duplicates work in the exported `ConLeche.Driver.Schedule.run`. A body that type checks with an abstract variable needs substitution only in its type. Other bodies can depend on the value by conversion. `tests/cli_ndjson.sh` exercises both cases and changes a checked value, a dependent equality and a pair initializer. `LetTrial` checks that every trial restores the enclosing scope before either path continues.

Limiting the entire inference recursion made a 5,628-binding example expand its remaining values during fallback. Apply the bound only to comparison. `sharedChain` exercises 1,024 linked initializers and `wrong_sharedChain` changes the innermost one.

## 2026-12-29 - Compare a lambda application before unfolding its named counterpart

The application of a two-argument lambda can agree with a transparent application before either head is unfolded. Comparing their unfolded forms first can require much more work in a deeply nested match. `sharedBeta` and `sharedBetaTail` test full contraction and a remaining argument. Changing the final argument must fail both checks.

## 2026-12-29 - Check nested products by their constructor and compare complete recursor applications

A unary container rule misses a recursive field inside a list of pairs. The reader now checks both product signatures and marks only the second parameter as positive for nested data. `PairTree` and `TwinTree` require the correct recursive field even when the product has a different name. The `NestedProduct` mutant omits the constructor check and violates `ProductEvidence`.

Reducing a recursor on an open major before exposing a transparent wrapper can spend the reduction budget on different subexpressions. Specialize a small wrapper and check the full applications. `wrapPair` compares `PSigma.casesOn` and `PSigma.rec` with a large branch. The negative case swaps two bound arguments of the same type.

## 2026-12-29 - Compute application metadata from its two children

An application has no third expression child. The general allocation rule read all three candidate summaries and selected among every constructor. `appSummaryLowering` equates the specialized result with the generic expression summary. `appSummaryWord` checks the live bit, scope decoding and word bound, including an unknown child scope.

## 2026-12-29 - Check indexed mutual predicates in both export formats

A group of closed predicates can carry different numbers of indices and several recursive premises. Checking only the major type misses a changed index inside a recursive call. Compare the complete application to each motive and inspect the corresponding field, its lifted indices and the order of its induction hypotheses. Reject missing equations in 3.1 and unexpected equations in 3.2. The `RelationBlock` mutant ignores equation validation and violates `ExactCalls`.

Self-hosting the larger lowering exhausted the 23 million value slots. The evaluator retains its allocation checks and sticky failure flag. `selfHostEvalArenaBounds` now covers the size in bytes as well as separation of all three sub-arenas.

The native project audit also loads specification and metatheory modules outside the emitter import graph. Its combined token count reached the previous 1048576 entry limit. Derive all four column offsets from one capacity, prove their separation and the byte bound, and keep the overflow rejection. Gate 7d exercises the complete project and altered inputs.

## 2026-12-29 - Compare the result of an applied projection

Two functions can agree at the supplied inputs while their partially applied forms differ. Trying to compare the functions first expanded a large chain of algebra structures. Defer speculative congruence when the prefix already supplies a further argument to a projected function. `projectedCall` checks equal results at distinct inputs. Its negative control changes the input to the identity function.

Unconditionally unfolding applied projections made small inputs more expensive. Keep the prefix comparison for small arguments. Two large arithmetic operands also made eager conversion slower. Check the declared field type before deferring the prefix. `projectedLarge` covers two distinct applications with 183 nodes apiece. Its negative control changes the final input.

## 2026-12-29 - Move parameters at the field boundary

A shared parameter and an earlier field have different offsets after inserting motives and minors. Lift at the number of preceding fields before moving the whole field under the remaining binders. The regression suite swaps same-typed local arguments and substitutes a local for a shared parameter. It also checks that both formats reject a duplicated argument in a hypothesis.

## 2026-12-29 - Bound comparison during let generalization

When a fresh variable stands for the value of a let, a failing comparison can expand a ring operation into its implementation before retrying with the actual value. At 32 recursive comparison levels the polynomial prefix completes through ordinary substitution. Retain the full inference budget outside the speculative comparison. The regression changes the first initializer in a dependent chain and requires rejection.

## 2026-12-29 - Check the proposition before comparing witnesses

Congruence on existential constructors can unfold large data that need not agree. Check the two proof types first. A common constructor only selects the trial. The regression suite changes a witness without supplying its proof and tries to exchange distinct elements of a subtype.

## 2026-12-29 - Compare a bound function at the point of application

A composition may first convert its input and then apply a bound function. Comparing the function to the composition before supplying the point can expand large unrelated types. Require conversion of the entire application and exercise the two orientations with changed points.

## 2026-12-29 - Inductive indices hidden by abbreviations

A relation with result `FramePair A` can have two more indices than the visible binders suggest. Check the original type, expose its outer binders, infer the expanded type and compare it with the original. Require the full arity after reduction. `Relates` and `Related38` test both export formats with matching changes to the index count on the family and recursor, plus an invalid argument to the abbreviation.

## 2026-12-29 - A projection may compare unrelated functions at equal points

In `MvPolynomial.rename_comp_expand` one argument to a function projection has 11 nodes and the other has 261. Comparing the underlying maps before their values spent minutes unfolding definitions. Require distinct transparent heads for this mixed case and retain ordinary conversion of the full terms. The two point substitutions in `tests/cli_ndjson.sh` must fail.

Different heads alone caused an unrelated field-theory export to exceed 93 seconds. Restrict the change to the case where one argument is the penultimate operand of the other. Both operand orders retain the full conversion check.

## 2026-12-29 - Parameter count is independent of field count

Two exported projections had 17 and 18 parameters. The receiver scan stopped at 16 even with a 16,384-slot scratch row. Bound the scan by that row and prove each write and reverse read lies before `OFF_WORK_B`. Test several parameter positions through a dependent field and reject mismatched field types, an absent field and an invalid target.

## 2026-12-29 - Blocked structure elimination during a shallow reduction

`ConLeche.Frontend.Olean.Emit.block_spec` eliminated the pair produced by a fold. A shallow attempt ran out of depth while inferring the pair type. The surrounding reduction cached a stuck recursor without a depth tag. Treat missing structure type evidence as an incomplete reduction. `missingMajorIncomplete` covers the saturated counter case too. Retain the original type and owner checks on each retry.

## 2026-12-29 - A shared transport can hide a mismatch between intermediate types

`MeasureTheory.measurePreserving_piUnique` compared a proof under `Eq.ndrec` with the previous transport. Comparing intermediate arguments first took the allocation count past 200 million expressions before the checker rejected the theorem. Try proof irrelevance on the complete terms first when one occurs as the third argument from the end of the other. Require both proposition sorts and conversion of their types. The same syntactic shape with natural-number results must still distinguish different values.

## 2026-12-29 - Avoid abstracting short chains of let bindings

An extra attempt under an abstract binder can dominate checking a short value-dependent chain. `Lean.Runtime.Big.shlLoop._unary.eq_def` has at most five consecutive bindings and exceeded a ten-second limit in isolation. Applying a 16-binding threshold to every row also delayed `ConLeche.Driver.Schedule.run`, whose longest run has 13 bindings. That threshold still missed the 14-binding proof of `ConLeche.Cached.NatBinOp.ofName?_none`. Start theorem trials at eight bindings. Keep the two-binding rule on definitions and restore the previous mode after the declaration check. `letWindow7` and `letWindow8` require the initializer to establish the last proof. Replacing that proof with a natural number must fail in file and stdin modes on both stages.

## 2026-12-29 - Keep dictionary indices separate from kernel symbols

A namespace prefix need not consume a declaration slot. Keep the original parent and component for uniqueness and translate the primary recursor back to its source index before checking the parent. A first draft put the next slot counter at the same address as a temporary relation flag. `EmptyStem` then failed at its nested inductive block. `limbRegistrationDisjoint` now checks both relation registers and the slot counter alongside the persistent selectors. The shifted-name tests exercise both readers and reject a changed parent, a duplicate unused name and a changed proof.

## 2026-12-29 - Check the types of proofs under opaque heads

An opaque theorem has a checked type even when its body is unavailable to conversion. Requiring two bodies before testing proof irrelevance caused `OrthonormalBasis.same_orientation_iff_det_eq_det` to exhaust the expression arena while reducing a transport. Check the two propositions first and keep the two-body condition on the unfolding search. The `opaqueValue` and `opaqueValueRev` mutations expose the hidden body of a natural number. Both must fail.

## 2026-12-29 - Require each constructor before using nested sums

`Lean.PersistentHashMap.Node` contains an array of a three-parameter sum whose single-payload constructor exposes the recursive field. The number of fields alone cannot distinguish a payload from a function that consumes it. Check the full type and every constructor signature. `choice_negative` changes the payload container to a negative one. The other mutations change a field count, a result and a constructor in the auxiliary recursor. The `NestedProduct` mutant omits the last constructor check.

## 2026-12-29 - Check the payload of a list wrapper

The nested fields in `Cedar.Spec.Value` use a list and a list of pairs behind distinct wrappers. Matching only the wrapper arity would admit a list of functions with a negative occurrence. Check the list and product declarations and compare the wrapper constructor against the exact positive shape. `badBagField` and `badGraphField` substitute previously checked wrappers whose field signatures contain negative occurrences. Both nested declarations must fail.

## 2026-12-29 - Validate every payload in a polymorphic sum

`Cedar.Validation.Qualified` stores its sole type parameter in either constructor. The monomorphic peer rule cannot justify a constructor with a universe argument. Compare the full result including that argument, track the parameter under successive binders and require every field to be a direct copy. `negativePacket` changes the final constructor to contain a function domain, after three matching constructors. `badPacketRec` changes the recursive equation independently.

## 2026-12-29 - Recover auxiliary parameters from the major

A nested recursor shares the outer parameters even when its own major is a product with two different parameters. `Cedar.Spec.Value._sizeOf_5_eq` requires the recursor on a neutral pair to compute through projections. Use the registered constructor from a published rule and preserve the full type application of the major. `auxiliaryPrefixParameters` proves the argument order for arbitrary spines. The tests compare in both directions and reject a substituted result.

## 2026-12-29 - Proof elimination at a shallow depth

A failed inference of the candidate constructor type left an equality recursor stuck in the completed head cache. A later check at greater depth reused it. `MissingType` now records exhaustion in `HeadBudget`. `missingProofIncomplete` covers both failed inferences. The transport tests check reduction and rejection of an altered conclusion. The separate `OrderedFinpartition.instUniqueZero._proof_1` export reproduces the cache failure.

## 2026-12-29 - A positive parameter before the comparator

The map value is the middle parameter. Reusing the last-argument rule would allow recursion in the comparator and reject a valid dictionary. Require the exact tree and both wrappers before splitting the fully applied map. The key and comparator are checked in forbidden mode. The tests cover three distinct type names, a contravariant value and a changed branch equation.

## 2026-12-29 - Strictly positive fields under other containers

The prior field scan accepted a bare parameter but missed a value stored under another checked unary container. The field scan now traverses only certified positions and codomains with closed constant domains. It verifies the parameter index at each binder depth and requires an exact result. `dataForbiddenDomain` excludes a parameter in the domain. The negative tests cover the domain and the recursor independently.

## 2026-12-29 - Check the first parameter independently

`StrictOrLazy` puts its recursive payload in the first branch. The field certificate proves that both parameters occur only in permitted positions. The occurrence check previously reached only the last one. Reuse the prefix traversal with field polarity on both arguments only for this certificate. The model distinguishes the first position and preserves the forbidden comparator of a map.

## 2026-12-29 - A fresh definition can keep the original declaration list

Copying a checked definition with a new generated name can preserve the original singleton group. Validating only membership rejects this export. Require the generated suffix, the same ordered level parameters and the exact original type and value before the ordinary declaration checks. The negative control for the body replaces it by a distinct expression that has the same type and reduces to the original. `DeclarationCopy` also checks that no copy can pass on metadata alone.

## 2026-12-29 - Recheck Boolean claims exported without a proof body

Some exports contain a closed Boolean equality without its original computation proof. A name pattern does not establish the result. Reconstruct a reflexivity witness and require kernel type inference and conversion against the actual proposition. Slot zero is reserved for the duration of that check and restored even on failure. The model tests a missing conversion check and the command tests a changed input and a changed safety flag.

## 2026-12-29 - Validate the source of a generated copy in either order

Dependency order can put a generated definition before the source named in its singleton group. Check its type and value immediately, then keep only the two name identifiers for the metadata comparison. Require every pair to resolve through checked transparent definitions before accepting the stream. The CLI tests reverse the declaration order and separately remove the source, replace its value and reverse its universe parameters.

## 2026-12-29 - Verify structure eliminators against the registered recursor

A generated structure eliminator inherits the inductive group. Follow the generated name back to the primary recursor and require its checked owner, type and level parameters. Verify each lambda domain and match the minor premise applied to the major premise's projections in order. The generated value must still type check. `tests/cli_ndjson.sh` changes the parent, a projection index and a name marker separately.

## 2026-12-29 - Limit speculative reduction under let binders

A body with many dependent bindings can spend most of its checking time pursuing conversions that require the actual values. Stop that speculative search earlier. The caller still substitutes and infers the body when a trial fails. Ordinary conversion and structural checking keep their existing limits. The CLI suite exercises the chain threshold and the dependent fallback.

## 2026-12-29 - Check the definition behind a named projection

A structure eliminator can call field accessors instead of using primitive projections. Check each application argument against the telescope and inspect the checked definition under its lambdas. Require the same owner, index and major premise in both encodings. The CLI tests replace a reference and the body of one accessor separately.

## 2026-12-29 - Preserve congruence on a shared projection prefix

Always unfolding records built by the same function caused `sameProducer` to reduce an expensive field before comparing its arguments. Keep congruence when a prefix is identical or the producer is unary. The new test changes the selected field of a shared multi-argument definition while retaining both record types. The kernel must reject the now unequal projections.

## 2026-12-29 - Separate the motive universe from the inductive parameters

Mutually recursive data can have indexed motives that quantify over a result universe even when the data types have no universe parameters. Reconstruct each recursive call with that universe and check every equation. Only modern propositional relations can omit their equations in this rule. The model tests both kinds. The CLI tests include a function field and change the elimination universe, recursive target, index count and number of equations.

## 2026-12-29 - Retain the binder while exposing the codomain sort

Reduction can inspect the type of a neutral proof under a dependent binder. Restoring the parent context immediately after inference loses that binder. Keep it active through reduction, then restore the parent before inspecting the result. The model records the live binder during this step. The CLI tests substitute `Nat` for the expected sort so that checking the body alone cannot suffice.

## 2026-12-29 - Weak head memo locality on graph proofs

For the 100-node path proof, repeated evaluation of the same closed recursors spent over 70 seconds in the smaller table. A larger table with sequential slots checked the same export in under 5 seconds in a local run. This observation describes that fixture only. `lowerHeadMemoSlot` proves the mask implements the prescribed modulus and bounds every slot. The heap and magnitude layout theorems check both adjacent regions.

## 2026-12-29 - Preserve shared function applications at the same point

Reducing both sides of a large function projection can unfold a common producer and expand its proof fields. That happened in `PrimeSpectrum.preimageEquivFiber`. When the final argument agrees and the two preceding applications have the same transparent head, compare the prefixes first. The new `wrong_samePoint` test changes the supplied function while keeping the point and producer fixed. It must fail conversion.

## 2026-12-29 - Check both decision routes before using natural division

The older division workers branch on a decision made from a second decision. Recognizing only the direct Boolean guard forced large remainders through repeated subtraction. Require both recursor rules and the proof-carrying arms to preserve the comparison result. `BitwiseGate` models missing evidence. `Decision34` and its mutations exercise the comparison, rule, workers and numeric results on both input paths.

## 2026-12-29 - Separate stream memo rows from the core allocation

A graph with 100 vertices fit the smaller working set, while repeated eviction exhausted the expression arena on 300 vertices. The core allocation has a stricter address bound than the stream allocation. Keep the original core limit and prove the final word of every stream row lies in the stream suffix after the packed arithmetic payload. Keep the identifier, generation and fuel checks on every cache hit.

## 2026-12-29 - Distinguish checked theorem bodies from definitions and opaque values

The Lean 4.34.1 kernel can unfold a theorem when reducing a recursor major. Erasing its body immediately blocked conversion in `Rat.instEncodable`. Store legacy theorem bodies only after the ordinary declaration and proposition checks. Keep the definition column clear to prevent recognition as a definition copy or primitive. The three `LegacyProof34` mutations check the kind, numeric result and proposition boundary.

## 2026-12-29 - Only open a proof required by a recursor

Opening theorem bodies during every conversion made `decodeFour` exceed 100 seconds. A recursor can request a checked theorem body only when matching fields of a proposition. Reapply all arguments in order, check the universe count and use ordinary reduction. The existing `decodeFour` export catches the excessive work during the CLI suite.

## 2026-12-29 - Give proof comparison and reduction separate limits

A shallow conversion limit pushed a chain of shared proofs into repeated substitution. The small proof of twelve conditional eliminations exceeded 12 seconds even though the abstract check took under 0.1 seconds at comparison depth 32. Keep one head pass of depth 16. `letTrialWindow` pins both limits. `proofCascade` checks the complete chain and a changed conclusion. `proofWindow` replaces a shared initializer with a proof of a different proposition.

## 2026-12-29 - Measure delta arguments after recognizing a lambda

The old trial spent up to 160 node visits on each remaining argument after an earlier step had failed. `deltaArgumentPreservation` checks that testing the function first preserves both substitution and ordinary fallback.

## 2026-12-29 - Select the let comparison limit by declaration kind

A larger comparison budget helps shared proof chains but spends extra work on unsuccessful trials in recursive definitions. The row kind already guides the start of a trial. Use it to select the cap as well. Check both boundaries, preserve the caller's smaller budget and check that changing a shared initializer still fails after substitution.

## 2026-12-29 - Contract applied lambda prefixes before comparing functions

Two unnamed application heads can have different arities. Comparing partial applications first can introduce a fresh binder in place of a supplied argument and expand unrelated definitions. When a lambda is exposed, replay the remaining arguments in order and compare the two complete results. The fixtures change the last argument on just one side and require rejection.

## 2026-12-29 - Compare projected operations at their supplied inputs

An instance can contain proof fields that have no effect on a particular operation. Trying congruence first can expand those fields. Deferring all binary operations also expands unrelated terms. The checker now recognizes a predicate with two applied first inputs or a variable-result operation with matching trailing arguments. The two negative fixtures change only the last input, so a shared operation head cannot decide equality.

## 2026-12-29 - Keep shared operation instances folded

Two occurrences of an operation can have different constant nodes and identical arguments. Reducing both before comparing the instance forced a large computation in the first 897067 rows of ConLeche. `sharedSubCopy` duplicates only the right constant and application nodes in a subtraction. `wrong_relatedInputs` changes the selected value under matching producer heads and must fail. Head agreement selects an order of comparison and gives no evidence for equality.
