# TitaniumLEAN (TLEAN) Specification-to-IR Traceability Matrix (`docs/TRACEABILITY.md`)

This matrix maps every formal Lean 4 specification, theorem, and TLA+ action/invariant to its auto-generated MLIR/LLVM IR target and verification test.

| Formal Spec / Artifact | Property / Rule | Generated IR Target (`generated/tlean_kernel.mlir`) | Verification Gate |
| :--- | :--- | :--- | :--- |
| `specs/lean/Titanium/Kernel/Level.lean` (`Level.eval`, `Level.normalize`) | Constructive universe evaluation & normalization (0 axioms) | `@tlean_level_max`, `@tlean_level_imax`, `@tlean_compiled_level_max_succ` | Namespace-wide `Audit.lean` (`[PROVED: Lean 4]`) + `mlir-opt` / `opt -passes=verify` (`[VERIFIED-IR: LLVM 23]`) |
| `specs/lean/Titanium/Kernel/Env.lean` (`Env.addDecl`, `Env.find`) | Rejects duplicates, self-cycles, missing deps, capacity overflow | `@tlean_env_can_commit` | `Audit.lean` + `addDecl_rejects_dup` / `addDecl_rejects_self_cycle` (`[PROVED: Lean 4]`) |
| `specs/lean/Titanium/Kernel/Reduce.lean` (`whnf`, `isDefEq`) | Fuel-bounded β/δ/ζ WHNF & η-aware definitional equality (0 axioms) | `@main` self-checks + `Spec-SHA256` provenance | `Audit.lean` + `ReduceSoundness.lean` (`[PROVED: Lean 4]`) |
| `specs/lean/Titanium/Kernel/TypeCheck.lean` (`inferType`, `checkDecl`) | Bidirectional type inference (`Sort u`, impredicative `forallE`, `lam`, `app`, `letE`) (0 axioms) | `@tlean_tc_sort_type`, `@tlean_tc_forall_sort` | `Audit.lean` + `ReduceSoundness.lean` (`[PROVED: Lean 4]`) + `tests/positive/kernel_typecheck.lean` + `tests/negative/ill_typed_app.lean` |
| `specs/lean/Titanium/Metatheory/{LevelSoundness,ReduceSoundness,CodegenSoundness}.lean` | Soundness & AST-to-MLIR semantic preservation (`eval_lowerLevelMax`, `eval_lowerLevelIMax`, `eval_lowerSortType`, `eval_lowerForallSort`, `eval_compiledLevelExample`) | Self-check & CLI dispatch (`argc=1..7`) in `@main` | `lake build` + `Audit.lean` (`[PROVED: Lean 4]`) |
| `specs/tla/KernelEnvLifecycle.tla` | Bounded env/arena RC lifecycle & transitive acyclicity (`MaxDecls = 3, MaxArena = 3`) + mutant | `@tlean_env_can_commit` bitmask guard (`ult` capacity check) | `irontla` (`[MODEL-CHECKED: IronTLA]`) |
| `specs/tla/ParallelTypeChecker.tla` | Multi-worker DAG task claiming, no-race, & commit invariants (`NumWorkers = 2, MaxTasks = 3`) + mutant | Parallel checker protocol & `Spec-SHA256` provenance | `irontla` (`[MODEL-CHECKED: IronTLA]`) |
| `specs/lean/Titanium/Codegen/{MLIR,Lower,SHA256,MLIREmitter}.lean` | Typed MLIR AST, general `Level` AST compiler, FIPS 180-4 SHA-256 provenance | `generated/tlean_kernel.mlir` -> `generated/tlean_kernel.ll` -> `build/tlean` | `Audit.lean` + `Spec-SHA256` check + `tests/run_diff_tests.sh` (`[DIFF-TESTED: Lean 4]`) |
