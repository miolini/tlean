# TitaniumLEAN (TLEAN) Specification-to-IR Traceability Matrix (`docs/TRACEABILITY.md`)

This matrix maps every formal Lean 4 specification, theorem, and TLA+ action/invariant to its auto-generated MLIR/LLVM IR target and verification test.

| Formal Spec / Artifact | Property / Rule | Generated IR Target (`generated/tlean_kernel.mlir`) | Verification Gate |
| :--- | :--- | :--- | :--- |
| `specs/lean/Titanium/Kernel/Level.lean` (`Level.eval`, `Level.normalize`) | Constructive universe evaluation & normalization (0 axioms) | `@tlean_level_max`, `@tlean_level_imax` | `Audit.lean` (`[PROVED: Lean 4]`) + `mlir-opt` / `opt -passes=verify` (`[VERIFIED-IR: LLVM 23]`) |
| `specs/lean/Titanium/Metatheory/LevelSoundness.lean` | `eval_imax_zero`, `eval_max_comm`, `eval_max_idem`, `eval_normalize` | Self-check assertions in `@main` | `lake build` + `Audit.lean` (`[PROVED: Lean 4]`) |
| `specs/lean/Titanium/Kernel/Env.lean` (`Env.addDecl`) | Rejects duplicates, self-cycles, missing deps, capacity overflow | `@tlean_env_can_commit` | `Audit.lean` + `addDecl_rejects_dup` / `addDecl_rejects_self_cycle` (`[PROVED: Lean 4]`) |
| `specs/tla/KernelEnvLifecycle.tla` (`CommitDecl`, `NoDuplicateOrSelfCycle`, `DepsExist`, `NoUseAfterFree`, `BoundedArena`) | Bounded state-machine safety (`MaxDecls = 3, MaxArena = 3`) + mutant sanity check | `@tlean_env_can_commit` bitmask guard | `irontla` (`[MODEL-CHECKED: IronTLA]`) |
| `specs/lean/Titanium/Codegen/MLIREmitter.lean` (`emitKernelMLIR`) | Deterministic, zero-timestamp, SHA/FNV-provenance MLIR emission (0 axioms) | `generated/tlean_kernel.mlir` -> `generated/tlean_kernel.ll` -> `build/tlean` | `Audit.lean` + repeated-run SHA-256 identity + `tests/run_diff_tests.sh` (`[DIFF-TESTED: Lean 4]`) |
