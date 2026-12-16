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
