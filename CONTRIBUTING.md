# Contributing to TitaniumLEAN (TLEAN)

Thank you for your interest in TitaniumLEAN (**TLEAN**). Because TLEAN is a spec-driven Lean 4 kernel reimplementation, all contributions must follow the non-negotiable rules in [`AGENTS.md`](AGENTS.md) and [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md).

## Core Rules

1. **Spec-First, Spec-Only**: All kernel logic, type-theoretic rules, state machines, and lowering passes must originate in formal specifications under `specs/lean/` and `specs/tla/`.
2. **Zero Hand-Written Implementation Code**: Never add hand-written `.ll`, `.mlir`, C, C++, Rust, Go, or Python implementation files for kernel, runtime, or compiler logic. Never commit generated `.ll` or `.mlir` files (`git ls-files '*.ll' '*.mlir'` must remain empty).
3. **Zero Forbidden Lean Constructs**: Never use `sorry`, `admit`, `sorryAx`, custom `axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by ...]`, `@[extern ...]`, `dbg_trace`, or `partial` in verified kernel specifications. `Titanium.Kernel.*`, `Titanium.Frontend.*`, and non-boundary `Titanium.Codegen.*` must have 0 axioms.
4. **IronTLA Only**: TLA+ specifications under `specs/tla/` must be checked exclusively with `irontla` (never Java TLC), must verify `distinct states > 1` (anti-vacuity), and must include a corresponding `*_Mutant.tla` negative check.
5. **Deterministic Provenance**: Generated IR must embed repo-relative `Spec-SHA256` headers and must never contain timestamps, usernames, or hardcoded machine-specific home-directory paths.
6. **Direct Technical Prose**: Never use Unicode em-dashes (`U+2014`) or en-dashes (`U+2013`) in documentation, comments, specs, or commit messages.
7. **Append-Only Logs**: Never rewrite or delete prior entries in `PROGRESS.md` or `docs/LESSONS_LEARNED.md`.

## Verification Before Opening a PR

Run the full 8-step SDD verification gate locally:

```bash
make audit
make verify
```

Both `make audit` (Lean 4 `Audit.lean` with `-DwarningAsError=true`) and `make verify` (`tests/run_diff_tests.sh` covering Gates 0, 0b, 0c, 1-7) must exit `0` with zero warnings.

## Pull Request Checklist

- [ ] Changes originate in `specs/lean/` and/or `specs/tla/`.
- [ ] `make audit` passes with 0 warnings and 0 forbidden axioms.
- [ ] `make verify` passes all gates (`irontla`, deterministic MLIR SHA-256, LLVM 23 verification, differential tests, live Lean 4 export round-trip).
- [ ] `docs/TRACEABILITY.md` is updated if new specs, invariants, or IR modules were added.
- [ ] `PROGRESS.md` has a new append-only entry with exact Assurance Taxonomy tags (`[PROVED: Lean 4]`, `[MODEL-CHECKED: IronTLA]`, `[VERIFIED-IR: LLVM 23]`, `[DIFF-TESTED: Lean 4]`).
