# Security Policy

## Scope & Threat Model

TitaniumLEAN (**TLEAN**) is a spec-driven, zero-hand-written-IR Lean 4 kernel checker. Its trusted computing base (TCB) and assurance boundaries are documented in [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md).

Because TLEAN parses untrusted external proof artifacts (`.lean`, `.export`, `.tebc`, `.tkbc`) and self-hosts specification emitters (`--self-host`, `--run`), high-priority security issues include:

- **Kernel soundness bypasses**: Any ill-typed term, invalid universe level, invalid inductive/quotient elimination, or malformed `.lean` / `.export` / `.tebc` / `.tkbc` input accepted by `tlean` (exit `0`) that should be rejected (exit `1`).
- **Memory safety / UB in generated IR**: Out-of-bounds table writes, uninitialized `memref` reads, or integer overflow in `generated/tlean_kernel.mlir` or the compiled `build/tlean` binary.
- **Audit / provenance bypasses**: Any way to sneak forbidden axioms, `unsafe`, `partial`, or nondeterministic content past `Titanium/Audit.lean` or `tests/run_diff_tests.sh`.

## Reporting a Vulnerability

Please do not open a public issue with exploit details for an unpatched soundness or memory-safety bug. Instead:

1. Contact the repository maintainers privately via GitHub Security Advisories ("Report a vulnerability" in the repository Security tab).
2. Include:
   - Minimal reproducing input (`.export`, `.tebc`, `.tkbc`, or `.lean` file).
   - Expected behavior (e.g., Official Lean 4 `v4.37.0-rc2` output or `Audit.lean` failure) vs. observed `tlean` behavior.
   - Commit SHA and toolchain versions (`lean --version`, `irontla --version`, `clang --version`).

## Supported Versions

| Version | Status |
| :--- | :--- |
| `3.0.0` (`main`) | Active release & security fixes |
| `2.0.0` | Superseded by `3.0.0` |
| `1.0.0` | Superseded by `3.0.0` |
| `0.3.0` | Superseded by `3.0.0` |
| `0.2.0` | Superseded by `3.0.0` |
| `0.1.0` | Superseded by `3.0.0` |
