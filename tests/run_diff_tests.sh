#!/usr/bin/env bash
set -euo pipefail

LLVM_BIN="${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}"
IRONTLA="${IRONTLA:-irontla}"

echo "=== Gate 0: Verify zero hand-written/committed .ll or .mlir ==="
if [ -n "$(git ls-files '*.ll' '*.mlir')" ]; then
  echo "ERROR: .ll or .mlir files are tracked in git!" >&2
  exit 1
fi

echo "=== Gate 1 & 2: Official Lean 4 specs, proofs & Audit.lean ==="
(cd specs/lean && lake build)

echo "=== Gate 3: IronTLA model checking + anti-vacuity mutant ==="
"$IRONTLA" -config specs/tla/KernelEnvLifecycle.cfg specs/tla/KernelEnvLifecycle.tla
if "$IRONTLA" -config specs/tla/KernelEnvLifecycle_Mutant.cfg specs/tla/KernelEnvLifecycle_Mutant.tla >/dev/null 2>&1; then
  echo "ERROR: IronTLA mutant did not trigger invariant violation!" >&2
  exit 1
fi
echo "[OK] IronTLA mutant violation caught as expected."

echo "=== Gate 4: Deterministic MLIR emission ==="
./specs/lean/.lake/build/bin/tlean-emit
H1="$(shasum -a 256 generated/tlean_kernel.mlir | awk '{print $1}')"
./specs/lean/.lake/build/bin/tlean-emit
H2="$(shasum -a 256 generated/tlean_kernel.mlir | awk '{print $1}')"
if [ "$H1" != "$H2" ]; then
  echo "ERROR: Nondeterministic MLIR emission ($H1 != $H2)" >&2
  exit 1
fi
echo "[OK] Deterministic MLIR SHA-256: $H1"

echo "=== Gate 5 & 6: LLVM 23 verification, lowering & native binary ==="
"$LLVM_BIN/mlir-opt" --verify-diagnostics generated/tlean_kernel.mlir \
  --convert-arith-to-llvm --convert-func-to-llvm --reconcile-unrealized-casts \
  -o generated/tlean_kernel.llvm.mlir
"$LLVM_BIN/mlir-translate" --mlir-to-llvmir generated/tlean_kernel.llvm.mlir -o generated/tlean_kernel.ll
"$LLVM_BIN/opt" -passes=verify generated/tlean_kernel.ll -o /dev/null
mkdir -p build
"$LLVM_BIN/clang" -O2 generated/tlean_kernel.ll -o build/tlean
./build/tlean
echo "[OK] ./build/tlean self-check exited 0."

echo "=== Gate 7: Positive & adversarial negative differential tests vs Official Lean 4 ==="
lean tests/positive/level_and_env.lean
echo "[OK] Official Lean 4 accepted tests/positive/level_and_env.lean"
if lean tests/negative/bad_universe_and_dup.lean >/dev/null 2>&1; then
  echo "ERROR: Official Lean 4 unexpectedly accepted negative test!" >&2
  exit 1
fi
echo "[OK] Official Lean 4 rejected tests/negative/bad_universe_and_dup.lean"

echo "=== ALL SDD GATES PASSED ==="
