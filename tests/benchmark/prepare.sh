#!/usr/bin/env bash
# Compile elementary Lean declarations and write official NDJSON exports.
set -euo pipefail
if [[ $# != 1 || -e "$1" ]]; then
  echo "Usage: $0 NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
repo=$(cd "$(dirname "$0")/../.." && pwd)
lean_bin=${LEAN_BIN:-$(cd "$repo/specs/lean" && lean --print-prefix)/bin}
lean_bin=$(cd "$lean_bin" && pwd)
export LEAN_SYSROOT="${lean_bin%/bin}" PATH="$lean_bin:$PATH"
mkdir -p "$1"
cd "$1"
export LEAN_PATH=.
export_names() {
  local file=$1
  shift
  "$lean_bin/leanexport" "$@" > "$file" 2> exporter.log
  if [[ -s exporter.log ]]; then
    cat exporter.log >&2
    exit 1
  fi
  grep -q '^{"meta":' "$file"
}
"$lean_bin/lean" --version
cat > Exercises.lean <<'LEAN'
theorem idProof (P : Prop) (p : P) : P := p
theorem swapProof (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.right, h.left⟩
theorem boolId (x : Bool) : x = x := rfl
theorem two : 1 + 1 = 2 := rfl
def inc (n : Nat) : Nat := n + 1
LEAN
"$lean_bin/lean" -DwarningAsError=true -o Exercises.olean Exercises.lean
for n in idProof swapProof boolId two inc; do
  export_names "$n.ndjson" Exercises -- "$n"
  grep -q "\"str\":\"$n\"" "$n.ndjson"
  grep -Eq '^\{"(thm|def)"' "$n.ndjson"
done
# Keep a syntactically valid theorem and supply a sort in place of the proof.
grep -q '"ie":0,"sort":0' idProof.ndjson
sed '/^{"thm":/s/"value":[0-9][0-9]*/"value":0/' idProof.ndjson > wrongBody.ndjson
grep -q '"value":0' wrongBody.ndjson
# Change the right-hand literal in the declared equality. Keep the proof term.
test "$(grep -c '"natVal":"2"' two.ndjson)" = 1
sed 's/"natVal":"2"/"natVal":"3"/' two.ndjson > wrongSum.ndjson
grep -q '"natVal":"3"' wrongSum.ndjson
for size in 100 1000 5000; do
  module="Steps$size"
  {
    echo prelude
    echo 'theorem step0 (P : Prop) (p : P) : P := p'
    for ((i=1; i<size; ++i)); do
      printf 'theorem step%d (P : Prop) (p : P) : P := step%d P p\n' "$i" "$((i-1))"
    done
  } > "$module.lean"
  "$lean_bin/lean" -DwarningAsError=true -o "$module.olean" "$module.lean"
  export_names "$module.ndjson" "$module"
  test "$(grep -c '^{"thm":' "$module.ndjson")" = "$size"
done
export_names PreludeSlice.ndjson Init.Prelude -- \
  Nat.add Eq.trans Eq.symm Eq.refl congrArg congrFun cast id Bool.rec Bool.casesOn \
  And Or True False Not Decidable Prod Unit Option List
test "$(grep -Ec '^\{"(thm|def|inductive)"' PreludeSlice.ndjson)" = 32
export_names Init.Prelude.ndjson Init.Prelude
grep -q '^{"inductive":' Init.Prelude.ndjson
wc -lc ./*.ndjson
