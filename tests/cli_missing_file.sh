#!/usr/bin/env bash
set -euo pipefail

tlean=${1:-./build/tlean}
empty_dir=$(mktemp -d "${TMPDIR:-/tmp}/tlean-cli.XXXXXXXX")
trap 'rm -f "$empty_dir/actual" "$empty_dir/expected"
      rmdir "$empty_dir"' EXIT
missing="$empty_dir/input file 100%.lean"

check_missing_input() {
  local rc=0
  "$tlean" "$@" "$missing" >"$empty_dir/actual" 2>&1 || rc=$?
  if [[ $rc != 2 ]]; then
    printf 'Expected exit 2 for missing input, got %s\n' "$rc" >&2
    exit 1
  fi
  diff -u "$empty_dir/expected" "$empty_dir/actual"
}

printf '[tlean] error: cannot open file\n%s\n' "$missing" >"$empty_dir/expected"
check_missing_input
check_missing_input --stats
check_missing_input --stats -DwarningAsError=true

: >"$empty_dir/expected"
check_missing_input -q
check_missing_input --quiet
echo '[OK] Missing input reports its path and exits 2, silently in quiet mode.'
