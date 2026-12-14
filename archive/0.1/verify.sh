#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LC_ALL=C
version=$(lean --version)
case "$version" in
  "Lean (version 4.12.0,"*) ;;
  *) printf 'Expected Lean 4.12.0; found %s\n' "$version" >&2; exit 1 ;;
esac
printf 'Lean 4.12.0\n'
lean -DwarningAsError=true UPBPaper.lean
lake build >&2
lake env lean -DwarningAsError=true Appendix.lean
out=$(mktemp)
trap 'rm -f "$out"' EXIT
for f in Check.lean CheckAppendix.lean; do
  printf '\n%s\n' "$f"
  if ! lake env lean -DwarningAsError=true "$f" >"$out"; then
    cat "$out" >&2
    exit 1
  fi
  cat "$out"
  expected=$(grep -c '^#print axioms ' "$f")
  actual=$(grep -c 'does not depend on any axioms$' "$out" || true)
  [ "$actual" -eq "$expected" ] || { printf 'Unexpected axiom report in %s\n' "$f" >&2; exit 1; }
done
