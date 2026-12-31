#!/usr/bin/env bash
# Fails if project Lean sources contain sorry/admit/axiom, or if the build log
# reports a declaration using sorry. Usage: scripts/check_clean.sh [build.log]
set -euo pipefail
status=0
files=$(git ls-files 'ErdosHunt/*.lean' 'ErdosHunt/**/*.lean' 'ErdosHunt.lean' | sort -u)
for f in $files; do
  # strip line comments and block comments before scanning
  stripped=$(perl -0pe 's{/-.*?-/}{}gs; s{--[^\n]*}{}g' "$f")
  if echo "$stripped" | grep -nE '\b(sorry|admit)\b' >/dev/null; then
    echo "ERROR: sorry/admit in $f"; echo "$stripped" | grep -nE '\b(sorry|admit)\b'; status=1
  fi
  if echo "$stripped" | grep -nE '^\s*((private|protected|noncomputable)\s+)*axiom\b' >/dev/null; then
    echo "ERROR: axiom declaration in $f"; status=1
  fi
done
if [ $# -ge 1 ] && grep -E "declaration uses 'sorry'" "$1"; then
  echo "ERROR: build log reports sorry"; status=1
fi
[ $status -eq 0 ] && echo "check_clean: OK"
exit $status
