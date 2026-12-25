#!/usr/bin/env bash
# Usage from the Y64 project root:
#   bash scripts/replay.sh ../lean4lean-y64
#   bash scripts/replay.sh ../lean4lean-y64 --fresh
set -euo pipefail
if [[ $# -lt 1 || $# -gt 2 ]]; then
  echo "Expected a Lean4Lean checkout and optionally --fresh" >&2
  exit 2
fi
checker="$1/.lake/build/bin/lean4lean"
test -x "$checker"
test -f .lake/build/lib/lean/Y64.olean
if [[ "${2:-}" == "--fresh" ]]; then
  lake env lean -o .lake/build/lib/lean/Audit.olean Audit.lean
  echo 'Replaying Audit with its transitive imports'
  lake env "$checker" --fresh Audit
elif [[ $# -eq 1 ]]; then
  echo 'Replaying the root module and each Y64 submodule from its imports'
  LEAN_NUM_THREADS=2 lake env "$checker" --verbose Y64
else
  echo "Unrecognized option" >&2
  exit 2
fi
echo 'PASS: requested Lean4Lean replay completed.'
