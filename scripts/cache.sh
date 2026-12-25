#!/usr/bin/env bash
# Fetch just the Mathlib modules imported by the project and their dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
lake exe cache get Mathlib.Data.Fintype.BigOperators \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.Fin \
  Mathlib.Tactic.Ring Mathlib.Tactic.FinCases Mathlib.Tactic.NormNum \
  Mathlib.Logic.Equiv.Fin.Basic
