#!/usr/bin/env bash
# Resolve the pinned dependencies and fetch only the relevant cache closure.
set -euo pipefail
cd "$(dirname "$0")"
python3 -IBS check-files.py
lean --version | grep 'version 4.19.0,'
lake exe cache get \
  Mathlib.Algebra.BigOperators.Field \
  Mathlib.Algebra.BigOperators.Fin \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.Order.Field.Rat \
  Mathlib.Data.Fin.Tuple.Sort \
  Mathlib.Data.Finset.Max \
  Mathlib.Data.Finset.Powerset \
  Mathlib.Data.Fintype.BigOperators \
  Mathlib.Data.Fintype.Fin \
  Mathlib.Data.Fintype.Perm \
  Mathlib.Data.List.Count \
  Mathlib.Data.List.FinRange \
  Mathlib.Data.List.Nodup \
  Mathlib.Data.Rat.BigOperators \
  Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.FinCases \
  Mathlib.Tactic.Linarith \
  Mathlib.GroupTheory.GroupAction.Hom \
  Mathlib.Tactic.Ring
