#!/usr/bin/env bash
# Lean 4.19.0. Compiled Mathlib and its dependencies must be in LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.19.0,'
flags=(--exitOnPanic -j1 -t0 -s65536 -DElab.async=false -DwarningAsError=true)
tmp=$(mktemp -d)
export LEAN_PATH="$tmp:${LEAN_PATH:?Mathlib path required}"
trap 'rm -f "$tmp/Rows.olean" "$tmp/Rows.ilean" "$tmp/run.log" "$tmp/Bad.lean" "$tmp/control.log"; rmdir "$tmp"' EXIT
{
  for f in Rows.lean Counts.lean Geometry.lean Staircase.lean; do
    shasum -a 256 "$f"
    if [[ $f == Rows.lean ]]; then
      nice -n 15 lean "${flags[@]}" -o "$tmp/Rows.olean" "$f"
    else
      nice -n 15 lean "${flags[@]}" "$f"
    fi
  done
} 2>&1 | tee "$tmp/run.log"
python3 -IBS - "$tmp/run.log" <<'PY'
from pathlib import Path
import re,sys
required=set()
required.update('ExactWidth.Rows.'+s for s in 'shuffle subtract step discard size pullback obstruction switching'.split())
required.update('ExactWidth.Counts.'+s for s in 'oneBlock allBlocks joint noSix perIndex fourMarks prescribed matched rigid closedGap'.split())
required.update('ExactWidth.Geometry.'+s for s in 'third pairPivot neutral cannotVanish crossing differentEdges localNonzero reciprocal triangle pin outside firstMatching secondMatching skipForced incompatible shifted projection projectionKernel constantWeight detect nonzeroPair'.split())
required.update('ExactWidth.Staircase.'+s for s in 'staircase decode triangular separate splitRows compose pattern minor transfer atLeast extra'.split())
found=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]",line)
    if not m:
        axiom_free=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
        if axiom_free:
            assert axiom_free[1] not in found
            found.add(axiom_free[1])
    if m:
        assert m[1] not in found
        assert set(m[2].split(', ')) <= {'propext','Quot.sound','Classical.choice'}
        found.add(m[1])
assert found==required, (found-required,required-found)
print('PASS',len(found),'axiom reports, standard dependencies only')
PY
control () {
  sed "$1" "$2" >"$tmp/Bad.lean"
  if cmp -s "$2" "$tmp/Bad.lean"; then exit 2; fi
  if (cd "$tmp" && nice -n 15 lean "${flags[@]}" Bad.lean) >"$tmp/control.log" 2>&1; then
    echo 'Unexpectedly accepted a false control.' >&2
    exit 3
  fi
  grep -m1 'error:' "$tmp/control.log"
  grep -q "'ExactWidth\.$3'.*sorryAx" "$tmp/control.log"
  printf 'PASS rejected %s\n' "$4"
}
control 's/s.card + 1 ≤ t.card := by/s.card + 2 ≤ t.card := by/' Rows.lean Rows.obstruction 'charging two dimensions for one dependency'
control 's/185 + eta + (∑ i ∈ S, full (d i)) ≤ width := by/186 + eta + (∑ i ∈ S, full (d i)) ≤ width := by/' Counts.lean Counts.joint 'a stronger general width'
control 's/185 + nonvertex + eps ≤ width/186 + nonvertex + eps ≤ width/' Counts.lean Counts.prescribed 'a stronger prescribed width'
control 's/188 + eta ≤ width/189 + eta ≤ width/' Counts.lean Counts.matched 'one more matching unit'
control 's/t\*u=1/t*u=0/' Geometry.lean Geometry.reciprocal 'losing the reciprocal relation'
control 's/71\/672 = 1\/672/71\/672 = 2\/672/' Geometry.lean Geometry.shifted 'twice the error at the frozen row'
control 's/d= -2\*c/d= -3*c/' Geometry.lean Geometry.projectionKernel 'a wrong kernel direction'
control 's/^  \[0\],$/  [1],/' Staircase.lean Staircase.pattern 'lost pivot zero'
control 's/^  \[18, 120\],$/  [18, 19],/' Staircase.lean Staircase.pattern 'a spurious response edge'
control 's/153 ≤ t.card := by/154 ≤ t.card := by/' Staircase.lean Staircase.extra 'a spurious extra label'
