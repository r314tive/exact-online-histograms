#!/usr/bin/env bash
# Lean 4.19.0. Compiled Mathlib and its dependencies must be in LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.19.0,'
flags=(--exitOnPanic -j1 -t0 -s65536 -DElab.async=false -DwarningAsError=true)
tmp=$(mktemp -d)
trap 'rm -f "$tmp/run.log" "$tmp/Bad.lean" "$tmp/control.log"; rmdir "$tmp"' EXIT
{
  for f in Intervals.lean Jump.lean Response.lean; do
    shasum -a 256 "$f"
    nice -n 15 lean "${flags[@]}" "$f"
  done
} 2>&1 | tee "$tmp/run.log"
python3 -IBS - "$tmp/run.log" <<'PY'
from pathlib import Path
import re,sys
required={'Switching.Intervals.'+s for s in (
  'left right ends gap canonical avoid two_points bracket separation one approach').split()}
required.update('Switching.Jump.'+s for s in (
  'light heavy sharpSize sharpCut broadCut threshold capacities pairs indices '
  'coordinate boundary scaled levelLow levelHigh surcharge').split())
required.update('Switching.Response.'+s for s in (
  'recover determines change count').split())
found=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]",line)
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
  grep -q "'Switching\.$3'.*sorryAx" "$tmp/control.log"
  printf 'PASS rejected %s\n' "$4"
}
# Closed intervals may touch.
control 's/a < l j ∧ u j < b/a < l j ∧ u j ≤ b/' Intervals.lean Intervals.gap 'replacing a strict gap by a weak one'
# H=7, W=3, D=1, beta=3, lo=0, hi=1, L=6 satisfies the hypotheses.
control 's/: 4 + max W (2 \* D) ≤ H := by/: 5 + max W (2 * D) ≤ H := by/' Jump.lean Jump.heavy 'extra unit on the heavy index'
control 's/g i = 1 - q j/g i = 1 - q i/' Response.lean Response.recover 'recovering the wrong coordinate'
