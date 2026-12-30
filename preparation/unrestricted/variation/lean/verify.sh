#!/usr/bin/env bash
# Lean 4.19.0. Compiled Mathlib and its dependencies must be in LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.19.0,'
flags=(--exitOnPanic -j1 -t0 -s65536 -DElab.async=false -DwarningAsError=true)
tmp=$(mktemp -d)
trap 'rm -f "$tmp/run.log" "$tmp/Bad.lean" "$tmp/control.log"; rmdir "$tmp"' EXIT
{
  for f in Triangle.lean Box.lean Six.lean Extrema.lean Dual.lean Caps.lean Information.lean; do
    shasum -a 256 "$f"
    nice -n 15 lean "${flags[@]}" "$f"
  done
} 2>&1 | tee "$tmp/run.log"
python3 -IBS - "$tmp/run.log" <<'PY'
from pathlib import Path
import re,sys
required=set()
required.update('Responses.Triangle.'+s for s in 'parameter midpoint residual root necessary interval canonical criterion'.split())
required.update('Responses.Box.'+s for s in 'degrees star triangle upperCorners endpoints select criterion opposite maxPair corners'.split())
required.update('Responses.Six.'+s for s in 'ratio mismatch isolated necessary interval lower upper remaining common reorient fixedRoot cheap charge'.split())
required.update('Responses.Extrema.'+s for s in 'contains same coefficients extension near finiteMargin compress'.split())
required.update('Responses.Dual.'+s for s in 'weighted reject margin clear'.split())
required.update('Responses.Caps.'+s for s in 'minorant heavy disjoint count'.split())
required.update('Responses.Information.'+s for s in 'difference opposite localKernel fixed coordinate transcript firstQuery cap cycle'.split())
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
  grep -q "'Responses\.$3'.*sorryAx" "$tmp/control.log"
  printf 'PASS rejected %s\n' "$4"
}
control 's@+ min a (min d (a+c-e))) / 2@+ min a (min d (a+c-e))) / 3@' Triangle.lean Triangle.midpoint 'dividing the midpoint by three'
control 's/L+K ≤ 8\*p/L+K ≤ 7*p/' Box.lean Box.opposite 'a one-sided cut with seven instead of eight'
control 's/theorem ratio (gap : 3 < 4\*x)/theorem ratio (gap : 3 ≤ 4*x)/' Six.lean Six.ratio 'weak instead of strict excess'
control 's/T.card ≤ S.card/T.card < S.card/' Extrema.lean Extrema.compress 'requesting one fewer sample'
control 's/(∑ i ∈ R, y i \* b i) < 0/(∑ i ∈ R, y i * b i) ≤ 0/' Dual.lean Dual.reject 'a dual vector with zero margin'
control 's/(near : 3\*(x-a)/(near : 2*(x-a)/' Caps.lean Caps.heavy 'enlarging the cap without adjusting its guarantee'
control 's/: s+2\*z=0 := by/: s+3*z=0 := by/' Information.lean Information.opposite 'a kernel relation with the wrong weight'
control 's/: s=2\*b := by/: s=3*b := by/' Information.lean Information.transcript 'an incorrect first query equation'
control 's/16 ≤ 27\*k/17 ≤ 27*k/' Information.lean Information.cycle 'a larger cycle lower bound'
