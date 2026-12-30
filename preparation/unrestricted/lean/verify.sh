#!/usr/bin/env bash
# Lean 4.19.0. Compiled Mathlib and its dependencies must be in LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.19.0,'
flags=(--exitOnPanic -j1 -t0 -s65536 -DElab.async=false -DwarningAsError=true)
tmp=$(mktemp -d)
trap 'rm -f "$tmp/run.log" "$tmp/Bad.lean" "$tmp/control.log"; rmdir "$tmp"' EXIT
{
  for f in Orientation.lean Saturation.lean; do
    shasum -a 256 "$f"
    nice -n 15 lean "${flags[@]}" "$f"
  done
} 2>&1 | tee "$tmp/run.log"
python3 -IBS - "$tmp/run.log" <<'PY'
from pathlib import Path
import re,sys
required={'Terminal.Orientation.'+s for s in (
  'mem_arrows total orientation allEdges rooted price premium extendPartial '
  'cutBound cycleBound connectedPrice cyclePrice').split()}
required.update('Terminal.Saturation.'+s for s in (
  'unique tight recover positiveGap shared simultaneous swing residual grows').split())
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
  grep -q "'Terminal\.$3'.*sorryAx" "$tmp/control.log"
  printf 'PASS rejected %s\n' "$4"
}
# The rooted counting argument can lose one vertex. A tree need not cost 20.
control 's/19 ≤ required := by omega/20 ≤ required := by omega/' Orientation.lean Orientation.price 'tree price 20'
# At p=q=9/10, high=4/5 and low=1/5 the gap can be 3/5.
control 's/15\/8 < p+q/14\/8 < p+q/' Saturation.lean Saturation.swing 'weaker separation 14/8'
