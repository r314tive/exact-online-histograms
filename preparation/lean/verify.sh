#!/usr/bin/env bash
# Exact replay with Lean 4.19 and the companion Mathlib in LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.19.0,'
flags=(--exitOnPanic -j1 -t0 -s65536 -DElab.async=false -DwarningAsError=true)
tmp=$(mktemp -d)
trap 'rm -f "$tmp/run.log" "$tmp/Bad.lean" "$tmp/negative.log"; rmdir "$tmp"' EXIT
{
  for f in Envelope.lean Triangles.lean Order.lean Continuation.lean Affine.lean Separation.lean; do
    shasum -a 256 "$f"
    nice -n 15 lean "${flags[@]}" "$f"
  done
} 2>&1 | tee "$tmp/run.log"
python3 -IBS - "$tmp/run.log" <<'PY'
from pathlib import Path
import re,sys
required={'Preparation.'+s for s in (
  'cancelled rowCount hiddenArithmetic oneHidden twoSingles divideBound '
  'spare_total spare_budget stability rigid split_iff faceCover incident faceFront '
  'dominate frontier price_mono price_face weighted weighted_iff').split()}
required.update('Preparation.Order.'+s for s in (
    'trace squares diagonal offDiagonal kernelRow entry cheapest rankPrice').split())
required.update('Preparation.Continuation.'+s for s in (
    'oriented transpose certificate forcedZero unaverage packet ninePrefixes recover simplex splitEdge markedEdge marked supportBound vertexPrice productMix').split())
required.update('Preparation.Affine.'+s for s in (
    'constant mono interval add product path compose common preparation uniform noIncrease valid preserve additive massCover atomic').split())
required.update('Preparation.Separation.'+s for s in (
    'count_free dimension spanning compose transfer witness term_pos support linked factorGap blockDual blockLeft blockRight blockPositive blockFree twelve signed signedLower twelveUpper original').split())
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
# Negative control. A larger multiplier fails at an off-diagonal entry.
# For H=[[1,-1],[-1,1]]/2, a=3, x=1 and y=0 the bound would be 3/2 <= 1.
sed 's/(a2 : a ≤ 2)/(a2 : a ≤ 3)/g' Order.lean >"$tmp/Bad.lean"
if cmp -s Order.lean "$tmp/Bad.lean"; then exit 2; fi
if (cd "$tmp" && nice -n 15 lean "${flags[@]}" Bad.lean) >"$tmp/negative.log" 2>&1; then
  echo 'Unexpectedly accepted a larger multiplier' >&2
  exit 3
fi
grep -m1 'error: linarith failed' "$tmp/negative.log"
grep -q "'Preparation.Order.entry'.*sorryAx" "$tmp/negative.log"
echo "PASS expected rejection of the changed multiplier 3 in the disposable negative control."
# Removing the operative cap 5 destroys the rigidity of p.
sed 's/4 + 4\*p i ≤ 5/4 + 4*p i ≤ 6/g' Affine.lean >"$tmp/Bad.lean"
if cmp -s Affine.lean "$tmp/Bad.lean"; then exit 4; fi
if (cd "$tmp" && nice -n 15 lean "${flags[@]}" Bad.lean) >"$tmp/negative.log" 2>&1; then
  echo 'Unexpectedly accepted a weaker cap'
  exit 5
fi
grep -m1 'error: linarith failed' "$tmp/negative.log"
grep -q "'Preparation.Affine.noIncrease'.*sorryAx" "$tmp/negative.log"
echo "PASS expected rejection of cap 6 in the disposable negative control."
# The 11-by-11 product must be 60 times identity.
sed 's/^def scale : ℤ := 60$/def scale : ℤ := 59/' Separation.lean >"$tmp/Bad.lean"
if cmp -s Separation.lean "$tmp/Bad.lean"; then exit 6; fi
if (cd "$tmp" && nice -n 15 lean "${flags[@]}" Bad.lean) >"$tmp/negative.log" 2>&1; then
  echo 'Unexpectedly accepted a perturbed right inverse'
  exit 7
fi
grep -m1 'error:' "$tmp/negative.log"
grep -q "'Preparation.Separation.blockDual'.*sorryAx" "$tmp/negative.log"
echo "PASS expected rejection of scale 59 in the disposable negative control."
