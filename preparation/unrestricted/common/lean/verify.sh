#!/usr/bin/env bash
# Lean 4.19.0. Compiled Mathlib and its dependencies must be in LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.19.0,'
flags=(--exitOnPanic -j1 -t0 -s65536 -DElab.async=false -DwarningAsError=true)
tmp=$(mktemp -d)
trap 'rm -f "$tmp/run.log" "$tmp/Bad.lean" "$tmp/control.log"; rmdir "$tmp"' EXIT
{
  for f in Triangle.lean Balance.lean Local.lean Budget.lean Price.lean Spread.lean Curve.lean Intervals.lean Moment.lean Separate.lean Slice.lean Sensitivity.lean; do
    shasum -a 256 "$f"
    nice -n 15 lean "${flags[@]}" "$f"
  done
} 2>&1 | tee "$tmp/run.log"
python3 -IBS - "$tmp/run.log" <<'PY'
from pathlib import Path
import re,sys
required=set()
required.update('Common.Triangle.'+s for s in 'codimOne twoCoordinates oneEnd flipSign lastEdge impossible'.split())
required.update('Common.Balance.'+s for s in 'outside minors proportional zeroRow balance full'.split())
required.update('Common.Local.'+s for s in 'equalMultiplier dominates affineUse positiveOnUnion noCancellation twoAxes'.split())
required.update('Common.Budget.'+s for s in 'reduce floor tight live boundary width'.split())
required.update('Common.Price.'+s for s in 'separated product envelope pairFloor pairAttain witness'.split())
required.update('Common.Spread.'+s for s in 'endTriangle degree common rootSum bound highD threshold atThreshold allClaims boundary pair deviation forced'.split())
required.update('Common.Curve.'+s for s in 'projection endFour endTwo rankSum capacity exactPrice priceWidth saturated oneFrozen'.split())
required.update('Common.Intervals.'+s for s in 'splitTwo three clip minimum lower upper'.split())
required.update('Common.Moment.'+s for s in 'vanish contrast identify noOneColumn'.split())
required.update('Common.Separate.'+s for s in 'consequences one two three four'.split())
required.update('Common.Slice.'+s for s in 'increments detect invisible another ratio slicePrice sharpCost'.split())
required.update('Common.Sensitivity.'+s for s in 'cancellation single universal strict gap edge triangle quiet'.split())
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
  grep -q "'Common\.$3'.*sorryAx" "$tmp/control.log"
  printf 'PASS rejected %s\n' "$4"
}
control 's/x\*e + y\*f < 0/x*e + y*f > 0/' Triangle.lean Triangle.lastEdge 'odd-cycle sign reversed'
control 's/H j=2\/3\*(1-p j)/H j=2\/3*(1+p j)/' Balance.lean Balance.balance 'incorrect sign of the zero row'
control 's/5\/112\*(56\/5)/6\/112*(56\/5)/' Balance.lean Balance.full 'wrong coefficient on the uniform row'
control 's/3\*a ≤ 2\*b ∧/4*a ≤ 2*b ∧/' Local.lean Local.affineUse 'too much weight on the second component'
control 's/(eq : u\*a+v\*b=0)/(eq : u*a-v*b=0)/' Local.lean Local.noCancellation 'cancelling stars with the same sign'
control 's/: N=184+d+2\*o+c+t := by/: N=185+d+2*o+c+t := by/' Budget.lean Budget.reduce 'one extra state from accounting alone'
control 's/: 190 ≤ N := by/: 191 ≤ N := by/' Budget.lean Budget.width 'a putative 191 lower bound'
control 's/202+8\*e ≤ n+c ∧ max/203+8*e ≤ n+c ∧ max/' Price.lean Price.pairFloor 'one extra unit at prescribed responses'
control 's/g ≤ 4 ∧ 190+g/g ≤ 3 ∧ 190+g/' Price.lean Price.pairAttain 'three splits cover all widths'
control 's/: 1\/2 ≤ s := by linarith/: 3\/5 ≤ s := by linarith/' Spread.lean Spread.threshold 'one good vertex requires a larger spread'
control 's/3\/4 ≤ t+s+j+k/4\/5 ≤ t+s+j+k/' Spread.lean Spread.pair 'two good vertices require a larger spread'
control 's/: 0 < x₀ := by linarith/: 1 < x₀ := by linarith/' Spread.lean Spread.forced 'positive slack has a fixed numerical margin'
control 's/: r ≤ a+s := by omega/: r < a+s := by omega/' Curve.lean Curve.projection 'a strict rank inequality'
control 's/190+g ≤ n := by omega/191+g ≤ n := by omega/' Curve.lean Curve.priceWidth 'a spurious extra cost per width'
control 's/a+c ≤ s ∧ s ≤ b+d/a+c < s ∧ s ≤ b+d/' Intervals.lean Intervals.clip 'forbidding a tight interval'
control 's/2\*s ≤ d+e+f := by/3*s ≤ d+e+f := by/' Intervals.lean Intervals.lower 'charging one extra total'
control 's/(g i-h i)\*(r i-r/(g i+h i)*(r i-r/' Moment.lean Moment.contrast 'adding instead of subtracting the two moments'
control 's/j, r i ≤ 1)/j, r i ≤ 2)/' Moment.lean Moment.identify 'missing the active upper constraint'
control 's/9\/16 ≤ t := by/10\/16 ≤ t := by/' Separate.lean Separate.two 'confusing separate and joint feasibility'
control 's/3\/5 ≤ t := by/4\/5 ≤ t := by/' Separate.lean Separate.four 'overstating the four-index threshold'
control 's/a i\*d i + a j\*d j = 0/a i*d i - a j*d j = 0/' Slice.lean Slice.ratio 'matching signs for the two increments'
control 's/14 ≤ total ∧/15 ≤ total ∧/' Slice.lean Slice.slicePrice 'invalid extra charge on a slice'
control 's/1 ≤ 50\*L/1 ≤ 49*L/' Sensitivity.lean Sensitivity.universal 'a false universal sensitivity bound'
control 's/142\*L < 3/142*L ≤ 3/' Sensitivity.lean Sensitivity.strict 'ignoring equality at the slope cutoff'
control 's/3 ≤ 134\*L/3 ≤ 133*L/' Sensitivity.lean Sensitivity.quiet 'overclaiming the optimum on a quiet slice'
