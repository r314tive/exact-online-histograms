#!/usr/bin/env bash
# Lean 4.19.0. Compiled Mathlib and its dependencies must be in LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.19.0,'
flags=(--exitOnPanic -j1 -t0 -s65536 -DElab.async=false -DwarningAsError=true)
tmp=$(mktemp -d)
trap 'rm -f "$tmp/run.log" "$tmp/Bad.lean" "$tmp/control.log"; rmdir "$tmp"' EXIT
{
  for f in Capacity.lean Edits.lean Event.lean Hull.lean Incidence.lean Interpolate.lean LocalD.lean One.lean Plateau.lean Dual.lean Root.lean Slope.lean Pulse.lean Incoming.lean Absent.lean Compress.lean Arc.lean Penalty.lean Outer.lean Extend.lean Square.lean; do
    shasum -a 256 "$f"
    nice -n 15 lean "${flags[@]}" "$f"
  done
} 2>&1 | tee "$tmp/run.log"
python3 -IBS - "$tmp/run.log" <<'PY'
from pathlib import Path
import re,sys
required=set()
required.update('SliceCost.Capacity.'+s for s in 'envelope load below triangle three two spread forced complementary saturate price187 residual at188 at187 pivot pivot188 pivot187 boundary'.split())
required.update('SliceCost.Edits.'+s for s in 'iffBound lower cost project enough optimal total seven table activityThree activityFour cancellation forcedStar forcedPair'.split())
required.update('SliceCost.Event.'+s for s in 'difference drop purePair lowCentre constantEdge sumPair weakPair whole value189 value188'.split())
required.update('SliceCost.Hull.'+s for s in 'lattice projection planes verts exact merge'.split())
required.update('SliceCost.Incidence.'+s for s in 'noneZero noneOne noneTwo noneThree noneFour noneFive noneSix allCases sublist covered charged rowRecorded recorded lower witness'.split())
required.update('SliceCost.Interpolate.'+s for s in 'gate share common defect proportional contrast certify quotient secant perturb safe'.split())
required.update('SliceCost.LocalD.'+s for s in 'half signs strict triangle exclude'.split())
required.update('SliceCost.One.'+s for s in 'columnDrop upper resource twoCoordinates oneEvent six combined sharper joinAt crossing before after later'.split())
required.update('SliceCost.Plateau.'+s for s in 'centre transfer endPair budget star three events floor centreMass leftMass exactQ root distinguished reciprocal gap twoWays early endGap oneAtFive late pulse'.split())
required.update('SliceCost.Dual.'+s for s in 'three two limit envelope switch pulse'.split())
required.update('SliceCost.Root.'+s for s in 'lowerIdentity upperIdentity subtract positive lowSide highSide eliminate certificate discriminant endpoint cutoff normalize solve'.split())
required.update('SliceCost.Slope.'+s for s in 'threeEvents outside single skipDrop bound saturation corner rigid skip centre centreCap jump weight'.split())
required.update('SliceCost.Pulse.'+s for s in 'drops signs twoOutputs thirdOutput combined onZ atEquality'.split())
required.update('SliceCost.Incoming.'+s for s in 'threeEvents columns row accounting gain polynomial obstruction affine discriminant contact endpoint'.split())
required.update('SliceCost.Absent.'+s for s in 'combined skip capacity inactive twice cross twoMissing noMissing full separated fewer'.split())
required.update('SliceCost.Compress.'+s for s in 'scale rate zbound secondSkip first second amplify compressed three retained presence otherPresence skip'.split())
required.update('SliceCost.Arc.'+s for s in 'diagonal atFirst atFourth slope secondSlope concave obstruction conicMap parameter inverse mass pairCorrection noEarlySubstitution joinAt atJunction'.split())
required.update('SliceCost.Penalty.'+s for s in 'leftMass rightMass leftNet rightNet cost first fixedCost second cancel fourth'.split())
required.update('SliceCost.Outer.'+s for s in 'lowerWeight rigidity excess increasing half fiveEighths rightEnd discriminant parameter closed lastBelowHalf lastAbove firstLoss weakCounterexample'.split())
required.update('SliceCost.Extend.'+s for s in 'scale centre confined volume zeroPair exception both tight missingTwo secondWeight skip amplifier combined compressed missingSecond fraction retained missingFirst'.split())
required.update('SliceCost.Square.'+s for s in 'stationary skip omitMover budget privateWeight conserved transport energy threshold ceiling contact exceptional'.split())
found=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]",line)
    q=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
    if q:
        assert q[1] not in found
        found.add(q[1])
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
  local first
  first=$(grep -m1 'error:' "$tmp/control.log")
  printf '%s\n' "$first"
  case "$first" in
    *"error: linarith failed"*|*"error: omega could not"*|*"error: tactic 'decide' proved"*|*"error: unsolved goals"*) ;;
    *) echo "Unexpected diagnostic" >&2; exit 4;;
  esac
  grep -q "'SliceCost\.$3'.*sorryAx" "$tmp/control.log"
  printf 'PASS rejected %s\n' "$4"
}
control 's@3 ≤ 134\*L@3 ≤ 133*L@' Capacity.lean Capacity.three 'impossible bound at 189'
control 's@1 ≤ 44\*L@1 ≤ 43*L@' Capacity.lean Capacity.two 'impossible bound at 188'
control 's@3 ≤ 130\*L@3 ≤ 129*L@' Capacity.lean Capacity.price187 'impossible bound at 187'
control 's@(hd : d < 8)@(hd : d ≤ 8)@' Capacity.lean Capacity.pivot187 'missing strictness at eight'
control 's@16,16,15,15,14@16,15,15,15,14@' Edits.lean Edits.table 'premature price change at four'
control 's@↔ 7 ≤ k@↔ 6 ≤ k@' Edits.lean Edits.seven 'price fourteen with six edits'
control 's@(reserve : 9 ≤ 2\*x)@(reserve : 8 ≤ 2*x)@' Edits.lean Edits.activityThree 'insufficient reserve'
control 's@(positive : 0 < h)@(positive : 0 ≤ h)@' Edits.lean Edits.cancellation 'zero weight on the changing star'
control 's@18 ≤ (2\*L+3)\*D@19 ≤ (2*L+3)*D@' Event.lean Event.whole 'inflated pair estimate'
control 's@2 ≤ 3\*L := by rcases@2 < 3*L := by rcases@' Event.lean Event.value188 'exclusion of equality at width 188'
control 's@4 ≤ D\*L@5 ≤ D*L@' Event.lean Event.purePair 'inflated event cost'
control 's@18 ≤ p+2\*b@18 ≤ p+b@' Hull.lean Hull.lattice 'wrong second budget cut'
control 's@35 ≤ 2\*p+k@36 ≤ 2*p+k@' Hull.lean Hull.projection 'incorrect projection'
control 's@(rest : 0 ≤ other)@(rest : -1 ≤ other)@' Hull.lean Hull.merge 'allowing a loss on other merges'
control 's@possible 0 = false@possible 0 = true@' Incidence.lean Incidence.noneZero 'allowing an impossible free diagram'
control 's@7 ≤ a\.length + p@8 ≤ a.length + p@' Incidence.lean Incidence.lower 'an additional charge'
control 's@a\*b\*(r\*x-y)\*(v-u)@a*b*(r*x-y)*(v+u)@' Interpolate.lean Interpolate.defect 'incorrect sign in projected defect'
control 's@(proj : r\*(x-X) = y-Y)@(proj : r*(x+X) = y+Y)@' Interpolate.lean Interpolate.contrast 'sum instead of contrast'
control 's@M\*r\*y+N\*x ≤ r\*U+V@M*r*y+N*x ≤ r*U+V+1@' Interpolate.lean Interpolate.certify 'positive mixed slack'
control 's@(1-x-y)\*(x-y)@(1-x+y)*(x-y)@' Interpolate.lean Interpolate.perturb 'wrong secant'
control 's@X ≤ Y ∧ (X = Y@X < Y ∧ (X = Y@' LocalD.lean LocalD.signs 'assuming a strict comparison'
control 's@23 ≤ 6\*d\*L := by@24 ≤ 6*d*L := by@' One.lean One.combined 'one extra event unit'
control 's@11 ≤ 6\*(d-4)\*L := by@12 ≤ 6*(d-4)*L := by@' One.lean One.sharper 'inflated short segment'
control 's@↔ 96 ≤ 13\*d@↔ 95 ≤ 13*d@' One.lean One.crossing 'wrong crossing'
control 's@S ≤ 51+2\*E+e@S ≤ 50+2*E+e@' Plateau.lean Plateau.budget 'one fewer unit of total mass'
control 's@2 ≤ 9\*L ∧@3 ≤ 9*L ∧@' Plateau.lean Plateau.floor 'inflated plateau'
control 's@25 ≤ 98\*L@25 ≤ 97*L@' Plateau.lean Plateau.gap 'overcharging both centres'
control 's@(cap : 4\*d ≤ 19)@(cap : 4*d ≤ 20)@' Plateau.lean Plateau.early 'extending the short proof past 19 quarters'
control 's@1 ≤ 27\*B :=@1 ≤ 26*B :=@' Plateau.lean Plateau.exactQ 'an unattainable knee'
control 's@(cap : 19 ≤ 4\*d)@(cap : 18 ≤ 4*d)@' Plateau.lean Plateau.late 'extending the last segment too early'
control 's@4 ≤ 9\*L :=@5 ≤ 9*L :=@' Plateau.lean Plateau.oneAtFive 'inflated one-event bound'
control 's@(B-1/35)\*t@(B-1/36)*t@' Plateau.lean Plateau.pulse 'excess tilt on the first private row'
control 's@5 ≤ 3\*ell@6 ≤ 3*ell@' Dual.lean Dual.three 'strengthening the repeated-symbol average'
control 's@d ≤ 5+4\*ell@d ≤ 4+4*ell@' Dual.lean Dual.two 'a unit lost at the skip'
control 's@1 ≤ 7\*L@1 ≤ 6*L@' Dual.lean Dual.limit 'claiming a higher plateau'
control 's@9\*d ≤ 44@9*d ≤ 45@' Dual.lean Dual.switch 'moving the first switch'
control 's@(B-1/36)\*t@(B-1/37)*t@' Dual.lean Dual.pulse 'too much response variation'
control 's@90-7\*d-6\*U@91-7*d-6*U@' Root.lean Root.lowerIdentity 'wrong linear factor on the lower side'
control 's@35\*d^2-286\*d-429+@35*d^2-286*d-428+@' Root.lean Root.upperIdentity 'wrong intercept on the upper side'
control 's@65521 = 88@65520 = 88@' Root.lean Root.discriminant 'incorrect quadratic discriminant'
control 's@947 ≤ 100\*d@946 ≤ 100*d@' Root.lean Root.positive 'unsupported smaller cutoff'
control 's@8\*d\*X ≤ 108\*d@8*d*X ≤ 109*d@' Root.lean Root.eliminate 'excess mass on the six rows'
control 's@2\*v < 3@2*v < 2@' Slope.lean Slope.outside 'strict minima reduced too far'
control 's@2 ≤ z ∧ 3-z@3 ≤ z ∧ 3-z@' Slope.lean Slope.single 'too much forced drop'
control 's@8-2\*z ≤ e+g@9-2*z ≤ e+g@' Slope.lean Slope.skipDrop 'extra unit on the skip pair'
control 's@3\*a=1+5\*p@3*a=1+4*p@' Slope.lean Slope.rigid 'false rigidity at an interior profile'
control 's@9 ≤ 212\*B@9 ≤ 211*B@' Slope.lean Slope.centreCap 'charging more than the centre permits'
control 's@3\*t ≤ 1 ∧ 6\*@4*t ≤ 1 ∧ 6*@' Slope.lean Slope.jump 'artificially limiting the skip increment'
control 's@4\*n ≤ 39@4*n ≤ 38@' Slope.lean Slope.weight 'cutting a feasible endpoint weight'
control 's@A+p+q ≤ 2\*l ∧@A+p+q ≤ l ∧@' Pulse.lean Pulse.drops 'dropping a factor two in the diagonal mass'
control 's@-l ≤ 2\*v ∧@-l ≤ 3*v ∧@' Pulse.lean Pulse.signs 'excessively strong signed weight'
control 's@3\*t+2\*A ≤@4*t+2*A ≤@' Pulse.lean Pulse.combined 'incorrect coefficient in the three events'
control 's@3-2\*e-2\*l+2\*vp@3-e-2*l+2*vp@' Pulse.lean Pulse.onZ 'claiming too much on Z'
control 's@3\*B=4\*e ∧@3*B=3*e ∧@' Pulse.lean Pulse.atEquality 'wrong incoming mass at equality'
control 's@4\*t+2\*a-4\*l-4\*v\*(1+l) ≤ B :=@5*t+2*a-4*l-4*v*(1+l) ≤ B :=@' Incoming.lean Incoming.threeEvents 'forcing too much on the incoming row'
control 's@6+B-2\*b-a ≤ 2\*H :=@7+B-2*b-a ≤ 2*H :=@' Incoming.lean Incoming.columns 'raising the fixed coordinate'
control 's@(2\*D+1)\*a-6\*(u+S+Z) :=@(2*D+1)*a-7*(u+S+Z) :=@' Incoming.lean Incoming.accounting 'overcharging the diagonal and skips'
control 's@3\*(59401\*d^2+103706\*d-7884675)@3*(59401*d^2+103706*d-7884674)@' Incoming.lean Incoming.affine 'shift of the second contact polynomial'
control 's@ -29\*D^2+340\*D-464@ -29*D^2+340*D-463@' Incoming.lean Incoming.contact 'wrong contact of eight entries'
control 's@15-A-z+w+W@16-A-z+w+W@' Absent.lean Absent.capacity 'excess mass on Z'
control 's@16 ≤ 5\*C :=@17 ≤ 5*C :=@' Absent.lean Absent.twice 'stronger impossible volume bound'
control 's@9-4\*C ≤ Z :=@10-4*C ≤ Z :=@' Absent.lean Absent.cross 'insufficient capacity on the opposite edge'
control 's@11 ≤ 4\*(C+E)@12 ≤ 4*(C+E)@' Absent.lean Absent.twoMissing 'strengthening the pair inequality'
control 's@1 < 3\*g ∧ 1 < 3\*h@2 < 3*g ∧ 1 < 3*h@' Absent.lean Absent.fewer 'overstating a two-edge guarantee'
control 's@b < 27 :=@b < 26 :=@' Compress.lean Compress.scale 'unjustified second mass restriction'
control 's@5 < 12\*z :=@6 < 12*z :=@' Compress.lean Compress.zbound 'inflating the signed weight on Z'
control 's@13\*y ≤ 235 :=@13*y ≤ 226 :=@' Compress.lean Compress.secondSkip 'cutting the skip without sufficient mass'
control 's@9\*(a\*p+b\*q) :=@8*(a*p+b*q) :=@' Compress.lean Compress.amplify 'shrinking the amplification factor'
control 's@2\*M+7\*A ≤ 9\*e ∧ 4\*M < 9@2*M+7*A ≤ 9*e ∧ M < 2@' Compress.lean Compress.compressed 'old incompatible threshold for the compressed projection'
control 's@26\*a < 5 :=@26*a < 4 :=@' Compress.lean Compress.retained 'underestimating the retained saving'
control 's@(hi : q ≤ 27)@(hi : q ≤ 34)@' Compress.lean Compress.presence 'allowing the second preparation too much room'
control 's@3\*x < (D+2)\*(1+l)@5*x < (D+2)*(1+l)@' Compress.lean Compress.skip 'overshooting the last skip constraint'
control 's@36\*(404\*D-191\*d-2025)@36*(404*D-190*d-2025)@' Arc.lean Arc.atFourth 'false affine slope'
control 's@3\*z\*(1856-1365\*z)@0*z*(1856-1365*z)@' Arc.lean Arc.pairCorrection 'early substitution of the affine skip on the conic'
control 's@1365\*z < 1856@1365*z < 1857@' Arc.lean Arc.noEarlySubstitution 'including the point where both skips agree'
control 's@↔ 232\*d=2355@↔ 232*d=2354@' Arc.lean Arc.joinAt 'wrong first junction'
control 's@t ≤ 1440\*(P\*C-p\*C₀-p\*J)@t ≤ 1439*(P*C-p*C₀-p*J)@' Penalty.lean Penalty.leftNet 'larger than the remaining one over 1440 slack'
control 's@3337\*t ≤ 240\*A :=@3338*t ≤ 240*A :=@' Penalty.lean Penalty.rightMass 'overcharging the positive direction'
control 's@q\*C₀ ≤ 24 ∧@q*C₀ < 24 ∧@' Penalty.lean Penalty.cancel 'incorrect strict comparison at equality'
control 's@(cap : 2\*z ≤ 3\*q)@(cap : 2*z ≤ 4*q)@' Penalty.lean Penalty.fixedCost 'insufficient cost of filling the fixed position'
control 's@3\*D\*|a-b| ≤ 12\*t@4*D*|a-b| ≤ 12*t@' Outer.lean Outer.lowerWeight 'unsupported weight penalty for imbalance'
control 's@↔ 91\*D ≤ 940@↔ 91*D ≤ 941@' Outer.lean Outer.fiveEighths 'incorrect excess threshold'
control 's@8\*(4\*D+5\*d)-837@8*(4*D+5*d)-838@' Outer.lean Outer.rightEnd 'incorrect contact of the last family'
control 's@(lo : 41 < 4\*D)@(lo : 10 ≤ D)@' Outer.lean Outer.weakCounterexample 'insufficient premise to refute the shifted obstruction'
control 's@(gain : 20+e ≤ 2\*D)@(gain : 20 ≤ 2*D)@' Extend.lean Extend.centre 'discarding the excess term in the centre comparison'
control 's@3 ≤ 4\*C :=@4 ≤ 4*C :=@' Extend.lean Extend.volume 'false strengthened absent-coordinate threshold'
control 's@(small : 4\*M < 9)@(small : 4*M ≤ 9)@' Extend.lean Extend.tight 'including equality in the two-target test'
control 's@b < 27 :=@b < 26 :=@' Extend.lean Extend.secondWeight 'unproved second weight ceiling'
control 's@206\*f\*b ≤ 981\*q :=@206*f*b ≤ 980*q :=@' Extend.lean Extend.amplifier 'underestimating the second preparation fraction'
control 's@(cap : 8\*e < 5)@(cap : 8*e ≤ 5)@' Extend.lean Extend.compressed 'loss of the strict compressed bound'
control 's@427 < 128\*p :=@428 < 128*p :=@' Extend.lean Extend.retained 'rounding up the retained preparation'
control 's@(pn : 427 < 128\*p)@(pn : 426 < 128*p)@' Extend.lean Extend.missingFirst 'rounding down before the missing member test'
control 's@(hp : 0 < C)@(hp : 0 ≤ C)@' Square.lean Square.stationary 'dropping positive total preparation'
control 's@5 < s :=@6 < s :=@' Square.lean Square.skip 'raising the stationary skip'
control 's@dr+2\*d ≤ 25+j+k :=@dr+2*d ≤ 24+j+k :=@' Square.lean Square.budget 'independent subtraction of an extra unit'
control 's@8\*b ≤ 47 :=@8*b ≤ 46 :=@' Square.lean Square.privateWeight 'incorrect local cap'
control 's@4\*D-(45-dr)@4*D-(44-dr)@' Square.lean Square.transport 'excess net transport'
control 's@8\*D+2\*dt+d-97 ≤ B@8*D+2*dt+d-96 ≤ B@' Square.lean Square.energy 'lost constant in the weighted identity'
control 's@(hD : 41 ≤ 4\*D)@(hD : 40 ≤ 4*D)@' Square.lean Square.threshold 'underestimating the lower endpoint'
control 's@8\*(4\*D+5\*d) ≤ 837@8*(4*D+5*d) ≤ 836@' Square.lean Square.ceiling 'wrong sharp right hand side'
control 's@(cap : a+r+j+k+t ≤ 21)@(cap : a+r+j+k+t ≤ 22)@' Square.lean Square.exceptional 'one uncharged direction'
