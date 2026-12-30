#!/usr/bin/env bash
# Lean 4.19.0. Compiled Mathlib and its dependencies must be in LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.19.0,'
flags=(--exitOnPanic -j1 -t0 -s65536 -DElab.async=false -DwarningAsError=true)
tmp=$(mktemp -d)
trap 'rm -f "$tmp/run.log" "$tmp/Bad.lean" "$tmp/control.log"; rmdir "$tmp"' EXIT
{
  for f in Incoming.lean Contact.lean Rigidity.lean Threshold.lean Away.lean Confined.lean OtherCentre.lean Pressure.lean Junctions.lean Nineteen.lean Stars.lean Wide.lean Targets.lean Gates.lean Budget.lean Local.lean Prices.lean Spectrum.lean Survival.lean Bits.lean; do
    shasum -a 256 "$f"
    nice -n 15 lean "${flags[@]}" "$f"
  done
} 2>&1 | tee "$tmp/run.log"
python3 -IBS - "$tmp/run.log" <<'PY'
from pathlib import Path
import re,sys
required=set()
required.update('PlateauCost.Incoming.'+s for s in 'eta row correction residual motion three cleared stable force equality'.split())
required.update('PlateauCost.Contact.'+s for s in 'line single joint lost supplier root skip available compare transverse charge reserve prep'.split())
required.update('PlateauCost.Rigidity.'+s for s in 'vanishing noMotion lock equalize opposite weights critical absent split fixedWeight'.split())
required.update('PlateauCost.Threshold.'+s for s in 'isolating root bounds reciprocal contact arc defect order threeQuarters plateau lower crossing'.split())
required.update('PlateauCost.Away.'+s for s in 'paid drops outside remaining rootCost jointCentre onlyOne onlyOneClosed'.split())
required.update('PlateauCost.Confined.'+s for s in 'column away first combined awayCombined low restricted massTest'.split())
required.update('PlateauCost.OtherCentre.'+s for s in 'volumeTest awayPrice away switch reverseSwitch drops centreLimit switchBack switchAgain atJunction'.split())
required.update('PlateauCost.Pressure.'+s for s in 'selected rootTest rootColumn single threeCosts pairStationary mass volume curve limit upper combined'.split())
required.update('PlateauCost.Junctions.'+s for s in 'junction lowerJunction radicand invert last reciprocal joining threshold'.split())
required.update('PlateauCost.Nineteen.'+s for s in 'event singleRow stationary identity certificate widthBound rigidity saturated requiresWidth plateau endpoints'.split())
required.update('PlateauCost.Stars.'+s for s in 'reclassification saturation active impossibleThree remaining ext sharedRank pair soleCentre'.split())
required.update('PlateauCost.Wide.'+s for s in 'motion rate mass second share rise near presence onewide extensive enlarged'.split())
required.update('PlateauCost.Targets.'+s for s in 'volume single pair trinity positive charge share off four'.split())
required.update('PlateauCost.Gates.'+s for s in 'envelope spare derivative smooth pOnly qOnly cap three shift reflected extra tight'.split())
required.update('PlateauCost.Budget.'+s for s in 'ordered expectation shortCount fullCover exact whole noFalseAcceptance quadratic bits'.split())
required.update('PlateauCost.Local.'+s for s in 'threshold above third pay change price roots plateau offAxis full excluded sharp'.split())
required.update('PlateauCost.Prices.'+s for s in 'first second third late turns compareEarly compareMiddle compareLate arc charge price188 price189'.split())
required.update('PlateauCost.Spectrum.'+s for s in 'aggregate extra inclusion image previous singles indices residual forceCentre vertex monotone'.split())
required.update('PlateauCost.Survival.'+s for s in 'alternatives involvingOne negativeMass positiveMass mustSkip otherSupplier distinctSigns atMost separated extraWidth reuseFirst reuseSecond'.split())
required.update('PlateauCost.Bits.'+s for s in 'residue minimal head total many positive span totalCost forced oneQuery'.split())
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
  grep -F "'PlateauCost.$3' " "$tmp/control.log" | grep 'sorryAx' >/dev/null
  printf 'PASS rejected %s\n' "$4"
}
control '18s@3\*δ+A ≤ η+2\*h ∧@4*δ+A ≤ η+2*h ∧@' Incoming.lean Incoming.eta 'one extra drop'
control '26s@16+8\*τ+4\*v\*(1+τ) := by@15+8*τ+4*v*(1+τ) := by@' Incoming.lean Incoming.row 'underestimating the incoming row'
control '47s@2\*(S+E+H+G)+3\*A ≤ R@2*(S+E+H+G)+4*A ≤ R@' Incoming.lean Incoming.residual 'four copies of the defect'
control '53s@τ ≤ 8\*h := by@τ ≤ 7*h := by@' Incoming.lean Incoming.motion 'seven in the motion bound'
control '63s@D\*(6+5\*δ+4\*A-4\*h) ≤ 2\*d := by@D*(6+6*δ+4*A-4*h) ≤ 2*d := by@' Incoming.lean Incoming.three 'overstating the sum of weights'
control '71s@(D-4)\*(2\*d-72) := by@(D-4)*(2*d-73) := by@' Incoming.lean Incoming.cleared 'unit error on the right'
control '77s@(hc : 6\*P ≤ 17\*τ)@(hc : 6*P ≤ 18*τ)@' Incoming.lean Incoming.stable 'weakened transverse bound'
control '90s@6\*(E+t)+120\*A+25\*R ≤ 0 := by@6*(E+t)+152*A+25*R ≤ 0 := by@' Incoming.lean Incoming.force 'excess cost 152'
control '25s@U-T+E = Ac+Ak+1@U-T+E = Ac+Ak+2@' Contact.lean Contact.single 'local cost off by one'
control '31s@U-T+V-Z+E+G = 11@U-T+V-Z+E+G = 10@' Contact.lean Contact.joint 'wrong two row total'
control '50s@d-5-Y ≤ S := by@d-4-Y ≤ S := by@' Contact.lean Contact.supplier 'charging a fourth preparation'
control '58s@d-3 ≤ S := by@d-2 ≤ S := by@' Contact.lean Contact.root 'false root charge'
control '74s@d+E ≤ 36+X@d+E ≤ 35+X@' Contact.lean Contact.available 'one too few at the supplier'
control '88s@12\*P ≤ 17\*U := by@12*P ≤ 16*U := by@' Contact.lean Contact.transverse 'smaller transfer coefficient'
control '112s@34\*(1+τ) ≤ 5\*l := by@35*(1+τ) ≤ 5*l := by@' Contact.lean Contact.prep 'incorrect minimum supply'
control '51s@(eventJ : B ≥ δ+j)@(eventJ : B ≥ j)@' Rigidity.lean Rigidity.equalize 'remove the first residual'
control '58s@(rem : B+t ≤ 1)@(rem : B+t ≤ 2)@' Rigidity.lean Rigidity.opposite 'allow double room'
control '65s@(sum : j+k ≤ 2\*q)@(sum : j+k ≤ 3*q)@' Rigidity.lean Rigidity.weights 'slack at equality'
control '74s@4\*D+5\*q = 108 :=@4*D+5*q = 107 :=@' Rigidity.lean Rigidity.critical 'wrong contact'
control '92s@41 ≤ 8\*x ∧@42 ≤ 8*x ∧@' Rigidity.lean Rigidity.split 'overstating the left share'
control '100s@4\*(2\*D+q)+3\*D\*|u-v|@4*(2*D+q)+4*D*|u-v|@' Rigidity.lean Rigidity.fixedWeight 'increasing the slope of the imbalance'
control '18s@1000\*s < 30017@1000*s < 30016@' Threshold.lean Threshold.isolating 'too narrow interval'
control '32s@1000\*C < 10311@1000*C < 10310@' Threshold.lean Threshold.bounds 'too small upper bound'
control '51s@108-4\*D-5\*d@107-4*D-5*d@' Threshold.lean Threshold.defect 'incorrect contact'
control '63s@8\*d < 11\*D@8*d < 10*D@' Threshold.lean Threshold.threeQuarters 'earlier switch'
control '19s@2\*d+13-2\*T-2\*b ≤@2*d+14-2*T-2*b ≤@' Away.lean Away.paid 'unpaid unit'
control '38s@905+166\*a ≤@906+166*a ≤@' Away.lean Away.outside 'stronger joint cost'
control '44s@4\*(R+2) ≤ 51 :=@4*(R+2) ≤ 50 :=@' Away.lean Away.remaining 'less remaining mass'
control '52s@64 ≤ 5\*(R+2)@65 ≤ 5*(R+2)@' Away.lean Away.rootCost 'higher minimum root charge'
control '77s@13 ≤ R+2 :=@14 ≤ R+2 :=@' Away.lean Away.onlyOneClosed 'false closed bound'
control '17s@: 5 ≤ d := by@: 6 ≤ d := by@' Confined.lean Confined.column 'incorrect minimum d'
control '20s@: 7 ≤ d := by@: 8 ≤ d := by@' Confined.lean Confined.away 'higher threshold for an outside centre'
control '25s@17-3\*n ≤ 6\*(d-n)\*L :=@18-3*n ≤ 6*(d-n)*L :=@' Confined.lean Confined.first 'extra first charge'
control '32s@17 ≤ 6\*d\*L := by@18 ≤ 6*d*L := by@' Confined.lean Confined.combined 'treating the centre as a stronger obstruction'
control '39s@15 ≤ 6\*d\*L := by@16 ≤ 6*d*L := by@' Confined.lean Confined.awayCombined 'overshooting displacement'
control '46s@11 ≤ 6\*(d-2)\*L := by@12 ≤ 6*(d-2)*L := by@' Confined.lean Confined.low 'inflating the low-price numerator'
control '19s@7-w ≤ 2\*n\*L := by@8-w ≤ 2*n*L := by@' OtherCentre.lean OtherCentre.volumeTest 'losing a residual'
control '24s@1 ≤ (d-5)\*L := by@2 ≤ (d-5)*L := by@' OtherCentre.lean OtherCentre.awayPrice 'doubling the price'
control '56s@5 ≤ (d+12)\*L := by@5 ≤ (d+11)*L := by@' OtherCentre.lean OtherCentre.centreLimit 'too little capacity'
control '51s@5 ≤ 2\*d\*L := by@6 ≤ 2*d*L := by@' OtherCentre.lean OtherCentre.drops 'higher cost for two drops'
control '25s@)\*D ≤ 12\*w := by@)*D ≤ 11*w := by@' Pressure.lean Pressure.selected 'wrong normalization of the double comparison'
control '35s@(5+T)\*D ≤ 3\*(w+n)+12 := by@(5+T)*D ≤ 3*(w+n)+11 := by@' Pressure.lean Pressure.rootTest 'stronger comparison cost'
control '48s@(K-tj+ij)\*D ≤ 24+2\*n := by@(K-tj+ij)*D ≤ 23+2*n := by@' Pressure.lean Pressure.single 'removing one from the competing centre'
control '54s@D\*(A+3)-12 ≤ x+y+z :=@D*(A+3)-11 ≤ x+y+z :=@' Pressure.lean Pressure.threeCosts 'underestimating the centre'
control '60s@≥ 21-4\*A := by@≥ 22-4*A := by@' Pressure.lean Pressure.pairStationary 'extra stationary mass'
control '65s@2\*M+10\*D ≤ 127 := by@2*M+10*D ≤ 126 := by@' Pressure.lean Pressure.mass 'extra charge on the root'
control '70s@5\*D-50 ≤ T := by@5*D-49 ≤ T := by@' Pressure.lean Pressure.volume 'too little capacity before the last curve'
control '74s@5\*D\*(D-9) ≤ 3\*(w+n+4) := by@5*D*(D-9) ≤ 3*(w+n+3) := by@' Pressure.lean Pressure.curve 'replacing four by three'
control '79s@2\*D^2-12\*D-81 ≤ 0 := by@2*D^2-12*D-80 ≤ 0 := by@' Pressure.lean Pressure.limit 'cutting off the true endpoint'
control '16s@(sq : s^2 = 9105) (guess : 8\*a = 9+s)@(sq : s^2 = 9106) (guess : 8*a = 9+s)@' Junctions.lean Junctions.junction 'incorrect first radicand'
control '38s@: D ≤ Z := by@: D < Z := by@' Junctions.lean Junctions.invert 'discarding equality'
control '44s@2\*d+10\*D = 127 :=@2*d+10*D = 126 :=@' Junctions.lean Junctions.last 'incorrect mass at equality'
control '68s@1000\*D < 10036@1000*D < 10035@' Junctions.lean Junctions.threshold 'unsupported rounding'
control '21s@K\*D ≤ 2\*(c+w+n) :=@K*D ≤ 2*(c+w) :=@' Nineteen.lean Nineteen.event 'omit the second supplier'
control '27s@: 8\*b ≤ 47 :=@: 8*b ≤ 46 :=@' Nineteen.lean Nineteen.singleRow 'tighten one stationary row'
control '40s@5\*(61-6\*D) =@5*(60-6*D) =@' Nineteen.lean Nineteen.identity 'false slack constant'
control '50s@52\*a+60\*(K-5-a)@53*a+60*(K-5-a)@' Nineteen.lean Nineteen.certificate 'overcharge the deviation in A'
control '60s@6\*D ≤ 61 :=@6*D < 61 :=@' Nineteen.lean Nineteen.widthBound 'erase the rational endpoint'
control '70s@12\*m = 161 ∧@12*m = 160 ∧@' Nineteen.lean Nineteen.rigidity 'wrong optimal moving weight'
control '80s@8\*f=47 ∧ 8\*g=47 ∧@8*f=46 ∧ 8*g=47 ∧@' Nineteen.lean Nineteen.saturated 'false saturation value'
control '95s@1663\*b = 54 :=@1663*b = 55 :=@' Nineteen.lean Nineteen.endpoints 'incorrect cap at the right boundary'
control '22s@N+n=184+d+2\*o+c+t :=@N=184+d+2*o+c+t :=@' Stars.lean Stars.reclassification 'miss the counting correction'
control '30s@N=187 ∧ n=2 ∧ z=s@N=187 ∧ n=1 ∧ z=s@' Stars.lean Stars.saturation 'understate the star count'
control '39s@2\*r+3\*m ≤ 2\*c@2*r+2*m ≤ 2*c@' Stars.lean Stars.impossibleThree 'omit one matching incidence'
control '47s@m=0 ∧ r=2 ∧ t=4@m=0 ∧ r=1 ∧ t=4@' Stars.lean Stars.remaining 'wrong strict star count'
control '51s@a=5 ∧ b=6@a=4 ∧ b=6@' Stars.lean Stars.ext 'undercount external dimension'
control '61s@4\*(sj+sk) ≤ 33 :=@4*(sj+sk) ≤ 32 :=@' Stars.lean Stars.pair 'false pair bound'
control '19s@τ ≤ 2\*H :=@τ ≤ H :=@' Wide.lean Wide.motion 'double the incoming gain'
control '41s@b < 33 :=@b < 30 :=@' Wide.lean Wide.mass 'impose the later bound too early'
control '60s@1 ≤ 10\*τ :=@1 ≤ 8*τ :=@' Wide.lean Wide.rise 'stronger transverse threshold'
control '73s@θ\*P+δ ≤ ε@θ*P+δ ≤ ε+1@' Wide.lean Wide.presence 'allow excessive preparation'
control '81s@V ≤ 8+2\*τ@V ≤ 11+2*τ@' Wide.lean Wide.onewide 'weaken the one-wide upper bound'
control '89s@2 ≤ C\*L ∨ 17 ≤ 6\*d\*L@2 ≤ C*L ∨ 18 ≤ 6*d*L@' Wide.lean Wide.extensive 'move the genuine crossover'
control '22s@g < 9 ∧ g+4\*A < 17@g < 8 ∧ g+4*A < 17@' Targets.lean Targets.single 'mistake single-target ceiling'
control '28s@x+y < 14 :=@x+y < 13 :=@' Targets.lean Targets.pair 'mistake pair ceiling'
control '51s@233/8+d+h-2\*ε-2\*A ≤ S@234/8+d+h-2*ε-2*A ≤ S@' Targets.lean Targets.charge 'drop an eighth of slack'
control '57s@233/8+d+h-2\*ε-2\*A ≤ 50@233/8+d+h-2*ε-2*A ≤ 51@' Targets.lean Targets.share 'enlarge the face budget'
control '64s@A < 3 :=@A < 5/2 :=@' Targets.lean Targets.off 'make the off-axis estimate too strong'
control '18s@100\*a\*x ≤ 1@101*a*x ≤ 1@' Gates.lean Gates.envelope 'force an excessive leading derivative'
control '23s@(1+3\*T/2) ≤ (1-s^2/4)@(1+3*T/2) ≤ (1-s^2)@' Gates.lean Gates.spare 'spend the full slack at unit distance'
control '29s@g^3+3\*g^2 ≤ 4\*s^2@g^3+3*g^2 ≤ 3*s^2@' Gates.lean Gates.derivative 'forget the cost of the first factor'
control '33s@3\*ε\*x/53 ≤ r+a@14*ε*x/53 ≤ r+a@' Gates.lean Gates.smooth 'exceed the support allowance'
control '41s@9/212+3\*δ/53 ≤ B@9/212+3*δ/2 ≤ B@' Gates.lean Gates.qOnly 'use the wrong hidden slope'
control '45s@0 ≤ 212\*B-9@0 ≤ 212*B-10@' Gates.lean Gates.cap 'misplace the low endpoint'
control '53s@(top : s ≤ 72)@(top : s ≤ 107)@' Gates.lean Gates.shift 'allow insufficient initial skip capacity'
control '68s@12+a\*t=w\*B@13+a*t=w*B@' Gates.lean Gates.tight 'increase the residual'
control '18s@(lengths : m ≤ (k+1)\*w)@(lengths : m ≤ (k+2)*w)@' Budget.lean Budget.ordered 'allow one extra block to carry rank'
control '27s@m+l\*t ≤ x+y@m+l*t+1 ≤ x+y@' Budget.lean Budget.expectation 'demand one extra query'
control '34s@u ≤ k :=@u < k :=@' Budget.lean Budget.shortCount 'exclude the maximum short count'
control '38s@(short : z ≤ u)@(short : z ≤ u+1)@' Budget.lean Budget.fullCover 'allow a deficient union'
control '44s@y=m+l\*t :=@y=m+l*t+1 :=@' Budget.lean Budget.exact 'miscount one transcript'
control '60s@(84:ℕ)@(85:ℕ)@' Budget.lean Budget.quadratic 'alter the five-bit example'
control '64s@(64/10+1)@(128/10+1)@' Budget.lean Budget.bits 'add one fair bit to the no-go side'
control '17s@r\*r=916369@r*r=916368@' Local.lean Local.threshold 'alter the local contact'
control '24s@279 ≤ 8\*F0@280 ≤ 8*F0@' Local.lean Local.above 'move the rank threshold'
control '43s@0 ≤ t := by@1 ≤ t := by@' Local.lean Local.third 'positive slack at the attained lower endpoint'
control '52s@d+4\*m-21+@d+4*m-20+@' Local.lean Local.pay 'lose a unit in the local budget'
control '74s@F0+8\*D-97+2\*ξ ≤ cost@F0+8*D-96+2*ξ ≤ cost@' Local.lean Local.price 'overcharge weighted pairs'
control '82s@71 < 16\*t@72 < 16*t@' Local.lean Local.roots 'round up the third weight'
control '97s@2\*ξ ≤ 83-8\*D@2*ξ ≤ 82-8*D@' Local.lean Local.plateau 'understate the possible range'
control '111s@(one : 2 ≤ p)@(one : 1 ≤ p)@' Local.lean Local.full 'drop an endpoint'
control '117s@(cap : k ≤ 6)@(cap : k ≤ 7)@' Local.lean Local.excluded 'give an extra rank'
control '122s@k=5 ∧ a=4@k=6 ∧ a=4@' Local.lean Local.sharp 'rule out rank five on contact'
control '15s@(cap : 4\*d ≤ 19)@(cap : 4*d ≤ 20)@' Prices.lean Prices.first 'extend the first regime to five'
control '24s@(cap : 19 ≤ 4\*d)@(cap : 18 ≤ 4*d)@' Prices.lean Prices.second 'extend the second regime to nine halves'
control '39s@(5\*x < 1 ∧ 7\*y ≥ 1)@(4*x < 1 ∧ 7*y ≥ 1)@' Prices.lean Prices.late 'weaken the late interval'
control '45s@38\*v=15 ∧ 38\*(u-v)=7@38*v=15 ∧ 38*(u-v)=8@' Prices.lean Prices.turns 'increase the maximal difference'
control '51s@(two : 5 ≤ 2\*d\*y)@(two : 4 ≤ 2*d*y)@' Prices.lean Prices.compareEarly 'equal early costs'
control '69s@17 ≤ 6\*d\*y@16 ≤ 6*d*y@' Prices.lean Prices.compareLate 'allow a smaller reciprocal branch'
control '82s@61 < 6\*D@62 < 6*D@' Prices.lean Prices.arc 'round up the late comparison'
control '89s@18\*y ≤ 55 ∧ (18\*y=55@18*y ≤ 54 ∧ (18*y=55@' Prices.lean Prices.charge 'undercharge at five'
control '104s@90\*(y-x) ≤ 19\*d@90*(y-x) ≤ 18*d@' Prices.lean Prices.price188 'misstate price at width 188'
control '113s@6\*y ≤ 11\*x@6*y ≤ 10*x@' Prices.lean Prices.price189 'misstate ratio at width 189'
control '20s@9 ≤ a ∧ a ≤ 14 ∧@10 ≤ a ∧ a ≤ 14 ∧@' Spectrum.lean Spectrum.aggregate 'omit the first possible simultaneous count'
control '24s@2\*ordinary+root ≤ b@ordinary+root ≤ b@' Spectrum.lean Spectrum.extra 'forget one paired label'
control '28s@p+q=21+s@p+q=22+s@' Spectrum.lean Spectrum.inclusion 'increase product price'
control '33s@(4 ≤ a+b ∧@(5 ≤ a+b ∧@' Spectrum.lean Spectrum.image 'assert the old gap on the new table'
control '37s@(5 ≤ a+b ∧@(6 ≤ a+b ∧@' Spectrum.lean Spectrum.previous 'remove a surviving old count'
control '41s@a+b=4 ↔@a+b=5 ↔@' Spectrum.lean Spectrum.singles 'move the unique first pair'
control '44s@s ≤ 21))@s ≤ 22))@' Spectrum.lean Spectrum.indices 'require an impossible last count'
control '56s@12+7\*x+6\*y+11\*z=72@12+7*x+6*y+11*z=73@' Spectrum.lean Spectrum.residual 'permit slack after the two forced reads'
control '61s@x+y+z=0@x+y+z=1@' Spectrum.lean Spectrum.forceCentre 'relax the zero sum'
control '66s@3\*z=1 := by@3*z=2 := by@' Spectrum.lean Spectrum.vertex 'double the third coordinate'
control '70s@s ≤ u := by@s < u := by@' Spectrum.lean Spectrum.monotone 'assume strict monotonicity'
control '18s@u+v ≤ 9@u+v ≤ 10@' Survival.lean Survival.alternatives 'weaken the joint preparation test'
control '25s@8\*c ≤ 47@8*c ≤ 57@' Survival.lean Survival.involvingOne 'allow a larger second beta'
control '33s@p+q+z ≤ 9@p+q+z ≤ 10@' Survival.lean Survival.negativeMass 'overallocate the negative branch'
control '37s@t ≤ 9@t ≤ 10@' Survival.lean Survival.positiveMass 'overallocate the positive branch'
control '40s@3\*p-2\*x < 0@3*p-2*x ≤ 0@' Survival.lean Survival.mustSkip 'remove strict negativity'
control '43s@0 < value@0 ≤ value@' Survival.lean Survival.otherSupplier 'permit an empty supplier'
control '52s@old ≤ 165@old ≤ 164@' Survival.lean Survival.atMost 'assert a third mandatory edit'
control '56s@old ≤ 163@old ≤ 162@' Survival.lean Survival.separated 'lose another law in the separated pair'
control '60s@167 ≤ old → 191@167 ≤ old → 192@' Survival.lean Survival.extraWidth 'forbid reinstatement at width 191'
control '62s@3\*z=2\*x+y@3*z=x+2*y@' Survival.lean Survival.reuseFirst 'reverse first weights'
control '65s@4\*z=3\*x+y@4*z=2*x+2*y@' Survival.lean Survival.reuseSecond 'rebalance second weights'
control '19s@u<w := by omega@u+1<w := by omega@' Bits.lean Bits.residue 'exclude maximum remainder'
control '22s@covered : m ≤ w\*l@covered : m ≤ w*l+1@' Bits.lean Bits.minimal 'allow a missing dimension'
control '34s@m+r\*t ≤ c+tail@m+r*t < c+tail@' Bits.lean Bits.total 'require higher expected cost'
control '44s@dim : 0 < m@dim : 0 ≤ m@' Bits.lean Bits.positive 'force a query in dimension zero'
control '52s@m ≤ v\*d+(w-v)\*(d+1)@m < v*d+(w-v)*(d+1)@' Bits.lean Bits.span 'demand excess rank in a tight block'
control '60s@u\*d+(w+r-u)\*(d+1)=m+r\*(d+1)@u*d+(w+r-u)*(d+1)=m+r*(d+1)+1@' Bits.lean Bits.totalCost 'count one more query'
control '69s@c=m ∧ tail=r\*t@c=m+1 ∧ tail=r*t@' Bits.lean Bits.forced 'leave slack at equality'
