import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Weighted events and stationary mass on four nonzero stars.
The incidence argument and identification of the three events are analytic.
These implications work over any linearly ordered field, without limits.
-/
namespace SliceCost.Plateau
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem centre (m T h p W : F)
    (lower : m=8+h+p-W) (balance : h+T=6)
    (pp : 0 ≤ p) (ww : 2*W ≤ 15) : 13 ≤ 2*(m+T) := by linarith

theorem transfer (z w s t q b : F) (old : 3*z=s) (alt : 3*w=t)
    (skip : s-t=9-q) (eq : b=z-w-q) :
    3*b=9-4*q := by linarith

/-- Two remaining centres share one weight-nine bound. -/
theorem endPair (tc td sc sd zc zd uc ud nc nd cc cd : F)
    (a : sc ≤ tc+1+zc) (b : sd ≤ td+1+zd) (cap : zc+zd ≤ 9)
    (c : uc ≤ sc) (d : ud ≤ sd)
    (e : 13 ≤ 2*(nc+tc)) (f : 13 ≤ 2*(nd+td))
    (g : cc = nc-uc) (h : cd = nd-ud) :
    2-2*(tc+td) ≤ cc+cd := by linarith

theorem budget (E e ta tb tc td S A B C : F)
    (mass : S+A+B+C ≤ 58)
    (u : A+ta ≥ 5/2) (v : ta ≤ 2+e)
    (w : 17/2-2*tb ≤ B) (x : 2-2*(tc+td) ≤ C)
    (sum : tb+tc+td ≤ 2+E) : S ≤ 51+2*E+e := by linarith

theorem star (h v a b c e : F) (cost : a+b+c ≥ 5+e)
    (p : a ≤ h) (s : b ≤ v) (zero : c=0) :
    5+e ≤ h+v := by linarith

theorem three (b c d x : F) (i : 5+x ≤ c+d) (j : 5+x ≤ b+d)
    (k : 5+x ≤ b+c) : 3*(5+x) ≤ 2*(b+c+d) := by linarith

/-- Inputs are the three event inequalities after summing in the six
ordered directions. t here is the sum of the three off-centre masses. -/
theorem events (r n s S L G D e V t : F)
    (one : 8+4*e+t+V ≤ 6*r*L)
    (two : 3*(5+G+D+V)-t ≤ 6*n*L)
    (other : 3*(5+G+D) ≤ 2*s*L)
    (defn : S = r+n+s) :
    68+12*(G+D)+4*e+4*V ≤ 6*S*L := by
  rw [defn]
  linarith

theorem floor (S L G D e V : F)
    (eg : 0 ≤ G) (ed : 0 ≤ D) (ee : 0 ≤ e) (ev : 0 ≤ V)
    (el : 0 ≤ L)
    (bound : S ≤ 51+2*G+e)
    (obs : 68+12*(G+D)+4*e+4*V ≤ 6*S*L) :
    2 ≤ 9*L ∧ (9*L = 2 → G = 0 ∧ D = 0 ∧ e = 0 ∧ V = 0 ∧ S = 51) := by
  have cmp := mul_le_mul_of_nonneg_right bound el
  constructor
  · by_contra! h
    linarith [mul_le_mul_of_nonneg_left h.le eg, mul_le_mul_of_nonneg_left h.le ee]
  · intro h
    have hu := mul_le_mul_of_nonneg_left h.le eg
    have hv := mul_le_mul_of_nonneg_left h.le ee
    have hs := congrArg (fun x => S*x) h
    dsimp at hs
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem centreMass (i j k L x : F)
    (zero : x=0) (p : (i+j)*L = 5+x)
    (q : (i+k)*L = 5+x) (s : (j+k)*L = 5+x) (h : 9*L=2) :
    4*i=45 ∧ 4*j=45 ∧ 4*k=45 := by
  have u := congrArg (fun z => i*z) h
  have v := congrArg (fun z => j*z) h
  have w := congrArg (fun z => k*z) h
  dsimp at u v w
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem leftMass (S i j k r n : F) (tot : S=51) (defn : S=i+j+k+r+n)
    (a : 4*i=45) (b : 4*j=45) (c : 4*k=45) : 4*(r+n)=69 := by linarith

theorem exactQ (r n m B : F) (h : 4*(r+n)=69)
    (budget4 : 2*(r+n+m) ≤ 75) (func : 3 ≤ 4*m*B)
    (pos : 0 ≤ B) : 1 ≤ 27*B := by
  linarith [mul_le_mul_of_nonneg_right (show 4*m ≤ 81 by linarith) pos]

/-- Two pure extra names. Weighted opposite changes at the centre cancel
a possible skip term, with no need to identify that skip in isolation. -/
theorem root (L r s : F) (a : 2+s ≤ r*L) (b : 2-s ≤ r*L) :
    2 ≤ r*L := by linarith

theorem distinguished (L t x y : F) (sum : x+y=1) (a : 2+x ≤ t*L)
    (b : 2+y ≤ t*L) : 5 ≤ 2*t*L := by linarith

theorem reciprocal (a b S T U : F)
    (bud : S+a+b ≤ 58)
    (ca : 13 ≤ 2*(a+T)) (cb : 13 ≤ 2*(b+U))
    (ta : T=2) (tb : U=2) : S ≤ 49 := by linarith

theorem gap (L r t i j : F)
    (pos : 0 ≤ L) (bud : r+t+i+j ≤ 49)
    (a : 2 ≤ r*L) (b : 5 ≤ 2*t*L)
    (p : 4 ≤ i*L) (q : 4 ≤ j*L) :
    25 ≤ 98*L ∧ 1 < 4*L ∧ 2 < 9*L := by
  have cmp := mul_le_mul_of_nonneg_right bud pos
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- At width 188 either one small star exists or a constant position
leaves one directed observation with drop at most one. -/
theorem twoWays (d L e f x y z b : F)
    (capX : x+2 ≤ d) (capY : y+2 ≤ d) (capZ : z+2 ≤ d)
    (sum : 6+b ≤ x+y+z)
    (pair : 6-b ≤ e+f) (left : e ≤ d*L) (right : f ≤ d*L)
    (alternative : x ≤ 1 ∨ e ≤ 1) :
    (15 ≤ 2*d*(L+1)) ∨ (17 ≤ d*(L+3)) := by
  rcases alternative with h|h
  · left; linarith
  · right; linarith

theorem early (d L : F) (cap : 4*d ≤ 19)
    (alt : (15 ≤ 2*d*(L+1)) ∨ (17 ≤ d*(L+3))) :
    15 ≤ 2*d*(L+1) := by
  rcases alt with h|h <;> linarith

theorem endGap (d L : F) (cap : 4*d < 19)
    (slope : 15 = 2*d*(L+1)) (second : 17 ≤ d*(L+3)) : False := by
  linarith

/-- The non-pure case at d=5 uses only the strict width bound,
the first event and the row-sum constraint on a single centre. -/
theorem oneAtFive (A d n t z L : F)
    (pos : 0 ≤ L) (zero : 0 ≤ A) (reserve : 5+A ≤ d+n)
    (cap : d+n ≤ 5) (mass : A=0 → t ≤ 1) (need : 3 ≤ n+t)
    (mean : t ≤ 3*z) (event : 2-(t-z) ≤ d*L) :
    4 ≤ 9*L := by
  have guard : t ≤ 1 := mass (by linarith)
  linarith [mul_le_mul_of_nonneg_right (show d ≤ 3 by linarith) pos]

theorem late (d L : F) (cap : 19 ≤ 4*d)
    (alt : (15 ≤ 2*d*(L+1)) ∨ (17 ≤ d*(L+3))) :
    17 ≤ d*(L+3) := by
  rcases alt with h|h <;> linarith

theorem pulse (B x t : F) (above : 1 ≤ 27*B) (ht : 0 ≤ t)
    (lower : 0 ≤ x) (upper : x ≤ (B-1/35)*t) :
    (1/35)*t+x ≤ B*t ∧ (1/60)*t+(7/12)*x ≤ B*t := by
  have h : 0 ≤ B*t := mul_nonneg (by linarith) ht
  exact ⟨by linarith, by linarith⟩

#print axioms oneAtFive
#print axioms late
#print axioms pulse
#print axioms centre
#print axioms transfer
#print axioms endPair
#print axioms budget
#print axioms star
#print axioms three
#print axioms events
#print axioms floor
#print axioms centreMass
#print axioms leftMass
#print axioms exactQ
#print axioms root
#print axioms distinguished
#print axioms reciprocal
#print axioms gap
#print axioms twoWays
#print axioms early
#print axioms endGap
end SliceCost.Plateau
