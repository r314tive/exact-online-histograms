import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Structural extension to e < 5/8. All hypotheses are scalar. In particular
the enumeration of incidence patterns is not an implicit Lean hypothesis.
It is a separate finite check with a written transfer argument.
-/
namespace SliceCost.Extend
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem scale (D e : F) (nn : 0 ≤ e)
    (gain : 72 ≤ (D-4)*(12-e)) (em : 8*e < 5) : 20+e ≤ 2*D := by
  apply le_of_mul_le_mul_left _ (show 0 < 12-e from by linarith)
  linarith [mul_nonneg nn nn]

theorem centre (D e a b A : F)
    (gain : 20+e ≤ 2*D) (en : 0 ≤ e) (em : 8*e < 5)
    (identity : a+b=3+A) (first : a*D ≤ 24)
    (second : b ≤ 2+e) : A < 2 := by
  have x := mul_nonneg (sub_nonneg.mpr gain) (show 0 ≤ 3-e from by linarith)
  have y := mul_nonneg en (sub_nonneg.mpr (le_of_lt em))
  by_contra ng
  have h := mul_nonneg (show 0 ≤ a-(3-e) from by linarith)
    (show 0 ≤ D from by linarith)
  linarith

theorem confined (e cost : F) (em : 8*e < 5)
    (param : cost=2+e) (lower : 17 ≤ 6*cost) : False := by
  linarith

theorem volume (z q s m n a C Z x y w W u : F)
    (vol : 15-a-z+q+s ≤ Z+x+y) (off : 3*x=z)
    (left : z ≤ 3*m) (bound : 2*y ≤ 12+n+w)
    (other : 2*Z ≤ 12+u+W)
    (qn : 0 ≤ q) (sn : 0 ≤ s) (sum : w+W ≤ s)
    (budget : a+m+n+u ≤ C) (an : 0 ≤ a) (nn : 0 ≤ n) (un : 0 ≤ u) :
    3 ≤ 4*C := by
  linarith

theorem zeroPair (C A : F)
    (sum : 4*(C+A)<9) (edge : 11 ≤ 4*(C+A)) : False := by
  linarith

theorem exception (x y m : F) (sum : 4*(x+y)<9)
    (first : 7 ≤ 4*m) (test : m ≤ x) : 2*y < 1 := by
  linarith

theorem both (M a b : F) (small : 4*M < 13)
    (row : 18-M ≤ 9*(a+b)) (ac : a ≤ 1) (bc : b ≤ 1) :
    23 < 36*a ∧ 23 < 36*b := by
  constructor <;> linarith

theorem tight (M a b : F) (small : 4*M < 9)
    (row : 18-M ≤ 9*(a+b)) (ac : a ≤ 1) (bc : b ≤ 1) :
    M < 3*a ∧ M < 3*b := by
  constructor <;> linarith

theorem missingTwo (M a b c x y : F) (small : 4*M < 9)
    (row : 18-M ≤ 9*(a+b+c)) (cc : c ≤ 1) (ab : x+y ≤ M)
    (low : 3*a ≤ x) (other : 3*b ≤ y) : False := by
  linarith

theorem secondWeight (D d q b : F)
    (lo : 10 ≤ D) (hi : D ≤ 14) (limit : 16*d ≤ 21*D)
    (z : 73*D-360 ≤ 48*D*q) (cost : 2*b*q ≤ 2*d+15) : b < 27 := by
  have gap := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have a := mul_le_mul_of_nonneg_left limit (show 0 ≤ D from by linarith)
  have x := mul_le_mul_of_nonneg_left cost (show 0 ≤ D from by linarith)
  by_contra ng
  have t := mul_nonneg (sub_nonneg.mpr (le_of_not_gt ng))
    (show 0 ≤ D*q from by linarith)
  linarith

theorem skip (t x d : F) (em : 8*t < 5)
    (m : 25 ≤ 3*d) (xn : 0 ≤ x)
    (s : (2-t)*x ≤ 2*(12-d)) : 3*x < 16 := by
  have h := mul_nonneg (sub_nonneg.mpr (le_of_lt em)) xn
  by_contra ng
  have a := mul_pos (sub_pos.mpr em) (show 0 < x from by linarith)
  linarith

theorem amplifier (p q a b f : F)
    (pn : 2 ≤ p) (pc : 8*p ≤ 93) (qmin : 2 ≤ q)
    (pa : p ≤ a) (pcost : 3*(a-p) < 16)
    (qb : q ≤ b) (bc : b ≤ 27) (fn : 0 ≤ f)
    (eq : f*(a+b)=p+q) :
    3*f*a < 11*p ∧ 206*f*b ≤ 981*q := by
  have pos : 0 < a+b := by linarith
  have fc : f ≤ 1 := by
    apply le_of_mul_le_mul_right _ pos
    linarith
  have h := mul_le_mul_of_nonneg_right fc (show 0 ≤ a from by linarith)
  have w := mul_nonneg (sub_nonneg.mpr bc) (show 0 ≤ p from by linarith)
  have r := mul_nonneg fn (show 0 ≤ 27*(a+b)-b*(p+27) from by linarith)
  have t := mul_nonneg (sub_nonneg.mpr qmin) (show 0 ≤ p from by linarith)
  constructor
  · linarith
  · apply le_of_mul_le_mul_right _ (show 0 < p+27 from by linarith)
    linarith

theorem combined (p q a b f s t : F)
    (p1 : 3*f*a < 11*p) (p2 : 206*f*b ≤ 981*q)
    (pn : 0 ≤ p) (qn : 0 ≤ q) (sn : 0 ≤ s) (tn : 0 ≤ t) :
    5*f*(s*a+t*b) ≤ 24*(s*p+t*q) := by
  have x := mul_le_mul_of_nonneg_left (le_of_lt p1) sn
  have y := mul_le_mul_of_nonneg_left p2 tn
  linarith [mul_nonneg pn sn,mul_nonneg qn tn]

theorem compressed (e A g s X M : F) (cap : 8*e < 5)
    (an : 0 ≤ A) (sn : 0 ≤ s)
    (original : s+g ≤ e-A)
    (change : 5*X ≤ 24*g)
    (total : M ≤ s+X+A) :
    M < 3 := by
  linarith

theorem missingSecond (p q x e : F)
    (cap : 8*e < 5) (xn : 0 ≤ x)
    (pmax : p ≤ 12) (qmin : 2 ≤ q)
    (total : x*(p+q)=6) (test : x*q ≤ e) : False := by
  linarith [mul_le_mul_of_nonneg_left pmax xn,mul_le_mul_of_nonneg_left qmin xn]

theorem fraction (p q x e : F) (cap : 8*e < 5)
    (xn : 0 ≤ x) (qmax : q ≤ 27)
    (total : x*(p+q)=6) (test : x*p ≤ e) : 3 < 16*x := by
  linarith [mul_le_mul_of_nonneg_left qmax xn]

theorem retained (D d p x e t : F) (lo : 20+e ≤ 2*D)
    (en : 0 ≤ e) (cap : 8*e < 5) (tn : 0 ≤ t)
    (xn : 3 < 16*x)
    (keep : D*(2-e+2*x) ≤ 2*d)
    (pmin : (D+d-12)*(1+t)-4 ≤ p) : 427 < 128*p := by
  have dd : 0 < D := by linarith
  have aa := mul_pos dd (sub_pos.mpr xn)
  have k := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 35-8*e from by linarith)
  have m := mul_nonneg (sub_nonneg.mpr (le_of_lt cap)) en
  have j := mul_nonneg (show 0 ≤ D+d-12 from by linarith) tn
  linarith

theorem missingFirst (p x e : F) (cap : 8*e < 5)
    (xn : 3 < 16*x) (pn : 427 < 128*p)
    (test : x*p ≤ e) : False := by
  have v := mul_pos (sub_pos.mpr xn) (show 0 < p from by linarith)
  linarith
#print axioms scale
#print axioms centre
#print axioms confined
#print axioms volume
#print axioms zeroPair
#print axioms exception
#print axioms both
#print axioms tight
#print axioms missingTwo
#print axioms secondWeight
#print axioms skip
#print axioms amplifier
#print axioms combined
#print axioms compressed
#print axioms missingSecond
#print axioms fraction
#print axioms retained
#print axioms missingFirst
end SliceCost.Extend
