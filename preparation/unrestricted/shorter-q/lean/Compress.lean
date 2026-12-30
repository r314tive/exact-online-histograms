import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Transfer through the combined column. All quantities are normalized
as in the section on the four-cycle, with e the excess and g the
sum of the original preparations on X. Multipliers are nonnegative.
-/
namespace SliceCost.Compress
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem scale (D d b q : F) (lo : 10 ≤ D) (hi : D ≤ 16)
    (budget : 4*d ≤ 5*D) (rate : 3*D-15 ≤ 2*D*q)
    (weight : 2*b*q ≤ 2*d+15) : b < 27 := by
  have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have dn : 0 < D := by linarith
  have qn : 0 < D*q := by linarith
  apply lt_of_mul_lt_mul_right _ (le_of_lt qn)
  linarith [mul_le_mul_of_nonneg_left weight (le_of_lt dn),
            mul_le_mul_of_nonneg_left budget (le_of_lt dn)]

theorem rate (D e l v n w z : F)
    (lo : 10 < D) (hi : D < 16) (ex : 2*e < 1)
    (ln : 0 ≤ l) (lm : 2*l ≤ 1) (vn : -l ≤ 2*v)
    (mass : (1+l)*n ≤ e) (balance : z=1+v-n)
    (row : 2*D*(1+l)*w ≤ 15) :
    3*D-15 < 2*D*(1+z-w) := by
  have d0 : 0 < D := by linarith
  have c := mul_le_mul_of_nonneg_left vn
    (show 0 ≤ D*(1+l) from mul_nonneg (le_of_lt d0) (by linarith))
  have g : (1+l)*n < 1/2 := by linarith
  have f := mul_lt_mul_of_pos_left g d0
  have p : 0 ≤ (15-D*l)*l :=
    mul_nonneg (by linarith [mul_le_mul_of_nonneg_left lm (le_of_lt d0)]) ln
  subst z
  apply lt_of_mul_lt_mul_left _ (show (0:F) ≤ 1+l by linarith)
  linarith

theorem zbound (l e n v z : F) (ln : 0 ≤ l)
    (lm : 2*l ≤ 1) (ex : 2*e < 1) (vn : -l ≤ 2*v)
    (mass : (1+l)*n ≤ e) (balance : z=1+v-n) :
    5 < 12*z := by
  subst z
  have p := mul_nonneg (show 0 ≤ 1-2*l by linarith) ln
  have t := mul_le_mul_of_nonneg_left vn (show (0:F) ≤ 1+l by linarith)
  apply lt_of_mul_lt_mul_left _ (show (0:F) ≤ 1+l by linarith)
  linarith

theorem secondSkip (p y z w wplus : F) (seven : 7 < p)
    (zn : 5 ≤ 12*z) (cap : 4*w ≤ 3) (wp : w ≤ wplus)
    (np : 0 ≤ wplus) (yn : 0 ≤ y)
    (row : (1+z-w)*y ≤ 17-p*wplus) :
    13*y ≤ 235 := by
  have g := mul_le_mul_of_nonneg_right (le_of_lt seven) np
  have h := mul_le_mul_of_nonneg_right (show (7:F)-5*w ≤ 5*(1+z-w) by linarith) yn
  have pos : 0 < 7-5*w := by linarith
  apply le_of_mul_le_mul_left _ pos
  linarith

theorem first (p q x y f : F)
    (pn : 2 ≤ p) (xn : 0 ≤ x) (xc : x < 6)
    (yn : 0 ≤ y) (qn : 2 ≤ q) (eq : f*(p+x+q+y)=p+q) :
    f*(p+x) < 4*p := by
  have cp : 0 < p+x+q+y := by linarith
  have fc : f ≤ 1 := by
    apply le_of_mul_le_mul_right _ cp
    linarith
  linarith [mul_le_mul_of_nonneg_right fc (show 0 ≤ p+x by linarith)]

theorem second (p q x y f : F)
    (pn : 2 ≤ p) (pc : p ≤ 12) (xn : 0 ≤ x)
    (yn : 0 ≤ y) (qn : 2 ≤ q) (eq : f*(p+x+q+y)=p+q)
    (special : 7 < p → y ≤ 19) :
    2*f*(q+y) ≤ 9*q := by
  have pos : 0 < p+x+q+y := by linarith
  have b : 2*(p-7)*y ≤ 14*(p+q) := by
    rcases le_or_gt p 7 with hp|hp
    · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) yn]
    · linarith [mul_le_mul_of_nonneg_left (special hp) (sub_nonneg.mpr (le_of_lt hp))]
  have qx := mul_nonneg (show 0 ≤ q by linarith) xn
  have w := mul_nonneg (sub_nonneg.mpr qn) (show 0 ≤ p+q+y by linarith)
  have fz := congrArg (fun z : F => z*(q+y)) eq
  dsimp only at fz
  apply le_of_mul_le_mul_right _ pos
  linarith

theorem amplify (p q x y f a b : F)
    (ax : f*(p+x) < 4*p) (byy : 2*f*(q+y) ≤ 9*q)
    (an : 0 ≤ a) (bn : 0 ≤ b) (pn : 0 ≤ p) :
    2*f*(a*(p+x)+b*(q+y)) ≤ 9*(a*p+b*q) := by
  linarith [mul_le_mul_of_nonneg_left (le_of_lt ax) an,
            mul_le_mul_of_nonneg_left byy bn, mul_nonneg an pn]

theorem compressed (e A g s X M : F) (cap : 2*e < 1)
    (an : 0 ≤ A) (sn : 0 ≤ s)
    (original : s+g ≤ e-A)
    (change : 2*X ≤ 9*g)
    (total : M ≤ s+X+A) :
    2*M+7*A ≤ 9*e ∧ 4*M < 9 := by
  constructor <;> linarith

theorem three (M a b c e : F)
    (amp : 4*M < 9)
    (row : 18-M ≤ 9*(a+b+c))
    (cap : a ≤ 1) (third : c=0) (charge : e ≤ M) :
    e < 3*b := by
  linarith

theorem retained (e t P Q j k a b : F)
    (high : 2 ≤ P) (other : 2 ≤ Q)
    (nn : 0 ≤ t) (u : t*P+j ≤ e) (v : t*Q+k ≤ e)
    (event : 2*a ≤ j+k) (sp : 2*e < 1)
    (balance : t*b=6) (both : b ≤ 39) :
    2 ≤ 13*t ∧ 26*a < 5 := by
  have c := mul_le_mul_of_nonneg_left both nn
  have d := mul_le_mul_of_nonneg_left high nn
  have f := mul_le_mul_of_nonneg_left other nn
  constructor <;> linarith

theorem presence (t p q e : F)
    (lo : 3 ≤ p) (hi : q ≤ 27)
    (nn : 0 ≤ t) (small : 2*e < 1)
    (balance : t*(p+q)=6) (miss : t*p ≤ e) : False := by
  linarith [mul_le_mul_of_nonneg_left lo nn, mul_le_mul_of_nonneg_left hi nn]

theorem otherPresence (t p q e : F)
    (lo : 2 ≤ q) (hi : p ≤ 12)
    (nn : 0 ≤ t) (small : 2*e < 1)
    (balance : t*(p+q)=6) (miss : t*q ≤ e) : False := by
  linarith [mul_le_mul_of_nonneg_left lo nn, mul_le_mul_of_nonneg_left hi nn]

theorem skip (D x e t v l : F) (hd : 10 < D)
    (small : 2*e < 1) (tr : t ≤ e)
    (ln : 0 ≤ l) (top : 2*l ≤ 1) (sign : -l ≤ 2*v)
    (threeEvents : 3*t ≤ e+2*l+2*v*(1+l))
    (budget : 2*x*(1+v) ≤ 24-D*(2-t)) :
    3*x < (D+2)*(1+l) := by
  have w := mul_le_mul_of_nonneg_right sign (show 0 ≤ 1+l by linarith)
  have h : 0 ≤ l+v*(1+l) := by
    linarith [mul_nonneg ln (show 0 ≤ 1-l by linarith)]
  have p := mul_pos (sub_pos.mpr hd) (show 0 < 2-t by linarith)
  have u : x < 4*(1+l) := by
    apply lt_of_mul_lt_mul_right _ (show (0:F) ≤ 1+v by linarith)
    linarith
  linarith [mul_pos (sub_pos.mpr hd) (show 0 < 1+l by linarith)]

#print axioms scale
#print axioms rate
#print axioms zbound
#print axioms secondSkip
#print axioms first
#print axioms second
#print axioms amplify
#print axioms compressed
#print axioms three
#print axioms retained
#print axioms presence
#print axioms otherPresence
#print axioms skip
end SliceCost.Compress
