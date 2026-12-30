import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
The row carrying the two moving labels need not be the centre.
The volume bound and the seventh-stop identities are inputs, not formalized here.
No statement assumes a particular piecewise affine construction.
-/
namespace PlateauCost.OtherCentre
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem volumeTest (w n L a V K : F) (k : 5 ≤ K) (v : 0 ≤ V)
    (test : 3*K-3*a+3*V ≤ 6*n*L) (volume : a ≤ 3) (budget : a+2 ≤ w) :
    1 ≤ n*L ∧ 7-w ≤ 2*n*L := by
  constructor <;> linarith

theorem awayPrice (d w n L : F) (mass : w+n ≤ d) (low : 7 ≤ d)
    (pos : 0 ≤ L) (test : 1 ≤ n*L) (test' : 7-w ≤ 2*n*L) :
    1 ≤ (d-5)*L := by
  have cut : n*L ≤ (d-w)*L := by linarith [mul_le_mul_of_nonneg_right mass pos]
  by_cases h : 5 ≤ w
  · linarith [mul_le_mul_of_nonneg_right h pos]
  have lt : 0 < d-w := by linarith
  have comp : 0 ≤ (5-w)*(d-7) := mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ lt
  linarith [mul_le_mul_of_nonneg_right test' (show 0 ≤ d-5 by linarith),
    mul_le_mul_of_nonneg_right cut (show 0 ≤ d-5 by linarith)]

theorem away (d w n L a V K : F) (mass : w+n ≤ d) (low : 7 ≤ d)
    (pos : 0 ≤ L) (k : 5 ≤ K) (v : 0 ≤ V)
    (test : 3*K-3*a+3*V ≤ 6*n*L) (volume : a ≤ 3) (budget : a+2 ≤ w) :
    1 ≤ (d-5)*L := by
  obtain ⟨h,h'⟩ := volumeTest w n L a V K k v test volume budget
  exact awayPrice d w n L mass low pos h h'

theorem switch (d L : F) (early : 11*d ≤ 85) (pos : 0 ≤ L)
    (h : 1 ≤ (d-5)*L) : 17 ≤ 6*d*L := by
  linarith [mul_le_mul_of_nonneg_right early pos]

theorem reverseSwitch (d L : F) (late : 85 ≤ 11*d) (pos : 0 ≤ L)
    (h : 17 ≤ 6*d*L) : 1 ≤ (d-5)*L := by
  linarith [mul_le_mul_of_nonneg_right late pos]

theorem drops (d L e f x y : F) (pos : 0 ≤ L) (a : x ≤ d) (b : y ≤ d)
    (pair : 5 ≤ e+f) (first : e ≤ x*L) (second : f ≤ y*L) :
    5 ≤ 2*d*L := by
  linarith [mul_le_mul_of_nonneg_right a pos,mul_le_mul_of_nonneg_right b pos]

theorem centreLimit (d L e f x y : F) (pos : 0 ≤ L) (a : x ≤ 12) (b : y ≤ d)
    (pair : 5 ≤ e+f) (first : e ≤ x*L) (second : f ≤ y*L) :
    5 ≤ (d+12)*L := by
  linarith [mul_le_mul_of_nonneg_right a pos,mul_le_mul_of_nonneg_right b pos]

theorem switchBack (d L : F) (late : 204 ≤ 13*d) (pos : 0 ≤ L)
    (h : 5 ≤ (d+12)*L) : 17 ≤ 6*d*L := by
  linarith [mul_le_mul_of_nonneg_right late pos]

theorem switchAgain (d L : F) (late : 25 ≤ 3*d) (pos : 0 ≤ L)
    (h : 5 ≤ 2*d*L) : 1 ≤ (d-5)*L := by
  linarith [mul_le_mul_of_nonneg_right late pos]

theorem atJunction (d L : F) (late : 3*d ≤ 25) (pos : 0 ≤ L)
    (h : 1 ≤ (d-5)*L) : 5 ≤ 2*d*L := by
  linarith [mul_le_mul_of_nonneg_right late pos]

#print axioms volumeTest
#print axioms awayPrice
#print axioms away
#print axioms switch
#print axioms reverseSwitch
#print axioms drops
#print axioms centreLimit
#print axioms switchBack
#print axioms switchAgain
#print axioms atJunction
end PlateauCost.OtherCentre
