import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
The low price-21 segment, and two general inequalities for the confined case.
The normalized tests apply at four vertices on a full slice with price 14.
-/
namespace PlateauCost.Confined
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem column (K n t w d : F) (cap : w+n ≤ d) (weight : t+2 ≤ w)
    (col : K ≤ n+t) (cost : 3 ≤ K) : 5 ≤ d := by linarith

theorem away (K n t w d : F) (cap : w+n ≤ d) (weight : t+2 ≤ w)
    (col : K ≤ n+t) (cost : 5 ≤ K) : 7 ≤ d := by linarith

theorem first (d w n L t a V K : F) (cap : w+n ≤ d) (pos : 0 ≤ L)
    (col : K ≤ n+a) (marked : t ≤ 1) (k : 3 ≤ K) (v : 0 ≤ V)
    (test : 12-4*t+3*a+V ≤ 6*w*L) :
    17-3*n ≤ 6*(d-n)*L := by
  linarith [mul_le_mul_of_nonneg_right cap pos]

theorem combined (d w n L t a V K : F) (cap : w+n ≤ d) (pos : 0 ≤ L)
    (marked : t ≤ 1) (k : 3 ≤ K) (v : 0 ≤ V)
    (test : 12-4*t+3*a+V ≤ 6*w*L)
    (test' : 3*K-3*a+3*V ≤ 6*n*L) :
    17 ≤ 6*d*L := by
  linarith [mul_le_mul_of_nonneg_right cap pos]

theorem awayCombined (d w n L t a V K : F) (cap : w+n ≤ d) (pos : 0 ≤ L)
    (volume : t ≤ 3) (k : 5 ≤ K) (v : 0 ≤ V)
    (test : 12-4*t+3*a+V ≤ 6*w*L)
    (test' : 3*K-3*a+3*V ≤ 6*n*L) :
    15 ≤ 6*d*L := by
  linarith [mul_le_mul_of_nonneg_right cap pos]

theorem low (d w n L t a V K : F) (cap : w+n ≤ d) (pos : 0 ≤ L)
    (head : K ≤ n+t) (col : K ≤ n+a) (marked : t ≤ 1) (k : 3 ≤ K) (v : 0 ≤ V)
    (test : 12-4*t+3*a+V ≤ 6*w*L)
    (test' : 3*K-3*a+3*V ≤ 6*n*L) (price : 3*d ≤ 17) :
    11 ≤ 6*(d-2)*L := by
  have b := first d w n L t a V K cap pos col marked k v test
  have c := combined d w n L t a V K cap pos marked k v test test'
  have hn : 0 ≤ n-2 := by linarith
  have hl : 0 ≤ 2*L-1 := by linarith [mul_le_mul_of_nonneg_right price pos]
  linarith [mul_nonneg hn hl]

theorem restricted (d w n L t a V K : F) (cap : w+n ≤ d) (pos : 0 ≤ L)
    (volume : t ≤ 3)
    (test : 12-4*t+3*a+V ≤ 6*w*L)
    (test' : 3*K-3*a+3*V ≤ 6*n*L) (improve : 6*d*L < 17) :
    10+4*V+3*(K-5) < 4*t ∧ 3*(K-5)+4*V < 2 := by
  constructor <;> linarith [mul_le_mul_of_nonneg_right cap pos]

theorem massTest (D w n K N : F) (hD : 103 ≤ 10*D) (k : 5 ≤ K)
    (mass : w+n ≤ N+2) (test : 3*K*D ≤ 12*(w+n)) :
    51 < 4*(N+2) := by
  have pos : 0 ≤ D := by linarith
  linarith [mul_le_mul_of_nonneg_right k pos]

#print axioms column
#print axioms away
#print axioms first
#print axioms combined
#print axioms awayCombined
#print axioms low
#print axioms restricted
#print axioms massTest
end PlateauCost.Confined
