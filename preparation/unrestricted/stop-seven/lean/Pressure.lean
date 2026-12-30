import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
The displaced centre at width 188 under the product price bound.
Use D = 2/L. The tests below are homogeneous after clearing this denominator.
The paired preparation estimate, the centre and the tests on individual
events are extracted from the model in the paper.
-/
namespace PlateauCost.Pressure
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



/-- First add the two tests pointing at i and the average of the other two. -/
theorem selected (D w tr ti tj tk ir jr kr ii ij ik ji ki : F)
    (a : (2+ti-ji-tr+jr)*D ≤ 2*w)
    (b : (2+ti-ki-tr+kr)*D ≤ 2*w)
    (c : (2+tj-ij-tr+ir)*D ≤ 2*w)
    (e : (2+tk-ik-tr+ir)*D ≤ 2*w)
    (yi : ti = ji+ki+ii) (yr : tr = ir+jr+kr) :
    (12-4*tr+2*ti+2*ii+tj-ij+tk-ik)*D ≤ 12*w := by
  linarith [congrArg (fun z : F => z*D) yi,congrArg (fun z : F => z*D) yr]

theorem rootTest (D w n tr ti tj tk ii ij ik T K : F)
    (positive : 0 ≤ D) (k : 5 ≤ K) (z : 0 ≤ ii)
    (budget : tr+T ≤ 3)
    (test : (12-4*tr+2*ti+2*ii+tj-ij+tk-ik)*D ≤ 12*w)
    (column : (K-ti)*D ≤ 4*n)
    (first : (K-tj+ij)*D ≤ 24+2*n)
    (second : (K-tk+ik)*D ≤ 24+2*n) :
    (5+T)*D ≤ 3*(w+n)+12 := by
  linarith [mul_le_mul_of_nonneg_right k positive, mul_nonneg z positive,
    mul_le_mul_of_nonneg_right budget positive]

theorem rootColumn (D K ti gi gj gk : F)
    (share : ti+gj+gk ≥ K) (positive : 0 ≤ D)
    (j : gj*D ≤ 2*gi) (k : gk*D ≤ 2*gi) : (K-ti)*D ≤ 4*gi := by
  linarith [mul_le_mul_of_nonneg_right share positive]

theorem single (D n K tj ij kj e f x : F)
    (positive : 0 ≤ D) (nonneg : ij+kj ≤ tj)
    (fall : K ≤ e+f) (first : e*D ≤ 2*x) (charge : x ≤ 12)
    (second : (f-kj)*D ≤ 2*n) :
    (K-tj+ij)*D ≤ 24+2*n := by
  linarith [mul_le_mul_of_nonneg_right nonneg positive,mul_le_mul_of_nonneg_right fall positive]

theorem threeCosts (D A K x y z : F)
    (positive : 10 ≤ D) (k : A+3 ≤ K)
    (one : K*D ≤ 2*(x+y)) (two : K*D ≤ 2*(x+z)) (centre : x ≤ 12) :
    D*(A+3)-12 ≤ x+y+z := by
  linarith [mul_le_mul_of_nonneg_right k (show 0 ≤ D by linarith)]

theorem pairStationary (Ti Tj Tk b c e A : F)
    (tb : Ti+Tj+Tk ≤ A) (singleCentre : b ≤ Ti-2)
    (pair : c+e ≤ 11+Tj+Tk) :
    39-2*(Ti+Tj+Tk)-2*(b+c+e) ≥ 21-4*A := by linarith

theorem mass (D A x y z C M : F) (hd : 10 ≤ D) (a : 2 ≤ A)
    (weights : D*(A+3)-12 ≤ x+y+z)
    (fixedBudget : 21-4*A ≤ 2*C) (supply : M+x+y+z+C ≤ 58) :
    2*M+10*D ≤ 127 := by
  linarith [mul_nonneg (show 0 ≤ D-2 by linarith) (show 0 ≤ A-2 by linarith)]

theorem volume (D T K M : F)
    (remaining : 2*M+10*D ≤ 127) (k : 5 ≤ K)
    (demand : 2*K+17-2*T ≤ 2*M) : 5*D-50 ≤ T := by linarith

theorem curve (D T w n : F) (positive : 0 ≤ D) (vol : 5*D-50 ≤ T)
    (price : (5+T)*D ≤ 3*(w+n)+12) :
    5*D*(D-9) ≤ 3*(w+n+4) := by
  linarith [mul_le_mul_of_nonneg_right vol positive]

theorem limit (D M w n : F) (count : 2*M+10*D ≤ 127)
    (test : 5*D*(D-9) ≤ 3*(w+n+4)) (supply : w+n ≤ M) :
    2*D^2-12*D-81 ≤ 0 := by linarith

theorem upper (D s : F) (square : s^2 = 22) (pos : 0 < s)
    (limitProof : 2*D^2-12*D-81 ≤ 0) : 2*D ≤ 6+3*s := by
  by_contra hn
  nlinarith [mul_pos (show 0 < 2*D-6-3*s by linarith) (show 0 < 2*D-6+3*s by linarith)]

theorem combined (D T w n K A x y z C M : F)
    (hd : 10 ≤ D) (a : 2 ≤ A) (k : A+3 ≤ K)
    (one : K*D ≤ 2*(x+y)) (two : K*D ≤ 2*(x+z)) (centre : x ≤ 12)
    (fixedBudget : 21-4*A ≤ 2*C) (total : M+x+y+z+C ≤ 58)
    (demand : 2*K+17-2*T ≤ 2*M) (mn : w+n ≤ M)
    (price : (5+T)*D ≤ 3*(w+n)+12) :
    5*D*(D-9) ≤ 3*(w+n+4) ∧ 2*D^2-12*D-81 ≤ 0 := by
  have W := threeCosts D A K x y z hd k one two centre
  have N := mass D A x y z C M hd a W fixedBudget total
  have V := volume D T K M N (by linarith) demand
  have E := curve D T w n (by linarith) V price
  exact ⟨E, limit D M w n N E mn⟩

#print axioms selected
#print axioms rootTest
#print axioms rootColumn
#print axioms single
#print axioms threeCosts
#print axioms pairStationary
#print axioms mass
#print axioms volume
#print axioms curve
#print axioms limit
#print axioms upper
#print axioms combined
end PlateauCost.Pressure
