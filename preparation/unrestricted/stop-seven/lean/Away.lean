import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Exclude an additional centre, and exclude confinement with an away centre.
The argument does not fix a position or use a rank bound.
-/
namespace PlateauCost.Away
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem paid (L d b T s v pu : F)
    (charged : s+v+pu ≤ L)
    (identity : d = s+v+b+2)
    (room : 13 ≤ 2*(pu+T)) :
    2*d+13-2*T-2*b ≤ 2*(L+2) := by
  linarith

theorem drops (D a x y z : F)
    (Dmin : 103 ≤ 10*D) (ha : 0 ≤ a)
    (left : D*(5+a) ≤ 2*(x+y))
    (right : D*(5+a) ≤ 2*(x+z))
    (cost : x ≤ 12) : 395+103*a ≤ 10*(x+y+z) := by
  linarith [mul_le_mul_of_nonneg_right Dmin ha]

theorem outside (a x y z T U V b c e X Y Z : F)
    (sum : T+U+V ≤ 2+a)
    (centre : b ≤ T-2)
    (first : 8*(c-U) ≤ 47)
    (second : 8*(e-V) ≤ 47)
    (base : 395+103*a ≤ 10*(x+y+z))
    (p : 2*x+13-2*T-2*b ≤ 2*(X+2))
    (q : 2*y+13-2*U-2*c ≤ 2*(Y+2))
    (w : 2*z+13-2*V-2*e ≤ 2*(Z+2)) :
    905+166*a ≤ 20*(X+Y+Z+6) := by
  linarith

theorem remaining (a X Y Z R : F)
    (ha : 0 ≤ a) (total : X+Y+Z+R = 50)
    (outsideCost : 905+166*a ≤ 20*(X+Y+Z+6)) :
    4*(R+2) ≤ 51 := by
  linarith

theorem rootCost (D w T b Z R : F)
    (Dmin : 103 ≤ 10*D) (tlo : 0 ≤ T) (thi : T ≤ 3)
    (mass : Z+T ≤ 3) (charge : b ≤ T-2)
    (repeatDrop : D*(6-Z) ≤ 6*w)
    (paidSum : 2*w+13-2*T-2*b ≤ 2*(R+2)) :
    64 ≤ 5*(R+2) := by
  have hp : 0 ≤ D := by linarith
  linarith [mul_le_mul_of_nonneg_left mass hp, mul_le_mul_of_nonneg_right Dmin tlo]

theorem jointCentre (R : F)
    (small : 4*(R+2) ≤ 51) (large : 64 ≤ 5*(R+2)) : False := by
  linarith

theorem onlyOne (R T t K B L W : F)
    (old : T+t ≤ 3) (excess : 5 ≤ K)
    (combined : 12+3*K-4*t ≤ W)
    (rate : W < 18)
    (columnDrop : K ≤ B)
    (read : 13 ≤ 2*(L+T))
    (visible : B+L ≤ R) :
    51 < 4*(R+2) := by
  linarith

theorem onlyOneClosed (R T t K B L W : F)
    (old : T+t ≤ 3) (excess : 5 ≤ K)
    (combined : 12+3*K-4*t ≤ W)
    (rate : W ≤ 17)
    (columnDrop : K ≤ B)
    (read : 13 ≤ 2*(L+T))
    (visible : B+L ≤ R) :
    13 ≤ R+2 := by
  linarith

#print axioms paid
#print axioms drops
#print axioms outside
#print axioms remaining
#print axioms rootCost
#print axioms jointCentre
#print axioms onlyOne
#print axioms onlyOneClosed
end PlateauCost.Away
