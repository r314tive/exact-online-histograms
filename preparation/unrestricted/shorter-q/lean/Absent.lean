import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Supplementary consequences on a non-root component.
Each budget C_i includes the whole constant term A_i and all three minima.
The hypotheses about physical columns are stated as scalar equations.
-/
namespace SliceCost.Absent
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem combined (x b C : F) (drop : 6-b ≤ 2*x)
    (budget : C ≤ 3-b) (endpt : 2*x < 5) : C < 2 := by
  linarith

theorem skip (Z N S T q m : F) (pair : Z+N=9)
    (own : S ≤ N) (other : T+S=9+q) (pos : 0 ≤ q)
    (narrow : T ≤ 3*m) : Z ≤ 3*m := by
  linarith

theorem capacity (Zu Wu Pu q A z w v W : F) (rowZ : 2*(Zu+z+v)=45)
    (rowW : 2*(Wu+w+W)=15) (same : Zu=q+Wu-Pu)
    (nonneg : 0 ≤ Pu) (budget : q ≤ A) : 15-A-z+w+W ≤ v := by
  linarith

theorem inactive (Z W m u N P : F) (balance : 2*Z=12+u+W-N-P)
    (mass : u-m ≤ N) (positive : 0 ≤ P) : 2*Z ≤ 12+m+W := by
  linarith

theorem twice (z q s m n a C Z W x y : F)
    (volume : 15-a-z+q+s ≤ Z+x+y)
    (off : 3*x=z) (other : 3*y=z)
    (left : z ≤ 3*m) (right : z ≤ 3*n)
    (cap : Z+W ≤ 7) (wn : 0 ≤ W) (qn : 0 ≤ q) (sn : 0 ≤ s)
    (budget : a+m+n ≤ C) (an : 0 ≤ a) : 16 ≤ 5*C := by
  linarith

theorem cross (z q s m n a C Z x y w : F)
    (volume : 15-a-z+q+s ≤ Z+x+y) (off : 3*x=z)
    (left : z ≤ 3*m) (bound : 2*y ≤ 12+n+w)
    (qn : 0 ≤ q) (wn : 0 ≤ w) (sum : w ≤ s)
    (budget : a+m+n ≤ C) (an : 0 ≤ a) (nn : 0 ≤ n) :
    9-4*C ≤ Z := by
  linarith

theorem twoMissing (C E Z W : F) (first : 9-4*C ≤ Z)
    (second : 9-4*E ≤ W) (edge : Z+W ≤ 7) : 11 ≤ 4*(C+E) := by
  linarith

theorem noMissing (C Z W : F) (small : 2*C < 1)
    (bound : 9-4*C ≤ Z) (edge : Z+W ≤ 7) (wn : 0 ≤ W) : False := by
  linarith

theorem full (M M1 M2 a b c : F)
    (small : M < 2) (row : 18-(1+M) ≤ 9*(a+b+c))
    (cap : c ≤ 1) (total : M1+M2 ≤ M)
    (u : 3*a ≤ M1) (v : 3*b ≤ M2) : False := by
  linarith

theorem separated (M p q g h : F)
    (small : M < 2) (row : 18-(1+M) ≤ 9*(g+h))
    (cap : g ≤ 1) (cap2 : h ≤ 1) (u : p ≤ M) (v : q ≤ M) :
    p < 3*g ∧ q < 3*h := by
  constructor <;> linarith

theorem fewer (M g h : F)
    (small : M < 2) (row : 15-(1+M) ≤ 9*(g+h))
    (cap : g ≤ 1) (cap2 : h ≤ 1) :
    1 < 3*g ∧ 1 < 3*h := by
  constructor <;> linarith

#print axioms combined
#print axioms skip
#print axioms capacity
#print axioms inactive
#print axioms twice
#print axioms cross
#print axioms twoMissing
#print axioms noMissing
#print axioms full
#print axioms separated
#print axioms fewer
end SliceCost.Absent
