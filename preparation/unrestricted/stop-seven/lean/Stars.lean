import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Integer consequences of the two rank projections. Every dimension on
the actual list is counted before grouping non-strict stars with the
active blocks. This section does not take a formal rank of a matrix.
-/
namespace PlateauCost.Stars
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem reclassification (d e f m o r u n N a b g c t : ℕ)
    (blocks : d+e+f+m+o+r+u+n=4)
    (width : N=160+4*(e+m+r+n)+5*u+6*(d+f)+7*o+a+b)
    (grouped : g=d+o+u+n)
    (oriented : a=2*e+r+g+c) (localCount : b=t+r+2*m) :
    N+n=184+d+2*o+c+t := by omega

theorem saturation (N n d o c t s z r m h : ℕ)
    (cap : N ≤ 187) (few : n ≤ 2) (shared : z ≤ s)
    (first : 3+s ≤ t+z) (second : o=0 → 6+s ≤ t+z+d+r+2*m)
    (matching : m>0 → 2 ≤ h) (many : 3 ≤ r → 2 ≤ h)
    (anyStar : 0 < r → 1 ≤ h) (orient : h ≤ c)
    (count : N+n=184+d+2*o+c+t) :
    N=187 ∧ n=2 ∧ z=s ∧ c=h ∧ d+2*o+c+t=5 := by omega

theorem active (s D k : ℕ)
    (general : 2 ≤ D) (one : s ≤ 1 → 3 ≤ D)
    (many : 3 ≤ k → 4 ≤ D+s)
    (size : 2 ≤ k) (both : D+s ≤ 3) : D=3 ∧ s=0 ∧ k=2 := by omega

theorem impossibleThree (d o c m r : ℕ)
    (blocks : d+o+m+r=2) (equal : d+2*o+c=2)
    (privatePositions : 2*r+3*m ≤ 2*c)
    (second : o=0 → 6 ≤ 3+d+r+2*m) : False := by omega

theorem remaining (d o c m r t : ℕ)
    (equal : d+2*o+c+t=5) (many : 4 ≤ t)
    (matching : m>0 → 2 ≤ c) (strict : 3 ≤ r → 2 ≤ c)
    (anyStar : 0 < r → 1 ≤ c)
    (second : o=0 → 6 ≤ t+d+r+2*m) :
    d=0 ∧ o=0 ∧ c=1 ∧ m=0 ∧ r=2 ∧ t=4 := by omega

theorem ext (d e f m o r u n a b : ℕ) (blocks : d+e+f+m+o+r+u+n=4)
    (one : n=2) (two : r=2) (oriented : a=2*e+r+(d+o+u+n)+1)
    (charged : b=4+r+2*m) : a=5 ∧ b=6 ∧ e+f+u=0 := by omega

theorem sharedRank (s D k : ℕ)
    (rank : 2 ≤ D) (evaluation : 2 ≤ s)
    (quotient : D+s ≤ 4) (activeRows : k+D+s ≤ 5) :
    D=2 ∧ s=2 ∧ k ≤ 1 := by omega

theorem pair (bj bk yj yk xj xk uj uk sj sk : F)
    (left : 3*bj+3*xj+4*sj ≤ 3+3*yj) (right : 3*bk+3*xk+4*sk ≤ 3+3*yk)
    (mass : yj+yk+uj+uk=9) :
    3*(bj+bk+xj+xk+uj+uk)+4*(sj+sk) ≤ 33 := by linarith

theorem soleCentre (i j k : F) (necessary : 6 ≤ i+j+k)
    (first : i ≤ 1) (last : k ≤ 3) : 1 < j := by linarith

#print axioms reclassification
#print axioms saturation
#print axioms active
#print axioms impossibleThree
#print axioms remaining
#print axioms ext
#print axioms sharedRank
#print axioms pair
#print axioms soleCentre
end PlateauCost.Stars
