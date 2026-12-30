import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Confinement with a centre outside the moving row. The additional test on
the actual output event V_{rk}+r at the last input r is the hypothesis
event. No local star count is needed in this file. We retain all three
slacks and bound their sum quantitatively near equality.
-/
namespace PlateauCost.Nineteen
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem event (D K e f v g c n w : F)
    (column : e+f=K) (event : v+g=f)
    (centre : e*D ≤ 2*c) (lambda : g*D ≤ 2*n)
    (label : v*D ≤ 2*w) : K*D ≤ 2*(c+w+n) := by
  linarith [congrArg (fun z : F => z*D) column,congrArg (fun z : F => z*D) event]

theorem singleRow (x b T U V W : F)
    (identity : 8*(x-T)+2*(U+V+W) = 47)
    (contribution : b+T ≤ x) (u : 0 ≤ U) (v : 0 ≤ V) (w : 0 ≤ W)
    : 8*b ≤ 47 := by linarith

theorem stationary (C a T b f g : F) (bound : T ≤ 2+a)
    (centre : b ≤ -2) (left : 8*f ≤ 47) (right : 8*g ≤ 47)
    (law : 39-4*T-2*b-2*f-2*g ≤ 2*C) :
    0 ≤ 4*C-23+8*a ∧
    47-4*(f+g)+4*(-2-b)+8*(2+a-T) ≤ 4*C-23+8*a := by
  constructor <;> linarith

def rest (K D c x : F) : F := 2*(c+x)-K*D

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem identity (D a K c M m y z C : F) :
    5*(61-6*D) =
    (6*D-8)*a+6*D*(K-5-a)+8*(12-c)+(4*C-23+8*a)+
    4*(M-m)+4*(58-(M+c+y+z+C))+
    2*(rest K D c m+rest K D c y+rest K D c z) := by
  unfold rest
  ring

theorem certificate (D a K c M m y z C : F)
    (hd : 10 ≤ D) (ha : 0 ≤ a) (hk : 5+a ≤ K)
    (sum : M+c+y+z+C ≤ 58) :
    52*a+60*(K-5-a)+8*(12-c)+(4*C-23+8*a)+4*(M-m)+
    2*(rest K D c m+rest K D c y+rest K D c z) ≤ 5*(61-6*D) := by
  have eq := identity D a K c M m y z C
  linarith [mul_nonneg (show 0 ≤ D-10 by linarith) ha,
    mul_nonneg (show 0 ≤ D-10 by linarith) (show 0 ≤ K-5-a by linarith)]

theorem widthBound (D a K c M m y z C : F)
    (hd : 10 ≤ D) (ha : 0 ≤ a) (hk : 5+a ≤ K) (hc : c ≤ 12)
    (hC : 23-8*a ≤ 4*C) (hm : m ≤ M) (sum : M+c+y+z+C ≤ 58)
    (em : K*D ≤ 2*(c+m)) (ey : K*D ≤ 2*(c+y)) (ez : K*D ≤ 2*(c+z)) :
    6*D ≤ 61 := by
  have cert := certificate D a K c M m y z C hd ha hk sum
  unfold rest at cert
  linarith

theorem rigidity (D a K c M m y z C : F)
    (hd : 6*D = 61) (ha : 0 ≤ a) (hk : 5+a ≤ K) (hc : c ≤ 12)
    (hC : 23-8*a ≤ 4*C) (hm : m ≤ M) (sum : M+c+y+z+C ≤ 58)
    (em : K*D ≤ 2*(c+m)) (ey : K*D ≤ 2*(c+y)) (ez : K*D ≤ 2*(c+z)) :
    a = 0 ∧ K = 5 ∧ c = 12 ∧ 4*C = 23 ∧ m = M ∧
    12*m = 161 ∧ y = m ∧ z = m := by
  have cert := certificate D a K c M m y z C (by linarith) ha hk sum
  unfold rest at cert
  have eq : K = 5 := by linarith
  have fix : K*D = 5*D := congrArg (fun t : F => t*D) eq
  refine ⟨?_,eq,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem saturated (a T C b f g : F) (flat : a = 0) (full : 4*C=23)
    (bound : T ≤ 2+a) (centre : b ≤ -2) (left : 8*f ≤ 47) (right : 8*g ≤ 47)
    (law : 39-4*T-2*b-2*f-2*g ≤ 2*C) :
    8*f=47 ∧ 8*g=47 ∧ b = -2 ∧ T = 2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem requiresWidth (f g : F) (first : 8*f=47) (second : 8*g=47)
    (joint : f+g ≤ 11) : False := by linarith

theorem plateau (D d L : F) (bound : 6*D ≤ 61) (cost : D*L = 2)
    (pos : 0 ≤ L) (joint : 5*D ≤ 2*d+24) :
    12 ≤ 61*L ∧ 5 ≤ (d+12)*L := by
  constructor <;> linarith [mul_le_mul_of_nonneg_right bound pos,
    mul_le_mul_of_nonneg_right joint pos]

theorem endpoints (D d e a b : F) (value : 6*D = 61)
    (start : 5*D=2*d+24) (tail : 17*D=12*e)
    (cap : a*(150-4*d)=3) (take : b*(150-4*e)=3) :
    12*d = 161 ∧ 72*e = 1037 ∧ 289*a = 9 ∧ 1663*b = 54 := by
  have A : 12*d = 161 := by linarith
  have B : 72*e = 1037 := by linarith
  refine ⟨A,B,?_,?_⟩
  · linarith [congrArg (fun t : F => a*t) A]
  · linarith [congrArg (fun t : F => b*t) B]

#print axioms event
#print axioms singleRow
#print axioms stationary
#print axioms identity
#print axioms certificate
#print axioms widthBound
#print axioms rigidity
#print axioms saturated
#print axioms requiresWidth
#print axioms plateau
#print axioms endpoints
end PlateauCost.Nineteen
