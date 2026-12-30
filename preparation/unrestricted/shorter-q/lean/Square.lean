import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Consequences of saturation. These are inequalities with explicit hypotheses.
The rank count on the exceptional local block is a separate question.
-/
namespace SliceCost.Square
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem stationary (D x C B rest : F) (hp : 0 < C)
    (hb : 0 ≤ B) (hr : 0 ≤ rest) (eq : D-x=D-x+C*B+rest) :
    B=0 ∧ rest=0 := by
  have z : B=0 := by
    by_contra ng
    exact (not_le_of_gt (mul_pos hp (lt_of_le_of_ne hb (Ne.symm ng)))) (by linarith)
  rw [z,mul_zero] at eq
  exact ⟨z,by linarith⟩

theorem skip (x dr s : F) (hd : 8 < dr)
    (hx : x=12-dr) (hs : x+s=9) : s=dr-3 ∧ 5 < s := by
  constructor <;> linarith

theorem omitMover (D x u v : F) (hD : 10 ≤ D)
    (hx : x < 3) (hu : u+v=D-x-2) : 5 < u+v := by
  linarith

theorem budget (dr d j k r sj sk : F)
    (hs : r+sj+sk+6 ≤ 18) (hr : dr-3 ≤ r)
    (hj : d-5-j ≤ sj) (hk : d-5-k ≤ sk) :
    dr+2*d ≤ 25+j+k := by
  linarith

theorem privateWeight (b t a c v : F)
    (hb : b ≤ t) (ha : 0 ≤ a) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (eq : 8*t+2*(a+c+v)=47) : 8*b ≤ 47 := by
  linarith

theorem conserved (x y n z s p q : F) (hx : 0 < x)
    (hy : 0 ≤ y) (hn : n+z=1)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hnz : x*n + (x+y)*p + x*z + (x+y)*q ≤ s)
    (hs : s=x) : p=0 ∧ q=0 := by
  have pos : 0 < x+y := by linarith
  have ez : x*(n+z)=x*1 := congrArg (x * ·) hn
  have eq : p+q=0 := by
    have low : 0 ≤ p+q := by linarith
    by_contra ng
    have high := mul_pos pos (lt_of_le_of_ne low (Ne.symm ng))
    linarith
  constructor <;> linarith

theorem transport (D b x y p dr n w : F)
    (hd : D ≤ b) (hp : 0 ≤ p) (hn : p=2-n-w)
    (hs : p*(x+y) ≤ 21-dr) (hc : p*(D+b-x-y) ≤ 24) :
    4*D-(45-dr) ≤ 2*D*(n+w) := by
  have eq : D*p=D*(2-n-w) := congrArg (D * ·) hn
  have k := mul_nonneg hp (sub_nonneg.mpr hd)
  linarith

theorem energy (D x n w dr d dt B E : F)
    (lower : 2*dr+2*dt+2*d-12-B+2*x*n+2*D*w ≤ E)
    (upper : E=40-2*(D-x)*n)
    (transported : 4*D-(45-dr) ≤ 2*D*(n+w))
    (root : 3*dr=4*D-d) :
    8*D+2*dt+d-97 ≤ B := by
  linarith

theorem threshold (D d dt t j k : F)
    (hD : 41 ≤ 4*D) (hd : 127 ≤ 10*d) (ht : 2*D+d ≤ 3*dt)
    (lower : 8*D+2*dt+d-97 ≤ 2*t+j+k)
    (hj : 8*j ≤ 47) (hk : 8*k ≤ 47) : 4 < t := by
  linarith

theorem ceiling (D d dr t j k : F)
    (h : dr+2*d ≤ 25+j+k) (hr : 3*dr=4*D-d)
    (hj : 8*j ≤ 47) (hk : 8*k ≤ 47) (ht : 4 < t)
    (one : t ≤ 4 ∨ j ≤ 4 ∨ k ≤ 4) :
    8*(4*D+5*d) ≤ 837 := by
  rcases one with a | b | c <;> linarith

theorem contact (D d dr t j k : F)
    (h : dr+2*d ≤ 25+j+k) (hr : 3*dr=4*D-d)
    (hj : 8*j ≤ 47) (hk : 8*k ≤ 47) (ht : 4 < t)
    (one : t ≤ 4 ∨ j ≤ 4 ∨ k ≤ 4) (hit : 8*(4*D+5*d)=837) :
    dr+2*d=25+j+k ∧ ((j=4 ∧ 8*k=47) ∨ (k=4 ∧ 8*j=47)) := by
  rcases one with a | b | c
  · exfalso
    linarith
  · exact ⟨by linarith, Or.inl ⟨by linarith,by linarith⟩⟩
  · exact ⟨by linarith, Or.inr ⟨by linarith,by linarith⟩⟩

theorem exceptional (a r j k t : ℕ)
    (ha : 3 ≤ a) (hr : 6 ≤ r) (hj : 4 ≤ j) (hk : 4 ≤ k) (ht : 4 ≤ t)
    (cap : a+r+j+k+t ≤ 21) :
    a=3 ∧ r=6 ∧ j=4 ∧ k=4 ∧ t=4 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

#print axioms stationary
#print axioms skip
#print axioms omitMover
#print axioms budget
#print axioms privateWeight
#print axioms conserved
#print axioms transport
#print axioms energy
#print axioms threshold
#print axioms ceiling
#print axioms contact
#print axioms exceptional
end SliceCost.Square
