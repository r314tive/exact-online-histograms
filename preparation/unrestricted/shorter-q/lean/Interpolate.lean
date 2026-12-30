import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SliceCost.Interpolate

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The gate for a normalised mixture is strictly positive even at a vertex. -/
theorem gate (a b r : F) (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b=1)
    (hr : 0 < r) : 0 < a+b*r := by
  rcases eq_or_lt_of_le hb with e|e
  · rw [← e, zero_mul]
    linarith
  · linarith [mul_pos e hr]

omit [IsStrictOrderedRing F] in
theorem share (a b r x y z : F)
    (denom : 0 < a+b*r) (defn : (a+b*r)*z=a*x+b*r*y) :
    z = (a*x+b*r*y)/(a+b*r) := by
  apply (eq_div_iff (ne_of_gt denom)).2
  rw [mul_comm, defn]

/-- Test the chosen minimising input against any other input. -/
theorem common (a b r x y w z m M : F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) (unit : a+b=1)
    (old : (a+b*r)*m=a*x+b*r*y) (alt : (a+b*r)*M=a*w+b*r*z)
    (l : x ≤ w) (h : y ≤ z) : m ≤ M := by
  have cmp : (a+b*r)*m ≤ (a+b*r)*M := by
    rw [old,alt]
    exact add_le_add (mul_le_mul_of_nonneg_left l ha)
      (mul_le_mul_of_nonneg_left h (mul_nonneg hb hr.le))
  exact le_of_mul_le_mul_left cmp (gate a b r ha hb unit hr)

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The defect in any one coordinate. No positivity is needed. -/
theorem defect (a b r x y u v z : F)
    (law : (a+b*r)*z=a*u+b*r*v) :
    (a+b*r)*((a*x+b*y)*z-(a*x*u+b*y*v)) = a*b*(r*x-y)*(v-u) := by
  calc
    _ = (a*x+b*y)*((a+b*r)*z) - (a+b*r)*(a*x*u+b*y*v) := by ring
    _ = _ := by rw [law]; ring

omit [IsStrictOrderedRing F] in
theorem proportional (a b r x y u v z : F)
    (law : (a+b*r)*z=a*u+b*r*v) (den : 0 < a+b*r)
    (ok : r*x=y ∨ v=u) :
    (a*x+b*y)*z=a*x*u+b*y*v := by
  have h := defect a b r x y u v z law
  have nul : a*b*(r*x-y)*(v-u) = 0 := by
    rcases ok with e|e <;> rw [e] <;> ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.trans nul)).resolve_left (ne_of_gt den))

/-- The two columns need only have proportional projected contrast. -/
theorem contrast (a b r x y u v z X Y U V Z : F)
    (den : 0 < a+b*r)
    (l : (a+b*r)*z=a*u+b*r*v) (h : (a+b*r)*Z=a*U+b*r*V)
    (proj : r*(x-X) = y-Y) (opp : v-u = U-V) :
    (a*x+b*y)*z+(a*X+b*Y)*Z=a*x*u+b*y*v+a*X*U+b*Y*V := by
  have left := defect a b r x y u v z l
  have right := defect a b r X Y U V Z h
  have equal : r*x-y=r*X-Y := by linarith
  rw [equal,opp] at left
  have sum : (a+b*r)*((a*x+b*y)*z+(a*X+b*Y)*Z-
      (a*x*u+b*y*v+a*X*U+b*Y*V))=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp sum).resolve_left (ne_of_gt den))

/-- Bernstein coefficients for a rational upper bound on the seminorm. -/
theorem certify (a b r x y U V M N : F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (c0 : M*x ≤ U) (cm : M*r*y+N*x ≤ r*U+V) (c1 : N*y ≤ V) :
    (a*M+b*N)*(a*x+b*r*y) ≤ (a*U+b*V)*(a+b*r) := by
  linarith [mul_le_mul_of_nonneg_left c0 (mul_nonneg ha ha),
     mul_le_mul_of_nonneg_left cm (mul_nonneg ha hb),
     mul_le_mul_of_nonneg_left c1 (mul_nonneg (mul_nonneg hb hb) hr.le)]

theorem quotient (M N U V : F) (mp : 0 < M) (np : 0 < N) (cert : M*V ≤ U*N) :
    V/N ≤ U/M := by
  apply (div_le_div_iff₀ np mp).2
  rwa [mul_comm V]

theorem secant (a b r x y U M N : F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (rr : 0 ≤ r)
    (c0 : M*x ≤ U) (c1 : N*y ≤ U) (scale : x=r*y) :
    (a*M+b*N)*x ≤ U*(a+b*r) := by
  have aux : N*x ≤ U*r := by
    rw [scale]
    have hr : r*y=y*r := mul_comm _ _
    rw [hr, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right c1 rr
  linarith [mul_le_mul_of_nonneg_left c0 ha,mul_le_mul_of_nonneg_left aux hb]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- A non-affine perturbation is pointwise a convex mixture, and each
difference is a convex mixture with another coefficient. -/
theorem perturb (x y : F) :
    x*(1-x)-y*(1-y)=(1-x-y)*(x-y) := by ring

theorem safe (x y : F) (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) :
    0 ≤ 1-x*(1-x) ∧ 0 ≤ x*(1-x) ∧ -1 ≤ 1-x-y ∧ 1-x-y ≤ 1 := by
  have h := mul_nonneg a (sub_nonneg.mpr b)
  refine ⟨?_,h,?_,?_⟩ <;> linarith [mul_nonneg a a]
#print axioms gate
#print axioms share
#print axioms common
#print axioms defect
#print axioms proportional
#print axioms contrast
#print axioms certify
#print axioms quotient
#print axioms secant
#print axioms perturb
#print axioms safe
end SliceCost.Interpolate
