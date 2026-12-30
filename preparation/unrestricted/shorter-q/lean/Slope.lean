import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Necessary observations in the width-188 and width-189 cases.
Inputs about missing centres, forbidden supports or the rank budget
are explicit. Units of z are d times the Lipschitz constant.
-/
namespace SliceCost.Slope
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem threeEvents (z A D e V : F) (a : 0 ≤ A) (b : 0 ≤ D) (v : 0 ≤ V)
    (room : -2 ≤ e) (strict : A < 2 → 0 ≤ e)
    (sum : 8+3*(3+A+D)+4*e+4*V ≤ 6*z) :
    5 ≤ 2*z ∧ (A < 2 → 17 ≤ 6*z) := by
  constructor
  · rcases lt_or_ge A 2 with s|s
    · linarith [strict s]
    · linarith
  · intro l
    linarith [strict l]

theorem outside (z p q r b t x y v : F) (px : p ≤ 3) (qx : q ≤ 3)
    (rx : r ≤ 3) (cq : 0 ≤ t) (balance : p+q+r = 6+b+t)
    (pair : 6-b ≤ x+y) (left : x ≤ z) (right : y ≤ z)
    (minima : v+p+q+r ≤ 9) (cut : 4*z < 9) :
    1 < p ∧ 1 < q ∧ 1 < r ∧ 2*v < 3 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem single (z x y b t : F) (limit : b ≤ 3) (nn : 0 ≤ t)
    (pair : x+y=6-b+t) (bounded : y ≤ z) (fixed : x ≤ 1) :
    2 ≤ z ∧ 3-z ≤ x ∧ (z=2 → b=3 ∧ t=0 ∧ x=1 ∧ y=2) := by
  refine ⟨by linarith, by linarith, fun h => ?_⟩
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem skipDrop (z x y u v s e g : F) (left : 3-z ≤ x) (right : 3-z ≤ y)
    (mass : x+u ≤ 1) (mass' : y+v ≤ 1)
    (one : 2-u+s ≤ e) (two : 2-v-s ≤ g) (high : e ≤ z) (high' : g ≤ z) :
    8-2*z ≤ e+g ∧ (z=2 → s=0 ∧ e=2 ∧ g=2) := by
  refine ⟨by linarith,fun hz => ?_⟩
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem bound (d w L : F) (nonneg : 0 ≤ L) (mass : w ≤ 12)
    (rank : 4*d*L < 9 → 2 ≤ d*L ∧ 4-d*L ≤ w*L) :
    2 ≤ d*L ∧ (9 ≤ 4*d*L ∨ 4 ≤ (d+12)*L) := by
  rcases lt_or_ge (4*d*L) 9 with low|high
  · obtain ⟨a,b⟩ := rank low
    exact ⟨a,Or.inr (by linarith [mul_le_mul_of_nonneg_right mass nonneg])⟩
  · exact ⟨by linarith, Or.inl high⟩

theorem saturation (d w L : F) (pos : 0 < L) (cap : w ≤ d)
    (unit : d*L=2) (test : 4-d*L ≤ w*L) : w=d := by
  by_contra h
  have hw : w < d := lt_of_le_of_ne cap h
  linarith [mul_lt_mul_of_pos_right hw pos]

/-- On the edge opposite j and l, x_ik must be one. -/
theorem corner (x y : F) (degree : x-y=1) (support : x ≤ 1) (no : 0 ≤ y) :
    x=1 ∧ y=0 := by
  constructor <;> linarith

theorem rigid (w a b c r p q t u : F) (norm : p+q+t+u=1)
    (j : 1+5*p ≤ 3*a) (l : 1+5*q ≤ 3*b)
    (segment : 3*w-7+5*(t+u) ≤ 3*c)
    (other : 0 ≤ r) (prob : a+b+c+r=w) :
    3*a=1+5*p ∧ 3*b=1+5*q ∧ 3*c=3*w-7+5*(t+u) ∧ r=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem skip (w s Z p X U : F) (norm : s+Z=w-2) (degree : X=1+2*p)
    (sum : U=3*s+Z+2*X) (joint : 3*U=9*w-21+5*(1+2*p)) :
    3*s=3*w-8-p ∧ 3*Z=2+p := by
  constructor <;> linarith

theorem centre (w n d L K V t : F) (two : 3*w=35) (flat : 7*L=1)
    (cap : w+n ≤ d) (cost : 3 ≤ K) (obs : 3*K-3*t+3*V ≤ 6*n*L)
    (tn : 3*t=2) (nonneg : 0 ≤ V) :
    49 ≤ 6*n ∧ 119 ≤ 6*d := by
  have eq : n*(7*L) = n*1 := by rw [flat]
  constructor <;> linarith

theorem centreCap (d B : F) (link : B*(150-4*d)=3)
    (pos : 0 ≤ B) (large : 119 ≤ 6*d) : 9 ≤ 212*B := by
  linarith [mul_le_mul_of_nonneg_left large pos]

theorem jump (x n t L : F) (start : 6*x*L=11-3*t)
    (plus : 2*n*L=4+t) (stop : 4-(1-t) ≤ 2*x*L) :
    3*t ≤ 1 ∧ 6*(x+n)*L=23 := by
  constructor <;> linarith

theorem weight (w n t L : F) (low : 0 ≤ t) (high : 3*t ≤ 1)
    (plus : 2*n*L=4+t) (times : 9*L=2) (sum : 6*(w+n)*L=23) :
    9 ≤ n ∧ 4*n ≤ 39 ∧ 4*(w+n)=69 := by
  have h : n*(9*L) = n*2 := by rw [times]
  have k : w*(9*L) = w*2 := by rw [times]
  refine ⟨?_,?_,?_⟩ <;> linarith

#print axioms threeEvents
#print axioms outside
#print axioms single
#print axioms skipDrop
#print axioms bound
#print axioms saturation
#print axioms corner
#print axioms rigid
#print axioms skip
#print axioms centre
#print axioms centreCap
#print axioms jump
#print axioms weight
end SliceCost.Slope
