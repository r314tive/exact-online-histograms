import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Outer branch of the width-188 tradeoff. The identities of its last
particular table do not assert that every optimum has that table.
An upper bound on 8*(4*D+5*d) is used only as a hypothesis.
-/
namespace SliceCost.Outer
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


def curve (D d : F) : F := 7*D^2-(d+64)*D+4*d
def residual (D : F) : F := 104*D^2-1175*D+1116

theorem lowerWeight (D d t a b u : F) (sum : a+b=2+4*u)
    (param : 2*d=D*(2+3*u)) (first : D*(1+a-u) ≤ 2*t)
    (second : D*(1+b-u) ≤ 2*t) :
    4*(2*D+d)+3*D*|a-b| ≤ 12*t := by
  have x := congrArg (fun w : F => D*w) sum
  dsimp only at x
  rcases le_total b a with ge | le
  · rw [abs_of_nonneg (sub_nonneg.mpr ge)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    linarith

theorem rigidity (D d t a b : F) (pos : 0 < D)
    (weight : 4*(2*D+d)+3*D*|a-b| ≤ 12*t)
    (full : 3*t=2*D+d) : a=b := by
  have v : D*|a-b| ≤ 0 := by linarith
  have n : D*|a-b|=0 := le_antisymm v (mul_nonneg (le_of_lt pos) (abs_nonneg _))
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp n).resolve_left (ne_of_gt pos)))

theorem excess (D d e : F) (p : 0 < D) (param : 2*d=D*(2+e))
    (ok : curve D d=0) : (D-4)*(12-e)=72 := by
  have k := congrArg (fun w : F => (D-4)*w) param
  dsimp only at k
  unfold curve at ok
  apply mul_right_cancel₀ (ne_of_gt p)
  linarith

theorem increasing (x y d f : F) (hx : 4 < x) (hy : 4 < y)
    (first : curve x d=0) (second : curve y f=0) :
    (y-x)*(7*(x-4)*(y-4)+144)=(f-d)*(x-4)*(y-4) ∧ (x < y ↔ d < f) := by
  have a := congrArg (fun w : F => w*(y-4)) first
  have b := congrArg (fun w : F => w*(x-4)) second
  dsimp only at a b
  unfold curve at a b
  have eq : (y-x)*(7*(x-4)*(y-4)+144)=(f-d)*(x-4)*(y-4) := by
    linarith only [a,b]
  have px := sub_pos.mpr hx
  have py := sub_pos.mpr hy
  have coef : 0 < 7*(x-4)*(y-4)+144 := by linarith [mul_pos px py]
  refine ⟨eq,?_⟩
  constructor
  · intro l
    by_contra ng
    have r := mul_pos (sub_pos.mpr l) coef
    have s := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt ng)) (le_of_lt px))
      (le_of_lt py)
    linarith
  · intro l
    by_contra ng
    have r := mul_pos (mul_pos (sub_pos.mpr l) px) py
    have s := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt ng)) (le_of_lt coef)
    linarith

theorem half (D e : F) (pos : 4 < D) (eq : (D-4)*(12-e)=72) :
    2*e ≤ 1 ↔ 23*D ≤ 236 := by
  constructor
  · intro a
    have h := mul_nonneg (sub_nonneg.mpr (le_of_lt pos)) (sub_nonneg.mpr a)
    linarith
  · intro a
    apply le_of_mul_le_mul_left _ (sub_pos.mpr pos)
    linarith

theorem fiveEighths (D e : F) (pos : 4 < D) (eq : (D-4)*(12-e)=72) :
    8*e ≤ 5 ↔ 91*D ≤ 940 := by
  constructor
  · intro a
    have h := mul_nonneg (sub_nonneg.mpr (le_of_lt pos)) (sub_nonneg.mpr a)
    linarith
  · intro a
    apply le_of_mul_le_mul_left _ (sub_pos.mpr pos)
    linarith

theorem rightEnd (D d : F) (ok : curve D d=0) :
    (D-4)*(8*(4*D+5*d)-837)=3*residual D := by
  unfold curve at ok
  unfold residual
  linarith

theorem discriminant (D : F) (contact : residual D=0) :
    (208*D-1175)^2=916369 := by
  unfold residual at contact
  linarith

theorem parameter (D d w : F) (pos : 4 < D) (ok : curve D d=0)
    (contact : residual D=0) (root : 208*D=1175+w) :
    520*d=8531-2*w := by
  have q := rightEnd D d ok
  rw [contact,mul_zero] at q
  have s := (mul_eq_zero.mp q).resolve_left (ne_of_gt (sub_pos.mpr pos))
  linarith

theorem closed (D d E f : F)
    (pos : 10 ≤ D) (endpos : 10 ≤ E)
    (ok : curve D d=0) (last : curve E f=0) (contact : residual E=0) :
    (8*(4*D+5*d) ≤ 837 ↔ D ≤ E) ∧ (8*(4*D+5*d) ≤ 837 ↔ d ≤ f) := by
  have q := rightEnd E f last
  rw [contact,mul_zero] at q
  have s := (mul_eq_zero.mp q).resolve_left (show E-4 ≠ 0 from by linarith)
  have rel := (increasing E D f d (by linarith) (by linarith) last ok).2
  have agree : D ≤ E ↔ d ≤ f := by
    constructor
    · intro h
      by_contra ng
      exact (not_lt.mpr h) (rel.mpr (lt_of_not_ge ng))
    · intro h
      by_contra ng
      exact (not_lt.mpr h) (rel.mp (lt_of_not_ge ng))
  have side : 8*(4*D+5*d) ≤ 837 ↔ D ≤ E := by
    constructor
    · intro h
      by_contra ng
      have k := rel.mp (lt_of_not_ge ng)
      linarith
    · intro h
      linarith [agree.mp h]
  exact ⟨side,side.trans agree⟩

theorem lastBelowHalf (D : F)
    (contact : residual D=0) : 23*D < 236 := by
  unfold residual at contact
  by_contra neg
  have v := mul_nonneg (sub_nonneg.mpr (le_of_not_gt neg))
    (show 0 ≤ 2392*D-2481 from by linarith)
  linarith

theorem lastAbove (D : F) (lo : 10 ≤ D)
    (contact : residual D=0) : 41 < 4*D := by
  unfold residual at contact
  by_contra neg
  have v := mul_nonneg (sub_nonneg.mpr (le_of_not_gt neg))
    (show 0 ≤ 104*D-109 from by linarith)
  linarith

theorem firstLoss (D d t : F)
    (bound : 28*D+5*d ≤ 348) (weight : 3*t=2*D+d) :
    0 ≤ 116-8*D-3*d+2*(d-t) := by
  linarith

theorem weakCounterexample (D d t : F) (contact : 8*(4*D+5*d)=837)
    (lo : 41 < 4*D) (weight : 3*t=2*D+d) :
    116-8*D-3*d+2*(d-t)<0 := by
  linarith
#print axioms lowerWeight
#print axioms rigidity
#print axioms excess
#print axioms increasing
#print axioms half
#print axioms fiveEighths
#print axioms rightEnd
#print axioms discriminant
#print axioms parameter
#print axioms closed
#print axioms lastBelowHalf
#print axioms lastAbove
#print axioms firstLoss
#print axioms weakCounterexample
end SliceCost.Outer
