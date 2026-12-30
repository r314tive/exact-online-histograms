import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Consequences of the branch identities near the 188-state threshold.
Parameters e, l, v, t, z denote the excess, half excess in the larger
change, signed normalized weight on each of the two read rows,
the saving on the distinguished supplier and weight on Z.
All masses and inequalities are hypotheses. No affine law is assumed.
-/
namespace SliceCost.Pulse
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem drops (e A h p q x y l : F)
    (ea : 0 ≤ A) (he : A+h ≤ e)
    (one : 0 ≤ p) (two : 0 ≤ q) (ps : p+q ≤ h)
    (xd : 2+A+p+q ≤ x)
    (xh : x ≤ 2+2*e) (yh : y ≤ 2+2*e)
    (lm : x ≤ 2+2*l) (mx : x=2+2*l ∨ y=2+2*l) :
    0 ≤ l ∧ l ≤ e ∧ A+p+q ≤ 2*l ∧ p+q ≤ e ∧ (l=0 → p=q ∧ A=0) := by
  refine ⟨by linarith, ?_, by linarith, by linarith, fun u => ?_⟩
  · rcases mx with a|a <;> linarith
  · constructor <;> linarith

theorem signs (p q h l e v : F) (mass : p+q ≤ 2*l)
    (lp : -2*v ≤ p) (lq : -2*v ≤ q)
    (rp : 2*v ≤ h)
    (heap : h ≤ e) :
    -l ≤ 2*v ∧ 2*v ≤ e := by
  constructor <;> linarith

theorem twoOutputs (t B r x y j k g h w z : F)
    (balance : B=x+y) (budget : r+B ≤ 1) (nx : 0 ≤ j) (ny : 0 ≤ k)
    (left : t ≤ r+x-g-j) (right : t ≤ r+y-h-k)
    (result : 1-w ≤ g) (other : 1-z ≤ h) :
    2*t ≤ w+z-B ∧
    (2*t=w+z-B → r+B=1 ∧ j=0 ∧ k=0 ∧ g=1-w ∧ h=1-z) := by
  constructor
  · linarith
  · intro eq
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem thirdOutput (t B a b c e q : F)
    (left : t ≤ B-a-b) (right : t ≤ B-c-e) (na : 0 ≤ a) (ne : 0 ≤ e)
    (eq : 2*q=b-a+c-e) : t ≤ B-q := by
  linarith

theorem combined (e l A u v t B q x y : F)
    (pos : 0 ≤ A) (nv : 0 ≤ 1+v) (small : A+u ≤ e)
    (dx : x ≤ 2+2*l) (dy : y ≤ 2+2*l)
    (eq : 2*q=4+2*A+2*u-(1+v)*(x+y))
    (two : 2*t ≤ 2*u-B) (three : t ≤ B-q) :
    3*t+2*A ≤ e+2*l+2*v*(1+l) ∧
    (3*t=e+2*l+2*v*(1+l) → A=0 ∧ u=e ∧ 2*t=2*u-B) := by
  have p := mul_le_mul_of_nonneg_left dx nv
  have qy := mul_le_mul_of_nonneg_left dy nv
  constructor
  · linarith
  · intro step
    refine ⟨?_,?_,?_⟩ <;> linarith

theorem onZ (e l v t n z vp : F) (pe : 0 ≤ e) (pl : 0 ≤ l)
    (three : 3*t ≤ e+2*l+2*v*(1+l))
    (upper : 2*(1+l)*n ≤ e+t) (scale : z=1+v-n)
    (part : 2*vp-l ≤ 2*v) :
    3-2*e-2*l+2*vp ≤ 3*z := by
  have nn : 0 < 1+l := by linarith
  have right : 3*n ≤ 2*e+l+v := by
    apply le_of_mul_le_mul_left _ nn
    linarith [mul_nonneg pe pl,sq_nonneg l]
  linarith

theorem atEquality (e u t n z B : F)
    (small : u ≤ e) (budget : 2*n ≤ e+t)
    (cap : 3*t ≤ e) (eq : z=1-n) (sharp : 3*z=3-2*e)
    (two : 2*t ≤ 2*u-B) (three : t ≤ B-u) :
    3*t=e ∧ u=e ∧ 3*B=4*e ∧ 3*n=2*e := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
#print axioms drops
#print axioms signs
#print axioms twoOutputs
#print axioms thirdOutput
#print axioms combined
#print axioms onZ
#print axioms atEquality
end SliceCost.Pulse
