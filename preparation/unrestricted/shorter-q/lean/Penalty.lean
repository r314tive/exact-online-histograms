import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Numerical elimination in the joint sensitivity problem.
P is p', p is p_0, q is q', J is M+2E_Z/(3q'), T collects the
nonnegative cost of extra second weights. A = C-C_0-J.
The statements use the scalar consequences of the row and event bounds.
-/
namespace SliceCost.Penalty
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem leftMass (D q t A : F)
    (lo : 47 ≤ 5*D) (q1 : 1 ≤ q) (pos : 0 ≤ t)
    (main : (6*q-1)*D*t ≤ 3*q*A) : 47*t ≤ 3*A := by
  have x := mul_nonneg (sub_nonneg.mpr lo) pos
  have y := mul_nonneg (sub_nonneg.mpr q1) (show 0 ≤ D*t from by linarith)
  have z := mul_nonneg (show 0 ≤ q from by linarith) x
  apply le_of_mul_le_mul_left _ (show 0 < q from by linarith)
  linarith

theorem rightMass (D q t A v : F)
    (lo : 47 ≤ 5*D) (q1 : 1 ≤ q) (pos : 0 ≤ t)
    (small : 8*t ≤ 1) (vp : 0 ≤ v) (half : 2*v ≤ t)
    (main : (6*q-1)*D*t ≤ 3*q*A + D*(1+t)*v) : 3337*t ≤ 240*A := by
  have x := mul_nonneg (sub_nonneg.mpr lo) pos
  have y := mul_nonneg (sub_nonneg.mpr q1) (show 0 ≤ D*t from by linarith)
  have z := mul_nonneg (show 0 ≤ q from by linarith) x
  have w := mul_nonneg (show 0 ≤ D from by linarith)
    (show 0 ≤ 9*t-16*(1+t)*v from by
      have u := mul_nonneg (sub_nonneg.mpr small) vp
      linarith)
  apply le_of_mul_le_mul_left _ (show 0 < q from by linarith)
  linarith

theorem leftNet (C C₀ p P J t : F) (hp : 91 ≤ 96*p)
    (hc : 0 ≤ C) (top : 5*C ≤ 81) (pt : 0 ≤ t)
    (gap : 47*t ≤ 3*(C-C₀-J)) (cost : -11*t ≤ 12*(P-p)) :
    t ≤ 1440*(P*C-p*C₀-p*J) := by
  have x := mul_nonneg (sub_nonneg.mpr hp) pt
  have y := mul_nonneg (sub_nonneg.mpr top) pt
  have z := mul_nonneg (sub_nonneg.mpr gap) (show 0 ≤ p from by linarith)
  have w := mul_nonneg (sub_nonneg.mpr cost) hc
  linarith

theorem rightNet (C C₀ p P J t : F) (hp : 91 ≤ 96*p)
    (hc : 0 ≤ C) (top : 5*C ≤ 81) (pt : 0 ≤ t)
    (gap : 3337*t ≤ 240*(C-C₀-J)) (cost : -11*t ≤ 24*(P-p)) :
    5*t ≤ P*C-p*C₀-p*J := by
  have x := mul_nonneg (sub_nonneg.mpr hp) pt
  have y := mul_nonneg (sub_nonneg.mpr top) pt
  have z := mul_nonneg (sub_nonneg.mpr gap) (show 0 ≤ p from by linarith)
  have w := mul_nonneg (sub_nonneg.mpr cost) hc
  linarith

theorem cost (D q t v A p P : F) (lo : 47 ≤ 5*D) (q1 : 1 ≤ q)
    (pos : 0 ≤ t) (small : 8*t ≤ 1)
    (low : -t ≤ 2*v) (half : 2*v ≤ t)
    (cmp : (6*q-1)*D*t ≤ 3*q*A+D*(1+t)*max v 0)
    (price : 11*(2*v-t) ≤ 24*(P-p)) :
    (47*t ≤ 3*A ∧ -11*t ≤ 12*(P-p)) ∨
    (3337*t ≤ 240*A ∧ -11*t ≤ 24*(P-p)) := by
  rcases le_total v 0 with vn | vp
  · rw [max_eq_right vn] at cmp
    exact Or.inl ⟨leftMass D q t A lo q1 pos (by linarith),by linarith⟩
  · rw [max_eq_left vp] at cmp
    exact Or.inr ⟨rightMass D q t A v lo q1 pos small vp half cmp,by linarith⟩

theorem first (C C₀ p P J t T : F) (hp : 91 ≤ 96*p)
    (hc : 0 ≤ C) (top : 5*C ≤ 81) (pt : 0 ≤ t)
    (budget : 2*(P*C+T) ≤ 27)
    (either : (47*t ≤ 3*(C-C₀-J) ∧ -11*t ≤ 12*(P-p)) ∨
      (3337*t ≤ 240*(C-C₀-J) ∧ -11*t ≤ 24*(P-p))) :
    1440*(p*J+T)+t ≤ 720*(27-2*p*C₀) := by
  rcases either with ⟨x,y⟩ | ⟨x,y⟩
  · have c := leftNet C C₀ p P J t hp hc top pt x y
    linarith
  · have c := rightNet C C₀ p P J t hp hc top pt x y
    linarith

theorem fixedCost (q M E z a J T X w : F)
    (q1 : 1 ≤ q) (cap : 2*z ≤ 3*q)
    (am : a ≤ M) (an : 0 ≤ a) (tn : 0 ≤ T)
    (jdef : 3*q*J=3*q*M+2*E)
    (floor : w ≤ E+z*a+T) (loss : J+T ≤ X) :
    2*w ≤ 3*q*X := by
  have hq : 0 ≤ q := by linarith
  have s := mul_nonneg (sub_nonneg.mpr cap) an
  have t := mul_nonneg (sub_nonneg.mpr am) hq
  have u := mul_nonneg (sub_nonneg.mpr q1) tn
  have v := mul_nonneg (sub_nonneg.mpr loss) hq
  linarith

theorem second (q p C₀ J T w : F) (q1 : 1 ≤ q)
    (jn : 0 ≤ J) (tn : 0 ≤ T) (hp : 0 ≤ p)
    (pen : 2*(p*J+T) ≤ 27-2*p*C₀)
    (active : 0 < w → 1 ≤ p) (fixed : 2*w ≤ 3*q*(J+T)) :
    4*w ≤ 3*q*(27-2*p*C₀) := by
  have hq : 0 ≤ q := by linarith
  rcases le_or_gt w 0 with neg | pos
  · have l := mul_nonneg hp jn
    have r := mul_nonneg hq (show 0 ≤ 27-2*p*C₀ from by linarith)
    linarith
  · have h := mul_nonneg (sub_nonneg.mpr (active pos)) jn
    have r := mul_nonneg hq (show 0 ≤ 27-2*p*C₀-2*(J+T) from by linarith)
    linarith

theorem cancel (D q t v C C₀ : F)
    (lo : 47 ≤ 5*D) (q1 : 1 ≤ q) (pt : 0 ≤ t)
    (upper : 3*q*C ≤ 72+21*t-D*(1+t)*v)
    (lower : 3*q*C₀+D*(6*q-1)*t-D*(1+t)*v ≤ 3*q*C) :
    q*C₀ ≤ 24 ∧ (q*C₀=24 → t=0) := by
  have x := mul_nonneg (sub_nonneg.mpr lo) pt
  have y := mul_nonneg (sub_nonneg.mpr q1) (show 0 ≤ D*t from by linarith)
  constructor
  · linarith
  · intro eq
    linarith

theorem fourth (D d q C₀ u : F) (param : q=2-u)
    (definition : 3*q*C₀=6*D*q-63+4*D-d) (bound : q*C₀ ≤ 24) :
    16*D-d-135 ≤ 6*D*u := by
  rw [param] at definition bound
  linarith
#print axioms leftMass
#print axioms rightMass
#print axioms leftNet
#print axioms rightNet
#print axioms cost
#print axioms first
#print axioms fixedCost
#print axioms second
#print axioms cancel
#print axioms fourth
end SliceCost.Penalty
