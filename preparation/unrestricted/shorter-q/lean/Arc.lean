import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Conic and affine pieces of the obstruction. The coordinate U is 6*D*u.
f and g are 144*D times the two quadratics in the text. Integer scaling
keeps the identities valid without field divisions or a chosen square root.
-/
namespace SliceCost.Arc
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


def conic (D d : F) : F :=
  (172*D-106*d-135)*(5*d+4*D-18)-972*(2*d+15)
def f (D d U : F) : F :=
  (48*D+3*U-88*(d-D))*(16*D-U-63-d)-324*(12*D-U)
def g (D d U : F) : F :=
  f D d U+16*(192*D-156*d+D*(U-6*D))
def N (z : F) : F := 645*z^2+426*z-432
def G (z : F) : F := 214*z-86*z^2
def H (z : F) : F := 660*z^2+213*z+1080

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem diagonal (d : F) :
    conic d d = 27*(22*d^2-161*d-450) := by
  unfold conic
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem atFirst (D d : F) :
    f D d (12*D-6*d-45) = conic D d := by
  unfold f conic
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem atFourth (D d : F) :
    f D d (16*D-d-135) = 36*(404*D-191*d-2025) := by
  unfold f
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem slope (D d U V : F) :
    f D d U - f D d V = (U-V)*(135-88*D+85*d-3*(U+V)) := by
  unfold f
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem secondSlope (D d U V : F) :
    g D d U - g D d V = (U-V)*(135-72*D+85*d-3*(U+V)) := by
  unfold g f
  ring

theorem concave (h : F → F) (s a x b : F)
    (diff : ∀ u v, h u - h v = (u-v)*(s-3*(u+v)))
    (left : 0 ≤ h a) (right : 0 ≤ h b) (ax : a ≤ x) (xb : x ≤ b) :
    0 ≤ h x := by
  rcases le_total (3*(x+a)) s with lower | upper
  · have z := mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr lower)
    linarith only [diff x a,z,left]
  · have z : 0 ≤ (b-x)*(3*(x+b)-s) :=
      mul_nonneg (sub_nonneg.mpr xb) (by linarith)
    linarith only [diff x b,z,right]

theorem obstruction (D d a b t x : F)
    (left : 0 ≤ f D d a) (mid : 0 < f D d t)
    (right : 0 < g D d b) (cross : D*(6*D-t)=192*D-156*d)
    (lo : a ≤ x) (hi : x ≤ b) : 0 ≤ f D d x ∨ 0 ≤ g D d x := by
  rcases le_total x t with lt | gt
  · exact Or.inl (concave (f D d) (135-88*D+85*d) a x t
      (slope D d) left (le_of_lt mid) lo lt)
  · have z : 0 ≤ g D d t := by unfold g; linarith
    exact Or.inr (concave (g D d) (135-72*D+85*d) t x b
      (secondSlope D d) z (le_of_lt right) gt hi)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem conicMap (z : F) :
    (86*H z-106*N z-135*G z)*(5*N z+2*H z-18*G z) =
      972*G z*(2*N z+15*G z) := by
  unfold G H N
  ring

theorem parameter (z D d : F) (pos : 0 < G z)
    (hd : d*G z=N z) (hD : 2*D*G z=H z) : conic D d=0 := by
  have t := conicMap z
  rw [← hd,← hD] at t
  apply mul_right_cancel₀ (ne_of_gt (mul_pos pos pos))
  unfold conic
  linarith only [t]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem inverse (z d : F) (hd : d*G z=N z) :
    (645+86*d)*z^2+(426-214*d)*z-432=0 := by
  calc
    _ = N z-d*G z := by unfold G N; ring
    _ = 0 := by rw [hd]; ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem mass (z : F) :
    2*N z+15*G z=2*(2031*z-432) := by
  unfold G N
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem pairCorrection (z : F) :
    24*G z-z*(2031*z-432) = 3*z*(1856-1365*z) := by
  unfold G
  ring

theorem noEarlySubstitution (z : F) (lo : 0 < z) (hi : 1365*z < 1856) :
    z*(2031*z-432) < 24*G z := by
  have p := mul_pos lo (sub_pos.mpr hi)
  linarith only [p, pairCorrection z]

theorem joinAt (D d : F) (line : 404*D=191*d+2025) :
    (4*D+5*d=90 ↔ 232*d=2355) := by
  constructor <;> intro t <;> linarith

theorem atJunction (D d : F)
    (split : 232*d=2355) (line : 404*D=191*d+2025) :
    928*D=9105 ∧ conic D d=0 := by
  have eq : 928*D=9105 := by linarith
  have eq' : 4*D+5*d=90 := (joinAt D d line).mpr split
  have order : 12*D-6*d-45=16*D-d-135 := by linarith
  refine ⟨eq,?_⟩
  rw [← atFirst,order,atFourth]
  linarith
#print axioms diagonal
#print axioms atFirst
#print axioms atFourth
#print axioms slope
#print axioms secondSlope
#print axioms concave
#print axioms obstruction
#print axioms conicMap
#print axioms parameter
#print axioms inverse
#print axioms mass
#print axioms pairCorrection
#print axioms noEarlySubstitution
#print axioms joinAt
#print axioms atJunction
end SliceCost.Arc
