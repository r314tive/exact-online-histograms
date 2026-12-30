import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Scaled bounds for the smooth and polynomial gates and two observed increments.
These are local inequalities. The structural reduction and the continuum
arguments in the paper are separate from these declarations.
-/
namespace PlateauCost.Gates
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem envelope (x b a : F) (hb : 1+625*a^2 ≤ b) :
    100*a*x ≤ 1 + b*(4*x^2) := by
  nlinarith [sq_nonneg (50*a*x-1),
    mul_le_mul_of_nonneg_right hb (sq_nonneg x)]

theorem spare (s T : F) (hs : s^2 ≤ 1) (ht : s^2 ≤ T) :
    (1+3*T/2) ≤ (1-s^2/4)*(1+T)^2 := by
  have t : 0 ≤ T := le_trans (sq_nonneg s) ht
  linarith [sq_nonneg T, mul_le_mul_of_nonneg_right hs (sq_nonneg T),
    mul_le_mul_of_nonneg_right ht t, mul_le_mul_of_nonneg_right hs t]

theorem derivative (g s : F) (h : 0 ≤ g) (hs : g ≤ s) (one : s ≤ 1) :
    g^3+3*g^2 ≤ 4*s^2 := by
  nlinarith [mul_le_mul_of_nonneg_right (show g ≤ 1 by linarith) (sq_nonneg g)]

theorem smooth (x r a ε : F) (hx : 0 ≤ x) (h : ε ≤ a) (e : 0 ≤ ε) :
    r+a*(1-x/4)+3*ε*x/53 ≤ r+a := by
  linarith [mul_le_mul_of_nonneg_right h hx, mul_nonneg e hx]

theorem pOnly (δ : F) (hi : 1000*δ ≤ 1) :
    7/270+1/60+3*δ/53 < 1/7 := by
  linarith

theorem qOnly (B δ : F) (lo : 0 ≤ δ) (hi : δ ≤ B-9/212) :
    9/212+3*δ/53 ≤ B := by
  linarith

theorem cap (B : F) (lo : 9/212 ≤ B) (hi : B ≤ 1/7) :
    0 ≤ 212*B-9 ∧ 212*B-9 ≤ 54 ∧ 7/270+212*B/540 < 1/7 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem three (x y η : F) :
    (-1+η*x)+η*y+(1-η*(x+y)) = 0 := by
  ring

theorem shift (x y s : F) (hs : 0 ≤ s) (top : s ≤ 72)
    (lo : -2 ≤ x+y) (hi : x+y ≤ 2) :
    0 < s+1-(x+y)/20 ∧ s+1-(x+y)/20 < 108 := by
  constructor <;> linarith

theorem reflected (s u x : F) (a : 12 ≤ s) (b : 12 ≤ u)
    (z : -1 ≤ x) (w : x ≤ 1) :
    0 < s-1+x/20 ∧ 0 < u+1-x/20 := by
  constructor <;> linarith

theorem extra (d η : F) (h : 212 ≤ d) (hi : 20*η ≤ 1) :
    500*(6*η) < d ∧ 1/36+1/500 < (9/212:F) := by
  constructor <;> linarith

theorem tight (a w B t : F) (s : a*t=w*B-12) :
    12+a*t=w*B := by
  linarith

#print axioms envelope
#print axioms spare
#print axioms derivative
#print axioms smooth
#print axioms pOnly
#print axioms qOnly
#print axioms cap
#print axioms three
#print axioms shift
#print axioms reflected
#print axioms extra
#print axioms tight
end PlateauCost.Gates
