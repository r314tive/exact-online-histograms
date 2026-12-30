import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A certificate for the endpoint of the width-188 interval.
The hypotheses are the numerical consequences of equality d*Lp = 2.
In particular U = d*w, C is the total of the two normalized preparation
masses, and X is the extra preparation mass c*C on the central branch.
No selection of a positive square root is needed for the polynomial bound.
-/
namespace SliceCost.Root
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


def poly (d : F) : F := 22*d^2-161*d-450
def lo (d U : F) : F := 40*d^2-d*U-6*U^2-384*d+45*U
def hi (d U : F) : F := 56*d^2+7*d*U-14*U^2-592*d+149*U

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem lowerIdentity (d U : F) :
    2*lo d U = 3*poly d+(2*U-2*d+15)*(90-7*d-6*U) := by
  unfold lo poly
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem upperIdentity (d U : F) :
    hi d U = 35*d^2-286*d-429+(U+d-13)*(21*d-33-14*U) := by
  unfold hi
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem subtract (d U : F) :
    hi d U-lo d U = 8*(2*d-U)*(d+U-13) := by
  unfold hi lo
  ring

theorem positive (d : F) (bound : 947 ≤ 100*d) :
    0 < 35*d^2-286*d-429 := by
  have pos : 0 ≤ (100*d-947)*(100*d-947) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

theorem lowSide (d U : F) (left : 2*d-15 ≤ 2*U) (side : d+U ≤ 13)
    (test : lo d U ≤ 0) : poly d ≤ 0 ∧ (poly d = 0 → 2*U = 2*d-15) := by
  have first : 0 ≤ 2*U-2*d+15 := by linarith
  have second : 0 < 90-7*d-6*U := by linarith
  have eq := lowerIdentity d U
  constructor
  · linarith [mul_nonneg first second.le]
  · intro h
    have le : 2*U-2*d+15 ≤ 0 := by
      by_contra ht
      linarith [mul_pos (lt_of_not_ge ht) second]
    linarith

theorem highSide (d U : F) (bound : 947 ≤ 100*d)
    (right : 2*U ≤ 15) (side : 13 ≤ d+U) : 0 < hi d U := by
  have x : 0 ≤ U+d-13 := by linarith
  have y : 0 ≤ 21*d-33-14*U := by linarith
  linarith [upperIdentity d U, positive d bound, mul_nonneg x y]

theorem eliminate (d U C X : F) (bound : 947 ≤ 100*d)
    (left : 2*d-15 ≤ 2*U) (right : 2*U ≤ 15)
    (pair : 5*d^2-2*d*U-21*d ≤ (2*d-U)*C)
    (sixRows : (8*d+3*U)*C+8*d*X ≤ 108*d)
    (nn : 0 ≤ X) (skip : d+U-13 ≤ X) :
    lo d U ≤ 0 ∧ hi d U ≤ 0 := by
  have hd : 0 < d := by linarith
  have a : 0 ≤ 2*d-U := by linarith
  have b : 0 ≤ 8*d+3*U := by linarith
  have p := mul_le_mul_of_nonneg_left pair b
  have q := mul_le_mul_of_nonneg_left sixRows a
  have mid : lo d U + 8*(2*d-U)*X ≤ 0 := by
    apply le_of_mul_le_mul_left _ hd
    unfold lo
    linarith
  have l := mul_nonneg a nn
  have r := mul_le_mul_of_nonneg_left skip a
  constructor
  · linarith
  · linarith [subtract d U]

theorem certificate (d U C X : F) (bound : 947 ≤ 100*d)
    (left : 2*d-15 ≤ 2*U) (right : 2*U ≤ 15)
    (pair : 5*d^2-2*d*U-21*d ≤ (2*d-U)*C)
    (sixRows : (8*d+3*U)*C+8*d*X ≤ 108*d)
    (nn : 0 ≤ X) (skip : d+U-13 ≤ X) :
    poly d ≤ 0 ∧ (poly d = 0 → 2*U = 2*d-15) := by
  obtain ⟨hl,hh⟩ := eliminate d U C X bound left right pair sixRows nn skip
  rcases le_total (d+U) 13 with h|h
  · exact lowSide d U left h hl
  · exact (not_lt.mpr hh (highSide d U bound right h)).elim

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem discriminant (d : F) :
    (44*d-161)^2-65521 = 88*poly d := by
  unfold poly
  ring

theorem endpoint (s H : F) (eq : s^2 = 65521) (hs : 0 < s)
    (defH : 44*H = 161+s) :
    poly H = 0 ∧ 947 < 100*H ∧ 100*H < 948 := by
  have u : (44*H-161)^2 = s^2 := by rw [show 44*H-161=s by linarith]
  have low : 1279 < 5*s := by
    by_contra ht
    linarith [mul_nonneg (show 0 ≤ 1279-5*s by linarith)
      (show 0 ≤ 1279+5*s by linarith)]
  have high : s < 256 := by
    by_contra ht
    linarith [mul_nonneg (show 0 ≤ s-256 by linarith)
      (show 0 ≤ s+256 by linarith)]
  exact ⟨by linarith [discriminant H], by linarith, by linarith⟩

theorem cutoff (H d : F) (root : poly H = 0) (large : 947 ≤ 100*H)
    (allow : poly d ≤ 0) : d ≤ H := by
  unfold poly at root allow
  by_contra h
  have x : 0 < d-H := by linarith
  have y : 0 < 22*(d+H)-161 := by linarith
  linarith [mul_pos x y]

theorem normalize (d A B w x y C X : F) (bound : 947 ≤ 100*d)
    (weights : d ≤ A ∧ d ≤ B) (total : C=A+B-x-y)
    (left : 2*B*(2-w) ≤ 2*d+15) (right : 2*d*w ≤ 15)
    (skips : (2-w)*(x+y) ≤ 21-d)
    (nneg : 0 ≤ X) (cap : d*w ≤ 13-d+X)
    (aux : (8+3*w)*C+8*X ≤ 108) :
    poly d ≤ 0 ∧ (poly d = 0 → 2*(d*w)=2*d-15) := by
  obtain ⟨pa,pb⟩ := weights
  have hd : 0 < d := by linarith
  have small : 0 ≤ 2-w := le_of_mul_le_mul_left (by linarith : d*0 ≤ d*(2-w)) hd
  have lim := mul_le_mul_of_nonneg_right pb small
  have hx : 2*d-15 ≤ 2*(d*w) := by linarith
  have hy : 2*(d*w) ≤ 15 := by linarith
  have hc : d+d-C ≤ x+y := by linarith
  have hp := mul_le_mul_of_nonneg_left hc small
  have pp : 5*d-2*d*w-21 ≤ (2-w)*C := by linarith
  apply certificate d (d*w) C X bound hx hy
  · linarith [mul_le_mul_of_nonneg_left pp hd.le]
  · linarith [mul_le_mul_of_nonneg_left aux hd.le]
  · exact nneg
  · linarith

theorem solve (s H d A B w x y C X : F)
    (sq : s^2=65521) (hs : 0<s) (defH : 44*H=161+s)
    (weights : d ≤ A ∧ d ≤ B) (total : C=A+B-x-y)
    (left : 2*B*(2-w) ≤ 2*d+15) (right : 2*d*w ≤ 15)
    (skips : (2-w)*(x+y) ≤ 21-d)
    (nneg : 0 ≤ X) (cap : d*w ≤ 13-d+X)
    (aux : (8+3*w)*C+8*X ≤ 108) :
    d ≤ H ∧ (d = H → 2*d*w=2*d-15) := by
  obtain ⟨root,near,_⟩ := endpoint s H sq hs defH
  rcases lt_or_ge d H with low|high
  · exact ⟨low.le,fun h => (low.ne h).elim⟩
  have bound : 947 ≤ 100*d := by linarith
  obtain ⟨polytest,atEnd⟩ := normalize d A B w x y C X bound weights total
    left right skips nneg cap aux
  constructor
  · exact cutoff H d root near.le polytest
  · intro eq
    have coeff := atEnd (by rwa [eq])
    linarith

#print axioms normalize
#print axioms solve
#print axioms lowerIdentity
#print axioms upperIdentity
#print axioms subtract
#print axioms positive
#print axioms lowSide
#print axioms highSide
#print axioms eliminate
#print axioms certificate
#print axioms discriminant
#print axioms endpoint
#print axioms cutoff
end SliceCost.Root
