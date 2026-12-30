import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Signs and losses in the upper bound for the reciprocal sensitivity.
No division by a variable and no numerical approximations.
-/
namespace PlateauCost.Incoming
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem eta (δ A η h B : F)
    (first : B ≤ 2*η-2*δ)
    (last : δ+A+η-2*h ≤ B) :
    3*δ+A ≤ η+2*h ∧ 4*δ+2*A-4*h ≤ B := by
  constructor <;> linarith

theorem row (τ v A δ B T S U u H V : F)
    (balance : V = 11-H+(T-2)+S)
    (room : u+T-2+S+U ≤ 2*τ-A)
    (columnH : 2*H ≥ 6+B-2*u-A)
    (inbound : B ≥ 4*δ+2*A-4*τ-4*v*(1+τ)) :
    2*V+4*δ+3*A+2*U ≤ 16+8*τ+4*v*(1+τ) := by
  linarith

theorem correction (D τ v x U : F)
    (hD : 103 ≤ 10*D) (hτ : 0 ≤ τ) (hx : x ≤ 4*(1+τ))
    (hU : 0 ≤ U) (posV : 0 < v → v*((D-2)*(1+τ)-x) ≤ U) :
    0 ≤ U-v*((D-2)*(1+τ)-x) := by
  rcases le_or_gt v 0 with hv|hv
  · have hb : 0 ≤ (D-2)*(1+τ)-x := by
      nlinarith [mul_nonneg (show 0 ≤ D-6 by linarith) hτ]
    linarith [mul_nonpos_of_nonpos_of_nonneg hv hb]
  · linarith [posV hv]

theorem residual (D τ v δ A S E U x d V H G h R : F)
    (central : 2*d = D*(2-δ))
    (skip : x*(1+v)+E ≤ 12-d-S)
    (inc : 2*V+4*δ+3*A+2*U ≤ 16+8*τ+4*v*(1+τ))
    (extra : H = V-D*(1+τ)+x)
    (corr : G = U-v*((D-2)*(1+τ)-x))
    (hp : h = τ+v*(1+τ))
    (res : R = (D-4)*(δ-2*h)-4*(D-10)) :
    2*(S+E+H+G)+3*A ≤ R := by
  rw [hp] at res
  linarith

theorem motion (τ v h : F)
    (ht : 0 ≤ τ) (hu : 4*τ ≤ 3) (bound : -τ ≤ 2*v)
    (defn : h = τ+v*(1+τ)) : τ ≤ 8*h := by
  nlinarith [mul_nonneg ht (show 0 ≤ 3-4*τ by linarith),
    mul_nonneg ht (show 0 ≤ τ+2*v by linarith)]

theorem three (d w j k D δ A η h : F)
    (hD : 0 ≤ D)
    (root : 2*w = D*(2-δ))
    (total : d = w+j+k)
    (drops : D*(2+A+η) ≤ j+k)
    (bound : 3*δ+A ≤ η+2*h) :
    D*(6+5*δ+4*A-4*h) ≤ 2*d := by
  linarith [mul_le_mul_of_nonneg_left bound hD]

theorem cleared (D h A δ R d : F)
    (hD : 4 ≤ D)
    (res : R = (D-4)*(δ-2*h)-4*(D-10))
    (fall : D*(6+5*δ+4*A-4*h) ≤ 2*d) :
    2*(13*D^2-148*D+144)+D*((D-4)*(6*h+4*A)+5*R) ≤
      (D-4)*(2*d-72) := by
  rw [res]
  linarith [mul_le_mul_of_nonneg_left fall (show 0 ≤ D-4 by linarith)]

theorem stable (D d h τ A E R P : F)
    (hD : 103 ≤ 10*D) (ht : 0 ≤ τ) (move : τ ≤ 8*h)
    (hc : 6*P ≤ 17*τ) (top : d+E ≤ 36+P)
    (bot : 2*(13*D^2-148*D+144)+D*((D-4)*(6*h+4*A)+5*R) ≤
      (D-4)*(2*d-72)) :
    2*(13*D^2-148*D+144)+(D-4)*(2*E+2*τ+4*D*A)+5*D*R ≤ 0 := by
  have hp : 0 ≤ D := by linarith
  have h4 : 0 ≤ D-4 := by linarith
  have linear : 2*d-72+2*E+2*τ ≤ 6*D*h := by
    linarith [mul_le_mul_of_nonneg_left move hp, mul_le_mul_of_nonneg_right hD ht]
  linarith [mul_le_mul_of_nonneg_left linear h4]

theorem force (D t A E R : F)
    (hD : 103 ≤ 10*D) (ht : 0 ≤ t) (ha : 0 ≤ A) (he : 0 ≤ E) (hr : 0 ≤ R)
    (budget : 2*(13*D^2-148*D+144)+(D-4)*(2*E+2*t+4*D*A)+5*D*R ≤ 0) :
    13*D^2-148*D+144+6*(E+t)+120*A+25*R ≤ 0 := by
  have h4 : 0 ≤ D-4 := by linarith
  have hd : 10 ≤ D := by linarith
  have terms : 2*E+2*t+40*A ≤ 2*E+2*t+4*D*A := by
    linarith [mul_le_mul_of_nonneg_right hd ha]
  linarith [mul_le_mul_of_nonneg_right hd hr,
    mul_le_mul_of_nonneg_left terms h4,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*E+2*t+40*A by linarith)]

theorem equality (D t A E R : F)
    (ht : 0 ≤ t) (ha : 0 ≤ A) (he : 0 ≤ E) (hr : 0 ≤ R)
    (budget : 13*D^2-148*D+144+6*(E+t)+120*A+25*R ≤ 0)
    (zero : 13*D^2-148*D+144 = 0) :
    t = 0 ∧ A = 0 ∧ E = 0 ∧ R = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

#print axioms eta
#print axioms row
#print axioms correction
#print axioms residual
#print axioms motion
#print axioms three
#print axioms cleared
#print axioms stable
#print axioms force
#print axioms equality
end PlateauCost.Incoming
