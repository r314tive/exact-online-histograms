import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Scalar comparisons in the two-mover reduction through excess 5/6.
All mass and support inputs are hypotheses. No enumeration is imported.
-/
namespace PlateauCost.Wide
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem motion (τ v U Δ H : F)
    (ht : 0 ≤ τ) (hu : 0 ≤ U) (cap : U ≤ 2*τ) (chg : 4+2*U ≤ Δ)
    (weights : -v*Δ ≤ U) (defn : H = τ+v*(1+τ)) :
    τ ≤ 2*H := by
  rcases le_or_gt 0 v with hv|hv
  · linarith [mul_nonneg hv (show 0 ≤ 1+τ by linarith)]
  · have step : -2*v*(2+U) ≤ U := by
      linarith [mul_le_mul_of_nonneg_left chg (neg_nonneg.mpr hv.le)]
    have test : (τ+2*v*(1+τ))*(2+U) ≥ 0 := by
      linarith [mul_le_mul_of_nonneg_left step (show 0 ≤ 1+τ by linarith)]
    by_contra! h
    linarith [mul_neg_of_neg_of_pos (show τ+2*v*(1+τ) < 0 by linarith)
      (show 0 < 2+U by linarith)]

theorem rate (D τ q : F)
    (hD : 0 < D) (ht : 0 ≤ τ)
    (bound : 12*D*q*(1+τ) ≥ 24*D*(1+τ)-6*D*τ-7*D-90) :
    17*D-90 ≤ 12*D*q := by
  by_contra! h
  linarith [mul_lt_mul_of_pos_right h (show 0 < 1+τ by linarith),
    mul_nonneg ht hD.le]

theorem mass (D b q : F)
    (lo : 103 ≤ 10*D) (hi : D ≤ 14)
    (rate0 : 17*D-90 ≤ 12*D*q) (cost : 12*b*q ≤ 17*D+90) :
    b < 33 := by
  by_contra! hn
  have pos : 0 ≤ D := by linarith
  have hq : 0 ≤ 12*D*q := by linarith
  linarith [mul_le_mul_of_nonneg_right hn hq, mul_le_mul_of_nonneg_left cost pos,
    mul_nonneg (show 0 ≤ 10*D-103 by linarith) (show 0 ≤ 14-D by linarith)]

theorem second (ε : F) (cap : 6*ε ≤ 5) (absent : 6 ≤ 7*ε) : False := by
  linarith

theorem share (θ b ε : F) (positive : 0 ≤ θ)
    (small : 6*ε ≤ 5) (mass0 : b < 33) (budget : 6 ≤ θ*b+ε) :
    5 < 32*θ := by
  linarith [mul_le_mul_of_nonneg_left mass0.le positive]

theorem rise (τ θ U P Δ : F)
    (cap : U ≤ 2*τ) (ht : 0 ≤ τ)
    (s : 5 ≤ 32*θ) (size : 34*(1+τ) ≤ 5*(P+4)) (cost : Δ ≤ 2*(1+τ))
    (crossing : θ*(P-Δ) ≤ U) :
    1 ≤ 10*τ := by
  linarith [mul_le_mul_of_nonneg_right s (show 0 ≤ P-Δ by linarith)]

theorem near (D w τ δ : F)
    (lo : 103 ≤ 10*D) (hw : 5*D ≤ 6*w) (cap : D*(2-δ) ≤ 2*w)
    (ht : 1 ≤ 10*τ) (hu : 6*δ ≤ 5) :
    11*(103*(4-δ)-240) ≤ 200*(D+w-12)*(1+τ) := by
  have h : 0 ≤ D+w-12 := by linarith
  linarith [mul_le_mul_of_nonneg_left ht h, mul_le_mul_of_nonneg_right lo
    (show 0 ≤ 4-δ by linarith)]

theorem presence (θ ε δ P : F)
    (small : 6*ε ≤ 5) (hz : 0 ≤ δ) (s : 5 ≤ 32*θ) (positive : 0 ≤ P)
    (test : θ*P+δ ≤ ε)
    (bound : 11*(103*(4-δ)-240) ≤ 200*(P+4)) :
    False := by
  linarith [mul_le_mul_of_nonneg_right s positive]

theorem onewide (D w τ S a x V : F)
    (lo : 103 ≤ 10*D) (hw : 5*D ≤ 6*w) (ht : 0 ≤ τ) (hs : 0 ≤ S)
    (rate0 : D*(1+τ) ≤ a) (ab : x ≤ (12-w-S)*(1+τ))
    (low : 3*a+18-5*x-2*S ≤ 3*V) (high : V ≤ 8+2*τ) :
    False := by
  linarith [mul_le_mul_of_nonneg_right (show 72 ≤ 3*D+5*w by linarith)
    (show 0 ≤ 1+τ by linarith),mul_nonneg hs ht]

theorem extensive (D C d L : F)
    (prod : D*L = 2) (pos : 0 < L)
    (structural : C < D → 12*d < 17*D → False) :
    2 ≤ C*L ∨ 17 ≤ 6*d*L := by
  by_contra! hn
  have c : C < D := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h pos.le]
  apply structural c
  by_contra! h
  linarith [mul_le_mul_of_nonneg_right h pos.le]

theorem enlarged (D d : F) (positive : 0 < D) (small : 12*d < 17*D) :
    ∃ t, d ≤ t ∧ D ≤ t ∧ 12*t < 17*D := by
  rcases le_or_gt D d with h|h
  · exact ⟨d, le_rfl, h, small⟩
  · exact ⟨D, h.le, le_rfl, by linarith⟩

#print axioms motion
#print axioms rate
#print axioms mass
#print axioms second
#print axioms share
#print axioms rise
#print axioms near
#print axioms presence
#print axioms onewide
#print axioms extensive
#print axioms enlarged
end PlateauCost.Wide
