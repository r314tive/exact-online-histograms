import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Equality at the upper bound. The parameter d of a prescribed q cap is absent.
The two non-root drops are forced by the local budget, not by contact with that cap.
-/
namespace PlateauCost.Rigidity
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem vanishing (S Z H G A R : F)
    (hs : 0 ≤ S) (hz : 0 ≤ Z) (hh : 0 ≤ H) (hg : 0 ≤ G)
    (ha : 0 ≤ A) (budget : 2*(S+Z+H+G)+3*A ≤ R) (hr : R = 0) :
    S = 0 ∧ Z = 0 ∧ H = 0 ∧ G = 0 ∧ A = 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem noMotion (D h v δ η : F)
    (hD : 103 ≤ 10*D)
    (low : 0 ≤ v) (hp : h = v)
    (corr : (D-4)*(δ-2*h) = 4*(D-10))
    (top : 3*δ ≤ η+2*h)
    (bottom : (D-4)*(6*h) ≤ 0) :
    v = 0 ∧ h = 0 ∧ (D-4)*δ = 4*(D-10) ∧ 3*δ ≤ η := by
  have h0 : h = 0 := by
    by_contra hn
    have hpos : 0 < h := lt_of_le_of_ne (by linarith) (Ne.symm hn)
    have := mul_pos (show 0 < D-4 by linarith) (show 0 < 6*h by linarith)
    linarith
  rw [h0] at corr top
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem lock (D h δ η T : F)
    (hD : 103 ≤ 10*D)
    (lo : 3*δ ≤ η+2*h)
    (zero : h = 0)
    (sum : D*(6-δ+2*η) ≤ 2*T)
    (forced : 2*T ≤ D*(6+5*δ)) :
    η = 3*δ := by
  by_contra hn
  have hpos : 3*δ < η := lt_of_le_of_ne (by linarith) (Ne.symm hn)
  have := mul_pos (show 0 < D by linarith) (show 0 < η-3*δ by linarith)
  linarith

theorem equalize (δ η j k B : F)
    (low : 2*η = j+k)
    (mid : η = 3*δ)
    (eventJ : B ≥ δ+j) (eventK : B ≥ δ+k)
    (first : B ≤ 2*η-2*δ) :
    j = 3*δ ∧ k = 3*δ ∧ B = 4*δ := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem opposite (δ B t j k x y : F)
    (hp : B = 4*δ) (sum : B = j+k)
    (rem : B+t ≤ 1) (a : 1-3*δ ≤ x) (b : 1-3*δ ≤ y)
    (first : δ+x ≤ t+j) (second : δ+y ≤ t+k) :
    t = 1-4*δ ∧ j = 2*δ ∧ k = 2*δ ∧ x = 1-3*δ ∧ y = 1-3*δ := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem weights (D δ q j k : F)
    (qdef : 2*q = D*(2+3*δ))
    (sum : j+k ≤ 2*q)
    (first : D*(2+3*δ) ≤ 2*j) (second : D*(2+3*δ) ≤ 2*k) :
    j = q ∧ k = q := by
  constructor <;> linarith

theorem critical (D δ q : F)
    (corr : (D-4)*δ = 4*(D-10))
    (qdef : 2*q = D*(2+3*δ))
    (root : 13*D^2-148*D+144 = 0)
    (hD : 4 < D) : 4*D+5*q = 108 := by
  have hc : (4*D+5*q-108)*(D-4) = 0 := by
    linarith [congrArg (fun z : F => D*z) corr,
      congrArg (fun z : F => (D-4)*z) qdef]
  rcases mul_eq_zero.mp hc with he|he <;> linarith

theorem absent (A B l r P : F)
    (a : 0 ≤ A) (b : 0 ≤ B)
    (left : 0 < l) (right : 0 < r)
    (share : P = A*l+B*r) (depleted : P = 0) : A = 0 ∧ B = 0 := by
  constructor
  · by_contra hn
    linarith [mul_pos (show 0 < A from lt_of_le_of_ne a (Ne.symm hn)) left, mul_nonneg b right.le]
  · by_contra hn
    linarith [mul_pos (show 0 < B from lt_of_le_of_ne b (Ne.symm hn)) right, mul_nonneg a left.le]

theorem split (x y : F) (pair : x+y = 11)
    (xmax : 8*x ≤ 47) (ymax : 8*y ≤ 47) :
    41 ≤ 8*x ∧ 41 ≤ 8*y := by
  constructor <;> linarith

theorem fixedWeight (q D t δ u v : F)
    (qdef : 2*q = D*(2+3*δ))
    (sum : u+v = 2+4*δ)
    (first : D*(1+u-δ) ≤ 2*t)
    (second : D*(1+v-δ) ≤ 2*t) :
    4*(2*D+q)+3*D*|u-v| ≤ 12*t := by
  have e : D*(u+v) = D*(2+4*δ) := by rw [sum]
  rcases le_total u v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

#print axioms vanishing
#print axioms noMotion
#print axioms lock
#print axioms equalize
#print axioms opposite
#print axioms weights
#print axioms critical
#print axioms absent
#print axioms split
#print axioms fixedWeight
end PlateauCost.Rigidity
