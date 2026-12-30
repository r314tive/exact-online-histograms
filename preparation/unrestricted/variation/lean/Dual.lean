import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
Rejection certificates for the threshold and exchange tests.
All coefficients may be real. Only the soundness direction is needed.
-/
namespace Responses.Dual
variable {ι κ F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable (R : Finset ι) (D : Finset κ)
variable (A : ι → κ → F) (b y : ι → F) (x : κ → F)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem weighted :
    ∑ i ∈ R, y i * (b i + ∑ j ∈ D, A i j * x j) =
    (∑ i ∈ R, y i * b i) + ∑ j ∈ D, (∑ i ∈ R, y i * A i j) * x j := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  congr 1
  rw [Finset.sum_comm]

theorem reject (weight : ∀ i ∈ R, 0 ≤ y i)
    (rhs : (∑ i ∈ R, y i * b i) < 0)
    (coeff : ∀ j ∈ D, (∑ i ∈ R, y i * A i j) ≤ 0)
    (point : ∀ j ∈ D, 0 ≤ x j)
    (rows : ∀ i ∈ R, 0 ≤ b i + ∑ j ∈ D, A i j * x j) : False := by
  have lower : 0 ≤ ∑ i ∈ R, y i * (b i + ∑ j ∈ D, A i j * x j) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (weight i hi) (rows i hi)
  have upper : (∑ j ∈ D, (∑ i ∈ R, y i * A i j) * x j) ≤ 0 :=
    Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg (coeff j hj) (point j hj)
  rw [weighted] at lower
  exact (not_lt_of_ge lower) (add_neg_of_neg_of_nonpos rhs upper)

theorem margin {x t : F} (ht : 1 ≤ t) (h : x*t ≤ -1) : x < 0 := by
  by_contra bad
  have := mul_nonneg (le_of_not_gt bad) (show 0 ≤ t by linarith)
  linarith

theorem clear {x t : F} (hx : x < 0) (large : 1/(-x) ≤ t) :
    x*t ≤ -1 := by
  have hp := neg_pos.mpr hx
  have h := (div_le_iff₀ hp).mp large
  rw [mul_neg, mul_comm] at h
  linarith

#print axioms weighted
#print axioms reject
#print axioms margin
#print axioms clear
end Responses.Dual
