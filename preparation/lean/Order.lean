import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Cost of losing same-count differences in final preparation probabilities.
The only linear algebra input is a family of orthonormal kernel vectors.
The choice of this family from a rank bound is made in the paper.
-/
namespace Preparation.Order
open Finset
variable {F I J : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Fintype I] [Fintype J] [DecidableEq J]

def proj (u : I → J → F) (i j : I) := ∑ k, u i k * u j k

def ON (u : I → J → F) : Prop :=
  ∀ l k, (∑ i, u i l * u i k) = if l = k then 1 else 0

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem trace {u : I → J → F} (orth : ON u) :
    (∑ i, proj u i i) = (Fintype.card J : F) := by
  unfold proj
  rw [Finset.sum_comm]
  unfold ON at orth
  simp [orth]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem squares {u : I → J → F} (orth : ON u) (i : I) :
    (∑ j, (proj u i j)^2) = proj u i i := by
  unfold ON at orth
  have act (k : J) : (∑ j, proj u i j * u j k) = u i k := by
    unfold proj
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, orth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', mem_univ, if_true]
  calc
    _ = ∑ j, ∑ k, u i k * (proj u i j * u j k) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [sq]
        conv_lhs => rhs; unfold proj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = proj u i i := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, act]
      rfl

theorem diagonal {u : I → J → F} (orth : ON u) (i : I) :
    0 ≤ proj u i i ∧ proj u i i ≤ 1 := by
  have hp := squares orth i
  have h : (proj u i i)^2 ≤ ∑ j, (proj u i j)^2 :=
    single_le_sum (f := fun j => (proj u i j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  constructor
  · exact (sq_nonneg _).trans (h.trans_eq hp)
  · nlinarith only [h,hp,sq_nonneg (proj u i i - 1)]

theorem offDiagonal {u : I → J → F} (orth : ON u) {i j : I} (ne : i ≠ j) :
    -1/2 ≤ proj u i j ∧ proj u i j ≤ 1/2 := by
  classical
  have h : (∑ t ∈ ({i,j} : Finset I), (proj u i t)^2) ≤ ∑ t, (proj u i t)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => sq_nonneg _)
  rw [sum_pair ne, squares orth] at h
  constructor
  · nlinarith only [h,sq_nonneg (proj u i i - 1/2),sq_nonneg (proj u i j + 1/2)]
  · nlinarith only [h,sq_nonneg (proj u i i - 1/2),sq_nonneg (proj u i j - 1/2)]

omit [LinearOrder F] [IsStrictOrderedRing F] [DecidableEq J] in
theorem kernelRow (u : I → J → F) (p : I → F) (x y : I → I → F) (q : F)
    (ker : ∀ i k, (∑ j, p i * p j * (y i j - x i j) * u j k) =
        q * p i ^ 2 * u i k) (i : I) :
    q * p i ^ 2 * proj u i i =
      ∑ j, p i * p j * (y i j - x i j) * proj u i j := by
  unfold proj
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset I))]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = u i k * (q * p i ^ 2 * u i k) := by ring
    _ = _ := by
      rw [← ker,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- A bound for the cost at a single entry. The upper endpoint two
for α is essential in the off-diagonal estimate. -/
theorem entry {u : I → J → F} (orth : ON u) (i j : I)
    {x y a : F} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (a2 : a ≤ 2) :
    a * ((y - x) * proj u i j) ≤ x + a*y := by
  have b : -1 ≤ a * proj u i j ∧ a * proj u i j ≤ a := by
    by_cases h : i=j
    · subst j
      obtain ⟨hl,hu⟩ := diagonal orth i
      constructor
      · exact le_trans (by linarith) (mul_nonneg ha hl)
      · exact mul_le_of_le_one_right ha hu
    · obtain ⟨hl,hu⟩ := offDiagonal orth h
      constructor
      · have lb := mul_le_mul_of_nonneg_left hl ha
        linarith only [lb,a2]
      · exact mul_le_of_le_one_right ha (by linarith only [hu])
  have yb := mul_le_mul_of_nonneg_right b.2 hy
  have xb := mul_le_mul_of_nonneg_right b.1 hx
  linarith only [yb,xb]

/-- Compare the trace with the cheapest subset of the same size, with
no strict ordering or nonzero-weight assumption. -/
theorem cheapest {u : I → J → F} (orth : ON u) (p : I → F)
    (s : Finset I) (size : s.card = Fintype.card J)
    (cut : F) (low : ∀ i ∈ s, p i ^ 2 ≤ cut) (high : ∀ i ∉ s, cut ≤ p i ^ 2) :
    (∑ i ∈ s, p i ^ 2) ≤ ∑ i, p i ^ 2 * proj u i i := by
  classical
  have aux : (∑ i, if i ∈ s then p i ^ 2 - cut else 0) ≤
      ∑ i, (p i ^ 2 * proj u i i - cut * proj u i i) := by
    refine Finset.sum_le_sum ?_
    intro i _
    rw [← sub_mul]
    by_cases h : i ∈ s
    · rw [if_pos h]
      have h' := mul_le_mul_of_nonpos_left (diagonal orth i).2 (sub_nonpos.mpr (low i h))
      simpa only [mul_one] using h'
    · rw [if_neg h]
      exact mul_nonneg (sub_nonneg.mpr (high i h)) (diagonal orth i).1
  rw [← Finset.sum_filter, show univ.filter (fun i => i ∈ s) = s by ext; simp,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, size, ← Finset.mul_sum, trace orth] at aux
  linarith only [aux]

/-- The nonuniform rank-price bound. J indexes an orthonormal family in
the kernel of diag(p) (q I + x - y) diag(p). The s group is any choice of
the card J cheapest squared probabilities, including ties. -/
theorem rankPrice {u : I → J → F} (orth : ON u)
    (p : I → F) (hp : ∀ i, 0 ≤ p i)
    (x y : I → I → F) (hx : ∀ i j, 0 ≤ x i j) (hy : ∀ i j, 0 ≤ y i j)
    (a q : F) (ha : 0 ≤ a) (a2 : a ≤ 2) (hq : 0 ≤ q)
    (ker : ∀ i k, (∑ j, p i * p j * (y i j - x i j) * u j k) =
        q * p i ^ 2 * u i k)
    (s : Finset I) (size : s.card = Fintype.card J)
    (cut : F) (low : ∀ i ∈ s, p i ^ 2 ≤ cut) (high : ∀ i ∉ s, cut ≤ p i ^ 2) :
    a * q * (∑ i ∈ s, p i ^ 2) ≤ ∑ i, ∑ j, p i * p j * (x i j + a * y i j) := by
  calc
    _ ≤ a * q * ∑ i, p i ^ 2 * proj u i i :=
      mul_le_mul_of_nonneg_left (cheapest orth p s size cut low high) (mul_nonneg ha hq)
    _ = ∑ i, a * (q * p i ^ 2 * proj u i i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [kernelRow u p x y q ker, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j _
      have h := mul_le_mul_of_nonneg_left (entry orth i j (hx i j) (hy i j) ha a2)
        (mul_nonneg (hp i) (hp j))
      exact le_trans (le_of_eq (by ring)) h

#print axioms entry
#print axioms cheapest
#print axioms rankPrice

#print axioms trace
#print axioms squares
#print axioms diagonal
#print axioms offDiagonal
#print axioms kernelRow
end Preparation.Order
