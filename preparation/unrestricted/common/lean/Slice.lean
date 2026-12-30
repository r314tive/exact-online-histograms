import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite family of labels with a parameter-independent weighted
output law.  The weights may come from a signed combination of
histories.  The application requires their nonnegativity only on
the histories' combined state distribution.
-/
namespace Common.Slice
variable {F I J : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem increments (s : Finset I) (a x y : I → F)
    (e : ∑ i ∈ s, a i*x i = ∑ i ∈ s, a i*y i) :
    ∑ i ∈ s, a i*(x i-y i) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, e, sub_self]

theorem detect (s : Finset J) (μ T : J → F)
    (hn : ∀ i ∈ s, 0 ≤ μ i) (hp : ∀ i ∈ s, 0 ≤ T i)
    (j : J) (hj : j ∈ s) (hm : 0 < μ j) (ht : 0 < T j) :
    0 < ∑ i ∈ s, μ i*T i :=
  Finset.sum_pos' (fun i hi => mul_nonneg (hn i hi) (hp i hi)) ⟨j,hj,mul_pos hm ht⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem invisible (s : Finset J) (μ T : J → F)
    (hz : ∀ i ∈ s, T i ≠ 0 → μ i = 0) :
    ∑ i ∈ s, μ i*T i = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : T i = 0
  · rw [h, mul_zero]
  · rw [hz i hi h, zero_mul]

theorem another (s : Finset I) (a d : I → F)
    (hn : ∀ i ∈ s, 0 ≤ a i) (e : ∑ i ∈ s, a i*d i = 0)
    (i : I) (hi : i ∈ s) (ha : 0 < a i) (hd : 0 < d i) :
    ∃ j ∈ s, j ≠ i ∧ 0 < a j ∧ d j < 0 := by
  by_contra absent
  have pos : 0 < ∑ j ∈ s, a j*d j := by
    refine Finset.sum_pos' ?_ ⟨i,hi,mul_pos ha hd⟩
    intro j hj
    by_cases h : j = i
    · simpa only [h] using (mul_pos ha hd).le
    rcases (hn j hj).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    exact mul_nonneg hp.le (le_of_not_gt fun h' => absent ⟨j,hj,h,hp,h'⟩)
  exact (ne_of_gt pos) e

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem ratio (s : Finset I) (a d : I → F) (e : ∑ i ∈ s, a i*d i = 0)
    (i j : I) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (other : ∀ k ∈ s, k ≠ i → k ≠ j → a k*d k = 0) :
    a i*d i + a j*d j = 0 := by
  classical
  have sub : ({i,j} : Finset I) ⊆ s := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have h := Finset.sum_subset sub (f:=fun k => a k*d k)
    (fun k hk ho => other k hk (fun z => ho (by simp [z])) (fun z => ho (by simp [z])))
  simpa only [Finset.sum_pair hne,e] using h

theorem slicePrice (r p total : ℕ) (core : 12 ≤ r) (pair : 2 ≤ p)
    (paid : r + p ≤ total) : 14 ≤ total ∧ (total = 14 → p = 2) := by
  omega

theorem sharpCost (r p k total : ℕ) (core : 12 ≤ r) (pair : 2 ≤ p)
    (extra : 4 ≤ k) (paid : r + p + k ≤ total) :
    18 ≤ total := by omega

#print axioms increments
#print axioms detect
#print axioms invisible
#print axioms another
#print axioms ratio
#print axioms slicePrice
#print axioms sharpCost
end Common.Slice
