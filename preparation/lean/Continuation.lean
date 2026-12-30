import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Generic duality, forced zeros, and the final algebra in the packet and
product calculations. Matrices, permutation checks, row identities, and
the mapping of a sampler to a feasible point are separate obligations.
-/
namespace Preparation.Continuation
open Finset
variable {F I J : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Fintype I] [Fintype J]

/-- One oriented row can be a lower bound or an upper bound. -/
theorem oriented {w a b : F} (ok : (0 ≤ w ∧ b ≤ a) ∨ (w ≤ 0 ∧ a ≤ b)) :
    w * b ≤ w * a := by
  rcases ok with h | h
  · exact mul_le_mul_of_nonneg_left h.2 h.1
  · exact mul_le_mul_of_nonpos_left h.2 h.1

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem transpose (A : I → J → F) (z : J → F) (w : I → F) :
    (∑ i, w i * ∑ j, A i j * z j) =
    ∑ j, (∑ i, w i * A i j) * z j := by
  simp only [mul_sum, sum_mul, mul_assoc]
  exact sum_comm

def slack (A : I → J → F) (w : I → F) (c : J → F) (j : J) : F :=
  c j - ∑ i, w i * A i j

theorem certificate (A : I → J → F) (z c : J → F) (w b : I → F)
    (hz : ∀ j, 0 ≤ z j)
    (rows : ∀ i, w i * b i ≤ w i * ∑ j, A i j * z j)
    (dual : ∀ j, 0 ≤ slack A w c j) :
    (∑ i, w i * b i) ≤ ∑ j, c j * z j := by
  calc
    _ ≤ ∑ i, w i * ∑ j, A i j * z j := sum_le_sum (fun i _ => rows i)
    _ = _ := transpose A z w
    _ ≤ _ := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (sub_nonneg.mp (dual j)) (hz j)

theorem forcedZero (A : I → J → F) (z c : J → F) (w b : I → F)
    (hz : ∀ j, 0 ≤ z j)
    (rows : ∀ i, w i * b i ≤ w i * ∑ j, A i j * z j)
    (dual : ∀ j, 0 ≤ slack A w c j)
    (tight : (∑ i, w i * b i) = ∑ j, c j * z j)
    (j : J) (pos : 0 < slack A w c j) : z j = 0 := by
  by_contra hn
  have ht := lt_of_le_of_ne (hz j) (Ne.symm hn)
  have ss : (∑ j, (∑ i, w i * A i j) * z j) < ∑ j, c j * z j := by
    refine sum_lt_sum (fun k _ =>
      mul_le_mul_of_nonneg_right (sub_nonneg.mp (dual k)) (hz k)) ?_
    exact ⟨j, mem_univ j, mul_lt_mul_of_pos_right (sub_pos.mp pos) ht⟩
  rw [← transpose A z w, ← tight] at ss
  exact (not_lt_of_ge (sum_le_sum (fun i _ => rows i))) ss

theorem unaverage (x : I → F) (nn : ∀ i, 0 ≤ x i)
    (zero : (∑ i, x i) = 0) (i : I) : x i = 0 := by
  have h : x i ≤ ∑ t, x t := single_le_sum (fun i _ => nn i) (mem_univ i)
  exact le_antisymm (h.trans_eq zero) (nn i)

theorem packet (m s a b u : F) (early : m - 160 - s ≤ a)
    (late : s - 60 ≤ b - u) : m - 220 + u ≤ a + b := by linarith


/-- Endpoint of the peak bound in units of 1/56. -/
theorem ninePrefixes (e s r pe ps pr d : F)
    (e1 : 32 / 3 ≤ e) (s1 : 20 / 3 ≤ s) (total : e+s+r = 34)
    (e2 : pe ≤ 6) (s2 : ps ≤ 12 - s)
    (r2 : pr ≤ r - 8 + 56 / 9)
    (gap : 30 - pe - ps - pr ≤ d) : 34 / 9 ≤ d := by
  linarith

theorem recover (x y : F) :
    let p := (y+1)/4
    let q := x-y+1/4
    (4*p-1 = y ∧ 4*p+q-5/4 = x) := by
  dsimp
  constructor <;> ring

theorem simplex (x y : I → F) (size : (Fintype.card I : F) = 4)
    (tx : (∑ i, x i) = 0) (ty : (∑ i, y i) = 0)
    (p : ∀ i, 0 ≤ y i + 1) (q : ∀ i, 0 ≤ x i - y i + 1/4) :
    let a := fun i => (y i + 1)/4
    let b := fun i => x i - y i + 1/4
    (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧ (∑ i, a i) = 1 ∧ (∑ i, b i) = 1 := by
  dsimp
  refine ⟨fun i => ⟨div_nonneg (p i) (by linarith), q i⟩, ?_, ?_⟩
  · rw [← sum_div, sum_add_distrib, ty, sum_const, card_univ, nsmul_eq_mul, size]
    ring
  · rw [sum_add_distrib, sum_sub_distrib, ty, tx, sum_const, card_univ, nsmul_eq_mul, size]
    ring


/-- Extrema that use distinct input rows share only their prepared part. -/
theorem splitEdge (a b b' ready cap loss : F)
    (same : a + b ≤ cap) (kept : ready ≤ b) (other : b' - ready ≤ loss) :
    a + b' ≤ cap + loss := by linarith

theorem markedEdge (a b r s t cap : F)
    (left : a + s + t ≤ cap) (right : b + r + t ≤ cap) (tn : 0 ≤ t) :
    a + b ≤ 2*cap - (r+s+t) := by linarith

/-- Combine certificates at a common input rather than double count loss. -/
theorem marked (es er d f u v : F) (nn : 0 ≤ d)
    (one : 4 - es ≤ d) (uv : 4 ≤ u) (uw : 4 ≤ v)
    (fund : 8 - es ≤ u + f) (fn : 0 ≤ f)
    (edge : f + u + v - 3*er ≤ d) :
    max 0 (4-es) + max 0 (8-3*er) ≤ d := by
  rcases le_total 0 (4-es) with hl | hl <;>
    rcases le_total 0 (8-3*er) with hr | hr
  · rw [max_eq_right hl, max_eq_right hr]; linarith
  · rw [max_eq_right hl, max_eq_left hr]; linarith
  · rw [max_eq_left hl, max_eq_right hr]; linarith
  · rw [max_eq_left hl, max_eq_left hr]; linarith

theorem supportBound (m es er : F) (total : m + es + er = 224)
    (zero : max 0 (4-es) + max 0 (8-3*er) ≤ 0) : m ≤ 652/3 := by
  linarith [le_max_left (0:F) (4-es), le_max_right (0:F) (4-es),
            le_max_left (0:F) (8-3*er), le_max_right (0:F) (8-3*er)]

theorem vertexPrice (w p : I → F) (t : I) (low : ∀ i, w t ≤ w i)
    (nn : ∀ i, 0 ≤ p i) (mass : (∑ i, p i) = 1) :
    w t ≤ ∑ i, w i * p i := by
  calc
    w t = w t * (∑ i, p i) := by rw [mass, mul_one]
    _ = _ := mul_sum _ _ _
    _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (low i) (nn i))

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem productMix (a b : I → F)
    (pa : (∑ i, a i) = 1) (pb : (∑ i, b i) = 1) :
    (∑ i, ∑ j, a i * b j) = 1 ∧
    (∀ i, (∑ j, a i * b j) = a i) ∧ (∀ j, (∑ i, a i * b j) = b j) := by
  have left (i) : (∑ j, a i * b j) = a i := by rw [← mul_sum, pb, mul_one]
  refine ⟨?_, left, ?_⟩
  · simp only [left, pa]
  · intro j
    rw [← sum_mul, pa, one_mul]

#print axioms Preparation.Continuation.splitEdge
#print axioms Preparation.Continuation.markedEdge
#print axioms Preparation.Continuation.marked
#print axioms Preparation.Continuation.supportBound
#print axioms Preparation.Continuation.vertexPrice
#print axioms Preparation.Continuation.productMix
#print axioms Preparation.Continuation.oriented
#print axioms Preparation.Continuation.transpose
#print axioms Preparation.Continuation.certificate
#print axioms Preparation.Continuation.forcedZero
#print axioms Preparation.Continuation.unaverage
#print axioms Preparation.Continuation.packet
#print axioms Preparation.Continuation.ninePrefixes
#print axioms Preparation.Continuation.recover
#print axioms Preparation.Continuation.simplex

end Preparation.Continuation
