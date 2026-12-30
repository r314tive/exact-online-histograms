import Ratio

/-!
The AM--GM step in the order-two Maclaurin inequality.
All averages are taken in the rationals. A balancing move fixes at least
one coordinate, so this elementary proof is finite even when a value is zero.
-/
namespace Draws.Stability
open Finset Path
variable {A : Type} [Fintype A] [DecidableEq A] {i j : A} {p q : A → ℚ}

theorem split (x : A → ℚ) (h : i ≠ j) :
    (∏ a, x a) = x i * x j * ∏ a ∈ others i j, x a := by
  rw [others,mul_assoc,mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩),
      mul_prod_erase _ _ (mem_univ _)]

theorem squeeze_product (h : Squeeze i j p q) : (∏ a, p a) ≤ ∏ a, q a := by
  have he : (∏ a ∈ others i j, p a) = ∏ a ∈ others i j, q a := by
    exact prod_congr rfl fun a ha =>
      h.same a (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1
  rw [split p h.diff,split q h.diff,← he]
  apply mul_le_mul_of_nonneg_right _ (nn_product _ h.hp)
  have hz : p i * p j + (p i - q i)*(q i - p j) = q i * q j := by
    linarith [congrArg (fun z : ℚ => q i*z) h.total]
  have hv : p j ≤ q i := by linarith [h.total,h.drop,h.near]
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.drop.le)
    (sub_nonneg.mpr hv))).trans_eq hz

theorem amgm {v : ℚ} {p : A → ℚ} (hp : ∀ a, 0 ≤ p a)
    (hv : 0 ≤ v) (hs : ∑ a, p a = ∑ _a : A, v) :
    (∏ a, p a) ≤ v ^ Fintype.card A := by
  by_cases h : p = fun _ => v
  · rw [h,prod_const,card_univ]
  obtain ⟨i,j,hi,hj⟩ := straddle hs h
  obtain ⟨q,m,hq,hw⟩ := reduce_pair ((hp j).trans_lt hj) hp hi hj
  exact (squeeze_product m).trans (amgm m.hq hv (hq.trans hs))
termination_by (off p v).card
decreasing_by exact hw

def pairs (A : Type) [Fintype A] [DecidableEq A] := (univ : Finset A).offDiag

theorem pairs_count (A : Type) [Fintype A] [DecidableEq A] :
    (pairs A).card = Fintype.card A * (Fintype.card A - 1) := by
  rw [pairs,offDiag_card,card_univ,Nat.mul_sub_one]

theorem pairs_filter (A : Type) [Fintype A] [DecidableEq A] :
    pairs A = (univ : Finset (A × A)).filter (fun t => t.1 ≠ t.2) := by
  ext
  simp [pairs,mem_offDiag]

theorem pairs_mul (x : A → ℚ) :
    (∏ t ∈ pairs A, x t.1*x t.2) = ((∏ i, x i)^2)^(Fintype.card A-1) := by
  rw [prod_mul_distrib,pairs_filter,prod_filter,prod_filter,
      Fintype.prod_prod_type,Fintype.prod_prod_type]
  have hx (a : A) : (∏ i, if a ≠ i then x a else 1) = x a ^ (Fintype.card A-1) := by
    rw [← prod_filter,filter_ne,prod_const,card_erase_of_mem (mem_univ _),card_univ]
  have hy (a : A) : (∏ i, if i ≠ a then x a else 1) = x a ^ (Fintype.card A-1) := by
    rw [← prod_filter,filter_ne',prod_const,card_erase_of_mem (mem_univ _),card_univ]
  conv_lhs => rhs; rw [prod_comm]
  simp only [hx,hy,prod_pow,pow_two,mul_pow]

theorem pairs_sum (x : A → ℚ) :
    (∑ t ∈ pairs A, x t.1*x t.2) = (∑ i, x i)^2 - ∑ i, x i^2 := by
  rw [pairs_filter,sum_filter,Fintype.sum_prod_type,eq_sub_iff_add_eq,pow_two,sum_mul,
      ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [← sum_filter,filter_ne,pow_two,mul_sum]
  exact sum_erase_add _ _ (mem_univ i)

theorem order_two (hm : 2 ≤ Fintype.card A) {x : A → ℚ} (hx : ∀ i, 0 ≤ x i)
    {v : ℚ} (hv : 0 ≤ v)
    (he : (∑ i, x i)^2 - ∑ i, x i^2 = (pairs A).card*v) :
    (∏ i, x i)^2 ≤ v^Fintype.card A := by
  let f := fun t : A × A => x t.1 * x t.2
  have h : (∑ t : ↥(pairs A), f t) = ∑ _t : ↥(pairs A), v := by
    rw [sum_coe_sort,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
    exact (pairs_sum x).trans he
  have h₀ (t : ↥(pairs A)) : 0 ≤ f t := mul_nonneg (hx _) (hx _)
  have hh := amgm h₀ hv h
  rw [prod_coe_sort,Fintype.card_coe,pairs_count,pow_mul] at hh
  unfold f at hh
  rw [pairs_mul] at hh
  exact le_of_pow_le_pow_left₀ (by omega) (pow_nonneg hv _) hh

end Draws.Stability
