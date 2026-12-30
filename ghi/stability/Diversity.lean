import PairProduct

/-!
The collision probability of the source determines a simple bound on
the ratio of expected gains. Its linear coefficient is globally sharp.
-/
namespace Draws.Stability
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {p : A → ℚ}

def normalized (p : A → ℚ) (a : A) := (Fintype.card A:ℚ)*p a

def diversity (p : A → ℚ) :=
  (Fintype.card A:ℚ) * (1 - ∑ a, p a ^ 2) / ((Fintype.card A:ℚ)-1)

def distance (p : A → ℚ) := ∑ a, (p a - fair A ℚ a)^2

omit [DecidableEq A] [Nonempty A] in
theorem factor_formula (p : A → ℚ) :
    factor p = (Fintype.card A:ℚ) ^ Fintype.card A * (∏ i, p i) := by
  simp only [factor,fair,prod_const,card_univ,one_div,inv_pow,div_inv_eq_mul,mul_comm]

omit [DecidableEq A] [Nonempty A] in
theorem prod_normalized (p : A → ℚ) : (∏ a, normalized p a) = factor p := by
  rw [factor_formula]
  simp only [normalized,prod_mul_distrib,prod_const,card_univ]

omit [DecidableEq A] [Nonempty A] in
theorem sum_normalized (hs : ∑ a, p a = 1) : ∑ a, normalized p a = (Fintype.card A : ℚ) := by
  simp only [normalized,← mul_sum,hs,mul_one]

omit [DecidableEq A] in
theorem square_distance (hs : ∑ a, p a = 1) :
    distance p = (∑ a, p a^2) - 1/(Fintype.card A:ℚ) := by
  have hn : (Fintype.card A:ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [distance,fair,sub_sq,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,← mul_sum,hs,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

omit [DecidableEq A] [Nonempty A] in
theorem denom (hm : 2 ≤ Fintype.card A) : 0 < (Fintype.card A:ℚ)-1 := by
  exact sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card A from hm))

omit [DecidableEq A] in
theorem diversity_eq (hm : 2 ≤ Fintype.card A) (hs : ∑ a, p a = 1) :
    diversity p = 1 - (Fintype.card A:ℚ)/((Fintype.card A:ℚ)-1)*distance p := by
  rw [square_distance hs,diversity]
  have hn : (Fintype.card A:ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hu := (denom hm).ne'
  field_simp
  ring

omit [DecidableEq A] in
theorem diversity_le (hm : 2 ≤ Fintype.card A) (hs : ∑ a, p a = 1) : diversity p ≤ 1 := by
  rw [diversity_eq hm hs]
  apply sub_le_self
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (denom hm).le)
    (sum_nonneg fun _ _ => sq_nonneg _)

omit [Nonempty A] in
theorem diversity_nn (hm : 2 ≤ Fintype.card A) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) : 0 ≤ diversity p := by
  have hh := pairs_sum p
  rw [hs,one_pow] at hh
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    ((sum_nonneg fun _ _ => mul_nonneg (hp _) (hp _)).trans_eq hh)) (denom hm).le

omit [Nonempty A] in
theorem diversity_pairs (hm : 2 ≤ Fintype.card A) (hs : ∑ a, p a = 1) :
    (∑ i, normalized p i)^2 - ∑ i, normalized p i^2 = (pairs A).card * diversity p := by
  rw [sum_normalized hs,pairs_count,diversity,Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card A),Nat.cast_one]
  simp only [normalized,mul_pow,← mul_sum]
  have hu := (denom hm).ne'
  field_simp
  ring

omit [Nonempty A] in
theorem factor_sq (hm : 2 ≤ Fintype.card A) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) : factor p^2 ≤ diversity p ^ Fintype.card A := by
  rw [← prod_normalized]
  exact order_two hm (fun a => mul_nonneg (Nat.cast_nonneg _) (hp a))
    (diversity_nn hm hp hs) (diversity_pairs hm hs)

theorem factor_le (hm : 2 ≤ Fintype.card A) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) : factor p ≤ diversity p := by
  have hn := diversity_nn hm hp hs
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) hn
    ((factor_sq hm hp hs).trans (pow_le_pow_of_le_one hn (diversity_le hm hs) hm))

end Draws.Stability
