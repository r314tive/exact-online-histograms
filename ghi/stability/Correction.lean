import SharpControl

/-!
The second residual draw detects every departure from the uniform
distribution. It supplies a strict correction to the marked-product
bound on all longer horizons.
-/
namespace Draws.Stability
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {p : A → ℚ}

theorem two_draws (i j : A) : reduced (bump (bump 0 i) j) =
    1/2 - (if i=j then 1/6 else 0) := by
  by_cases h : i=j
  · subst j
    have hh : peak (bump (bump 0 i) i) = 2 := by
      apply le_antisymm (peak_le ?_)
      · exact le_trans (by simp [bump] : 2 ≤ bump (bump 0 i) i i) (below _ _)
      intro a
      by_cases ha : a=i <;> simp [bump,ha]
    simp only [reduced,hh,if_pos rfl]; norm_num
  have hh : peak (bump (bump 0 i) j) = 1 := by
    apply le_antisymm (peak_le ?_)
    · exact le_trans (by simp [bump,h] : 1 ≤ bump (bump 0 i) j i) (below _ _)
    intro a
    by_cases ha : a=i
    · subst a; simp [bump,h]
    by_cases hb : a=j <;> simp [bump,ha,hb,Ne.symm h]
  simp only [reduced,hh,if_neg h]; norm_num

theorem two_mean (hs : ∑ a, p a = 1) :
    mean p 2 reduced 0 = 1/2 - (∑ i, p i^2)/6 := by
  have hh (i : A) : step p reduced (bump 0 i) = 1/2 - p i*(1/6) := by
    simp only [step,two_draws,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul,
               mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  change step p (step p reduced) 0 = _
  rw [step]
  simp only [hh,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul,← mul_assoc,← pow_two]
  ring

theorem two_loss (hs : ∑ a, p a = 1) :
    mean (fair A ℚ) 2 reduced 0 - mean p 2 reduced 0 = distance p / 6 := by
  have h := square_distance (A := A) (p := fair A ℚ) fair_mass
  have he : distance (fair A ℚ) = 0 := by simp [distance]
  rw [he] at h
  rw [two_mean hs,two_mean fair_mass,square_distance hs]
  linarith

def correction (p : A → ℚ) := rise 2 (Fintype.card A) * (∏ i, p i) * (distance p / 6) /
  (((2+Fintype.card A+1).choose (Fintype.card A)) : ℚ)

theorem layer_loss (hm : 2 ≤ Fintype.card A) (hs : ∑ a, p a = 1) :
    factor p * part (fair A ℚ) (2+Fintype.card A) - part p (2+Fintype.card A) =
      correction p := by
  have hn : ¬2 + Fintype.card A < Fintype.card A := by omega
  have h : factor p * (∏ i, fair A ℚ i) = ∏ i, p i :=
    div_mul_cancel₀ _ product_fair.ne'
  rw [correction,← two_loss hs]
  simp only [part,if_neg hn,occupancy hm,← mul_div_assoc,← sub_div]
  conv_lhs => lhs; lhs; rw [← mul_assoc,mul_left_comm (factor p),h]
  ring

theorem corrected (hm : 2 ≤ Fintype.card A) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) {d : ℕ} (hd : Fintype.card A+3 ≤ d) :
    envelope p d + correction p ≤ factor p * envelope (fair A ℚ) d := by
  rw [add_comm,← le_sub_iff_add_le,envelope,envelope,mul_sum,← sum_sub_distrib]
  rw [← layer_loss hm hs]
  exact single_le_sum (f := fun n => factor p * part (fair A ℚ) n - part p n)
    (fun n _ => sub_nonneg.mpr (layer_ratio hm hp hs n)) (mem_range.mpr (by omega))

theorem correction5 (p : Fin 5 → ℚ) : correction p = (15/2)*(∏ i, p i)*distance p := by
  have h : rise 2 5 = 2520 := by decide +kernel
  have hc : Nat.choose (2+5+1) 5 = 56 := by decide +kernel
  rw [correction,Fintype.card_fin,h,hc]
  push_cast
  ring

open CF6753

theorem combined15 {S : Type} [Fintype S] {q : Policy (Fin 5) (Box 5 5) S}
    {p : Fin 5 → ℚ} {a : ℚ} (ha : 0 ≤ a) (hp : ∀ i, a ≤ p i) (hs : ∑ i, p i = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) :
    (1 - 3125 * (∏ i, p i)) * (3035774897 / 47607421875) +
      (15/2)*(∏ i, p i)*distance p + a^14 * Minimax.worst (boxLaw 5 5) 15 q ≤
        expected p 15 q.cost - 889525386037219 / 87978515625000 := by
  have h := corrected (by decide : 2 ≤ Fintype.card (Fin 5)) (fun i => ha.trans (hp i)) hs
    (by decide : Fintype.card (Fin 5)+3 ≤ 15)
  have ht := lost (by decide) ha hp hs hl he
  rw [reference_minus hs,Five.baseline15] at ht
  rw [Five.uniform15,factor_formula,Fintype.card_fin,correction5] at h
  norm_num at h ht
  linarith

end Draws.Stability
