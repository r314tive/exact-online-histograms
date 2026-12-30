import Walk

/-!
Switch from unweighted sums to an arbitrary source p by applying
a symmetric likelihood tilt. All identities use finite sums.
-/
namespace Draws.Conditioned
open Finset Stability
variable {A : Type} [DecidableEq A] [Fintype A] (b : Grade A)

def invariant := ∀ k (z : Counts A) (σ : Equiv.Perm A),
  b.inc k (fun i => z (σ i)) = b.inc k z

def score (φ : ℚ → ℚ) : Prize A := fun t _ => φ t

theorem relabel (hi : invariant b) (p : A → ℚ) (φ : ℚ → ℚ) (k : ℕ) (z : Counts A)
    (t : ℚ) (σ : Equiv.Perm A) :
    walk b (label p σ) (score φ) k (fun i => z (σ i)) t = walk b p (score φ) k z t := by
  induction k generalizing z t with
  | zero =>
    simp only [walk,score,hi 0 z σ,covered,Equiv.prod_comp σ z]
  | succ k ih =>
    have h (i : A) : bump (fun a => z (σ a)) i = fun a => bump z (σ i) (σ a) := by
      funext a; simp [bump,σ.injective.eq_iff]
    rw [walk,walk,hi]
    refine Eq.trans ?_ (Equiv.sum_comp σ
      (fun a => p a * walk b p (score φ) k (bump z a) (t + b.inc (k+1) z)))
    apply sum_congr rfl
    intro i _
    rw [h,ih]; rfl

theorem count_fair [Nonempty A] (f : Prize A) (k : ℕ) (z : Counts A) (t : ℚ) :
    walk b (fun _ => 1) f k z t = (Fintype.card A:ℚ)^k * walk b (fair A ℚ) f k z t := by
  induction k generalizing z t with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ k ih =>
    rw [walk,walk,mul_sum]
    apply sum_congr rfl
    intro i _
    have hc : (0:ℚ)<Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    rw [one_mul,ih,pow_succ,fair,mul_assoc _ (Fintype.card A:ℚ),
        ← mul_assoc (Fintype.card A:ℚ),mul_div_cancel₀ _ hc.ne',one_mul]

variable [Fintype (Equiv.Perm A)]

theorem change_law (p : A → ℚ) (f : Prize A) (k : ℕ) (z : Counts A) (t : ℚ) :
    walk b (fun _ => 1) (both f (fun _ x => -tilt p x)) k z t =
      -∑ σ : Equiv.Perm A, likelihood (label p σ) z * walk b (label p σ) f k z t := by
  induction k generalizing z t with
  | zero =>
    simp only [walk,both,tilt,← sum_mul]
    ring
  | succ k ih =>
    rw [walk]
    simp only [one_mul,ih,likelihood_bump,sum_neg_distrib,mul_assoc]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro σ _
    rw [walk,mul_sum]

theorem unlabel (hi : invariant b) (p : A → ℚ) (φ : ℚ → ℚ) (k : ℕ) :
    walk b (fun _ => 1) (both (score φ) (fun _ x => -tilt p x)) k 0 0 =
      -(Fintype.card (Equiv.Perm A):ℚ) * walk b p (score φ) k 0 0 := by
  have he (σ : Equiv.Perm A) :
      likelihood (label p σ) (0 : Counts A) * walk b (label p σ) (score φ) k 0 0 =
        walk b p (score φ) k 0 0 := by
    have hu : likelihood (label p σ) (0 : Counts A) = 1 := by simp [likelihood]
    rw [hu,one_mul]
    exact relabel b hi p φ k 0 0 σ
  rw [change_law,sum_congr rfl (fun σ _ => he σ),sum_const,card_univ,nsmul_eq_mul,neg_mul]

end Draws.Conditioned
