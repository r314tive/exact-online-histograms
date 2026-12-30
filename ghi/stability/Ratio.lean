import Occupancy

/-!
Comparison after stripping off the probability of one occurrence of every
symbol. A separate terminal payoff suffices for the residual sample.
-/
namespace Draws.Stability
open Finset Path
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {x y : Counts A}
  {i j : A} {p q : A → ℚ}

theorem peak_flip (i j : A) (x : Counts A) : peak (flipAt i j x) = peak x := by
  refine le_antisymm (peak_le fun a => below x (Equiv.swap i j a)) ?_
  apply peak_le
  intro a
  simpa only [flipAt,Equiv.swap_apply_self] using below (flipAt i j x) (Equiv.swap i j a)

omit [DecidableEq A] in
theorem peak_order (h : Closer i j x y) : peak y ≤ peak x := by
  apply peak_le
  intro a
  by_cases hi : a=i
  · subst a; exact h.large.trans (below x i)
  by_cases hj : a=j
  · subst a; exact h.right.trans (h.large.trans (below x i))
  rw [← h.same a hi hj]; exact below x a

theorem at_end (hi : 0 < p i) (hj : 0 ≤ p j) (x : Counts A) :
    folded i j p reduced x = reduced x := by
  simp only [folded,reduced,peak_flip,← add_mul]
  exact mul_div_cancel_left₀ _ (norm_pos hi hj _).ne'

theorem reciprocal_order (m : Squeeze i j p q) (h : Closer i j x y) (n : ℕ) :
    folded i j p (mean p n reduced) x ≤ folded i j q (mean q n reduced) y := by
  induction n generalizing x y with
  | zero =>
    simp only [mean,at_end m.pos (m.hp j),at_end m.positive (m.hq j),reduced]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (add_le_add_right (Nat.cast_le.mpr (peak_order h)) _)
  | succ n ih =>
    rw [mean,mean,fold_step m.diff m.pos (m.hp j) h.left,
        fold_step m.diff m.positive (m.hq j) h.right]
    exact (match_step (f := folded i j p (mean p n reduced))
      (g := folded i j q (mean q n reduced)) m h
      (fun a ha => ih (h.elsewhere (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1))
      (ih h.outer) (ih h.inner) (ih h.cross)).1

theorem reciprocal_max (n : ℕ) {p : A → ℚ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    mean p n reduced 0 ≤ mean (fair A ℚ) n reduced 0 := by
  by_cases h : p = fair A ℚ
  · subst p; exact le_rfl
  let u := 1/(Fintype.card A : ℚ)
  have hu : 0 < u := fair_pos (Classical.arbitrary A)
  obtain ⟨i,j,hi,hj⟩ := straddle (u := u) (hs.trans (fair_mass (A := A) (R := ℚ)).symm) h
  obtain ⟨q,m,hq,hw⟩ := reduce_pair hu hp hi hj
  have sub := reciprocal_max n m.hq (hq.trans hs)
  have h₀ : Closer i j (0 : Counts A) 0 :=
    ⟨m.diff,fun _ _ _ => rfl,rfl,le_rfl,le_rfl,le_rfl⟩
  have ht := reciprocal_order m h₀ n
  have hz : (0 : Counts A) i = (0 : Counts A) j := rfl
  rw [folded_same hz,folded_same hz] at ht
  exact ht.trans sub
termination_by (off p (1/(Fintype.card A : ℚ))).card
decreasing_by exact hw

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem nn_product (s : Finset A) (hp : ∀ a, 0 ≤ p a) : 0 ≤ ∏ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [prod_insert h]; exact mul_nonneg (hp a) ih

theorem rise_nn (n k : ℕ) : 0 ≤ rise n k := by
  induction k with
  | zero => rw [rise]; exact zero_le_one
  | succ k ih => rw [rise]; exact mul_nonneg (by positivity) ih

def factor (p : A → ℚ) := (∏ i, p i) / ∏ i, fair A ℚ i

omit [DecidableEq A] in
theorem product_fair : 0 < ∏ i, fair A ℚ i := by
  unfold fair
  rw [prod_const]
  exact pow_pos (fair_pos (A := A) (R := ℚ) (Classical.arbitrary A)) _

theorem layer_ratio (hm : 2 ≤ Fintype.card A) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (n : ℕ) : part p n ≤ factor p * part (fair A ℚ) n := by
  by_cases hn : n < Fintype.card A
  · simp [part,hn]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
  rw [Nat.add_comm] at *
  simp only [part,if_neg hn,occupancy hm,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left (reciprocal_max k hp hs)
    (mul_nonneg (rise_nn _ _) (nn_product univ hp)))
  apply le_of_eq
  have h : factor p * (∏ i, fair A ℚ i) = ∏ i, p i :=
    div_mul_cancel₀ _ product_fair.ne'
  rw [← h]
  ring

theorem product_bound (hm : 2 ≤ Fintype.card A) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (d : ℕ) : envelope p d ≤ factor p * envelope (fair A ℚ) d := by
  rw [envelope,envelope,mul_sum]
  exact sum_le_sum fun n _ => layer_ratio hm hp hs n

end Draws.Stability
