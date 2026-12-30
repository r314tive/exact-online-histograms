import Correction

/-!
Occupation event after m+n letters. Marking one occurrence of every
symbol leaves a weight equal to the inverse product of one plus the
residual counts. Its direction of Schur comparison is the reverse of
the inverse maximum used for mean savings.
-/
namespace Draws.Stability
open Finset Path
variable {A : Type} [Fintype A] [DecidableEq A] {x y : Counts A} {i j : A} {p q : A → ℚ}

def covered (x : Counts A) : ℚ := if ∏ i, x i = 0 then 0 else 1

def reciprocal (x : Counts A) : ℚ := 1 / (∏ i, (x i:ℚ))

def volume (x : Counts A) := ∏ i, (x i + 1)

def residual (x : Counts A) : ℚ := 1 / (volume x:ℚ)

theorem covered_eq (A : Type) [Fintype A] [DecidableEq A] :
    (covered : Pay A ℚ) = marked univ reciprocal := by
  funext x
  simp only [covered,marked,reciprocal,← Nat.cast_prod,mul_one_div]
  split
  · next h => simp [h]
  · next h => exact (div_self (Nat.cast_ne_zero.mpr h)).symm

theorem residual_mean (p : A → ℚ) (n : ℕ) (x : Counts A) :
    mean p n reciprocal (fun a => x a+1) = mean p n residual x := by
  induction n generalizing x with
  | zero => simp [mean,reciprocal,residual,volume,Nat.cast_prod]
  | succ n ih =>
    rw [mean,mean]
    apply sum_congr rfl
    intro i _
    have hb : bump (fun a => x a+1) i = (fun a => bump x i a + 1) := by
      funext a
      exact Nat.add_right_comm _ _ _
    rw [hb,ih]

theorem coverage (p : A → ℚ) (n : ℕ) :
    mean p (n+Fintype.card A) covered 0 =
      rise n (Fintype.card A) * (∏ i, p i) * mean p n residual 0 := by
  have hh : advance (0 : Counts A) univ = (fun a => (0 : Counts A) a + 1) := by
    funext a; simp [advance]
  rw [covered_eq,← card_univ,all_marks p _ n univ 0 (fun _ _ => rfl),hh,residual_mean]

omit [DecidableEq A] in
theorem volume_low (x : Counts A) : (∑ i, x i)+1 ≤ volume x := by
  classical
  have hh (s : Finset A) : (∑ i ∈ s, x i)+1 ≤ ∏ i ∈ s, (x i+1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s hi ih =>
      rw [prod_insert hi,sum_insert hi]
      refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
  exact hh univ

theorem volume_flip (x : Counts A) (i j : A) : volume (flipAt i j x) = volume x :=
  Equiv.prod_comp (Equiv.swap i j) (fun a => x a+1)

theorem volume_order (h : Closer i j x y) : volume x ≤ volume y := by
  have h₁ : Closer i j (fun a => x a+1) (fun a => y a+1) :=
    ⟨h.diff,fun a b c => congrArg (·+1) (h.same a b c),
      by have := h.total; omega, Nat.succ_le_succ h.left, Nat.succ_le_succ h.right,
      Nat.succ_le_succ h.large⟩
  have hh : (∏ k ∈ others i j, (x k+1)) = ∏ k ∈ others i j, (y k+1) :=
    prod_congr rfl fun k hk => congrArg (·+1)
      (h.same k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1)
  unfold volume
  rw [isolate univ _ _ h.diff (fun a => x a+1),isolate univ _ _ h.diff (fun a => y a+1)]
  simp only [mem_univ,if_true]
  unfold others at hh
  rw [hh]
  exact Nat.mul_le_mul_right _ h₁.product

omit [DecidableEq A] in
theorem residual_le (h : volume x ≤ volume y) : residual y ≤ residual x :=
  div_le_div_of_nonneg_left zero_le_one
    (Nat.cast_pos.mpr ((Nat.succ_pos _).trans_le (volume_low x))) (Nat.cast_le.mpr h)

theorem reverse_end (hi : 0 < p i) (hj : 0 ≤ p j) (x : Counts A) :
    folded i j p (fun y => -residual y) x = -residual x := by
  simp only [folded,residual,volume_flip,← add_mul]
  exact mul_div_cancel_left₀ _ (norm_pos hi hj _).ne'

theorem cov_order (m : Squeeze i j p q) (h : Closer i j x y) (n : ℕ) :
    folded i j p (mean p n (fun v => -residual v)) x ≤
    folded i j q (mean q n (fun v => -residual v)) y := by
  induction n generalizing x y with
  | zero =>
    simp only [mean,reverse_end m.pos (m.hp j),reverse_end m.positive (m.hq j)]
    exact neg_le_neg (residual_le (volume_order h))
  | succ n ih =>
    rw [mean,mean,fold_step m.diff m.pos (m.hp j) h.left,
        fold_step m.diff m.positive (m.hq j) h.right]
    exact (match_step (f := folded i j p (mean p n (fun v => -residual v)))
      (g := folded i j q (mean q n (fun v => -residual v))) m h
      (fun a ha => ih (h.elsewhere (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1))
      (ih h.outer) (ih h.inner) (ih h.cross)).1

theorem signed (p : A → ℚ) (n : ℕ) (x : Counts A) :
    mean p n (fun v => -residual v) x = -mean p n residual x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [mean,step,ih,mul_neg,sum_neg_distrib]

variable [Nonempty A]

theorem residual_min (n : ℕ) {p : A → ℚ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    mean (fair A ℚ) n residual 0 ≤ mean p n residual 0 := by
  by_cases h : p = fair A ℚ
  · subst p; exact le_rfl
  let u := 1/(Fintype.card A : ℚ)
  have hu : 0 < u := fair_pos (Classical.arbitrary A)
  obtain ⟨i,j,hi,hj⟩ := straddle (u := u) (hs.trans (fair_mass (A := A) (R := ℚ)).symm) h
  obtain ⟨q,m,hq,hw⟩ := reduce_pair hu hp hi hj
  have sub := residual_min n m.hq (hq.trans hs)
  have h₀ : Closer i j (0 : Counts A) 0 :=
    ⟨m.diff,fun _ _ _ => rfl,rfl,le_rfl,le_rfl,le_rfl⟩
  have ht := cov_order m h₀ n
  have hz : (0 : Counts A) i = (0 : Counts A) j := rfl
  rw [folded_same hz,folded_same hz,signed,signed,neg_le_neg_iff] at ht
  exact sub.trans ht
termination_by (off p (1/(Fintype.card A : ℚ))).card
decreasing_by exact hw

end Draws.Stability
