import Regret

/-!
Sharp global quadratic reduction in the input law. The coefficient is
optimal over the entire simplex, including sources concentrated on one
symbol. This says nothing about first-order variation of a particular
implementation parameter.
-/
namespace Draws.Stability
open Finset CF6753
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {p : A → ℚ}

theorem nonnegative (hp : ∀ a, 0 ≤ p a) (d : ℕ) : 0 ≤ envelope p d := by
  have hh (n : ℕ) (x : Counts A) : 0 ≤ mean p n (reward A ℚ) x := by
    induction n generalizing x with
    | zero => exact Nat.cast_nonneg _
    | succ n ih => exact sum_nonneg fun a _ => mul_nonneg (hp a) (ih _)
  apply sum_nonneg
  intro n _
  unfold part
  split
  · exact le_rfl
  · exact div_nonneg (hh _ _) (Nat.cast_nonneg _)

theorem quadratic (hm : 2 ≤ Fintype.card A) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (d : ℕ) :
    envelope p d ≤ (1-(Fintype.card A:ℚ)/((Fintype.card A:ℚ)-1)*distance p) *
      envelope (fair A ℚ) d := by
  rw [← diversity_eq hm hs]
  apply le_trans (product_bound hm hp hs d)
  exact mul_le_mul_of_nonneg_right (factor_le hm hp hs)
    (nonnegative (fun i => (fair_pos i).le) d)

def spike (i : A) (j : A) : ℚ := if i=j then 1 else 0

omit [Fintype A] [Nonempty A] in
theorem spike_nn (i j : A) : 0 ≤ spike i j := by
  unfold spike; split <;> simp

omit [Nonempty A] in
theorem spike_mass (i : A) : ∑ a, spike i a = 1 := by
  simp [spike]

omit [Nonempty A] in
theorem spike_diversity (i : A) : diversity (spike i) = 0 := by
  have hh (j : A) : (spike i j)^2 = spike i j := by
    unfold spike; split <;> simp
  simp only [diversity,hh,spike_mass,sub_self,mul_zero,zero_div]

theorem spike_value (hm : 2 ≤ Fintype.card A) (i : A) (d : ℕ) :
    envelope (spike i) d = 0 := by
  have h := quadratic hm (spike_nn i) (spike_mass i) d
  rw [← diversity_eq hm (spike_mass i),spike_diversity,zero_mul] at h
  exact le_antisymm h (nonnegative (spike_nn i) _)

theorem uniform_pos (hm : 2 ≤ Fintype.card A) {d : ℕ} (hd : Fintype.card A < d) :
    0 < envelope (fair A ℚ) d := by
  let i := Classical.arbitrary A
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hm i
  have hn : spike i ≠ fair A ℚ := by
    intro hh
    have hz : spike i j = 0 := if_neg hj.symm
    rw [hh] at hz
    exact (fair_pos _).ne hz.symm
  rw [← spike_value hm i d]
  exact strict_upper (spike_nn _) (spike_mass _) hd hn

def slopes (A : Type) [Fintype A] [Nonempty A] [DecidableEq A] (d : ℕ) : Set ℚ :=
  {c | ∀ p : A → ℚ, (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
         envelope p d ≤ (1-c*distance p)*envelope (fair A ℚ) d}

theorem best_slope (hm : 2 ≤ Fintype.card A) {d : ℕ} (hd : Fintype.card A < d) :
    IsGreatest (slopes A d) ((Fintype.card A:ℚ)/((Fintype.card A:ℚ)-1)) := by
  refine ⟨fun _ hp hs => quadratic hm hp hs d,?_⟩
  intro c hc
  let i := Classical.arbitrary A
  have hh := hc (spike i) (spike_nn i) (spike_mass i)
  rw [spike_value hm] at hh
  have ht := nonneg_of_mul_nonneg_left hh (uniform_pos hm hd)
  have he := (diversity_eq hm (spike_mass i)).symm.trans (spike_diversity i)
  have hs : 0 < distance (spike i) := by
    have hn : 0 < (Fintype.card A:ℚ)/((Fintype.card A:ℚ)-1) :=
      div_pos (Nat.cast_pos.mpr Fintype.card_pos) (denom hm)
    exact pos_of_mul_pos_right (show 0 <
      (Fintype.card A:ℚ)/((Fintype.card A:ℚ)-1)*distance (spike i) by linarith) hn.le
  exact le_of_mul_le_mul_right (by linarith) hs

variable {S : Type} [Fintype S] {q : Policy (Fin 5) (Box 5 5) S}

theorem quadratic15 {p : Fin 5 → ℚ} {a : ℚ} (ha : 0 ≤ a)
    (hp : ∀ i, a ≤ p i) (hs : ∑ i, p i = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) :
    (5/4)*distance p*(3035774897 / 47607421875) +
      a^14 * Minimax.worst (boxLaw 5 5) 15 q ≤
      expected p 15 q.cost - 889525386037219 / 87978515625000 := by
  have h := control15 ha hp hs hl he
  have hh := factor_le (by decide : 2 ≤ Fintype.card (Fin 5)) (fun i => ha.trans (hp i)) hs
  rw [factor_formula,diversity_eq (by decide) hs,Fintype.card_fin] at hh
  norm_num at hh
  linarith

def policySlopes (m d : ℕ) [NeZero m] : Set ℚ :=
  {c | ∀ (T : Type) [Fintype T] (r : Policy (Fin m) (Box m m) T),
    r.legal → r.exactThrough (boxLaw m m) d → ∀ p : Fin m → ℚ,
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    expected p d (economy r) ≤ (1-c*distance p)*envelope (fair (Fin m) ℚ) d}

theorem slope_sets {m d : ℕ} [NeZero m] (hm : 2 ≤ m)
    (attain : IsLeast (Minimax.achieved (boxLaw m m) d) 0) :
    policySlopes m d = slopes (Fin m) d := by
  ext c
  constructor
  · intro hc p hp hs
    obtain ⟨T,ft,r,hl,he,hz⟩ := attain.1
    letI := ft
    rw [← expected_tight hm hp hl he hz]
    exact hc T r hl he p hp hs
  · intro hc T ft r hl he p hp hs
    exact (upper_policy hm hp hl he).trans (hc p hp hs)

theorem best_slope15 (attain : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0) :
    IsGreatest (policySlopes 5 15) (5/4) := by
  rw [slope_sets (by decide) attain]
  have h := best_slope (by decide : 2 ≤ Fintype.card (Fin 5)) (by decide : Fintype.card (Fin 5)<15)
  norm_num at h
  exact h

end Draws.Stability
