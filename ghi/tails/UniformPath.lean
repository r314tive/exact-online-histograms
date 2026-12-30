import TraceOrder

/-!
A finite Robin Hood transformation toward the constant input law.
At the last unequal pair, all other letters have positive probability.
-/
namespace Draws.Path
open Finset
variable {A B : Type} [DecidableEq A] [Fintype A] [Nonempty A] [Preorder B]
  {i j : A} {p q : A → ℚ}

omit [Nonempty A] in
theorem reduce_pair {u : ℚ} (hu : 0 < u) (hp : ∀ a, 0 ≤ p a)
    (hi : u < p i) (hj : p j < u) :
    ∃ q, Squeeze i j p q ∧ (∑ a, q a) = ∑ a, p a ∧ (off q u).card < (off p u).card := by
  have hn : i ≠ j := by rintro rfl; exact not_lt.mpr hi.le hj
  let δ := min (p i-u) (u-p j)
  have he : 0 < δ := lt_min (sub_pos.mpr hi) (sub_pos.mpr hj)
  have h₁ : δ ≤ p i-u := min_le_left _ _
  have h₂ : δ ≤ u-p j := min_le_right _ _
  let q := fun a => p a - (if a = i then δ else 0) + (if a = j then δ else 0)
  have qi : q i = p i-δ := by simp [q,hn]
  have qj : q j = p j+δ := by simp [q,hn.symm]
  have hr (a : A) (ha : a ≠ i) (hb : a ≠ j) : p a = q a := by simp [q,ha,hb]
  have hq : ∀ a, 0 ≤ q a := by
    intro a
    by_cases hai : a = i
    · subst a; linarith
    by_cases haj : a = j
    · subst a; linarith [hp j]
    rw [← hr a hai haj];exact hp a
  refine ⟨q,⟨hn,hr,by linarith,by linarith,by linarith,hp,hq,by linarith⟩,?_,?_⟩
  · simp only [q,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sub_add_cancel]
  · apply card_lt_card
    refine ⟨?_,?_⟩
    · intro a ha
      simp only [off,mem_filter,mem_univ,true_and] at ha ⊢
      by_cases hai : a = i
      · subst a; exact hi.ne'
      by_cases haj : a = j
      · subst a; exact hj.ne
      rwa [hr a hai haj]
    · intro h
      have hni := (mem_filter.mp (h (show i ∈ off p u from mem_filter.mpr ⟨mem_univ i,hi.ne'⟩))).2
      have hnj := (mem_filter.mp (h (show j ∈ off p u from mem_filter.mpr ⟨mem_univ j,hj.ne⟩))).2
      rcases min_choice (p i-u) (u-p j) with hh|hh
      · change δ = p i-u at hh
        exact hni (by linarith)
      · change δ = u-p j at hh
        exact hnj (by linarith)

theorem first_order (b : Observer B) (d : ℕ) (s : B) {p : A → ℚ}
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    valAt b p d 0 s 0 ≤ valAt b (fair A ℚ) d 0 s 0 ∧
    (p ≠ fair A ℚ → possible b (emptyScore b d 0 s) d 0 s (0 : Counts A) →
      valAt b p d 0 s 0 < valAt b (fair A ℚ) d 0 s 0) := by
  by_cases h : p = fair A ℚ
  · subst p
    exact ⟨le_rfl,fun hn => (hn rfl).elim⟩
  let u := 1/(Fintype.card A : ℚ)
  have hu : 0 < u := fair_pos (Classical.arbitrary A)
  obtain ⟨i,j,hi,hj⟩ := straddle (u := u) (hs.trans (fair_mass (A := A) (R := ℚ)).symm) h
  obtain ⟨q,m,hq,hw⟩ := reduce_pair hu hp hi hj
  have sub := first_order b d s m.hq (hq.trans hs)
  have h₀ : Closer i j (0 : Counts A) 0 :=
    ⟨m.diff,fun _ _ _ => rfl,rfl,le_rfl,le_rfl,le_rfl⟩
  have ht := path_order b m h₀ d 0 (le_refl s)
  have hz : (0 : Counts A) i = (0 : Counts A) j := rfl
  simp only [seen,folded_same hz] at ht
  refine ⟨ht.1.trans sub.1,fun _ hw' => ?_⟩
  by_cases k : q = fair A ℚ
  · have ho : floorOpen i j p := by
      intro a ha
      rw [m.same a (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1,k]
      exact fair_pos _
    exact (ht.2 ho rfl hw').trans_le sub.1
  · exact ht.1.trans_lt (sub.2 k hw')
termination_by (off p (1/(Fintype.card A : ℚ))).card
decreasing_by exact hw

end Draws.Path
