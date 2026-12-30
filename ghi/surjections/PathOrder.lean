import PathSymmetry

/-! At fixed discovery set, transferring one repeat towards a lighter
label increases every increasing reward, at any completion horizon. -/
namespace Draws.Conditioned
open Finset Path
variable {A : Type} [DecidableEq A] [Fintype A] [Nonempty A] {s : Finset A}
  {x y : Counts A} {i j : A} {f : Prize A} (b : Grade A)

theorem value_flat (hf : Better f) (hi : i ∈ s) (hj : j ∈ s)
    (h : Closer i j x y) (k : ℕ) {t u : ℚ} (ht : t ≤ u)
    (hk : Fintype.card A ≤ s.card+k) :
    value b f k s x t ≤ value b f k s y u := by
  induction k generalizing s x y t u with
  | zero =>
    rw [value,value]
    exact (hf.high (update_le b _ _ h ht)).trans (hf.flat (fill_closer h))
  | succ k ih =>
    rw [value,value]
    have hc := fraction Fintype.card_pos (card_le_univ s) hk
    have hop : opens (value b f k) s x t ≤ opens (value b f k) s y u := by
      apply center_mono
      intro a ha
      apply ih (mem_insert_of_mem hi) (mem_insert_of_mem hj) h ht
      rw [card_insert_of_not_mem (mem_compl.mp ha)]; omega
    by_cases hw : 0 < s.card ∧ Fintype.card A ≤ s.card+k
    · refine mix_mono hc.1 hc.2 ?_ hop
      apply center_mono
      intro a ha
      have hh := update_le b (k+1) s h ht
      by_cases hai : a=i
      · subst a; exact ih hi hj h.outer hh hw.2
      by_cases haj : a=j
      · subst a
        have h₀ := ih hi hj h.inner hh hw.2
        have he (z : Counts A) (v : ℚ) :
            value b f k s (bump z (inLetter i j z)) v = value b f k s (bump z j) v := by
          unfold inLetter;split
          · next hy => exact sym_tie b hf.sym hi hj hy _ _
          · rfl
        rwa [he,he] at h₀
      · exact ih hi hj (h.elsewhere hai haj) hh hw.2
    · simpa only [mixture,no_repeat hw,zero_mul,sub_zero,one_mul,zero_add] using hop

omit [Fintype A] [Nonempty A] in
theorem lighter (h : x j < x i) : Closer i j (bump x i) (bump x j) := by
  have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  refine ⟨hn,fun a b c => by simp [bump,b,c],?_,?_,?_,?_⟩ <;> simp [bump,hn,hn.symm] <;> omega

theorem choose_flat (hf : Better f) (hi : i ∈ s) (hj : j ∈ s) (h : x j ≤ x i)
    (k : ℕ) (t : ℚ) (hk : Fintype.card A ≤ s.card+k) :
    value b f k s (bump x i) t ≤ value b f k s (bump x j) t := by
  rcases h.eq_or_lt with he|hl
  · exact (sym_tie b hf.sym hi hj he.symm _ _).le
  · exact value_flat b hf hi hj (lighter hl) k le_rfl hk

theorem same_direction {g : Prize A} (hf : Better f) (hg : Better g) (k : ℕ)
    (s : Finset A) (x : Counts A) (t : ℚ) (hk : Fintype.card A ≤ s.card+k) :
    aligned s (fun i => value b f k s (bump x i) t) (fun i => value b g k s (bump x i) t) := by
  intro i hi j hj
  rcases le_total (x i) (x j) with h|h
  · exact mul_nonneg (sub_nonneg.mpr (choose_flat b hf hj hi h k t hk))
      (sub_nonneg.mpr (choose_flat b hg hj hi h k t hk))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (choose_flat b hf hi hj h k t hk))
      (sub_nonpos.mpr (choose_flat b hg hi hj h k t hk))

end Draws.Conditioned
