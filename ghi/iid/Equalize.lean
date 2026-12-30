import PairMove

/-!
A finite sequence of mixtures with transposed copies reaches a constant vector.
No continuity argument or optimizer on a compact domain is needed.
-/
namespace Draws
open Finset
variable {A R : Type} [Fintype A] [DecidableEq A] [Field R]
  [LinearOrder R] [IsStrictOrderedRing R]
variable {p : A → R} {u : R} {f : Pay A R}

def off (p : A → R) (u : R) : Finset A := univ.filter (fun a => p a ≠ u)

omit [DecidableEq A] in
theorem straddle (hs : ∑ a, p a = ∑ _a : A, u) (hne : p ≠ fun _ => u) :
    ∃ i j, u < p i ∧ p j < u := by
  have hn : ∃ a, p a ≠ u := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  obtain ⟨a,ha⟩ := hn
  have hlo : ∃ i, u < p i := by
    by_contra h
    push_neg at h
    exact hs.not_lt (sum_lt_sum (fun b _ => h b) ⟨a,mem_univ _,lt_of_le_of_ne (h a) ha⟩)
  have hhi : ∃ j, p j < u := by
    by_contra h
    push_neg at h
    exact hs.symm.not_lt (sum_lt_sum (fun b _ => h b) ⟨a,mem_univ _,lt_of_le_of_ne (h a) ha.symm⟩)
  exact ⟨hlo.choose,hhi.choose,hlo.choose_spec,hhi.choose_spec⟩

omit [Fintype A] in
theorem fix_first {i j : A} (hi : u < p i) (hj : p j < u) :
    ∃ t : R, 0 < t ∧ t < 1 ∧ mix p (flipAt i j p) t i = u := by
  have hd := sub_pos.mpr (hj.trans hi)
  refine ⟨(p i-u)/(p i-p j),div_pos (sub_pos.mpr hi) hd,?_,?_⟩
  · rw [div_lt_iff₀ hd,one_mul]
    exact sub_lt_sub_left hj _
  · simp only [mix,flipAt,Equiv.swap_apply_left]
    have h := div_mul_cancel₀ (p i-u) hd.ne'
    linarith

omit [Fintype A] [LinearOrder R] [IsStrictOrderedRing R] in
theorem elsewhere {i j a : A} (hi : a ≠ i) (hj : a ≠ j) (p : A → R) (t : R) :
    mix p (flipAt i j p) t a = p a := by
  simp only [mix,flipAt,Equiv.swap_apply_of_ne_of_ne hi hj]
  ring

omit [IsStrictOrderedRing R] in
theorem shrink {i j : A} {t : R} (hi : u < p i) (hj : p j < u)
    (ht : mix p (flipAt i j p) t i = u) :
    (off (mix p (flipAt i j p) t) u).card < (off p u).card := by
  apply card_lt_card
  constructor
  · intro a ha
    simp only [off,mem_filter,mem_univ,true_and] at *
    by_cases h : a = i
    · exact h.symm ▸ hi.ne'
    by_cases k : a = j
    · exact k.symm ▸ hj.ne
    rwa [elsewhere h k] at ha
  · intro h
    have hm := h (show i ∈ off p u from mem_filter.mpr ⟨mem_univ i,hi.ne'⟩)
    exact (mem_filter.mp hm).2 ht

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mass (p : A → R) (i j : A) (t : R) :
    ∑ a, mix p (flipAt i j p) t a = ∑ a, p a := by
  simp only [mix,flipAt,sum_add_distrib,← mul_sum,Equiv.sum_comp]
  ring

theorem uniform_max {p : A → R} (hf : Symmetric f) (hc : PairConcave f)
    (hp : ∀ a, 0 ≤ p a) (hu : 0 < u) (hs : ∑ a, p a = ∑ _a : A, u) :
    (∀ n, mean p n f 0 ≤ mean (fun _ => u) n f 0) ∧
    (CoverBend f → p ≠ (fun _ => u) →
      mean p (Fintype.card A) f 0 < mean (fun _ => u) (Fintype.card A) f 0) := by
  by_cases h : p = fun _ => u
  · subst p
    exact ⟨fun _ => le_rfl,fun _ hn => (hn rfl).elim⟩
  obtain ⟨i,j,hi,hj⟩ := straddle hs h
  have hij : i ≠ j := by rintro rfl; exact not_lt.mpr hi.le hj
  obtain ⟨t,ht,ht',he⟩ := fix_first hi hj
  let q := mix p (flipAt i j p) t
  have hq : ∀ a, 0 ≤ q a := fun a =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) (hp a)) (mul_nonneg ht.le (hp _))
  have hs' : ∑ a, q a = ∑ _a : A, u := (mass _ _ _ _).trans hs
  have hlt : (off q u).card < (off p u).card := shrink hi hj he
  have hh := uniform_max hf hc hq hu hs'
  have hm (n : ℕ) : mean p n f 0 ≤ mean q n f 0 :=
    smooth hij hf hc hp ht.le ht'.le n
  refine ⟨fun n => (hm n).trans (hh.1 n),?_⟩
  intro hb _
  by_cases k : q = fun _ => u
  · have ho : ∀ a ∈ others i j, 0 < p a := by
      intro a ha
      simp only [others,mem_erase] at ha
      have ha' : p a = u := (elsewhere ha.2.1 ha.1 p t).symm.trans (congrFun k a)
      exact ha'.symm ▸ hu
    exact (strict_smooth hij hf hc hb hp (hj.trans hi).ne' ho ht ht').trans_le (hh.1 _)
  · exact (hm _).trans_lt (hh.2 hb k)
termination_by (off p u).card
decreasing_by exact hlt

end Draws
