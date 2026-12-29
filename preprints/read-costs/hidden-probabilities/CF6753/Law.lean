import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-!
# The required answer law

A sample is a set of positions. Equal letters at distinct positions
remain distinguishable until the histogram is taken. In particular,
`target` is defined without assuming the hypergeometric formula.
-/

namespace CF6753

open Finset

/-- Count each letter on the selected positions. -/
def sampleHist {m : ℕ} (w : List (Fin m)) (s : Finset (Fin w.length)) (a : Fin m) : ℕ :=
  (s.filter fun i => w.get i = a).card

/-- All samples without replacement, including the unique sample at an empty prefix. -/
def samples (m K : ℕ) (w : List (Fin m)) : Finset (Finset (Fin w.length)) :=
  univ.powersetCard (min K w.length)

/-- The finite set of attainable answers. -/
def targetSupport (m K : ℕ) (w : List (Fin m)) : Finset (Fin m → ℕ) :=
  (samples m K w).image (sampleHist w)

/-- Push forward the uniform law on samples to histograms. -/
def target (m K : ℕ) (w : List (Fin m)) (y : Fin m → ℕ) : ℚ :=
  (((samples m K w).filter fun s => sampleHist w s = y).card : ℚ) /
    ((samples m K w).card : ℚ)

theorem sampleHist_sum {m : ℕ} (w : List (Fin m)) (s : Finset (Fin w.length)) :
    ∑ a, sampleHist w s a = s.card := by
  exact (card_eq_sum_card_fiberwise (s := s) (t := univ) (f := w.get)
    (fun _ _ => mem_univ _)).symm

theorem sampleHist_univ {m : ℕ} (w : List (Fin m)) (a : Fin m) :
    sampleHist w univ a = w.count a := by
  exact Fin.card_filter_univ_eq_vector_get_eq_count a (⟨w, rfl⟩ : List.Vector (Fin m) w.length)

theorem samples_card (m K : ℕ) (w : List (Fin m)) :
    (samples m K w).card = w.length.choose (min K w.length) := by
  simp [samples]

theorem samples_card_pos (m K : ℕ) (w : List (Fin m)) : 0 < (samples m K w).card := by
  rw [samples_card]
  exact Nat.choose_pos (min_le_right _ _)

theorem target_nonneg (m K : ℕ) (w : List (Fin m)) (y : Fin m → ℕ) :
    0 ≤ target m K w y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem target_eq_zero_of_not_mem {m K : ℕ} {w : List (Fin m)} {y : Fin m → ℕ}
    (hy : y ∉ targetSupport m K w) : target m K w y = 0 := by
  have he : ((samples m K w).filter fun s => sampleHist w s = y) = ∅ := by
    exact filter_eq_empty_iff.mpr fun s hs he => hy (mem_image.mpr ⟨s, hs, he⟩)
  simp [target, he]

theorem target_pos_iff_mem (m K : ℕ) (w : List (Fin m)) (y : Fin m → ℕ) :
    0 < target m K w y ↔ y ∈ targetSupport m K w := by
  constructor
  · intro h
    by_contra hy
    exact h.ne' (target_eq_zero_of_not_mem hy)
  · intro hy
    obtain ⟨s, hs, he⟩ := mem_image.mp hy
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, he⟩⟩))
      (Nat.cast_pos.mpr (samples_card_pos m K w))

theorem target_support_finite (m K : ℕ) (w : List (Fin m)) :
    {y | target m K w y ≠ 0}.Finite := by
  refine (targetSupport m K w).finite_toSet.subset ?_
  intro y hy
  exact (target_pos_iff_mem m K w y).mp (lt_of_le_of_ne (target_nonneg m K w y) (Ne.symm hy))

theorem target_sum (m K : ℕ) (w : List (Fin m)) :
    ∑ y ∈ targetSupport m K w, target m K w y = 1 := by
  unfold targetSupport target
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_image]
  exact div_self (Nat.cast_ne_zero.mpr (samples_card_pos m K w).ne')

theorem size_of_mem_targetSupport {m K : ℕ} {w : List (Fin m)} {y : Fin m → ℕ}
    (hy : y ∈ targetSupport m K w) : ∑ a, y a = min K w.length := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
  exact (sampleHist_sum w s).trans (mem_powersetCard.mp hs).2

theorem target_mem_box {m K : ℕ} {w : List (Fin m)} {y : Fin m → ℕ}
    (hy : y ∈ targetSupport m K w) : ∀ a, y a ≤ K := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
  intro a
  calc
    sampleHist w s a ≤ s.card := card_filter_le _ _
    _ = min K w.length := (mem_powersetCard.mp hs).2
    _ ≤ K := min_le_left _ _

theorem target_eq_zero_of_size_ne {m K : ℕ} {w : List (Fin m)} {y : Fin m → ℕ}
    (hy : ∑ a, y a ≠ min K w.length) : target m K w y = 0 :=
  target_eq_zero_of_not_mem (fun h => hy (size_of_mem_targetSupport h))

/-- Each prefix of length at most K is sampled in full. -/
theorem target_of_length_le (m K : ℕ) (w : List (Fin m)) (y : Fin m → ℕ)
    (hw : w.length ≤ K) :
    target m K w y = if (fun a => w.count a) = y then 1 else 0 := by
  have hs : samples m K w = {univ} := by
    unfold samples
    rw [min_eq_right hw]
    simpa using powersetCard_self (univ : Finset (Fin w.length))
  have he : sampleHist w univ = fun a => w.count a := funext (sampleHist_univ w)
  by_cases h : (fun a => w.count a) = y <;> simp [target, hs, filter_singleton, he, h]

/-! ## Counting the samples with a fixed histogram -/

section Fibers

variable {m : ℕ} (w : List (Fin m)) (y : Fin m → ℕ)

/-- At letter a choose exactly y a of its positions in the word. -/
private def choices (a : Fin m) : Finset (Finset (Fin w.length)) :=
  (univ.filter fun i => w.get i = a).powersetCard (y a)

/-- The chosen positions for different letters are disjoint, so filtering the
union by a single letter recovers exactly its chosen positions. -/
private theorem filter_choices_union (x : ∀ a, ↥(choices w y a)) (a : Fin m) :
    ((univ.biUnion fun b => (x b).val).filter fun i => w.get i = a) = (x a).val := by
  have letter (b : Fin m) (i : Fin w.length) (hi : i ∈ (x b).val) : w.get i = b :=
    (mem_filter.mp ((mem_powersetCard.mp (x b).property).1 hi)).2
  ext i
  constructor
  · intro hi
    obtain ⟨hu, ha⟩ := mem_filter.mp hi
    obtain ⟨b, _, hb⟩ := mem_biUnion.mp hu
    have hab := ha.symm.trans (letter b i hb)
    subst b
    exact hb
  · intro hi
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨a, mem_univ _, hi⟩, letter a i hi⟩

/-- Partition a sample by letter. The inverse takes the union of the parts. -/
private def splitSample (K : ℕ) (hy : ∑ a, y a = min K w.length) :
    ↥((samples m K w).filter fun s => sampleHist w s = y) ≃ (∀ a, ↥(choices w y a)) where
  toFun s a := ⟨s.val.filter fun i => w.get i = a, by
    refine mem_powersetCard.mpr ⟨?_, congrFun (mem_filter.mp s.property).2 a⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩⟩
  invFun x := ⟨univ.biUnion fun a => (x a).val, by
    have he : sampleHist w (univ.biUnion fun a => (x a).val) = y := by
      funext a
      unfold sampleHist
      rw [filter_choices_union]
      exact (mem_powersetCard.mp (x a).property).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, he⟩
    rw [← sampleHist_sum w, he, hy]⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    change (i ∈ univ.biUnion fun a => s.val.filter fun j => w.get j = a) ↔ i ∈ s.val
    simp
  right_inv x := by
    funext a
    exact Subtype.ext (filter_choices_union w y x a)

/-- Multiplicity of the histogram, including the case of too few positions
of some letter, where the corresponding binomial coefficient vanishes. -/
theorem sampleFiber_card (K : ℕ) (hy : ∑ a, y a = min K w.length) :
    ((samples m K w).filter fun s => sampleHist w s = y).card =
      ∏ a, (w.count a).choose (y a) := by
  have hc := Fintype.card_congr (splitSample w y K hy)
  rw [Fintype.card_coe, Fintype.card_pi] at hc
  refine hc.trans (prod_congr rfl fun a _ => ?_)
  rw [Fintype.card_coe, choices, card_powersetCard]
  exact congrArg (fun n => Nat.choose n (y a)) (sampleHist_univ w a)

end Fibers

/-- Multivariate hypergeometric law for the required answer at any fixed prefix. -/
theorem target_eq_choose (m K : ℕ) (w : List (Fin m)) (y : Fin m → ℕ)
    (hy : ∑ a, y a = min K w.length) :
    target m K w y = (↑(∏ a, (w.count a).choose (y a)) : ℚ) /
      ↑(w.length.choose (min K w.length)) := by
  rw [target, sampleFiber_card w y K hy, samples_card]

end CF6753
