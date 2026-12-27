import CF6753.Law
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Reduction to the seven starting histograms

The start permutation is selected using only the first five letters.
It is then kept fixed for *every* suffix and every potential answer.
-/

namespace CF6753

open Finset

variable {m : ℕ}

theorem target_eq_choose_ite (m K : ℕ) (w : List (Fin m)) (y : Fin m → ℕ) :
    target m K w y = if ∑ i, y i = min K w.length then
      (↑(∏ i, (w.count i).choose (y i)) : ℚ) / ↑(w.length.choose (min K w.length))
    else 0 := by
  split
  · exact target_eq_choose _ _ _ _ ‹_›
  · exact target_eq_zero_of_size_ne ‹_›

theorem sum_count (w : List (Fin m)) : ∑ i, w.count i = w.length := by
  simpa only [sampleHist_univ, card_univ, Fintype.card_fin] using sampleHist_sum w univ

theorem target_congr_counts (K : ℕ) {u v : List (Fin m)} (y : Fin m → ℕ)
    (h : ∀ i, u.count i = v.count i) : target m K u y = target m K v y := by
  have hn : u.length = v.length := by
    rw [← sum_count u, ← sum_count v]
    simp only [h]
  simp only [target_eq_choose_ite, hn, h]

theorem count_relabel (σ : Equiv.Perm (Fin m)) (w : List (Fin m)) (i : Fin m) :
    (w.map σ).count i = w.count (σ.symm i) := by
  simpa only [Equiv.apply_symm_apply] using List.count_map_of_injective w σ σ.injective (σ.symm i)

/-- A simultaneous permutation acts on all letters and on the entries of the answer. -/
theorem target_relabel (K : ℕ) (σ : Equiv.Perm (Fin m)) (w : List (Fin m)) (y : Fin m → ℕ) :
    target m K (w.map σ) (y ∘ σ.symm) = target m K w y := by
  simp only [target_eq_choose_ite, Function.comp_apply, count_relabel, List.length_map]
  rw [Equiv.sum_comp σ.symm y, Equiv.prod_comp σ.symm (fun i => (w.count i).choose (y i))]

/-- The suffix law is indexed by a starting histogram, with no particular ordering
of the letters in that starting prefix. -/
def suffixLaw (K : ℕ) (z : Fin m → ℕ) (v : List (Fin m)) (y : Fin m → ℕ) : ℚ :=
  let n := (∑ i, z i) + v.length
  if ∑ i, y i = min K n then
    (↑(∏ i, (z i + v.count i).choose (y i)) : ℚ) / ↑(n.choose (min K n))
  else 0

theorem target_suffix_counts (K : ℕ) (w v : List (Fin m)) (y : Fin m → ℕ) :
    target m K (w ++ v) y = suffixLaw K (fun i => w.count i) v y := by
  simp only [target_eq_choose_ite, suffixLaw, List.count_append, List.length_append, sum_count]

/-- A word realizing any given initial histogram, in increasing letter order. -/
def histWord (z : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap (fun i => List.replicate (z i) i)

theorem count_histWord (z : Fin m → ℕ) (a : Fin m) : (histWord z).count a = z a := by
  have blocks (l : List (Fin m)) (hl : l.Nodup) :
      (l.flatMap fun i => List.replicate (z i) i).count a = if a ∈ l then z a else 0 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi, htail⟩ := List.nodup_cons.mp hl
      by_cases h : i = a
      · subst i
        simp [List.count_append, ih htail, hi]
      · simp [List.count_append, List.count_replicate, ih htail, h, Ne.symm h]
  simpa only [histWord, List.mem_finRange, if_true] using
    blocks (List.finRange m) (List.nodup_finRange m)

theorem length_histWord (z : Fin m → ℕ) : (histWord z).length = ∑ i, z i := by
  rw [← sum_count]
  simp only [count_histWord]

theorem suffixLaw_eq_target (K : ℕ) (z : Fin m → ℕ) (v : List (Fin m)) (y : Fin m → ℕ) :
    suffixLaw K z v y = target m K (histWord z ++ v) y := by
  rw [target_suffix_counts]
  simp only [count_histWord]

/-- The same permutation applies to every suffix, including extensions by
any of the possible current letters. -/
theorem target_suffix_relabel (K : ℕ) (σ : Equiv.Perm (Fin m)) (w v : List (Fin m))
    (y : Fin m → ℕ) :
    target m K (w ++ v) y =
      suffixLaw K (fun i => (w.map σ).count i) (v.map σ) (y ∘ σ.symm) := by
  rw [← target_suffix_counts, ← List.map_append, target_relabel]

/-- Deterministic sorting by decreasing multiplicity. For ties, Tuple.sort
uses the original letter index as secondary key. -/
def sortLetters (w : List (Fin m)) : Equiv.Perm (Fin m) :=
  (Tuple.sort fun a => OrderDual.toDual (w.count a)).symm

theorem sorted_counts (w : List (Fin m)) :
    Antitone (fun i => (w.map (sortLetters w)).count i) := by
  intro i j h
  simp only [count_relabel]
  exact Tuple.monotone_sort (fun a => OrderDual.toDual (w.count a)) h

/-- The exact order of the seven rows in the finite theorem. -/
def sevenStarts : List (Fin 5 → ℕ) :=
  [![5, 0, 0, 0, 0], ![4, 1, 0, 0, 0], ![3, 2, 0, 0, 0], ![3, 1, 1, 0, 0],
   ![2, 2, 1, 0, 0], ![2, 1, 1, 1, 0], ![1, 1, 1, 1, 1]]

theorem sevenStarts_length : sevenStarts.length = 7 := rfl

theorem sevenStarts_nodup : sevenStarts.Nodup := by decide

theorem sevenStart_length {z : Fin 5 → ℕ} (h : z ∈ sevenStarts) :
    (histWord z).length = 5 := by
  rw [length_histWord, Fin.sum_univ_five]
  simp only [sevenStarts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eq_vec5 (z : Fin 5 → ℕ) (a b c d e : ℕ) :
    z = ![a, b, c, d, e] ↔ z 0 = a ∧ z 1 = b ∧ z 2 = c ∧ z 3 = d ∧ z 4 = e := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨ha, hb, hc, hd, he⟩
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he

theorem seven_of_antitone_five (z : Fin 5 → ℕ) (ha : Antitone z) (hs : ∑ i, z i = 5) :
    z ∈ sevenStarts := by
  have h01 : z 1 ≤ z 0 := ha (by decide)
  have h12 : z 2 ≤ z 1 := ha (by decide)
  have h23 : z 3 ≤ z 2 := ha (by decide)
  have h34 : z 4 ≤ z 3 := ha (by decide)
  rw [Fin.sum_univ_five] at hs
  simp only [sevenStarts, List.mem_cons, List.not_mem_nil, or_false, eq_vec5]
  by_cases h5 : z 0 = 5
  · left
    omega
  right
  by_cases h4 : z 0 = 4
  · left
    omega
  right
  by_cases h3 : z 0 = 3
  · by_cases h2 : z 1 = 2
    · left
      omega
    · right
      left
      omega
  right
  right
  by_cases h2 : z 0 = 2
  · by_cases h22 : z 1 = 2
    · left
      omega
    · right
      left
      omega
  right
  right
  omega

theorem sorted_start_mem (w : List (Fin 5)) (hw : w.length = 5) :
    (fun i => (w.map (sortLetters w)).count i) ∈ sevenStarts := by
  apply seven_of_antitone_five _ (sorted_counts w)
  rw [sum_count, List.length_map, hw]

/-- One start and one permutation suffice simultaneously for all future
stops on all continuations of a given five-letter prefix. -/
theorem target_seven_reduction (w : List (Fin 5)) (hw : w.length = 5) :
    ∃ σ : Equiv.Perm (Fin 5), ∃ z ∈ sevenStarts, ∀ (v : List (Fin 5)) (y : Fin 5 → ℕ),
      target 5 5 (w ++ v) y = suffixLaw 5 z (v.map σ) (y ∘ σ.symm) :=
  ⟨sortLetters w, _, sorted_start_mem w hw, target_suffix_relabel 5 (sortLetters w) w⟩

end CF6753
