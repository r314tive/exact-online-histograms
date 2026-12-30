import CoverBound
import AttainedTails

/-!
For the lower endpoint, the score includes all prefixes through length n,
then the next letter is immaterial. Coverage always refers to n, not n+1.
-/
namespace Draws.Stability
open Finset Path CF6753
variable {A : Type} [Fintype A] [DecidableEq A] {x : Counts A}

omit [DecidableEq A] in
theorem cover_one (h : ∀ i, 0 < x i) : covered x = 1 := by
  have hh : ∏ i, x i ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (h i).ne')
  exact if_neg hh

omit [DecidableEq A] in
theorem cover_zero {i : A} (h : x i=0) : covered x = 0 :=
  if_pos (prod_eq_zero (mem_univ i) h)

variable {m : ℕ} [NeZero m] {p : Fin m → ℚ}

theorem gain_pos {y : Counts (Fin m)} (h : ∀ i, 0 < y i) : 1 ≤ gain y := by
  obtain ⟨i,hi⟩ := hit y
  rw [← hi]
  exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun a _ => (h a).ne')

def gainThrough (w : Input m) := earned margin w + margin w

theorem ignore_last (hs : ∑ i, p i = 1) (φ : ℚ → ℚ) (n : ℕ) (w : Input m) :
    avg p (n+1) (fun v => φ (earned margin v)) w = avg p n (fun v => φ (gainThrough v)) w := by
  induction n generalizing w with
  | zero =>
    simp only [avg,earned_append,← sum_mul,hs,one_mul,gainThrough]
  | succ n ih =>
    rw [avg]
    conv_rhs => rw [avg]
    exact sum_congr rfl fun i _ => congrArg (p i * ·) (ih _)

theorem absent (hm : 2 ≤ m) (w : Input m) {i : Fin m} (h : w.count i=0) :
    gain (hist w) = 0 := by
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card
    (by simpa using hm : 1 < Fintype.card (Fin m)) i
  exact missing_zero hj h

theorem incomplete (hm : 2 ≤ m) (w : Input m) {i : Fin m} (h : w.count i=0) :
    gainThrough w = 0 := by
  have hz (v : Input m) (hv : v.count i = 0) : margin v = 0 := by
    simp only [margin_eq hm,reward,absent hm v hv,Nat.cast_zero,zero_div,ite_self]
  rw [gainThrough,hz w h,add_zero,earned]
  apply sum_eq_zero
  intro n _
  apply hz
  have hh := congrArg (List.count i) (List.take_append_drop n w)
  rw [List.count_append,h] at hh
  omega

def firstGain (m n : ℕ) : ℚ := 1 / ((n+1).choose m : ℚ)

theorem covered_min (hm : 2 ≤ m) (w : Input m)
    (hn : m ≤ w.length) (h : ∀ i, 0 < hist w i) :
    firstGain m w.length ≤ gainThrough w := by
  refine le_add_of_nonneg_of_le (margin_nonneg hm w) ?_
  rw [margin_eq hm,if_neg (not_lt.mpr hn),firstGain,reward]
  exact div_le_div_of_nonneg_right (by exact_mod_cast gain_pos h) (Nat.cast_nonneg _)

theorem hit_first (hm : 2 ≤ m) (w : Input m) (hn : m ≤ w.length)
    {t : ℚ} (ht : 0 < t) (hu : t ≤ firstGain m w.length) :
    hitAt t (gainThrough w) = covered (hist w) := by
  by_cases h : ∀ i, 0 < hist w i
  · rw [hitAt,if_pos (hu.trans (covered_min hm w hn h)),cover_one h]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hz := Nat.eq_zero_of_le_zero hi
    rw [hitAt,incomplete hm w (i:=i) hz,if_neg (not_le.mpr ht),cover_zero hz]

omit [NeZero m] in
theorem mean_hist (p : Fin m → ℚ) (n : ℕ) (f : Pay (Fin m) ℚ) (w : Input m) :
    avg p n (fun v => f (hist v)) w = mean p n f (hist w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [avg,mean,step,ih,extend]

theorem first_tail (hm : 2 ≤ m) {n : ℕ} (hn : m ≤ n) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ i, p i = 1) {t : ℚ} (ht : 0 < t) (hu : t ≤ firstGain m n) :
    tailPr p (n+1) margin t = mean p n covered 0 := by
  have h (w : Input m) (hw : w.length = ([] : Input m).length+n) :
      hitAt t (gainThrough w) = covered (hist w) := by
    simp only [List.length_nil,zero_add] at hw
    exact hit_first hm w (hn.trans_eq hw.symm) ht (by rwa [hw])
  have hz : hist ([] : Input m) = 0 := by funext a; simp [hist]
  rw [tailPr,utility,ignore_last hs,← hz,← mean_hist]
  exact le_antisymm (avg_le hp n [] fun v hv => (h v hv).le)
    (avg_le hp n [] fun v hv => (h v hv).ge)

end Draws.Stability
