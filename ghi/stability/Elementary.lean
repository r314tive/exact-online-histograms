import Blocks

/-! Probability that an iid block has no repeated letter. -/
namespace Draws.Stability
open Finset CF6753
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {m : ℕ} {w : Input m}

def selectPay (s : Finset A) (x : Counts A) : ℚ := ∏ i ∈ s, (x i:ℚ)

def elementary (p : A → ℚ) (r : ℕ) :=
  ∑ s ∈ powersetCard r (univ : Finset A), ∏ i ∈ s, p i

noncomputable def uniqueWord (w : Input m) : ℚ := if distinct w then 1 else 0

def used (w : Input m) := (univ : Finset (Fin m)).filter (fun i => 0 < w.count i)

theorem used_iff (i : Fin m) : i ∈ used w ↔ 0 < w.count i := by
  simp [used]

theorem selected (s : Finset (Fin m)) (h : s.card = w.length) (hh : s ⊆ used w) :
    ∀ i, w.count i = if i ∈ s then 1 else 0 := by
  have he : (∑ i, if i ∈ s then 1 else 0) = ∑ i, w.count i := by
    rw [sum_boole,sum_count]
    simpa using h
  have hn (i : Fin m) (_ : i ∈ univ) : (if i ∈ s then 1 else 0) ≤ w.count i := by
    split
    · next hi => exact (used_iff i).mp (hh hi)
    · exact Nat.zero_le _
  exact fun i => ((sum_eq_sum_iff_of_le hn).mp he i (mem_univ i)).symm

theorem selected_zero (s : Finset (Fin m)) (h : ¬s ⊆ used w) :
    selectPay s (hist w) = 0 := by
  obtain ⟨i,hi,hu⟩ := not_subset.mp h
  have hh : w.count i = 0 := Nat.eq_zero_of_le_zero (not_lt.mp (mt (used_iff i).mpr hu))
  exact prod_eq_zero hi (by simp [hist,hh])

theorem select_sum (w : Input m) :
    (∑ s ∈ powersetCard w.length (univ : Finset (Fin m)), selectPay s (hist w)) =
      uniqueWord w := by
  by_cases hd : distinct w
  · have hh (i : Fin m) : w.count i = if i ∈ used w then 1 else 0 := by
      have := hd i
      simp only [used_iff]; split <;> omega
    have hc : (used w).card = w.length := by
      have ht := sum_count w
      simp only [hh,sum_boole] at ht
      simpa using ht
    have hu : used w ∈ powersetCard w.length univ :=
      mem_powersetCard.mpr ⟨subset_univ _,hc⟩
    rw [uniqueWord,if_pos hd,sum_eq_single_of_mem _ hu]
    · apply prod_eq_one
      intro i hi
      simp only [hist,hh,if_pos hi,Nat.cast_one]
    · intro s hs hn
      apply selected_zero
      intro h
      exact hn (eq_of_subset_of_card_le h (le_of_eq (hc.trans (mem_powersetCard.mp hs).2.symm)))
  · rw [uniqueWord,if_neg hd]
    apply sum_eq_zero
    intro s hs
    apply selected_zero
    intro hh
    apply hd
    intro i
    rw [selected s (mem_powersetCard.mp hs).2 hh]
    split <;> simp

theorem selected_mean (p : A → ℚ) (s : Finset A) :
    mean p s.card (selectPay s) 0 = rise 0 s.card * ∏ i ∈ s, p i := by
  have he : selectPay s = marked s (fun _ => 1) := by
    funext x; simp [selectPay,marked]
  have h := all_marks p (fun _ => 1) 0 s 0 (fun _ _ => rfl)
  simpa only [he,Nat.zero_add,mean,mul_one] using h

theorem rise_zero (r : ℕ) : rise 0 r = (r.factorial : ℚ) := by
  induction r with
  | zero => simp [rise]
  | succ r ih =>
    rw [rise,ih,Nat.factorial_succ]
    push_cast; ring

omit [DecidableEq A] in
theorem avg_sum {I : Type} (p : A → ℚ) (d : ℕ) (s : Finset I)
    (f : I → List A → ℚ) (w : List A) :
    avg p d (fun v => ∑ i ∈ s, f i v) w = ∑ i ∈ s, avg p d (f i) w := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    simp only [avg,ih,mul_sum]
    rw [sum_comm]

theorem fresh (p : Fin m → ℚ) (hp : ∀ i, 0 ≤ p i) (r : ℕ) :
    avg p r uniqueWord [] = (r.factorial:ℚ) * elementary p r := by
  let c := powersetCard r (univ : Finset (Fin m))
  let f := fun (s : Finset (Fin m)) (v : Input m) => selectPay s (hist v)
  have he (v : Input m) (hv : v.length = ([] : Input m).length + r) :
      uniqueWord v = ∑ s ∈ c, f s v := by
    have h := select_sum v
    rw [hv,List.length_nil,zero_add] at h
    exact h.symm
  have h : avg p r uniqueWord [] = avg p r (fun v => ∑ s ∈ c, f s v) [] :=
    le_antisymm (avg_le hp r [] fun _ hv => (he _ hv).le)
      (avg_le hp r [] fun _ hv => (he _ hv).ge)
  rw [h,avg_sum,elementary,mul_sum]
  apply sum_congr rfl
  intro s hs
  have hh := (mem_powersetCard.mp hs).2
  have hz : hist ([] : Input m) = 0 := by funext a; simp [hist]
  unfold f
  rw [mean_hist,hz,← hh,selected_mean,rise_zero]

theorem complete (p : Fin m → ℚ) (hp : ∀ i, 0 ≤ p i) :
    avg p m uniqueWord [] = (m.factorial:ℚ) * ∏ i, p i := by
  have h : powersetCard m (univ : Finset (Fin m)) = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin m))
  rw [fresh p hp,elementary,h,sum_singleton]

end Draws.Stability
