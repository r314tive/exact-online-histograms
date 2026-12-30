import Recorded

/-! Equality in the worst to mean transfer determines the entire local cost
profile. This implication uses no assumption about a policy realizing zero. -/
namespace Draws.Recorded
open Finset CF6753 Cylinder
variable {S : Type} [Fintype S] {q : Policy A Y S} {δ : ℚ}

theorem concentrated {g : Input 5 → ℚ} (w : Input 5) (hw : w.length = 15)
    (h : ∀ v, v.length<15 → 0 ≤ g v) (hs : ∑ i ∈ range 15, g (w.take i) = δ)
    (he : expected (fair A ℚ) 15 g = δ/6103515625) :
    0 ≤ δ ∧ (∀ v, v.length<15 → g v = if v=w.take 14 then δ else 0) := by
  let price (i : ℕ) := g (w.take i)
  have hl (i : ℕ) (hi : i ∈ range 15) : (w.take i).length=i :=
    List.length_take.trans (min_eq_left ((mem_range.mp hi).le.trans_eq hw.symm))
  have hz (i : ℕ) (hi : i ∈ range 15) : 0 ≤ price i :=
    h _ ((hl i hi).trans_lt (mem_range.mp hi))
  have hb (i : ℕ) (hi : i ∈ range 15) :
      (1/5:ℚ)^i * price i ≤ avg (fair A ℚ) i g [] := by
    have hu : ∀ v : Input 5, v.length = ([] : Input 5).length + i →
        (if v=w.take i then price i else 0) ≤ g v := by
      intro v hv
      split
      · next hh => subst v; exact le_rfl
      · apply h
        simpa [hv] using mem_range.mp hi
    have hh := avg_le (f:=fun v => if v=w.take i then price i else 0)
      (fun a => (fair_pos a).le) i [] hu
    simpa [single_avg,fair_word,hl i hi] using hh
  have hc (i : ℕ) (hi : i ∈ range 15) :
      (1/5:ℚ)^14 * price i ≤ avg (fair A ℚ) i g [] := by
    have ht : i ≤ 14 := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht) (hz i hi)).trans (hb i hi)
  have ht := (sum_eq_sum_iff_of_le hc).mp (by
    rw [← mul_sum,← expected,he,show ∑ i ∈ range 15, price i = δ from hs]
    ring)
  have hr : price 14 = δ := by
    refine Eq.trans ?_ hs
    symm
    refine sum_eq_single_of_mem 14 (by decide) fun i hi hn => ?_
    have hi' : i<14 := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hn
    by_contra hn'
    have hpos : 0 < price i := lt_of_le_of_ne (hz i hi) (Ne.symm hn')
    have lt : (1/5:ℚ)^14 < (1/5:ℚ)^i :=
      calc
        _ ≤ (1/5:ℚ)^(i+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi'
        _ < (1/5:ℚ)^i := by rw [pow_succ]; exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
    exact ((mul_lt_mul_of_pos_right lt hpos).trans_le (hb i hi)).ne (ht i hi)
  refine ⟨(hz 14 (by decide)).trans_eq hr,?_⟩
  have hu (v : Input 5) (hv : v.length < 15) :
      (if v=w.take 14 then δ else 0) ≤ g v := by
    split
    · next hh => subst v; exact hr.ge
    · exact h _ hv
  have hp := single_price (fair A ℚ) δ (w.take 14)
  rw [fair_word,hl 14 (by decide)] at hp
  have hp' : expected (fair A ℚ) 15 (fun v => if v=w.take 14 then δ else 0) =
      expected (fair A ℚ) 15 g := hp.trans (by rw [he]; ring)
  intro v hv
  exact (expected_tie (f:=fun v => if v=w.take 14 then δ else 0) fair_pos hu hp' hv).symm

theorem equality_iff (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) :
    (Minimax.worst (boxLaw 5 5) 15 q = δ ∧
     3035774897/47607421875 - expected (fair A ℚ) 15 (economy q) = δ/6103515625) ↔
      ∃ w, PointCost q w δ := by
  constructor
  · rintro ⟨hδ,hg⟩
    obtain ⟨w,hw,hv⟩ := Minimax.attains (boxLaw 5 5) 15 q
    let g (v : Input 5) := q.cost v - benchmark (boxLaw 5 5) v
    have h (v : Input 5) (hm : v.length < 15) : 0 ≤ g v :=
      sub_nonneg.mpr (Policy.benchmark_le hl (he v hm))
    have hs : ∑ i ∈ range 15, g (w.take i) = δ := by
      rw [← hδ,← hv,Policy.excess,hw]
    have ht : expected (fair A ℚ) 15 g = δ/6103515625 := by
      have hh : g = fun v => margin v - economy q v := by
        funext v
        unfold g margin economy
        ring
      rw [← hg,← Five.uniform15,← expected_margin (by decide),hh]
      rw [expected,expected,expected,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => avg_sub _ _ _ _
    obtain ⟨hd,hc⟩ := concentrated w hw h hs ht
    refine ⟨w.take 14,hl,he,by simp [hw],hd,?_⟩
    intro v hlen
    exact (sub_eq_iff_eq_add'.mp (hc v hlen))
  · rintro ⟨w,h⟩
    have hs := h.gap (fair A ℚ) (fun a => (fair_pos a).le)
    rw [Five.uniform15,fair_word,h.length] at hs
    exact ⟨h.worst,hs.trans (by ring)⟩

end Draws.Recorded

