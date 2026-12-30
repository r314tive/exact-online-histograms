import OneWord

/-!
Arbitrary rational extra costs at one prefix. No knowledge of the law of
future input is used by the modified policy. Even after the horizon, the
two policies still give the same answer on every stopped word.
-/
namespace Draws.Cylinder
open Finset CF6753 Five
variable {S : Type} [Fintype S] {q : Policy A (Box 5 5) S}
  {w : Input 5} {δ : ℚ}

structure PointCost (q : Policy A (Box 5 5) S) (w : Input 5) (δ : ℚ) : Prop where
  legal : q.legal
  exact : q.exactThrough (boxLaw 5 5) 15
  length : w.length=14
  nonnegative : 0 ≤ δ
  diff : ∀ u : Input 5, u.length<15 →
    q.cost u = benchmark (boxLaw 5 5) u + if u=w then δ else 0

theorem isolate (h : Optimal q) (hw : w.length=14) (hd : 0 ≤ δ)
    (hu : δ ≤ last q w) :
    let r := lifted w (δ/last q w) q
    PointCost r w δ ∧ ∀ u a y, r.answer u a y=q.answer u a y := by
  let β := δ/last q w
  have hh : 0 ≤ β ∧ β ≤ 1 ∧ β * last q w = δ := by
    rcases (hd.trans hu).eq_or_lt with he|hl
    · have hz := le_antisymm (hu.trans_eq he.symm) hd
      simp [β,hz]
    · exact ⟨div_nonneg hd hl.le,div_le_one_of_le₀ hu hl.le,div_mul_cancel₀ _ hl.ne'⟩
  refine ⟨⟨lift_ok w h.legal hh.1 hh.2.1,?_,hw,hd,?_⟩,answer_same w β q⟩
  · intro u hm a y
    rw [answer_same]
    exact h.exact u hm a y
  · intro u hm
    rw [cost_diff,(worst_zero_iff h.legal h.exact).mp h.zero _ hm,hh.2.2]
    by_cases ht : u=w <;> simp only [ht,if_true,if_false]

theorem PointCost.excess (h : PointCost q w δ) (u : Input 5) (hu : u.length=15) :
    q.excess (boxLaw 5 5) u = if u.take 14=w then δ else 0 := by
  have hh (i : ℕ) (hi : i ∈ range u.length) : (u.take i).length=i :=
    List.length_take.trans (min_eq_left (mem_range.mp hi).le)
  have he (i : ℕ) (hi : i ∈ range u.length) :
      q.cost (u.take i) - benchmark (boxLaw 5 5) (u.take i) =
        if u.take i=w then δ else 0 := by
    rw [h.diff _ (by rw [hh i hi]; exact (mem_range.mp hi).trans_eq hu),add_sub_cancel_left]
  rw [Policy.excess,sum_congr rfl he]
  exact sum_eq_single_of_mem 14 (mem_range.mpr (by omega)) fun i hi hn => if_neg (by
    intro ht
    have := (hh i hi).symm.trans ((congrArg List.length ht).trans h.length)
    contradiction)

theorem PointCost.worst (h : PointCost q w δ) :
    Minimax.worst (boxLaw 5 5) 15 q = δ := by
  obtain ⟨u,hu,he⟩ := Minimax.attains (boxLaw 5 5) 15 q
  refine le_antisymm ?_ ?_
  · rw [← he,h.excess u hu]
    split
    · exact le_rfl
    · exact h.nonnegative
  · have hl : (w++[0]).length=15 := by simp [h.length]
    have hv := Minimax.le_worst (boxLaw 5 5) 15 q (w++[0]) hl
    have ht : (w++[0]).take 14=w := h.length ▸ List.take_left
    exact le_trans (le_of_eq ((h.excess _ hl).trans (if_pos ht)).symm) hv

theorem PointCost.gap (h : PointCost q w δ) (p : A → ℚ) (hp : ∀ i, 0 ≤ p i) :
    envelope p 15 - expected p 15 (economy q) = prob p w * δ := by
  have he (v : Input 5) (hv : v.length < 15) :
      margin v - economy q v = if v=w then δ else 0 := by
    rw [margin,economy,h.diff _ hv]
    ring
  have hh : expected p 15 (fun v => margin v - economy q v) =
      expected p 15 (fun v => if v=w then δ else 0) :=
    le_antisymm (expected_le hp fun v hv => (he v hv).le)
      (expected_le hp fun v hv => (he v hv).ge)
  have hz := single_price p δ w
  rw [h.length] at hz
  rw [← expected_margin (by decide),← hz,← hh,expected,expected,← sum_sub_distrib,expected]
  exact sum_congr rfl fun _ _ => (avg_sub _ _ _ _).symm

end Draws.Cylinder
