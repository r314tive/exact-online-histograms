import Shadow

/-! A hidden statistic. Equality of every joint terminal law does not
by itself fix the probability of two successive skips.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section

variable {S : Type} [Fintype S] {p : Policy A Y S}

def blind (p : Policy A Y S) (w : Word5) (t : S) : ℚ :=
  ∑ s, p.reach w s * (p.step s).goSkip t

def informed (p : Policy A Y S) (w : Word5) (a : A) (t : S) : ℚ :=
  ∑ s, p.reach w s * (p.step s).goRead a t

def share (p : Policy A Y S) (s : S) : ℚ := ∑ y, (p.step s).stopSkip y

def twice (p : Policy A Y S) (w : Word5) : ℚ :=
  ∑ t, blind p w t * share p t

def hidden (p : Policy A Y S) : ℚ := twice p root

theorem decompose (p : Policy A Y S) (w : Word5) (a : A) (s : S) :
    p.reach (w++[a]) s = blind p w s + informed p w a s := by
  simp only [Policy.reach_snoc,Policy.advance,blind,informed,mul_add,sum_add_distrib]

theorem blind_pos (hp : p.legal) (w : Word5) (s : S) : 0 ≤ blind p w s :=
  sum_nonneg fun t _ => mul_nonneg ((Policy.reach_dist hp w).1 t) ((hp.2 t).2.2.1 s)

theorem informed_pos (hp : p.legal) (w : Word5) (a : A) (s : S) :
    0 ≤ informed p w a s :=
  sum_nonneg fun t _ => mul_nonneg ((Policy.reach_dist hp w).1 t) ((hp.2 t).2.2.2.1 a s)

theorem share_pos (hp : p.legal) (s : S) : 0 ≤ share p s :=
  sum_nonneg fun t _ => (hp.2 s).1 t

theorem blind_sum (hp : p.legal) (w : Word5) : ∑ s, blind p w s = 1 - p.cost w := by
  rw [Policy.cost,sub_sub_cancel]
  unfold Policy.skip
  unfold blind
  rw [weighted (p.reach w) (fun s => (p.step s).goSkip),
    weighted (p.reach w) (fun s => (p.step s).stopSkip)]
  exact sum_congr rfl fun s _ => congrArg (p.reach w s * ·) (hp.2 s).2.2.2.2.1.symm

theorem informed_sum (hp : p.legal) (w : Word5) (a : A) :
    ∑ s, informed p w a s = p.cost w := by
  rw [Policy.cost_read hp w a]
  unfold Policy.read
  unfold informed
  rw [weighted (p.reach w) (fun s => (p.step s).goRead a),
    weighted (p.reach w) (fun s => (p.step s).stopRead a)]
  exact sum_congr rfl fun s _ => congrArg (p.reach w s * ·) ((hp.2 s).2.2.2.2.2.1 a).symm

theorem sum_share (p : Policy A Y S) (w : Word5) :
    ∑ s, p.reach w s * share p s = 1 - p.cost w := by
  rw [Policy.cost,sub_sub_cancel]
  unfold Policy.skip
  rw [weighted (p.reach w) (fun s => (p.step s).stopSkip)]
  rfl

theorem peel (p : Policy A Y S) (w : Word5) (a : A) (f : S → ℚ) :
    test p (w++[a]) f =
      (∑ s, blind p w s * f s) + ∑ s, informed p w a s * f s := by
  simp only [test,decompose,add_mul,sum_add_distrib]

/-- Saturation on the 0-child forces saturation also in the unobserved part. -/
theorem blind_saturated (hp : p.legal) (w : Word5) (f g : S → ℚ)
    (le : ∀ s, f s ≤ g s) (sat : test p (w++[0]) f = test p (w++[0]) g) :
    ∑ s, blind p w s * f s = ∑ s, blind p w s * g s := by
  rw [peel,peel] at sat
  have hm (r : S → ℚ) (hr : ∀ s, 0 ≤ r s) : ∑ s, r s * f s ≤ ∑ s, r s * g s :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (le s) (hr s)
  linarith only [hm _ (blind_pos hp w),hm _ (informed_pos hp w 0),sat]

theorem compressed_bound {d : ℕ} (hd : 7 ≤ d) (hp : p.legal)
    (hx : p.exactThrough law d) (hz : Minimax.worst law d p = 0) :
    0 ≤ hidden p ∧ hidden p ≤ 1/21 ∧ 0 ≤ probe p ∧ probe p ≤ 1/7 + 2 * hidden p ∧
    (positive p → probe p < 1/7 + 2 * hidden p) := by
  obtain ⟨hc,hh⟩ := facts hd hp hx hz
  obtain ⟨cr,sr,rr⟩ := hh 0
  obtain ⟨_,sl,rl⟩ := hh 1
  simp only [if_pos rfl,if_true] at sr rr
  simp only [show (1 : A) ≠ 0 by decide,if_false] at sl rl
  let k := fun s => (p.step s).stopSkip (out 0)
  have he : test p (root++[0]) k = test p (root++[0]) (share p) := by
    change p.skip (root++[0]) (out 0) = ∑ s, _ * _
    rw [sum_share,sr,cr]
    decide +kernel
  have hk : ∑ s, blind p root s * k s = hidden p :=
    blind_saturated hp _ _ _ (fun s => single_le_sum (fun y _ => (hp.2 s).1 y) (mem_univ _)) he
  have he' : test p (root++[1]) k = 1/21 := sl
  rw [peel,hk] at he'
  have hu : hidden p ≤ 1/21 := by
    rw [← he']
    exact le_add_of_nonneg_right (sum_nonneg fun s _ => mul_nonneg (informed_pos hp _ _ s)
      ((hp.2 s).1 _))
  have hl : 0 ≤ hidden p :=
    sum_nonneg fun s _ => mul_nonneg (blind_pos hp _ s) (share_pos hp s)
  let f := shared p 0 1 (out 0) (out 1) false
  let g := fun s => 2 * activity p s
  have le (s : S) : f s ≤ g s := by
    simp only [f,g,shared,Bool.false_eq_true,if_false]
    have hu' : (p.step s).stopRead 0 (out 0) ≤ activity p s := (components hp s).le _ _
    have hv' : (p.step s).stopRead 1 (out 1) ≤ activity p s := (components hp s).le _ _
    linarith only [hu',hv',
      abs_nonneg ((p.step s).stopRead 0 (out 0) - (p.step s).stopRead 1 (out 1))]
  have hzero : gap p (root++[0]) 0 1 (out 0) (out 1) = 0 := by
    have hu' : 0 ≤ test p (root++[0]) (shared p 0 1 (out 0) (out 1) true) :=
      sum_nonneg fun s _ => mul_nonneg ((Policy.reach_dist hp _).1 s)
        (shared_range hp _ _ _ _ _ _).1
    rw [shared_mean hp,sumOrComplement,if_pos rfl,pairSum,cr,rr,rr] at hu'
    exact le_antisymm (by linarith only [hu'])
      (sum_nonneg fun s _ => mul_nonneg ((Policy.reach_dist hp _).1 s) (abs_nonneg _))
  have twiceMean (h : S → ℚ) :
      ∑ s, h s * g s = 2 * ∑ s, h s * activity p s := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have sat : test p (root++[0]) f = test p (root++[0]) g := by
    change test p _ (shared _ _ _ _ _ _) = ∑ s, _ * _
    rw [twiceMean,← test,average_activity hp,shared_mean hp,sumOrComplement,if_neg (by decide),
      pairSum,rr,rr,hzero,cr]
    ring
  have hf := blind_saturated hp _ _ _ le sat
  rw [twiceMean] at hf
  have mean : ∑ s, blind p root s * activity p s = 1 - p.cost root - hidden p := by
    simp only [activity,mul_sub,mul_one,sum_sub_distrib,blind_sum hp]
    rfl
  rw [mean,hc] at hf
  have hl' : test p (root++[1]) f = 10/21 - probe p := by
    unfold f probe
    rw [shared_mean hp,sumOrComplement,if_neg (by decide),pairSum,rl,rl]
    ring
  rw [peel,hf] at hl'
  have hn (s : S) (_ : s ∈ univ) : 0 ≤ informed p root 1 s * f s :=
    mul_nonneg (informed_pos hp _ _ s) (shared_range hp _ _ _ _ _ _).1
  refine ⟨hl,hu,(obstruction hd hp hx hz).1,?_,?_⟩
  · linarith only [sum_nonneg hn,hl']
  · intro hpos
    have hr : 0 < ∑ s, informed p root 1 s := by rw [informed_sum hp,hc]; decide +kernel
    have hex : ∃ s ∈ univ, 0 < informed p root 1 s := by
      by_contra hn'
      apply (not_lt.mpr _ hr)
      exact sum_nonpos fun t ht => le_of_not_gt fun h => hn' ⟨t,ht,h⟩
    obtain ⟨s,hs,hs'⟩ := hex
    have hreach : 0 < p.reach (root++[1]) s := by
      rw [decompose]
      exact add_pos_of_nonneg_of_pos (blind_pos hp _ s) hs'
    obtain ⟨h0,h1⟩ := hpos s hreach
    have h : 0 < f s := by
      simp only [f,shared,Bool.false_eq_true,if_false]
      rcases le_total ((p.step s).stopRead 0 (out 0)) ((p.step s).stopRead 1 (out 1)) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [h0]
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [h1]
    linarith only [sum_pos' hn ⟨s,hs,mul_pos hs' h⟩,hl']
end
end CF6753.Shadow
