import proofs.Attainment
import ObservedSplit

/-!
The exact range of a private discrepancy at one reachable history.

Ilmar Yunusov, 2026. MIT.
All assertions refer to CF6753.Policy and the original law on stopped words.
-/
namespace CF6753.PrivateCoin
open Finset Stitch ObservedSplit
abbrev A := Fin 5
abbrev Y := Box 5 5
abbrev law := boxLaw 5 5

def word : Word5 := [0,0,1,1,2]
def centre : Y := ![2,2,1,0,0]
def right : Y := ![3,1,1,0,0]
def left : Y := ![1,3,1,0,0]
def old : A → ℕ := ![1,2,1,0,0]

/-- At the distinguished history, centre after a zero and left after
a one have the same four old letters. The old histogram has a repeat. -/
theorem erasure :
    (∑ i, old i) = 4 ∧ 2 ≤ old 1 ∧
    (∀ i, (centre i).val = old i + if i = 0 then 1 else 0) ∧
    (∀ i, (left i).val = old i + if i = 1 then 1 else 0) := by
  decide +kernel

/- Only four concrete coordinates are used. -/
set_option maxHeartbeats 2400000 in
theorem cells :
    law (word ++ [0]) centre - common law word centre = 1/3 ∧
    law (word ++ [1]) centre - common law word centre = 1/3 ∧
    law (word ++ [0]) right - common law word right = 1/3 ∧
    law (word ++ [1]) left - common law word left = 1/3 := by
  decide +kernel

variable {S : Type} [Fintype S]

noncomputable section
open scoped Classical

structure Bias where
  val : ℚ
  lo : 0 ≤ val
  hi : val ≤ 1/3

variable (e : Bias)

def tilt (b : Bool) : ℚ := if b then e.val else -e.val

def change (b : Bool) (a : A) (y : Y) : ℚ :=
  if a = 0 then tilt e b * (point centre y - point right y)
  else if a = 1 then tilt e b * (point centre y - point left y)
  else 0

theorem balanced_change (b : Bool) (a : A) : ∑ y, change e b a y = 0 := by
  have aux (t : Y) : ∑ y, tilt e b * (point centre y - point t y) = 0 := by
    rw [← mul_sum, sum_sub_distrib,(point_dist centre).2,(point_dist t).2,
        sub_self,mul_zero]
  by_cases h : a = 0
  · simp only [change, if_pos h, aux]
  by_cases j : a = 1
  · simp only [change, if_neg h, if_pos j, aux]
  simp [change,h,j]

theorem cancel_change (a : A) (y : Y) :
    change e true a y + change e false a y = 0 := by
  unfold change
  split_ifs <;> simp [tilt]

def Known (p : Policy A Y S) := ∀ a y, p.read word a y =
  law (word ++ [a]) y - common law word y

theorem unit_bounds (b : Bool) (x y t : Y) :
    0 ≤ (1/3 : ℚ) + tilt e b * (point x t - point y t) := by
  cases b <;> unfold point tilt <;> split_ifs <;> linarith [e.lo,e.hi]

theorem valid_change {p : Policy A Y S} (hp : p.legal) (h : Known p)
    (b : Bool) (a : A) (y : Y) :
    0 ≤ p.read word a y + change e b a y := by
  have hn := (table hp word).pos a y
  have pair (x t : Y) (hx : p.read word a x = 1/3) (ht : p.read word a t = 1/3) :
      0 ≤ p.read word a y + tilt e b * (point x y - point t y) := by
    by_cases hy : y = x
    · rw [hy,hx]
      exact unit_bounds e b _ _ _
    by_cases hz : y = t
    · rw [hz,ht]
      exact unit_bounds e b _ _ _
    simpa [point,hy,hz] using hn
  obtain ⟨e0,e1,er,el⟩ := cells
  unfold change
  by_cases h0 : a = 0
  · rw [if_pos h0]
    exact pair _ _ (by rw [h0,h,e0]) (by rw [h0,h,er])
  rw [if_neg h0]
  by_cases h1 : a = 1
  · rw [if_pos h1]
    exact pair _ _ (by rw [h1,h,e1]) (by rw [h1,h,el])
  rw [if_neg h1,add_zero]
  exact hn

def plan {p : Policy A Y S} (hp : p.legal) (h : Known p) : Plan p word where
  θ := 1/2
  lo := by decide +kernel
  hi := by decide +kernel
  q b a y := p.read word a y + change e b a y
  law b := by
    refine ⟨valid_change e hp h b,?_⟩
    intro a
    rw [sum_add_distrib,balanced_change,add_zero]
    exact (table hp word).mass a
  average a y := by linarith [cancel_change e a y]

/-- The fair coin is sampled on continuation after letter five.
Both states have positive mass before the sixth read. -/
def SplitAt (p : Policy A Y S) : Prop :=
  p.read word 0 centre = 1/3 ∧ p.read word 1 left = 1/3 ∧
  ∃ s t, s ≠ t ∧ p.reach word s = 1/2 ∧ p.reach word t = 1/2 ∧
    (p.step s).stopRead 0 centre = 1/3 + e.val ∧ (p.step s).stopRead 1 left = 1/3 - e.val ∧
    (p.step t).stopRead 0 centre = 1/3 - e.val ∧ (p.step t).stopRead 1 left = 1/3 + e.val

/-- Expected absolute difference of two joint subprobabilities before
observing letter six. No conditioning on a private state or branch. -/
def spread (p : Policy A Y S) : ℚ := ∑ s, p.reach word s *
    |(p.step s).stopRead 0 centre - (p.step s).stopRead 1 left|

theorem pointwise {p : Policy A Y S} {d : ℕ} (hp : p.legal)
    (hx : p.exactThrough law d) (hz : Minimax.worst law d p = 0)
    (w : Word5) (hw : w.length < d) :
    (∀ y, p.skip w y = common law w y) ∧
      ∀ a y, p.read w a y = law (w ++ [a]) y - common law w y := by
  let v := w ++ List.replicate (d-w.length) (0 : A)
  have hv : v.length = d := by simp only [v,List.length_append,List.length_replicate]; omega
  have he := Minimax.le_worst law d p v hv
  rw [hz, Policy.excess] at he
  have hn (i : ℕ) (hi : i ∈ range v.length) :
      0 ≤ p.cost (v.take i) - benchmark law (v.take i) := by
    apply sub_nonneg.mpr (Policy.benchmark_le hp (hx _ _))
    rw [List.length_take]
    exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hi).trans_eq hv)
  have hm : w.length ∈ range v.length := mem_range.mpr (hw.trans_eq hv.symm)
  have hh := (single_le_sum hn hm).trans he
  have htake : v.take w.length = w := by simp [v]
  rw [htake] at hh
  have hs := (Policy.tight_iff hp (hx _ hw)).mp
    (le_antisymm (sub_nonpos.mp hh) (Policy.benchmark_le hp (hx _ hw)))
  refine ⟨hs,?_⟩
  intro a y
  rw [← hs y]
  exact eq_sub_of_add_eq' (hx w hw a y)

theorem known_of_optimal {p : Policy A Y S} {d : ℕ} (hd : 5 < d) (hp : p.legal)
    (hx : p.exactThrough law d) (hz : Minimax.worst law d p = 0) : Known p := by
  exact (pointwise hp hx hz word hd).2

/-- Only the two compared cells, and only on the support of the reach law. -/
def PositivePair (p : Policy A Y S) : Prop :=
  ∀ s, 0 < p.reach word s →
    0 < (p.step s).stopRead 0 centre ∧ 0 < (p.step s).stopRead 1 left

theorem zero_iff {p : Policy A Y S} (hp : p.legal) :
    spread p = 0 ↔
      ∀ s, 0 < p.reach word s → (p.step s).stopRead 0 centre = (p.step s).stopRead 1 left := by
  have hn := (Policy.reach_dist hp word).1
  unfold spread
  rw [sum_eq_zero_iff_of_nonneg (fun s _ => mul_nonneg (hn s) (abs_nonneg _))]
  constructor
  · intro h s hs
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp (h s (mem_univ s))).resolve_left hs.ne'))
  · intro h s _
    rcases (hn s).eq_or_lt with he | he
    · rw [← he,zero_mul]
    rw [h s he,sub_self,abs_zero,mul_zero]

theorem endpoint_iff {p : Policy A Y S} (hp : p.legal) (hk : Known p) :
    spread p = 2/3 ↔
      ∀ s, 0 < p.reach word s →
        (p.step s).stopRead 0 centre = 0 ∨ (p.step s).stopRead 1 left = 0 := by
  have hn := (Policy.reach_dist hp word).1
  have hc : p.read word 0 centre = 1/3 := (hk _ _).trans cells.1
  have hl : p.read word 1 left = 1/3 := (hk _ _).trans cells.2.2.2
  have add : 2/3 = p.read word 0 centre + p.read word 1 left := by
    rw [hc,hl]; decide +kernel
  have aux {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      0 ≤ a+b-|a-b| ∧ (a+b-|a-b| = 0 ↔ a = 0 ∨ b = 0) := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact ⟨by linarith,fun hz => Or.inl (by linarith),by rintro (hz|hz) <;> linarith⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨by linarith,fun hz => Or.inr (by linarith),by rintro (hz|hz) <;> linarith⟩
  have he (s : S) := aux ((hp.2 s).2.1 0 centre) ((hp.2 s).2.1 1 left)
  rw [add,eq_comm,← sub_eq_zero,spread,Policy.read,Policy.read,← sum_add_distrib,← sum_sub_distrib]
  simp only [← mul_add,← mul_sub]
  rw [sum_eq_zero_iff_of_nonneg (fun s _ => mul_nonneg (hn s) (he s).1)]
  constructor
  · intro h s hs
    exact (he s).2.mp ((mul_eq_zero.mp (h s (mem_univ s))).resolve_left hs.ne')
  · intro h s _
    rcases (hn s).eq_or_lt with heq | hlt
    · rw [← heq,zero_mul]
    rw [(he s).2.mpr (h s hlt),mul_zero]

theorem first_five {p : Policy A Y S} {d : ℕ} (hd : 5 < d) (hp : p.legal)
    (hx : p.exactThrough law d) (hz : Minimax.worst law d p = 0) : Forced p word := by
  intro i
  have hl : (word.take i.val).length < 5 :=
    lt_of_le_of_lt (by rw [List.length_take]; exact min_le_left _ _) i.isLt
  have he := (pointwise hp hx hz _ (hl.trans hd)).1
  have hf (y : Y) : p.skip (word.take i.val) y = 0 :=
    (he y).trans (common_before (by decide) _ hl y)
  simp [Policy.cost,hf]

/-- Every optimal policy has a refinement on just seven extra indices.
The two private rows use the same fair coin for every bias. -/
theorem refine_preserves {p : Policy A Y S} {d : ℕ} (hd : 5 < d) (hp : p.legal)
    (hx : p.exactThrough law d) (hz : Minimax.worst law d p = 0) :
    Fintype.card (New word S) = Fintype.card S + 7 ∧
    ∃ q : Policy A Y (New word S), q.legal ∧ Same p q ∧
      SplitAt e q ∧ spread q = 2 * e.val ∧ (e.val < 1/3 → PositivePair q) := by
  have h := known_of_optimal hd hp hx hz
  have hf := first_five hd hp hx hz
  let f := plan e hp h
  let q := ObservedSplit.refine f
  have hs : Same p q := same f hp hf
  have hr : q.reach word = coin f := (reach f word).trans (stage_done f)
  let t (b : Bool) : New word S := bit word b
  have hc : p.read word 0 centre = 1/3 := (h _ _).trans cells.1
  have hl : p.read word 1 left = 1/3 := (h _ _).trans cells.2.2.2
  have cr : centre ≠ right := by decide +kernel
  have cl : left ≠ centre := by decide +kernel
  have c (b : Bool) : (q.step (t b)).stopRead 0 centre = 1/3 + tilt e b := by
    change p.read word 0 centre + change e b 0 centre = _
    simp [hc,change,point,cr]
  have l (b : Bool) : (q.step (t b)).stopRead 1 left = 1/3 - tilt e b := by
    change p.read word 1 left + change e b 1 left = _
    simp [hl,change,point,cl,sub_eq_add_neg]
  refine ⟨?_,q,legal f hp hf,hs,?_,?_,?_⟩
  · rw [ObservedSplit.card]
    change 5 + 2 + Fintype.card S = _
    omega
  · refine ⟨((hs word).2 _ _).trans hc,((hs word).2 _ _).trans hl,
      t true,t false,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [t,bit]
    · rw [hr]
      simp [coin,f,plan,t,bit,point]
    · rw [hr]
      simp [coin,f,plan,t,bit,point]
      decide +kernel
    · exact c _
    · exact l _
    · rw [c];simp [tilt,sub_eq_add_neg]
    · rw [l];simp [tilt,sub_eq_add_neg]
  · change gap (ObservedSplit.refine f) word 0 1 centre left = _
    apply get_gap
    intro b
    change |(q.step (t b)).stopRead 0 centre - (q.step (t b)).stopRead 1 left| = _
    rw [c,l]
    cases b
    · rw [abs_of_nonpos (by simp [tilt];linarith [e.lo])]
      simp [tilt]
      ring
    rw [abs_of_nonneg (by simp [tilt];linarith [e.lo])]
    simp [tilt]
    ring
  · intro hlt i hi
    have hu : ∀ b, 0 < (q.step (t b)).stopRead 0 centre ∧ 0 < (q.step (t b)).stopRead 1 left := by
      intro b
      rw [c,l]
      cases b <;> simp only [tilt,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith [e.lo]
    rcases support f hi with rfl|rfl
    · exact hu true
    · exact hu false

def Fibre (p : Policy A Y S) (strict : Bool) : Set ℚ :=
  ObservedSplit.fibre p word 0 1 centre left strict

theorem fibre_exact {p : Policy A Y S} {d : ℕ} (hd : 5 < d) (hp : p.legal)
    (hx : p.exactThrough law d) (hz : Minimax.worst law d p = 0) (strict : Bool) :
    Fibre p strict = {v : ℚ | 0 ≤ v ∧ v ≤ 2/3 ∧ (strict = true → v < 2/3)} := by
  ext v
  constructor
  · intro hm
    have hu := upper hp word (a := 0) (b := 1) (y := centre) (z := left)
      (Or.inl (by decide)) strict hm
    obtain ⟨⟨hl,hh⟩,ht⟩ := hu
    have h := known_of_optimal hd hp hx hz
    have hc : p.read word 0 centre = 1/3 := (h _ _).trans cells.1
    have hx' : p.read word 1 left = 1/3 := (h _ _).trans cells.2.2.2
    exact ⟨(abs_nonneg _).trans hl,by linarith [(le_min_iff.mp hh).1],fun h => by linarith [ht h]⟩
  · rintro ⟨h0,h1,hlt⟩
    let δ : Bias := ⟨v/2, by linarith, by linarith⟩
    obtain ⟨_,q,hq,hobs,_,he,hpos⟩ := refine_preserves δ hd hp hx hz
    refine ⟨_,inferInstance,q,hq,hobs,?_,?_⟩
    · exact he.trans (by change 2 * (v/2) = v; ring)
    · intro h
      exact hpos (by change v/2 < 1/3; linarith [hlt h])

/-- Equality of terminal observations preserves the minimax objective
at any horizon, without assuming the two policies are optimal. -/
theorem sameWorst {T : Type} [Fintype T] {p : Policy A Y S} {q : Policy A Y T}
    (h : Same p q) (d : ℕ) : Minimax.worst law d q = Minimax.worst law d p := by
  have he (u : Word5) : q.excess law u = p.excess law u := by
    simp only [Policy.excess,same_cost h]
  obtain ⟨u,hu,heu⟩ := Minimax.attains law d p
  obtain ⟨v,hv,hev⟩ := Minimax.attains law d q
  exact le_antisymm (by rw [← hev,he]; exact Minimax.le_worst _ _ _ _ hv)
    (by rw [← heu,← he]; exact Minimax.le_worst _ _ _ _ hu)

open CF6753.Sparse.Horizon

def Alternative (d : ℕ) : Prop :=
  ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T),
    letI := ft
    p.legal ∧ p.exactThrough law d ∧
    (∀ w : Word5, w.length < d → p.cost w = benchmark law w) ∧
    (∀ w : Word5, w.length ≤ d → p.excess law w = 0) ∧
    Minimax.worst law d p = 0 ∧ SplitAt e p

theorem alternate {d : ℕ} (hd : 5 < d) (att : Attained d) : Alternative e d := by
  obtain ⟨S,ft,p,hp,_,hx,hs,hz⟩ := att
  letI := ft
  have hw : Minimax.worst law d p = 0 := by
    obtain ⟨w,hw,h⟩ := Minimax.attains law d p
    exact h.symm.trans (hz w hw.le)
  obtain ⟨_,q,hq,obs,he,_,_⟩ := refine_preserves e hd hp hx hw
  refine ⟨_,inferInstance,q,hq,?_,?_,?_,(sameWorst obs d).trans hw,he⟩
  · intro w hw a y
    rw [Policy.answer,(obs w).1,(obs w).2]
    exact hx w hw a y
  · intro w hw
    exact (same_cost obs w).trans (hs w hw).1
  · intro w hw
    simpa only [Policy.excess,same_cost obs,law] using hz w hw

def RangeAt (d : ℕ) (strict : Bool) : Set ℚ :=
  {v | ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T),
    letI := ft
    p.legal ∧ p.exactThrough law d ∧ Minimax.worst law d p = 0 ∧
      (strict = true → PositivePair p) ∧ spread p = v}

theorem range_exact {d : ℕ} (hd : 5 < d) (att : Attained d) (strict : Bool) :
    RangeAt d strict = {v : ℚ | 0 ≤ v ∧ v ≤ 2/3 ∧ (strict = true → v < 2/3)} := by
  ext v
  constructor
  · rintro ⟨T,ft,p,hp,hx,hz,hpos,rfl⟩
    letI := ft
    rw [← fibre_exact hd hp hx hz strict]
    exact ⟨T,ft,p,hp,fun _ => ⟨fun _ => rfl,fun _ _ => rfl⟩,rfl,hpos⟩
  · intro hv
    obtain ⟨S,ft,p,hp,_,hx,_,hz⟩ := att
    letI := ft
    have hw : Minimax.worst law d p = 0 := by
      obtain ⟨w,hw,h⟩ := Minimax.attains law d p
      exact h.symm.trans (hz w hw.le)
    rw [← fibre_exact hd hp hx hw strict] at hv
    obtain ⟨T,ft',q,hq,obs,he,hpos⟩ := hv
    letI := ft'
    refine ⟨T,ft',q,hq,?_,(sameWorst obs d).trans hw,hpos,he⟩
    intro w hw a y
    rw [Policy.answer,(obs w).1,(obs w).2]
    exact hx w hw a y

def Spreads (d : ℕ) := RangeAt d false
def StrictSpreads (d : ℕ) := RangeAt d true

theorem spread_exact {d : ℕ} (hd : 5 < d) (att : Attained d) :
    Spreads d = {v : ℚ | 0 ≤ v ∧ v ≤ 2/3} := by
  simp [Spreads,range_exact hd att]

theorem strict_exact {d : ℕ} (hd : 5 < d) (att : Attained d) :
    StrictSpreads d = {v : ℚ | 0 ≤ v ∧ v < 2/3} := by
  rw [StrictSpreads,range_exact hd att true]
  ext v
  exact ⟨fun h => ⟨h.1,h.2.2 rfl⟩,fun h => ⟨h.1,h.2.le,fun _ => h.2⟩⟩

end
end CF6753.PrivateCoin
