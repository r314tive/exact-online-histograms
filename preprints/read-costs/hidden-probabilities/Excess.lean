import PrivateCoin
import Redirect

/-!
Cost and private discrepancy at 00112. No optimality hypothesis in the
local theorem. Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.PrivateCoin
open Finset Stitch ObservedSplit
noncomputable section
open scoped Classical

variable {S : Type} [Fintype S] {p : Policy A Y S} {d : ℕ}

def overpay (p : Policy A Y S) : ℚ := p.cost word - 5/6

theorem numbers :
    common law word centre = 1/6 ∧ law (word++[0]) centre = 1/2 ∧
    law (word++[1]) left = 1/3 ∧ left ≠ centre ∧
    (∑ i, (centre i).val) = 5 ∧ ∀ i, word.count i = (centre i).val := by
  decide +kernel

theorem only_centre (y : Y) (h : y ≠ centre) : common law word y = 0 := by
  have hn : 0 ≤ common law word y := by
    apply le_min'
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact target_nonneg _ _ _ _
  by_contra hb
  have hs (a : A) : (fun i => (y i).val) ∈ targetSupport 5 5 (word++[a]) := by
    apply (target_pos_iff_mem _ _ _ _).mp
    have hu : common law word y ≤ law (word++[a]) y :=
      min'_le _ _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
    exact lt_of_lt_of_le (lt_of_le_of_ne hn (Ne.symm hb)) hu
  obtain ⟨_,_,_,_,hc,hcounts⟩ := numbers
  have ht : ∑ i, (y i).val = 5 := size_of_mem_targetSupport (hs 0)
  have he (i : A) : (y i).val ≤ (centre i).val := by
    obtain ⟨a,ha⟩ := exists_ne i
    obtain ⟨s,_,hx⟩ := mem_image.mp (hs a)
    have h1 : (y i).val = sampleHist (word++[a]) s i := (congrFun hx i).symm
    rw [h1,← hcounts i]
    have h2 : (word++[a]).count i = word.count i := by
      simp [List.count_append,List.count_singleton,ha]
    rw [← h2,← sampleHist_univ]
    exact card_le_card (filter_subset_filter _ (subset_univ s))
  have hh := (sum_eq_sum_iff_of_le (fun i _ => he i)).mp (ht.trans hc.symm)
  exact h (funext fun i => Fin.ext (hh i (mem_univ i)))

theorem benchmark_word : benchmark law word = 5/6 := by
  rw [benchmark,sum_eq_single centre]
  · rw [numbers.1]
    decide +kernel
  · exact fun y _ hy => only_centre y hy
  simp

theorem facts (hp : p.legal) (he : p.exactAt law word) :
    0 ≤ overpay p ∧ overpay p ≤ 1/6 ∧
    p.cost word = 5/6 + overpay p ∧
    p.read word 0 centre = 1/3 + overpay p ∧ p.read word 1 left = 1/3 := by
  have hz (y : Y) (hy : y ≠ centre) : p.skip word y = 0 :=
    le_antisymm ((Policy.skip_le hp he y).trans_eq (only_centre y hy)) ((balanced hp word).1 y)
  have hc : p.cost word = 1 - p.skip word centre := by
    rw [Policy.cost,sum_eq_single centre]
    · exact fun y _ hy => hz y hy
    simp
  have hs := Policy.benchmark_le hp he
  rw [benchmark_word] at hs
  have ha := he 0 centre
  have hb := he 1 left
  obtain ⟨_,h0,h1,hl,_⟩ := numbers
  rw [Policy.answer,h0] at ha
  rw [Policy.answer,h1,hz _ hl,zero_add] at hb
  unfold overpay
  exact ⟨sub_nonneg.mpr hs,by linarith [show 0 ≤ p.skip word centre from (balanced hp word).1 centre],by ring,by linarith,hb⟩

theorem first_exact (hd : 5 < d) (hp : p.legal) (hx : p.exactThrough law d) :
    Forced p word := by
  intro i
  have hl : (word.take i.val).length < 5 :=
    lt_of_le_of_lt (by rw [List.length_take]; exact min_le_left _ _) i.isLt
  exact Policy.forced_cost_before hp (hx _ (hl.trans hd)) (by decide) hl

/-- Exact range over the complete terminal observation function of *any*
exact machine, including machines that spend extra reads. -/
theorem fibre_shift (hd : 5 < d) (hp : p.legal) (hx : p.exactThrough law d) (strict : Bool) :
    Fibre p strict = {v : ℚ | overpay p ≤ v ∧ v ≤ 2/3 + overpay p ∧
      (strict = true → v < 2/3 + overpay p)} := by
  obtain ⟨h0,h1,hr,hu,hv⟩ := facts hp (hx word hd)
  rw [Fibre,exact_range hp (first_exact hd hp hx) (Or.inl (show (0 : A) ≠ 1 by decide)),
    hr,hu,hv]
  have ha : |1/3 + overpay p - 1/3| = overpay p := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have hb : (1/3 + overpay p) + 1/3 = 2/3 + overpay p := by ring
  have hc : 2/3 + overpay p ≤ 2*(5/6+overpay p) - (1/3+overpay p) - 1/3 := by linarith
  unfold TwoRows.Interval
  rw [ha,hb,min_eq_left hc]
  ext v
  exact and_assoc

/-- A common rate for the skip mass that is deliberately read and ignored.
The letter still arrives after the decision. -/
def promote (r : Row A Y S) (t : ℚ) : Row A Y S where
  stopSkip y := (1-t) * r.stopSkip y
  stopRead a y := r.stopRead a y + t * r.stopSkip y
  goSkip s := (1-t) * r.goSkip s
  goRead a s := r.goRead a s + t * r.goSkip s

def varied (p : Policy A Y S) (t : S → ℚ) : Policy A Y S where
  init := p.init
  step i := promote (p.step i) (t i)

theorem promote_ok {r : Row A Y S} (hr : r.balanced 1) {t : ℚ} (ht : 0 ≤ t ∧ t ≤ 1) :
    (promote r t).balanced 1 := by
  obtain ⟨sk,rd,gs,gr,h1,h2,h3⟩ := hr
  have hn := sub_nonneg.mpr ht.2
  refine ⟨fun y => mul_nonneg hn (sk y),fun a y => add_nonneg (rd a y) (mul_nonneg ht.1 (sk y)),
    fun i => mul_nonneg hn (gs i),fun a i => add_nonneg (gr a i) (mul_nonneg ht.1 (gs i)),?_,?_,?_⟩
  · simp only [promote,← mul_sum,h1]
  · intro a
    simp only [promote,sum_add_distrib,← mul_sum,h1,h2 a]
  · intro a
    simp only [promote,sum_add_distrib,← mul_sum]
    linarith [h3 a]

theorem varied_ok (hp : p.legal) {t : S → ℚ} (ht : ∀ s, 0 ≤ t s ∧ t s ≤ 1) :
    (varied p t).legal := ⟨hp.1,fun i => promote_ok (hp.2 i) (ht i)⟩

theorem reach_varied (p : Policy A Y S) (t : S → ℚ) (u : Word5) :
    (varied p t).reach u = p.reach u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton v a ih =>
    rw [Policy.reach_snoc,Policy.reach_snoc,ih]
    funext j
    simp only [Policy.advance,varied,promote]
    exact sum_congr rfl fun s _ => by ring

theorem answers_varied (p : Policy A Y S) (t : S → ℚ) (u : Word5) (a : A) (y : Y) :
    (varied p t).answer u a y = p.answer u a y := by
  rw [Policy.answer,Policy.answer,Policy.skip,Policy.skip,Policy.read,Policy.read,reach_varied,
    ← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [varied,promote]; ring

theorem cost_varied (p : Policy A Y S) (t : S → ℚ) (u : Word5) (b : ℚ)
    (ht : ∀ i, p.reach u i ≠ 0 → t i = b) :
    (varied p t).cost u = p.cost u + b * (1 - p.cost u) := by
  have hs (y : Y) : (varied p t).skip u y = (1-b) * p.skip u y := by
    rw [Policy.skip,Policy.skip,reach_varied,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : p.reach u i = 0
    · simp [h]
    simp only [varied,promote,ht i h]
    ring
  simp only [Policy.cost,hs,← mul_sum]
  ring

/-- Worst excess of an always-read policy, expressed without choosing its states. -/
def slack (v : Word5) : ℚ := ∑ j ∈ range v.length, (1 - benchmark law (v.take j))

theorem words (d : ℕ) : (univ : Finset (List.Vector A d)).Nonempty :=
  ⟨⟨List.replicate d 0,List.length_replicate⟩,mem_univ _⟩

def limit (d : ℕ) : ℚ :=
  (univ.image fun v : List.Vector A d => slack v.val).max' ((words d).image _)

theorem avoids (d : ℕ) : ∃ v : List.Vector A d, v.val.take 5 ≠ word ∧ slack v.val = limit d := by
  obtain ⟨v,_,he⟩ := mem_image.mp (max'_mem _ ((words d).image fun t => slack t.val))
  by_cases hv : v.val.take 5 = word
  · let σ := Equiv.swap (0 : A) 1
    refine ⟨⟨v.val.map σ,by simp [v.property]⟩,?_,?_⟩
    · change (v.val.map σ).take 5 ≠ word
      rw [← List.map_take,hv]
      decide +kernel
    · change slack (v.val.map σ) = _
      refine Eq.trans ?_ he
      simp only [slack,List.length_map,← List.map_take,law,benchmark_boxLaw_relabel]
  exact ⟨v,hv,he⟩

theorem cost_le (hp : p.legal) (u : Word5) : p.cost u ≤ 1 :=
  sub_le_self _ (sum_nonneg (fun y _ => (balanced hp u).1 y))

theorem budget_bounds (hd : 5 < d) (hp : p.legal) (hx : p.exactThrough law d) :
    overpay p ≤ Minimax.worst law d p ∧ Minimax.worst law d p ≤ limit d := by
  constructor
  · let v := word ++ List.replicate (d-5) (0 : A)
    have hw : word.length = 5 := rfl
    have hv : v.length = d := by simp only [v,List.length_append,hw,List.length_replicate]; omega
    have hn (i : ℕ) (hi : i ∈ range v.length) :
        0 ≤ p.cost (v.take i) - benchmark law (v.take i) := by
      apply sub_nonneg.mpr (Policy.benchmark_le hp (hx _ _))
      rw [List.length_take]
      exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hi).trans_eq hv)
    have hi : word.length ∈ range v.length := mem_range.mpr (by omega)
    have hu := (single_le_sum hn hi).trans (Minimax.le_worst law d p v hv)
    have htake : v.take word.length = word := by simp [v]
    rw [htake,benchmark_word] at hu
    exact hu
  · obtain ⟨v,hv,he⟩ := Minimax.attains law d p
    have h : p.excess law v ≤ slack v :=
      sum_le_sum fun i _ => sub_le_sub (cost_le hp (v.take i)) le_rfl
    rw [← he]
    have hm : slack v ∈ (univ.image fun x : List.Vector A d => slack x.val) :=
      mem_image.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩
    exact h.trans (le_max' _ _ hm)

def fixed (ε : ℚ) (v : Word5) : ℚ :=
  ∑ j ∈ range v.length, if v.take j = word then ε else 0

def remaining (v : Word5) : ℚ :=
  ∑ j ∈ range v.length, if v.take j = word then 0 else 1 - benchmark law (v.take j)

theorem one_visit {v : Word5} {i : ℕ} (hi : i ∈ range v.length) (h : v.take i = word) :
    i = 5 := by
  have he := congrArg List.length h
  rw [List.length_take,min_eq_left (mem_range.mp hi).le] at he
  exact he

theorem fixed_le {ε : ℚ} (h : 0 ≤ ε) (v : Word5) : fixed ε v ≤ ε := by
  calc
    fixed ε v ≤ ∑ j ∈ range v.length, if j = 5 then ε else 0 := by
      refine sum_le_sum fun j hj => ?_
      split
      · next he => rw [if_pos (one_visit hj he)]
      split <;> first | exact h | exact le_rfl
    _ ≤ ε := by
      rw [sum_ite_eq']
      split <;> first | exact h | exact le_rfl

theorem at_avoid {v : Word5} (h : v.take 5 ≠ word) (ε : ℚ) :
    fixed ε v = 0 ∧ remaining v = slack v := by
  have hn (j : ℕ) (hj : j ∈ range v.length) : v.take j ≠ word := by
    intro he
    exact h ((one_visit hj he) ▸ he)
  exact ⟨sum_eq_zero fun j hj => if_neg (hn j hj),sum_congr rfl fun j hj => if_neg (hn j hj)⟩

theorem remaining_nonneg (v : Word5) : 0 ≤ remaining v := by
  refine sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  have hn (u : Word5) (y : Y) : 0 ≤ common law u y := by
    apply le_min'
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact target_nonneg _ _ _ _
  rw [benchmark,sub_sub_cancel]
  exact sum_nonneg fun y _ => hn _ y

/-- A rational intermediate-value lemma for a finite maximum of affine functions. -/
theorem crossing {I : Type} [Fintype I] (x y : I → ℚ) (b : ℚ)
    (hx : ∀ i, x i ≤ b) (hy : ∀ i, 0 ≤ y i) (hit : ∃ i, b ≤ x i + y i) :
    ∃ t : ℚ, (0 ≤ t ∧ t ≤ 1) ∧ (∀ i, x i + t * y i ≤ b) ∧ ∃ i, x i + t * y i = b := by
  by_cases h : ∃ i, x i = b
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,fun i => by simpa using hx i,by simpa using h⟩
  let s := univ.filter (fun i => b ≤ x i + y i)
  have hn : s.Nonempty := by
    obtain ⟨i,hi⟩ := hit
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have pos (i : I) (hi : i ∈ s) : 0 < y i := by
    have hu := (mem_filter.mp hi).2
    have hh := lt_of_le_of_ne (hx i) (fun he => h ⟨i,he⟩)
    linarith
  let f (i : I) := (b-x i) / y i
  obtain ⟨j,hj,hmin⟩ := exists_min_image s f hn
  have lt1 : f j ≤ 1 := (div_le_iff₀ (pos j hj)).mpr (by linarith [(mem_filter.mp hj).2])
  refine ⟨f j,⟨div_nonneg (sub_nonneg.mpr (hx _)) (hy _),lt1⟩,?_,j,?_⟩
  · intro i
    by_cases hi : i ∈ s
    · have h' := (le_div_iff₀ (pos i hi)).mp (hmin i hi)
      linarith
    have h' : ¬ b ≤ x i + y i := fun hu => hi (mem_filter.mpr ⟨mem_univ _,hu⟩)
    linarith [mul_le_mul_of_nonneg_right lt1 (hy i)]
  · unfold f
    rw [div_mul_cancel₀ _ (pos j hj).ne']
    ring

theorem interpolate {ε W : ℚ} (h0 : 0 ≤ ε) (he : ε ≤ W) (hu : W ≤ limit d) :
    ∃ t : ℚ, (0 ≤ t ∧ t ≤ 1) ∧
      (∀ v : List.Vector A d, fixed ε v.val + t * remaining v.val ≤ W) ∧
      ∃ v : List.Vector A d, fixed ε v.val + t * remaining v.val = W := by
  obtain ⟨v,hv,hv'⟩ := avoids d
  refine crossing (fun x : List.Vector A d => fixed ε x.val) (fun x => remaining x.val)
    W (fun x => (fixed_le h0 x.val).trans he) (fun x => remaining_nonneg _) ⟨v,?_⟩
  change W ≤ fixed ε v.val + remaining v.val
  rw [(at_avoid hv ε).1,(at_avoid hv ε).2,hv',zero_add]
  exact hu

open CF6753.Sparse.Horizon

/-- Reuse the two states selected by the prefix test, including when
the amount of redundant reading and the private spread are both fixed.
The input machine can be *any* exact zero-excess policy. -/
theorem localized (hd : 5 < d) (hp : p.legal) (hx : p.exactThrough law d)
    (hz : Minimax.worst law d p = 0)
    {ε t v : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (ht : 0 ≤ t ∧ t ≤ 1)
    (hv : ε ≤ v) (hv' : v ≤ 2/3 + ε) :
    ∃ Q : Policy A Y (New word S),
      Q.legal ∧ Q.exactThrough law d ∧ overpay Q = ε ∧ spread Q = v ∧
      (v < 2/3 + ε → PositivePair Q) ∧
      ∀ u : Word5, u.length < d → Q.cost u - benchmark law u =
        (if u = word then ε else 0) + t * (if u = word then 0 else 1 - benchmark law u) := by
  let R (b : ℚ) := varied p (fun _ => b)
  have hc (u : Word5) (h : u.length < d) (b : ℚ) :
      (R b).cost u = benchmark law u + b * (1 - benchmark law u) := by
    have hu := (Policy.tight_iff hp (hx u h)).mpr (pointwise hp hx hz u h).1
    exact (cost_varied p (fun _ => b) u b (fun _ _ => rfl)).trans (by rw [hu])
  have ha (b : ℚ) : (R b).exactThrough law d := by
    intro u hu a y
    exact (answers_varied p _ u a y).trans (hx u hu a y)
  let r := R (6*ε)
  let q := R t
  have hr : r.legal := varied_ok hp (fun _ => ⟨by linarith,by linarith⟩)
  have hq : q.legal := varied_ok hp (fun _ => ht)
  have he (u : Word5) : q.reach u = r.reach u :=
    (reach_varied p _ u).trans (reach_varied p _ u).symm
  have hs : overpay r = ε := by
    rw [overpay,show r = R (6*ε) from rfl,hc word hd,benchmark_word]
    ring
  obtain ⟨_,_,hcost,hu,hb⟩ := facts hr (ha _ word hd)
  rw [hs] at hcost hu
  have hi : v ∈ TwoRows.Interval (r.cost word) (r.read word 0 centre) (r.read word 1 left) := by
    rw [hcost,hu,hb]
    refine ⟨?_,le_min ?_ ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · linarith
    · linarith
  obtain ⟨θ,f,g,hθ,kθ,hf,hg,hm,sf,sg,df,dg⟩ :=
    TwoRows.realize (table hr word) (Or.inl (show (0 : A) ≠ 1 by decide)) hi
  let e : Plan r word := ⟨θ,hθ,kθ,fun i => if i then f else g,by
    rintro (_|_)
    · exact hg
    · exact hf, hm⟩
  let Q := redirect e q
  have forced := first_exact hd hr (ha _)
  have obs := redirect_observes e q he hr forced
  refine ⟨Q,redirect_legal e q hr forced hq,?_,?_,?_,?_,?_⟩
  · intro u uh a y
    rw [Policy.answer,(obs u).1,(obs u).2]
    split <;> exact ha _ u uh a y
  · have hh : Initial word word := ⟨[],List.append_nil _⟩
    have ho := (obs word).1
    rw [if_pos hh] at ho
    change (redirect e q).cost word - _ = _
    simp only [Policy.cost,ho]
    exact hs
  · apply redirect_gap e q he
    rintro (_|_)
    · exact dg
    · exact df
  · intro h i hx'
    have hh : 0 < (ObservedSplit.refine e).reach word i := by
      change 0 < (redirect e q).reach word i at hx'
      rw [reach,← redirect_reach e q he]
      exact hx'
    rw [hu,hb] at sf sg
    have hs' (x y : ℚ) (a : |x-y| = v) (b : x+y = 1/3 + ε + 1/3) : 0 < x ∧ 0 < y := by
      obtain ⟨l,u⟩ := abs_lt.mp (a.trans_lt h)
      constructor <;> linarith
    rcases support e hh with rfl|rfl
    · exact hs' _ _ df sf
    · exact hs' _ _ dg sg
  · intro u h
    let b := if Initial u word then 6*ε else t
    have hskip : ∀ y, Q.skip u y = (R b).skip u y := by
      intro y
      apply ((obs u).1 y).trans
      unfold b
      split <;> rfl
    have hcost' : Q.cost u = (R b).cost u := by simp only [Policy.cost,hskip]
    rw [hcost',hc u h]
    by_cases hw : u = word
    · subst u
      have hh : Initial word word := ⟨[],List.append_nil _⟩
      simp only [b,if_pos hh,if_pos rfl,if_true,benchmark_word]
      ring
    simp only [if_neg hw]
    by_cases hiw : Initial u word
    · have hlt : u.length < word.length := by_contra fun ht' => hw (done hiw ht')
      rw [benchmark_before (K := 5) (by decide) u hlt]
      ring
    rw [show b = t from if_neg hiw]
    ring

theorem construct (hd : 5 < d) (hp : p.legal) (hx : p.exactThrough law d)
    (hz : Minimax.worst law d p = 0) {W ε v : ℚ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (he : ε ≤ W) (hu : W ≤ limit d)
    (h4 : ε ≤ v) (h5 : v ≤ 2/3 + ε) :
    ∃ Q : Policy A Y (New word S), Q.legal ∧ Q.exactThrough law d ∧
      Minimax.worst law d Q = W ∧ overpay Q = ε ∧ spread Q = v ∧
      (v < 2/3 + ε → PositivePair Q) := by
  obtain ⟨t,ht,hle,v',hv⟩ := interpolate h0 he hu
  obtain ⟨Q,hq,hey,ho,hs,hpos,hc⟩ := localized hd hp hx hz h0 h1 ht h4 h5
  have full (u : Word5) (h : u.length = d) :
      Q.excess law u = fixed ε u + t * remaining u := by
    rw [Policy.excess,fixed,remaining,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j hj => hc _ ?_
    rw [List.length_take]
    exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hj).trans_eq h)
  refine ⟨Q,hq,hey,?_,ho,hs,hpos⟩
  obtain ⟨u,hu,hu'⟩ := Minimax.attains law d Q
  apply le_antisymm
  · rw [← hu',full u hu]
    exact hle ⟨u,hu⟩
  rw [← hv,← full v'.val v'.property]
  exact Minimax.le_worst _ _ _ _ v'.property


def Region (d : ℕ) (W ε v : ℚ) (strict : Bool) : Prop :=
  ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T),
    letI := ft
    q.legal ∧ q.exactThrough law d ∧ Minimax.worst law d q = W ∧ overpay q = ε ∧
    spread q = v ∧ (strict = true → PositivePair q)

/-- Joint range for exact policies. The worst excess here is an equality,
not just a budget inequality. -/
theorem region (hd : 5 < d) (att : Attained d) (W ε v : ℚ) (strict : Bool) :
    Region d W ε v strict ↔ 0 ≤ ε ∧ ε ≤ 1/6 ∧ ε ≤ W ∧ W ≤ limit d ∧
      ε ≤ v ∧ v ≤ 2/3 + ε ∧ (strict = true → v < 2/3 + ε) := by
  constructor
  · rintro ⟨S,ft,p,hp,hx,rfl,rfl,rfl,hpos⟩
    letI := ft
    obtain ⟨h0,h1,_⟩ := facts hp (hx word hd)
    have h := budget_bounds hd hp hx
    refine ⟨h0,h1,h.1,h.2,?_⟩
    have hv : spread p ∈ Fibre p strict :=
      ⟨S,ft,p,hp,fun _ => ⟨fun _ => rfl,fun _ _ => rfl⟩,rfl,hpos⟩
    rw [fibre_shift hd hp hx] at hv
    exact hv
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
    obtain ⟨S,ft,p,hp,_,hx,_,hz⟩ := att
    letI := ft
    have hw : Minimax.worst law d p = 0 := by
      obtain ⟨w,hw,h⟩ := Minimax.attains law d p
      exact h.symm.trans (hz w hw.le)
    obtain ⟨q,hq,hey,ho,hs,hv,hpos⟩ := construct hd hp hx hw h0 h1 h2 h3 h4 h5
    exact ⟨_,inferInstance,q,hq,hey,ho,hs,hv,fun h => hpos (h6 h)⟩

/-- Projection to a fixed worst excess. -/
theorem projection (hd : 5 < d) (att : Attained d) (W v : ℚ) (strict : Bool) :
    (∃ ε, Region d W ε v strict) ↔
      0 ≤ W ∧ W ≤ limit d ∧ 0 ≤ v ∧ v ≤ 2/3 + min W (1/6) ∧
      (strict = true → v < 2/3 + min W (1/6)) := by
  constructor
  · rintro ⟨ε,h⟩
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := (region hd att W ε v strict).mp h
    have hu := le_min h2 h1
    exact ⟨h0.trans h2,h3,h0.trans h4,by linarith,fun a => by linarith [h6 a]⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩
    let x := min W (1/6)
    have hx : 0 ≤ x := le_min h0 (by decide +kernel)
    refine ⟨min v x,(region hd att _ _ _ _).mpr ?_⟩
    refine ⟨le_min h2 hx,(min_le_right _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),h1,min_le_left _ _,?_⟩
    rcases le_total v x with h|h
    · rw [min_eq_left h]
      exact ⟨by linarith,fun _ => by linarith⟩
    rw [min_eq_right h]
    exact ⟨h3,h4⟩

end
end CF6753.PrivateCoin
