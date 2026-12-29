import CF6753.Glue
import TwoRows

/-!
Two private rows at a fully observed prefix.

Ilmar Yunusov, 2026. MIT.
The construction stores the length of the matched prefix only until the
first mismatch. It can reuse the original machine thereafter. It adds
exactly |w|+2 indices, including possible unreachable ones. All comparisons
are made on fixed stopped words.
-/
namespace CF6753.ObservedSplit
open Finset Stitch
noncomputable section
open scoped Classical

variable {A Y S T : Type} [Fintype Y] [Fintype S] [Fintype T]

def Same (p : Policy A Y S) (q : Policy A Y T) : Prop :=
  ∀ u : List A, (∀ y, q.skip u y = p.skip u y) ∧ ∀ a y, q.read u a y = p.read u a y

/-- Only the strict prefixes of this particular word must be read surely. -/
def Forced (p : Policy A Y S) (w : List A) : Prop :=
  ∀ i : Fin w.length, p.cost (w.take i.val) = 1

def gap (p : Policy A Y S) (w : List A) (a b : A) (y z : Y) : ℚ :=
  ∑ s, p.reach w s * |(p.step s).stopRead a y - (p.step s).stopRead b z|

def fibre (p : Policy A Y S) (w : List A) (a b : A) (y z : Y) (strict : Bool) : Set ℚ :=
  {d | ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T),
    letI := ft
    q.legal ∧ Same p q ∧ gap q w a b y z = d ∧
    (strict = true → ∀ i, 0 < q.reach w i →
      0 < (q.step i).stopRead a y ∧ 0 < (q.step i).stopRead b z)}

theorem same_cost {p : Policy A Y S} {q : Policy A Y T} (h : Same p q) (w : List A) :
    q.cost w = p.cost w := by
  exact congrArg (1 - ·) (sum_congr rfl fun y _ => (h w).1 y)

theorem table {p : Policy A Y S} (hp : p.legal) (w : List A) :
    TwoRows.Table (p.cost w) (p.read w) := by
  refine ⟨fun a y => ?_,fun a => (Policy.cost_read hp w a).symm⟩
  exact sum_nonneg fun s _ => mul_nonneg ((Policy.reach_dist hp w).1 s) ((hp.2 s).2.1 a y)

theorem components {p : Policy A Y S} (hp : p.legal) (s : S) :
    TwoRows.Table (1-∑ y, (p.step s).stopSkip y) (p.step s).stopRead :=
  ⟨(hp.2 s).2.1,fun a => eq_sub_of_add_eq' ((hp.2 s).2.2.2.2.2.2 a)⟩

theorem upper {p : Policy A Y S} (hp : p.legal) (w : List A) {a b : A} {y z : Y}
    (hne : a ≠ b ∨ y ≠ z) (strict : Bool) :
    fibre p w a b y z strict ⊆
      {d | d ∈ TwoRows.Interval (p.cost w) (p.read w a y) (p.read w b z) ∧
       (strict = true → d < p.read w a y + p.read w b z)} := by
  rintro d ⟨T,ft,q,hq,hs,hg,hpos⟩
  letI := ft
  have hd := Policy.reach_dist hq w
  have hm : gap q w a b y z ∈ TwoRows.Mixtures (p.read w) a b y z :=
    ⟨T,ft,q.reach w,_,_,hd.1,hd.2,components hq,(hs w).2,rfl⟩
  rw [← hg]
  refine ⟨TwoRows.bound (table hp w) a b y z hm,fun h => ?_⟩
  have hu : gap q w a b y z ∈ TwoRows.Positive (p.read w) a b y z :=
    ⟨T,ft,q.reach w,_,_,hd.1,hd.2,components hq,(hs w).2,hpos h,rfl⟩
  rw [TwoRows.positive_range (table hp w) hne] at hu
  exact hu.2

def mean (p : Policy A Y S) (w : List A) : Row A Y S where
  stopSkip := p.skip w
  stopRead := p.read w
  goSkip t := ∑ s, p.reach w s * (p.step s).goSkip t
  goRead a t := ∑ s, p.reach w s * (p.step s).goRead a t

omit [Fintype Y] in
theorem weighted (v : S → ℚ) (f : S → T → ℚ) :
    (∑ x, ∑ s, v s * f s x) = ∑ s, v s * ∑ x, f s x := by
  rw [sum_comm]
  exact sum_congr rfl fun s _ => (mul_sum _ _ _).symm

theorem balanced {p : Policy A Y S} (hp : p.legal) (w : List A) :
    (mean p w).balanced 1 := by
  have hd := Policy.reach_dist hp w
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro y
    exact sum_nonneg fun s _ => mul_nonneg (hd.1 s) ((hp.2 s).1 y)
  · intro a y
    exact sum_nonneg fun s _ => mul_nonneg (hd.1 s) ((hp.2 s).2.1 a y)
  · intro t
    exact sum_nonneg fun s _ => mul_nonneg (hd.1 s) ((hp.2 s).2.2.1 t)
  · intro a t
    exact sum_nonneg fun s _ => mul_nonneg (hd.1 s) ((hp.2 s).2.2.2.1 a t)
  · simp only [mean, Policy.skip]
    rw [weighted (p.reach w) (fun s => (p.step s).stopSkip),
      weighted (p.reach w) (fun s => (p.step s).goSkip)]
    exact sum_congr rfl fun s _ => congrArg (p.reach w s * ·) (hp.2 s).2.2.2.2.1
  · intro a
    simp only [mean,Policy.read]
    rw [weighted (p.reach w) (fun s => (p.step s).stopRead a),
      weighted (p.reach w) (fun s => (p.step s).goRead a)]
    exact sum_congr rfl fun s _ => congrArg (p.reach w s * ·) ((hp.2 s).2.2.2.2.2.1 a)
  · intro a
    simp only [mean,Policy.skip,Policy.read]
    rw [weighted (p.reach w) (fun s => (p.step s).stopSkip),
      weighted (p.reach w) (fun s => (p.step s).stopRead a), ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl ?_) hd.2
    intro s _
    rw [← mul_add, (hp.2 s).2.2.2.2.2.2 a, mul_one]


def Initial (u w : List A) : Prop := ∃ v, u ++ v = w
theorem hit {u w : List A} (h : Initial u w) : w.take u.length = u := by
  obtain ⟨v,rfl⟩ := h
  simp

theorem done {u w : List A} (h : Initial u w) (h' : ¬ u.length < w.length) : u = w := by
  obtain ⟨v,rfl⟩ := h
  simp only [List.length_append] at h'
  have hv : v.length = 0 := by omega
  rw [List.length_eq_zero_iff.mp hv,List.append_nil]

theorem miss {u w : List A} (h : ¬ Initial u w) (a : A) : ¬ Initial (u++[a]) w := by
  rintro ⟨v,hv⟩
  exact h ⟨a::v, by simpa only [List.append_assoc,List.singleton_append] using hv⟩

theorem later (w : List A) (a : A) : ¬ Initial (w++[a]) w := by
  rintro ⟨v,hv⟩
  have he := congrArg List.length hv
  simp only [List.length_append,List.length_singleton] at he
  omega

abbrev New (w : List A) (S : Type) := Fin w.length ⊕ Bool ⊕ S
variable {w : List A}

def pre (i : Fin w.length) : New w S := .inl i
def bit (w : List A) (b : Bool) : New w S := .inr (.inl b)
def back (w : List A) (s : S) : New w S := .inr (.inr s)

theorem card (w : List A) (S : Type) [Fintype S] :
    Fintype.card (New w S) = w.length + 2 + Fintype.card S := by
  simp [New,Nat.add_assoc]

structure Plan (p : Policy A Y S) (w : List A) where
  θ : ℚ
  lo : 0 ≤ θ
  hi : θ ≤ 1
  q : Bool → A → Y → ℚ
  law : ∀ b, TwoRows.Table (p.cost w) (q b)
  average : ∀ a y, θ * q true a y + (1-θ) * q false a y = p.read w a y

variable {p : Policy A Y S} (e : Plan p w)

def coin (i : New w S) : ℚ :=
  e.θ * point (bit w true) i + (1-e.θ) * point (bit w false) i

theorem coin_dist : Dist (coin e) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg e.lo ((point_dist _).1 _))
      (mul_nonneg (sub_nonneg.mpr e.hi) ((point_dist _).1 _))
  · unfold coin
    rw [sum_add_distrib,← mul_sum,← mul_sum,(point_dist _).2,(point_dist _).2]
    ring

theorem coin_eval (f : New w S → ℚ) :
    (∑ i, coin e i * f i) = e.θ * f (bit w true) + (1-e.θ) * f (bit w false) := by
  simp only [coin,add_mul,mul_assoc,sum_add_distrib,← mul_sum,point_eval]

def stage (u : List A) : New w S → ℚ :=
  if Initial u w then
    if h : u.length < w.length then point (pre (w := w) ⟨u.length,h⟩)
    else coin e
  else push (back w) (p.reach u)

theorem stage_dist (hp : p.legal) (u : List A) : Dist (stage e u) := by
  unfold stage
  split
  · split
    · exact point_dist _
    · exact coin_dist e
  · have hd := Policy.reach_dist hp u
    exact ⟨push_nonneg _ hd.1,(sum_push _ _).trans hd.2⟩

theorem stage_done : stage e w = coin e := by
  have h : Initial w w := ⟨[],List.append_nil _⟩
  rw [stage,if_pos h,dif_neg (lt_irrefl _)]

def special (b : Bool) : Row A Y S := {mean p w with stopRead := e.q b}

theorem special_ok (hp : p.legal) (b : Bool) : (special e b).balanced 1 := by
  obtain ⟨sk,_,gs,gr,hs,hr,ht⟩ := balanced hp w
  refine ⟨sk,(e.law b).pos,gs,gr,hs,?_,?_⟩
  · intro a
    exact ((e.law b).mass a).trans ((Policy.cost_read hp w a).trans (hr a))
  · intro a
    rw [show (special e b).stopRead = e.q b from rfl,(e.law b).mass a,Policy.cost_read hp w a]
    exact ht a

def refine (e : Plan p w) : Policy A Y (New w S) where
  init := stage e []
  step
    | .inl i => {
      stopSkip := fun _ => 0
      stopRead := p.read (w.take i.val)
      goSkip := fun _ => 0
      goRead := fun a => stage e (w.take i.val ++ [a]) }
    | .inr (.inl b) => liftRow (Equiv.refl _) (Equiv.refl _) (back w) (special e b)
    | .inr (.inr s) => liftRow (Equiv.refl _) (Equiv.refl _) (back w) (p.step s)

theorem legal (hp : p.legal) (hf : Forced p w) : (refine e).legal := by
  refine ⟨stage_dist e hp _,?_⟩
  rintro (i | (b | s))
  · refine ⟨fun _ => le_rfl,(table hp _).pos,fun _ => le_rfl,
      fun a => (stage_dist e hp (w.take i.val ++ [a])).1,?_,?_,?_⟩
    · simp [refine]
    · intro a
      exact ((table hp _).mass a).trans ((hf i).trans (stage_dist e hp _).2.symm)
    · intro a
      simp only [refine,sum_const_zero,zero_add]
      exact ((table hp _).mass a).trans (hf i)
  · exact liftRow_balanced _ _ _ (special_ok e hp b)
  exact liftRow_balanced _ _ _ (hp.2 s)

theorem restart (a : A) :
    (refine e).advance (coin e) a = push (back w) (p.reach (w++[a])) := by
  funext t
  rw [Policy.advance,coin_eval,Policy.reach_snoc]
  have h (b : Bool) :
      ((refine e).step (bit w b)).goSkip t + ((refine e).step (bit w b)).goRead a t =
        push (back w) (p.advance (p.reach w) a) t := by
    change push (back w) (mean p w).goSkip t + push (back w) ((mean p w).goRead a) t = _
    simp only [mean,push,Policy.advance,mul_add,sum_add_distrib]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by split <;> simp
  rw [h,h]
  ring

theorem reach (u : List A) : (refine e).reach u = stage e u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    rw [Policy.reach_snoc, ih]
    by_cases h : Initial u w
    · by_cases hi : u.length < w.length
      · rw [stage,if_pos h,dif_pos hi]
        funext t
        rw [Policy.advance,point_eval]
        change 0 + stage e (w.take u.length ++ [a]) t = _
        rw [zero_add,hit h]
      rw [done h hi, stage_done, restart,stage,if_neg (later w a)]
    rw [stage,if_neg h,stage,if_neg (miss h a),Policy.reach_snoc]
    exact advance_push p (refine e) (Equiv.refl _) (Equiv.refl _) (back w)
      (fun _ => rfl) _ _

theorem same (hp : p.legal) (hf : Forced p w) : Same p (refine e) := by
  intro u
  by_cases h : Initial u w
  · by_cases hi : u.length < w.length
    · have he := reach e u
      rw [stage,if_pos h,dif_pos hi] at he
      have ht : p.cost u = 1 := by
        have h1 := hf ⟨u.length,hi⟩
        change p.cost (w.take u.length) = 1 at h1
        rwa [hit h] at h1
      have hz : ∑ y, p.skip u y = 0 := by
        unfold Policy.cost at ht
        linarith
      constructor
      · intro y
        rw [Policy.skip,he,point_eval]
        exact ((sum_eq_zero_iff_of_nonneg (fun z _ => (balanced hp u).1 z)).mp hz y
          (mem_univ y)).symm
      · intro a y
        rw [Policy.read,he,point_eval]
        change p.read (w.take u.length) a y = _
        rw [hit h]
    rw [done h hi]
    have h1 := (reach e w).trans (stage_done e)
    constructor
    · intro y
      rw [Policy.skip,h1,coin_eval]
      change e.θ * p.skip w y + (1-e.θ) * p.skip w y = _
      ring
    · intro a y
      rw [Policy.read,h1,coin_eval]
      exact e.average _ _
  have h1 := reach e u
  rw [stage,if_neg h] at h1
  constructor
  · intro y
    rw [Policy.skip,h1,push_eval]
    rfl
  · intro a y
    rw [Policy.read,h1,push_eval]
    rfl

theorem support {i : New w S} (hi : 0 < (refine e).reach w i) :
    i = bit w true ∨ i = bit w false := by
  rw [reach,stage_done] at hi
  by_contra hn
  push_neg at hn
  simp [coin,point,hn.1,hn.2] at hi

theorem get_gap (a b : A) (y z : Y) (d : ℚ)
    (h : ∀ i, |e.q i a y - e.q i b z| = d) : gap (refine e) w a b y z = d := by
  rw [gap,reach,stage_done,coin_eval]
  change e.θ * |e.q true a y - e.q true b z| + (1-e.θ) * |e.q false a y - e.q false b z| = d
  rw [h,h]
  ring

/-- A witness on a prescribed small extension of any given machine.
There is no requirement about what the given machine did with its past
private trace. The entire joint law of the last decision and answer is
preserved on every fixed stopped word. -/
theorem insert (hp : p.legal) (hf : Forced p w) {a b : A} {y z : Y}
    (hne : a ≠ b ∨ y ≠ z) {d : ℚ}
    (hd : d ∈ TwoRows.Interval (p.cost w) (p.read w a y) (p.read w b z)) :
    ∃ q : Policy A Y (New w S), q.legal ∧ Same p q ∧ gap q w a b y z = d ∧
      ∀ i, 0 < q.reach w i →
        |(q.step i).stopRead a y - (q.step i).stopRead b z| = d ∧
        (q.step i).stopRead a y + (q.step i).stopRead b z = p.read w a y + p.read w b z := by
  obtain ⟨θ,f,g,hθ,kθ,hf',hg',hm,sf,sg,df,dg⟩ := TwoRows.realize (table hp w) hne hd
  let e : Plan p w := ⟨θ,hθ,kθ,fun i => if i then f else g,by
    rintro (_|_)
    · exact hg'
    · exact hf', hm⟩
  refine ⟨refine e,legal e hp hf,same e hp hf,get_gap e a b y z d ?_,?_⟩
  · rintro (_|_)
    · exact dg
    · exact df
  · intro i hi
    rcases support e hi with rfl|rfl
    · exact ⟨df,sf⟩
    · exact ⟨dg,sg⟩

theorem exact_range (hp : p.legal) (hf : Forced p w) {a b : A} {y z : Y}
    (hne : a ≠ b ∨ y ≠ z) (strict : Bool) :
    fibre p w a b y z strict =
      {d | d ∈ TwoRows.Interval (p.cost w) (p.read w a y) (p.read w b z) ∧
       (strict = true → d < p.read w a y + p.read w b z)} := by
  refine Set.Subset.antisymm (upper hp w hne strict) ?_
  rintro d ⟨h,hpos⟩
  obtain ⟨q,hq,hs,hg,ht⟩ := insert hp hf hne h
  refine ⟨_,inferInstance,q,hq,hs,hg,?_⟩
  intro hi i hreach
  obtain ⟨ha,hb⟩ := ht i hreach
  have hc : |(q.step i).stopRead a y - (q.step i).stopRead b z| <
    (q.step i).stopRead a y + (q.step i).stopRead b z := by
    rw [ha,hb]
    exact hpos hi
  obtain ⟨hl,hu⟩ := abs_lt.mp hc
  exact ⟨by linarith,by linarith⟩

end
end CF6753.ObservedSplit
