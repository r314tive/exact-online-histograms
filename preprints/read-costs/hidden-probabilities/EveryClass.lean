import Rectangle

/-! A class-by-class statement for all-length equality of the final-decision law.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical

variable {S : Type} [Fintype S] {p : Policy A Y S}

def tailPolicy (p : Policy A Y S) : Policy A Y S := ⟨p.reach root,p.step⟩

theorem tail_reach (p : Policy A Y S) (w : Word5) :
    (tailPolicy p).reach w = p.reach (root++w) := by
  rw [Policy.reach,Policy.reach,List.foldl_append]
  rfl

theorem tail_good (hp : Optimal p 15) : Good (tailPolicy p) := by
  have hn (w : Word5) (hw : w.length < 10) : (root++w).length < 15 := by
    rw [List.length_append,show root.length = 5 from rfl]
    omega
  refine ⟨⟨Policy.reach_dist hp.1 _,hp.1.2⟩,?_,?_⟩
  · intro w hw a y
    have h := hp.2.1 (root++w) (hn w hw) a y
    rw [Policy.answer,Policy.skip,Policy.read,List.append_assoc] at h
    rw [Policy.answer,Policy.skip,Policy.read,tail_reach]
    exact h
  · intro w hw
    have h := (Policy.tight_iff hp.1 (hp.2.1 _ (hn w hw))).mpr
      (pointwise hp.1 hp.2.1 hp.2.2 _ (hn w hw)).1
    rw [shift_base,← h]
    simp only [Policy.cost,Policy.skip,tail_reach]
    rfl

def skipFlow (p : Policy A Y S) (μ : S → ℚ) (t : S) : ℚ :=
  ∑ s, μ s * (p.step s).goSkip t

def readFlow (p : Policy A Y S) (μ : S → ℚ) (a : A) (t : S) : ℚ :=
  ∑ s, μ s * (p.step s).goRead a t

theorem total_skip (hp : p.legal) (μ : S → ℚ) :
    ∑ t, skipFlow p μ t = ∑ s, μ s * share p s := by
  unfold skipFlow share
  rw [weighted μ (fun s => (p.step s).goSkip)]
  exact sum_congr rfl fun s _ => congrArg (μ s * ·) (hp.2 s).2.2.2.2.1.symm

theorem total_read (hp : p.legal) (μ : S → ℚ) (a : A) :
    ∑ t, readFlow p μ a t = (∑ s, μ s) - ∑ s, μ s * share p s := by
  unfold readFlow
  rw [weighted μ (fun s => (p.step s).goRead a),← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← (hp.2 s).2.2.2.2.2.1 a,(components hp s).mass a, mul_sub,mul_one]
  rfl

theorem four_flows (p : Policy A Y S) (a b : A) (t : S) :
    p.reach (root++[a,b]) t =
      skipFlow p (blind p root) t + readFlow p (blind p root) b t +
      skipFlow p (informed p root a) t + readFlow p (informed p root a) b t := by
  have he : root++[a,b] = (root++[a])++[b] := rfl
  rw [he,Policy.reach_snoc]
  simp only [Policy.advance,decompose,skipFlow,readFlow,add_mul,mul_add,sum_add_distrib]
  ring

theorem native_space (hp : Optimal p 15) :
    Nonempty (Space (tailPolicy p) (hidden p)) := by
  obtain ⟨hl,hu,_⟩ := compressed_bound (by decide) hp.1 hp.2.1 hp.2.2
  obtain ⟨hc,hh⟩ := facts (by decide) hp.1 hp.2.1 hp.2.2
  refine ⟨⟨hl,hu,skipFlow p (blind p root),readFlow p (blind p root),
    (fun a => skipFlow p (informed p root a)),?_,?_,?_,total_skip hp.1 _,?_,?_,?_⟩⟩
  · intro t
    exact sum_nonneg fun s _ => mul_nonneg (blind_pos hp.1 _ s) ((hp.1.2 s).2.2.1 t)
  · intro b t
    exact sum_nonneg fun s _ => mul_nonneg (blind_pos hp.1 _ s) ((hp.1.2 s).2.2.2.1 b t)
  · intro a t
    exact sum_nonneg fun s _ => mul_nonneg (informed_pos hp.1 _ _ s) ((hp.1.2 s).2.2.1 t)
  · intro b
    rw [total_read hp.1,blind_sum hp.1,hc,show (1:ℚ)-5/6 = 1/6 by decide +kernel]
    rfl
  · intro a
    have h : test p (root++[a]) (share p) = 2/7 := by
      rw [test,sum_share,(hh a).1]
      decide +kernel
    rw [peel] at h
    rw [total_skip hp.1]
    exact eq_sub_of_add_eq' h
  · intro a b t
    rw [tail_reach,four_flows]
    exact le_add_of_nonneg_right (sum_nonneg fun s _ =>
      mul_nonneg (informed_pos hp.1 _ _ s) ((hp.1.2 s).2.2.2.1 b t))

theorem splice_original (hp : Optimal p 15) {T : Type} [Fintype T] {q : Policy A Y T}
    (hs : Same (tailPolicy p) q) :
    Same p (Splice.combined p q root) := by
  intro u
  by_cases hu : ∃ v, u = root++v
  · obtain ⟨v,rfl⟩ := hu
    obtain ⟨h0,h1⟩ := Splice.new_observations p q root v
    constructor
    · intro y
      rw [h0,(hs v).1,Policy.skip,tail_reach]
      rfl
    intro a y
    rw [h1,(hs v).2,Policy.read,tail_reach]
    rfl
  exact Splice.old_observations p q root (forced_root hp) hp.1 u hu

theorem at_fixed_trace (hp : Optimal p 15) {v : ℚ} (hv : 0 ≤ v)
    (hu : v ≤ 1/7 + 2*hidden p) :
    ∃ q : Policy A Y (Splice.States root S (Phases S)),
      Optimal q 15 ∧ Same p q ∧ hidden q = hidden p ∧ probe q = v ∧
        (v < 1/7 + 2*hidden p → positive q) := by
  obtain ⟨e⟩ := native_space hp
  have ht := tail_good hp
  obtain ⟨c⟩ := choose e ht hv hu
  have hs := splice_original hp (machine_same e c)
  exact ⟨_,equal_optimal hp (Splice.legal _ _ _ hp.1 (machine_ok e c ht)
    (forced_root hp)) hs,hs,(new_trace _ _).trans (machine_twice e c),
    (Splice.new_gap _ _ _ _ _ _ _ _).trans (machine_probe e c),
    fun h => Splice.new_positive _ _ _ [1] _ _ _ _ (machine_positive e c h)⟩

/-- All other terminal restrictions on the two discrepancies reduce to
the attainable probability of a double skip in the same class. -/
def possible (p : Policy A Y S) (x : ℚ) : Prop :=
  ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T),
    letI := ft
    q.legal ∧ Same p q ∧ hidden q = x

def onClass (p : Policy A Y S) (u x v : ℚ) (a b : Bool) : Prop :=
  ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T),
    letI := ft
    q.legal ∧ Same p q ∧ spread q = u ∧ hidden q = x ∧ probe q = v ∧
      (a = true → PositivePair q) ∧ (b = true → positive q)

theorem class_constraints (hp : Optimal p 15) (u x v : ℚ) (a b : Bool) :
    onClass p u x v a b ↔
      possible p x ∧ 0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ v ∧ v ≤ 1/7 + 2*x ∧
        (a = true → u < 2/3) ∧ (b = true → v < 1/7 + 2*x) := by
  constructor
  · rintro ⟨T,ft,q,hq,hs,rfl,rfl,rfl,ha,hb⟩
    letI := ft
    have ho := equal_optimal hp hq hs
    have hm : spread q ∈ Fibre q a :=
      ⟨T,ft,q,hq,fun _ => ⟨fun _ => rfl,fun _ _ => rfl⟩,rfl,ha⟩
    rw [fibre_exact (by decide) hq ho.2.1 ho.2.2] at hm
    obtain ⟨_,_,hl,hu,ht⟩ := compressed_bound (by decide) hq ho.2.1 ho.2.2
    exact ⟨⟨T,ft,q,hq,hs,rfl⟩,hm.1,hm.2.1,hl,hu,hm.2.2,fun hh => ht (hb hh)⟩
  · rintro ⟨⟨T,ft,q,hq,hs,rfl⟩,h0,h1,h2,h3,h4,h5⟩
    letI := ft
    obtain ⟨r,hr,ht,hx,hv,hv'⟩ := at_fixed_trace (equal_optimal hp hq hs) h2 h3
    obtain ⟨m,hm,hm',hu,hu',hx',hv'',hpos⟩ := independent hr h0 h1
    refine ⟨_,inferInstance,m,hm.1,?_,hu,hx'.trans hx,hv''.trans hv,fun hh => hu' (h4 hh),
      fun hh => hpos (hv' (h5 hh))⟩
    intro w
    exact ⟨fun y => ((hm' w).1 y).trans (((ht w).1 y).trans ((hs w).1 y)),
      fun i y => ((hm' w).2 i y).trans (((ht w).2 i y).trans ((hs w).2 i y))⟩

theorem every_class (hp : Optimal p 15) (u v : ℚ) (a b : Bool)
    (h0 : 0 ≤ u) (h1 : u ≤ 2/3) (h2 : 0 ≤ v) (h3 : v ≤ 1/7)
    (ha : a = true → u < 2/3) (hb : b = true → v < 1/7) :
    onClass p u (hidden p) v a b := by
  have hl := (compressed_bound (by decide) hp.1 hp.2.1 hp.2.2).1
  apply (class_constraints hp _ _ _ _ _).mpr
  exact ⟨⟨S,_,p,hp.1,fun _ => ⟨fun _ => rfl,fun _ _ => rfl⟩,rfl⟩,
    h0,h1,h2,by linarith only [h3,hl],ha,fun h => by linarith only [hb h,hl]⟩
end
end CF6753.Shadow
