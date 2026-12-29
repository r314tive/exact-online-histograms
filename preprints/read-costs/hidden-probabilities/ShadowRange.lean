import Bridge
import Splice

/-! The private discrepancy at 000001 is exactly halved by one hidden
letter. A single finite state space works for the whole interval.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow
open Finset PrivateCoin ObservedSplit Sparse.Horizon Stitch
noncomputable section
open scoped Classical

variable {S T : Type} [Fintype S] [Fintype T] {p : Policy A Y S} {q : Policy A Y T}

def Optimal (p : Policy A Y S) (d : ℕ) : Prop :=
  p.legal ∧ p.exactThrough law d ∧ Minimax.worst law d p = 0

theorem down {d : ℕ} (h : Optimal p 15) (hd : d ≤ 15) : Optimal p d := by
  refine ⟨h.1,fun u hu => h.2.1 u (hu.trans_le hd),?_⟩
  have ht (u : Word5) (hu : u.length < 15) : p.cost u = benchmark law u :=
    (Policy.tight_iff h.1 (h.2.1 _ hu)).mpr (pointwise h.1 h.2.1 h.2.2 _ hu).1
  obtain ⟨w,hw,he⟩ := Minimax.attains law d p
  rw [← he,Policy.excess]
  refine sum_eq_zero fun i hi => sub_eq_zero.mpr (ht _ ?_)
  rw [List.length_take]
  exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hi).trans_le (hw.le.trans hd))

theorem equal_optimal {d : ℕ} (hp : Optimal p d) (hq : q.legal) (hs : Same p q) :
    Optimal q d := by
  refine ⟨hq,?_,(sameWorst hs d).trans hp.2.2⟩
  intro u hu a y
  rw [Policy.answer,(hs u).1,(hs u).2]
  exact hp.2.1 u hu a y

theorem forced_root (hp : Optimal p 15) : Forced p root := by
  intro i
  have h : (root.take i.val).length < 5 :=
    lt_of_le_of_lt (by rw [List.length_take]; exact min_le_left _ _) i.isLt
  exact Policy.forced_cost_before hp.1 (hp.2.1 _ (by omega)) (by decide) h

theorem combine (hp : Optimal p 15) (hq : Good q) :
    Optimal (Splice.combined p q root) 15 := by
  have hf := forced_root hp
  have all (w : Word5) (hw : w.length < 15) :
      (Splice.combined p q root).exactAt law w ∧
        (Splice.combined p q root).cost w = benchmark law w := by
    by_cases h : ∃ v, w = root++v
    · obtain ⟨v,rfl⟩ := h
      have hv : v.length < 10 := by
        rw [List.length_append,show root.length = 5 from rfl] at hw
        omega
      obtain ⟨hs,hr⟩ := Splice.new_observations p q root v
      constructor
      · intro a y
        rw [Policy.answer,hs,hr,← Policy.answer,hq.2.1 _ hv]
        simp only [after,List.append_assoc]
      · rw [← shift_base,hq.2.2 v hv |>.symm]
        simp only [Policy.cost,hs]
    obtain ⟨hs,hr⟩ := Splice.old_observations p q root hf hp.1 w h
    constructor
    · intro a y
      rw [Policy.answer,hs,hr]
      exact hp.2.1 w hw a y
    · have hskip := (pointwise hp.1 hp.2.1 hp.2.2 _ hw).1
      simp only [Policy.cost,hs,hskip,benchmark]
  refine ⟨Splice.legal _ _ _ hp.1 hq.1 hf,fun w hw => (all w hw).1,?_⟩
  obtain ⟨w,hw,he⟩ := Minimax.attains law 15 (Splice.combined p q root)
  rw [← he,Policy.excess]
  refine sum_eq_zero fun i hi => sub_eq_zero.mpr (all _ ?_).2
  rw [List.length_take]
  exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hi).trans_eq hw)

theorem combine_same {U : Type} [Fintype U] {r : Policy A Y U}
    (hp : Optimal p 15) (h : Same q r) :
    Same (Splice.combined p q root) (Splice.combined p r root) := by
  intro u
  by_cases hu : ∃ v, u = root++v
  · obtain ⟨v,rfl⟩ := hu
    obtain ⟨hs,hr⟩ := Splice.new_observations p q root v
    obtain ⟨hs',hr'⟩ := Splice.new_observations p r root v
    exact ⟨fun y => (hs' y).trans (((h v).1 y).trans (hs y).symm),
      fun a y => (hr' a y).trans (((h v).2 a y).trans (hr a y).symm)⟩
  obtain ⟨hs,hr⟩ := Splice.old_observations p q root (forced_root hp) hp.1 u hu
  obtain ⟨hs',hr'⟩ := Splice.old_observations p r root (forced_root hp) hp.1 u hu
  exact ⟨fun y => (hs' y).trans (hs y).symm,fun a y => (hr' a y).trans (hr a y).symm⟩

def FixedSpace : Prop :=
  ∃ (R : Type) (ft : Fintype R) (base : Policy A Y R),
    letI := ft
    Optimal base 15 ∧ ∀ v : ℚ, 0 ≤ v → v ≤ 5/21 →
      ∃ q : Policy A Y R, Optimal q 15 ∧ Same base q ∧
        probe q = v ∧ (v < 5/21 → positive q)

theorem twice_eq (p : Policy A Y S) (u : Word5) :
    twice p u = ∑ s, p.reach u s * ∑ t, (p.step s).goSkip t * share p t := by
  simp only [twice,blind,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => (mul_sum _ _ _).symm

theorem twice_push [DecidableEq T] (p : Policy A Y S) (q : Policy A Y T)
    (u v : Word5) (f : S → T) (hr : q.reach v = push f (p.reach u))
    (hf : ∀ s, q.step (f s) = liftRow (Equiv.refl _) (Equiv.refl _) f (p.step s)) :
    twice q v = twice p u := by
  rw [twice_eq,twice_eq,hr,push_eval]
  refine sum_congr rfl fun s _ => congrArg (p.reach u s * ·) ?_
  rw [hf]
  change ∑ t, push f (p.step s).goSkip t * share q t = _
  rw [push_eval]
  simp only [share,hf,liftRow,Equiv.refl_apply]

theorem new_trace (p : Policy A Y S) (q : Policy A Y T) :
    hidden (Splice.combined p q root) = twice q [] := by
  have hr := Splice.reach_new p q root []
  rw [List.append_nil] at hr
  exact twice_push q (Splice.combined p q root) [] root (Splice.enter root) hr (fun _ => rfl)

def FixedTraces : Prop :=
  ∃ (R : Type) (ft : Fintype R) (base : Policy A Y R),
    letI := ft
    Optimal base 15 ∧ ∀ x v : ℚ, 0 ≤ x → x ≤ 1/21 → 0 ≤ v → v ≤ 1/7 + 2*x →
      ∃ q : Policy A Y R, Optimal q 15 ∧ Same base q ∧
        hidden q = x ∧ probe q = v ∧ (v < 1/7 + 2*x → positive q)

theorem fixed_traces (att : Attained 15) (room : Room) : FixedTraces := by
  obtain ⟨S,ft,p,hp,_,hx,_,hz⟩ := att
  letI := ft
  have ho : Optimal p 15 := by
    obtain ⟨u,hu,he⟩ := Minimax.attains law 15 p
    exact ⟨hp,hx,he.symm.trans (hz u hu.le)⟩
  obtain ⟨T,ft',r,hr,available⟩ := room
  letI := ft'
  obtain ⟨e₀⟩ := available 0 le_rfl (by decide +kernel)
  obtain ⟨c₀⟩ := choose e₀ hr (v := 0) le_rfl (by decide +kernel)
  have ok {x v : ℚ} {e : Space r x} (c : Choice e v) : Good (machine e c) := by
    refine ⟨machine_ok e c hr,?_,fun u h => (same_cost (machine_same e c) u).trans (hr.2.2 u h)⟩
    intro u h a y
    rw [Policy.answer,(machine_same e c u).1,(machine_same e c u).2]
    exact hr.2.1 _ h a y
  refine ⟨_,inferInstance,Splice.combined p (machine e₀ c₀) root,combine ho (ok c₀),?_⟩
  intro x v hx hi hv hu
  obtain ⟨e⟩ := available x hx hi
  obtain ⟨c⟩ := choose e hr hv hu
  have hs : Same (machine e₀ c₀) (machine e c) := by
    intro u
    exact ⟨fun y => ((machine_same e c u).1 y).trans ((machine_same e₀ c₀ u).1 y).symm,
      fun a y => ((machine_same e c u).2 a y).trans ((machine_same e₀ c₀ u).2 a y).symm⟩
  refine ⟨Splice.combined p (machine e c) root,combine ho (ok c),combine_same ho hs,(new_trace _ _).trans (machine_twice e c),?_,?_⟩
  · exact (Splice.new_gap _ _ _ _ _ _ _ _).trans (machine_probe e c)
  · intro h
    exact Splice.new_positive _ _ _ [1] _ _ _ _ (machine_positive e c h)

theorem project_traces (h : FixedTraces) : FixedSpace := by
  obtain ⟨R,ft,p,hp,hf⟩ := h
  letI := ft
  refine ⟨R,ft,p,hp,?_⟩
  intro v hv hu
  obtain ⟨q,hq,hs,_,he,hp'⟩ :=
    hf (1/21) v (by decide +kernel) le_rfl hv (by linarith only [hu])
  exact ⟨q,hq,hs,he,fun hh => hp' (by linarith only [hh])⟩

theorem fixed_space (att : Attained 15) (room : Room) : FixedSpace :=
  project_traces (fixed_traces att room)

def admissible (strict : Bool) : Set ℚ :=
  {v | 0 ≤ v ∧ v ≤ 5/21 ∧ (strict = true → v < 5/21)}

def achieved (d : ℕ) (strict : Bool) : Set ℚ :=
  {v | ∃ (R : Type) (ft : Fintype R) (q : Policy A Y R),
    letI := ft
    Optimal q d ∧ probe q = v ∧ (strict = true → positive q)}

theorem exact_probe (h : FixedSpace) {d : ℕ} (hd : 7 ≤ d) (hu : d ≤ 15) (strict : Bool) :
    achieved d strict = admissible strict := by
  ext v
  constructor
  · rintro ⟨R,ft,q,hq,rfl,hpos⟩
    letI := ft
    obtain ⟨h0,h1,h2⟩ := obstruction hd hq.1 hq.2.1 hq.2.2
    exact ⟨h0,h1,fun hs => h2 (hpos hs)⟩
  · rintro ⟨h0,h1,h2⟩
    obtain ⟨R,ft,_,_,realize⟩ := h
    letI := ft
    obtain ⟨q,hq,_,he,hp⟩ := realize v h0 h1
    exact ⟨R,ft,q,down hq hu,he,fun hs => hp (h2 hs)⟩

theorem single_fibre (h : FixedSpace) :
    ∃ (R : Type) (ft : Fintype R) (r : Policy A Y R), letI := ft
      Optimal r 15 ∧ (∀ strict : Bool,
        fibre r (root++[1]) 0 1 (out 0) (out 1) strict = admissible strict) ∧
      TwoRows.Mixtures (r.read (root++[1])) 0 1 (out 0) (out 1) =
        {v : ℚ | 0 ≤ v ∧ v ≤ 10/21} := by
  obtain ⟨R,ft,r,hr,hf⟩ := h
  letI := ft
  refine ⟨R,ft,r,hr,?_,local_interval (by decide) hr.1 hr.2.1 hr.2.2⟩
  intro strict
  ext v
  constructor
  · rintro ⟨T,ft',q,hq,hs,rfl,hp⟩
    letI := ft'
    have ho := equal_optimal hr hq hs
    obtain ⟨h0,h1,h2⟩ := obstruction (by decide) ho.1 ho.2.1 ho.2.2
    exact ⟨h0,h1,fun ht => h2 (hp ht)⟩
  · rintro ⟨h0,h1,h2⟩
    obtain ⟨q,hq,hs,he,hp⟩ := hf v h0 h1
    exact ⟨R,ft,q,hq.1,hs,he,fun ht => hp (h2 ht)⟩

end
end CF6753.Shadow
