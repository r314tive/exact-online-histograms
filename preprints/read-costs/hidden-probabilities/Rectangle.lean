import ShadowRange

/-! Simultaneous control at the two probes, with the same observations,
the same horizon, and a common finite type of private states.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical
variable {S : Type} [Fintype S] {p : Policy A Y S}

theorem preserved (f : Plan p word) :
    probe (ObservedSplit.refine f) = probe p ∧ (positive p → positive (ObservedSplit.refine f)) := by
  have hn : ¬ Initial (root++[1]) word := by
    rintro ⟨v,hv⟩
    have hh := congrArg List.length hv
    simp [root,word] at hh
  have hr := reach f (root++[1])
  rw [stage,if_neg hn] at hr
  constructor
  · rw [probe,gap,hr,push_eval]
    rfl
  · intro h s hs
    rw [hr] at hs
    rcases s with i | (b|s)
    · simp [push,back] at hs
    · simp [push,back] at hs
    simp [push,back] at hs
    exact h s hs

theorem preserve_hidden (f : Plan p word) :
    hidden (ObservedSplit.refine f) = hidden p := by
  have hn : ¬ Initial root word := by
    rintro ⟨v,hv⟩
    have hh := congrArg List.length hv
    have he : v = [] := by simpa [root,word] using hh
    subst v
    exact (by decide +kernel : root ++ [] ≠ word) hv
  have hr := reach f root
  rw [stage,if_neg hn] at hr
  exact twice_push p (ObservedSplit.refine f) root root (back word) hr (fun _ => rfl)

theorem independent (hp : Optimal p 15) {u : ℚ} (hl : 0 ≤ u) (hu : u ≤ 2/3) :
    ∃ q : Policy A Y (New word S), Optimal q 15 ∧ Same p q ∧
    spread q = u ∧ (u < 2/3 → PositivePair q) ∧
      hidden q = hidden p ∧ probe q = probe p ∧ (positive p → positive q) := by
  have hf := first_five (by decide) hp.1 hp.2.1 hp.2.2
  have hk := known_of_optimal (by decide) hp.1 hp.2.1 hp.2.2
  let e : Bias := ⟨u/2, by linarith, by linarith⟩
  let f := plan e hp.1 hk
  have h := same f hp.1 hf
  have hc : p.read word 0 centre = 1/3 := (hk _ _).trans cells.1
  have hl' : p.read word 1 left = 1/3 := (hk _ _).trans cells.2.2.2
  have h0 (i : Bool) : f.q i 0 centre = 1/3 + tilt e i := by
    change p.read word 0 centre + change e i 0 centre = _
    simp [hc,change,point,show centre ≠ right by decide +kernel]
  have h1 (i : Bool) : f.q i 1 left = 1/3 - tilt e i := by
    change p.read word 1 left + change e i 1 left = _
    simp [hl',change,point,show left ≠ centre by decide +kernel,sub_eq_add_neg]
  refine ⟨ObservedSplit.refine f,equal_optimal hp (legal f hp.1 hf) h,h,?_,?_,preserve_hidden f,preserved f⟩
  · apply get_gap f 0 1 centre left
    intro i
    rw [h0,h1]
    cases i
    · rw [abs_of_nonpos (by simp [tilt,e]; linarith)]
      simp [tilt,e]
    rw [abs_of_nonneg (by simp [tilt,e]; linarith)]
    simp [tilt,e]
  · intro hh s hs
    have hb (i : Bool) : 0 < f.q i 0 centre ∧ 0 < f.q i 1 left := by
      rw [h0,h1]
      cases i <;> simp only [tilt,e,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith
    rcases support f hs with rfl|rfl
    · exact hb true
    · exact hb false

def Rectangle : Prop :=
  ∃ (R : Type) (ft : Fintype R) (base : Policy A Y R),
    letI := ft
    Optimal base 15 ∧ ∀ u v : ℚ, 0 ≤ u → u ≤ 2/3 → 0 ≤ v → v ≤ 5/21 →
      ∃ q : Policy A Y R, Optimal q 15 ∧ Same base q ∧
        spread q = u ∧ probe q = v ∧ (u < 2/3 → PositivePair q) ∧ (v < 5/21 → positive q)

theorem rectangle (h : FixedSpace) : Rectangle := by
  obtain ⟨S,ft,p,hp,hf⟩ := h
  letI := ft
  obtain ⟨b,hb,hs,_⟩ := independent hp (u := 0) le_rfl (by decide +kernel)
  refine ⟨_,inferInstance,b,hb,?_⟩
  intro u v h0 h1 h2 h3
  obtain ⟨r,hr,ht,he,hpos⟩ := hf v h2 h3
  obtain ⟨q,hq,hq',hu,hu',_,hv,hv'⟩ := independent hr h0 h1
  refine ⟨q,hq,?_,hu,hv.trans he,hu',fun hh => hv' (hpos hh)⟩
  intro w
  exact ⟨fun y => ((hq' w).1 y).trans (((ht w).1 y).trans ((hs w).1 y).symm),
    fun a y => ((hq' w).2 a y).trans (((ht w).2 a y).trans ((hs w).2 a y).symm)⟩

def feasible (d : ℕ) (u v : ℚ) (a b : Bool) : Prop :=
  ∃ (R : Type) (ft : Fintype R) (q : Policy A Y R),
    letI := ft
    Optimal q d ∧ spread q = u ∧ probe q = v ∧
      (a = true → PositivePair q) ∧ (b = true → positive q)

theorem exact_rectangle (h : Rectangle) {d : ℕ} (hd : 7 ≤ d) (hu : d ≤ 15)
    (u v : ℚ) (a b : Bool) :
    feasible d u v a b ↔
      0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ v ∧ v ≤ 5/21 ∧
        (a = true → u < 2/3) ∧ (b = true → v < 5/21) := by
  constructor
  · rintro ⟨R,ft,q,hq,rfl,rfl,ha,hb⟩
    letI := ft
    have hv : spread q ∈ Fibre q a :=
      ⟨R,ft,q,hq.1,fun _ => ⟨fun _ => rfl,fun _ _ => rfl⟩,rfl,ha⟩
    rw [fibre_exact (by omega) hq.1 hq.2.1 hq.2.2] at hv
    obtain ⟨l,r,s⟩ := obstruction hd hq.1 hq.2.1 hq.2.2
    exact ⟨hv.1,hv.2.1,l,r,hv.2.2,fun hh => s (hb hh)⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩
    obtain ⟨R,ft,_,_,hr⟩ := h
    letI := ft
    obtain ⟨q,hq,_,h6,h7,h8,h9⟩ := hr u v h0 h1 h2 h3
    exact ⟨R,ft,q,down hq hu,h6,h7,fun hh => h8 (h4 hh),fun hh => h9 (h5 hh)⟩


def JointTraces : Prop :=
  ∃ (R : Type) (ft : Fintype R) (base : Policy A Y R),
    letI := ft
    Optimal base 15 ∧ ∀ u x v : ℚ, 0 ≤ u → u ≤ 2/3 → 0 ≤ x → x ≤ 1/21 →
      0 ≤ v → v ≤ 1/7 + 2*x → ∃ q : Policy A Y R, Optimal q 15 ∧ Same base q ∧
        spread q = u ∧ hidden q = x ∧ probe q = v ∧
        (u < 2/3 → PositivePair q) ∧ (v < 1/7 + 2*x → positive q)

theorem joint_traces (h : FixedTraces) : JointTraces := by
  obtain ⟨S,ft,p,hp,hf⟩ := h
  letI := ft
  obtain ⟨b,hb,hs,_⟩ := independent hp (u := 0) le_rfl (by decide +kernel)
  refine ⟨_,inferInstance,b,hb,?_⟩
  intro u x v h0 h1 hx hx' h2 h3
  obtain ⟨r,hr,ht,he',he,hpos⟩ := hf x v hx hx' h2 h3
  obtain ⟨q,hq,hq',hu,hu',hx'',hv,hv'⟩ := independent hr h0 h1
  refine ⟨q,hq,?_,hu,hx''.trans he',hv.trans he,hu',fun hh => hv' (hpos hh)⟩
  intro w
  exact ⟨fun y => ((hq' w).1 y).trans (((ht w).1 y).trans ((hs w).1 y).symm),
    fun a y => ((hq' w).2 a y).trans (((ht w).2 a y).trans ((hs w).2 a y).symm)⟩

def realizable (d : ℕ) (u x v : ℚ) (a b : Bool) : Prop :=
  ∃ (R : Type) (ft : Fintype R) (q : Policy A Y R),
    letI := ft
    Optimal q d ∧ spread q = u ∧ hidden q = x ∧ probe q = v ∧
      (a = true → PositivePair q) ∧ (b = true → positive q)

theorem exact_traces (h : JointTraces) {d : ℕ} (hd : 7 ≤ d) (hu : d ≤ 15)
    (u x v : ℚ) (a b : Bool) :
    realizable d u x v a b ↔
      0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ x ∧ x ≤ 1/21 ∧ 0 ≤ v ∧ v ≤ 1/7 + 2*x ∧
        (a = true → u < 2/3) ∧ (b = true → v < 1/7 + 2*x) := by
  constructor
  · rintro ⟨R,ft,q,hq,rfl,rfl,rfl,ha,hb⟩
    letI := ft
    have hv : spread q ∈ Fibre q a :=
      ⟨R,ft,q,hq.1,fun _ => ⟨fun _ => rfl,fun _ _ => rfl⟩,rfl,ha⟩
    rw [fibre_exact (by omega) hq.1 hq.2.1 hq.2.2] at hv
    obtain ⟨l,r,h0,h1,s⟩ := compressed_bound hd hq.1 hq.2.1 hq.2.2
    exact ⟨hv.1,hv.2.1,l,r,h0,h1,hv.2.2,fun hh => s (hb hh)⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    obtain ⟨R,ft,_,_,hr⟩ := h
    letI := ft
    obtain ⟨q,hq,_,h8,h9,h10,h11,h12⟩ := hr u x v h0 h1 h2 h3 h4 h5
    exact ⟨R,ft,q,down hq hu,h8,h9,h10,fun hh => h11 (h6 hh),fun hh => h12 (h7 hh)⟩

end
end CF6753.Shadow
