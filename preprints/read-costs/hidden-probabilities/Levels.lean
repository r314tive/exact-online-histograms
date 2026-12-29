import Barrier

/-! Separate early rows, five levels entered after a prescribed prefix,
and the late family. Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical
variable (J : Window) {N : ℕ} {S T : Type} [Fintype S] [Fintype T]
    {p : Policy A Y S} {q : Policy A Y T}

theorem switch (hp : J.Binary p) : Switch p := by
  intro u hu
  obtain ⟨i,j,t,rfl⟩ : ∃ i j t, u = [i,j]++t := by
    rcases u with _|⟨a,_|⟨b,t⟩⟩
    · simp at hu
    · simp at hu
    exact ⟨a,b,t,rfl⟩
  have ht : (t.take 8).length = 8 := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hu
    rw [List.length_take]; omega
  have he : [i,j]++t = ([i,j]++t.take 8)++t.drop 8 := by
    rw [List.append_assoc,List.take_append_drop]
  have hne : out 1 ≠ out 0 := by decide +kernel
  rw [he,mark,hp i j _ ht,hp i j _ ht,Output.binary_bit]
  simp [Output.binary,point,hne]

def early (q : Policy A Y T) : Finset T :=
  univ.filter fun s => ∃ v : Word5, v.length ≤ 9 ∧ q.reach v s ≠ 0

def level (q : Policy A Y T) (t : ℕ) : Finset T :=
  univ.filter fun s => ∃ v : Word5, 5+v.length = t ∧ q.reach (root++v) s ≠ 0

def Onset (p : Policy A Y S) : Prop :=
  ∀ (u : Word5), u.length = 10 → mark p (root++u) = 1

theorem short_sep (hp : Onset p) (h : SameTo N p q)
    (hq : Optimal q 15) (hn : 16 ≤ N)
    (u v : Word5) (hu : u.length < 5+v.length) (hv : v.length ≤ 10)
    {s : T} (hs : q.reach u s ≠ 0) (ht : q.reach (root++v) s ≠ 0) : False := by
  let w : Word5 := List.replicate (10-v.length) 0
  have hw : w.length = 10-v.length := List.length_replicate
  have he : (v++w).length = 10 := by rw [List.length_append,hw]; omega
  have hi : (root++(v++w)).length < N := by
    rw [List.length_append,he,show root.length=5 from rfl]; omega
  have hh : mark q ((root++v)++w) = 1 := by
    rw [List.append_assoc,mark,(h _ hi).2,(h _ hi).2]
    exact hp _ he
  obtain ⟨t,ha,hb⟩ := persistent hq.1 _ _ w hs ht
  exact mark_separates hq.1 (mark_early hq _ (by rw [List.length_append,hw]; omega)) hh ha hb

theorem late_sep (hp : Switch p) (h : SameTo N p q) (hq : Optimal q 15)
    (u : Word5) (hu : u.length < 15) {s : T} (hs : q.reach u s ≠ 0)
    (ht : s ∈ lateSet q N) : False := by
  obtain ⟨i,j,v,hv,hh⟩ := (mem_filter.mp ht).2
  rw [List.append_assoc,List.append_assoc] at hh
  have he : (root++([i,j]++(pad++v))).length < N := by
    simpa only [List.length_append,show [i,j].length=2 from rfl,
      show root.length=5 from rfl,show pad.length=8 from rfl,← Nat.add_assoc] using hv
  have ho : mark q (root++([i,j]++(pad++v))) = 1 := by
    rw [mark,(h _ he).2,(h _ he).2]
    exact hp _ (by simp [pad])
  exact mark_separates hq.1 (mark_early hq _ hu) ho hs hh

theorem early_level (hp : Onset p) (h : SameTo N p q) (hq : Optimal q 15)
    (hn : 16 ≤ N) (t : ℕ) (hl : 10 ≤ t) (hu : t ≤ 14) :
    Disjoint (early q) (level q t) := by
  refine disjoint_left.mpr fun s hs ht => ?_
  obtain ⟨u,ha,hb⟩ := (mem_filter.mp hs).2
  obtain ⟨v,hc,hd⟩ := (mem_filter.mp ht).2
  exact short_sep hp h hq hn u v (by omega) (by omega) hb hd

theorem level_pair (hp : Onset p) (h : SameTo N p q) (hq : Optimal q 15)
    (hn : 16 ≤ N) (t r : ℕ) (hl : t < r) (hu : r ≤ 14) :
    Disjoint (level q t) (level q r) := by
  refine disjoint_left.mpr fun s hs ht => ?_
  obtain ⟨u,ha,hb⟩ := (mem_filter.mp hs).2
  obtain ⟨v,hc,hd⟩ := (mem_filter.mp ht).2
  exact short_sep hp h hq hn _ v (by
    rw [List.length_append,show root.length=5 from rfl]; omega) (by omega) hb hd

theorem reserve (hp : Onset p) (h : SameTo N p q) (hq : Optimal q 15)
    (hn : 16 ≤ N) (L : Finset T)
    (hx : ∀ u : Word5, u.length < 15 → ∀ {s}, q.reach u s ≠ 0 → s ∈ L → False) :
    (early q).card + (∑ i ∈ range 5, (level q (10+i)).card) + L.card ≤
    Fintype.card T := by
  let b := (range 5).biUnion fun i => level q (10+i)
  have he : b.card = ∑ i ∈ range 5, (level q (10+i)).card := by
    apply card_biUnion
    intro i hi j hj hne
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_or_gt_of_ne hne with hh|hh
    · exact level_pair hp h hq hn (10+i) (10+j) (by omega) (by omega)
    exact (level_pair hp h hq hn (10+j) (10+i) (by omega) (by omega)).symm
  have hd : Disjoint (early q) b := by
    refine disjoint_left.mpr fun s hs ht => ?_
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp ht
    exact disjoint_left.mp (early_level hp h hq hn (10+i) (by omega)
      (by have := mem_range.mp hi; omega)) hs hh
  have hl : Disjoint (early q ∪ b) L := by
    refine disjoint_left.mpr fun s hs ht => ?_
    rcases mem_union.mp hs with ha|hb
    · obtain ⟨v,hv,he'⟩ := (mem_filter.mp ha).2
      exact hx v (by omega) he' ht
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hb
    obtain ⟨v,hv,hv'⟩ := (mem_filter.mp hh).2
    exact hx _ (by
      have := mem_range.mp hi
      rw [List.length_append,show root.length=5 from rfl];omega) hv' ht
  rw [← he,← card_union_of_disjoint hd,← card_union_of_disjoint hl]
  exact card_le_univ _

theorem reserved (hp : Switch p) (h : SameTo N p q) (hq : Optimal q 15)
    (hn : 16 ≤ N) :
    (early q).card + (∑ i ∈ range 5, (level q (10+i)).card) + (lateSet q N).card ≤
    Fintype.card T :=
  reserve (fun u he => hp u he.ge) h hq hn _ (late_sep hp h hq)

theorem reserved_first (hp : Onset q) (hq : Optimal q 15) :
    (early q).card + (∑ i ∈ range 5, (level q (10+i)).card) ≤
    Fintype.card T := by
  simpa only [card_empty,Nat.add_zero] using reserve hp (N := 16) (q := q)
    (fun w _ => ⟨fun _ => rfl,fun _ _ => rfl⟩) hq le_rfl ∅
    (fun _ _ _ _ h => by simp at h)

end
end CF6753.Shadow.Window
