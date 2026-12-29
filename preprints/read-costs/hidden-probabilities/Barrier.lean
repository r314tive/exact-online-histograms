import TailCost

/-! A zero-one event separates the lengths of early histories even
though the step index is not supplied. Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical
variable {N : ℕ} {S T : Type} [Fintype S] [Fintype T]
    {p : Policy A Y S} {q : Policy A Y T}

/-- The current symbol is 2. Both distinguished answers omit 2. -/
def mark (q : Policy A Y T) (w : Word5) := q.read w 2 (out 0) + q.read w 2 (out 1)
def trigger (q : Policy A Y T) (t : T) :=
  (q.step t).stopRead 2 (out 0) + (q.step t).stopRead 2 (out 1)

def Switch (p : Policy A Y S) : Prop :=
  ∀ (u : Word5), 10 ≤ u.length → mark p (root++u) = 1

open ObservableLaw in
theorem no_read (hq : Optimal q 15) (w : Word5) (hw : w.length < 15)
    {y : Y} (ht : ∑ i, values y i = 5) (hn : values y 2 = 0) : q.read w 2 y = 0 := by
  by_cases hk : 5 ≤ w.length+1
  · rw [(pointwise hq.1 hq.2.1 hq.2.2 w hw).2,law,split_law w hk ht,common_law w hk ht]
    have hb : bonus w (values y) 2 = 0 := if_pos hn
    have he := Nat.eq_zero_of_le_zero ((extra_le w (values y) 2).trans_eq hb)
    rw [hb,he,sub_self]
  have ha := hq.2.1 w hw 2 y
  have he : law (w++[2]) y = 0 := by
    apply target_eq_zero_of_size_ne
    change (∑ i, values y i) ≠ _
    rw [ht,List.length_append,List.length_singleton]
    omega
  have h0 : 0 ≤ q.skip w y := sum_nonneg fun s _ =>
    mul_nonneg ((Policy.reach_dist hq.1 _).1 s) ((hq.1.2 s).1 _)
  have h1 : 0 ≤ q.read w 2 y := sum_nonneg fun s _ =>
    mul_nonneg ((Policy.reach_dist hq.1 _).1 s) ((hq.1.2 s).2.1 _ _)
  rw [Policy.answer,he] at ha
  linarith only [h0,h1,ha]

theorem mark_early (hq : Optimal q 15) (w : Word5) (hw : w.length < 15) :
    mark q w = 0 := by
  unfold mark
  rw [no_read hq w hw (y := out 0) (by decide +kernel) rfl,
    no_read hq w hw (y := out 1) (by decide +kernel) rfl,add_zero]

theorem average_mark (q : Policy A Y T) (w : Word5) :
    (∑ s, q.reach w s * trigger q s) = mark q w := by
  simp only [trigger,mul_add,sum_add_distrib,mark,Policy.read]

theorem trigger_range (hq : q.legal) (t : T) :
    0 ≤ trigger q t ∧ trigger q t ≤ 1 := by
  obtain ⟨hl,hr,_,_,_,_,he⟩ := hq.2 t
  refine ⟨add_nonneg (hr _ _) (hr _ _),?_⟩
  have ht := sum_le_sum_of_subset_of_nonneg (subset_univ ({out 0, out 1} : Finset Y))
    (fun y _ _ => hr 2 y)
  rw [sum_pair (by decide +kernel : out 0 ≠ out 1)] at ht
  exact ht.trans ((le_add_of_nonneg_left (sum_nonneg fun i _ => hl i)).trans_eq (he 2))

theorem mark_separates (hq : q.legal) {v u : Word5} (h0 : mark q v = 0)
    (h1 : mark q u = 1) {s : T} (hv : q.reach v s ≠ 0) (hu : q.reach u s ≠ 0) :
    False := by
  have z := single_le_sum (s := univ) (f := fun t => q.reach v t * trigger q t)
    (fun t _ => mul_nonneg ((Policy.reach_dist hq _).1 t) (trigger_range hq t).1) (mem_univ s)
  rw [average_mark,h0] at z
  have o := single_le_sum (s := univ) (f := fun t => q.reach u t * (1-trigger q t))
    (fun t _ => mul_nonneg ((Policy.reach_dist hq _).1 t)
      (sub_nonneg.mpr (trigger_range hq t).2)) (mem_univ s)
  simp only [mul_sub,mul_one,sum_sub_distrib,(Policy.reach_dist hq _).2,average_mark,
    h1,sub_self] at o
  have hb : trigger q s ≤ 0 := nonpos_of_mul_nonpos_right z
    (lt_of_le_of_ne ((Policy.reach_dist hq _).1 s) (Ne.symm hv))
  have hc : 0 < 1-trigger q s := by linarith only [hb]
  have hd := mul_pos (lt_of_le_of_ne ((Policy.reach_dist hq _).1 s) (Ne.symm hu)) hc
  rw [mul_sub,mul_one] at hd
  exact not_lt.mpr o hd

theorem persistent (hq : q.legal) (v u w : Word5) {s : T} (hv : q.reach v s ≠ 0)
    (hu : q.reach u s ≠ 0) :
    ∃ t, q.reach (v++w) t ≠ 0 ∧ q.reach (u++w) t ≠ 0 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨s,by simpa,by simpa⟩
  | append_singleton w a ih =>
    obtain ⟨r,hv',hu'⟩ := ih
    obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero ((unit_step hq a r).trans_ne one_ne_zero)
    have hpos : 0 < (q.step r).goSkip t + (q.step r).goRead a t :=
      lt_of_le_of_ne (add_nonneg ((hq.2 r).2.2.1 _) ((hq.2 r).2.2.2.1 _ _)) ht.symm
    have hh (z) (he : q.reach z r ≠ 0) : q.reach (z++[a]) t ≠ 0 := by
      rw [Policy.reach_snoc,Policy.advance]
      apply ne_of_gt
      refine (mul_pos (lt_of_le_of_ne ((Policy.reach_dist hq z).1 r) he.symm)
        hpos).trans_le ?_
      apply single_le_sum _ (mem_univ r)
      exact fun i _ => mul_nonneg ((Policy.reach_dist hq z).1 i)
        (add_nonneg ((hq.2 i).2.2.1 _) ((hq.2 i).2.2.2.1 _ _))
    exact ⟨t,by rw [← List.append_assoc]; exact hh _ hv',
      by rw [← List.append_assoc]; exact hh _ hu'⟩

end
end CF6753.Shadow.Window
