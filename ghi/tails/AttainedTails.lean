import WordTail
import Reading15

/-!
Sharp tail bounds for the same policies and fixed words as in the main result.
The independent input law only weights the words. Reachability of the envelope
is a separate property supplied by the seven horizon-fifteen certificates.
-/
namespace Draws.Path
open Finset CF6753
variable {m : ℕ} [NeZero m] {S : Type} [Fintype S]
  {q : Policy (Fin m) (Box m m) S} {d : ℕ}

def baseline (m d : ℕ) : ℚ := ∑ n ∈ range d, reservoir m n

def ceilingAt (m d : ℕ) : ℚ := baseline m d - d + Peak.total m d

theorem credit_total (w : Input m) :
    earned margin w = baseline m w.length - w.length + Peak.cumulative w := by
  have hh (i : ℕ) (hi : i ∈ range w.length) : (w.take i).length = i := by
    rw [List.length_take,min_eq_left (mem_range.mp hi).le]
  have h : (w.length : ℚ) = ∑ _i ∈ range w.length, (1 : ℚ) := by simp
  rw [h,baseline,Peak.cumulative,← sum_sub_distrib,← sum_add_distrib,earned]
  refine sum_congr rfl fun i hi => ?_
  rw [margin,hh _ hi]
  ring

theorem word_max (hm : 2 ≤ m) (d : ℕ) :
    IsGreatest {z : ℚ | ∃ w : Input m, w.length = d ∧ z = earned margin w}
      (ceilingAt m d) := by
  have h := Peak.cycle_optimal hm d
  constructor
  · obtain ⟨w,hw,hv⟩ := h.1
    exact ⟨w,hw,by rw [credit_total,hw,ceilingAt,hv]⟩
  · rintro z ⟨w,hw,rfl⟩
    rw [credit_total,hw,ceilingAt]
    exact add_le_add le_rfl (h.2 ⟨w,hw,rfl⟩)

theorem ceiling15 : ceilingAt 5 15 = 15241 / 36036 := by
  rw [ceilingAt,baseline,Five.baseline15,← PrivateCoin.exact_limit,PrivateCoin.limit15]
  decide +kernel

theorem coin_bound (hl : q.legal) (he : q.exactThrough (boxLaw m m) d)
    (w : Input m) (hw : w.length = d) : earned (economy q) w ≤ earned margin w :=
  earned_mono _ fun v hv => sub_le_sub_left (Policy.benchmark_le hl (he v (hv.trans_eq hw))) _

theorem coin_tight (hl : q.legal) (he : q.exactThrough (boxLaw m m) d)
    (hz : Minimax.worst (boxLaw m m) d q = 0)
    (w : Input m) (hw : w.length = d) : earned (economy q) w = earned margin w := by
  apply sum_congr rfl
  intro i hi
  have hi' : (w.take i).length < d := by
    rw [List.length_take]
    exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hi).trans_eq hw)
  rw [economy,(worst_zero_iff hl he).mp hz _ hi']
  rfl

theorem margin_nonneg (hm : 2 ≤ m) (w : Input m) : 0 ≤ earned margin w := by
  apply sum_nonneg
  intro i _
  rw [margin_eq hm]
  split
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem mono_empty (hm : 2 ≤ m) (d : ℕ) :
    earned margin (List.replicate d (0 : Fin m)) = 0 := by
  let j : Fin m := ⟨1,by omega⟩
  have hj : (0 : Fin m) ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this
  apply sum_eq_zero
  intro i _
  rw [margin_eq hm]
  have hz : hist ((List.replicate d (0 : Fin m)).take i) j = 0 := by
    simp [hist,List.take_replicate,List.count_replicate,hj,hj.symm]
  split
  · rfl
  · unfold reward
    rw [missing_zero hj hz,Nat.cast_zero,zero_div]

omit [NeZero m] in
theorem reads_word (q : Policy (Fin m) (Box m m) S) (w : Input m) :
    earned q.cost w = baseline m w.length - earned (economy q) w := by
  unfold earned baseline
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [economy,List.length_take,min_eq_left (mem_range.mp hi).le]
  ring

def cappedReads (m d : ℕ) [NeZero m] : Set ℚ :=
  {z | ∃ (T : Type) (ft : Fintype T) (r : Policy (Fin m) (Box m m) T),
    letI := ft
    r.legal ∧ r.exactThrough (boxLaw m m) d ∧
      ∀ w : Input m, w.length = d → earned r.cost w ≤ z}

theorem raw_optimum (hm : 2 ≤ m) (attain : IsLeast (Minimax.achieved (boxLaw m m) d) 0) :
    IsLeast (cappedReads m d) (baseline m d) := by
  constructor
  · obtain ⟨T,ft,r,hl,he,hz⟩ := attain.1
    letI := ft
    refine ⟨T,ft,r,hl,he,fun w hw => ?_⟩
    rw [reads_word,hw,coin_tight hl he hz w hw]
    exact sub_le_self _ (margin_nonneg hm w)
  · rintro z ⟨T,ft,r,hl,he,hc⟩
    letI := ft
    let w := List.replicate d (0 : Fin m)
    have hw : w.length=d := List.length_replicate
    have hh := coin_bound hl he w hw
    rw [show earned margin w = 0 from mono_empty hm d] at hh
    refine le_trans ?_ (hc w hw)
    rw [reads_word,hw]
    exact (le_sub_self_iff _).mpr hh

theorem raw15 (attain : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0) :
    IsLeast (cappedReads 5 15) (733295/72072) := by
  rw [← Five.baseline15]
  exact raw_optimum (by decide) attain

variable {p : Fin 5 → ℚ} {r : Policy (Fin 5) (Box 5 5) S}

theorem strict_tail15 (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hl : r.legal) (he : r.exactThrough (boxLaw 5 5) 15) (hne : p ≠ fair (Fin 5) ℚ)
    {t : ℚ} (ht : 0 < t) (hu : t ≤ 15241/36036) :
    tailPr p 15 (economy r) t < tailPr (fair (Fin 5) ℚ) 15 margin t := by
  obtain ⟨w,hw,hv⟩ := (word_max (m := 5) (by decide) 15).1
  exact tail_strict (by decide) hp hs hl he hne ht w hw (hu.trans_eq (ceiling15.symm.trans hv))

/-- The same policy supplies the equality cases at every threshold. -/
theorem sharp_tails15 (attain : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0) :
    ∃ (T : Type) (ft : Fintype T) (r : Policy (Fin 5) (Box 5 5) T),
      letI := ft
      r.legal ∧ r.exactThrough (boxLaw 5 5) 15 ∧
        ∀ t, tailPr (fair (Fin 5) ℚ) 15 (economy r) t = tailPr (fair (Fin 5) ℚ) 15 margin t := by
  obtain ⟨T,ft,r,hl,he,hz⟩ := attain.1
  letI := ft
  exact ⟨T,ft,r,hl,he,fun t => tight_policy (fun a => (fair_pos a).le) hl he hz (hitAt t)⟩

end Draws.Path
