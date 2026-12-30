import Chunked

/-!
Sharp distribution on input words. Each word has a deterministic score,
because the machine's private coins were integrated out before thresholding.
-/
namespace Draws.Distribution
open Finset Draws.Path Draws.Five CF6753

def best (t : ℚ) : ℚ := (read supplied (cut t) : ℚ) / 5^15

variable {S : Type} [Fintype S] {q : Policy A (Box 5 5) S} {p : A → ℚ}

theorem upper_tail15 (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) (t : ℚ) :
    tailPr p 15 (economy q) t ≤ best t := by
  rw [best,← certificate]
  exact tail_bound (by decide) hp hs hl he t

theorem strict_table15 (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) (hne : p ≠ fair A ℚ)
    {t : ℚ} (ht : 0 < t) (hu : t ≤ 15241/36036) :
    tailPr p 15 (economy q) t < best t := by
  rw [best,← certificate]
  exact strict_tail15 hp hs hl he hne ht hu

theorem gap_at (w : Input 5) :
    earned margin w - earned (economy q) w = q.excess (boxLaw 5 5) w := by
  rw [earned,earned,← sum_sub_distrib,Policy.excess]
  refine sum_congr rfl fun n _ => ?_
  unfold margin economy
  ring

theorem full_support_iff (hp : ∀ a, 0 < p a)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) :
    (∀ t, 0 ≤ t → t ≤ 15241/36036 →
      tailPr p 15 (economy q) t = tailPr p 15 margin t) ↔
      Minimax.worst (boxLaw 5 5) 15 q = 0 := by
  constructor
  · intro ht
    obtain ⟨w,hw,hv⟩ := Minimax.attains (boxLaw 5 5) 15 q
    let t := earned margin w
    have hu : t ≤ 15241/36036 := ((word_max (m:=5) (by decide) 15).2
      ⟨w,hw,rfl⟩).trans_eq ceiling15
    have hh := ht t (margin_nonneg (by decide) w) hu
    have h₀ (v : Input 5) (hv : v.length = ([] : Input 5).length + 15) :
        hitAt t (earned (economy q) v) ≤ hitAt t (earned margin v) :=
      hit_mono _ (coin_bound hl he v hv)
    have h₁ := avg_tie hp 15 [] (f := fun v => hitAt t (earned (economy q) v))
      (g := fun v => hitAt t (earned margin v)) h₀ hh w hw
    have hz : t ≤ earned (economy q) w := by
      by_contra hn
      simp only [List.nil_append,hitAt,if_neg hn,if_pos (show t ≤ earned margin w from le_rfl)] at h₁
      exact (by decide : (0:ℚ) ≠ 1) h₁
    rw [← hv,← gap_at,le_antisymm (coin_bound hl he w hw) hz,sub_self]
  · intro hz t _ _
    exact tight_policy (fun a => (hp a).le) hl he hz _

/-- All ties jointly on the closed interval. An isolated threshold does not suffice. -/
theorem equality_all (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) :
    (∀ t, 0 ≤ t → t ≤ 15241/36036 → tailPr p 15 (economy q) t = best t) ↔
    p = fair A ℚ ∧ Minimax.worst (boxLaw 5 5) 15 q = 0 := by
  have hb : (0 : ℚ) < 15241/36036 := by decide +kernel
  constructor
  · intro hh
    have hu : p = fair A ℚ := by
      by_contra hn
      exact (strict_table15 hp hs hl he hn hb le_rfl).ne (hh _ hb.le le_rfl)
    subst p
    refine ⟨rfl,(full_support_iff fair_pos hl he).mp ?_⟩
    intro t ht hu
    exact (hh t ht hu).trans (certificate t).symm
  · rintro ⟨rfl,hz⟩ t _ _
    exact (tight_policy hp hl he hz (hitAt t)).trans (certificate t)

theorem all_tails (attain : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0) :
    ∃ (T : Type) (ft : Fintype T) (r : Policy A (Box 5 5) T),
      letI := ft
      r.legal ∧ r.exactThrough (boxLaw 5 5) 15 ∧
        ∀ t, tailPr (fair A ℚ) 15 (economy r) t = best t := by
  obtain ⟨T,ft,r,hl,he,h⟩ := sharp_tails15 attain
  letI := ft
  exact ⟨T,ft,r,hl,he,fun t => (h t).trans (certificate t)⟩

set_option maxHeartbeats 3000000 in
theorem landmarks :
    best 0 = 1 ∧
    best (1/72072) = 24045021000 / 30517578125 ∧
    best (2624/72072) = 15266280000 / 30517578125 ∧
    best (2625/72072) = 15239016000 / 30517578125 ∧
    best (1/10) = 6872685000 / 30517578125 ∧
    best (1/5) = 1784667000 / 30517578125 ∧
    best (1/4) = 1215048000 / 30517578125 ∧
    best (1/3) = 695808000 / 30517578125 ∧
    best (15241/36036) = 8640000 / 30517578125 ∧
    best (30483/72072) = 0 := by decide +kernel

end Draws.Distribution
