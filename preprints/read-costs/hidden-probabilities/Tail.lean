import Tags

/-! The exact observation law after the change of controller.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Output
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical
variable {S T : Type} [Fintype S] [Fintype T]

variable (z : Output T) (p : Policy A Y S)

def signal (x : ℚ) (a b : A) (w : Word5) : ℚ :=
  markMean x a b (fun l => z.prob z.start l w)

theorem late (hp : Good p) (a b : A) (u : Word5) (hu : u.length = 8)
    (v w : Word5) (f : States S T → ℚ) (r t : ℚ)
    (h : ∀ l s, f (post l s) = r+t*z.prob s l w) :
    test (z.extend p) (([a,b]++u)++v) f =
      r+t*z.signal (twice p []) a b (v++w) := by
  induction v using List.reverseRecOn generalizing w f with
  | nil =>
    rw [List.append_nil,enter_marks z p hp _ _ _ hu,List.nil_append]
    simp only [signal,markMean,h]
    ring
  | append_singleton v d ih =>
    rw [← List.append_assoc,advance_test,List.append_assoc v [d] w,List.singleton_append]
    refine ih (d::w) _ ?_
    intro l s
    rw [post_obs]
    simp only [h]
    rw [Draw.avg_linear,z.progress]

theorem late_skip (hp : Good p) (a b : A) (u : Word5) (hu : u.length = 8)
    (v : Word5) (y : Y) : (z.extend p).skip (([a,b]++u)++v) y = 0 := by
  have he := z.late p hp a b u hu v [] (fun s => ((z.extend p).step s).stopSkip y) 0 0
    (by intro l s; rw [zero_mul,add_zero]; rfl)
  rw [zero_mul,add_zero] at he
  exact he

theorem late_read (hp : Good p) (a b : A) (u : Word5) (hu : u.length = 8)
    (v : Word5) (i : A) (y : Y) :
    (z.extend p).read (([a,b]++u)++v) i y = binary (z.signal (twice p []) a b v) y := by
  have he := z.late p hp a b u hu v [] (fun s => ((z.extend p).step s).stopRead i y)
      (point (out 1) y) (point (out 0) y-point (out 1) y) (by
        intro l s
        change binary (z.prob s l []) y = _
        unfold binary
        ring)
  rw [List.append_nil] at he
  change test _ _ (fun s => ((z.extend p).step s).stopRead i y) = _
  rw [he,binary]
  ring

theorem response (hp : Good p) (a b : A) (v : Word5) (i : A) :
    (z.extend p).answer (([a,b]++List.replicate 8 0)++v) i (out 0) =
      z.signal (twice p []) a b v := by
  rw [Policy.answer,late_skip z p hp _ _ _ (by simp),late_read z p hp _ _ _ (by simp),
    zero_add,binary_bit]

/-- Short observations agree by optimality. This uses all exact
distributions, not only the two coordinates in the later test. -/
theorem short_law (hp : Good p) (w : Word5) (hw : w.length < 10) :
    (∀ y, (z.extend p).skip w y = common after w y) ∧
    ∀ a y, (z.extend p).read w a y = after (w++[a]) y - common after w y := by
  have he := hp.2.1 w hw
  have hh := (Policy.tight_iff hp.1 he).mp (hp.2.2 _ hw)
  obtain ⟨sk,rd⟩ := short z p _ hw
  refine ⟨fun y => (sk y).trans (hh y),?_⟩
  intro a y
  rw [rd,← hh,← he a y,Policy.answer]
  ring

variable {U V : Type} [Fintype U] [Fintype V] {z p} {z' : Output V} {q : Policy A Y U}

theorem one_signal (hp : Good p) (hq : Good q) (w : Word5)
    (he : ∀ a b u, u.length ≤ w.length →
      z.signal (twice p []) a b u = z'.signal (twice q []) a b u) :
    (∀ y, (z'.extend q).skip w y = (z.extend p).skip w y) ∧
    ∀ a y, (z'.extend q).read w a y = (z.extend p).read w a y := by
  by_cases hw : w.length < 10
  · have hm := short_law z p hp w hw
    have hn := short_law z' q hq w hw
    exact ⟨fun y => (hn.1 y).trans (hm.1 y).symm,
      fun a y => (hn.2 a y).trans (hm.2 a y).symm⟩
  obtain ⟨a,b,t,rfl⟩ : ∃ a b t, w = [a,b]++t := by
    rcases w with _|⟨a, _|⟨b,t⟩⟩
    · simp at hw
    · simp at hw
    exact ⟨a,b,t,rfl⟩
  have ht : (t.take 8).length = 8 := by
    simp at hw
    rw [List.length_take,min_eq_left (by omega)]
  have he' : [a,b]++t = ([a,b]++t.take 8)++t.drop 8 := by
    rw [List.append_assoc,List.take_append_drop]
  have hv : (t.drop 8).length ≤ ([a,b]++t).length := by
    rw [List.length_drop,List.length_append]
    omega
  rw [he']
  exact ⟨fun y => (late_skip z' q hq _ _ _ ht _ y).trans (late_skip z p hp _ _ _ ht _ y).symm,
    fun i y => by rw [late_read z' q hq _ _ _ ht,late_read z p hp _ _ _ ht,he _ _ _ hv]⟩

theorem same_signal (hp : Good p) (hq : Good q)
    (he : ∀ a b w, z.signal (twice p []) a b w = z'.signal (twice q []) a b w) :
    Same (z.extend p) (z'.extend q) := by
  exact fun w => one_signal hp hq w (fun i j u _ => he i j u)

end
end CF6753.Shadow.Output
