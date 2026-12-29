import ObservedSplit

/-! A choice of the fallback policy without a second copy of the prefix
recognizer. Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.ObservedSplit
open Finset Stitch
noncomputable section
open scoped Classical

variable {A Y S : Type} [Fintype Y] [Fintype S] {w : List A}
  {p : Policy A Y S} (e : Plan p w) (q : Policy A Y S)

/-- Follow the plan as long as the input is a prefix of w, then use q.
This can change the joint observations away from this path. -/
def redirect : Policy A Y (New w S) where
  init := stage e []
  step
    | .inr (.inr s) => liftRow (Equiv.refl _) (Equiv.refl _) (back w) (q.step s)
    | i => (refine e).step i

theorem redirect_legal (hp : p.legal) (hf : Forced p w) (hq : q.legal) :
    (redirect e q).legal := by
  refine ⟨(legal e hp hf).1,?_⟩
  rintro (i | (b|s))
  · exact (legal e hp hf).2 (.inl i)
  · exact (legal e hp hf).2 (.inr (.inl b))
  exact liftRow_balanced _ _ _ (hq.2 s)

theorem redirect_reach (he : ∀ u, q.reach u = p.reach u) (u : List A) :
    (redirect e q).reach u = stage e u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    rw [Policy.reach_snoc,ih]
    by_cases h : Initial u w
    · rw [← reach e (u++[a]),Policy.reach_snoc,reach e u]
      funext t
      rw [Policy.advance,Policy.advance,stage,if_pos h]
      split
      · rw [point_eval,point_eval]
        rfl
      rw [coin_eval,coin_eval]
      rfl
    rw [stage,if_neg h,stage,if_neg (miss h a),← he u,← he (u++[a]),Policy.reach_snoc]
    exact advance_push q (redirect e q) (Equiv.refl _) (Equiv.refl _) (back w)
      (fun _ => rfl) _ _

theorem redirect_observes (he : ∀ u, q.reach u = p.reach u)
    (hp : p.legal) (hf : Forced p w) (u : List A) :
    let r := if Initial u w then p else q
    (∀ y, (redirect e q).skip u y = r.skip u y) ∧
      ∀ a y, (redirect e q).read u a y = r.read u a y := by
  by_cases h : Initial u w
  · simp only [if_pos h]
    constructor
    · intro y
      rw [← (same e hp hf u).1,Policy.skip,Policy.skip,redirect_reach e q he,reach,
        stage,if_pos h]
      split
      · rw [point_eval,point_eval]
        rfl
      rw [coin_eval,coin_eval]
      rfl
    · intro a y
      rw [← (same e hp hf u).2,Policy.read,Policy.read,redirect_reach e q he,reach,
        stage,if_pos h]
      split
      · rw [point_eval,point_eval]
        rfl
      rw [coin_eval,coin_eval]
      rfl
  simp only [if_neg h]
  constructor
  · intro y
    rw [Policy.skip,redirect_reach e q he,stage,if_neg h,← he,push_eval]
    rfl
  · intro a y
    rw [Policy.read,redirect_reach e q he,stage,if_neg h,← he,push_eval]
    rfl

theorem redirect_gap (he : ∀ u, q.reach u = p.reach u) (a b : A) (y z : Y) (d : ℚ)
    (h : ∀ i, |e.q i a y - e.q i b z| = d) : gap (redirect e q) w a b y z = d := by
  rw [← get_gap e a b y z d h, gap, gap, redirect_reach e q he, reach,stage_done,
    coin_eval,coin_eval]
  rfl

end
end CF6753.ObservedSplit
