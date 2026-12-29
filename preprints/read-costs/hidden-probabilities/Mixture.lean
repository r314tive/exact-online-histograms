import EveryClass

/-! Convexity of the attainable two-skip statistic within an equivalence class.
Rational interpolation uses one finite disjoint union.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical

variable {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
  (p : Policy A Y S) (q : Policy A Y T) (α : ℚ)

def unionPolicy : Policy A Y (S ⊕ T) where
  init s := α * push Sum.inl p.init s + (1-α) * push Sum.inr q.init s
  step
    | .inl s => liftRow (Equiv.refl _) (Equiv.refl _) Sum.inl (p.step s)
    | .inr t => liftRow (Equiv.refl _) (Equiv.refl _) Sum.inr (q.step t)

theorem union_legal (hp : p.legal) (hq : q.legal) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (unionPolicy p q α).legal := by
  refine ⟨⟨fun s => add_nonneg (mul_nonneg h0 (push_nonneg _ hp.1.1 _))
    (mul_nonneg (sub_nonneg.mpr h1) (push_nonneg _ hq.1.1 _)),?_⟩,?_⟩
  · simp only [unionPolicy,sum_add_distrib,← mul_sum,sum_push,hp.1.2,hq.1.2]
    ring
  rintro (s|s)
  · exact liftRow_balanced _ _ _ (hp.2 s)
  · exact liftRow_balanced _ _ _ (hq.2 s)

theorem union_reach (u : Word5) (s : S ⊕ T) :
    (unionPolicy p q α).reach u s =
      α * push Sum.inl (p.reach u) s + (1-α) * push Sum.inr (q.reach u) s := by
  induction u using List.reverseRecOn generalizing s with
  | nil => rfl
  | append_singleton w a ih =>
    let r := unionPolicy p q α
    rw [Policy.reach_snoc,Policy.reach_snoc,Policy.reach_snoc]
    have hl := advance_push p r (Equiv.refl _) (Equiv.refl _) Sum.inl
      (fun _ => rfl) (p.reach w) a
    have hr := advance_push q r (Equiv.refl _) (Equiv.refl _) Sum.inr
      (fun _ => rfl) (q.reach w) a
    simp only [Equiv.refl_apply] at hl hr
    rw [← hl,← hr]
    simp only [r,Policy.advance,ih,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem union_expect (u : Word5) (f : S ⊕ T → ℚ) :
    (∑ s, (unionPolicy p q α).reach u s * f s) =
      α * (∑ s, p.reach u s * f (.inl s)) + (1-α) * ∑ s, q.reach u s * f (.inr s) := by
  simp only [union_reach,add_mul,mul_assoc,sum_add_distrib,← mul_sum,push_eval]

theorem union_twice (u : Word5) :
    twice (unionPolicy p q α) u = α * twice p u + (1-α) * twice q u := by
  rw [twice_eq,union_expect,twice_eq,twice_eq]
  have hl (s : S) :
      (∑ t, ((unionPolicy p q α).step (.inl s)).goSkip t * share (unionPolicy p q α) t) =
       ∑ t, (p.step s).goSkip t * share p t := by
    change ∑ t, push Sum.inl (p.step s).goSkip t * share (unionPolicy p q α) t = _
    rw [push_eval]
    rfl
  have hr (s : T) :
      (∑ t, ((unionPolicy p q α).step (.inr s)).goSkip t * share (unionPolicy p q α) t) =
       ∑ t, (q.step s).goSkip t * share q t := by
    change ∑ t, push Sum.inr (q.step s).goSkip t * share (unionPolicy p q α) t = _
    rw [push_eval]
    rfl
  simp only [hl,hr]

theorem union_same (r : Policy A Y U) (hp : Same r p) (hq : Same r q) :
    Same r (unionPolicy p q α) := by
  intro u
  constructor
  · intro y
    rw [Policy.skip,union_expect]
    change α * p.skip u y + (1-α) * q.skip u y = _
    rw [(hp u).1,(hq u).1]
    ring
  intro a y
  rw [Policy.read,union_expect]
  change α * p.read u a y + (1-α) * q.read u a y = _
  rw [(hp u).2,(hq u).2]
  ring

variable {p α}
theorem interpolation {x y : ℚ} (hx : possible p x) (hy : possible p y)
    (h0 : 0 ≤ α) (h1 : α ≤ 1) : possible p (α*x+(1-α)*y) := by
  obtain ⟨T,ft,q,hq,hs,rfl⟩ := hx
  obtain ⟨U,fu,r,hr,ht,rfl⟩ := hy
  letI := ft
  letI := fu
  exact ⟨T ⊕ U,_,_,union_legal q r α hq hr h0 h1,union_same q r α p hs ht,union_twice q r α _⟩

theorem rational_interval {x y z : ℚ} (hx : possible p x) (hy : possible p y)
    (h0 : x ≤ z) (h1 : z ≤ y) : possible p z := by
  by_cases h : x = y
  · exact (le_antisymm h0 (h1.trans h.ge)) ▸ hx
  have hp : 0 < y-x := sub_pos.mpr (lt_of_le_of_ne (h0.trans h1) h)
  let a := (y-z)/(y-x)
  have hlo : 0 ≤ a := div_nonneg (sub_nonneg.mpr h1) hp.le
  have hhi : a ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [h0])
  have he : a*x+(1-a)*y = z := by
    unfold a
    have hn := ne_of_gt hp
    field_simp
    ring
  exact he ▸ interpolation hx hy hlo hhi

end
end CF6753.Shadow
