import PhaseStep

/-!
Preserve all original observations through the ten-step suffix.
The two decisions of interest are recorded only with letters actually
read. The interposed controller starts after the tenth suffix decision.
Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.Shadow
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical

abbrev Tag := Option A × Option A

structure Output (T : Type) [Fintype T] where
  start : T
  next : T → A → Draw T
  prob : T → Tag → Word5 → ℚ
  range : ∀ s i, 0 ≤ prob s i [] ∧ prob s i [] ≤ 1
  progress : ∀ s i a u, (next s a).avg (fun t => prob t i u) = prob s i (a::u)

namespace Output
variable {S T : Type} [Fintype S] [Fintype T]

abbrev States (S T : Type) := (Fin 10 × Tag × S) ⊕ (Tag × T)
def pre (i : Fin 10) (l : Tag) (s : S) : States S T := .inl (i,l,s)
def post (l : Tag) (t : T) : States S T := .inr (l,t)
def record (i : Fin 10) (l : Tag) (b : Option A) : Tag :=
  if i.val = 0 then (b,none) else if i.val = 1 then (l.1,b) else l

def binary (r : ℚ) (y : Y) := r * point (out 0) y + (1-r) * point (out 1) y

theorem binary_dist {r : ℚ} (h : 0 ≤ r ∧ r ≤ 1) : Dist (binary r) := by
  refine ⟨fun y => add_nonneg (mul_nonneg h.1 ((point_dist _).1 y))
    (mul_nonneg (sub_nonneg.mpr h.2) ((point_dist _).1 y)),?_⟩
  simp only [binary,sum_add_distrib,← mul_sum,(point_dist _).2]
  ring

theorem binary_bit (r : ℚ) : binary r (out 0) = r := by
  have hn : out 0 ≠ out 1 := by decide +kernel
  simp [binary,point,hn]

variable (z : Output T) (p : Policy A Y S)

def route (i : Fin 10) (l : Tag) (a : Option A) (s : S) : States S T :=
  if h : i.val+1 < 10 then pre ⟨i.val+1,h⟩ (record i l a) s
  else post (record i l a) z.start

def row (i : Fin 10) (l : Tag) (s : S) : Row A Y (States S T) where
  stopSkip := (p.step s).stopSkip
  stopRead := (p.step s).stopRead
  goSkip := push (z.route i l none) (p.step s).goSkip
  goRead a := push (z.route i l (some a)) ((p.step s).goRead a)

def finalRow (l : Tag) (s : T) : Row A Y (States S T) where
  stopSkip _ := 0
  stopRead _ := binary (z.prob s l [])
  goSkip _ := 0
  goRead a := push (post l) (z.next s a).wt

def extend : Policy A Y (States S T) where
  init := push (pre 0 (none,none)) p.init
  step
    | .inl (i,l,s) => z.row p i l s
    | .inr (l,s) => z.finalRow l s

theorem legal (hp : p.legal) : (z.extend p).legal := by
  refine ⟨⟨push_nonneg _ hp.1.1,(sum_push _ _).trans hp.1.2⟩,?_⟩
  rintro (⟨i,l,s⟩|⟨l,s⟩)
  · obtain ⟨ks,kr,gs,gr,hs,hr,ht⟩ := hp.2 s
    refine ⟨ks,kr,push_nonneg _ gs,fun a => push_nonneg _ (gr a),?_,?_,ht⟩
    · exact hs.trans (sum_push _ _).symm
    exact fun a => (hr a).trans (sum_push _ _).symm
  have h := binary_dist (z.range s l)
  change (z.finalRow l s).balanced 1
  refine ⟨fun _ => le_rfl,fun _ => h.1,fun _ => le_rfl,
    fun a => push_nonneg _ (z.next s a).law.1,?_,?_,?_⟩
  · simp [finalRow]
  · intro a
    simp only [finalRow,sum_push,(z.next s a).law.2,h.2]
  · intro a
    simp only [finalRow,sum_const_zero,zero_add,h.2]

theorem card (S T : Type) [Fintype S] [Fintype T] :
    Fintype.card (States S T) = 360 * Fintype.card S + 36 * Fintype.card T := by
  simp only [States,Tag,A,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  ring

def observe {R : Type} [Fintype R] (q : Policy A Y R) (a : A) (f : R → ℚ) (s : R) : ℚ :=
  ∑ t, ((q.step s).goSkip t + (q.step s).goRead a t) * f t

theorem advance_test {R : Type} [Fintype R] (q : Policy A Y R) (w : Word5) (a : A)
    (f : R → ℚ) : test q (w++[a]) f = test q w (observe q a f) :=
  next_test _ _ _ _

theorem pre_obs (i : Fin 10) (l : Tag) (s : S) (a : A) (f : States S T → ℚ) :
    observe (z.extend p) a f (pre i l s) =
      (∑ t, (p.step s).goSkip t * f (z.route i l none t)) +
       ∑ t, (p.step s).goRead a t * f (z.route i l (some a) t) := by
  change (∑ t, ((z.row p i l s).goSkip t + (z.row p i l s).goRead a t) * f t) = _
  simp only [row,add_mul,sum_add_distrib,push_eval]

theorem post_obs (l : Tag) (s : T) (a : A) (f : States S T → ℚ) :
    observe (z.extend p) a f (post l s) = (z.next s a).avg (fun t => f (post l t)) := by
  change (∑ t, ((z.finalRow l s).goSkip t + (z.finalRow l s).goRead a t) * f t) = _
  simp only [finalRow,zero_add,push_eval,Draw.avg]

theorem init_obs (f : States S T → ℚ) :
    test (z.extend p) [] f = ∑ s, p.init s * f (pre 0 (none,none) s) :=
  push_eval _ _ _

theorem early (w : Word5) (hw : w.length < 10) (f : States S T → ℚ) (g : S → ℚ)
    (h : ∀ l s, f (pre ⟨w.length,hw⟩ l s) = g s) :
    test (z.extend p) w f = test p w g := by
  induction w using List.reverseRecOn generalizing f g with
  | nil =>
    rw [init_obs]
    exact sum_congr rfl fun s _ => congrArg (p.init s * ·) (h _ _)
  | append_singleton w a ih =>
    rw [advance_test,advance_test]
    have hn : w.length+1 < 10 := by simpa using hw
    refine ih (by omega) _ _ ?_
    intro l s
    rw [pre_obs]
    have he (b : Option A) (t : S) :
        f (z.route ⟨w.length,by omega⟩ l b t) = g t := by
      rw [route,dif_pos hn]
      have ht : (⟨w.length+1,hn⟩ : Fin 10) = ⟨(w++[a]).length,hw⟩ :=
        Fin.ext (by simp)
      rw [ht]
      exact h _ _
    simp only [observe,he,add_mul,sum_add_distrib]

theorem short (w : Word5) (hw : w.length < 10) :
    (∀ y, (z.extend p).skip w y = p.skip w y) ∧
    ∀ a y, (z.extend p).read w a y = p.read w a y := by
  refine ⟨fun y => early z p w hw (fun s => ((z.extend p).step s).stopSkip y)
    (fun s => (p.step s).stopSkip y) ?_,fun a y =>
    early z p w hw (fun s => ((z.extend p).step s).stopRead a y)
    (fun s => (p.step s).stopRead a y) ?_⟩
  all_goals intros; rfl

theorem preserves_good (hp : Good p) : Good (z.extend p) := by
  refine ⟨z.legal p hp.1,?_,?_⟩
  · intro w hw a y
    rw [Policy.answer,(short z p _ hw).1,(short z p _ hw).2]
    exact hp.2.1 w hw a y
  intro w hw
  simp only [Policy.cost,(short z p _ hw).1]
  exact hp.2.2 w hw

theorem preserves_twice : twice (z.extend p) [] = twice p [] := by
  rw [twice_eq,twice_eq]
  change test (z.extend p) [] (fun s =>
    ∑ t, ((z.extend p).step s).goSkip t * share (z.extend p) t) = _
  rw [init_obs]
  refine sum_congr rfl fun s _ => congrArg (p.init s * ·) ?_
  change ∑ t, push (z.route 0 (none,none) none) (p.step s).goSkip t * share (z.extend p) t = _
  rw [push_eval]
  rfl

def markMean (x : ℚ) (a b : A) (f : Tag → ℚ) :=
  x * f (none,none) + (1/6-x) * f (none,some b) +
    (2/7-x) * f (some a,none) + (23/42+x) * f (some a,some b)

theorem one_mark (a : A) (f : States S T → ℚ) :
    test (z.extend p) [a] f =
      (∑ s, blind p [] s * f (pre 1 (none,none) s)) +
       ∑ s, informed p [] a s * f (pre 1 (some a,none) s) := by
  change test (z.extend p) ([]++[a]) f = _
  rw [advance_test,init_obs]
  simp only [pre_obs,mul_add,sum_add_distrib,blind,informed,sum_mul]
  congr 1
  · rw [sum_comm]
    simp only [mul_sum,mul_assoc]
    rfl
  · rw [sum_comm]
    simp only [mul_sum,mul_assoc]
    rfl

theorem two_marks (hp : Good p) (a b : A) (f : States S T → ℚ) (g : Tag → ℚ)
    (h : ∀ l s, f (pre 2 l s) = g l) :
    test (z.extend p) [a,b] f = markMean (twice p []) a b g := by
  have hc : p.cost [] = 5/6 :=
    (hp.2.2 [] (by decide)).trans ((shift_base []).trans root_cost)
  have he (r : Option A) (s : S) :
      observe (z.extend p) b f (pre 1 (r,none) s) =
      share p s * g (r,none) + (1-share p s) * g (r,some b) := by
    rw [pre_obs]
    have h' (v : Option A) (t : S) : f (z.route 1 (r,none) v t) = g (r,v) := h _ _
    simp only [h',← sum_mul]
    rw [← (hp.1.2 s).2.2.2.2.1,← (hp.1.2 s).2.2.2.2.2.1 b,(components hp.1 s).mass b]
    rfl
  have hb : ∑ s, informed p [] a s * share p s = 2/7 - twice p [] := by
    have hh : test p ([]++[a]) (share p) = 2/7 := by
      rw [test,sum_share,List.nil_append,hp.2.2 _ (by simp),next_cost]
      decide +kernel
    rw [peel] at hh
    exact eq_sub_of_add_eq' hh
  have hm (r : S → ℚ) (i j : ℚ) :
      (∑ s, r s * (share p s * i + (1-share p s) * j)) =
      (∑ s, r s * share p s)*i + ((∑ s, r s)-(∑ s, r s * share p s))*j := by
    simp only [sum_mul,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    ring
  change test (z.extend p) ([a]++[b]) f = _
  rw [advance_test,one_mark]
  simp only [he]
  rw [hm,hm,hb,blind_sum hp.1,informed_sum hp.1,hc]
  unfold markMean twice
  ring

/-- After the two marked steps and up to the end of the suffix, average
any function of the label. No independence with hidden states is used. -/
theorem wait_marks (hp : Good p) (a b : A) (w : Word5) (hw : w.length+2 < 10)
    (f : States S T → ℚ) (g : Tag → ℚ)
    (h : ∀ l s, f (pre ⟨w.length+2,hw⟩ l s) = g l) :
    test (z.extend p) ([a,b]++w) f = markMean (twice p []) a b g := by
  induction w using List.reverseRecOn generalizing f with
  | nil => exact two_marks z p hp a b _ _ h
  | append_singleton w d ih =>
    rw [← List.append_assoc,advance_test]
    have ht : w.length+2+1 < 10 := by simpa [Nat.add_comm 2, Nat.add_left_comm,
      Nat.add_assoc] using hw
    refine ih (by omega) _ ?_
    intro l s
    rw [pre_obs]
    have hr (m : Option A) (t : S) : f (z.route ⟨w.length+2,by omega⟩ l m t) = g l := by
      rw [route,dif_pos ht,record,if_neg (by simp),if_neg (by simp)]
      have hh : (⟨w.length+2+1,ht⟩ : Fin 10) = ⟨(w++[d]).length+2,hw⟩ :=
        Fin.ext (by simp)
      rw [hh]
      exact h _ _
    simp only [hr,← sum_mul,← add_mul,← sum_add_distrib,unit_step hp.1,one_mul]

theorem enter_marks (hp : Good p) (a b : A) (w : Word5) (hw : w.length = 8)
    (f : States S T → ℚ) :
    test (z.extend p) ([a,b]++w) f =
      markMean (twice p []) a b (fun l => f (post l z.start)) := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w d _ =>
    rw [← List.append_assoc,advance_test]
    have hw' : w.length = 7 := by simp at hw; omega
    refine wait_marks z p hp a b w (by omega) _ _ ?_
    intro l s
    rw [pre_obs]
    have hr (m : Option A) (t : S) : z.route ⟨w.length+2,by omega⟩ l m t =
        (post l z.start : States S T) := by
      rw [route,dif_neg (by simp only [hw']; decide),record,if_neg (by simp),if_neg (by simp)]
    simp only [hr,← sum_mul,← add_mul,← sum_add_distrib,unit_step hp.1,one_mul]

end Output
end
end CF6753.Shadow
