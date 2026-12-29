import ObservedSplit

/-!
Switch from one sampler to another after a fully observed fixed prefix.
The original machine is resumed as soon as the observations diverge.
Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.Splice
open Finset Stitch ObservedSplit
noncomputable section
open scoped Classical

variable {A Y S T : Type} [Fintype S] [Fintype T] [Fintype Y]

abbrev States (w : List A) (S T : Type) := Fin w.length ⊕ S ⊕ T
def old (w : List A) (s : S) : States w S T := .inr (.inl s)
def enter (w : List A) (s : T) : States w S T := .inr (.inr s)
variable (p : Policy A Y S) (q : Policy A Y T) (w : List A)

def start (u : List A) : States w S T → ℚ :=
  if Initial u w then
    if h : u.length < w.length then point (.inl ⟨u.length,h⟩)
    else push (enter w) q.init
  else push (old w) (p.reach u)

def combined : Policy A Y (States w S T) where
  init := start p q w []
  step
    | .inl i => {
      stopSkip := fun _ => 0
      stopRead := p.read (w.take i.val)
      goSkip := fun _ => 0
      goRead := fun a => start p q w (w.take i.val ++ [a]) }
    | .inr (.inl s) => liftRow (Equiv.refl _) (Equiv.refl _) (old w) (p.step s)
    | .inr (.inr s) => liftRow (Equiv.refl _) (Equiv.refl _) (enter w) (q.step s)

theorem start_dist (hp : p.legal) (hq : q.legal) (u : List A) : Dist (start p q w u) := by
  unfold start
  split
  · split
    · exact point_dist _
    · exact ⟨push_nonneg _ hq.1.1,(sum_push _ _).trans hq.1.2⟩
  have hd := Policy.reach_dist hp u
  exact ⟨push_nonneg _ hd.1,(sum_push _ _).trans hd.2⟩

theorem legal (hp : p.legal) (hq : q.legal) (hf : Forced p w) : (combined p q w).legal := by
  refine ⟨start_dist p q w hp hq _,?_⟩
  rintro (i | (s | t))
  · refine ⟨fun _ => le_rfl,(table hp _).pos,fun _ => le_rfl,
      fun a => (start_dist p q w hp hq _).1,?_,?_,?_⟩
    · simp [combined]
    · intro a
      exact ((table hp _).mass a).trans ((hf i).trans (start_dist p q w hp hq _).2.symm)
    · intro a
      simp only [combined,sum_const_zero,zero_add]
      exact ((table hp _).mass a).trans (hf i)
  · exact liftRow_balanced _ _ _ (hp.2 s)
  exact liftRow_balanced _ _ _ (hq.2 t)

omit [Fintype Y] in
theorem from_old (u : List A) (a : A) :
    (combined p q w).advance (push (old w) (p.reach u)) a =
      push (old w) (p.reach (u++[a])) := by
  rw [Policy.reach_snoc]
  exact advance_push p (combined p q w) (Equiv.refl _) (Equiv.refl _) (old w)
    (fun _ => rfl) _ _

omit [Fintype Y] in
theorem reach_short (u : List A) (h : u.length ≤ w.length) :
    (combined p q w).reach u = start p q w u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    have hu : u.length < w.length := by simpa using h
    rw [Policy.reach_snoc,ih hu.le,start]
    by_cases hi : Initial u w
    · rw [if_pos hi,dif_pos hu]
      funext t
      rw [Policy.advance,point_eval]
      change 0 + start p q w (w.take u.length ++ [a]) t = _
      rw [zero_add,hit hi]
    rw [if_neg hi,start,if_neg (miss hi a),from_old]

omit [Fintype Y] in
theorem reach_new (u : List A) :
    (combined p q w).reach (w++u) = push (enter w) (q.reach u) := by
  induction u using List.reverseRecOn with
  | nil =>
    have h : Initial w w := ⟨[],List.append_nil _⟩
    rw [List.append_nil,reach_short p q w w le_rfl,start,if_pos h,dif_neg (lt_irrefl _)]
    rfl
  | append_singleton u a ih =>
    rw [← List.append_assoc, Policy.reach_snoc, ih, Policy.reach_snoc]
    exact advance_push q (combined p q w) (Equiv.refl _) (Equiv.refl _) (enter w)
      (fun _ => rfl) _ _

omit [Fintype Y] in
theorem reach_miss (u v : List A) (h : u.length = w.length) (hne : u ≠ w) :
    (combined p q w).reach (u++v) = push (old w) (p.reach (u++v)) := by
  induction v using List.reverseRecOn with
  | nil =>
    have hn : ¬ Initial u w := fun hh => hne (done hh (by omega))
    rw [List.append_nil,reach_short _ _ _ _ h.le,start,if_neg hn]
  | append_singleton v a ih =>
    rw [← List.append_assoc, Policy.reach_snoc, ih, from_old]

theorem old_observations (hf : Forced p w) (hp : p.legal) (u : List A)
    (h : ¬ ∃ v, u = w++v) :
    (∀ y, (combined p q w).skip u y = p.skip u y) ∧
    ∀ a y, (combined p q w).read u a y = p.read u a y := by
  by_cases hi : Initial u w
  · have hl : u.length < w.length := by
      by_contra hb
      exact h ⟨[],(done hi hb).trans (List.append_nil _).symm⟩
    have he := reach_short p q w u hl.le
    rw [start,if_pos hi,dif_pos hl] at he
    have ht : p.cost u = 1 := by
      have h1 := hf ⟨u.length,hl⟩
      change p.cost (w.take u.length) = 1 at h1
      rwa [hit hi] at h1
    have hz : ∑ y, p.skip u y = 0 := by
      unfold Policy.cost at ht
      linarith
    constructor
    · intro y
      rw [Policy.skip,he,point_eval]
      exact ((sum_eq_zero_iff_of_nonneg (fun z _ => (balanced hp u).1 z)).mp hz y
        (mem_univ y)).symm
    · intro a y
      rw [Policy.read,he,point_eval]
      change p.read (w.take u.length) a y = _
      rw [hit hi]
  have hr : (combined p q w).reach u = push (old w) (p.reach u) := by
    rcases le_total u.length w.length with hs|hs
    · rw [reach_short _ _ _ _ hs,start,if_neg hi]
    have hn : u.take w.length ≠ w := fun he => h ⟨u.drop w.length,
      by exact (List.take_append_drop w.length u).symm.trans (by rw [he])⟩
    simpa only [List.take_append_drop] using
      reach_miss p q w (u.take w.length) (u.drop w.length)
        (by rw [List.length_take,min_eq_left hs]) hn
  constructor
  · intro y
    rw [Policy.skip,hr,push_eval]
    rfl
  intro a y
  rw [Policy.read,hr,push_eval]
  rfl

omit [Fintype Y] in
theorem new_observations (v : List A) :
    (∀ y, (combined p q w).skip (w++v) y = q.skip v y) ∧
    ∀ a y, (combined p q w).read (w++v) a y = q.read v a y := by
  constructor
  · intro y
    rw [Policy.skip,reach_new,push_eval]
    rfl
  intro a y
  rw [Policy.read,reach_new,push_eval]
  rfl

omit [Fintype Y] in
theorem new_gap (v : List A) (a b : A) (y z : Y) :
    gap (combined p q w) (w++v) a b y z = gap q v a b y z := by
  rw [gap,reach_new,push_eval]
  rfl

omit [Fintype Y] in
theorem new_positive (v : List A) (a b : A) (y z : Y)
    (h : ∀ s, 0 < q.reach v s → 0 < (q.step s).stopRead a y ∧ 0 < (q.step s).stopRead b z)
    (s : States w S T) (hs : 0 < (combined p q w).reach (w++v) s) :
    0 < ((combined p q w).step s).stopRead a y ∧ 0 < ((combined p q w).step s).stopRead b z := by
  rw [reach_new] at hs
  rcases s with i | (t|s)
  · simp [push,enter] at hs
  · simp [push,enter] at hs
  simp [push,enter] at hs
  exact h s hs

end
end CF6753.Splice
