import CF6753.Seven

/-!
# One policy for all fourteen physical positions

A prefix state remembers fewer than five letters. The fifth read transfers
the initial mass into the selected suffix machine. A suffix state carries
the original five-letter prefix, fixing both the start and the permutation.
-/

namespace CF6753
namespace Stitch

open Finset

section Mass

variable {S T : Type} [Fintype S] [DecidableEq T]

def point (x : T) (t : T) : ℚ := if t = x then 1 else 0

def push (f : S → T) (v : S → ℚ) (t : T) : ℚ := ∑ s, if t = f s then v s else 0

theorem push_nonneg {v : S → ℚ} (f : S → T) (hv : ∀ s, 0 ≤ v s) (t : T) :
    0 ≤ push f v t := by
  apply sum_nonneg
  intro s _
  split
  · exact hv s
  · exact le_rfl

variable [Fintype T]

theorem point_dist (x : T) : Dist (point x) := by
  constructor
  · intro t
    unfold point
    split <;> simp
  · simp [point]

theorem point_eval (x : T) (g : T → ℚ) :
    ∑ t, point x t * g t = g x := by simp [point]

theorem sum_push (f : S → T) (v : S → ℚ) : ∑ t, push f v t = ∑ s, v s := by
  unfold push
  rw [sum_comm]
  simp

theorem push_eval (f : S → T) (v : S → ℚ) (g : T → ℚ) :
    ∑ t, push f v t * g t = ∑ s, v s * g (f s) := by
  simp only [push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

variable {A Y : Type} [Fintype Y]

def liftRow (σ : Equiv.Perm A) (τ : Equiv.Perm Y) (f : S → T)
    (r : Row A Y S) : Row A Y T where
  stopSkip y := r.stopSkip (τ y)
  stopRead a y := r.stopRead (σ a) (τ y)
  goSkip := push f r.goSkip
  goRead a := push f (r.goRead (σ a))

theorem liftRow_balanced (σ : Equiv.Perm A) (τ : Equiv.Perm Y) (f : S → T)
    {r : Row A Y S} (h : r.balanced 1) : (liftRow σ τ f r).balanced 1 := by
  obtain ⟨sk, rd, gs, gr, hs, hr, ht⟩ := h
  refine ⟨fun _ => sk _, fun _ _ => rd _ _, push_nonneg f gs,
    fun _ => push_nonneg f (gr _), ?_, ?_, ?_⟩
  · simp only [liftRow, sum_push, Equiv.sum_comp, hs]
  · intro a
    simp only [liftRow, sum_push, Equiv.sum_comp, hr]
  · intro a
    simp only [liftRow, Equiv.sum_comp, ht]

omit [Fintype Y] in
theorem advance_push (p : Policy A Y S) (q : Policy A Y T)
    (σ : Equiv.Perm A) (τ : Equiv.Perm Y) (f : S → T)
    (h : ∀ s, q.step (f s) = liftRow σ τ f (p.step s)) (v : S → ℚ) (a : A) :
    q.advance (push f v) a = push f (p.advance v (σ a)) := by
  funext t
  rw [Policy.advance, push_eval]
  simp only [h, liftRow, push, Policy.advance, ← sum_add_distrib, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  by_cases ht : t = f s <;> simp [ht]

end Mass

abbrev Short := (n : Fin 5) × List.Vector (Fin 5) n.val
abbrev Full := List.Vector (Fin 5) 5
abbrev State (S : Start5 → Type) := Short ⊕ ((w : Full) × S (start5 w.val))

variable {S : Start5 → Type} [∀ z, Fintype (S z)] [∀ z, DecidableEq (S z)]

def pre (w : Word5) (h : w.length < 5) : State S := .inl ⟨⟨w.length, h⟩, ⟨w, rfl⟩⟩
def post (w : Full) (s : S (start5 w.val)) : State S := .inr ⟨w, s⟩

variable (c : ∀ z, Certificate (Fin 5) (Box 5 5) (S z))

def enter (w : Word5) (h : w.length ≤ 5) : State S → ℚ :=
  if hl : w.length < 5 then point (pre w hl)
  else push (post ⟨w, by omega⟩) (c (start5 w)).machine.init

def assembled : Policy (Fin 5) (Box 5 5) (State S) where
  init := enter c [] (by decide)
  step
    | .inl ⟨n, w⟩ =>
      { stopSkip := fun _ => 0
        stopRead := fun a => boxLaw 5 5 (w.val ++ [a])
        goSkip := fun _ => 0
        goRead := fun a => enter c (w.val ++ [a]) (by
          rw [List.length_append, w.property]
          exact n.isLt) }
    | .inr ⟨w, s⟩ =>
      liftRow (sortLetters w.val) (relabelBox 5 (sortLetters w.val)) (post w)
        ((c (start5 w.val)).machine.step s)

theorem enter_dist (ok : sevenCheck c = true) (w : Word5) (h : w.length ≤ 5) :
    Dist (enter c w h) := by
  unfold enter
  split
  · exact point_dist _
  · have hw : w.length = 5 := by omega
    have hd := (seven_selected c ok w hw).1.1
    exact ⟨push_nonneg _ hd.1, (sum_push _ _).trans hd.2⟩

theorem legal (ok : sevenCheck c = true) : (assembled c).legal := by
  refine ⟨enter_dist c ok [] (by decide), ?_⟩
  rintro (⟨n, w⟩ | ⟨w, s⟩)
  · have hw (a : Fin 5) : (w.val ++ [a]).length ≤ 5 := by
      rw [List.length_append, w.property]
      exact n.isLt
    refine ⟨fun _ => le_rfl, fun a => (boxLaw_dist 5 5 (w.val ++ [a])).1,
      fun _ => le_rfl, fun a => (enter_dist c ok (w.val ++ [a]) (hw a)).1, ?_, ?_, ?_⟩
    · simp [assembled]
    · intro a
      exact (boxLaw_dist 5 5 (w.val ++ [a])).2.trans (enter_dist c ok _ (hw a)).2.symm
    · intro a
      simp only [assembled, sum_const_zero, zero_add]
      exact (boxLaw_dist _ _ _).2
  · exact liftRow_balanced _ _ _ ((seven_selected c ok w.val w.property).1.2 s)

/-- The first five reads lead to the initial distribution of the chosen suffix
machine. Until then all mass is on the prefix state. -/
theorem reach_enter (w : Word5) (hw : w.length ≤ 5) : (assembled c).reach w = enter c w hw := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have h : w.length < 5 := by
      rw [List.length_append, List.length_singleton] at hw
      exact hw
    rw [Policy.reach_snoc, ih h.le, enter, dif_pos h]
    funext t
    rw [Policy.advance, point_eval]
    exact zero_add _

theorem reach_short (w : Word5) (hw : w.length < 5) :
    (assembled c).reach w = point (pre w hw) := by
  rw [reach_enter c w hw.le, enter, dif_pos hw]

/-- In the suffix, the current physical letter flows through the fixed
permutation. The prefix tag survives every transition. -/
theorem reach_full (w : Full) (v : Word5) :
    (assembled c).reach (w.val ++ v) =
      push (post w) ((c (start5 w.val)).machine.reach (v.map (sortLetters w.val))) := by
  induction v using List.reverseRecOn with
  | nil =>
    rw [List.append_nil, reach_enter c w.val w.property.le, enter,
      dif_neg (not_lt_of_ge w.property.ge)]
    rfl
  | append_singleton v a ih =>
    rw [← List.append_assoc, Policy.reach_snoc, ih, List.map_append, List.map_singleton,
      Policy.reach_snoc]
    exact advance_push _ _ (sortLetters w.val) (relabelBox 5 (sortLetters w.val))
      (post w) (fun _ => rfl) _ _

theorem short_sound (w : Word5) (hw : w.length < 5) :
    (assembled c).exactAt (boxLaw 5 5) w ∧
      (assembled c).cost w = benchmark (boxLaw 5 5) w := by
  have hs (y : Box 5 5) : (assembled c).skip w y = 0 := by
    rw [Policy.skip, reach_short c w hw, point_eval]
    rfl
  constructor
  · intro a y
    rw [Policy.answer, hs, zero_add, Policy.read, reach_short c w hw, point_eval]
    rfl
  · rw [benchmark_before (by decide) w hw]
    simp [Policy.cost, hs]

theorem full_sound (ok : sevenCheck c = true) (w : Full) (v : Word5) (hv : v.length < 9) :
    (assembled c).exactAt (boxLaw 5 5) (w.val ++ v) ∧
      (assembled c).cost (w.val ++ v) = benchmark (boxLaw 5 5) (w.val ++ v) := by
  let σ := sortLetters w.val
  let τ := relabelBox 5 σ
  let p := (c (start5 w.val)).machine
  have hs (y : Box 5 5) : (assembled c).skip (w.val ++ v) y = p.skip (v.map σ) (τ y) := by
    rw [Policy.skip, reach_full, push_eval]
    rfl
  have hr (a : Fin 5) (y : Box 5 5) :
      (assembled c).read (w.val ++ v) a y = p.read (v.map σ) (σ a) (τ y) := by
    rw [Policy.read, reach_full, push_eval]
    rfl
  obtain ⟨_, he, hc, _⟩ := seven_selected c ok w.val w.property
  have hlen : (v.map σ).length < 9 := by simpa using hv
  constructor
  · intro a y
    rw [Policy.answer, hs, hr, ← Policy.answer]
    exact (he _ hlen (σ a) (τ y)).trans (by
      simpa only [List.map_append, List.map_singleton, List.append_assoc, start5] using
        boxSuffixLaw_relabel 5 σ w.val (v ++ [a]) y)
  · calc
      (assembled c).cost (w.val ++ v) = p.cost (v.map σ) := by
        unfold Policy.cost
        simp only [hs, Equiv.sum_comp]
      _ = benchmark (boxSuffixLaw 5 5 (start5 w.val)) (v.map σ) := hc _ hlen
      _ = benchmark (boxLaw 5 5) (w.val ++ v) := benchmark_boxSuffix_relabel 5 σ w.val v

theorem local_sound (ok : sevenCheck c = true) (w : Word5) (hw : w.length < 14) :
    (assembled c).exactAt (boxLaw 5 5) w ∧
      (assembled c).cost w = benchmark (boxLaw 5 5) w := by
  by_cases h : w.length < 5
  · exact short_sound c w h
  · let u : Full := ⟨w.take 5, by rw [List.length_take, min_eq_left (le_of_not_gt h)]⟩
    have hv : (w.drop 5).length < 9 := by rw [List.length_drop]; omega
    simpa only [u, List.take_append_drop] using full_sound c ok u (w.drop 5) hv

/-- Soundness of the seven checks for one physical machine over all words.
The hypothesis concerns the supplied certificate data. No witness is asserted
to have passed these checks here. -/
theorem sound (ok : sevenCheck c = true) :
    (assembled c).legal ∧ (assembled c).exactThrough (boxLaw 5 5) 14 ∧
    (∀ w, w.length < 14 → (assembled c).cost w = benchmark (boxLaw 5 5) w) ∧
    ∀ w, w.length ≤ 14 → (assembled c).excess (boxLaw 5 5) w = 0 := by
  refine ⟨legal c ok, fun w hw => (local_sound c ok w hw).1,
    fun w hw => (local_sound c ok w hw).2, ?_⟩
  intro w hw
  refine sum_eq_zero fun i hi => sub_eq_zero.mpr (local_sound c ok _ ?_).2
  rw [List.length_take]
  exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (mem_range.mp hi) hw)

end Stitch
end CF6753
