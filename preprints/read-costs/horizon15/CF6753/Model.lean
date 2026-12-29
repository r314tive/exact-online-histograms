import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Online sampling, arbitrary finite input, output and private state spaces.
The state can include the position and the entire observed history.
The input word is fixed. These kernels charge the read before learning whether
to stop. Branch weights are joint subprobabilities, so no independence of
two hypothetical answers is imposed. All finite witnesses are rational.
-/
namespace CF6753
open Finset

structure Row (A Y S : Type) where
  stopSkip : Y → ℚ
  stopRead : A → Y → ℚ
  goSkip : S → ℚ
  goRead : A → S → ℚ

structure Policy (A Y S : Type) where
  init : S → ℚ
  step : S → Row A Y S

variable {A Y S : Type} [Fintype A] [Nonempty A] [Fintype Y] [Fintype S]

def Row.balanced (r : Row A Y S) (b : ℚ) : Prop :=
  (∀ y, 0 ≤ r.stopSkip y) ∧ (∀ a y, 0 ≤ r.stopRead a y) ∧
  (∀ t, 0 ≤ r.goSkip t) ∧ (∀ a t, 0 ≤ r.goRead a t) ∧
  (∑ y, r.stopSkip y) = (∑ t, r.goSkip t) ∧
  (∀ a, (∑ y, r.stopRead a y) = (∑ t, r.goRead a t)) ∧
  ∀ a, (∑ y, r.stopSkip y) + (∑ y, r.stopRead a y) = b

instance (r : Row A Y S) (b : ℚ) : Decidable (r.balanced b) := by
  unfold Row.balanced
  infer_instance

def Dist (v : S → ℚ) : Prop := (∀ s, 0 ≤ v s) ∧ ∑ s, v s = 1

instance (v : S → ℚ) : Decidable (Dist v) := by unfold Dist; infer_instance

def Policy.legal (p : Policy A Y S) : Prop :=
  Dist p.init ∧ ∀ s, (p.step s).balanced 1

def Policy.advance (p : Policy A Y S) (v : S → ℚ) (a : A) (t : S) : ℚ :=
  ∑ s, v s * ((p.step s).goSkip t + (p.step s).goRead a t)

def Policy.reach (p : Policy A Y S) (w : List A) : S → ℚ :=
  w.foldl p.advance p.init

omit [Fintype A] [Nonempty A] [Fintype Y] in
@[simp] theorem Policy.reach_nil (p : Policy A Y S) : p.reach [] = p.init := rfl

omit [Fintype A] [Nonempty A] [Fintype Y] in
@[simp] theorem Policy.reach_snoc (p : Policy A Y S) (w : List A) (a : A) :
    p.reach (w ++ [a]) = p.advance (p.reach w) a := by
  simp [reach, List.foldl_append]

def Policy.skip (p : Policy A Y S) (w : List A) (y : Y) : ℚ :=
  ∑ s, p.reach w s * (p.step s).stopSkip y

def Policy.read (p : Policy A Y S) (w : List A) (a : A) (y : Y) : ℚ :=
  ∑ s, p.reach w s * (p.step s).stopRead a y

def Policy.answer (p : Policy A Y S) (w : List A) (a : A) (y : Y) : ℚ :=
  p.skip w y + p.read w a y

/-- Expected cost of inspecting the next letter. Defined without a current letter. -/
def Policy.cost (p : Policy A Y S) (w : List A) : ℚ :=
  1 - ∑ y, p.skip w y

def common (law : List A → Y → ℚ) (w : List A) (y : Y) : ℚ :=
  ((univ : Finset A).image (fun a => law (w ++ [a]) y)).min'
    (univ_nonempty.image _)

def benchmark (law : List A → Y → ℚ) (w : List A) : ℚ :=
  1 - ∑ y, common law w y

def Policy.exactAt (p : Policy A Y S) (law : List A → Y → ℚ) (w : List A) : Prop :=
  ∀ a y, p.answer w a y = law (w ++ [a]) y

def Policy.exactThrough (p : Policy A Y S) (law : List A → Y → ℚ) (D : ℕ) : Prop :=
  ∀ w, w.length < D → p.exactAt law w

def Policy.excess (p : Policy A Y S) (law : List A → Y → ℚ) (w : List A) : ℚ :=
  ∑ i ∈ range w.length, (p.cost (w.take i) - benchmark law (w.take i))

omit [Fintype A] [Nonempty A] in
theorem Policy.reach_dist {p : Policy A Y S} (hp : p.legal) (w : List A) : Dist (p.reach w) := by
  induction w using List.reverseRecOn with
  | nil => exact hp.1
  | append_singleton w a ih =>
    rw [reach_snoc]
    constructor
    · intro t
      exact sum_nonneg fun s _ => mul_nonneg (ih.1 s)
        (add_nonneg ((hp.2 s).2.2.1 t) ((hp.2 s).2.2.2.1 a t))
    · unfold advance
      rw [sum_comm]
      refine Eq.trans (sum_congr rfl ?_) ih.2
      intro s _
      obtain ⟨_,_,_,_,hs,hr,hb⟩ := hp.2 s
      rw [← mul_sum, sum_add_distrib, ← hs, ← hr a, hb a, mul_one]

omit [Fintype A] [Nonempty A] in
theorem Policy.cost_read {p : Policy A Y S} (hp : p.legal) (w : List A) (a : A) :
    p.cost w = ∑ y, p.read w a y := by
  unfold cost skip read
  rw [sub_eq_iff_eq_add, ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  rw [sum_comm]
  symm
  refine Eq.trans (sum_congr rfl ?_) (Policy.reach_dist hp w).2
  intro s _
  have hb := (hp.2 s).2.2.2.2.2.2 a
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_add, add_comm, hb, mul_one]

theorem Policy.skip_le {p : Policy A Y S} {law : List A → Y → ℚ} {w : List A}
    (hp : p.legal) (he : p.exactAt law w) (y : Y) : p.skip w y ≤ common law w y := by
  apply le_min'
  intro u hu
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  rw [← he a y]
  exact le_add_of_nonneg_right (sum_nonneg fun s _ =>
    mul_nonneg ((Policy.reach_dist hp w).1 s) ((hp.2 s).2.1 a y))

theorem Policy.benchmark_le {p : Policy A Y S} {law : List A → Y → ℚ} {w : List A}
    (hp : p.legal) (he : p.exactAt law w) : benchmark law w ≤ p.cost w :=
  sub_le_sub_left (sum_le_sum fun y _ => Policy.skip_le hp he y) _

theorem Policy.tight_iff {p : Policy A Y S} {law : List A → Y → ℚ} {w : List A}
    (hp : p.legal) (he : p.exactAt law w) :
    p.cost w = benchmark law w ↔ ∀ y, p.skip w y = common law w y := by
  unfold benchmark cost
  rw [sub_right_inj, sum_eq_sum_iff_of_le (fun y _ => Policy.skip_le hp he y)]
  simp

theorem Policy.nonneg {p : Policy A Y S} {law : List A → Y → ℚ} {D : ℕ}
    (hp : p.legal) (he : p.exactThrough law D) (w : List A) (hw : w.length ≤ D) :
    0 ≤ p.excess law w := by
  refine sum_nonneg (fun i hi => sub_nonneg.mpr (Policy.benchmark_le hp (he _ ?_)))
  rw [List.length_take]
  exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (mem_range.mp hi) hw)

end CF6753
