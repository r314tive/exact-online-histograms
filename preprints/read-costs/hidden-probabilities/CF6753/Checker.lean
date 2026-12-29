import CF6753.Model
import Mathlib.Tactic.FieldSimp

/-!
Certificate normal form. A state carries a row at its own positive scale.
Zero occupancy is permitted. An unused all-zero row can be replaced by any
legal dummy row with copy count zero. The copy factors depend on the true
word and are proof annotations, never inputs to the machine.
-/
namespace CF6753
open Finset

structure Certificate (A Y S : Type) where
  scale : S → ℚ
  raw : S → Row A Y S
  copies : List A → S → ℚ

variable {A Y S : Type} [Fintype A] [Nonempty A] [Fintype Y] [Fintype S]

def Row.normalize (r : Row A Y S) (b : ℚ) : Row A Y S where
  stopSkip y := r.stopSkip y / b
  stopRead a y := r.stopRead a y / b
  goSkip t := r.goSkip t / b
  goRead a t := r.goRead a t / b

omit [Fintype A] [Nonempty A] in
theorem Row.normalize_ok {r : Row A Y S} {b : ℚ} (hb : 0 < b) (h : r.balanced b) :
    (r.normalize b).balanced 1 := by
  obtain ⟨sk,rd,gs,gr,hs,hr,ht⟩ := h
  exact ⟨fun y => div_nonneg (sk y) hb.le, fun a y => div_nonneg (rd a y) hb.le,
    fun t => div_nonneg (gs t) hb.le, fun a t => div_nonneg (gr a t) hb.le,
    by simp only [normalize, ← sum_div, hs],
    fun a => by simp only [normalize, ← sum_div, hr],
    fun a => by simp only [normalize, ← sum_div, ← add_div, ht, div_self hb.ne']⟩

namespace Certificate
variable (c : Certificate A Y S) (law : List A → Y → ℚ)

def mass (w : List A) (s : S) : ℚ := c.copies w s * c.scale s

def machine : Policy A Y S where
  init := c.mass []
  step s := (c.raw s).normalize (c.scale s)

def rowsOK : Prop :=
  Dist (c.mass []) ∧ ∀ s, 0 < c.scale s ∧ (c.raw s).balanced (c.scale s)

def outSkip (w : List A) (y : Y) : ℚ := ∑ s, c.copies w s * (c.raw s).stopSkip y

def outRead (w : List A) (a : A) (y : Y) : ℚ := ∑ s, c.copies w s * (c.raw s).stopRead a y

/-- Only per-coordinate totals are tested, never the evaluator's reach distribution. -/
def answersOK (w : List A) : Prop :=
  ∀ y, c.outSkip w y = common law w y ∧
    ∀ a, c.outSkip w y + c.outRead w a y = law (w ++ [a]) y

def flowsOK (w : List A) : Prop :=
  ∀ a t, (∑ s, c.copies w s * ((c.raw s).goSkip t + (c.raw s).goRead a t)) =
      c.mass (w ++ [a]) t

instance : Decidable c.rowsOK := by unfold rowsOK; infer_instance
instance (w : List A) : Decidable (c.answersOK law w) := by unfold answersOK; infer_instance
instance (w : List A) : Decidable (c.flowsOK w) := by unfold flowsOK; infer_instance

/-- Universal finite check. A terminal step need not send flow to a fictitious child. -/
def tree (w : List A) : ℕ → Bool
  | 0 => true
  | d + 1 => decide (c.answersOK law w) &&
      (d == 0 || (decide (c.flowsOK w) && decide (∀ a, tree (w ++ [a]) d = true)))

def check (D : ℕ) : Bool := decide c.rowsOK && c.tree law [] D

omit [Fintype A] [Nonempty A] in
theorem legal (h : c.rowsOK) : c.machine.legal :=
  ⟨h.1,fun s => Row.normalize_ok (h.2 s).1 (h.2 s).2⟩

omit [Fintype A] [Nonempty A] in
theorem cancel (h : c.rowsOK) (w : List A) (s : S) (x : ℚ) :
    c.mass w s * (x / c.scale s) = c.copies w s * x := by
  have hn := (h.2 s).1.ne'
  unfold mass
  rw [mul_assoc, mul_div_cancel₀ _ hn]

omit [Fintype A] [Nonempty A] in
theorem advance (h : c.rowsOK) (w : List A) (hr : c.machine.reach w = c.mass w)
    (hf : c.flowsOK w) (a : A) : c.machine.reach (w ++ [a]) = c.mass (w ++ [a]) := by
  rw [Policy.reach_snoc, hr]
  funext t
  rw [← hf a t]
  apply sum_congr rfl
  intro s _
  simp only [machine, Row.normalize, ← add_div, c.cancel h]

theorem local_sound (h : c.rowsOK) (w : List A) (hr : c.machine.reach w = c.mass w)
    (ha : c.answersOK law w) :
    c.machine.exactAt law w ∧ c.machine.cost w = benchmark law w := by
  have sk (y : Y) : c.machine.skip w y = c.outSkip w y := by
    unfold Policy.skip
    rw [hr]
    exact sum_congr rfl fun s _ => c.cancel h w s _
  have rd (a : A) (y : Y) : c.machine.read w a y = c.outRead w a y := by
    unfold Policy.read
    rw [hr]
    exact sum_congr rfl fun s _ => c.cancel h w s _
  constructor
  · intro a y
    rw [Policy.answer, sk, rd, (ha y).2 a]
  · unfold Policy.cost benchmark
    congr 1
    exact sum_congr rfl fun y _ => (sk y).trans (ha y).1

theorem walk (h : c.rowsOK) (v w : List A) (d : ℕ) (hv : v.length < d)
    (ht : c.tree law w d = true) (hr : c.machine.reach w = c.mass w) :
    c.machine.exactAt law (w ++ v) ∧ c.machine.cost (w ++ v) = benchmark law (w ++ v) := by
  induction v generalizing w d with
  | nil =>
    cases d with
    | zero => omega
    | succ d =>
      rw [tree, Bool.and_eq_true, decide_eq_true_eq] at ht
      simpa using c.local_sound law h w hr ht.1
  | cons a v ih =>
    match d with
    | 0 | 1 => simp at hv
    | d + 2 =>
      rw [tree] at ht
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        Nat.succ_ne_zero, false_or, decide_eq_true_eq] at ht
      have hh := ht.2.2 a
      rw [← List.singleton_append, ← List.append_assoc]
      exact ih (w ++ [a]) (d+1) (by simpa using hv) hh (c.advance h w hr ht.2.1 a)

theorem sound (D : ℕ) (ok : c.check law D = true) :
    c.machine.legal ∧ c.machine.exactThrough law D ∧
    (∀ w, w.length < D → c.machine.cost w = benchmark law w) ∧
    ∀ w, w.length ≤ D → c.machine.excess law w = 0 := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have all (w : List A) (hw : w.length < D) :
      c.machine.exactAt law w ∧ c.machine.cost w = benchmark law w := by
    simpa using c.walk law ok.1 w [] D hw ok.2 rfl
  refine ⟨c.legal ok.1,fun w hw => (all w hw).1,fun w hw => (all w hw).2,?_⟩
  intro w hw
  refine sum_eq_zero fun i hi => sub_eq_zero.mpr (all _ ?_).2
  rw [List.length_take]
  exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (mem_range.mp hi) hw)

end Certificate
end CF6753
