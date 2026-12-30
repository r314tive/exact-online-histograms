import Correction

/-!
When an input position is skipped, a fixed run is independent of that
letter. A signed weight whose total along each coordinate line is
nonpositive can only increase its sum when those runs are removed.
All weights below are finite. No distribution over infinite paths, or
extension of a policy to non-rational probabilities, is used.
-/
namespace Draws.Cylinder
open Finset CF6753
variable {A Y S : Type} [Fintype A] [DecidableEq A] [Fintype S]

abbrev Matrix (A S : Type) := S → A → S → ℚ

def law (q : Policy A Y S) : Matrix A S := fun s a t =>
  (q.step s).goSkip t + (q.step s).goRead a t

def read (q : Policy A Y S) : Matrix A S := fun s a t => (q.step s).goRead a t

def signTest (g : Pay A ℚ) : ℕ → Counts A → Prop
  | 0,_ => True
  | k+1,x => (k=0 → ∑ a, g (bump x a) ≤ 0) ∧ ∀ i, signTest g k (bump x i)

def back (M : Matrix A S) (v : S → ℚ) (g : Pay A ℚ) : ℕ → Counts A → S → ℚ
  | 0,x,s => g x * v s
  | k+1,x,s => ∑ a, fair A ℚ a *
      ∑ t, M s a t * back M v g k (bump x a) t

variable {M : Matrix A S} {v : S → ℚ} {g : Pay A ℚ} {x : Counts A}

theorem line (hM : ∀ s a t, 0 ≤ M s a t) (hv : ∀ s, 0 ≤ v s) (k : ℕ)
    (hx : signTest g (k+1) x) (s : S) :
    ∑ i, back M v g k (bump x i) s ≤ 0 := by
  induction k generalizing x s with
  | zero =>
    simp only [back,← sum_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (hx.1 rfl) (hv s)
  | succ k ih =>
    simp only [back]
    rw [sum_comm]
    apply sum_nonpos
    intro a _
    rw [← mul_sum,sum_comm]
    have hn : 0 ≤ fair A ℚ a := div_nonneg zero_le_one (Nat.cast_nonneg _)
    apply mul_nonpos_of_nonneg_of_nonpos hn
    apply sum_nonpos
    intro t _
    rw [← mul_sum]
    simp_rw [bump_comm x _ a]
    exact mul_nonpos_of_nonneg_of_nonpos (hM s a t) (ih (hx.2 a) t)

variable [Fintype Y] {q : Policy A Y S}

omit [Fintype A] [DecidableEq A] in
theorem law_nn (hl : q.legal) (s : S) (a : A) (t : S) : 0 ≤ law q s a t :=
  add_nonneg ((hl.2 s).2.2.1 t) ((hl.2 s).2.2.2.1 a t)

omit [Fintype A] [DecidableEq A] in
theorem read_nn (hl : q.legal) (s : S) (a : A) (t : S) : 0 ≤ read q s a t :=
  (hl.2 s).2.2.2.1 a t

theorem deletion (hl : q.legal) (hv : ∀ s, 0 ≤ v s) (k : ℕ) (hx : signTest g k x) (s : S) :
    back (law q) v g k x s ≤ back (read q) v g k x s := by
  induction k generalizing x s with
  | zero => exact le_rfl
  | succ k ih =>
    have hskip : ∑ a, ∑ t, (q.step s).goSkip t * back (law q) v g k (bump x a) t ≤ 0 := by
      rw [sum_comm]
      apply sum_nonpos
      intro t _
      rw [← mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos ((hl.2 s).2.2.1 t) (line (law_nn hl) hv k hx t)
    have hsplit (a : A) (t : S) : law q s a t = (q.step s).goSkip t + read q s a t := rfl
    rw [back,back]
    unfold fair
    rw [← mul_sum,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (Nat.cast_nonneg _))
    simp only [hsplit,add_mul,sum_add_distrib]
    apply le_trans (add_le_of_nonpos_left hskip)
    exact sum_le_sum fun a _ => sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (ih (hx.2 a) t) (read_nn hl s a t)

end Draws.Cylinder
