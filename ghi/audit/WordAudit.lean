import CF6753.Minimax
import Moments

/-! Connect the finite moment test to the original policy and minimax definitions. -/

namespace WordMoments
open Finset CF6753

section PolicyTest
variable {A Y S : Type} [Fintype A] [Nonempty A] [Fintype Y] [Fintype S]

def row (p : Policy A Y S) (s : S) : Option A × Y → ℚ
  | (none,y) => (p.step s).stopSkip y
  | (some a,y) => (p.step s).stopRead a y

def expected (law : List A → Y → ℚ) (w : List A) : Option A × Y → ℚ
  | (none,y) => common law w y
  | (some a,y) => law (w ++ [a]) y - common law w y

omit [Fintype A] [Nonempty A] [Fintype Y] in
theorem advance_reach {W : Type} (p : Policy A Y S) (word : W → List A) :
    advance (fun w => p.reach (word w))
      (fun a i j => (p.step i).goSkip j + (p.step i).goRead a j) =
    fun x => p.reach (word x.1 ++ [x.2]) := by
  funext x
  rw [Policy.reach_snoc]
  rfl

theorem row_iff {p : Policy A Y S} (hp : p.legal) (law : List A → Y → ℚ)
    (w : List A) :
    (∀ o, dot (p.reach w) (fun i => row p i o) = expected law w o) ↔
    p.exactAt law w ∧ p.cost w = benchmark law w := by
  constructor
  · intro test
    have hs : ∀ y, p.skip w y = common law w y := fun y => test (none,y)
    have hr : ∀ a y, p.read w a y = law (w ++ [a]) y - common law w y :=
      fun a y => test (some a,y)
    have he : p.exactAt law w := by
      intro a y
      rw [Policy.answer, hs y, hr a y, add_sub_cancel]
    exact ⟨he, (Policy.tight_iff hp he).mpr hs⟩
  · rintro ⟨he,hc⟩ ⟨_|a,y⟩
    · exact (Policy.tight_iff hp he).mp hc y
    · change p.read w a y = law (w ++ [a]) y - common law w y
      rw [← he a y, Policy.answer, (Policy.tight_iff hp he).mp hc y, add_sub_cancel_left]

theorem all_steps_iff {p : Policy A Y S} (hp : p.legal) (law : List A → Y → ℚ) (D : ℕ) :
    (∀ w : List A, w.length < D → p.exactAt law w ∧ p.cost w = benchmark law w) ↔
    p.exactThrough law D ∧ Minimax.worst law D p = 0 := by
  constructor
  · intro steps
    refine ⟨fun w hw => (steps w hw).1, ?_⟩
    obtain ⟨w, hw, hmax⟩ := Minimax.attains law D p
    rw [← hmax, Policy.excess]
    refine sum_eq_zero fun i hi => sub_eq_zero.mpr (steps _ ?_).2
    rw [List.length_take]
    exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hi).trans_eq hw)
  · rintro ⟨he,hm⟩ w hw
    refine ⟨he w hw, ?_⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    let x := w ++ List.replicate (D-w.length) a
    have hlen : x.length = D := by
      dsimp only [x]
      rw [List.length_append, List.length_replicate, Nat.add_sub_of_le hw.le]
    have hz : p.excess law x = 0 :=
      le_antisymm ((Minimax.le_worst law D p x hlen).trans_eq hm)
        (Policy.nonneg hp he x hlen.le)
    have hn (i : ℕ) (hi : i ∈ range x.length) :
        0 ≤ p.cost (x.take i) - benchmark law (x.take i) := by
      apply sub_nonneg.mpr (Policy.benchmark_le hp (he _ ?_))
      rw [List.length_take]
      exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hi).trans_eq hlen)
    have h0 := (sum_eq_zero_iff_of_nonneg hn).mp hz w.length
      (mem_range.mpr (hw.trans_eq hlen.symm))
    simpa only [x, List.take_left] using sub_eq_zero.mp h0
end PolicyTest

section Sampling
variable {m K : ℕ} [NeZero m] {S : Type} [Fintype S]

def key {m n : ℕ} (w : List.Vector (Fin m) n) : Fin m → Fin (n+1) :=
  fun i => ⟨w.val.count i, Nat.lt_succ.mpr (List.count_le_length.trans_eq w.property)⟩

def representative {m n : ℕ} (g : Fin m → Fin (n+1)) : List (Fin m) :=
  histWord (fun i => (g i).val)

theorem expected_key (K : ℕ) {n : ℕ} (w : List.Vector (Fin m) n) :
    expected (boxLaw m K) (representative (key w)) = expected (boxLaw m K) w.val := by
  have same (a : Fin m) (y : Box m K) :
      boxLaw m K (representative (key w) ++ [a]) y = boxLaw m K (w.val ++ [a]) y := by
    apply target_congr_counts
    intro i
    simp only [List.count_append, representative, count_histWord, key]
  have low (y : Box m K) :
      common (boxLaw m K) (representative (key w)) y = common (boxLaw m K) w.val y := by
    unfold common
    simp only [same]
  funext o
  rcases o with ⟨_|a,y⟩ <;> simp only [expected, same, low]

/-- At each depth, aggregate only the linear term by input histogram.
The quadratic term retains the sum of squared predictions over individual words. -/
def score (p : Policy (Fin m) (Box m K) S) (n : ℕ) : ℚ :=
  let v := fun w : List.Vector (Fin m) n => p.reach w.val
  energy (byKey key (fun _ : List.Vector (Fin m) n => 1))
    (first key v) (second v) (row p) (fun g => expected (boxLaw m K) (representative g))

theorem score_iff {p : Policy (Fin m) (Box m K) S} (hp : p.legal) (n : ℕ) :
    score p n = 0 ↔
    ∀ w : List.Vector (Fin m) n, p.exactAt (boxLaw m K) w.val ∧
      p.cost w.val = benchmark (boxLaw m K) w.val := by
  unfold score
  dsimp only
  rw [exact_iff]
  apply forall_congr'
  intro w
  rw [expected_key]
  exact row_iff hp _ _

theorem all_scores_iff {p : Policy (Fin m) (Box m K) S} (hp : p.legal) (D : ℕ) :
    (∀ n < D, score p n = 0) ↔
    p.exactThrough (boxLaw m K) D ∧ Minimax.worst (boxLaw m K) D p = 0 := by
  rw [← all_steps_iff hp]
  constructor
  · intro test w hw
    exact (score_iff hp _).mp (test _ hw) ⟨w,rfl⟩
  · intro steps n hn
    apply (score_iff hp _).mpr
    exact fun w => steps w.val (w.property.trans_lt hn)

theorem attains_minimum {p : Policy (Fin m) (Box m K) S} (hp : p.legal)
    (D : ℕ) (test : ∀ n < D, score p n = 0) :
    IsLeast (Minimax.achieved (boxLaw m K) D) 0 := by
  obtain ⟨he,hw⟩ := (all_scores_iff hp D).mp test
  exact ⟨⟨S, inferInstance, p, hp, he, hw⟩, fun _ h => Minimax.achieved_nonneg _ _ h⟩

end Sampling

#print axioms advance_reach
#print axioms row_iff
#print axioms all_steps_iff
#print axioms expected_key
#print axioms score_iff
#print axioms all_scores_iff
#print axioms attains_minimum
end WordMoments
