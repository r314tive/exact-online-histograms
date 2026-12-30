import UniformPath

/-!
Select one distinguished occurrence of each symbol from a specified subset.
No positivity or unit mass assumption is needed for the identities.
-/
namespace Draws.Stability
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℚ)

def mark (i : A) (f : Pay A ℚ) : Pay A ℚ :=
  fun x => x i * f x

def shift (i : A) (f : Pay A ℚ) : Pay A ℚ :=
  fun x => f (bump x i)

theorem one_mark (i : A) (f : Pay A ℚ) :
    step p (mark i f) = fun x => mark i (step p f) x + p i * shift i f x := by
  funext x
  have he (j : A) : p j * mark i f (bump x j) =
      (x i : ℚ)*(p j*f (bump x j)) + if i=j then p j*f (bump x j) else 0 := by
    unfold mark
    rw [show bump x j i = x i + if i=j then 1 else 0 from rfl]
    split <;> push_cast <;> ring
  rw [step]
  simp only [he,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true]
  rfl

theorem shift_step (i : A) (f : Pay A ℚ) :
    shift i (step p f) = step p (shift i f) := by
  funext x
  exact sum_congr rfl fun j _ => congrArg (p j * ·) (congrArg f (bump_comm x i j))

theorem mean_shift (i : A) (f : Pay A ℚ) (n : ℕ) :
    mean p n (shift i f) = shift i (mean p n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mean,ih,mean,shift_step]

theorem mean_linear (f g : Pay A ℚ) (a : ℚ) (n : ℕ) (x : Counts A) :
    mean p n (fun y => f y+a*g y) x = mean p n f x+a*mean p n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [mean,step,ih,mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem count_mark (i : A) (f : Pay A ℚ) (n : ℕ) (x : Counts A) (h : x i=0) :
    mean p (n+1) (mark i f) x = (n+1:ℚ) * p i * mean p n f (bump x i) := by
  induction n generalizing f with
  | zero =>
    simp only [mean,one_mark]
    simp [mark,h,shift,mean]
  | succ n ih =>
    rw [mean,← mean_step,one_mark,mean_linear,ih,mean_step,mean_shift,shift,← mean]
    push_cast
    ring

def rise (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (n+k+1:ℚ)*rise n k

def advance (x : Counts A) (s : Finset A) : Counts A :=
  fun i => x i + if i ∈ s then 1 else 0

def marked (s : Finset A) (f : Pay A ℚ) : Pay A ℚ :=
  fun y => (∏ i ∈ s, (y i:ℚ))*f y

theorem all_marks (f : Pay A ℚ) (n : ℕ) (s : Finset A) (x : Counts A)
    (hx : ∀ i ∈ s, x i=0) :
    mean p (n+s.card) (marked s f) x =
      rise n s.card * (∏ i ∈ s, p i) * mean p n f (advance x s) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have h₁ : marked ∅ f = f := by funext y; simp [marked]
    have h₂ : advance x ∅ = x := by funext i; simp [advance]
    simp [h₁,h₂,rise]
  | @insert i s hi ih =>
    have he : marked (insert i s) f = mark i (marked s f) := by
      funext y
      simp only [marked,mark,prod_insert hi,mul_assoc]
    have hu : ∀ j ∈ s, bump x i j = 0 := by
      intro j hj
      have hn : j ≠ i := by rintro rfl; contradiction
      simp [bump,hn,hx j (mem_insert_of_mem hj)]
    have ha : advance (bump x i) s = advance x (insert i s) := by
      funext j
      by_cases hj : j=i
      · subst j; simp [advance,bump,hi]
      · simp [advance,bump,hj]
    rw [he,card_insert_of_not_mem hi,← Nat.add_assoc,count_mark _ _ _ _ _ (hx i (mem_insert_self _ _)),
        ih _ hu,ha,rise,prod_insert hi]
    push_cast
    ring

end Draws.Stability
