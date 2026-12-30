import Closer

/-!
Symmetrise a value function at a pair of labelled orientations.
The formula for one step only needs two powers, even when one weight is zero.
-/
namespace Draws.Path
open Finset
variable {A : Type} [DecidableEq A] {i j : A} {x : Counts A} {p : A → ℚ}

def folded (i j : A) (p : A → ℚ) (f : Pay A ℚ) (x : Counts A) : ℚ :=
  let k := x i - x j
  ((p i)^k * f x + (p j)^k * f (flipAt i j x)) / norm (p i) (p j) k

theorem flip_equal (h : x i = x j) : flipAt i j x = x := by
  funext a
  by_cases hi : a = i
  · subst a; simp [flipAt,h]
  by_cases hj : a = j
  · subst a; simp [flipAt,h]
  simp [flipAt,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem folded_same (h : x i = x j) (p : A → ℚ) (f : Pay A ℚ) :
    folded i j p f x = f x := by
  simp only [folded,flip_equal h,h,Nat.sub_self,norm,pow_zero]
  ring

theorem folded_const (hi : 0 < p i) (hj : 0 ≤ p j) (x : Counts A) (z : ℚ) :
    folded i j p (fun _ => z) x = z := by
  simp only [folded,← add_mul]
  exact mul_div_cancel_left₀ z (norm_pos hi hj _).ne'

def pairStep (i j : A) (p : A → ℚ) (f : Pay A ℚ) (x : Counts A) :=
  p i * f (bump x i) + p j * f (bump x j)

theorem fold_pair_step (hne : i ≠ j) (hi : 0 < p i) (hj : 0 ≤ p j)
    (hx : x j ≤ x i) (f : Pay A ℚ) :
    folded i j p (pairStep i j p f) x =
      out (p i) (p j) (x i - x j) * folded i j p f (bump x i) +
      (p i+p j-out (p i) (p j) (x i-x j)) * folded i j p f (bump x (inLetter i j x)) := by
  rcases hx.eq_or_lt with h|h
  · rw [folded_same h.symm,inLetter,if_pos h.symm]
    simp only [pairStep,folded,swap_bump,flip_equal h.symm,Equiv.swap_apply_left]
    have he : bump x i i - bump x i j = 1 := by simp [bump,hne.symm,h]
    rw [he,norm,pow_one,pow_one]
    rw [← add_mul,add_sub_cancel, mul_div_cancel₀ _ (add_pos_of_pos_of_nonneg hi hj).ne']
  · let k := x i-x j-1
    have hg : x i-x j=k+1 := by dsimp [k];omega
    have hu : bump x i i-bump x i j=k+2 := by simp [bump,hne.symm];omega
    have hv : bump x j i-bump x j j=k := by simp [bump,hne];omega
    rw [inLetter,if_neg h.ne']
    simp only [folded,hg,hu,hv,swap_bump,Equiv.swap_apply_left,Equiv.swap_apply_right,pairStep]
    rw [add_comm (p i * f (bump (flipAt i j x) i))]
    exact split_identity hi hj k _ _ _ _

variable [Fintype A]

theorem split_step (hne : i ≠ j) (p : A → ℚ) (f : Pay A ℚ) (x : Counts A) :
    step p f x = (∑ a ∈ others i j, p a * f (bump x a)) + pairStep i j p f x := by
  have hj : j ∈ (univ : Finset A).erase i := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  rw [step,← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj,others,pairStep]
  ring

theorem fold_step (hne : i ≠ j) (hi : 0 < p i) (hj : 0 ≤ p j)
    (hx : x j ≤ x i) (f : Pay A ℚ) :
    folded i j p (step p f) x =
      (∑ a ∈ others i j, p a * folded i j p f (bump x a)) +
      (out (p i) (p j) (x i - x j) * folded i j p f (bump x i) +
      (p i+p j-out (p i) (p j) (x i-x j)) * folded i j p f (bump x (inLetter i j x))) := by
  rw [← fold_pair_step hne hi hj hx]
  simp only [folded,split_step hne]
  rw [mul_add,mul_add,add_add_add_comm,add_div]
  congr 1
  rw [mul_sum,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro a ha
  simp only [others,mem_erase] at ha
  have hg : bump x a i-bump x a j=x i-x j := by simp [bump,ha.1.symm,ha.2.1.symm]
  rw [hg,swap_bump,Equiv.swap_apply_of_ne_of_ne ha.2.1 ha.1]
  ring

end Draws.Path
