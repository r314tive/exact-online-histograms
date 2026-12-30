import CF6753.Model

/-!
A two-coordinate averaging inequality for finitely many independent draws.
The proof uses positive commuting operators and finite differences.
-/
namespace Draws
open Finset
variable {A R : Type} [Fintype A] [DecidableEq A]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev Counts (A : Type) := A → ℕ
abbrev Pay (A R : Type) := Counts A → R

def bump (x : Counts A) (a : A) : Counts A :=
  fun i => x i + if i = a then 1 else 0

def step (p : A → R) (f : Pay A R) : Pay A R :=
  fun x => ∑ a, p a * f (bump x a)

def mean (p : A → R) : ℕ → Pay A R → Pay A R
  | 0, f => f
  | n+1, f => step p (mean p n f)

def mix (p q : A → R) (t : R) : A → R := fun a => (1-t)*p a + t*q a

variable {p q : A → R} {f g : Pay A R}

omit [Fintype A] in
theorem bump_comm (x : Counts A) (i j : A) :
    bump (bump x i) j = bump (bump x j) i := by
  funext a
  exact Nat.add_right_comm _ _ _

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem step_comm (p q : A → R) (f : Pay A R) :
    step p (step q f) = step q (step p f) := by
  funext x
  simp only [step,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [bump_comm,mul_left_comm]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mean_step (p q : A → R) (n : ℕ) (f : Pay A R) :
    mean p n (step q f) = step q (mean p n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mean,mean,ih,step_comm]

theorem step_mono (hp : ∀ a, 0 ≤ p a) (h : f ≤ g) : step p f ≤ step p g :=
  fun _ => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hp i)

theorem mean_mono (hp : ∀ a, 0 ≤ p a) (h : f ≤ g) (n : ℕ) :
    mean p n f ≤ mean p n g := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_mono hp ih

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mean_sub (p : A → R) (n : ℕ) (f g : Pay A R) :
    mean p n (f-g) = mean p n f - mean p n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mean,ih,mean,mean]
    funext x
    simp only [step,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem step_mix (p q : A → R) (t : R) (f : Pay A R) (x : Counts A) :
    step (mix p q t) f x = (1-t)*step p f x + t*step q f x := by
  simp only [step,mix,add_mul,sum_add_distrib,mul_assoc,mul_sum]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem step_mix_pay (p : A → R) (t : R) (f g : Pay A R) (x : Counts A) :
    step p (fun y => (1-t)*f y + t*g y) x = (1-t)*step p f x + t*step p g x := by
  simp only [step,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> exact sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem compare (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (h : step p f ≤ step q f) (n : ℕ) :
    mean p n f ≤ mean q n f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [mean,mean]
    refine (step_mono hp ih).trans ?_
    rw [← mean_step,← mean_step]
    exact mean_mono hq h n

def Cross (p q : A → R) (f : Pay A R) : Prop :=
  step p (step p f - step q f) ≤ step q (step p f - step q f)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mixed_defect (p q : A → R) (t : R) (n : ℕ) (f : Pay A R) (x : Counts A) :
    step (mix p q t) (fun y => (1-t)*mean p n f y + t*mean q n f y) x -
      ((1-t)*mean p (n+1) f x + t*mean q (n+1) f x) =
    t*(1-t) * (mean q n (step p f - step q f) x - mean p n (step p f - step q f) x) := by
  rw [step_mix_pay,step_mix,step_mix,mean_sub,mean_sub]
  simp only [Pi.sub_apply,mean_step,mean]
  ring

theorem chord (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hc : Cross p q f)
    {t : R} (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) (x : Counts A) :
    (1-t)*mean p n f x + t*mean q n f x ≤ mean (mix p q t) n f x := by
  induction n generalizing x with
  | zero => simp only [mean]; exact le_of_eq (by ring)
  | succ n ih =>
    have hm : ∀ a, 0 ≤ mix p q t a := fun a =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hp a)) (mul_nonneg ht (hq a))
    have hj := mixed_defect p q t n f x
    have hz := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
      (sub_nonneg.mpr (compare hp hq hc n x))
    rw [← hj] at hz
    exact (sub_nonneg.mp hz).trans (step_mono hm (show _ ≤ mean (mix p q t) n f from ih) x)

end Draws
