import PairMean

/-!
Symmetric functions with a nonpositive second difference on a coordinate pair.
At a strict bend after one occurrence of every other symbol, the comparison
is strict at the first possible full cover.
-/
namespace Draws
open Finset
variable {A R : Type} [Fintype A] [DecidableEq A] [Field R]

def flipAt {B : Type} (i j : A) (v : A → B) : A → B := fun a => v (Equiv.swap i j a)

def Symmetric (f : Pay A R) : Prop := ∀ i j x, f (flipAt i j x) = f x

def bend (f : Pay A R) (i j : A) (x : Counts A) : R :=
  f (bump (bump x i) i) + f (bump (bump x j) j) - 2*f (bump (bump x i) j)

def others (i j : A) := (univ.erase i).erase j

def mark (s : Finset A) : Counts A := fun i => if i ∈ s then 1 else 0

variable {p q : A → R} {f g : Pay A R} {i j : A}

omit [Fintype A] in
theorem swap_bump (i j a : A) (x : Counts A) :
    flipAt i j (bump x a) = bump (flipAt i j x) (Equiv.swap i j a) := by
  funext k
  simp only [bump,flipAt]
  simp only [show (Equiv.swap i j k = a) = (k = Equiv.swap i j a) by
        apply propext; exact (Equiv.swap i j).apply_eq_iff_eq_symm_apply]

theorem mean_swap (hf : Symmetric f) (p : A → R) (i j : A) (n : ℕ) (x : Counts A) :
    mean (flipAt i j p) n f x = mean p n f (flipAt i j x) := by
  induction n generalizing x with
  | zero => exact (hf i j x).symm
  | succ n ih =>
    simp only [mean, step,ih,swap_bump,flipAt]
    exact Equiv.sum_comp (Equiv.swap i j) (fun a => p a * mean p n f (bump (flipAt i j x) a))

theorem step_delta (hij : i ≠ j) (p : A → R) (f : Pay A R) (x : Counts A) :
    step p f x - step (flipAt i j p) f x = (p i-p j)*(f (bump x i)-f (bump x j)) := by
  rw [step,step,← sum_sub_distrib]
  let d (a : A) := p a * f (bump x a) - flipAt i j p a * f (bump x a)
  have he : ∑ a ∈ others i j, d a = 0 := by
    refine sum_eq_zero fun a ha => ?_
    simp only [others,mem_erase] at ha
    simp [d,flipAt,Equiv.swap_apply_of_ne_of_ne ha.2.1 ha.1]
  have hj : j ∈ (univ : Finset A).erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hc := sum_erase_add _ d hj
  rw [show ∑ a ∈ (univ.erase i).erase j, d a = 0 from he,zero_add] at hc
  change ∑ a, d a = _
  rw [← sum_erase_add _ d (mem_univ i),← hc]
  simp only [d,flipAt,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

theorem cross_formula (hij : i ≠ j) (p : A → R) (f : Pay A R) (x : Counts A) :
    let q := flipAt i j p
    step p (step p f-step q f) x - step q (step p f-step q f) x =
    (p i-p j)^2 * bend f i j x := by
  dsimp only
  rw [step_delta hij,Pi.sub_apply,Pi.sub_apply,step_delta hij,step_delta hij,bend,
    bump_comm x j i]
  ring

variable [LinearOrder R] [IsStrictOrderedRing R]

def PairConcave (f : Pay A R) : Prop := ∀ i j x, i ≠ j → bend f i j x ≤ 0

theorem is_cross (hij : i ≠ j) (hc : PairConcave f) (p : A → R) : Cross p (flipAt i j p) f := by
  intro x
  apply sub_nonpos.mp
  rw [cross_formula hij]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hc i j x hij)

theorem smooth (hij : i ≠ j) (hf : Symmetric f) (hc : PairConcave f)
    (hp : ∀ a, 0 ≤ p a) {t : R} (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    mean p n f 0 ≤ mean (mix p (flipAt i j p) t) n f 0 := by
  have h := chord hp (fun a => hp (Equiv.swap i j a)) (is_cross hij hc p) ht hu n 0
  change (1-t)*mean p n f 0 + t*mean (flipAt i j p) n f 0 ≤ _ at h
  rw [mean_swap hf,show flipAt i j (0 : Counts A) = 0 from rfl] at h
  exact le_trans (le_of_eq (by ring)) h

theorem mark_lt (hp : ∀ a, 0 ≤ p a) (hs : f ≤ g) (s : Finset A)
    (hpos : ∀ a ∈ s, 0 < p a) (x : Counts A) (h : f (x+mark s) < g (x+mark s)) :
    mean p s.card f x < mean p s.card g x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa [mean,show mark (∅ : Finset A) = 0 by ext; simp [mark]] using h
  | @insert a s ha ih =>
    have hx : x + mark (insert a s) = bump x a + mark s := by
      funext k
      by_cases he : k = a
      · subst k; simp [mark,bump,ha]
      · simp [mark,bump,he]
    rw [hx] at h
    rw [card_insert_of_not_mem ha,mean,mean]
    exact sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (mean_mono hp hs _ _) (hp b))
      ⟨a,mem_univ _,mul_lt_mul_of_pos_left
        (ih (fun b hb => hpos _ (mem_insert_of_mem hb)) (bump x a) h)
        (hpos _ (mem_insert_self _ _))⟩



def CoverBend (f : Pay A R) : Prop :=
  ∀ i j, i ≠ j → bend f i j (mark (others i j)) < 0

/-- A strict comparison uses just one assignment of the other letters. -/
theorem strict_smooth (hij : i ≠ j) (hf : Symmetric f) (hc : PairConcave f)
    (hb : CoverBend f) (hp : ∀ a, 0 ≤ p a) (hd : p i ≠ p j)
    (hpos : ∀ a ∈ others i j, 0 < p a)
    {t : R} (ht : 0 < t) (hu : t < 1) :
    mean p (Fintype.card A) f 0 < mean (mix p (flipAt i j p) t) (Fintype.card A) f 0 := by
  let q := flipAt i j p
  let z := step p f-step q f
  let n := (others i j).card
  have hn : n+1+1 = Fintype.card A := by
    have hj : j ∈ (univ : Finset A).erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
    rw [show n = ((univ.erase i).erase j).card from rfl,card_erase_add_one hj,
      card_erase_add_one (mem_univ i),card_univ]
  have hq : ∀ a, 0 ≤ q a := fun a => hp _
  have ho : ∀ a ∈ others i j, 0 < q a := by
    intro a ha
    have he := hpos _ ha
    simp only [others,mem_erase] at ha
    simpa only [q,flipAt,Equiv.swap_apply_of_ne_of_ne ha.2.1 ha.1] using he
  have hh : step p z ≤ step q z := is_cross hij hc p
  have hs : step p z (0+mark (others i j)) < step q z (0+mark (others i j)) := by
    rw [zero_add,← sub_neg]
    change step p (step p f-step (flipAt i j p) f) _ -
      step (flipAt i j p) (step p f-step (flipAt i j p) f) _ < 0
    rw [cross_formula hij]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hd)) (hb i j hij)
  have he : mean p (n+1) z 0 < mean q (n+1) z 0 := by
    rw [mean,mean]
    refine lt_of_le_of_lt (step_mono hp (compare hp hq hh n) 0) ?_
    rw [← mean_step,← mean_step]
    exact mark_lt hq hh _ ho 0 hs
  have hh' := mul_pos (mul_pos ht (sub_pos.mpr hu)) (sub_pos.mpr he)
  dsimp only [z] at hh'
  rw [← mixed_defect] at hh'
  have hm : ∀ a, 0 ≤ mix p q t a := fun a =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (hp a)) (mul_nonneg ht.le (hq a))
  have hj := lt_of_lt_of_le (sub_pos.mp hh') (step_mono hm
    (show _ ≤ mean (mix p q t) (n+1) f from chord hp hq hh ht.le hu.le _ ) 0)
  rw [← hn]
  have hqq : mean q (n+1+1) f 0 = mean p (n+1+1) f 0 := mean_swap hf p i j _ 0
  rw [hqq] at hj
  exact lt_of_eq_of_lt (by ring) hj

end Draws
