import Cover

/-! Two directions at the lower end of the word distribution. -/
namespace Draws.Stability
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {x : Counts A} {p : A → ℚ}

theorem size_bump (x : Counts A) (a : A) :
    (∑ i, bump x a i) = (∑ i, x i) + 1 := by
  simp only [bump,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem residual_upper (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (n : ℕ) (x : Counts A) :
    mean p n residual x ≤ 1/(((∑ i, x i)+n+1 : ℕ) : ℚ) := by
  induction n generalizing x with
  | zero =>
    rw [mean,Nat.add_zero]
    exact div_le_div_of_nonneg_left zero_le_one
      (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_le.mpr (volume_low x))
  | succ n ih =>
    let z := 1/(((∑ i, x i)+(n+1)+1 : ℕ) : ℚ)
    have h (i : A) : mean p n residual (bump x i) ≤ z := by
      have hh := ih (bump x i)
      rw [size_bump,Nat.add_right_comm _ 1 n] at hh
      simpa only [z,Nat.add_assoc] using hh
    exact (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i))).trans_eq
      (show (∑ i, p i*z) = z by rw [← sum_mul,hs,one_mul])

theorem residual_nn (hp : ∀ a, 0 ≤ p a) (n : ℕ) (x : Counts A) :
    0 ≤ mean p n residual x := by
  induction n generalizing x with
  | zero => exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  | succ n ih => exact sum_nonneg fun a _ => mul_nonneg (hp a) (ih _)

theorem one_branch (hp : ∀ a, 0 ≤ p a) (n : ℕ) (x : Counts A) (i : A) :
    p i ^ n * residual (fun j => x j + if j=i then n else 0) ≤ mean p n residual x := by
  induction n generalizing x with
  | zero => simp [mean]
  | succ n ih =>
    rw [pow_succ',mul_assoc,mean,step]
    have he : (fun j => x j + if j=i then n+1 else 0) =
        (fun j => bump x i j + if j=i then n else 0) := by
      funext j
      by_cases hj : j=i <;> simp [bump,hj]
      omega
    rw [he]
    exact (mul_le_mul_of_nonneg_left (ih (bump x i)) (hp i)).trans
      (single_le_sum (f := fun a => p a * mean p n residual (bump x a))
        (fun a _ => mul_nonneg (hp a) (residual_nn hp _ _)) (mem_univ i))

theorem concentration (hp : ∀ a, 0 ≤ p a) (n : ℕ) (i : A) :
    p i^n / ((n:ℚ)+1) ≤ mean p n residual 0 := by
  let x : Counts A := fun j => (0 : Counts A) j + if j=i then n else 0
  have he : volume x = n+1 := by
    unfold volume
    rw [prod_eq_single_of_mem i (mem_univ _) (fun a _ ha => by simp [x,ha])]
    simp [x]
  have h : p i^n * residual x ≤ _ := one_branch hp n 0 i
  simpa only [residual,he,Nat.cast_add,Nat.cast_one,mul_one_div] using h

theorem cover_limit (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (n : ℕ) (i : A) :
    rise n (Fintype.card A) * (∏ i, p i) * (p i^n / ((n:ℚ)+1)) ≤
      mean p (n+Fintype.card A) covered 0 ∧
    mean p (n+Fintype.card A) covered 0 ≤
      rise n (Fintype.card A) * (∏ i, p i) / ((n:ℚ)+1) := by
  have h := mul_nonneg (rise_nn n (Fintype.card A)) (nn_product univ hp)
  rw [coverage]
  refine ⟨mul_le_mul_of_nonneg_left (concentration hp n i) h,?_⟩
  have hu := mul_le_mul_of_nonneg_left (residual_upper hp hs n 0) h
  simpa only [Pi.zero_apply,sum_const_zero,Nat.zero_add,Nat.cast_add,Nat.cast_one,mul_one_div] using hu

variable [Nonempty A]

theorem cover_factor (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (n : ℕ) :
    factor p * mean (fair A ℚ) (n+Fintype.card A) covered 0 ≤
      mean p (n+Fintype.card A) covered 0 := by
  have h : factor p * (∏ i, fair A ℚ i) = ∏ i, p i :=
    div_mul_cancel₀ _ product_fair.ne'
  rw [coverage,coverage,← mul_assoc,mul_left_comm (factor p),h]
  exact mul_le_mul_of_nonneg_left (residual_min n hp hs)
    (mul_nonneg (rise_nn _ _) (nn_product univ hp))

end Draws.Stability
