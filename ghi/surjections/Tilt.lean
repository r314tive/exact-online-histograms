import Association

/-!
Symmetric likelihood of a terminal count array. Pairing two labellings
reduces Schur convexity to an inequality between two integer monomials.
No logarithms or full-support assumption are needed.
-/
namespace Draws.Conditioned
open Finset Path
variable {A : Type} [Fintype A] [DecidableEq A] {x y : Counts A} {i j : A} {p : A → ℚ}

noncomputable def permSpace (A : Type) [Fintype A] [DecidableEq A] :
    Fintype (Equiv.Perm A) :=
  Fintype.ofInjective (fun σ : Equiv.Perm A => (σ : A → A)) Equiv.coe_fn_injective

def label (p : A → ℚ) (σ : Equiv.Perm A) : A → ℚ := fun a => p (σ a)

def likelihood (p : A → ℚ) (x : Counts A) := ∏ i, p i ^ x i

omit [DecidableEq A] in
theorem likelihood_bump (p : A → ℚ) (x : Counts A) (i : A) [DecidableEq A] :
    likelihood p (bump x i) = likelihood p x * p i := by
  simp only [likelihood,bump,pow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem i (mem_univ i) (fun j _ hj => by simp [hj])]
  simp

theorem label_swap (p : A → ℚ) (σ : Equiv.Perm A) (i j : A) (x : Counts A) :
    likelihood (label p σ) (flipAt i j x) =
      likelihood (label p (σ*Equiv.swap i j)) x := by
  rw [likelihood,likelihood]
  have h := Equiv.prod_comp (Equiv.swap i j) (fun a => label p σ a ^ flipAt i j x a)
  simpa only [flipAt,label,Equiv.Perm.mul_apply,Equiv.swap_apply_self] using h.symm

omit [Fintype A] [DecidableEq A] in
theorem power_compare {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Closer i j x y) :
    a^(y i)*b^(y j)+a^(y j)*b^(y i) ≤ a^(x i)*b^(x j)+a^(x j)*b^(x i) := by
  let k := x i - y i
  let l := y i - x j
  have hc : x i = x j + l + k := by
    have := h.large; have := h.small; have := h.right; unfold l k; omega
  have hd : y i = x j + l := by
    have := h.small; have := h.right; unfold l; omega
  have he : y j = x j + k := by
    have := h.total; have := h.large; unfold k; omega
  have hu : 0 ≤ (a^k-b^k)*(a^l-b^l) := by
    rcases le_total a b with hab|hab
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha hab _))
        (sub_nonpos.mpr (pow_le_pow_left₀ ha hab _))
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hab _))
      (sub_nonneg.mpr (pow_le_pow_left₀ hb hab _))
  have hz := mul_nonneg (mul_nonneg (pow_nonneg ha (x j)) (pow_nonneg hb (x j))) hu
  rw [hc,hd,he]
  simp only [pow_add]
  linarith

theorem pair_price (hp : ∀ a, 0 ≤ p a) (h : Closer i j x y) :
    likelihood p y + likelihood p (flipAt i j y) ≤
      likelihood p x + likelihood p (flipAt i j x) := by
  let k := ∏ a ∈ others i j, p a ^ x a
  have hx (v : Counts A) (hv : ∀ a, a ≠ i → a ≠ j → v a = x a) :
      likelihood p v = (p i ^ v i * p j ^ v j)*k := by
    rw [likelihood,Stability.split _ h.diff]
    congr 1
    exact prod_congr rfl fun a ha =>
      congrArg (p a ^ ·) (hv a (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1)
  have he (v : Counts A) (hv : ∀ a, a ≠ i → a ≠ j → v a = x a) :
      likelihood p v + likelihood p (flipAt i j v) =
        (p i ^ v i * p j ^ v j + p i ^ v j * p j ^ v i)*k := by
    have ht (a : A) (ha : a ≠ i) (hb : a ≠ j) : flipAt i j v a = x a := by
      rw [flipAt,Equiv.swap_apply_of_ne_of_ne ha hb,hv a ha hb]
    rw [hx v hv,hx _ ht,← add_mul]
    simp only [flipAt,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [he x (fun _ _ _ => rfl),he y (fun a hi hj => (h.same a hi hj).symm)]
  exact mul_le_mul_of_nonneg_right (power_compare (hp _) (hp _) h)
    (Stability.nn_product (others i j) (fun a => pow_nonneg (hp a) (x a)))

variable [Fintype (Equiv.Perm A)]

def tilt (p : A → ℚ) (x : Counts A) :=
  ∑ σ : Equiv.Perm A, likelihood (label p σ) x

theorem tilt_swap (p : A → ℚ) (i j : A) (x : Counts A) :
    tilt p (flipAt i j x) = tilt p x := by
  simp only [tilt,label_swap]
  exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ => likelihood (label p σ) x)

theorem tilt_order (hp : ∀ a, 0 ≤ p a) (h : Closer i j x y) : tilt p y ≤ tilt p x := by
  have hu : tilt p y + tilt p (flipAt i j y) ≤ tilt p x + tilt p (flipAt i j x) := by
    simp only [tilt,← sum_add_distrib]
    apply sum_le_sum
    intro σ _
    exact pair_price (fun a => hp (σ a)) h
  rw [tilt_swap,tilt_swap] at hu
  linarith

theorem tilted_better (hp : ∀ a, 0 ≤ p a) :
    Better (A:=A) (fun _ x => -tilt p x) := by
  refine ⟨?_,fun _ => le_rfl,?_⟩
  · intro i j x t; exact congrArg Neg.neg (tilt_swap p i j x)
  · intro i j x y t h; exact neg_le_neg (tilt_order hp h)

end Draws.Conditioned
