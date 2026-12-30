import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
A finite moment test for equality on each ordered word.

W indexes words, H their histograms, S the current states and O the output
coordinates. The columns of b may encode both a common skip law and the
separate read laws. No stochasticity is needed for the algebraic identities.
-/

namespace WordMoments
open Finset

variable {W H S O : Type} [Fintype W] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype O]

section Core

def byKey (h : W → H) (v : W → ℚ) (g : H) : ℚ :=
  ∑ w, if h w = g then v w else 0

def first (h : W → H) (p : W → S → ℚ) (g : H) (i : S) : ℚ :=
  byKey h (fun w => p w i) g

def second (p : W → S → ℚ) (i j : S) : ℚ :=
  ∑ w, p w i * p w j

def dot (p b : S → ℚ) : ℚ := ∑ i, p i * b i

theorem byKey_pair (h : W → H) (v : W → ℚ) (z : H → ℚ) :
    (∑ g, byKey h v g * z g) = ∑ w, v w * z (h w) := by
  simp only [byKey, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem first_pair (h : W → H) (p : W → S → ℚ) (b : S → ℚ) (z : H → ℚ) :
    (∑ g, dot (first h p g) b * z g) = ∑ w, dot (p w) b * z (h w) := by
  simp only [dot, sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset W))]
  refine sum_congr rfl fun i _ => ?_
  simpa only [first, mul_assoc] using
    byKey_pair h (fun w => p w i) (fun g => b i * z g)

theorem second_pair (p : W → S → ℚ) (b c : S → ℚ) :
    (∑ i, ∑ j, second p i j * (b i * c j)) = ∑ w, dot (p w) b * dot (p w) c := by
  unfold second dot
  calc
    _ = ∑ i, ∑ w, ∑ j, p w i * p w j * (b i * c j) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [sum_mul]
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring

/-- The computable expression needs only multiplicities, grouped first
moments and one global (not per histogram) second moment. -/
def energy (copies : H → ℚ) (m : H → S → ℚ) (q : S → S → ℚ)
    (b : S → O → ℚ) (t : H → O → ℚ) : ℚ :=
  ∑ o, ((∑ i, ∑ j, q i j * (b i o * b j o)) -
    2 * (∑ g, dot (m g) (fun i => b i o) * t g o) +
    ∑ g, copies g * (t g o)^2)

theorem energy_eq (h : W → H) (p : W → S → ℚ) (b : S → O → ℚ) (t : H → O → ℚ) :
    energy (byKey h (fun _ => 1)) (first h p) (second p) b t =
    ∑ o, ∑ w, (dot (p w) (fun i => b i o) - t (h w) o)^2 := by
  unfold energy
  refine sum_congr rfl fun o _ => ?_
  rw [second_pair p (fun i => b i o) (fun i => b i o),
      first_pair h p (fun i => b i o) (fun g => t g o),
      byKey_pair h (fun _ => 1) (fun g => (t g o)^2),
      mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by ring

theorem exact_iff (h : W → H) (p : W → S → ℚ) (b : S → O → ℚ) (t : H → O → ℚ) :
    energy (byKey h (fun _ => 1)) (first h p) (second p) b t = 0 ↔
    ∀ w o, dot (p w) (fun i => b i o) = t (h w) o := by
  rw [energy_eq, sum_eq_zero_iff_of_nonneg
    (fun o _ => sum_nonneg fun w _ => sq_nonneg _)]
  constructor
  · intro hs w o
    have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (hs o (mem_univ o))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (e w (mem_univ w)))
  · intro he o _
    exact sum_eq_zero fun w _ => by rw [he w o, sub_self, zero_pow (by decide : 2 ≠ 0)]

/-- Clearing common denominators changes the score by a known square. -/
theorem energy_scaled (h : W → H) (p : W → S → ℚ) (b : S → O → ℚ) (t : H → O → ℚ)
    (d l : ℚ) :
    energy (byKey h (fun _ => 1))
      (first h (fun w i => d * p w i)) (second (fun w i => d * p w i))
      (fun i o => l * b i o) (fun g o => d * l * t g o) =
    (d*l)^2 * energy (byKey h (fun _ => 1)) (first h p) (second p) b t := by
  have move (w : W) (o : O) :
      dot (fun i => d * p w i) (fun i => l * b i o) =
        d * l * dot (p w) (fun i => b i o) := by
    unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [energy_eq, energy_eq, mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [move]
  ring

/-- Two unequal predictions on words with the same key force a positive
score, even if a test of the average in each group succeeds. -/
theorem order_detected (h : W → H) (p : W → S → ℚ) (b : S → O → ℚ) (t : H → O → ℚ)
    {w v : W} {o : O} (same : h w = h v)
    (different : dot (p w) (fun i => b i o) ≠ dot (p v) (fun i => b i o)) :
    0 < energy (byKey h (fun _ => 1)) (first h p) (second p) b t := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [energy_eq]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · intro hz
    have agree := (exact_iff h p b t).mp hz.symm
    exact different (by rw [agree w o, agree v o, same])

end Core

section Step
variable {A R J : Type} [Fintype A] [DecidableEq J]

/-- Every old word is continued once for each next letter. -/
def advance (p : W → S → ℚ) (τ : A → S → R → ℚ) (x : W × A) (r : R) : ℚ :=
  dot (p x.1) (fun i => τ x.2 i r)

theorem second_step (p : W → S → ℚ) (τ : A → S → R → ℚ) (r s : R) :
    second (advance p τ) r s =
    ∑ a, ∑ i, ∑ j, second p i j * (τ a i r * τ a j s) := by
  unfold second
  rw [Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun a _ => (second_pair p (fun i => τ a i r) (fun i => τ a i s)).symm

theorem first_step (h : W → H) (p : W → S → ℚ) (τ : A → S → R → ℚ)
    (add : H → A → J) (g : J) (r : R) :
    first (fun x : W × A => add (h x.1) x.2) (advance p τ) g r =
    ∑ a, ∑ u, if add u a = g then dot (first h p u) (fun i => τ a i r) else 0 := by
  unfold first byKey
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simpa [first, byKey, advance, mul_ite] using
    (first_pair h p (fun i => τ a i r) (fun u => if add u a = g then 1 else 0)).symm

end Step

#print axioms first_step
#print axioms second_step
#print axioms energy_eq
#print axioms exact_iff
#print axioms energy_scaled
#print axioms order_detected
end WordMoments
