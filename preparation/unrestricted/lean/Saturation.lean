import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith

/-!
Coordinate minima at a fixed transition table.  A minimum means an
attained lower bound.  We do not assume a finite parameter set.
-/
namespace Terminal.Saturation
open Finset
variable {F I J C Θ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def minimum (u : C → F) (a : F) : Prop :=
  (∀ c, a ≤ u c) ∧ ∃ c, u c = a

omit [Field F] [IsStrictOrderedRing F] in
theorem unique {u v : C → F} {a b : F} (x : minimum u a) (y : minimum v b)
    (same : ∀ c, u c = v c) : a = b := by
  obtain ⟨i, hi⟩ := x.2
  obtain ⟨j, hj⟩ := y.2
  exact le_antisymm ((x.1 j).trans_eq ((same j).trans hj))
    ((y.1 i).trans_eq ((same i).symm.trans hi))

variable [Fintype I] [Fintype J]

/-- At a positive coefficient, a tight sum of lower bounds forces equality. -/
theorem tight (x y w : I → F) (hw : ∀ i, 0 ≤ w i) (lo : ∀ i, x i ≤ y i)
    (sat : (∑ i, w i * y i) ≤ ∑ i, w i * x i)
    (j : I) (pos : 0 < w j) : y j = x j := by
  by_contra hn
  have h : (∑ i, w i * x i) < ∑ i, w i * y i := by
    refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (lo i) (hw i)) ?_
    exact ⟨j, mem_univ j, mul_lt_mul_of_pos_left (lt_of_le_of_ne (lo j) (Ne.symm hn)) pos⟩
  exact not_le_of_gt h sat

/-- Aggregate skip optimality identifies individual skip masses on all used labels. -/
theorem recover (A : I → C → F) (w S : I → F) (hw : ∀ i, 0 ≤ w i)
    (lo : ∀ i c, S i ≤ A i c)
    (full : minimum (fun c => ∑ i, w i * A i c) (∑ i, w i * S i))
    (j : I) (pos : 0 < w j) : minimum (A j) (S j) := by
  obtain ⟨t, h⟩ := full.2
  exact ⟨lo j, t, tight S (fun i => A i t) w hw (fun i => lo i t) h.le j pos⟩

/-- A positive gap at one label and old part cannot be hidden by other improvements. -/
theorem positiveGap (A : I → C → F) (w P : I → F) (hw : ∀ i, 0 ≤ w i)
    (lo : ∀ i c, P i ≤ A i c)
    (opt : ∀ Q : I → F, (∀ i c, Q i ≤ A i c) →
       (∑ i, w i * Q i) ≤ ∑ i, w i * P i)
    (m : I → F) (att : ∀ i, minimum (A i) (m i))
    (j : I) (pos : 0 < w j) : minimum (A j) (P j) := by
  have bound : ∀ i, P i ≤ m i := by
    intro i
    obtain ⟨c, h⟩ := (att i).2
    exact (lo i c).trans_eq h
  have h := tight P m w hw bound (opt m (fun i => (att i).1)) j pos
  exact h ▸ att j

/-- When averaging an optimal family cannot give a gain, its chosen
positive coefficients all use the same minimizing input. -/
theorem shared (A : J → C → F) (w P : J → F)
    (hw : ∀ i, 0 ≤ w i) (lo : ∀ i c, P i ≤ A i c)
    {m : F} (mix : minimum (fun c => ∑ i, w i * A i c) m)
    (bound : m ≤ ∑ i, w i * P i) :
    ∃ c, ∀ i, 0 < w i → A i c = P i := by
  obtain ⟨c, hc⟩ := mix.2
  exact ⟨c, tight P (fun i => A i c) w hw (fun i => lo i c) (hc.le.trans bound)⟩

/-- It suffices to test sums of length equal to the alphabet size.
This version applies even when the parameter type is infinite. -/
theorem simultaneous [Fintype C] (A : Θ → C → F) (P : Θ → F)
    (lo : ∀ i c, P i ≤ A i c)
    (sums : ∀ t : C → Θ, ∃ y, minimum (fun j => ∑ c, A (t c) j) y ∧
       y ≤ ∑ c, P (t c)) :
    ∃ c, ∀ i, A i c = P i := by
  classical
  by_contra hn
  have wrong : ∀ c, ∃ i, A i c ≠ P i := by
    intro c
    exact not_forall.mp (fun h => hn ⟨c,h⟩)
  let t (c : C) := Classical.choose (wrong c)
  obtain ⟨m, hm, le⟩ := sums t
  have h : minimum (fun j => ∑ c, (1 : F) * A (t c) j) m := by simpa using hm
  obtain ⟨c, all⟩ := shared (fun i => A (t i)) (fun _ => 1) (fun i => P (t i))
    (fun _ => zero_le_one) (fun i => lo (t i)) h (by simpa using le)
  exact (Classical.choose_spec (wrong c)) (all c zero_lt_one)

/-- The high and low bounds come from one incident and one opposite degree. -/
theorem swing {high low p q : F}
    (hi : 2*p - 1 ≤ high) (lo : low ≤ 2-2*q)
    (separated : 15/8 < p+q) : 3/4 < high-low := by linarith

theorem residual {high low r occupied otherHigh otherLow : F}
    (pos : 0 < r) (cap : occupied ≤ 3*r/4)
    (atHigh : r*high = occupied + otherHigh) (atLow : otherLow ≤ r*low)
    (gap : 3/4 < high-low) : otherLow < otherHigh := by
  linarith [mul_lt_mul_of_pos_left gap pos]

theorem grows (a b : I → F) (inc : (∑ i, b i) < ∑ i, a i) :
    ∃ i, b i < a i := by
  by_contra h
  exact not_le_of_gt inc (sum_le_sum fun i _ => le_of_not_gt (fun e => h ⟨i,e⟩))

#print axioms unique
#print axioms tight
#print axioms recover
#print axioms positiveGap
#print axioms shared
#print axioms simultaneous
#print axioms swing
#print axioms residual
#print axioms grows
end Terminal.Saturation
