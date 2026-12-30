import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
Convex lower examples. For each vertex, shrink every improvement on
deleting it to a third of its size. The resulting caps are disjoint.
-/
namespace Responses.Caps
variable {ι Ω F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {S : Finset ι} {i j : ι} {w score : ι → F} {a b : F}

theorem minorant (hi : i ∈ S) (total : ∑ k ∈ S, w k = 1)
    (weights : ∀ k ∈ S, 0 ≤ w k) (bottom : score i = a)
    (rest : ∀ k ∈ S, k ≠ i → b ≤ score k) :
    b - w i * (b-a) ≤ ∑ k ∈ S, w k * score k := by
  classical
  have est : (∑ k ∈ S, (w k * b - if i = k then w i*(b-a) else 0)) ≤
      ∑ k ∈ S, w k * score k := by
    apply Finset.sum_le_sum
    intro k hk
    by_cases h : i=k
    · subst k
      simp only [if_true,bottom,mul_sub]
      linarith
    · simp only [if_neg h,sub_zero]
      exact mul_le_mul_of_nonneg_left (rest k hk (Ne.symm h)) (weights k hk)
  simpa only [Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul, Finset.sum_ite_eq,
    if_pos hi] using est

theorem heavy {x t : F} (gap : a < b) (near : 3*(x-a) < b-a)
    (low : b-t*(b-a) ≤ x) : 2 < 3*t := by
  by_contra neg
  have h := mul_le_mul_of_nonneg_right (le_of_not_gt neg) (sub_nonneg.mpr gap.le)
  rw [mul_assoc] at h
  linarith

theorem disjoint (hi : i ∈ S) (hj : j ∈ S) (diff : i ≠ j)
    (total : ∑ k ∈ S, w k = 1) (weights : ∀ k ∈ S, 0 ≤ w k)
    (left : 2 < 3*w i) (right : 2 < 3*w j) : False := by
  classical
  have le : ({i,j} : Finset ι) ⊆ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact hi
    · exact (Finset.mem_singleton.mp hu).symm ▸ hj
  have q := Finset.sum_le_sum_of_subset_of_nonneg le (f:=w)
    (fun k hk _ => weights k hk)
  rw [Finset.sum_insert (by simpa using diff),Finset.sum_singleton,total] at q
  linarith

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem count (T : Finset Ω) (cap : ι → Ω → Prop) (meet : ∀ k ∈ S, ∃ t ∈ T, cap k t)
    (apart : ∀ k ∈ S, ∀ l ∈ S, ∀ t, cap k t → cap l t → k=l) :
    S.card ≤ T.card := by
  classical
  choose f hf cf using meet
  let g : {i // i ∈ S} → {t // t ∈ T} := fun i => ⟨f i.1 i.2, hf i.1 i.2⟩
  have inj : Function.Injective g := by
    intro i j h
    have hh : f i.1 i.2 = f j.1 j.2 := congrArg Subtype.val h
    exact Subtype.ext (apart _ i.2 _ j.2 _ (hh ▸ cf i.1 i.2) (cf j.1 j.2))
  simpa using Fintype.card_le_of_injective g inj

#print axioms minorant
#print axioms heavy
#print axioms disjoint
#print axioms count
end Responses.Caps
