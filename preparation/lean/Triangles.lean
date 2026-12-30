import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Sharp description of budgets after identifying the six off-diagonal pairs
with two orientations indexed by the omitted symbol. Generalization:
the same geometry holds for xᵢ + yⱼ ≥ 1 on every unequal pair of indices.
The application to sampling uses three indices only.
-/
namespace Preparation
open Finset
variable {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def Cover (x y : I → F) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧ ∀ i j, i ≠ j → 1 ≤ x i + y j

/-- At every intersection choose a nonnegative split of one unit. -/
theorem split_iff (x y : I → F) :
    Cover x y ↔
      (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧
        ∃ w : I → I → F, ∀ i j, i ≠ j →
          0 ≤ w i j ∧ w i j ≤ 1 ∧ w i j ≤ x i ∧ 1 - w i j ≤ y j := by
  constructor
  · rintro ⟨hx,hy,h⟩
    refine ⟨hx,hy,fun i _ => min 1 (x i),?_⟩
    intro i j ij
    have d := h i j ij
    refine ⟨le_min zero_le_one (hx i), min_le_left _ _, min_le_right _ _, ?_⟩
    rw [sub_le_comm]
    exact le_min (by linarith only [hy j]) (by linarith only [d])
  · rintro ⟨hx,hy,w,h⟩
    refine ⟨hx,hy,?_⟩
    intro i j ij
    obtain ⟨_,_,p,q⟩ := h i j ij
    linarith only [p,q]

def Front (x y : I → F) : Prop :=
  Cover x y ∧ ∀ u v, Cover u v → u ≤ x → v ≤ y → u = x ∧ v = y

variable [DecidableEq I]

def face (i : I) (a b : F) (t : I) : F := if t=i then a else 1-b

theorem faceCover (i : I) {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    Cover (face i a b) (face i b a) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    unfold face
    split <;> linarith only [ha,hb,hs]
  · intro j
    unfold face
    split <;> linarith only [ha,hb,hs]
  · intro j k jk
    unfold face
    split_ifs with h1 h2
    · exact (jk (h1.trans h2.symm)).elim
    all_goals linarith only [hs]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Every face point has a tight incident constraint at every coordinate. -/
theorem incident [Nontrivial I] (i : I) (a b : F) (j : I) :
    ∃ k, j ≠ k ∧ face i a b j + face i b a k = 1 := by
  by_cases h : j=i
  · obtain ⟨k,hk⟩ := exists_ne j
    subst j
    refine ⟨k,Ne.symm hk,?_⟩
    simp only [face,if_pos rfl,if_neg hk, if_true]
    ring
  · refine ⟨i,h,?_⟩
    simp only [face,if_pos rfl,if_neg h, if_true]
    ring

theorem faceFront [Nontrivial I] (i : I) {a b : F}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    Front (face i a b) (face i b a) := by
  refine ⟨faceCover i ha hb hs,?_⟩
  intro u v h hu hv
  constructor
  · funext j
    obtain ⟨k,jk,hk⟩ := incident i a b j
    exact le_antisymm (hu j) (by linarith only [hk,hv k,h.2.2 j k jk])
  · funext j
    obtain ⟨k,jk,hk⟩ := incident i b a j
    exact le_antisymm (hv j) (by linarith only [hk,hu k,h.2.2 k j (Ne.symm jk)])

variable [Fintype I]

/-- Minimize one side, then protect the coordinate directly opposite.
Only one index and two scalars are required, even for many symbols. -/
theorem dominate [Nonempty I] {x y : I → F} (h : Cover x y) :
    ∃ (i : I) (a b : F), 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧
      face i a b ≤ x ∧ face i b a ≤ y := by
  obtain ⟨hx,hy,hc⟩ := h
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ x Finset.univ_nonempty
  let a := min 1 (x i)
  let b := min (1-a) (y i)
  have a0 : 0 ≤ a := le_min zero_le_one (hx i)
  have a1 : a ≤ 1 := min_le_left _ _
  have b0 : 0 ≤ b := le_min (sub_nonneg.mpr a1) (hy i)
  have b1 : b ≤ 1-a := min_le_left _ _
  refine ⟨i,a,b,a0,b0,by linarith only [b1],?_,?_⟩
  · intro t
    have tx : a ≤ x t := (min_le_right (1:F) (x i)).trans (hi t (mem_univ t))
    unfold face
    split
    · exact tx
    · next ne =>
      rw [sub_le_comm]
      exact le_min (by linarith only [tx]) (by linarith only [hc t i ne])
  · intro t
    unfold face
    split
    · next eq =>
      subst t
      exact min_le_right _ _
    · next ne =>
      rw [sub_le_comm]
      exact le_min (by linarith only [hy t]) (by linarith only [hc i t (Ne.symm ne)])

theorem frontier [Nontrivial I] (x y : I → F) :
    Front x y ↔ ∃ (i : I) (a b : F), 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧
      x = face i a b ∧ y = face i b a := by
  constructor
  · intro h
    obtain ⟨i,a,b,ha,hb,hs,hx,hy⟩ := dominate h.1
    obtain ⟨p,q⟩ := h.2 _ _ (faceCover i ha hb hs) hx hy
    exact ⟨i,a,b,ha,hb,hs,p.symm,q.symm⟩
  · rintro ⟨i,a,b,ha,hb,hs,rfl,rfl⟩
    exact faceFront i ha hb hs

/-- Marginal cost of a loss vector in the two orientations. -/
def price (w v x y : I → F) := ∑ t, (w t * x t + v t * y t)

omit [DecidableEq I] in
theorem price_mono {w v x y u z : I → F}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (h : u ≤ x) (g : z ≤ y) :
    price w v u z ≤ price w v x y := by
  refine Finset.sum_le_sum ?_
  intro i _
  exact add_le_add (mul_le_mul_of_nonneg_left (h i) (hw i))
    (mul_le_mul_of_nonneg_left (g i) (hv i))

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem price_face (w v : I → F) (i : I) (a b : F) :
    price w v (face i a b) (face i b a) =
      a * (∑ t, w t) + b * (∑ t, v t) +
      (1-a-b) * (∑ t, if t=i then 0 else w t + v t) := by
  unfold price
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t=i
  · simp [face,h]
    ring
  · simp [face,h]
    ring

/-- Proving a price bound on the two matchings and each opposite-pair
omission suffices for arbitrary feasible real weights. -/
theorem weighted [Nonempty I] {w v x y : I → F} {m : F}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hx : m ≤ ∑ t, w t) (hy : m ≤ ∑ t, v t)
    (hz : ∀ i, m ≤ ∑ t, if t=i then 0 else w t + v t)
    (fit : Cover x y) : m ≤ price w v x y := by
  obtain ⟨i,a,b,ha,hb,hs,h1,h2⟩ := dominate fit
  have hc : 0 ≤ 1 - a - b := by linarith only [hs]
  calc
    m = a*m + b*m + (1-a-b)*m := by ring
    _ ≤ price w v (face i a b) (face i b a) := by
      rw [price_face]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)) (mul_le_mul_of_nonneg_left (hz i) hc)
    _ ≤ price w v x y := price_mono hw hv h1 h2

/-- The converse uses the actual vertex budgets as feasible tests. -/
theorem weighted_iff [Nonempty I] (w v : I → F) (m : F)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    (∀ x y, Cover x y → m ≤ price w v x y) ↔
      m ≤ (∑ t, w t) ∧ m ≤ (∑ t, v t) ∧
        ∀ i, m ≤ ∑ t, if t=i then 0 else w t + v t := by
  constructor
  · intro test
    obtain ⟨i⟩ := ‹Nonempty I›
    have eval (i : I) (a b : F) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1) :=
      (test _ _ (faceCover i ha hb hs)).trans_eq (price_face w v i a b)
    refine ⟨?_,?_,?_⟩
    · simpa using eval i 1 0 zero_le_one le_rfl (by simp)
    · simpa using eval i 0 1 le_rfl zero_le_one (by simp)
    · intro j
      simpa using eval j 0 0 le_rfl le_rfl (by simp)
  · rintro ⟨hx,hy,hz⟩ x y fit
    exact weighted hw hv hx hy hz fit

#print axioms price_mono
#print axioms price_face
#print axioms weighted
#print axioms weighted_iff

#print axioms split_iff
#print axioms faceCover
#print axioms incident
#print axioms faceFront
#print axioms dominate
#print axioms frontier
end Preparation
