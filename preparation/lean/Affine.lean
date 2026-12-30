import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Extending a finite vertex check to the entire product of simplices.
The vertex hypothesis is mathematical. These statements do not parse
the external JSON tables or verify the sampling model by themselves.
-/
namespace Preparation.Affine
open Finset
variable {F I J S C : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Fintype I] [Fintype J] [Fintype S]

def mean (w f : I → F) : F := ∑ i, w i * f i

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem constant (w : I → F) (hw : (∑ i, w i) = 1) (c : F) :
    mean w (fun _ => c) = c := by
  unfold mean
  rw [← sum_mul, hw, one_mul]

theorem mono (w f g : I → F) (hn : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    mean w f ≤ mean w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hn i)

theorem interval (w f : I → F) (hw : (∑ i, w i) = 1) (hn : ∀ i, 0 ≤ w i)
    (lo hi : F) (h : ∀ i, lo ≤ f i ∧ f i ≤ hi) :
    lo ≤ mean w f ∧ mean w f ≤ hi := by
  constructor
  · exact (constant w hw lo).symm.le.trans (mono _ _ _ hn fun i => (h i).1)
  · exact (mono w f (fun _ => hi) hn (fun i => (h i).2)).trans (constant w hw hi).le

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem add (w f g : I → F) :
    mean w (fun i => f i + g i) = mean w f + mean w g := by
  simp only [mean, mul_add, sum_add_distrib]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem product (p : I → F) (q : J → F)
    (hp : (∑ i, p i) = 1) (hq : (∑ j, q j) = 1)
    (c : F) (u : I → F) (v : J → F) :
    mean p (fun i => mean q (fun j => c + u i + v j)) =
      c + mean p u + mean q v := by
  have h (i : I) : mean q (fun j => c + u i + v j) = c + u i + mean q v := by
    rw [add q (fun _ => c + u i) v, constant q hq]
  simp only [h]
  rw [add p (fun i => c + u i) (fun _ => mean q v), constant p hp,
      add p (fun _ => c) u, constant p hp]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem path (w a b : I → F) (hw : (∑ i, w i) = 1)
    (fixed : (∃ x, ∀ i, a i = x) ∨ ∃ y, ∀ i, b i = y) :
    mean w a * mean w b = mean w (fun i => a i * b i) := by
  rcases fixed with ⟨x, h⟩ | ⟨y, h⟩
  · have ha : a = fun _ => x := funext h
    rw [ha, constant w hw]
    simp only [mean, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · have hb : b = fun _ => y := funext h
    rw [hb, constant w hw]
    simp only [mean, sum_mul, mul_assoc]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem compose (w : I → F) (a b : S → I → F) (hw : (∑ i, w i) = 1)
    (fixed : ∀ s, (∃ x, ∀ i, a s i = x) ∨ ∃ y, ∀ i, b s i = y) :
    (∑ s, mean w (a s) * mean w (b s)) =
      mean w (fun i => ∑ s, a s i * b s i) := by
  calc
    _ = ∑ s, mean w (fun i => a s i * b s i) :=
      sum_congr rfl fun s _ => path w _ _ hw (fixed s)
    _ = _ := by
      simp only [mean, mul_sum]
      exact sum_comm

/-- A common symbol witnessing each minimum also witnesses the mixed minimum. -/
theorem common (w : I → F) (hn : ∀ i, 0 ≤ w i)
    (b : C → I → F) (t : C) (h : ∀ c i, b t i ≤ b c i) :
    ∀ c, mean w (b t) ≤ mean w (b c) :=
  fun c => mono _ _ _ hn (h c)

/-- A terminal old part at each label s has one minimizing symbol t s.
Each incoming mass or its entire minimizing response is fixed, label by label. -/
theorem preparation (w : I → F) (a : S → I → F) (b : S → C → I → F)
    (hw : (∑ i, w i) = 1) (hn : ∀ i, 0 ≤ w i) (t : S → C)
    (h : ∀ s c i, b s (t s) i ≤ b s c i)
    (fixed : ∀ s, (∃ x, ∀ i, a s i = x) ∨ ∃ y, ∀ i, b s (t s) i = y) :
    (∀ s c, mean w (b s (t s)) ≤ mean w (b s c)) ∧
    (∑ s, mean w (a s) * mean w (b s (t s))) =
      mean w (fun i => ∑ s, a s i * b s (t s) i) :=
  ⟨fun s => common w hn _ _ (h s), compose w a (fun s => b s (t s)) hw fixed⟩

theorem uniform (p : I → F) (hp : (∑ i, p i) = 1)
    (four : (∑ _ : I, (1/4 : F)) = 1)
    (le : ∀ i, p i ≤ 1/4) : ∀ i, p i = 1/4 := by
  intro i
  by_contra hn
  have sm : (∑ j, p j) < ∑ _ : I, (1/4 : F) :=
    sum_lt_sum (fun j _ => le j) ⟨i, mem_univ _, lt_of_le_of_ne (le i) hn⟩
  rw [hp, four] at sm
  exact lt_irrefl _ sm

theorem noIncrease (p q : I → F) (hp : (∑ i, p i) = 1)
    (hq : (∑ i, q i) = 1) (qn : ∀ i, 0 ≤ q i)
    (four : (∑ _ : I, (1/4 : F)) = 1) :
    (∀ i, 8 + 4*p i + q i ≤ 10 ∧ 7/2 + 4*p i ≤ 5 ∧ 4 + 4*p i ≤ 5)
    ↔ ∀ i, p i = 1/4 := by
  constructor
  · intro h
    exact uniform p hp four (fun i => by linarith [(h i).2.2])
  intro h i
  have qi : q i ≤ 1 :=
    (single_le_sum (f := q) (fun j _ => qn j) (mem_univ i)).trans hq.le
  rw [h i]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- If every vertex entry is a valid probability then every entry is. -/
theorem valid (p : I → F) (q : J → F)
    (hp : (∑ i, p i) = 1) (hq : (∑ j, q j) = 1)
    (np : ∀ i, 0 ≤ p i) (nq : ∀ j, 0 ≤ q j)
    (c : F) (u : I → F) (v : J → F)
    (vertex : ∀ i j, 0 ≤ c + u i + v j ∧ c + u i + v j ≤ 1) :
    0 ≤ c + mean p u + mean q v ∧ c + mean p u + mean q v ≤ 1 := by
  rw [← product p q hp hq c u v]
  exact interval p _ hp np 0 1 fun i => interval q _ hq nq _ _ (vertex i)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem preserve (p : I → F) (q : J → F)
    (hp : (∑ i, p i) = 1) (hq : (∑ j, q j) = 1)
    (c d : F) (u : I → F) (v : J → F)
    (vertex : ∀ i j, c + u i + v j = d) : c + mean p u + mean q v = d := by
  rw [← product p q hp hq c u v]
  simp only [vertex, constant q hq, constant p hp]

omit [LinearOrder F] [IsStrictOrderedRing F] [Fintype I] [Fintype J] in
theorem additive (a : I → J → F) (s : I) (t : J)
    (h : ∀ i j, a i j + a s t = a i t + a s j) :
    ∀ i j, a i j = a s t + (a i t - a s t) + (a s j - a s t) := by
  intro i j
  calc
    _ = a i t + a s j - a s t := eq_sub_of_add_eq (h i j)
    _ = _ := by ring

/-- Marking five atoms. Either all four small atoms occur, or the large
atom occurs with at least three small ones. At zero, two also suffice. -/
theorem massCover (x n m : F) (lo : 0 ≤ x) (hi : x ≤ 1) (cover : 224 ≤ m)
    (count : n ≤ 2 ∨ 3 ≤ n) (four : n ≤ 3 ∨ n = 4)
    (shape : m = (56+x)*n ∨ m = (56+x)*n+(112-4*x)) :
    224+4*x ≤ m := by
  have pos : 0 ≤ 56+x := by linarith
  rcases shape with h | h
  · rcases four with h3 | h4
    · nlinarith [mul_le_mul_of_nonneg_left h3 pos]
    · rw [h, h4]
      linarith
  rcases count with h2 | h3
  · nlinarith [mul_le_mul_of_nonneg_left h2 pos]
  · nlinarith [mul_le_mul_of_nonneg_left h3 pos]

theorem atomic (m s x d e b : F) (cover : 224+4*x ≤ m)
    (early : m-160-s ≤ d) (late : b+s-60 ≤ e) :
    b+4+4*x ≤ d+e := by linarith

#print axioms Preparation.Affine.constant
#print axioms Preparation.Affine.mono
#print axioms Preparation.Affine.interval
#print axioms Preparation.Affine.add
#print axioms Preparation.Affine.product
#print axioms Preparation.Affine.path
#print axioms Preparation.Affine.compose
#print axioms Preparation.Affine.common
#print axioms Preparation.Affine.preparation
#print axioms Preparation.Affine.uniform
#print axioms Preparation.Affine.noIncrease
#print axioms Preparation.Affine.valid
#print axioms Preparation.Affine.preserve
#print axioms Preparation.Affine.additive
#print axioms Preparation.Affine.massCover
#print axioms Preparation.Affine.atomic

end Preparation.Affine
