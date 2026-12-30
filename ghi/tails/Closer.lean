import Reflected

/-!
Comparison of count vectors differing in just two entries. At a tie either
orientation represents the same pair. The other coordinates retain their labels.
-/
namespace Draws.Path
open Finset
variable {A : Type} [DecidableEq A] {i j : A} {x y : Counts A}

structure Closer (i j : A) (x y : Counts A) : Prop where
  diff : i ≠ j
  same : ∀ a, a ≠ i → a ≠ j → x a = y a
  total : x i + x j = y i + y j
  left : x j ≤ x i
  right : y j ≤ y i
  large : y i ≤ x i

omit [DecidableEq A] in
theorem Closer.small (h : Closer i j x y) : x j ≤ y j := by
  have := h.total
  have := h.large
  omega

omit [DecidableEq A] in
theorem Closer.gap (h : Closer i j x y) : y i-y j ≤ x i-x j := by
  have := h.large
  have := h.small
  omega

def inLetter (i j : A) (x : Counts A) := if x i = x j then i else j

theorem Closer.elsewhere (h : Closer i j x y) {a : A} (hi : a ≠ i) (hj : a ≠ j) :
    Closer i j (bump x a) (bump y a) := by
  refine ⟨h.diff,fun b hb hc => by simp only [bump,h.same b hb hc],?_,?_,?_,?_⟩ <;>
    simp [bump,hi.symm,hj.symm,h.total,h.left,h.right,h.large]

theorem Closer.outer (h : Closer i j x y) : Closer i j (bump x i) (bump y i) := by
  obtain ⟨hne,eq,ht,hl,hr,hu⟩ := h
  refine ⟨hne,fun b hb hc => by simp only [bump,eq b hb hc],?_,?_,?_,?_⟩ <;>
    simp [bump,hne,hne.symm] <;> omega

theorem Closer.inner (h : Closer i j x y) :
    Closer i j (bump x (inLetter i j x)) (bump y (inLetter i j y)) := by
  obtain ⟨hne,eq,ht,hl,hr,hu⟩ := h
  unfold inLetter
  split_ifs <;> refine ⟨hne,fun b hb hc => by simp [bump,eq b hb hc,hb,hc],?_,?_,?_,?_⟩ <;>
    simp [bump,hne,hne.symm] <;> omega

theorem Closer.cross (h : Closer i j x y) :
    Closer i j (bump x i) (bump y (inLetter i j y)) := by
  obtain ⟨hne,eq,ht,hl,hr,hu⟩ := h
  unfold inLetter
  split <;> refine ⟨hne,fun b hb hc => by simp [bump,eq b hb hc,hb,hc],?_,?_,?_,?_⟩ <;>
    simp [bump,hne,hne.symm] <;> omega

omit [DecidableEq A] in
theorem Closer.product (h : Closer i j x y) : x i * x j ≤ y i * y j := by
  have hh : x i + x j = y i + y j := h.total
  have he : x i * x j + (x i - y i)*(y i - x j) = y i * y j := by
    have hu := h.large
    have hv := h.small.trans h.right
    zify [hu,hv] at hh ⊢
    linarith [congrArg (fun z : ℤ => (y i : ℤ)*z) hh]
  omega

variable [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem Closer.rest (h : Closer i j x y) (a : A) :
    (∏ b ∈ ((univ.erase a).erase i).erase j, x b) =
    (∏ b ∈ ((univ.erase a).erase i).erase j, y b) := by
  refine prod_congr rfl ?_
  intro b hb
  simp only [mem_erase] at hb
  exact h.same b hb.2.1 hb.1

theorem Closer.gain_le (h : Closer i j x y) : gain x ≤ gain y := by
  obtain ⟨a,ha⟩ := hit y
  have hn := h.diff
  rw [← ha]
  by_cases hj : a = j
  · subst a
    refine le_trans (Draws.gain_le x i) ?_
    unfold missing
    rw [isolate _ _ _ hn,isolate (univ.erase j) i j hn,h.rest]
    have hx : ((univ.erase j).erase i).erase j = (univ.erase i).erase j := by
      ext k
      simp only [mem_erase]
      tauto
    rw [hx]
    simp only [erase_idem,mem_erase,mem_univ,true_and,and_true,hn,hn.symm,
      ne_eq,not_true_eq_false,not_false_eq_true,if_false,if_true,mul_one,one_mul]
    exact Nat.mul_le_mul_right _ (h.small.trans h.right)
  refine le_trans (Draws.gain_le x a) ?_
  unfold missing
  rw [isolate _ _ _ hn,isolate (univ.erase a) i j hn,h.rest]
  apply Nat.mul_le_mul_right
  by_cases hi : a = i
  · subst a
    simpa [hn.symm] using h.small
  simpa [Ne.symm hi,Ne.symm hj] using h.product

end Draws.Path
