import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! Cancellation and counting after the support restrictions are established. -/
namespace Switching.Response
open Finset
variable {I F : Type*} [Fintype I] [DecidableEq I] [Field F]

/-- At the extra history, compare input j to input i. -/
theorem recover {q g : I → F} {i j : I} (ne : i ≠ j)
    (norm : ∑ h, q h = (1:F))
    (law : ∑ h ∈ univ.erase j, (g h - q h) =
      ∑ h ∈ (univ.erase j).erase i, g h) :
    g i = 1 - q j := by
  rw [sum_sub_distrib] at law
  have ig := sum_erase_add (univ.erase j) g (mem_erase.mpr ⟨ne, mem_univ i⟩)
  have iq := sum_erase_add univ q (mem_univ j)
  rw [← ig] at law
  have e := add_left_cancel (sub_eq_iff_eq_add.mp law)
  exact e.trans (eq_sub_iff_add_eq.mpr (iq.trans norm))

/-- One omitted coordinate is forced by normalization. -/
theorem determines {q r : I → F} (i : I)
    (norm : ∑ h, q h = ∑ h, r h)
    (same : ∀ j, j ≠ i → 1 - q j = 1 - r j) : q = r := by
  have eq : ∀ j, j ≠ i → q j = r j := by
    intro j h
    exact sub_right_inj.mp (same j h)
  funext j
  by_cases ne : j = i
  · subst j
    have e : ∑ k ∈ univ.erase i, q k = ∑ k ∈ univ.erase i, r k :=
      sum_congr rfl fun k hk => eq k (mem_erase.mp hk).1
    have v := sum_erase_add univ q (mem_univ i)
    have w := sum_erase_add univ r (mem_univ i)
    rw [e, norm] at v
    exact add_left_cancel (v.trans w.symm)
  exact eq j ne

/-- The responding row cannot stay constant under a nontrivial change. -/
theorem change {q r f g : I → F} (i : I) (diff : q ≠ r)
    (norm : ∑ h, q h = ∑ h, r h)
    (p : ∀ j, j ≠ i → f j = 1 - q j)
    (s : ∀ j, j ≠ i → g j = 1 - r j) : f ≠ g := by
  intro e
  apply diff
  apply determines i norm
  intro j hj
  rw [← p j hj, ← s j hj, e]

variable {B L : Type*} [Fintype B] [Fintype L]

/-- Count labels from any finite system of incompatible witnesses. -/
theorem count (w : B → L) (need : B → L → Prop)
    (used : ∀ b, need b (w b))
    (incompatible : ∀ a b k, a ≠ b → need a k → need b k → False) :
    Fintype.card B ≤ Fintype.card L := by
  apply Fintype.card_le_of_injective w
  intro a b eq
  by_contra f
  exact incompatible a b (w b) f (eq ▸ used a) (used b)

#print axioms recover
#print axioms determines
#print axioms change
#print axioms count
end Switching.Response
