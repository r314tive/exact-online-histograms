import CF6753.Model
import Mathlib.Data.Rat.BigOperators

/-! The lower bound only uses observable masses at each fixed prefix.
The hidden memory need not be finite for this argument. Any ordered field
of probabilities is allowed, including the reals. The construction of
these marginals from a measure space is outside this interface. -/
namespace CF6753
open Finset
namespace Envelope

variable {A Y R : Type} [Fintype A] [Nonempty A] [Fintype Y]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable (law : List A → Y → ℚ) (w : List A) (skip : Y → R) (read : A → Y → R)

/-- An arbitrary current-letter-independent skipped submeasure. -/
def exact : Prop :=
  (∀ a y, 0 ≤ read a y) ∧ ∀ a y, skip y + read a y = (law (w ++ [a]) y : R)

omit [Fintype Y] in
theorem dominated (h : exact law w skip read) (y : Y) :
    skip y ≤ (common law w y : R) := by
  obtain ⟨a,_,ha⟩ := mem_image.mp (min'_mem
    ((univ : Finset A).image fun a => law (w ++ [a]) y) (univ_nonempty.image _))
  have ha' : law (w ++ [a]) y = common law w y := ha
  rw [← ha',← h.2]
  exact le_add_of_nonneg_right (h.1 a y)

theorem lower (h : exact law w skip read) :
    (benchmark law w : R) ≤ 1 - ∑ y, skip y := by
  simp only [benchmark, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
  exact sub_le_sub_left (sum_le_sum fun y _ => dominated law w skip read h y) _

theorem tight (h : exact law w skip read) :
    1 - ∑ y, skip y = (benchmark law w : R) ↔ ∀ y, skip y = (common law w y : R) := by
  simp only [benchmark, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
  rw [sub_right_inj, sum_eq_sum_iff_of_le (fun y _ => dominated law w skip read h y)]
  simp

/-- This covers arbitrary hidden memory whenever the displayed marginals
exist and implement the chosen protocol. -/
theorem sum_nonneg (sk : List A → Y → R) (rd : List A → A → Y → R)
    (h : ∀ i < w.length, exact law (w.take i) (sk (w.take i)) (rd (w.take i))) :
    0 ≤ ∑ i ∈ range w.length, (1 - (∑ y, sk (w.take i) y) - (benchmark law (w.take i) : R)) :=
  Finset.sum_nonneg fun i hi => sub_nonneg.mpr (lower law _ _ _ (h i (mem_range.mp hi)))

end Envelope
end CF6753
