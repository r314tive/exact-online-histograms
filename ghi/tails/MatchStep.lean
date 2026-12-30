import FoldPair

/-!
Comparison of the three contributions. The middle term sends an outward
move on the more biased side to an inward move on the more balanced side.
-/
namespace Draws.Path
open Finset
variable {A : Type} [DecidableEq A] {i j : A} {x y : Counts A} {p q : A → ℚ}

structure Squeeze (i j : A) (p q : A → ℚ) : Prop where
  diff : i ≠ j
  same : ∀ a, a ≠ i → a ≠ j → p a = q a
  total : p i + p j = q i + q j
  near : q j ≤ q i
  drop : q i < p i
  hp : ∀ a, 0 ≤ p a
  hq : ∀ a, 0 ≤ q a
  positive : 0 < q i

omit [DecidableEq A] in
theorem Squeeze.pos (h : Squeeze i j p q) : 0 < p i := h.positive.trans h.drop

variable [Fintype A]

def branch (i j : A) (p : A → ℚ) (x : Counts A) (f : Pay A ℚ) :=
  (∑ a ∈ others i j, p a * f (bump x a)) +
    (out (p i) (p j) (x i - x j) * f (bump x i) +
    (p i+p j-out (p i) (p j) (x i-x j)) * f (bump x (inLetter i j x)))

def floorOpen (i j : A) (p : A → ℚ) :=
  ∀ a ∈ others i j, 0 < p a

def improve (i j : A) (x y : Counts A) (f g : Pay A ℚ) : Prop :=
  (∃ a ∈ others i j, f (bump x a) < g (bump y a)) ∨
    f (bump x i) < g (bump y i) ∨
    (x j < x i ∧ f (bump x i) < g (bump y (inLetter i j y)))

theorem posThree {s u v a b c d : ℚ} (hv : 0 < v) (hvu : v ≤ u) (hus : u ≤ s)
    (hac : a ≤ c) (hbd : b ≤ d) (had : a ≤ d) :
    u*a+(s-u)*b ≤ v*c+(s-v)*d ∧
    (a < c ∨ (v < u ∧ a < d) → u*a+(s-u)*b < v*c+(s-v)*d) := by
  have he : v*c+(s-v)*d - (u*a+(s-u)*b) =
      v*(c-a) + (u-v)*(d-a) + (s-u)*(d-b) := by ring
  have h₁ := mul_nonneg hv.le (sub_nonneg.mpr hac)
  have h₂ := mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr had)
  have h₃ := mul_nonneg (sub_nonneg.mpr hus) (sub_nonneg.mpr hbd)
  refine ⟨sub_nonneg.mp (he.symm ▸ add_nonneg (add_nonneg h₁ h₂) h₃),?_⟩
  rintro (ha|⟨h,h'⟩)
  · linarith [mul_pos hv (sub_pos.mpr ha)]
  · linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h')]

theorem match_step (m : Squeeze i j p q) (h : Closer i j x y)
    {f g : Pay A ℚ} (h₀ : ∀ a ∈ others i j, f (bump x a) ≤ g (bump y a))
    (h₁ : f (bump x i) ≤ g (bump y i))
    (h₂ : f (bump x (inLetter i j x)) ≤ g (bump y (inLetter i j y)))
    (h₃ : f (bump x i) ≤ g (bump y (inLetter i j y))) :
    branch i j p x f ≤ branch i j q y g ∧
    (floorOpen i j p → improve i j x y f g → branch i j p x f < branch i j q y g) := by
  have hh (a : A) (ha : a ∈ others i j) : p a = q a :=
    m.same a (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1
  have he (a : A) (ha : a ∈ others i j) : p a * f (bump x a) ≤ q a * g (bump y a) := by
    rw [← hh a ha]
    exact mul_le_mul_of_nonneg_left (h₀ a ha) (m.hp a)
  have hv := out_pos m.positive (m.hq j) (y i-y j)
  have hvu := out_mono m.pos (m.hp j) m.positive m.total m.drop.le m.near h.gap
  have hus := out_le m.pos (m.hp j) (x i-x j)
  have hw := posThree hv hvu hus h₁ h₂ h₃
  unfold branch
  rw [← m.total]
  refine ⟨add_le_add (sum_le_sum he) hw.1,?_⟩
  rintro ho (⟨a,ha,ha'⟩|h'|⟨hk,h'⟩)
  · refine add_lt_add_of_lt_of_le (sum_lt_sum he ⟨a,ha,?_⟩) hw.1
    rw [← hh a ha]
    exact mul_lt_mul_of_pos_left ha' (ho _ ha)
  · exact add_lt_add_of_le_of_lt (sum_le_sum he) (hw.2 (.inl h'))
  · have hs := out_strict m.pos (m.hp j) m.positive m.total m.drop m.near h.gap
      (Nat.sub_pos_of_lt hk).ne'
    exact add_lt_add_of_le_of_lt (sum_le_sum he) (hw.2 (.inr ⟨hs,h'⟩))

end Draws.Path
