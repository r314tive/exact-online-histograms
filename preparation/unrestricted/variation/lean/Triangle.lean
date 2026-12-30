import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
Rooted orientations with prescribed lower bounds.
All statements hold in a linearly ordered field, including equality cases.
-/
namespace Responses.Triangle
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Demands at three vertices. The three stored amounts go to the
smaller endpoint of each edge in order 12, 13, 23. -/
def split (a b c d e f x y z : F) : Prop :=
  (0 ≤ x ∧ x ≤ a) ∧ (0 ≤ y ∧ y ≤ b) ∧ (0 ≤ z ∧ z ≤ c) ∧
  x + y = d ∧ a - x + z = e ∧ b - y + (c - z) = f

def feasible (a b c d e f : F) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
  (0 ≤ d ∧ d ≤ a+b) ∧ (0 ≤ e ∧ e ≤ a+c) ∧ (0 ≤ f ∧ f ≤ b+c) ∧
  a + b + c = d + e + f

variable {a b c d e f x y z : F}

theorem necessary (h : split a b c d e f x y z) : feasible a b c d e f := by
  rcases h with ⟨⟨_,_⟩, ⟨_,_⟩, ⟨_,_⟩, _, _, _⟩
  unfold feasible
  repeat' constructor
  all_goals linarith

theorem interval (h : feasible a b c d e f) :
    max 0 (max (d-b) (a-e)) ≤ min a (min d (a+c-e)) := by
  rcases h with ⟨_,_,_,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,_⟩
  apply max_le <;> try apply max_le
  all_goals apply le_min
  all_goals first | linarith | apply le_min <;> linarith

theorem canonical (h : feasible a b c d e f) :
    let t := max 0 (max (d-b) (a-e))
    split a b c d e f t (d-t) (e-a+t) := by
  let t := max 0 (max (d-b) (a-e))
  have hl : 0 ≤ t ∧ d-b ≤ t ∧ a-e ≤ t :=
    ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hr : t ≤ min a (min d (a+c-e)) := interval h
  have ha := (le_min_iff.mp hr).1
  obtain ⟨hd,hc⟩ := le_min_iff.mp (le_min_iff.mp hr).2
  obtain ⟨h0,hb,he⟩ := hl
  obtain ⟨_,_,_,_,_,_,ht⟩ := h
  change split a b c d e f t (d-t) (e-a+t)
  unfold split
  repeat' constructor
  all_goals linarith

theorem criterion : (∃ x y z, split a b c d e f x y z) ↔ feasible a b c d e f := by
  constructor
  · rintro ⟨x,y,z,h⟩
    exact necessary h
  · intro h
    exact ⟨_,_,_,canonical h⟩

/-- The circulation interval parametrizes all cuts of the three supplies. -/
theorem parameter (h : a+b+c = d+e+f) :
    split a b c d e f x y z ↔
      max 0 (max (d-b) (a-e)) ≤ x ∧ x ≤ min a (min d (a+c-e)) ∧ y=d-x ∧ z=e-a+x := by
  simp only [split,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,_,_,_⟩
    repeat' constructor
    all_goals linarith
  · rintro ⟨⟨_,_,_⟩,⟨_,_,_⟩,_,_⟩
    repeat' constructor
    all_goals linarith

theorem midpoint (h : feasible a b c d e f) :
    let t := (max 0 (max (d-b) (a-e)) + min a (min d (a+c-e))) / 2
    split a b c d e f t (d-t) (e-a+t) := by
  have hh := interval h
  obtain ⟨_,_,_,_,_,_,hs⟩ := h
  rw [parameter hs]
  exact ⟨by linarith, by linarith, rfl, rfl⟩

/-- Incoming demand at a non-root vertex is twice its profile coordinate. -/
theorem residual {i j k r s t u p : F} (deg : i+j+k = 1+2*p) :
    1-k-r-t ≤ (i-r-s)+(j-t-u) ↔ s+u ≤ 2*p := by
  constructor <;> intro <;> linarith

/-- A directed upper bound also covers the two remaining row entries. -/
theorem root {x r t w v : F} (row : r+t+w = v) :
    x ≤ 1-v+w ↔ 0 ≤ 1-x-r-t := by
  constructor <;> intro <;> linarith

#print axioms parameter
#print axioms midpoint
#print axioms residual
#print axioms root
#print axioms necessary
#print axioms interval
#print axioms canonical
#print axioms criterion

end Responses.Triangle
