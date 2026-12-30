import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
Eliminating the three common shifts on the opposite pairs of K4.
The witness has only affine operations, min and max.
-/
namespace Responses.Box
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {a b c A B C : F}

theorem endpoints (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (hl : a+b+c ≤ 0) (hu : 0 ≤ A+B+C) :
    max a (-B-C) ≤ min A (-b-c) := by
  apply max_le <;> apply le_min <;> linarith

theorem select (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (hl : a+b+c ≤ 0) (hu : 0 ≤ A+B+C) :
    let x := max a (-B-C)
    let y := max b (-x-C)
    let z := -x-y
    (a ≤ x ∧ x ≤ A) ∧ (b ≤ y ∧ y ≤ B) ∧ (c ≤ z ∧ z ≤ C) ∧ x+y+z=0 := by
  let x := max a (-B-C)
  let y := max b (-x-C)
  have hlo : a ≤ x ∧ -B-C ≤ x := ⟨le_max_left _ _, le_max_right _ _⟩
  have hhi : x ≤ A ∧ x ≤ -b-c := le_min_iff.mp (endpoints ha hb hc hl hu)
  obtain ⟨hx0,hx1⟩ := hlo
  obtain ⟨hx2,hx3⟩ := hhi
  have hy0 : b ≤ y := le_max_left _ _
  have hy1 : -x-C ≤ y := le_max_right _ _
  have hy2 : y ≤ B := max_le hb (by linarith)
  have hy3 : y ≤ -x-c := max_le (by linarith) (by linarith)
  change (a ≤ x ∧ x ≤ A) ∧ (b ≤ y ∧ y ≤ B) ∧ (c ≤ -x-y ∧ -x-y ≤ C) ∧ x+y+(-x-y)=0
  repeat' constructor
  all_goals linarith

theorem criterion :
    (∃ x y z, (a ≤ x ∧ x ≤ A) ∧ (b ≤ y ∧ y ≤ B) ∧ (c ≤ z ∧ z ≤ C) ∧ x+y+z=0) ↔
    a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ a+b+c ≤ 0 ∧ 0 ≤ A+B+C := by
  constructor
  · rintro ⟨x,y,z,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,_⟩
    repeat' constructor
    all_goals linarith
  · rintro ⟨ha,hb,hc,hl,hu⟩
    exact ⟨_,_,_,select ha hb hc hl hu⟩

/-- The box uses units X = 4 x and H = 4 − U. -/
theorem opposite (L H R K p : F) :
    max (L-4*p) (R-4*(1-p)) ≤ min (4-H-4*p) (4-K-4*(1-p)) ↔
    L+H ≤ 4 ∧ R+K ≤ 4 ∧ L+K ≤ 8*p ∧ R+H ≤ 8*(1-p) := by
  rw [max_le_iff, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨⟨_,_⟩,⟨_,_⟩⟩
    repeat' constructor
    all_goals linarith
  · rintro ⟨_,_,_,_⟩
    repeat' constructor
    all_goals linarith

theorem maxPair (x y z : F) :
    max x y + z ≤ 0 ↔ (x+z ≤ 0 ∧ y+z ≤ 0) := by
  constructor
  · intro h
    have := le_max_left x y
    have := le_max_right x y
    constructor <;> linarith
  · rintro ⟨hx,hy⟩
    have h : max x y ≤ -z := max_le (by linarith) (by linarith)
    linarith

theorem corners :
    max a A + max b B + max c C ≤ 0 ↔
      (a+b+c ≤ 0 ∧ a+b+C ≤ 0) ∧ (a+B+c ≤ 0 ∧ a+B+C ≤ 0) ∧
      (A+b+c ≤ 0 ∧ A+b+C ≤ 0) ∧ (A+B+c ≤ 0 ∧ A+B+C ≤ 0) := by
  constructor
  · intro h
    have h1 := le_max_left a A
    have h2 := le_max_right a A
    have h3 := le_max_left b B
    have h4 := le_max_right b B
    have h5 := le_max_left c C
    have h6 := le_max_right c C
    repeat' constructor
    all_goals linarith
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩,⟨h7,h8⟩⟩
    rcases le_total a A with h | h <;> simp only [max_eq_left, max_eq_right, h] <;>
      rcases le_total b B with k | k <;> simp only [max_eq_left, max_eq_right, k] <;>
      rcases le_total c C with r | r <;> simp only [max_eq_left, max_eq_right, r]
    all_goals assumption

/-- Edge order 12,13,14,34,24,23. -/
theorem degrees (p q r s : F) (unit : p+q+r+s=1) :
    (a+b+c=1+2*p ∧ a+C+B=1+2*q ∧ b+C+A=1+2*r ∧ c+B+A=1+2*s) ↔
    (a-p-q=A-r-s ∧ b-p-r=B-q-s ∧ c-p-s=C-q-r ∧
     (a-p-q)+(b-p-r)+(c-p-s)=0) := by
  constructor <;> rintro ⟨_,_,_,_⟩ <;> repeat' constructor
  all_goals linarith

theorem star (p q r s : F) (unit : p+q+r+s=1) :
    (p+q)+(p+r)+(p+s)=1+2*p := by linarith

theorem triangle (p q r s : F) (unit : p+q+r+s=1) :
    (q+r)+(q+s)+(r+s)=2-2*p := by linarith

theorem upperCorners :
    0 ≤ min a A + min b B + min c C ↔
      (0 ≤ a+b+c ∧ 0 ≤ a+b+C) ∧ (0 ≤ a+B+c ∧ 0 ≤ a+B+C) ∧
      (0 ≤ A+b+c ∧ 0 ≤ A+b+C) ∧ (0 ≤ A+B+c ∧ 0 ≤ A+B+C) := by
  constructor
  · intro h
    have h1 := min_le_left a A
    have h2 := min_le_right a A
    have h3 := min_le_left b B
    have h4 := min_le_right b B
    have h5 := min_le_left c C
    have h6 := min_le_right c C
    repeat' constructor
    all_goals linarith
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩,⟨h7,h8⟩⟩
    rcases le_total a A with h | h <;> simp only [min_eq_left, min_eq_right, h] <;>
      rcases le_total b B with k | k <;> simp only [min_eq_left, min_eq_right, k] <;>
      rcases le_total c C with r | r <;> simp only [min_eq_left, min_eq_right, r]
    all_goals assumption

#print axioms degrees
#print axioms star
#print axioms triangle
#print axioms upperCorners
#print axioms endpoints
#print axioms select
#print axioms criterion
#print axioms opposite
#print axioms maxPair
#print axioms corners
end Responses.Box
