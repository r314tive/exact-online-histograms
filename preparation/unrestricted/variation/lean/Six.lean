import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
The scalar tests for selecting an inactive fourth vertex.
i,j,k are the lower coordinate bounds of the other three vertices.
-/
namespace Responses.Six
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {i j k r D a b c x y z u v : F}

theorem isolated (meeting : a+b+c = 1+2*r)
    (share : u+v=2*r) (row₁ : a-2*i ≤ u) (row₂ : b-2*j ≤ v) :
    1-2*(i+j) ≤ c := by linarith

theorem necessary (meeting : a+b+c = 1+2*r)
    (ha : 1-2*(j+k) ≤ a) (hb : 1-2*(i+k) ≤ b) (hc : 1-2*(i+j) ≤ c)
    (deficit : D=1-r-i-j-k) : r+2*D ≤ 1 := by linarith

theorem interval (hr : 0 ≤ r) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (deficit : D=1-r-i-j-k) (small : r+2*D ≤ 1) :
    max 0 (1-2*(j+k)) ≤ min 1 (2*(r+i)) := by
  apply max_le <;> apply le_min <;> linarith

theorem lower (hr : 0 ≤ r) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (deficit : D=1-r-i-j-k) (small : r+2*D ≤ 1) :
    max 0 (1-2*(j+k)) + max 0 (1-2*(i+k)) + max 0 (1-2*(i+j)) ≤ 1+2*r := by
  rcases le_total (0:F) (1-2*(j+k)) with h|h <;>
    rcases le_total (0:F) (1-2*(i+k)) with h'|h' <;>
      rcases le_total (0:F) (1-2*(i+j)) with h''|h'' <;>
        simp only [max_eq_left,max_eq_right,h,h',h''] <;> linarith

theorem upper (hr : 0 ≤ r) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (deficit : D=1-r-i-j-k) (small : r+2*D ≤ 1) (r1 : r ≤ 1) :
    1+2*r ≤ min 1 (2*(r+i)) + min 1 (2*(r+j)) + min 1 (2*(r+k)) := by
  rcases le_total (1:F) (2*(r+i)) with h|h <;>
    rcases le_total (1:F) (2*(r+j)) with h'|h' <;>
      rcases le_total (1:F) (2*(r+k)) with h''|h'' <;>
        simp only [min_eq_left,min_eq_right,h,h',h''] <;> linarith

theorem remaining (sum : a+b+c=1+2*r) (lo : 1-2*(j+k) ≤ a) (hi : a ≤ 2*(r+i))
    (p : r+x+y+z=1) (hx : i ≤ x) (hy : j ≤ y) (hz : k ≤ z) :
    0 ≤ 1+a-2*(r+x) ∧ 1+a-2*(r+x) ≤ 1 ∧
    (1+a-2*(r+x))+(1+b-2*(r+y))+c=1+2*z := by
  constructor
  · linarith
  constructor <;> linarith

theorem common (meeting : a+b+c=1+2*r)
    (hr : 0 ≤ r) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : c ≤ 1)
    (ua : a ≤ 2*(r+i)) (ub : b ≤ 2*(r+j)) (lc : 1-2*(i+j) ≤ c) :
    ∃ U V, U+V=2*r ∧ (max 0 (a-2*i) ≤ U ∧ U ≤ a) ∧
                     (max 0 (b-2*j) ≤ V ∧ V ≤ b) := by
  let t := max (max 0 (a-2*i)) (2*r-b)
  have ht : t ≤ min a (2*r-max 0 (b-2*j)) := by
    rcases le_total (0:F) (b-2*j) with h|h <;>
      simp only [max_eq_left,max_eq_right,h] <;> unfold t <;>
        apply max_le <;> apply le_min <;> first | linarith | apply max_le <;> linarith
  have ha' := (le_min_iff.mp ht).1
  have hb' := (le_min_iff.mp ht).2
  have h0 : 2*r-b ≤ t := le_max_right _ _
  exact ⟨t,2*r-t,by linarith,⟨le_max_left _ _,ha'⟩,by linarith,by linarith⟩

theorem reorient (sum : a+b+c=1+2*r)
    (p : r+x+y+z=1) (hx : i ≤ x) (hy : j ≤ y)
    (share : u+v=2*r) (row₁ : a-2*i ≤ u) (row₂ : b-2*j ≤ v) :
    0 ≤ 2*(r+y)-b-u ∧ 0 ≤ 2*(r+x)-a-v ∧
    2*(r+y)-b-u+(2*(r+x)-a-v) = 1+c-2*(r+z) ∧
    a-u+(b-v)=1-c := by
  repeat' constructor
  all_goals linarith

theorem fixedRoot (sum : a+b+c=1+2*r) (p : r+x+y+z=1) (hx : 0 ≤ x) :
    1-a ≤ (1+b-2*(r+y))+(1+c-2*(r+z)) := by linarith

theorem cheap (spread : 8*x ≤ 3) : 1-2*x ≥ 1/4 := by linarith

theorem charge (gap : 3 < 4*x) (balance : x+y ≤ 1) :
    y < 1/4 ∧ 0 ≤ x := by constructor <;> linarith

theorem ratio (gap : 3 < 4*x) (bound : 4*(y*x) ≤ 3) : y < 1 := by
  by_contra bad
  have hx : 0 ≤ x := by linarith
  have := mul_le_mul_of_nonneg_right (le_of_not_gt bad) hx
  linarith

omit [IsStrictOrderedRing F] in
theorem mismatch (scale : y < 1) (change : x ≠ z) : y*(x-z) ≠ x-z := by
  by_contra same
  have t := mul_right_cancel₀ (sub_ne_zero.mpr change) (same.trans (one_mul _).symm)
  exact (ne_of_lt scale) t

#print axioms ratio
#print axioms mismatch
#print axioms isolated
#print axioms necessary
#print axioms interval
#print axioms lower
#print axioms upper
#print axioms remaining
#print axioms common
#print axioms reorient
#print axioms fixedRoot
#print axioms cheap
#print axioms charge
end Responses.Six
