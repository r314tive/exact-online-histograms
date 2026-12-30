import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Cancellation and sharp numerical consequences for the second
parameter. Inputs are in the normalization of equation (cap).
-/
namespace Common.Sensitivity
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem cancellation (a b c d r : F) :
    (a-b+d-c) + (r-a-b-c-d) + 2*(r+b+c) = 3*r := by ring

theorem single (a b c L : F) (e : a ≤ L) (f : b ≤ L) (g : c ≤ L) :
    a + b + 2*c ≤ 4*L := by linarith

theorem universal (m L : F) (hl : 0 ≤ L)
    (cap : 2*m ≤ 75) (dual : 3 ≤ 4*m*L) :
    1 ≤ 50*L := by
  linarith [mul_le_mul_of_nonneg_right cap hl]

theorem strict (m L : F) (hl : 0 ≤ L)
    (cut : 142*L < 3) (dual : 3 ≤ 4*m*L) :
    71 < 2*m := by
  by_contra! h
  linarith [mul_le_mul_of_nonneg_right h hl]

theorem gap (m w u v : F) (cap : 2*(m+w) ≤ 75)
    (activated : 71 < 2*m) (same : u=v) (change : 2 ≤ u-v+w) :
    False := by linarith

theorem edge (x y u v : F) (p : 0 ≤ u) (q : 0 ≤ v)
    (balance : x+y = u+v+2) :
    2 ≤ x+y := by linarith

theorem triangle (a b c ab ac ba bc ca cb : F)
    (ha : 2+ab+ac ≤ a) (hb : 2+ba+bc ≤ b) (hc : 2+ca+cb ≤ c)
    (e : 2 ≤ ab+ba) (f : 2 ≤ ac+ca) (g : 2 ≤ bc+cb) :
    4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c := by
  by_contra! h
  rcases h with ⟨x,y,z⟩
  linarith

theorem quiet (m w L : F) (hl : 0 ≤ L)
    (cap : 2*(m+w) ≤ 75) (heavy : 4 ≤ w) (dual : 3 ≤ 4*m*L) :
    3 ≤ 134*L := by
  have h : 2*m ≤ 67 := by linarith
  linarith [mul_le_mul_of_nonneg_right h hl]

#print axioms cancellation
#print axioms single
#print axioms universal
#print axioms strict
#print axioms gap
#print axioms edge
#print axioms triangle
#print axioms quiet
end Common.Sensitivity
