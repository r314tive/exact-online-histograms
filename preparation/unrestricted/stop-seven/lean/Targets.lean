import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Mass and projection inequalities for ordinary and combined incidence counts.
-/
namespace PlateauCost.Targets
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem volume (ε A : F) (cap : 6*ε ≤ 5) (joint : A ≤ 1+2*ε) :
    5*A < 16 ∧ 7 < 18-4*A := by
  constructor <;> linarith

theorem single (D A ε g : F)
    (lo : 1031 ≤ 100*D) (hi : 6*ε ≤ 5) (size : 2 ≤ A)
    (cost : 8*g ≤ 159-4*D*(1+A-ε)) :
    g < 9 ∧ g+4*A < 17 := by
  have b := mul_le_mul_of_nonneg_right lo (show 0 ≤ 1+A-ε by linarith)
  constructor <;> linarith

theorem pair (D A x y : F)
    (lo : 1031 ≤ 100*D) (size : 2 ≤ A)
    (sum : 4*(x+y) ≤ 159-2*D*(3+A)) : x+y < 14 := by
  linarith [mul_le_mul_of_nonneg_right size (show 0 ≤ D by linarith)]

theorem trinity (x y z M : F)
    (debt : M < 4) (first : 18-M ≤ x+y+z)
    (a : x+y < 14) (b : x+z < 14) (c : y+z < 14) :
    0 < x ∧ 0 < y ∧ 0 < z := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem positive (x y z g A M : F)
    (debt : M ≤ A) (first : 18-M ≤ x+y+z)
    (a : x ≤ g) (b : y ≤ g) (c : z ≤ g) (small : g+4*A < 18) :
    3*M < x+y ∧ 3*M < y+z ∧ 3*M < x+z := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem charge (S A ε C m x y z u v w l t d h : F)
    (ct : t+m ≤ C) (right : x ≤ y) (left : z ≤ l)
    (upper : C+y+l ≤ A)
    (first : d+5/2-2*(ε-A) ≤ u)
    (second : h-11/8-2*x ≤ v)
    (third : 37/2-t-C-3*m ≤ w)
    (fourth : 19/2-z-l ≤ S-u-v-w)
    (cx : 0 ≤ y) (cl : 0 ≤ l) (cn : 0 ≤ t) :
    233/8+d+h-2*ε-2*A ≤ S := by
  linarith

theorem share (D ε A d h : F)
    (lo : 1031 ≤ 100*D) (hi : 6*ε ≤ 5) (large : 3 ≤ 4*A)
    (root : D*(2-ε+A) ≤ 2*d) (away : D*(2+A) ≤ 2*h)
    (budget : 233/8+d+h-2*ε-2*A ≤ 50) : False := by
  linarith [mul_le_mul_of_nonneg_right lo
    (show 0 ≤ 4-ε+2*A by linarith)]

theorem off (D A ε J : F)
    (lo : 1031 ≤ 100*D) (hi : 6*ε ≤ 5)
    (test : D*(3+J-ε) ≤ 24) (old : A ≤ 2+4*J) :
    A < 3 := by
  by_contra! h
  linarith [mul_le_mul_of_nonneg_right lo (show 0 ≤ 3+J-ε by linarith)]

theorem four (x y ε : F)
    (hi : 6*ε ≤ 5)
    (target : 15-ε ≤ x+y) (upper : x+y ≤ 49/4) : False := by
  linarith

#print axioms volume
#print axioms single
#print axioms pair
#print axioms trinity
#print axioms positive
#print axioms charge
#print axioms share
#print axioms off
#print axioms four
end PlateauCost.Targets
