import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A dependency between the four local stars scales the entries to
(B,C,D), (B,X,Y), (C,-X,Z), (-D,Y,Z). We prove the scalar
exclusion, including zero pivots. The combinatorial support
conditions and the existence of the dependence are inputs.
-/
namespace SliceCost.LocalD
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem half (a b c : F)
    (h : c ≤ 2*(a+b)) (k : a ≤ 2*(b+c)) :
    0 ≤ a + 2*b := by linarith

theorem signs (C D X Y Z : F)
    (pos : 0 < X) (k : C ≤ 2*(Z-X)) (l : Z ≤ 2*(Y-D))
    (h : X+X ≤ Z) (zero : 0 ≤ C+2*D)
    (pivot : D < 0 → Z ≤ -D) :
    0 ≤ D ∧ X ≤ Y ∧ (X = Y → D = 0) := by
  have d : 0 ≤ D := by
    by_contra! e
    linarith [pivot e]
  exact ⟨d, by linarith, fun e => by linarith⟩

theorem strict (B D X Y : F)
    (bound : X ≤ Y) (tie : X = Y → D = 0)
    (nonzero : 0 < B+D) (pivot : 0 < B → Y ≤ B)
    (different : ¬(B = X ∧ X = Y)) :
    X < Y ∨ X < B := by
  rcases bound.eq_or_lt with h|h
  · have d := tie h
    have e := pivot (by linarith)
    right
    by_contra! g
    exact different ⟨by linarith,h⟩
  · exact Or.inl h

theorem triangle (X Y Z u v w a b : F)
    (px : 0 < X) (pz : 0 < Z)
    (xy : X ≤ Y) (zy : Z ≤ Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (jk : X*(u-v) = 3+a) (kl : Z*(v+w) = 3+b)
    (jl : Y*(u+w) ≤ 3+a+b) : False := by
  have uv : 0 < u-v := by
    by_contra! e
    linarith [mul_nonpos_of_nonneg_of_nonpos px.le e]
  have vw : 0 < v+w := by
    by_contra! e
    linarith [mul_nonpos_of_nonneg_of_nonpos pz.le e]
  linarith [mul_le_mul_of_nonneg_right xy uv.le,
            mul_le_mul_of_nonneg_right zy vw.le]

theorem exclude (B C D X Y Z u v w a b mj mk : F)
    (pos : 0 < X) (k : C ≤ 2*(Z-X)) (l : Z ≤ 2*(Y-D))
    (h : X+X ≤ Z) (zero : 0 ≤ C+2*D)
    (pl : D < 0 → Z ≤ -D) (pj : 0 < B → Y ≤ B)
    (nonzero : 0 < B+D) (different : ¬(B = X ∧ X = Y))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (drop : X < Y ∨ X < B → mj < mk)
    (maximal : mj < mk → Z ≤ Y)
    (one : mj < mk → X*(u-v) = 3+a ∧ Z*(v+w) = 3+b ∧ Y*(u+w) ≤ 3+a+b) :
    False := by
  obtain ⟨_, xy, tied⟩ := signs C D X Y Z pos k l h zero pl
  have lt := drop (strict B D X Y xy tied nonzero pj different)
  have pz : 0 < Z := by linarith
  obtain ⟨jk, kl, jl⟩ := one lt
  exact triangle X Y Z u v w a b pos pz xy (maximal lt) ha hb jk kl jl

#print axioms half
#print axioms signs
#print axioms strict
#print axioms triangle
#print axioms exclude
end SliceCost.LocalD
