import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
The algebraic threshold, its reciprocal and comparison with piecewise bounds.
All statements hold in a linearly ordered field containing the specified root.
-/
namespace PlateauCost.Threshold
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


def poly (D : F) : F := 13*D^2-148*D+144

theorem isolating (s : F) (square : s^2 = 901) (positive : 0 < s) :
    30 < s ∧ 1000*s < 30017 := by
  constructor
  · by_contra hn
    nlinarith
  · by_contra hn
    nlinarith

theorem root (s C : F) (square : s^2 = 901) (defn : 13*C = 74+2*s) :
    poly C = 0 := by
  unfold poly
  nlinarith [congrArg (fun x : F => x^2) defn]

theorem bounds (s C : F)
    (lo : 30 < s) (hi : 1000*s < 30017) (defn : 13*C = 74+2*s) :
    103 < 10*C ∧ 1000*C < 10311 := by
  constructor <;> linarith

theorem reciprocal (s C c : F)
    (square : s^2 = 901) (defn : 13*C = 74+2*s)
    (price : 36*c = 37-s) : C*c = 2 := by
  linarith [congrArg (fun x : F => c*x) defn,
    congrArg (fun x : F => (74+2*s)*x) price]

theorem contact (s C d : F) (defn : 13*C = 74+2*s)
    (cap : 65*d = 1108-8*s) : 4*C+5*d = 108 := by
  linarith

theorem arc (C d : F) (rootC : poly C = 0)
    (line : 4*C+5*d = 108) : 7*C^2-(64+d)*C+4*d = 0 := by
  unfold poly at rootC
  linarith [congrArg (fun x : F => C*x) line]

theorem defect (D d : F) (arcD : 7*D^2-(64+d)*D+4*d = 0) :
    (108-4*D-5*d)*(D-4) = -(3*poly D) := by
  unfold poly
  linarith

theorem order (C D : F) (hC : 103 ≤ 10*C)
    (rootC : poly C = 0) (hd : poly D ≤ 0) : D ≤ C := by
  unfold poly at *
  by_contra! h
  linarith [mul_pos (show 0 < 13*(D+C)-148 by linarith) (sub_pos.mpr h)]

theorem threeQuarters (D d ε : F)
    (link : 2*d = D*(2+ε)) (h : 0 < D) :
    (4*ε < 3 ↔ 8*d < 11*D) ∧ (24 < D*(3-ε) ↔ 24+2*d < 5*D) := by
  constructor
  · constructor
    · intro he
      linarith [mul_lt_mul_of_pos_left he h]
    · intro hd
      by_contra! he
      linarith [mul_le_mul_of_nonneg_left he h.le]
  · constructor <;> intro hx <;> linarith

theorem plateau (D C d : F) (cap : 2*d+24 ≤ 5*C) (small : 1000*C ≤ 10311)
    (cond : 24+2*d < 5*D → 8*d < 11*D → D ≤ C) : D ≤ C := by
  by_contra! h
  have := cond (by linarith) (by linarith)
  linarith

theorem lower (D ε d L : F)
    (prod : D*L = 2) (pos : 0 < L)
    (link : 2*d = D*(2+ε))
    (cond : 3 ≤ 4*ε ∨ D*(3-ε) ≤ 24) :
    11 ≤ 4*d*L ∨ 5 ≤ (d+12)*L := by
  rcases cond with a|a
  · left
    linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ D*L by linarith),
      congrArg (fun x : F => x*L) link, congrArg (fun x : F => x*ε) prod]
  · right
    linarith [mul_le_mul_of_nonneg_left a pos.le,
      congrArg (fun x : F => x*L) link]

theorem crossing (d L : F) (hd : 44 ≤ 3*d) (hl : (d+12)*L ≥ 5) (pos : 0 < L) :
    11 ≤ 4*d*L := by
  linarith [mul_le_mul_of_nonneg_right hd pos.le]

#print axioms isolating
#print axioms root
#print axioms bounds
#print axioms reciprocal
#print axioms contact
#print axioms arc
#print axioms defect
#print axioms order
#print axioms threeQuarters
#print axioms plateau
#print axioms lower
#print axioms crossing
end PlateauCost.Threshold
