import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
The parameter d and the reciprocal scale D for the constrained problem.
The comparisons at the two algebraic endpoints are polynomial.
-/
namespace PlateauCost.Junctions
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem junction (s a D : F) (sq : s^2 = 9105) (guess : 8*a = 9+s)
    (param : 5*D = 2*a+24) :
    4*a^2-9*a-564 = 0 ∧ 5*D*(D-9) = 3*(a+4) := by
  have p : 4*a^2-9*a-564 = 0 := by
    linarith [congrArg (fun z : F => z^2) (show 8*a-9=s by linarith)]
  exact ⟨p, by linarith [congrArg (fun z : F => z^2) param]⟩

theorem lowerJunction (s a : F) (sq : s^2 = 9105) (guess : 8*a = 9+s)
    (pos : 0 < s) : 13 < a ∧ 20*a < 263 := by
  constructor
  · by_contra hn
    have le : s ≤ 95 := by linarith
    nlinarith
  · by_contra hn
    have ge : 96 ≤ s := by linarith
    nlinarith

theorem radicand (s d D : F) (sq : s^2 = 2265+60*d) (guess : 10*D = 45+s) :
    5*D*(D-9) = 3*(d+4) := by
  linarith [congrArg (fun z : F => z^2) (show 10*D-45 = s by linarith)]

theorem invert (D Z d : F) (v : 10 ≤ Z)
    (cost : 5*D*(D-9) ≤ 3*(d+4)) (param : 5*Z*(Z-9) = 3*(d+4)) : D ≤ Z := by
  by_contra h
  nlinarith [mul_pos (show 0 < D-Z by linarith) (show 0 < D+Z-9 by linarith)]

theorem last (s D d : F) (sq : s^2 = 22) (guess : 2*D = 6+3*s)
    (cap : 2*d = 97-15*s) :
    2*D^2-12*D-81 = 0 ∧ 5*D*(D-9) = 3*(d+4) ∧ 2*d+10*D = 127 := by
  have h : 2*D^2-12*D-81 = 0 := by
    linarith [congrArg (fun z : F => z^2) (show 2*D-6 = 3*s by linarith)]
  exact ⟨h,by linarith,by linarith⟩

theorem reciprocal (s D L : F) (sq : s^2 = 22) (guess : 2*D = 6+3*s)
    (cost : 27*L = 2*s-4) : D*L = 2 := by
  linarith [congrArg (fun z : F => z*L) guess,congrArg (fun z : F => (6+3*s)*z) cost]

theorem joining (D a d c : F) (z : 10 ≤ D)
    (tail : 5*D*(D-9) = 3*(d+4)) (line : 2*a = 5*D-24)
    (bound : 10 ≤ c) (same : 10*c^2-105*c+48 = 0) :
    (c ≤ D ↔ a ≤ d) := by
  constructor
  · intro order
    linarith [mul_nonneg (show 0 ≤ D-c by linarith)
      (show 0 ≤ 10*(D+c)-105 by linarith)]
  · intro h
    by_contra n
    linarith [mul_pos (show 0 < c-D by linarith)
      (show 0 < 10*(D+c)-105 by linarith)]

theorem threshold (s D d : F) (sq : s^2 = 22) (pos : 0 < s)
    (guess : 2*D = 6+3*s) (cap : 2*d = 97-15*s) :
    10 < D ∧ 1000*D < 10036 ∧ 133 < 10*d ∧ 3*d < 40 := by
  have b : 3000*s < 14072 := by
    by_contra n
    nlinarith
  have e : 45*s > 211 := by
    by_contra n
    nlinarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · linarith

#print axioms junction
#print axioms lowerJunction
#print axioms radicand
#print axioms invert
#print axioms last
#print axioms reciprocal
#print axioms joining
#print axioms threshold
end PlateauCost.Junctions
