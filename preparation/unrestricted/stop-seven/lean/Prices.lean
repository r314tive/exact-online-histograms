import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Use x=d f188, y=d f189 in the first three tests. In the last two lemmas x=d fN and y=d gN.
Ratios are cleared only at positive sensitivity.
-/
namespace PlateauCost.Prices
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem first (d x y : F) (cap : 4*d ≤ 19)
    (u : 2*x=15-2*d) (v : 2*y=18-3*d) :
    38*(x-y) ≤ 7*d ∧ 15*x ≤ 22*y ∧
    (38*(x-y)=7*d ∨ 15*x=22*y → 4*d=19) := by
  refine ⟨?_,?_,?_⟩
  · linarith
  · linarith
  · rintro (a|a) <;> linarith

theorem second (d x y : F) (cap : 19 ≤ 4*d)
    (u : x=17-3*d) (v : 2*y=18-3*d) :
    38*(x-y) ≤ 7*d ∧ 15*x ≤ 22*y ∧
    (38*(x-y)=7*d ∨ 15*x=22*y → 4*d=19) := by
  refine ⟨?_,?_,?_⟩
  · linarith
  · linarith
  · rintro (a|a) <;> linarith

theorem third (d x y : F) (cut : 44 ≤ 9*d)
    (u : x ≤ 17-3*d ∨ x=2) (v : 3*y=5) :
    38*(x-y) < 7*d ∧ 15*x < 22*y := by
  rcases u with h|h <;> constructor <;> linarith

theorem late (x y : F)
    (region : (9*x < 2 ∧ 33*y ≥ 5) ∨ (5*x < 1 ∧ 7*y ≥ 1)) :
    38*(x-y) < 7 ∧ 15*x < 22*y := by
  rcases region with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> linarith

theorem turns (d u v : F) (cut : 4*d=19)
    (firstLaw : 2*d*u=15-2*d) (secondLaw : 2*d*v=18-3*d) :
    19*u=11 ∧ 38*v=15 ∧ 38*(u-v)=7 ∧ 15*u=22*v := by
  have a : 19*u=11 := by linarith [congrArg (fun z => z*u) cut]
  have b : 38*v=15 := by linarith [congrArg (fun z => z*v) cut]
  refine ⟨a,b,?_,?_⟩ <;> linarith

theorem compareEarly (d x y : F) (cap : 0 < d)
    (one : d*x=2) (two : 5 ≤ 2*d*y) : x < y := by
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h cap.le]

theorem compareMiddle (d x y : F)
    (region : (9*x < 2 ∧ d ≤ 11 ∧ 5 ≤ 2*d*y) ∨
              (5*x < 1 ∧ 25 ≥ 2*d ∧ 5 ≤ 2*d*y))
    (pos : 0 < d) : x < y := by
  by_contra! h
  have z := mul_le_mul_of_nonneg_left h pos.le
  rcases region with ⟨a,b,c⟩|⟨a,b,c⟩
  · linarith [mul_lt_mul_of_pos_left a pos]
  · linarith [mul_lt_mul_of_pos_left a pos]

theorem compareLate (d D x y : F)
    (pos : 0 < d) (scale : 0 < D)
    (outside : 61*x < 12)
    (inside : (27 ≥ 2*d ∧ 5*x < 1) ∨ (D*x=2 ∧ 12*d < 17*D))
    (cost : 12 ≤ 61*y ∨ 17 ≤ 6*d*y) : x < y := by
  rcases cost with a|a
  · linarith
  · by_contra! h
    have z := mul_le_mul_of_nonneg_left h pos.le
    rcases inside with ⟨b,c⟩|⟨b,c⟩
    · linarith [mul_lt_mul_of_pos_left c pos]
    · linarith [mul_lt_mul_of_pos_left c (show 0 < x by
        by_contra! bad
        linarith [mul_nonpos_of_nonneg_of_nonpos scale.le bad])]

theorem arc (D d : F) (lo : 10 ≤ D)
    (late : 25 ≤ 2*d) (conic : 7*D^2-(d+64)*D+4*d=0) :
    61 < 6*D := by
  by_contra! h
  linarith [mul_nonneg (show 0 ≤ 2*d-25 by linarith) (show 0 ≤ D-4 by linarith),
    mul_nonneg (show 0 ≤ 61-6*D by linarith) (show 0 ≤ 42*D-32 by linarith)]

theorem charge (d y : F) (feasible : 5 ≤ d)
    (cost : 6*(d-2)*y=11*d ∨ 6*y ≤ 17) :
    18*y ≤ 55 ∧ (18*y=55 → d=5) := by
  rcases cost with h|h
  · constructor
    · by_contra! a
      linarith [mul_pos (show 0 < d-2 by linarith)
        (show 0 < 18*y-55 by linarith)]
    · intro a
      linarith [congrArg (fun z => z*d) a]
  · constructor
    · linarith
    · intro a
      linarith

theorem price188 (d x y : F) (feasible : 5 ≤ d)
    (base : 2 ≤ x) (cost : 18*y ≤ 55) :
    90*(y-x) ≤ 19*d ∧ 36*y ≤ 55*x ∧
    (90*(y-x)=19*d ∨ 36*y=55*x → 18*y=55) := by
  refine ⟨?_,?_,?_⟩
  · linarith
  · linarith
  · rintro (a|a) <;> linarith

theorem price189 (d x y : F) (feasible : 5 ≤ d)
    (base : 5 ≤ 3*x) (cost : 18*y ≤ 55) :
    18*(y-x) ≤ 5*d ∧ 6*y ≤ 11*x ∧
    (18*(y-x)=5*d ∨ 6*y=11*x → 18*y=55) := by
  refine ⟨?_,?_,?_⟩
  · linarith
  · linarith
  · rintro (a|a) <;> linarith

#print axioms first
#print axioms second
#print axioms third
#print axioms late
#print axioms turns
#print axioms compareEarly
#print axioms compareMiddle
#print axioms compareLate
#print axioms arc
#print axioms charge
#print axioms price188
#print axioms price189
end PlateauCost.Prices
