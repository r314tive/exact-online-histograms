import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith

/-!
Sharp necessary ranges for separate tests. The feasible solutions
for distinct source vertices may be completely different.
-/
namespace Common.Separate
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem consequences (a b c d s x y z : F)
    (e : s=x+y+z) (base : 1 ≤ s) (h : 3-a ≤ s)
    (n : 0 ≤ x) (m : x ≤ 1) (p : s-x ≤ b)
    (q : s-y ≤ c) (r : s-z ≤ d) :
    6-(a+b+c+d) ≤ a ∧ a ≤ (a+b+c+d)-2 ∧
    b ≤ a+b+c+d-3 ∧ 2 ≤ a+b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem one (a t : F) (low : 6-8*t ≤ a) (high : a ≤ 8*t-2) :
    1/2 ≤ t := by linarith

theorem two (a t : F) (low : 6-8*t ≤ a) (other : a ≤ 8*t-3) :
    9/16 ≤ t := by linarith

theorem three (a b c d t : F) (pair : 2 ≤ a+d)
    (f : 6-8*t ≤ b) (g : 6-8*t ≤ c) (e : a+b+c+d=8*t) :
    7/12 ≤ t := by linarith

theorem four (a b c d t : F) (f : 6-8*t ≤ a)
    (g : 6-8*t ≤ b) (h : 6-8*t ≤ c) (i : 6-8*t ≤ d)
    (e : a+b+c+d=8*t) : 3/5 ≤ t := by linarith

#print axioms consequences
#print axioms one
#print axioms two
#print axioms three
#print axioms four
end Common.Separate
