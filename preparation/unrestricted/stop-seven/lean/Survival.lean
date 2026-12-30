import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
After the support identities of displaced.tex, Section 9.
The strict excess, zero mean, disjoint suppliers and the count of
stationary laws are hypotheses. No decoding/rank argument is formalized.
-/
namespace PlateauCost.Survival
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem alternatives (b c u v x y : F) (gap : 11 < b+c)
    (left : b ≤ -2+u+x) (right : c ≤ -2+v+y) (res : u+v ≤ 9) :
    3 < x ∨ 3 < y := by
  by_cases a : 3 < x
  · exact Or.inl a
  exact Or.inr (by linarith)

theorem involvingOne (b c x y : F) (gap : 11 < b+c)
    (first : b ≤ -2+x+y) (other : 8*c ≤ 47) :
    4 < b ∧ (3 < x ∨ 3 < y) := by
  refine ⟨by linarith,?_⟩
  by_cases a : 3 < x
  · exact Or.inl a
  exact Or.inr (by linarith)

theorem negativeMass (p q z x y : F) (large : 3 < z)
    (read : p+q+z ≤ 9) (skip : x+y=9) :
    3*(p+q)-2*(x+y)<0 := by linarith

theorem positiveMass (z t : F) (large : 3 < z)
    (bound : t ≤ 9) : 0 < 3*z-t := by linarith

theorem mustSkip (p x h : F) (nn : 0 ≤ p) (aux : 0 ≤ h)
    (sign : 3*p-2*x < 0) : 0 < x ∧ 3*p-2*x-h<0 := by
  exact ⟨by linarith, by linarith⟩

theorem otherSupplier (value rest : F) (pos : 0 < value)
    (mean : value+rest=0) : rest < 0 := by linarith

theorem distinctSigns (x y v : F) (neg : x < 0)
    (pos : 0 < y) (neg2 : v < 0) : x ≠ y ∧ y ≠ v := by
  exact ⟨by linarith, by linarith⟩

theorem atMost (n old fresh : ℕ) (width : n ≤ 189)
    (separate : old+fresh+21 ≤ n) (three : 3 ≤ fresh) :
    old ≤ 165 ∧ 2+old ≤ 167 := by omega

theorem separated (n old fresh : ℕ) (width : n ≤ 189)
    (separate : old+fresh+21 ≤ n) (five : 5 ≤ fresh) :
    old ≤ 163 ∧ 4+old ≤ 167 := by omega

theorem extraWidth (n old fresh : ℕ) (separate : old+fresh+21 ≤ n)
    (three : 3 ≤ fresh) :
    (166 ≤ old → 190 ≤ n) ∧ (167 ≤ old → 191 ≤ n) := by omega

theorem reuseFirst (x y z : F) (ratio : 3*z=2*x+y) :
    6*x+3*y=4*x+2*y+3*z := by linarith

theorem reuseSecond (x y z : F) (ratio : 4*z=3*x+y) :
    8*x+4*y=5*x+3*y+4*z := by linarith

#print axioms alternatives
#print axioms involvingOne
#print axioms negativeMass
#print axioms positiveMass
#print axioms mustSkip
#print axioms otherSupplier
#print axioms distinctSigns
#print axioms atMost
#print axioms separated
#print axioms extraWidth
#print axioms reuseFirst
#print axioms reuseSecond
end PlateauCost.Survival
