import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Cardinality implications after the moving-row reductions in spectrum.tex.
The union count, the two aggregate tests and the forced supports at
0001234 are premises. The converses below construct indices only.
-/
namespace PlateauCost.Spectrum
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem aggregate (a ordinary root : ℕ) (upper : a ≤ 14)
    (flag : root ≤ 1) (many : 3 ≤ ordinary+root)
    (distinct : 1+3*ordinary+2*root ≤ a) :
    9 ≤ a ∧ a ≤ 14 ∧ (root=0 → 10 ≤ a) := by omega

theorem extra (b ordinary root : ℕ) (upper : b ≤ 7)
    (flag : root ≤ 1) (many : 0 < b → 2 ≤ ordinary+root)
    (distinct : 2*ordinary+root ≤ b) :
    b=0 ∨ (3 ≤ b ∧ b ≤ 7) := by omega

theorem inclusion (p q s a b : ℕ)
    (pp : p=14+b) (qq : q=7+a) (union : p+q=21+s) :
    s=a+b := by omega

theorem image (a b : ℕ) (first : a=1 ∨ (9 ≤ a ∧ a ≤ 14))
    (other : b=0 ∨ (3 ≤ b ∧ b ≤ 7)) :
    a+b=1 ∨ (4 ≤ a+b ∧ a+b ≤ 21) := by omega

theorem previous (a b : ℕ) (first : a=1 ∨ (9 ≤ a ∧ a ≤ 14))
    (other : b=0 ∨ (3 ≤ b ∧ b ≤ 7)) (obstruction : b ≠ 3) :
    a+b=1 ∨ (5 ≤ a+b ∧ a+b ≤ 21) := by omega

theorem singles (a b : ℕ) (first : a=1 ∨ 9 ≤ a)
    (other : b=0 ∨ 3 ≤ b) :
    (a+b=1 ↔ a=1 ∧ b=0) ∧ (a+b=4 ↔ a=1 ∧ b=3) := by omega

theorem indices (s k : ℕ) (table : k=3 ∨ k=4)
    (allowed : s=1 ∨ (k+1 ≤ s ∧ s ≤ 21)) :
    ∃ a b : ℕ, (a=1 ∨ (9 ≤ a ∧ a ≤ 14)) ∧
        (b=0 ∨ (k ≤ b ∧ b ≤ 7)) ∧ a+b=s := by
  by_cases small : s ≤ 8
  · exact ⟨1,s-1,by omega⟩
  by_cases middle : s ≤ 14
  · exact ⟨s,0,by omega⟩
  by_cases narrow : s ≤ 18
  · exact ⟨s-4,4,by omega⟩
  exact ⟨s-7,7,by omega⟩

theorem residual (x y z : F) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (output : 36+24+12+7*x+6*y+11*z=72) :
    x=0 ∧ y=0 ∧ z=0 := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem forceCentre (x y z : F) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (total : x+y+z=0) : x=0 ∧ y=0 ∧ z=0 := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem vertex (x y z : F)
    (one : 3*(x+y)=2) (two : 3*(x+z)=2) (three : 3*(y+z)=2) :
    3*x=1 ∧ 3*y=1 ∧ 3*z=1 := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem monotone (u v w s t r : F) (source : u+v+w=0) (target : s+t+r=0)
    (left : v ≤ t) (right : w ≤ r) : s ≤ u := by linarith

#print axioms aggregate
#print axioms extra
#print axioms inclusion
#print axioms image
#print axioms previous
#print axioms singles
#print axioms indices
#print axioms residual
#print axioms forceCentre
#print axioms vertex
#print axioms monotone
end PlateauCost.Spectrum
