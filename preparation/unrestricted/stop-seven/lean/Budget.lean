import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Integer inequalities for the fair-bit test. Lengths are sorted on the positive
reference instance. The geometric spanning property is a separate premise.
-/
namespace PlateauCost.Budget
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem ordered (m k t w : ℕ)
    (floorBound : (k+1)*t < m+(k+1))
    (lengths : m ≤ (k+1)*w) : t ≤ w := by
  by_contra! h
  have p := Nat.mul_le_mul_left (k+1) (show w+1 ≤ t by omega)
  rw [Nat.mul_add, Nat.mul_one] at p
  omega

theorem expectation (m k t l w x y : ℕ)
    (floorBound : (k+1)*t < m+(k+1))
    (rank : m ≤ x) (lengths : x ≤ (k+1)*w)
    (tail : l*w ≤ y) : m+l*t ≤ x+y := by
  have z := ordered m k t w floorBound (le_trans rank lengths)
  have := Nat.mul_le_mul_left l z
  omega

theorem shortCount (m k t u : ℕ)
    (floorBound : (k+1)*t < m+(k+1)) (total : m+u=(k+1)*t) :
    u ≤ k := by
  omega

theorem fullCover (m k t u y z : ℕ)
    (total : m+u=(k+1)*t) (used : y+z=(k+1)*t) (short : z ≤ u) :
    m ≤ y := by
  omega

theorem exact (m k t u l y : ℕ)
    (total : m+u=(k+1)*t) (lengths : y+u=(k+1+l)*t) :
    y=m+l*t := by
  rw [Nat.add_mul] at lengths
  omega

theorem whole (m l y x : ℕ) (need : m ≤ x)
    (copies : l*x ≤ y) : m*l ≤ y := by
  rw [Nat.mul_comm m l]
  exact le_trans (Nat.mul_le_mul_left l need) copies

theorem noFalseAcceptance (m t : ℕ)
    (lo : m ≤ (0+1)*t) (hi : (0+1)*t < m+(0+1)) :
    t=m := by
  omega

theorem quadratic :
    (3+1)*3 < (9:ℕ)+(3+1) ∧ (9:ℕ) ≤ (3+1)*3 ∧
    9+(32-3-3-1)*3=(84:ℕ) := by
  decide

theorem bits :
    (64/10+1)*1 < (9:ℕ) ∧ (9:ℕ) ≤ (128/10+1)*1 := by
  decide

#print axioms ordered
#print axioms expectation
#print axioms shortCount
#print axioms fullCover
#print axioms exact
#print axioms whole
#print axioms noFalseAcceptance
#print axioms quadratic
#print axioms bits
end PlateauCost.Budget
