import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Counting step for finite uniform strings. Put w=k+1, r=n-a-w and let
u be the number of short query blocks. Spanning of every w-block
selection, and generic independence in the construction, are premises.
The theorem total uses only the sum on the first w and the tail.
-/
namespace PlateauCost.Bits
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem residue (m w t u : ℕ) (upper : m+u=w*t)
    (lower : w*t < m+w) : u<w := by omega

theorem minimal (m w t l : ℕ) (lower : w*t < m+w)
    (covered : m ≤ w*l) : t ≤ l := by
  by_contra h
  have cmp := Nat.mul_le_mul_left w (show l+1 ≤ t by omega)
  rw [Nat.mul_add, Nat.mul_one] at cmp
  omega

theorem head (m w t l c : ℕ) (lower : w*t < m+w)
    (few : c ≤ w*l) (span : m ≤ c) : t ≤ l :=
  minimal m w t l lower (Nat.le_trans span few)

theorem total (m w t r l c tail : ℕ) (lower : w*t < m+w)
    (few : c ≤ w*l) (span : m ≤ c) (sorted : r*l ≤ tail) :
    m+r*t ≤ c+tail := by
  have cmp := Nat.mul_le_mul_left r (head m w t l c lower few span)
  omega

theorem many (a n k m t u : ℕ) (feasible : a+k<n)
    (size : m+u=(k+1)*t) (least : (k+1)*t<m+(k+1)) :
    u ≤ k ∧ u < n-a := by
  have small := residue m (k+1) t u size least
  omega

theorem positive (m w t u : ℕ) (dim : 0 < m)
    (size : m+u=w*t) : 1 ≤ t := by
  by_contra h
  rw [show t=0 by omega, Nat.mul_zero] at size
  omega

theorem span (m w d u v : ℕ) (size : m+u=w*(d+1))
    (short : v ≤ u) (fit : v ≤ w) :
    m ≤ v*d+(w-v)*(d+1) := by
  have h : v*d+(w-v)*d=w*d := by
    rw [← Nat.add_mul, Nat.add_sub_of_le fit]
  rw [Nat.mul_add, Nat.mul_one] at size
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem totalCost (m w d u r : ℕ) (size : m+u=w*(d+1)) (fit : u ≤ w) :
    u*d+(w+r-u)*(d+1)=m+r*(d+1) := by
  have h : u*d+(w+r-u)*d=w*d+r*d := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : u ≤ w+r),Nat.add_mul]
  rw [Nat.mul_add,Nat.mul_one] at size
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one]
  omega

theorem forced (m r t c tail : ℕ)
    (span : m ≤ c) (sorted : r*t ≤ tail) (eq : c+tail=m+r*t) :
    c=m ∧ tail=r*t := by omega

theorem oneQuery (m k t : ℕ) (upper : m ≤ (k+1)*t)
    (lower : (k+1)*t < m+(k+1)) :
    t ≤ 1 ↔ m ≤ k+1 := by
  constructor
  · intro h
    have q := Nat.mul_le_mul_left (k+1) h
    rw [Nat.mul_one] at q
    omega
  · intro h
    exact minimal m (k+1) t 1 lower (by rw [Nat.mul_one]; exact h)

#print axioms residue
#print axioms minimal
#print axioms head
#print axioms total
#print axioms many
#print axioms positive
#print axioms span
#print axioms totalCost
#print axioms forced
#print axioms oneQuery
end PlateauCost.Bits
