import Mathlib.Algebra.Order.Ring.Basic
/-!
Arbitrary prescribed families. The budget variable is an upper
bound, so a cheaper table may use fewer labels than are available.
-/
namespace Common.Curve
variable {n c p q g s a b e r u h k : ℕ}

theorem projection (six : 6+h+u=6+a+s) (old : e ≤ u)
    (diff : r ≤ e+1) (direct : h=0 → r ≤ u) : r ≤ a+s := by omega

theorem endFour (supply : 6+4 ≤ 6+s) (bound : s ≤ 3) : False := by omega

theorem endTwo (allocated : 2*e+4+g+1 ≤ r)
    (bound : r ≤ 2*e+2+1+g+s) (hs : s ≤ 1) : False := by omega

theorem rankSum (paid : 170+8+8*e+8+16 ≤ n+c)
    (good : 12-g+8*e ≤ c) :
    max (12-g) (202-n)+8*e ≤ c := by
  simp only [max_def]
  split <;> omega

theorem capacity (low : 190 ≤ n) (enough : g ≤ 4) :
    190+min g (n-190) ≤ n ∧
    12-min g (n-190)=max (12-g) (202-n) := by
  simp only [max_def,min_def]
  split_ifs <;> omega

theorem exactPrice (R : ℕ → ℕ → Prop) (low : 190 ≤ n) (enough : g ≤ 4)
    (tables : ∀ i, i ≤ g → R (190+i) (12-i+8*e))
    (bounds : ∀ x y, R x y → 12-g+8*e ≤ y ∧ 202+8*e ≤ x+y) :
    (∃ i, i ≤ n ∧ R i (max (12-g) (202-n)+8*e)) ∧
    (∀ i j, i ≤ n → R i j → max (12-g) (202-n)+8*e ≤ j) := by
  obtain ⟨le,eq⟩ := capacity low enough
  constructor
  · refine ⟨_,le,?_⟩
    rw [← eq]
    exact tables _ (min_le_left _ _)
  · intro x y le h
    obtain ⟨h0,h1⟩ := bounds x y h
    exact rankSum (by omega) h0

theorem priceWidth (enough : g ≤ 4)
    (bound : 202+8*e ≤ n+c) (minimal : c=12-g+8*e) :
    190+g ≤ n := by omega

theorem saturated (enough : g ≤ 4) (low : 190+g ≤ n) :
    max (12-g) (202-n) = 12-g := by
  apply max_eq_left
  omega

theorem oneFrozen (fixed : k=1) (budget : 12=8+3*k+g) :
    190+g=191 := by omega

#print axioms projection
#print axioms endFour
#print axioms endTwo
#print axioms rankSum
#print axioms capacity
#print axioms exactPrice
#print axioms priceWidth
#print axioms saturated
#print axioms oneFrozen
end Common.Curve
