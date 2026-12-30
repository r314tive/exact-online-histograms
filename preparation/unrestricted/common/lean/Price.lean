import Mathlib.Algebra.Order.Ring.Basic
/-!
Scalar consequences.  An upper pair is supplied by rational tables.
The lower bound assumptions refer to arbitrary real factorizations.
-/
namespace Common.Price
variable {n c p q z a b r e : ℕ}

theorem separated (first : 12 ≤ p) (second : 8*e ≤ q)
    (disjoint : p+q+z ≤ c) (low : c ≤ 12+8*e) :
    p=12 ∧ q=8*e ∧ z=0 := by omega

theorem product (minWidth : 187 ≤ n) (minCost : 20 ≤ c)
    (boundary : c=20 → 190 ≤ n) : 187 ≤ n ∧ 20 ≤ c ∧
    (n < 190 → 21 ≤ c) ∧ (c ≤ 20 → 190 ≤ n) := by
  omega

/-- At every width the cheaper of the two supplied constructions
realizes the lower envelope. -/
theorem envelope (enough : 187 ≤ n) (low : 20 ≤ c)
    (critical : c=20 → 190 ≤ n) :
    ∃ (N C : ℕ), ((N=187 ∧ C=21) ∨ (N=190 ∧ C=20)) ∧ N ≤ n ∧ C ≤ c := by
  by_cases hn : 190 ≤ n
  · exact ⟨190,20,Or.inr ⟨rfl,rfl⟩,hn,low⟩
  · exact ⟨187,21,Or.inl ⟨rfl,rfl⟩,enough,by omega⟩

theorem pairFloor (first : 170 ≤ a) (fixed : 8+8*e ≤ b)
    (four : 4*6 ≤ r) (bill : a+b+r ≤ n+c) (inherent : 8+8*e ≤ c) :
    202+8*e ≤ n+c ∧ max 8 (202-n)+8*e ≤ c := by
  simp only [max_def]
  split <;> omega

theorem pairAttain (enough : 190 ≤ n) :
    ∃ g : ℕ, g ≤ 4 ∧ 190+g ≤ n ∧ 12-g+8*e=max 8 (202-n)+8*e := by
  refine ⟨min 4 (n-190),?_⟩
  simp only [max_def,min_def]
  split_ifs <;> omega

theorem witness (R : ℕ → ℕ → Prop) (enough : 190 ≤ n)
    (tables : ∀ i, i ≤ 4 → R (190+i) (12-i+8*e))
    (bounds : ∀ x y, R x y → 8+8*e ≤ y ∧ 202+8*e ≤ x+y) :
    (∃ i, i ≤ n ∧ R i (max 8 (202-n)+8*e)) ∧
    (∀ i j, i ≤ n → R i j → max 8 (202-n)+8*e ≤ j) := by
  obtain ⟨i,hi,le,eq⟩ := pairAttain (e:=e) enough
  constructor
  · exact ⟨190+i,le,eq ▸ tables i hi⟩
  · intro x y le h
    obtain ⟨h0,h1⟩ := bounds x y h
    simp only [max_def]
    split <;> omega

#print axioms separated
#print axioms product
#print axioms envelope
#print axioms pairFloor
#print axioms pairAttain
#print axioms witness
end Common.Price
