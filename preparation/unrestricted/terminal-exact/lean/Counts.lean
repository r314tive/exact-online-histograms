import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
Numerical consequences of the projection ranks and the external marking
lemma. The semantic and finite-case assumptions are explicit.
-/
namespace ExactWidth.Counts
variable {I : Type*}

def small (d : ℕ) := if d ≤ 4 then 1 else 0
def full (d : ℕ) := if d = 6 then 1 else 0
def lost (d : ℕ) := if d = 3 then 1 else 0

def localCost (d : ℕ) := if d = 3 then 5 else d
theorem oneBlock (d : ℕ) (hd : 3 ≤ d) :
    5 + lost d + full d ≤ localCost d + small d := by
  unfold localCost small lost full
  split_ifs <;> omega

theorem allBlocks (S : Finset I) (d : I → ℕ) (hd : ∀ i ∈ S, 3 ≤ d i) :
    S.card * 5 + (∑ i ∈ S, lost (d i)) + (∑ i ∈ S, full (d i)) ≤
      (∑ i ∈ S, localCost (d i)) + ∑ i ∈ S, small (d i) := by
  have b := Finset.sum_le_sum (s := S) (fun i hi => oneBlock (d i) (hd i hi))
  simpa [Finset.sum_add_distrib] using b

theorem joint (S : Finset I) (d : I → ℕ) (four : S.card = 4)
    (hd : ∀ i ∈ S, 3 ≤ d i)
    {m n width z eta D slack extra : ℕ}
    (inside : 130 + D + slack + (∑ i ∈ S, localCost (d i)) ≤ m)
    (outside : 6 + z + (∑ i ∈ S, small (d i)) ≤ n)
    (charges : m+n+4+19+eta+extra ≤ width)
    (remaining : 6 ≤ D + z + slack + extra + (∑ i ∈ S, lost (d i))) :
    185 + eta + (∑ i ∈ S, full (d i)) ≤ width := by
  have a := allBlocks S d hd
  rw [four] at a
  omega

theorem noSix (S : Finset I) (d : I → ℕ)
    {eta width : ℕ} (bound : 185 + eta + (∑ i ∈ S, full (d i)) ≤ width)
    (sharp : width = 185 + eta) : ∀ i ∈ S, d i ≠ 6 := by
  intro i hi h
  have b := Finset.single_le_sum (f := fun j => full (d j))
      (s := S) (fun _ _ => Nat.zero_le _) hi
  dsimp only at b
  rw [h] at b
  have e : full 6 = 1 := rfl
  omega

theorem perIndex (d : ℕ) : 1 ≤ (d-4) + small d := by
  unfold small
  split_ifs <;> omega

theorem fourMarks (S : Finset I) (d : I → ℕ) (four : S.card = 4) :
    4 ≤ (∑ i ∈ S, (d i - 4)) + ∑ i ∈ S, small (d i) := by
  have b := Finset.sum_le_sum (s := S) (fun i _ => perIndex (d i))
  simpa [Finset.sum_add_distrib, four] using b

theorem prescribed (S : Finset I) (d : I → ℕ) (four : S.card = 4)
    {m n width z eps nonvertex : ℕ}
    (inside : 152 + eps + (∑ i ∈ S, (d i - 4)) ≤ m)
    (outside : 6 + z + (∑ i ∈ S, small (d i)) ≤ n)
    (charges : m+n+4+19+nonvertex ≤ width) :
    185 + nonvertex + eps ≤ width := by
  have h := fourMarks S d four
  omega

theorem matched {m n z width eta : ℕ}
    (pure : m = 148) (crossing : 3 ≤ z)
    (mark : 6 + z + 4 ≤ n) (charges : m+n+4+19+eta+4 ≤ width) :
    188 + eta ≤ width := by omega

theorem rigid {m n width eta : ℕ}
    (minimal : m = 148) (outside : 13 ≤ n)
    (charges : m+n+4+19+eta+4 ≤ width) (sharp : width = 185+eta) :
    False := by omega

theorem closedGap {width eta : ℕ}
    (bound : 185 + eta ≤ width) :
    148 + (30 + eta) + 7 ≤ width ∧ 179 < width := by omega

#print axioms oneBlock
#print axioms allBlocks
#print axioms joint
#print axioms noSix
#print axioms perIndex
#print axioms fourMarks
#print axioms prescribed
#print axioms matched
#print axioms rigid
#print axioms closedGap
end ExactWidth.Counts
