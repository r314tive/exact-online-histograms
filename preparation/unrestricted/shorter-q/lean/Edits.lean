import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Field.Defs

/-!
The edit thresholds for the table static187. Rows of the form (K_i,0)
are counted by s. The remaining rows are counted by b. The hypotheses
of Charges correspond to terminal label counts, not assertions about a
particular elimination order. Realizing the rows is a separate check.
-/
namespace SliceCost.Edits

def price (s b : Nat) : Nat :=
  if b = 0 then max (19 - s) 18 else max 14 (max (18 - s) (17 - b))

def byTotal (k : Nat) : Nat :=
  max 14 (max (19 - k) ((36 - k) / 2))

structure Charges (s b c : Nat) : Prop where
  universal : 14 ≤ c
  special : 18 ≤ s + c
  twoExtra : b = 0 → 19 ≤ s + c
  both : b = 0 → 18 ≤ c
  one : b = 1 → 16 ≤ c
  two : b = 2 → 15 ≤ c

theorem iffBound (s b c : Nat) :
    Charges s b c ↔ price s b ≤ c := by
  unfold price
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,_⟩ := h
    split <;> omega
  · intro h
    split at h <;> constructor <;> intros <;> omega

theorem lower (s b c S B : Nat)
    (h : Charges s b c) (hs : s ≤ S) (hb : b ≤ B) :
    price S B ≤ c := by
  apply (iffBound ..).mp
  obtain ⟨_,_,_,_,_,_⟩ := h
  constructor <;> intros <;> omega

theorem cost (k c : Nat) : byTotal k ≤ c ↔
    14 ≤ c ∧ 19 ≤ k+c ∧ 35 ≤ k+2*c := by
  unfold byTotal
  omega

theorem project (s b c k : Nat) (h : Charges s b c) (tot : s+b ≤ k) :
    byTotal k ≤ c := by
  apply (cost ..).mpr
  obtain ⟨_,_,_,_,_,_⟩ := h
  omega

def prepared (s b c : Nat) : Prop :=
  (s = 0 ∧ b = 0 ∧ c = 19) ∨ (s = 1 ∧ b = 0 ∧ c = 18) ∨
  (1 ≤ b ∧ b ≤ 3 ∧ s ≤ b+1 ∧ s+c = 18)

theorem enough (s b : Nat) :
    ∃ i j, i ≤ s ∧ j ≤ b ∧ prepared i j (price s b) := by
  by_cases z : b = 0
  · exact ⟨min 1 s,0,by unfold prepared price; rw [if_pos z]; omega⟩
  · exact ⟨min s (min 4 (b+1)),min b 3,by unfold prepared price; rw [if_neg z]; omega⟩

theorem optimal (s b c : Nat) (h : prepared s b c) :
    c = price s b := by
  unfold prepared at h
  unfold price
  split <;> omega

theorem total (k : Nat) :
    ∃ i j, i+j ≤ k ∧ prepared i j (byTotal k) := by
  refine ⟨min 4 ((k+1)/2),min 3 (k/2),?_⟩
  unfold byTotal prepared
  omega

theorem seven (k : Nat) : byTotal k = 14 ↔ 7 ≤ k := by
  unfold byTotal
  omega

theorem table : (List.range 8).map byTotal = [19,18,17,16,16,15,15,14] := by
  decide +kernel

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem activityThree (n u x : F) (amount : u = 3)
    (bound : n+x ≤ 7) (reserve : 9 ≤ 2*x)
    (inactive : u ≤ n) : False := by linarith

theorem activityFour (u v w n m : F) (total : u+v+w = 3)
    (edge : 5+u ≤ 7) (n0 : n+7 ≤ 7) (m0 : m+7 ≤ 7)
    (inactive : v ≤ n ∧ w ≤ m) : False := by
  linarith [inactive.1,inactive.2]

theorem cancellation (x h n t r : F) (moving : x ≠ 0)
    (positive : 0 < h) (e : n = 0)
    (tr : 0 ≤ t) (rr : 0 ≤ r)
    (identity : n*x-t*x = h*x+r*x) : False := by
  have eq : (n-t-h-r)*x = 0 := by linarith
  have no := (mul_eq_zero.mp eq).resolve_right moving
  linarith

theorem forcedStar (u x y p q : F) (old : u = 0) (limit : 2*x ≤ 5)
    (other : 0 ≤ y) (identity : q-p = 3-u-x+y) :
    1 ≤ 2*(q-p) := by linarith

theorem forcedPair (h k w z u v : F) (early : h ≤ 3) (late : 4 ≤ k)
    (balance : w+u+h = z+v+k) : z < w ∨ v < u := by
  by_contra! e
  linarith [e.1,e.2]
#print axioms iffBound
#print axioms lower
#print axioms cost
#print axioms project
#print axioms enough
#print axioms optimal
#print axioms total
#print axioms seven
#print axioms table
#print axioms activityThree
#print axioms activityFour
#print axioms cancellation
#print axioms forcedStar
#print axioms forcedPair
end SliceCost.Edits
