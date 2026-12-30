import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Real convex hull of feasible integer *caps*. The five vertices are the
cost triples of fixed19, a coarsening of three16, one18, three16 and
seven14, respectively. No convex combination of machines is presumed.
-/
namespace SliceCost.Hull

theorem lattice (s b p : Nat) :
    (14 ≤ p ∧ 18 ≤ p+s ∧ 17 ≤ p+b ∧ 18 ≤ p+2*b ∧ 19 ≤ p+s+b) ↔
    (if b = 0 then max (19 - s) 18 else max 14 (max (18 - s) (17 - b))) ≤ p := by
  split <;> omega

theorem projection (k p : Nat) :
    (∃ s b : Nat, s+b ≤ k ∧ 14 ≤ p ∧ 18 ≤ p+s ∧ 17 ≤ p+b ∧
        18 ≤ p+2*b ∧ 19 ≤ p+s+b) ↔
    (14 ≤ p ∧ 19 ≤ p+k ∧ 35 ≤ 2*p+k) := by
  constructor
  · rintro ⟨s,b,h⟩
    omega
  · intro h
    exact ⟨min 4 ((k+1)/2),min 3 (k/2),by omega⟩
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def cuts (s b p : F) : Prop :=
  0 ≤ s ∧ 0 ≤ b ∧ 14 ≤ p ∧ 18 ≤ p+s ∧ 17 ≤ p+b ∧ 18 ≤ p+2*b ∧ 19 ≤ p+s+b

def vertexMix (s b p : F) : Prop :=
  ∃ a c e f g : F, 0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧
    a+c+e+f+g=1 ∧ e+2*f+4*g ≤ s ∧ c+f+3*g ≤ b ∧
    19*a+18*c+18*e+16*f+14*g ≤ p

theorem planes (s b p : F) (h : vertexMix s b p) : cuts s b p := by
  obtain ⟨a,c,e,f,g,_,_,_,_,_,_,_,_,_⟩ := h
  unfold cuts
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem verts (s b p : F) (h : cuts s b p) : vertexMix s b p := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  by_cases a : p ≤ 16
  · refine ⟨0,0,0,(p-14)/2,(16-p)/2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  by_cases c : p ≤ 18
  · by_cases d : 1 ≤ b
    · refine ⟨0,1-(18-p)/2,0,(18-p)/2,0,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
    · refine ⟨0,b-(18-p)/2,1-b,(18-p)/2,0,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  by_cases e : p ≤ 19
  · by_cases f : 19-p ≤ s
    · refine ⟨p-18,0,19-p,0,0,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
    · refine ⟨p-18,19-p-s,s,0,0,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · refine ⟨1,0,0,0,0,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem exact (s b p : F) : cuts s b p ↔ vertexMix s b p :=
  ⟨verts s b p,planes s b p⟩

/-- Componentwise improvement at a merge cannot coexist with an
unchanged optimal loss and positive reach. -/
theorem merge (gap weight other : F)
    (pos : 0 < weight) (rest : 0 ≤ other)
    (concave : 0 ≤ gap) (optimal : weight*gap+other ≤ 0) : gap = 0 := by
  by_contra! h
  linarith [mul_pos pos (lt_of_le_of_ne concave (Ne.symm h))]
#print axioms lattice
#print axioms projection
#print axioms planes
#print axioms verts
#print axioms exact
#print axioms merge
end SliceCost.Hull
