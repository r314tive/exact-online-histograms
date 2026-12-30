import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar consequences used in the block, clean-line, matching and fixed-law proofs.
Each premise is stated before the branch-specific substitutions.
-/
namespace ExactWidth.Geometry
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {a b c d t u v w x y j k s : F}

theorem third (pair : 2*(a+b) ≥ c) (other : 2*(b+c) ≥ a) : 0 ≤ a+2*b := by
  linarith

theorem pairPivot (ab : 168 ≤ a+b) (ac : 168 ≤ a+c) (ha : a ≤ 0) :
    0 < b ∧ 0 < c := by constructor <;> linarith

theorem neutral (pos : 0 ≤ t) (mass : t+s ≥ 896/45)
    (coef : x = t - 3*s) (ht : t=0) : x < 0 ∧ 0 ≤ t := by
  constructor <;> linarith

theorem cannotVanish (fee : 0 ≤ s) (mass : t+s ≥ 896/45)
    (coef : x = t-3*s) (ht : 0 ≤ t) (hu : 0 < u) (small : u < 1)
    (mix : t = u*x) : False := by
  have a : u*x ≤ u*t := mul_le_mul_of_nonneg_left (by linarith) hu.le
  have b : t=0 := by
    by_contra hn
    have := mul_lt_mul_of_pos_right small (lt_of_le_of_ne ht (Ne.symm hn))
    linarith
  have e := (neutral ht mass coef b).1
  have := mul_neg_of_pos_of_neg hu e
  linarith

theorem crossing (pos : 0 < s) (small : u < 1) (mark : -s ≥ -(u*s)) :
    False := by
  have := mul_lt_mul_of_pos_right small pos
  linarith

theorem differentEdges (pos : 0 ≤ t) (pair : 168 + 5*t ≤ a+b)
    (cell : 3*x = 336 + t - a) (supplier : 336 ≤ 3*x) : a ≠ b := by
  intro eq
  linarith

theorem localNonzero (pos : 0 ≤ t) (pair : 168 + 5*t ≤ a+b)
    (lo : -t ≤ x) (hi : -t ≤ y) : 0 < a+x ∨ 0 < b+y := by
  by_cases h : 0 < a+x
  · exact Or.inl h
  · right
    linarith

theorem reciprocal (ht : 0 ≤ t) (tu : t*u=1) (u1 : u ≤ 1) : 1 ≤ t := by
  have := mul_le_mul_of_nonneg_left u1 ht
  linarith

theorem triangle (edge : x+y=1) (x1 : x ≤ 1) (y1 : y ≤ 1)
    (coef : x*u=1) (coef' : y*v=1) (u1 : u ≤ 1) (v1 : v ≤ 1) : False := by
  have a := reciprocal (show 0 ≤ x by linarith) coef u1
  have b := reciprocal (show 0 ≤ y by linarith) coef' v1
  linarith

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem pin (unit : a+b=1) (joined : w=a*x+b*y) (same : x=y) : w=x := by
  rw [joined, ← same, ← add_mul, unit, one_mul]

theorem outside (unit : a+b=1) (joined : w=a*x+b*y) (same : x=y)
    (empty : w=0) (neg : x<0) : False := by
  have := pin unit joined same
  linarith

theorem firstMatching (nonneg : 0 ≤ s) (eq : 0 = 92*(a+b+c+d) + s + 4*336) :
    a<0 ∨ b<0 ∨ c<0 ∨ d<0 := by
  by_contra! h
  obtain ⟨_,_,_,_⟩ := h
  linarith

theorem secondMatching (nonneg : 0 ≤ s) (eq : 230*(a+b)+s= -672) :
    a<0 ∨ b<0 := by
  by_contra! h
  obtain ⟨_,_⟩ := h
  linarith

theorem skipForced (pos : 0 ≤ a) (neg : 3*a-2*b < 0) : 0 < b := by linarith

theorem incompatible (stop continue_ : F) (e : stop = 2/7) (h : continue_ = 0) :
    stop ≠ continue_ := by intro hh; linarith

theorem shifted : (3: F)/28 - 71/672 = 1/672 := by linarith

theorem projection (sum : a+b+c+d=1) :
    a-b+3*c-3*d=2*(2*a+b+3*c)-3 ∧ a+5*b-11*c+5*d=5-4*(a+4*c) := by
  constructor <;> linarith

theorem projectionKernel (sum : a+b+c+d=0) :
    2*a+b+3*c=0 ∧ a+4*c=0 ↔ a= -4*c ∧ b=5*c ∧ d= -2*c := by
  constructor
  · rintro ⟨_,_⟩
    refine ⟨?_,?_,?_⟩ <;> linarith
  · rintro ⟨_,_,_⟩
    constructor <;> linarith

theorem constantWeight (x y : F) :
    x/69 + (8-y)/69 + (4-x+y)/69 = 4/23 := by linarith

theorem detect (x y a b : F) :
    x/69=a/69 ∧ (8-y)/69=(8-b)/69 ↔ x=a ∧ y=b := by
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem nonzeroPair (pos : 0 ≤ a) (pos' : 0 ≤ b) (mid : a+b=0) :
    a=0 ∧ b=0 := by constructor <;> linarith

#print axioms third
#print axioms pairPivot
#print axioms neutral
#print axioms cannotVanish
#print axioms crossing
#print axioms differentEdges
#print axioms localNonzero
#print axioms reciprocal
#print axioms triangle
#print axioms pin
#print axioms outside
#print axioms firstMatching
#print axioms secondMatching
#print axioms skipForced
#print axioms incompatible
#print axioms shifted
#print axioms projection
#print axioms projectionKernel
#print axioms constantWeight
#print axioms detect
#print axioms nonzeroPair
end ExactWidth.Geometry
