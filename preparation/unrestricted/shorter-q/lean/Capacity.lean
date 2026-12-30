import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
The scalar part of the argument at a slice with fourteen changes.
All variables are in the units of the paper. These theorems do not
assume regular dependence on p or q. The lower bound at the N-row,
the support restrictions and the dimension counts are inputs.
-/
namespace SliceCost.Capacity
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem envelope (L m d c : F) (hl : 0 ≤ L)
    (probe : 3 ≤ 4*m*L) (mass : 2*m+2*d ≤ 75)
    (loss : c+2 ≤ d) : 3 ≤ (142-4*c)*L := by
  have t : 4*m ≤ 142-4*c := by linarith
  exact probe.trans (mul_le_mul_of_nonneg_right t hl)

theorem load (L d m : F) (a : F) (hl : 0 ≤ L)
    (probe : 3 ≤ 4*m*L) (mass : 2*m+2*d ≤ 75)
    (small : (150-4*a)*L < 3) : d < a := by
  by_contra! h
  have s : 4*m ≤ 150-4*a := by linarith
  linarith [mul_le_mul_of_nonneg_right s hl]

theorem below (L c a : F) (hl : 0 ≤ L) (bound : 3 ≤ (142-4*c)*L)
    (small : (142-4*a)*L < 3) : c < a := by
  by_contra! h
  have s : 142-4*c ≤ 142-4*a := by linarith
  linarith [mul_le_mul_of_nonneg_right s hl]

theorem triangle (a b c e f g h i j : F)
    (b0 : 0 ≤ e) (b1 : 0 ≤ f) (b2 : 0 ≤ g)
    (h0 : 0 ≤ h) (h1 : 0 ≤ i) (h2 : 0 ≤ j)
    (balance : a+b+c = 6+e+f+g+h+i+j) :
    6 ≤ a+b+c ∧ e ≤ a+b+c-6 ∧ h ≤ a+b+c-6 := by
  constructor
  · linarith
  constructor <;> linarith

theorem three (L a b c : F) (hl : 0 ≤ L)
    (ha : 3 ≤ (142-4*a)*L) (hb : 3 ≤ (142-4*b)*L)
    (hc : 3 ≤ (142-4*c)*L) (ht : 6 ≤ a+b+c) :
    3 ≤ 134*L := by
  linarith [mul_le_mul_of_nonneg_right ht hl]

theorem two (L a b c : F) (hl : 0 ≤ L)
    (hb : 3 ≤ (142-4*b)*L) (hc : 3 ≤ (142-4*c)*L)
    (ht : 6 ≤ a+b+c) (ha : a ≤ 1) :
    1 ≤ 44*L := by
  linarith [mul_le_mul_of_nonneg_right (show 5 ≤ b+c by linarith) hl]

theorem spread (a b c s t u v : F) (sum1 : a = s+t)
    (sum2 : s+u ≤ a+b+c-6) (cap : v ≤ 1)
    (matchAtBoth : ∃ w : F, 0 ≤ w ∧ t+w = u+v) : 5 ≤ b+c := by
  obtain ⟨w, hw, eq⟩ := matchAtBoth
  linarith

theorem forced (L b c : F) (hl : 0 ≤ L)
    (hb : 3 ≤ (142-4*b)*L) (hc : 3 ≤ (142-4*c)*L)
    (constantEdge : 5 ≤ b+c) : 1 ≤ 44*L := by
  linarith [mul_le_mul_of_nonneg_right constantEdge hl]

theorem complementary (a b : F)
    (a1 : a ≤ 1) (b3 : b ≤ 3)
    (opposite1 : 5 ≤ a+b) : False := by linarith

theorem saturate (a b c s u v w y z : F)
    (a1 : a ≤ 1) (b3 : b ≤ 3) (c3 : c ≤ 3)
    (bal : s ≤ a+b+c-6) (localSum : a = s+u)
    (vu : 0 ≤ v) (w1 : w ≤ 1) (yc : y ≤ 1)
    (osc : y-z ≤ a) (nz : 0 ≤ z)
    (gain : y+w = z+v+2) (low : u ≤ z) :
    a = 1 ∧ b = 3 ∧ c = 3 ∧ u = 0 ∧ v = 0 ∧ y = 1 ∧ w = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem price187 (L a b c s u v w y z : F)
    (hb : 3 ≤ (142-4*b)*L)
    (a1 : a ≤ 1) (b3 : b ≤ 3) (c3 : c ≤ 3)
    (bal : s ≤ a+b+c-6) (localSum : a = s+u)
    (vu : 0 ≤ v) (w1 : w ≤ 1) (yc : y ≤ 1)
    (osc : y-z ≤ a) (nz : 0 ≤ z)
    (gain : y+w = z+v+2) (low : u ≤ z) :
    3 ≤ 130*L := by
  obtain ⟨_,eqb,_⟩ :=
    saturate a b c s u v w y z a1 b3 c3 bal localSum vu w1 yc osc nz gain low
  rw [eqb] at hb
  linarith

theorem residual (a b c A u e : F)
    (budget : u ≤ 3-A-a+e) (slack : e ≤ a+b+c-6) :
    u ≤ b+c-3-A := by linarith

theorem at188 (a b c A u e : F)
    (budget : u ≤ 3-A-a+e) (slack : e ≤ a+b+c-6)
    (b0 : 2*b < 5) (c0 : 2*c < 5) (pos : 0 ≤ A) :
    u < 2 := by linarith [residual a b c A u e budget slack]

theorem at187 (a b c A u e : F)
    (budget : u ≤ 3-A-a+e) (slack : e ≤ a+b+c-6)
    (b0 : b ≤ 1) (c0 : c ≤ 3) (pos : 0 ≤ A) :
    u ≤ 1 := by linarith [residual a b c A u e budget slack]

theorem pivot (u s g q d f j : F)
    (split : s+g = 1) (g0 : 0 ≤ g) (q0 : 0 ≤ q)
    (delta : f+j = 3*u-(q+9*s))
    (loss : 2-d ≤ f) (small : 3*u+d < 11) :
    0 < g ∨ j < 0 := by
  rcases g0.eq_or_lt with h|h
  · right
    linarith
  · exact Or.inl h

theorem pivot188 (d u : F) (hd : 2*d < 9) (hu : u < 2) :
    3*u+d < 11 := by linarith

theorem pivot187 (d u : F) (hd : d < 8) (hu : u ≤ 1) :
    3*u+d < 11 := by linarith

theorem boundary (L a b c : F)
    (equality : 44*L = 1) (hb : 3 ≤ (142-4*b)*L)
    (hc : 3 ≤ (142-4*c)*L) (a1 : a ≤ 1) (ht : 6 ≤ a+b+c) :
    a = 1 ∧ 2*b = 5 ∧ 2*c = 5 := by
  refine ⟨?_,?_,?_⟩ <;> nlinarith [congrArg (fun x => b*x) equality,
    congrArg (fun x => c*x) equality]
#print axioms envelope
#print axioms load
#print axioms below
#print axioms triangle
#print axioms three
#print axioms two
#print axioms spread
#print axioms forced
#print axioms complementary
#print axioms saturate
#print axioms price187
#print axioms residual
#print axioms at188
#print axioms at187
#print axioms pivot
#print axioms pivot188
#print axioms pivot187
#print axioms boundary
end SliceCost.Capacity
