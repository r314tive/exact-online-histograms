import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Observed event bounds on a terminal label. The sampler-specific inputs
include a fixed skip on D_i and the indicated changes of the residual
reading mass. The real inequalities have no smoothness hypothesis.
-/
namespace SliceCost.Event
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem difference (s₁ s₂ p₁ p₂ a₁ a₂ y₁ y₂ : F)
    (fixedSkip : s₁ = s₂) (prep : p₁-p₂ = a₁-a₂)
    (left : y₁ = s₁+p₁+2) (right : y₂ = s₂+p₂) :
    y₁-y₂ = 2+a₁-a₂ := by linarith

theorem drop (r r' t t' k k' : F)
    (same : r+t+k = r'+t'+k') (edge : t'=t+2)
    (zero : k=0) (zero' : k'=0) : r-r'=2 := by linarith

theorem purePair (L d D x y : F) (hl : 0 ≤ L)
    (loss : x-y=2) (obs : 2+x-y ≤ d*L) (cap : d ≤ D) :
    4 ≤ D*L := by
  linarith [mul_le_mul_of_nonneg_right cap hl]

theorem lowCentre (L D v w : F)
    (sum : v+w=2) (l : 2+v ≤ D*L) (r : 2+w ≤ D*L) :
    3 ≤ D*L ∧ (D*L ≤ 3 → v = 1 ∧ w = 1) := by
  refine ⟨by linarith,fun h => ⟨by linarith,by linarith⟩⟩

theorem constantEdge (L b c e x v z y w A B : F)
    (right : 6-b-c+e ≤ x)
    (bb : 2*b ≤ 5) (cc : 2*c ≤ 5) (ee : 0 ≤ e)
    (high : 1+x ≤ v) (next : 2*(v+z) ≤ 5)
    (part : y+z=2+w) (own : A ≤ w)
    (dropRow : y-A=B) (event : 2*(2+B) ≤ 9*L) :
    7 ≤ 9*L := by linarith

/-- Two directed observations in the triangle with the same comparison
vertex. The off-diagonal entries are not assumed symmetric. -/
theorem sumPair (b c e u v x y j k o p f g w : F)
    (s1 : b = u+x+o) (s2 : b = v+y+j)
    (t1 : c = k+f+p) (t2 : c = g+(2+e-j)+w) :
    (2+u-v)+(2+f-g) = 6+e+y+w-x-k-o-p := by linarith

theorem weakPair (a e f u v x y k o p w : F)
    (sum : u+v = 6+e+y+w-x-k-o-p)
    (ak : x ≤ a) (fk : k ≤ f) (eo : o ≤ e) (ep : p ≤ e)
    (ny : 0 ≤ y) (nw : 0 ≤ w) :
    6-(a+e+f) ≤ u+v := by linarith

theorem whole (D L a b c e f g u v : F)
    (cap1 : a+2 ≤ D) (cap2 : b+2 ≤ D) (cap3 : c+2 ≤ D)
    (slack : 6+e+f+g ≤ a+b+c)
    (pair : 6-(e+f+g) ≤ u+v)
    (obs1 : u ≤ D*L) (obs2 : v ≤ D*L) :
    18 ≤ (2*L+3)*D ∧
    ((2*L+3)*D = 18 → a = D-2 ∧ b = D-2 ∧ c = D-2 ∧ u = v) := by
  refine ⟨by linarith,fun q => ?_⟩
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem value189 (L : F) (bound : 18 ≤ (2*L+3)*4) :
    3 ≤ 4*L := by linarith

theorem value188 (L : F) (bound : 3 ≤ (9/2)*L ∨ 7 ≤ 9*L) :
    2 ≤ 3*L := by rcases bound with h|h <;> linarith
#print axioms difference
#print axioms drop
#print axioms purePair
#print axioms lowCentre
#print axioms constantEdge
#print axioms sumPair
#print axioms weakPair
#print axioms whole
#print axioms value189
#print axioms value188
end SliceCost.Event
