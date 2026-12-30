import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Local conservation, skip accounting and the cost of the moving pair on X.
-/
namespace PlateauCost.Contact
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem line (a b c σ : F)
    (diag : 3*a-σ = b) (lineEq : b = c) (support : c = 0) :
    3*a = σ := by
  linarith

theorem single (U T R Ac Ak Y p sk sc sw E : F)
    (face : U-T+2+R = Ac+p-Y)
    (columnS : sc+sk = 9)
    (balance : R = sk+sw)
    (singleP : 3*p = sc)
    (loss : 3*E = 3*Ak+4*sk+3*sw+3*Y) :
    U-T+E = Ac+Ak+1 := by
  linarith

theorem joint (U T V Z E G Ac Ak Bc Bk : F)
    (left : U-T+E = Ac+Ak+1) (right : V-Z+G = Bc+Bk+1)
    (columnP : Ac+Ak+Bc+Bk = 9) :
    U-T+V-Z+E+G = 11 := by
  linarith

theorem lost (E Ak sk sw Y : F)
    (loss : 3*E = 3*Ak+4*sk+3*sw+3*Y)
    (p : 0 ≤ Ak) (k : 0 ≤ sk) (w : 0 ≤ sw) (y : 0 ≤ Y) :
    Ak+sk+sw+Y ≤ E ∧ 0 ≤ E ∧ (E = 0 → Ak = 0 ∧ sk = 0 ∧ sw = 0 ∧ Y = 0) := by
  refine ⟨?_,?_,?_⟩
  · linarith
  · linarith
  · intro eq
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem supplier (d sr u U T sq s S Y y A : F)
    (row : d = s+u+2+y)
    (includeS : s ≤ sr) (includeP : u ≤ U)
    (mass : y ≤ 3-A)
    (init : A = T+sq)
    (reserve : S = sr-sq)
    (bound : Y = U-T) : d-5-Y ≤ S := by
  linarith

theorem root (d sr u T sq s S y A : F)
    (row : d = s+u+2+y)
    (includeS : s ≤ sr) (centre : u+2 ≤ T)
    (mass : y ≤ 3-A)
    (init : A = T+sq)
    (reserve : S = sr-sq) : d-3 ≤ S := by
  linarith

theorem skip (sr sj sk dr dj dk E G j k : F)
    (rootS : dr-3 ≤ sr)
    (left : dj-5-j ≤ sj)
    (right : dk-5-k ≤ sk)
    (cost : j+k+E+G = 11) :
    dr+dj+dk-24+E+G ≤ sr+sj+sk := by
  linarith

theorem available (S d E X Y p : F)
    (loss : d-24+E ≤ S)
    (share : S+p = 18)
    (prepared : Y ≤ p)
    (pair : X+Y = 6) :
    d+E ≤ 36+X := by
  linarith

theorem compare (x y v w A B Δ T U : F)
    (first : A*x+B*y ≤ T)
    (next : A*(v-Δ)+B*(w+Δ) ≤ U) :
    A*(x+v-Δ)+B*(y+w+Δ) ≤ T+U := by
  linarith

theorem transverse (A B l r Δ U P τ : F)
    (a : 0 ≤ A) (b : 0 ≤ B)
    (gain : 0 ≤ Δ) (small : Δ ≤ 2*(1+τ))
    (large : 34*(1+τ) ≤ 5*l) (other : 0 ≤ r)
    (old : A*(l-Δ)+B*(r+Δ) ≤ U)
    (new : P = A*l+B*r) : 12*P ≤ 17*U := by
  linarith [mul_nonneg a (show 0 ≤ 5*l-17*Δ by linarith),
    mul_nonneg b gain, mul_nonneg b other]

theorem charge (P U τ : F) (hp : 12*P ≤ 17*U) (hu : U ≤ 2*τ) :
    6*P ≤ 17*τ := by
  linarith

theorem reserve (v τ x w d Q E : F)
    (room : x*(1+v)+E ≤ 12-d-Q)
    (hE : 0 ≤ E) (hw : w = 12-d-Q)
    (hx : 0 ≤ x) (ht : 0 ≤ τ) (ht1 : τ ≤ 1) (hv : -τ ≤ 2*v) :
    x ≤ w*(1+τ) := by
  have b : 1 ≤ (1+v)*(1+τ) := by
    linarith [mul_nonneg (show 0 ≤ τ+2*v by linarith) (show 0 ≤ 1+τ by linarith),
      mul_nonneg ht (show 0 ≤ 1-τ by linarith)]
  linarith [mul_le_mul_of_nonneg_left b hx,
    mul_le_mul_of_nonneg_right (show x*(1+v) ≤ w by linarith)
      (show 0 ≤ 1+τ by linarith)]

theorem prep (D d τ w a x l : F)
    (hD : 103 ≤ 10*D) (hd : 5*D ≤ 6*d) (ht : 0 ≤ τ)
    (room : w ≤ 12-d) (bound : x ≤ w*(1+τ))
    (rate : D*(1+τ) ≤ a) (defn : l = a-x) :
    34*(1+τ) ≤ 5*l := by
  linarith [mul_le_mul_of_nonneg_right
    (show 34 ≤ 5*(D-w) by linarith) (show 0 ≤ 1+τ by linarith)]

#print axioms line
#print axioms single
#print axioms joint
#print axioms lost
#print axioms supplier
#print axioms root
#print axioms skip
#print axioms available
#print axioms compare
#print axioms transverse
#print axioms charge
#print axioms reserve
#print axioms prep
end PlateauCost.Contact
