import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith

/-! Consequences of the tight inequalities on data and of the three-step cycle.
    The premises supplying the equalities are mathematical or finite checks.
-/
namespace Responses.Information
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {s z a b c d t u v w x y i j k l : F}

theorem difference (ab : s-a+b+t=0) (ba : s-c+d+t=0) : a+d=c+b := by
  linarith

theorem opposite (total : s=a+b+c+d) (ab : s-a-b+z+t=0)
    (cd : s-c-d+z+u=0) (complements : t+u=0) : s+2*z=0 := by
  linarith

theorem localKernel (osc : a+b=0) (triangle : 2*s+a+2*b=0) :
    a=2*s ∧ b= -(2*s) := by constructor <;> linarith

theorem fixed (total : s=a+b+c+d) (ha : a=2*s) (hb : b=2*s)
    (hc : c=2*s) (hd : d=2*s) : s=0 := by linarith

theorem coordinate (base : s-a+b+t=0) (hs : s=0) (ha : a=0) (hb : b=0) :
    t=0 := by linarith

theorem transcript (atA : 2*x=2*a+s ∧ 2*y=2*b+s ∧ 2*u=2*c+s ∧ 2*v=2*d+s)
    (atX : 2*x-2*y-u+2*v-2*a+b+c-2*d=0) : s=2*b := by
  rcases atA with ⟨_,_,_,_⟩
  linarith

theorem firstQuery (total : s=a+b+c+d)
    (ha : s=2*a) (hb : s=2*b) (hc : s=2*c) (hd : s=2*d) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem cap (common : x ≤ 3) (free : 2*y ≤ 3) (mass : t=x+y) :
    2*t ≤ 9 := by linarith

theorem cycle (ht : 0 < t) (hk : 0 ≤ k) (hm : 0 < w) (hcap : 2*w ≤ 9)
    (xy : y-x+4*t/w ≤ k*t) (yz : z-y ≤ k*t) (zx : x-z+4*t/w ≤ k*t) :
    16 ≤ 27*k := by
  have hh : 8*t/w ≤ 3*(k*t) := by
    have A : 8*t/w = 4*t/w+4*t/w := by
      rw [← add_div]
      congr 1
      linarith
    linarith
  have hc := (div_le_iff₀ hm).mp hh
  have h := mul_le_mul_of_nonneg_left hcap (mul_nonneg hk ht.le)
  apply le_of_mul_le_mul_right _ ht
  linarith

#print axioms difference
#print axioms opposite
#print axioms localKernel
#print axioms fixed
#print axioms coordinate
#print axioms transcript
#print axioms firstQuery
#print axioms cap
#print axioms cycle
end Responses.Information
