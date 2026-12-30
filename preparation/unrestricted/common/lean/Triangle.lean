import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Physical and split edge coordinates.  These lemmas use a line in
a quotient by specifying a spanning family and one extra generator.
-/
namespace Common.Triangle
variable {F I J : Type*} [Field F]

theorem codimOne {k : I} (v : I → F) (R : J → I → F)
    (miss : ∀ j, R j k = 0) (hit : v k = 1) (u : I → F)
    (z : u k = 0) (a : F) (j : J) (span : ∀ i, u i = a*v i+R j i) :
    ∀ i, u i = R j i := by
  have eq := span k
  rw [z, hit, miss, mul_one, add_zero] at eq
  intro i
  rw [span, ← eq, zero_mul, zero_add]

theorem twoCoordinates {k l : I} (v u : I → F) (R : J → I → F)
    (miss : ∀ j, R j k = 0) (missing : ∀ j, R j l = 0)
    (hit : v k = 1) (zero : u k = 0) (other : u l = 1) :
    ¬ ∃ (a : F) (j : J), ∀ i, u i = a*v i+R j i := by
  rintro ⟨a,j,span⟩
  have h := codimOne v R miss hit u zero a j span l
  rw [other, missing] at h
  exact one_ne_zero h

variable [LinearOrder F] [IsStrictOrderedRing F]
variable {a b c d e f x y t u : F}

theorem oneEnd (ha : a ≤ 1) (sum : a+b=1) (pick : a+x*b=0) : 0 < b := by
  by_contra hn
  have h : b=0 := by linarith
  rw [h] at pick
  simp only [mul_zero,add_zero] at pick
  linarith

theorem flipSign (ha : 0 < a) (hb : 0 < b) (pick : a+x*b=0) : x < 0 := by
  by_contra hn
  have hx : 0 ≤ x := le_of_not_gt hn
  have := mul_nonneg hx hb.le
  linarith

theorem lastEdge (hx : x < 0) (hy : y < 0) (he : e ≤ 1) (hf : f ≤ 1)
    (sum : e+f=1) : x*e + y*f < 0 := by
  have e0 : 0 ≤ e := by linarith
  have f0 : 0 ≤ f := by linarith
  by_cases zero : e=0
  · have one : f=1 := by linarith
    simpa [zero,one] using (show x*0 + y*1 < 0 by simpa using hy)
  · have ep := lt_of_le_of_ne e0 (Ne.symm zero)
    exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hx ep)
      (mul_nonpos_of_nonpos_of_nonneg hy.le f0)

/-- Three unit witnesses on the edges at a missing centre.
The first vanishes on all three remote edges. For the other two
only the vanishing on one remote edge apiece is used. -/
theorem impossible (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (he : e ≤ 1) (hf : f ≤ 1) (ab : a+b=1) (cd : c+d=1) (ef : e+f=1)
    (p : a+x*b=0) (q : c+y*d=0) (r : x*e+y*f=0)
    (s : t*a+b=0) (w : u*c+d=0) : False := by
  have ap : 0 < a := oneEnd hb (by linarith) (x:=t) (by linarith)
  have cp : 0 < c := oneEnd hd (by linarith) (x:=u) (by linarith)
  have xn := flipSign ap (oneEnd ha ab p) p
  have yn := flipSign cp (oneEnd hc cd q) q
  exact (lastEdge xn yn he hf ef).ne r

#print axioms codimOne
#print axioms twoCoordinates
#print axioms oneEnd
#print axioms flipSign
#print axioms lastEdge
#print axioms impossible
end Common.Triangle
