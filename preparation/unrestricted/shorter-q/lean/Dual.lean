import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Two kinds of observable events. The repeated-symbol events at three
different choices of letter are distinct tests. The last two tests sum
two observations on a common comparison vertex, allowing a moving skip.
-/
namespace SliceCost.Dual
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem three (ell x y z u v w : F)
    (room : x+y+z ≤ 1) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (w0 : 0 ≤ w)
    (one : 2+u-x ≤ ell) (two : 2+v-y ≤ ell) (three : 2+w-z ≤ ell) :
    5 ≤ 3*ell ∧ (3*ell = 5 → 3*x = 1 ∧ 3*y = 1 ∧ 3*z = 1 ∧ u+v+w = 0) := by
  refine ⟨by linarith, fun h => ?_⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem two (ell d x y a b s t : F)
    (start : d-3 ≤ s) (stop : t ≤ 9)
    (finalMass : t+a+b ≤ d-2)
    (first : 2-ell ≤ x) (second : 2-ell ≤ y)
    (obs : 2+s+x-t-a ≤ ell) (obs' : 2+s+y-t-b ≤ ell) :
    d ≤ 5+4*ell ∧ (d = 5+4*ell → s=d-3 ∧ t=9 ∧ t+a+b=d-2) := by
  refine ⟨by linarith, fun h => ?_⟩
  exact ⟨by linarith, by linarith, by linarith⟩

theorem limit (d L : F) (hp : 0 < d)
    (repeated : 5 ≤ 3*(d*L)) (skip : d ≤ 5+4*(d*L)) :
    1 ≤ 7*L ∧ (7*L = 1 → 3*d = 35) := by
  have h : d ≤ 7*(d*L) := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith
  · intro eq
    linarith [congrArg (fun z : F => d*z) eq]

theorem envelope (d r L b : F)
    (nn : 0 ≤ L) (hp : 0 < r) (cap : r ≤ d)
    (one : 5 ≤ 3*(r*L)) (two_obs : r ≤ 5+4*(r*L))
    (room : b ≤ 3*d-12) (pair : 6-b ≤ 2*(d*L)) :
    18-3*d ≤ 2*(d*L) ∧ 5 ≤ 3*(d*L) ∧ 1 ≤ 7*L := by
  refine ⟨by linarith,?_,(limit r L hp one two_obs).1⟩
  linarith [mul_le_mul_of_nonneg_right cap nn]

theorem switch (d : F) :
    (10 ≤ 3*(18-3*d) ↔ 9*d ≤ 44) ∧ (35 ≤ 3*d ↔ 5/3 ≤ d/7) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem pulse (B x t : F) (above : 9 ≤ 310*B) (ht : 0 ≤ t)
    (lower : 0 ≤ x) (upper : x ≤ (B-1/36)*t) :
    (1/36)*t+x ≤ B*t ∧ (1/60)*t+(3/5)*x ≤ B*t := by
  have h : 0 ≤ B*t := mul_nonneg (by linarith) ht
  exact ⟨by linarith, by linarith⟩
#print axioms three
#print axioms two
#print axioms limit
#print axioms envelope
#print axioms switch
#print axioms pulse
end SliceCost.Dual
