import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Local cone tests and endpoint arithmetic on an arbitrary ordered field.
One uses the nonnegative L-weights; signed relations are not assumed
to preserve positivity.
-/
namespace Common.Local
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {a b d e h c₁ c₂ s x y t u v w z m : F}

omit [IsStrictOrderedRing F] in
/-- Two equal loads and a strictly positive use fix the multiplier. -/
theorem equalMultiplier (hy : 0 < y)
    (r : x=c₁*y) (q : x=c₂*y) : c₁=c₂ :=
  mul_right_cancel₀ hy.ne' (r.symm.trans q)

/-- Strict dominance at a witness, hence on the entire positive support. -/
theorem dominates (hs : 0 < s) (ht : 0 < t)
    (first : a+x=c₁*s) (second : x=c₂*s) (ha : 0 < a)
    (ld : d+y=c₁*t) (le : e+y=c₂*t) (he : 0 ≤ e) : 0 < d := by
  have cmp : c₂ < c₁ := lt_of_mul_lt_mul_right (by linarith) hs.le
  have := mul_lt_mul_of_pos_right cmp ht
  linarith

theorem affineUse (ha : 0 < a) (hh : h ≤ 0 ∨ 1 < h)
    (hs : 0 ≤ s) (ht : s ≤ 2)
    (eq : 2*h-s=(3*a-2*b)*(1-h)) : 3*a ≤ 2*b ∧ 0 < b := by
  have bound : 3*a ≤ 2*b := by
    by_contra hn
    have H : 0 < 3*a-2*b := by linarith
    rcases hh with l|r
    · have hpos : 0 < 1-h := by linarith
      have := mul_pos H hpos
      linarith
    · have hneg : 1-h < 0 := by linarith
      have := mul_neg_of_pos_of_neg H hneg
      linarith
  exact ⟨bound,by linarith⟩

theorem positiveOnUnion (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hu : 0 < y+2/3*x) : 0 < a*x+b*y := by
  rcases hx.eq_or_lt with h|h
  · rw [← h] at hu ⊢
    simpa using mul_pos hb (show 0 < y by linarith)
  · exact add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le hy)

/-- If two full stars cancel along their common edge, positive loads on
their private E rows cannot belong to a common nonnegative ray. -/
theorem noCancellation (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hh : 0 ≤ h) (hs : 0 ≤ s)
    (eq : u*a+v*b=0) (first : u*x=z*h) (second : v*y=z*s) :
    u=0 ∧ v=0 := by
  rcases le_total 0 z with hp|hn
  · have u0 : 0 ≤ u := nonneg_of_mul_nonneg_left (first.symm ▸ mul_nonneg hp hh) hx
    have v0 : 0 ≤ v := nonneg_of_mul_nonneg_left (second.symm ▸ mul_nonneg hp hs) hy
    have pu := mul_nonneg u0 ha.le
    have pv := mul_nonneg v0 hb.le
    exact ⟨(mul_eq_zero.mp (show u*a=0 by linarith)).resolve_right ha.ne',
      (mul_eq_zero.mp (show v*b=0 by linarith)).resolve_right hb.ne'⟩
  · have u0 : u ≤ 0 := nonpos_of_mul_nonpos_left
      (first.symm ▸ mul_nonpos_of_nonpos_of_nonneg hn hh) hx
    have v0 : v ≤ 0 := nonpos_of_mul_nonpos_left
      (second.symm ▸ mul_nonpos_of_nonpos_of_nonneg hn hs) hy
    have pu := mul_nonpos_of_nonpos_of_nonneg u0 ha.le
    have pv := mul_nonpos_of_nonpos_of_nonneg v0 hb.le
    exact ⟨(mul_eq_zero.mp (show u*a=0 by linarith)).resolve_right ha.ne',
      (mul_eq_zero.mp (show v*b=0 by linarith)).resolve_right hb.ne'⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem twoAxes (px : x ≠ 0) (py : y ≠ 0)
    (u1 : x=a*t) (u2 : 0=a*w) (v2 : y=b*w) : False := by
  have aw : a=0 ∨ w=0 := mul_eq_zero.mp u2.symm
  rcases aw with h|h
  · simp [h] at u1
    exact px u1
  · simp [h] at v2
    exact py v2

#print axioms equalMultiplier
#print axioms dominates
#print axioms affineUse
#print axioms positiveOnUnion
#print axioms noCancellation
#print axioms twoAxes
end Common.Local
