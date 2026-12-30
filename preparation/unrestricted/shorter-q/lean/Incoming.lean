import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Obstruction from the incoming row at width 188.
D is twice reciprocal sensitivity, d is the available mass, e is excess,
l is the additional oscillation, t the root saving and B the two
preparations on the distinguished supplier at its own vertex.
The sampler reduction and the structural identities are hypotheses.
Every inequality is cleared of variable denominators.
-/
namespace SliceCost.Incoming
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem threeEvents (t a h l v B : F)
    (low : t+a+h-2*l-2*v*(1+l) ≤ B)
    (high : B ≤ 2*h-2*t) : 4*t+2*a-4*l-4*v*(1+l) ≤ B := by
  linarith

theorem columns (a B b H K u w g j : F)
    (sum : H+K=7-u-w) (difference : H-K=w+g-b-j)
    (root : u ≤ 1-B+b) (fixed : 0 ≤ g) (other : j ≤ a) :
    6+B-2*b-a ≤ 2*H := by
  linarith

theorem row (D l x H T S B u b a t v V : F)
    (first : D*(1+l)-x ≤ V)
    (volume : V=11-H+(T-2)+S)
    (column : 6+B-2*b-a ≤ 2*H)
    (incoming : 4*t+2*a-4*l-4*v*(1+l) ≤ B)
    (diagonal : b+(T-2)+S+u+a ≤ 2*l) :
    2*(D*(1+l)-x) ≤ 16-4*t+8*l+4*v*(1+l)-3*a-2*u := by
  linarith

theorem accounting (D l x S Z u a t v e : F)
    (hD : 4 ≤ D)
    (vol : 2*(D*(1+l)-x) ≤ 16-4*t+8*l+4*v*(1+l)-3*a-2*u)
    (skip : 2*(x*(1+v)+S+Z) ≤ 24-D*(2-t))
    (events : 3*t+2*a ≤ e+2*l+2*v*(1+l)) :
    6*(2*D-20) ≤ (D-4)*e+(16-4*D)*l+
      (2*(D+2)*(1+l)-6*x)*v-(2*D+1)*a-6*(u+S+Z) := by
  have p := mul_le_mul_of_nonneg_left events (sub_nonneg.mpr hD)
  linarith

theorem gain (D l x v u : F) (hD : 4 < D) (hl : 0 ≤ l)
    (hu : 0 ≤ u) (coef : 3*x < (D+2)*(1+l))
    (charge : 0 < v → v*((D-2)*(1+l)-x) ≤ u) :
    (2*(D+2)*(1+l)-6*x)*v ≤ 6*u ∧
    ((2*(D+2)*(1+l)-6*x)*v=6*u → v=0 ∧ u=0) := by
  rcases lt_trichotomy v 0 with hv|hv|hv
  · have neg := mul_neg_of_pos_of_neg (sub_pos.mpr coef) hv
    exact ⟨by linarith, by intro eq; exfalso; linarith⟩
  · subst v
    exact ⟨by linarith, fun eq => ⟨rfl, by linarith⟩⟩
  · have p := mul_pos (mul_pos (sub_pos.mpr hD) (show 0 < 1+l by linarith)) hv
    have q := charge hv
    exact ⟨by linarith, by intro eq; exfalso; linarith⟩

theorem polynomial (D d e : F) (hD : 0 < D) (par : 2*d=D*(2+e))
    (cost : 6*(2*D-20) ≤ (D-4)*e) :
    7*D^2-(d+64)*D+4*d ≤ 0 ∧
    (7*D^2-(d+64)*D+4*d=0 → 6*(2*D-20)=(D-4)*e) := by
  have eq := congrArg (fun z : F => z*(D-4)) par
  dsimp only at eq
  have prod := mul_le_mul_of_nonneg_right cost (le_of_lt hD)
  constructor
  · linarith
  · intro p
    apply mul_right_cancel₀ (ne_of_gt hD)
    linarith

theorem obstruction (D d e l x v u S Z a t : F)
    (hD : 4 < D) (par : 2*d=D*(2+e))
    (hl : 0 ≤ l) (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hs : 0 ≤ S) (hz : 0 ≤ Z)
    (coef : 3*x < (D+2)*(1+l))
    (charge : 0 < v → v*((D-2)*(1+l)-x) ≤ u)
    (vol : 2*(D*(1+l)-x) ≤ 16-4*t+8*l+4*v*(1+l)-3*a-2*u)
    (skip : 2*(x*(1+v)+S+Z) ≤ 24-D*(2-t))
    (events : 3*t+2*a ≤ e+2*l+2*v*(1+l)) :
    7*D^2-(d+64)*D+4*d ≤ 0 ∧
    (7*D^2-(d+64)*D+4*d=0 →
      l=0 ∧ v=0 ∧ u=0 ∧ a=0 ∧ S=0 ∧ Z=0 ∧ 3*t=e ∧ 2*x=24-D*(2-t)) := by
  have p := accounting D l x S Z u a t v e (le_of_lt hD) vol skip events
  obtain ⟨q,qt⟩ := gain D l x v u hD hl hu coef charge
  have ln := mul_nonneg (sub_nonneg.mpr (le_of_lt hD)) hl
  have dn : 0 < D := by linarith
  have an := mul_nonneg (le_of_lt dn) ha
  have upper : 6*(2*D-20) ≤ (D-4)*e := by linarith
  obtain ⟨poly,peq⟩ := polynomial D d e dn par upper
  refine ⟨poly, fun sharp => ?_⟩
  have eq := peq sharp
  obtain ⟨vv,uu⟩ := qt (by linarith)
  have ll : l=0 := by
    have wz : (D-4)*l=0 := by linarith
    exact (mul_eq_zero.mp wz).resolve_left (ne_of_gt (sub_pos.mpr hD))
  have aa : a=0 := by linarith
  have zz : Z=0 := by linarith
  have ss : S=0 := by linarith
  refine ⟨ll,vv,uu,aa,ss,zz,?_⟩
  rw [ll,vv,aa] at events
  rw [ll,vv,aa,uu] at vol
  rw [vv,zz,ss] at skip
  have w : (D-4)*(3*t-e)=0 := by
    have h := mul_le_mul_of_nonneg_left events (sub_nonneg.mpr (le_of_lt hD))
    linarith
  have wt := sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left (ne_of_gt (sub_pos.mpr hD)))
  refine ⟨wt,?_⟩
  rw [← wt] at eq
  linarith

theorem affine (d D : F) (line : 404*D=191*d+2025) :
    404^2*(7*D^2-(d+64)*D+4*d)=3*(59401*d^2+103706*d-7884675) := by
  have eq := congrArg (fun z : F => z*(7*(404*D+191*d+2025)-404*(d+64))) line
  dsimp only at eq
  linarith only [eq]

theorem discriminant (d D : F) (curve : 7*D^2-(d+64)*D+4*d=0) :
    (14*D-d-64)^2=d^2+16*d+4096 := by
  linarith

theorem contact (d D : F) (curve : 7*D^2-(d+64)*D+4*d=0) :
    (D-4)*(116-8*D-3*d)= -29*D^2+340*D-464 := by
  linarith

theorem endpoint (d D e : F) (curve : 7*D^2-(d+64)*D+4*d=0)
    (par : 2*d=D*(2+e)) (hD : 0 < D) : (D-4)*(12-e)=72 := by
  have h := congrArg (fun z : F => (D-4)*z) par
  dsimp only at h
  apply mul_right_cancel₀ (ne_of_gt hD)
  linarith

#print axioms threeEvents
#print axioms columns
#print axioms row
#print axioms accounting
#print axioms gain
#print axioms polynomial
#print axioms obstruction
#print axioms affine
#print axioms discriminant
#print axioms contact
#print axioms endpoint
end SliceCost.Incoming
