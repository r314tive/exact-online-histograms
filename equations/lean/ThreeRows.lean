import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace CubicGrid

/- Fixed-size underdetermined systems. Only scalar equations occur. -/

theorem nullOne (a b : ℝ) :
    ∃ x y : ℝ, ¬(x = 0 ∧ y = 0) ∧ a*x + b*y = 0 := by
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨1,0,by simp,by rw [h.1,h.2];ring⟩
  exact ⟨b,-a,fun e => h ⟨neg_eq_zero.mp e.2,e.1⟩,by ring⟩

theorem nullTwoPivot {a : ℝ} (ha : a ≠ 0) (b c d e f : ℝ) :
    ∃ x y z : ℝ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      a*x+b*y+c*z = 0 ∧ d*x+e*y+f*z = 0 := by
  obtain ⟨u,v,n,h⟩ := nullOne (a*e-d*b) (a*f-d*c)
  refine ⟨-b*u-c*v,a*u,a*v,?_,by ring,?_⟩
  · exact fun k => n ⟨(mul_eq_zero.mp k.2.1).resolve_left ha,(mul_eq_zero.mp k.2.2).resolve_left ha⟩
  · linear_combination h

theorem nullTwo (a b c d e f : ℝ) :
    ∃ x y z : ℝ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      a*x+b*y+c*z = 0 ∧ d*x+e*y+f*z = 0 := by
  by_cases h : a = 0
  · by_cases j : d = 0
    · exact ⟨1,0,0,by simp,by simp [h],by simp [j]⟩
    obtain ⟨x,y,z,n,p,q⟩ := nullTwoPivot j e f a b c
    exact ⟨x,y,z,n,q,p⟩
  exact nullTwoPivot h b c d e f

theorem nullThreePivot {a : ℝ} (ha : a ≠ 0) (b c d e f g h i j k l : ℝ) :
    ∃ x y z t : ℝ, ¬(x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0) ∧
      a*x+b*y+c*z+d*t = 0 ∧ e*x+f*y+g*z+h*t = 0 ∧ i*x+j*y+k*z+l*t = 0 := by
  obtain ⟨u,v,w,n,F,J⟩ :=
    nullTwo (a*f-e*b) (a*g-e*c) (a*h-e*d) (a*j-i*b) (a*k-i*c) (a*l-i*d)
  refine ⟨-b*u-c*v-d*w,a*u,a*v,a*w,?_,by ring,?_,?_⟩
  · intro s
    exact n ⟨(mul_eq_zero.mp s.2.1).resolve_left ha,(mul_eq_zero.mp s.2.2.1).resolve_left ha,
      (mul_eq_zero.mp s.2.2.2).resolve_left ha⟩
  · linear_combination F
  · linear_combination J

theorem nullThree (a b c d e f g h i j k l : ℝ) :
    ∃ x y z t : ℝ, ¬(x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0) ∧
      a*x+b*y+c*z+d*t = 0 ∧ e*x+f*y+g*z+h*t = 0 ∧ i*x+j*y+k*z+l*t = 0 := by
  by_cases r : a = 0
  · by_cases s : e = 0
    · by_cases u : i = 0
      · exact ⟨1,0,0,0,by simp,by simp [r],by simp [s],by simp [u]⟩
      obtain ⟨x,y,z,t,n,P,Q,R⟩ := nullThreePivot u j k l a b c d e f g h
      exact ⟨x,y,z,t,n,Q,R,P⟩
    obtain ⟨x,y,z,t,n,P,Q,R⟩ := nullThreePivot s f g h a b c d i j k l
    exact ⟨x,y,z,t,n,Q,P,R⟩
  exact nullThreePivot r b c d e f g h i j k l

end CubicGrid
