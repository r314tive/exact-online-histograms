import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Order.Bounds.Basic
/-!
Scalar and order parts of the spread criterion. The use of IsGLB
and IsLUB avoids any numerical attainment hypothesis.
-/
namespace Common.Spread
open Set
variable {F Ω : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {p x y : Ω → F} {A : Set Ω}
variable {s t l m n d e r b j k h u v w z f g : F}

theorem endTriangle (hi : IsLUB (p '' A) s)
    (one : IsGLB (x '' A) l) (two : IsGLB (y '' A) m)
    (point : ∀ i ∈ A, x i + y i ≤ 2*(1-p i)) :
    l+m ≤ 2*(1-s) := by
  have hb : s ≤ 1 - (l+m)/2 := by
    apply hi.2
    rintro _ ⟨i,hi,rfl⟩
    have := one.1 (mem_image_of_mem x hi)
    have h2 := two.1 (mem_image_of_mem y hi)
    linarith [point i hi]
  linarith

theorem degree (hi : IsLUB (p '' A) s)
    (point : ∀ i ∈ A, 3/4 ≤ l+2*(1-p i)) : 3/4 ≤ l+2*(1-s) := by
  have hb : s ≤ 1-(3/4-l)/2 := by
    apply hi.2
    rintro _ ⟨i,hi,rfl⟩
    linarith [point i hi]
  linarith

theorem common (root : 1/4 ≤ l+b+g)
    (other : b+g ≤ 1-s) : 1/4 ≤ l+1-s := by linarith

theorem rootSum (h1 : 1/4 ≤ l+1-u) (h2 : 1/4 ≤ m+1-v)
    (h3 : 1/4 ≤ n+1-w) (hs : u+v+w=1+2*s) :
    3/4 ≤ l+m+n+2*(1-s) := by linarith

theorem bound (h1 : l+m ≤ 2*j) (h2 : l+n ≤ 2*k)
    (h3 : m+n ≤ 2*h) : l+m+n ≤ j+k+h := by linarith

theorem highD (a1 : m+n+r ≤ t) (a2 : l+n+r ≤ j)
    (a3 : l+m+r ≤ k) (a4 : l+m+n ≤ h)
    (hs : t+j+k+h ≤ 3/4) : 3/4 ≤ 1-(l+m+n+r) := by linarith

theorem threshold (cost : 1/4 ≤ l) (hs : l ≤ s-t)
    (degree : 3/4 ≤ l+2*t) : 1/2 ≤ s := by linarith

theorem atThreshold (cost : 1/4 ≤ l) (hs : l ≤ s-t)
    (degree : 3/4 ≤ l+2*t) (tied : s=1/2) :
    t=1/4 ∧ l=1/4 := by constructor <;> linarith

theorem allClaims (cost : 1/4 ≤ b+d+e) (ab : b ≤ l)
    (ad : d ≤ m) (ae : e ≤ n) (eq : l+m+n=1/4) :
    b=l ∧ d=m ∧ e=n := by refine ⟨?_,?_,?_⟩ <;> linarith

theorem boundary (h1 : l+m+n=1/4)
    (in1 : l ≤ 2*r) (in2 : m ≤ 2*u) (in3 : n ≤ 2*v)
    (a1 : u+v ≤ j) (a2 : r+v ≤ k) (a3 : r+u ≤ h)
    (tied : j+k+h=1/4) : r+u+v=1/8 := by linarith

theorem pair (one : 3/4 ≤ r+l+m+2*t)
    (two : 3/4 ≤ r+n+b+2*s)
    (tri1 : r+l+n ≤ 2*j) (tri2 : r+m+b ≤ 2*k) :
    3/4 ≤ t+s+j+k := by linarith

variable {a₁ a₂ a₃ a₄ x₀ : F}

theorem deviation (hs : s < 1/2)
    (hh : a₁+a₂+a₃+a₄ ≤ (224/69 : F)*s)
    (h1 : 0 ≤ a₂) (h2 : 0 ≤ a₃) (h3 : 0 ≤ a₄) :
    a₁ < 112/69 := by linarith

theorem forced (ha : r < 112/69) (hp : v ≤ r)
    (eq : v = 112/69+b+g+5/46*z-15/46*x₀)
    (hb : 0 ≤ b) (hg : 0 ≤ g) (hz : 0 ≤ z) : 0 < x₀ := by linarith

#print axioms endTriangle
#print axioms degree
#print axioms common
#print axioms rootSum
#print axioms bound
#print axioms highD
#print axioms threshold
#print axioms atThreshold
#print axioms allClaims
#print axioms boundary
#print axioms pair
#print axioms deviation
#print axioms forced
end Common.Spread
