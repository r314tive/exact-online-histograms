import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Eliminating the three scalar variables in the one-index feasibility
test. All bounds below are inclusive, and the total is fixed.
-/
namespace Common.Intervals
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {a b c d e f g h j k l m n s t u v w x y z : F}

theorem splitTwo (ha : a ≤ b) (hc : c ≤ d) (lo : a+c ≤ s)
    (hi : s ≤ b+d) : ∃ t, a ≤ t ∧ t ≤ b ∧ c ≤ s-t ∧ s-t ≤ d := by
  refine ⟨max a (s-d), le_max_left _ _, max_le ha (by linarith), ?_, ?_⟩
  · have eq : max a (s-d) ≤ s-c := max_le (by linarith) (by linarith)
    linarith
  · linarith [le_max_right a (s-d)]

theorem three :
    (∃ x y z : F, a ≤ x ∧ x ≤ d ∧ b ≤ y ∧ y ≤ e ∧ c ≤ z ∧ z ≤ f ∧ x+y+z=s)
    ↔ a ≤ d ∧ b ≤ e ∧ c ≤ f ∧ a+b+c ≤ s ∧ s ≤ d+e+f := by
  constructor
  · rintro ⟨x,y,z,xa,xd,yb,ye,zc,zf,eq⟩
    refine ⟨xa.trans xd,yb.trans ye,zc.trans zf,?_,?_⟩ <;> linarith
  · rintro ⟨ha,hb,hc,lo,hi⟩
    obtain ⟨x,xa,xd,x0,x1⟩ := splitTwo (s:=s) ha (add_le_add hb hc)
      (by linarith) (by linarith)
    obtain ⟨y,yb,ye,y0,y1⟩ := splitTwo hb hc x0 x1
    exact ⟨x,y,s-x-y,xa,xd,yb,ye,y0,y1,by ring⟩

theorem clip :
    max a (s-d) ≤ min b (s-c) ↔
    a ≤ b ∧ c ≤ d ∧ a+c ≤ s ∧ s ≤ b+d := by
  rw [max_le_iff,le_min_iff,le_min_iff]
  constructor
  · rintro ⟨⟨q,r⟩,t,u⟩
    exact ⟨q,by linarith,by linarith,by linarith⟩
  · rintro ⟨q,r,t,u⟩
    exact ⟨⟨q,by linarith⟩,by linarith,by linarith⟩

theorem minimum :
    1 ≤ x+min a b+min c d ↔
    1 ≤ x+a+c ∧ 1 ≤ x+a+d ∧ 1 ≤ x+b+c ∧ 1 ≤ x+b+d := by
  constructor
  · intro l
    have := min_le_left a b
    have ab := min_le_right a b
    have cd := min_le_left c d
    have dc := min_le_right c d
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · rintro ⟨p,q,r,t⟩
    simp only [min_def]
    split_ifs <;> linarith

set_option maxHeartbeats 650000 in
theorem lower :
    max a (s-d)+max b (s-e)+max c (s-f) ≤ s ↔
    a+b+c ≤ s ∧ b+c ≤ d ∧ a+c ≤ e ∧ a+b ≤ f ∧
    s ≤ e+f-a ∧ s ≤ d+f-b ∧ s ≤ d+e-c ∧ 2*s ≤ d+e+f := by
  constructor
  · intro l
    have q := le_max_left a (s-d)
    have r := le_max_left b (s-e)
    have t := le_max_left c (s-f)
    have x := le_max_right a (s-d)
    have y := le_max_right b (s-e)
    have z := le_max_right c (s-f)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rintro ⟨p,q,r,t,x,y,z,w⟩
    simp only [max_def]
    split_ifs <;> linarith

set_option maxHeartbeats 650000 in
theorem upper :
    s ≤ min a (s-d)+min b (s-e)+min c (s-f) ↔
    s ≤ a+b+c ∧ d ≤ b+c ∧ e ≤ a+c ∧ f ≤ a+b ∧
    e+f-a ≤ s ∧ d+f-b ≤ s ∧ d+e-c ≤ s ∧ d+e+f ≤ 2*s := by
  constructor
  · intro l
    have q := min_le_left a (s-d)
    have r := min_le_left b (s-e)
    have t := min_le_left c (s-f)
    have x := min_le_right a (s-d)
    have y := min_le_right b (s-e)
    have z := min_le_right c (s-f)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rintro ⟨p,q,r,t,x,y,z,w⟩
    simp only [min_def]
    split_ifs <;> linarith

#print axioms splitTwo
#print axioms three
#print axioms clip
#print axioms minimum
#print axioms lower
#print axioms upper
end Common.Intervals
