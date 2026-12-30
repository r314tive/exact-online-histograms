import Mathlib.Algebra.Order.Ring.Basic

/-!
Scalar census after paying the local ranks.  The hypotheses in this
file are the consequences of the geometric arguments.  No finite list of
types is trusted, and no truncating subtraction is used in their place.
-/
namespace Common.Budget

variable {N a b c t d e f m o r u k g : ℕ}

theorem reduce (types : d+e+f+m+o+r+u=4)
    (account : N=160+4*(e+m+r)+5*u+6*(d+f)+7*o+a+b)
    (external : a=2*e+r+(d+o+u)+c)
    (shared : b=r+2*m+t) : N=184+d+2*o+c+t := by
  omega

/-- Only the increments 0,1,2 are needed in the general lower bound. -/
def fee (m r : ℕ) : ℕ := if 1 ≤ m ∨ 3 ≤ r then 2 else if 1 ≤ r then 1 else 0

theorem floor (lo : fee m r ≤ c)
    (three : 3 ≤ t) (six : o=0 → 6 ≤ d+r+2*m+t) :
    5 ≤ d+2*o+c+t := by
  unfold fee at lo
  split_ifs at lo <;> omega

theorem tight (lo : fee m r ≤ c)
    (three : 3 ≤ t) (six : o=0 → 6 ≤ d+r+2*m+t)
    (limit : d+2*o+c+t ≤ 5) : c=fee m r ∧ d+2*o+c+t=5 := by
  have h := floor (c:=fee m r) (le_refl _) three six
  omega

/-- With t=3 and a live index, z=0.  Paying for E then costs at least
r + m + ceil(m/2) beyond 2e+r+g. -/
theorem live (types : d+m+o+r+k=4) (active : 1 ≤ k)
    (three : 3=t) (six : o=0 → 6 ≤ d+r+2*m+t)
    (axis : 3 ≤ k → 4 ≤ t)
    (lift : 1 ≤ m+r → r+m+(m+1)/2 ≤ c) :
    6 ≤ d+2*o+c+t := by
  omega

set_option maxHeartbeats 800000 in
theorem boundary (types : d+m+o+r+k=4) (three : 3 ≤ t)
    (six : o=0 → 6 ≤ d+r+2*m+t)
    (lo : fee m r ≤ c) (dense : m+r=4 → 1 ≤ m → 3 ≤ c)
    (axis : 3 ≤ k → 4 ≤ t)
    (lift : t=3 → 1 ≤ k → 1 ≤ m+r → r+m+(m+1)/2 ≤ c)
    (limit : d+2*o+c+t ≤ 5) :
    (r=2 ∧ k=2 ∧ d=0 ∧ o=0 ∧ m=0 ∧ c=1 ∧ t=4) ∨
    (r=4 ∧ k=0 ∧ d=0 ∧ o=0 ∧ m=0 ∧ c=2 ∧ t=3) := by
  have h := tight lo three six limit
  have hd : t=3 → k=0 := by
    intro ht
    by_contra hn
    have hk : 1 ≤ k := by omega
    have y := live (c:=c) types hk ht.symm six axis (lift ht hk)
    omega
  clear lift axis
  obtain ⟨eq,total⟩ := h
  clear lo limit
  by_cases ht : t=3
  · right
    have := hd ht
    unfold fee at eq
    split_ifs at eq <;> omega
  · left
    unfold fee at eq
    split_ifs at eq <;> omega

theorem width (types : d+m+o+r+k=4) (three : 3 ≤ t)
    (six : o=0 → 6 ≤ d+r+2*m+t) (cost : N=184+d+2*o+c+t)
    (lo : fee m r ≤ c) (dense : m+r=4 → 1 ≤ m → 3 ≤ c)
    (axis : 3 ≤ k → 4 ≤ t)
    (lift : t=3 → 1 ≤ k → 1 ≤ m+r → r+m+(m+1)/2 ≤ c)
    (two : r=2 → k=2 → c=1 → t=4 → False)
    (four : r=4 → c=2 → t=3 → False) : 190 ≤ N := by
  by_contra hn
  rcases boundary types three six lo dense axis lift (by omega) with v|v
  · obtain ⟨hr,hk,_,_,_,hc,ht⟩ := v
    exact two hr hk hc ht
  · obtain ⟨hr,_,_,_,_,hc,ht⟩ := v
    exact four hr hc ht

#print axioms reduce
#print axioms floor
#print axioms tight
#print axioms live
#print axioms boundary
#print axioms width
end Common.Budget
