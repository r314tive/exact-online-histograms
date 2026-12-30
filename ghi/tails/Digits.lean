import AttainedTails

/-!
Pack a nonnegative histogram in base B = 2^35. For a count at threshold k,
discard the low k digits, then sum the remaining digits modulo B-1. The
cardinality bound proves that the modular result is the actual tail count.
-/
namespace Draws.Distribution
open Finset

def B : ℕ := 2^35
def M : ℕ := B-1

theorem positive : 0 < B := by decide
theorem modulus : B = M+1 := by decide

/-- For n words, z encodes their scores. At threshold k the high part
is equal to the exact tail count t plus a multiple of M. -/
def Good (k n z t : ℕ) : Prop :=
  ∃ l e : ℕ, (k=0 → l=0) ∧ B*l ≤ B^k*n ∧ t ≤ n ∧ z = l+B^k*(t+M*e)

variable {k n z t n' z' t' : ℕ}

theorem atom (k : ℕ) : Good k 1 1 (if k=0 then 1 else 0) := by
  by_cases h : k=0
  · subst k
    exact ⟨0,0,by simp⟩
  · refine ⟨1,0,fun h' => (h h').elim,?_,by simp [h],by simp [h]⟩
    rw [mul_one,mul_one]
    exact (pow_one B).symm.le.trans (Nat.pow_le_pow_right positive (Nat.one_le_iff_ne_zero.mpr h))

theorem Good.plus (h : Good k n z t) (h' : Good k n' z' t') :
    Good k (n+n') (z+z') (t+t') := by
  obtain ⟨l,e,h₀,h₁,h₂,rfl⟩ := h
  obtain ⟨l',e',h₀',h₁',h₂',rfl⟩ := h'
  refine ⟨l+l',e+e',fun he => by rw [h₀ he,h₀' he,add_zero],?_,Nat.add_le_add h₂ h₂',?_⟩
  · rw [mul_add,mul_add]; exact Nat.add_le_add h₁ h₁'
  · ring

theorem digit_mass (h t e : ℕ) : ∃ w, B^h*(t+M*e) = t+M*w := by
  induction h with
  | zero => exact ⟨e,by simp⟩
  | succ h ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨t+B*w,?_⟩
    rw [pow_succ',mul_assoc,hw,modulus]
    ring

theorem Good.shift (g : ℕ) (h : Good (k-g) n z t) : Good k n (z <<< (35*g)) t := by
  rw [Nat.shiftLeft_eq,Nat.pow_mul]
  change Good k n (z*B^g) t
  obtain ⟨l,e,h₀,h₁,h₂,rfl⟩ := h
  rcases le_total g k with he|he
  · have hb : B^(k-g)*B^g=B^k := by rw [← pow_add,Nat.sub_add_cancel he]
    refine ⟨l*B^g,e,fun h' => by rw [h₀ (by omega),zero_mul],?_,h₂,?_⟩
    · rw [← mul_assoc,← hb,mul_right_comm (B^(k-g))]
      exact Nat.mul_le_mul_right _ h₁
    · rw [add_mul,mul_right_comm (B^(k-g)),hb]
  · have hb : B^g = B^k * B^(g-k) := by rw [← pow_add,Nat.add_sub_of_le he]
    obtain ⟨w,hw⟩ := digit_mass (g-k) t e
    refine ⟨0,w,by simp,by simp,h₂,?_⟩
    rw [h₀ (by omega),Nat.sub_eq_zero_of_le he,pow_zero,zero_add,one_mul,zero_add,hb,
        mul_comm _ (B^k * _),mul_assoc,hw]

def read (z k : ℕ) := (z >>> (35*k)) % M

theorem Good.value (h : Good k n z t) (bound : n < M) : read z k = t := by
  obtain ⟨l,e,_,h₁,h₂,rfl⟩ := h
  have hn : n < B := by rw [modulus]; omega
  have hb : 0 < B^k := pow_pos positive _
  have lt : l < B^k := by
    apply Nat.lt_of_mul_lt_mul_left (a := B)
    refine h₁.trans_lt ?_
    rw [mul_comm B]
    exact Nat.mul_lt_mul_of_pos_left hn hb
  rw [read,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  change (l+B^k*(t+M*e)) / B^k % M = _
  rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt lt,zero_add,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (h₂.trans_lt bound)]

end Draws.Distribution
