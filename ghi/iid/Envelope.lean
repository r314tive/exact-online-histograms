import Gain

/-!
Sharp iid envelope when a policy can realize the common part at every history.
This file concerns the combinatorial bound. The bridge to the policy is separate.
-/
namespace Draws
open Finset
variable {A R : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Field R]
  [LinearOrder R] [IsStrictOrderedRing R]

def fair (A R : Type) [Fintype A] [Field R] : A → R :=
  fun _ => 1 / (Fintype.card A : R)

def part (p : A → R) (n : ℕ) : R :=
  if n < Fintype.card A then 0 else
    mean p n (reward A R) 0 / ((n+1).choose (Fintype.card A) : R)

def envelope (p : A → R) (d : ℕ) : R := ∑ n ∈ range d, part p n

variable {p : A → R}

omit [DecidableEq A] in
theorem fair_mass : ∑ a : A, fair A R a = 1 := by
  have hc : (0 : R) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  unfold fair
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne']

omit [DecidableEq A] in
theorem fair_pos (a : A) : (0 : R) < fair A R a :=
  div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)

theorem expected_bound (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    (∀ n, mean p n (reward A R) 0 ≤ mean (fair A R) n (reward A R) 0) ∧
    (p ≠ fair A R → mean p (Fintype.card A) (reward A R) 0 <
        mean (fair A R) (Fintype.card A) (reward A R) 0) := by
  let a := Classical.arbitrary A
  have ht := uniform_max (f := reward A R) reward_sym reward_concave hp
    (fair_pos a) (hs.trans (fair_mass (A := A) (R := R)).symm)
  exact ⟨ht.1,ht.2 reward_strict⟩

theorem pointwise (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (n : ℕ) :
    part p n ≤ part (fair A R) n := by
  unfold part
  split
  · exact le_rfl
  · exact div_le_div_of_nonneg_right ((expected_bound hp hs).1 _) (Nat.cast_nonneg _)

theorem upper (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (d : ℕ) :
    envelope p d ≤ envelope (fair A R) d :=
  sum_le_sum fun n _ => pointwise hp hs n

theorem strict_upper (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    {d : ℕ} (hd : Fintype.card A < d) (hne : p ≠ fair A R) :
    envelope p d < envelope (fair A R) d := by
  refine sum_lt_sum (fun n _ => pointwise hp hs n) ⟨_,mem_range.mpr hd,?_⟩
  simp only [part,lt_self_iff_false,if_false]
  exact div_lt_div_of_pos_right ((expected_bound hp hs).2 hne)
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ _)))

theorem ties (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (d : ℕ) :
    envelope p d = envelope (fair A R) d ↔ d ≤ Fintype.card A ∨ p = fair A R := by
  constructor
  · intro h
    by_cases hd : d ≤ Fintype.card A
    · exact .inl hd
    exact .inr (by_contra fun hn => (strict_upper hp hs (not_le.mp hd) hn).ne h)
  · rintro (hd|rfl)
    · apply sum_congr rfl
      intro n hn
      simp only [part,if_pos (lt_of_lt_of_le (mem_range.mp hn) hd)]
    · rfl

end Draws
