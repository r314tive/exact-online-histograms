import Tilt

/-!
Unnormalised word sums restricted to full coverage. The recursion on
actual counts and the conditional recursion on repeat counts agree
even at nodes from which no completion is possible.
-/
namespace Draws.Conditioned
open Finset Stability
variable {A : Type} [DecidableEq A] [Fintype A] {s : Finset A} {x : Counts A}
  {i : A} (b : Grade A)

def silent := ∀ k (z : Counts A) (a : A), z a=0 → b.inc k z = 0

def walk (p : A → ℚ) (f : Prize A) : ℕ → Counts A → ℚ → ℚ
  | 0,z,t => covered z * f (t + b.inc 0 z) z
  | k+1,z,t => ∑ a, p a * walk p f k (bump z a) (t + b.inc (k+1) z)

theorem at_end (x : Counts A) : advance x univ = fill x := by
  funext a
  simp [advance,fill]

omit [Fintype A] in
theorem another (s : Finset A) (x : Counts A) (i : A) :
    bump (advance x s) i = advance (bump x i) s := by
  funext a; exact add_right_comm _ _ _

omit [Fintype A] in
theorem first (h : i ∉ s) (x : Counts A) :
    bump (advance x s) i = advance x (insert i s) := by
  funext a
  by_cases e : a=i
  · subst a; simp [bump,advance,h]
  · simp [bump,advance,e]

theorem updating (hb : silent b) (hx : valid s x) (t : ℚ) (k : ℕ) :
    t + b.inc k (advance x s) = update b k s x t := by
  unfold update
  split
  next h => rw [h,at_end]
  next h =>
    obtain ⟨i,hi⟩ := outside h
    rw [hb k _ i (by simp [advance,hi,hx i hi]),add_zero]

variable [Nonempty A]

theorem join_centers (s : Finset A) (k : ℕ) (f g : A → ℚ) :
    ways (Fintype.card A) (k+1) s.card *
        mixture (chance (Fintype.card A) k s.card) (center s f) (center sᶜ g) =
      ways (Fintype.card A) k s.card * ∑ i ∈ s, f i +
        ways (Fintype.card A) k (s.card+1) * ∑ i ∈ sᶜ, g i := by
  by_cases h : Fintype.card A ≤ s.card+(k+1)
  · rw [mixture,mul_add,← mul_assoc,← mul_assoc _ (1-_),
        again Fintype.card_pos (card_le_univ s) h,
        discovery Fintype.card_pos (card_le_univ s) h,
        ← times_size s f,← times_size sᶜ g,card_compl]
    ring
  · rw [few (by omega : s.card+(k+1)<Fintype.card A),
        few (by omega : s.card+k<Fintype.card A),
        few (by omega : s.card+1+k<Fintype.card A)]
    simp

theorem bridge (hb : silent b) (f : Prize A) (k : ℕ) (hx : valid s x) (t : ℚ) :
    walk b (fun _ => 1) f k (advance x s) t =
      ways (Fintype.card A) k s.card * value b f k s x t := by
  induction k generalizing s x t with
  | zero =>
    rw [walk,value,ways,updating b hb hx]
    by_cases h : s=univ
    · subst s
      rw [at_end,card_univ,if_pos rfl,cover_one (x:=fill x) (fun i => Nat.succ_pos (x i))]
    · obtain ⟨i,hi⟩ := outside h
      rw [cover_zero (i:=i) (by simp [advance,hi,hx i hi]),
          if_neg (mt (card_eq_iff_eq_univ s).mp h),zero_mul,zero_mul]
  | succ k ih =>
    rw [walk,updating b hb hx,value,repeats,opens,join_centers,
        ← sum_add_sum_compl s,mul_sum,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [one_mul,another,ih (after_repeat hx hi)]
    · apply sum_congr rfl
      intro i hi
      have hh := mem_compl.mp hi
      rw [one_mul,first hh,ih (after_open hx i),card_insert_of_not_mem hh,
          update,if_neg (not_full hh)]

theorem unweighted (hb : silent b) (f : Prize A) (k : ℕ) :
    walk b (fun _ => 1) f k 0 0 = ways (Fintype.card A) k 0 * value b f k ∅ 0 0 := by
  have ha : advance (0 : Counts A) ∅ = 0 := by funext a; simp [advance]
  simpa only [ha,card_empty] using
    bridge b hb f k (s:=∅) (x:=0) (fun _ _ => rfl) 0

theorem unit_value (k : ℕ) (s : Finset A) (x : Counts A) (t : ℚ)
    (hk : Fintype.card A ≤ s.card+k) :
    value b (fun _ _ => 1) k s x t = 1 := by
  induction k generalizing s x t with
  | zero => rfl
  | succ k ih =>
    have hr (h : 0 < s.card ∧ Fintype.card A ≤ s.card+k) :
        repeats b k (value b (fun _ _ => 1) k) s x t = 1 :=
      center_eq (card_pos.mp h.1) (fun _ _ => ih _ _ _ h.2)
    by_cases hs : s=univ
    · subst s
      rw [at_full]
      exact hr (by rw [card_univ]; exact ⟨Fintype.card_pos,by omega⟩)
    obtain ⟨i,hi⟩ := outside hs
    have ho : opens (value b (fun _ _ => 1) k) s x t = 1 := by
      apply center_eq (show sᶜ.Nonempty from ⟨i,mem_compl.mpr hi⟩)
      intro a ha; apply ih
      rw [card_insert_of_not_mem (mem_compl.mp ha)]; omega
    rw [value,ho,mixture]
    by_cases h : 0 < s.card ∧ Fintype.card A ≤ s.card+k
    · rw [hr h]; ring
    · rw [no_repeat h]; ring

end Draws.Conditioned
