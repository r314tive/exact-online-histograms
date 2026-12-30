import PathOrder

/-!
Compare continuations after moving one first occurrence forward. This is
not monotonicity of the distribution of the next chronological letter.
We compare at a fixed budget of future repetitions.
-/
namespace Draws.Conditioned
open Finset
variable {A : Type} [DecidableEq A] [Fintype A] [Nonempty A] {s : Finset A}
  {x : Counts A} {i : A} {f : Prize A} (b : Grade A)

theorem at_full (b : Grade A) (f : Prize A) (k : ℕ) (x : Counts A) (t : ℚ) :
    value b f (k+1) univ x t = repeats b k (value b f k) univ x t := by
  rw [value,card_univ,no_open Fintype.card_pos,mixture,one_mul,sub_self,zero_mul,add_zero]

omit [DecidableEq A] [Nonempty A] in
theorem outside (h : s ≠ univ) : ∃ i, i ∉ s := by
  by_contra hn
  push_neg at hn
  exact h (eq_univ_iff_forall.mpr hn)

def Early (b : Grade A) (f : Prize A) (k : ℕ) :=
  ∀ (s : Finset A) (x : Counts A) (t : ℚ), valid s x → Fintype.card A ≤ s.card+(k+1) →
    (0 < s.card ∧ Fintype.card A ≤ s.card+k →
        repeats b k (value b f k) s x t ≤ value b f (k+1) s x t) ∧
    (∀ i ∉ s, value b f (k+1) s x t ≤ value b f k (insert i s) x t)

theorem repeat_early (hf : Better f) {k : ℕ} (prev : Early b f k)
    (hi : i ∉ s) (hx : valid s x) (t : ℚ)
    (hs : 0 < s.card) (hk : Fintype.card A ≤ s.card+(k+1)) :
    repeats b (k+1) (value b f (k+1)) s x t ≤ value b f (k+1) (insert i s) x t := by
  have hc : Fintype.card A ≤ (insert i s).card + k := by
    rw [card_insert_of_not_mem hi]; omega
  have hn := after_open hx i
  have hp := (prev _ _ t hn (by omega)).1
    ⟨card_pos.mpr ⟨i,mem_insert_self _ _⟩,hc⟩
  let d := update b (k+1) (insert i s) x t
  let y (a : A) := value b f k (insert i s) (bump x a) d
  have he (j : A) (hj : j ∈ s) : y j ≤ y i :=
    choose_flat b hf (mem_insert_of_mem hj) (mem_insert_self _ _)
      (by rw [hx i hi]; exact Nat.zero_le _) k d hc
  refine le_trans ?_ ((center_insert (card_pos.mp hs) hi he).trans hp)
  apply center_mono
  intro j hj
  rw [update,if_neg (not_full hi)]
  exact ((prev _ _ t (after_repeat hx hj) hk).2 i hi).trans
    (value_high b hf (gain_nn b (k+1) (insert i s) x t) _ _ _ hc)

theorem early (hf : Better f) (k : ℕ) : Early b f k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s x t hx hk
    by_cases h : s=univ
    · subst s
      exact ⟨fun _ => (at_full b _ _ _ _).ge,fun i hi => (hi (mem_univ i)).elim⟩
    obtain ⟨a,ha⟩ := outside h
    have hc := fraction Fintype.card_pos (card_le_univ s) hk
    have hv (i : A) (hi : i ∉ s) : value b f (k+1) s x t =
        mixture (chance (Fintype.card A) k s.card) (repeats b k (value b f k) s x t)
          (value b f k (insert i s) x t) := by
      rw [value,opens_eq b hf.sym hx hi]
    have hb (hw : 0 < s.card ∧ Fintype.card A ≤ s.card+k) (i : A) (hi : i ∉ s) :
        repeats b k (value b f k) s x t ≤ value b f k (insert i s) x t := by
      cases k with
      | zero =>
        have := card_le_univ s
        exact (h (eq_univ_of_card _ (by omega))).elim
      | succ k =>
        exact repeat_early b hf (ih k (by omega)) hi hx t hw.1 hw.2
    constructor
    · intro hw
      rw [hv a ha]
      exact mix_left hc.2 (hb hw a ha)
    · intro i hi
      rw [hv i hi]
      by_cases hw : 0 < s.card ∧ Fintype.card A ≤ s.card+k
      · exact mix_right hc.1 (hb hw i hi)
      simp [no_repeat hw,mixture]

end Draws.Conditioned
