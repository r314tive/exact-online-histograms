import PathOpen

/-!
Association under uniform sampling, conditional on full coverage.
The same input word drives the cumulative grade and the two final
rewards. Their product need not itself be monotone.
-/
namespace Draws.Conditioned
open Finset
variable {A : Type} [DecidableEq A] [Fintype A] [Nonempty A] {s : Finset A}
  {x : Counts A} {f g : Prize A} (b : Grade A)

def both (f g : Prize A) : Prize A := fun t x => f t x * g t x

omit [Fintype A] [Nonempty A] in
theorem sym_both (hf : Sym f) (hg : Sym g) : Sym (both f g) := by
  intro i j x t
  rw [both,both,hf,hg]

theorem association (hf : Better f) (hg : Better g) (k : ℕ) (hx : valid s x)
    (t : ℚ) (hk : Fintype.card A ≤ s.card+k) :
    value b f k s x t * value b g k s x t ≤ value b (both f g) k s x t := by
  induction k generalizing s x t with
  | zero => exact le_rfl
  | succ k ih =>
    have hb (h : Fintype.card A ≤ s.card+k) :
        repeats b k (value b f k) s x t * repeats b k (value b g k) s x t ≤
          repeats b k (value b (both f g) k) s x t := by
      exact (center_product (same_direction b hf hg k s x
        (update b (k+1) s x t) h)).trans
        (center_mono fun i hi => ih (after_repeat hx hi) _ h)
    by_cases h : s=univ
    · subst s
      rw [at_full,at_full,at_full]
      exact hb (by rw [card_univ]; omega)
    obtain ⟨i,hi⟩ := outside h
    have hc : Fintype.card A ≤ (insert i s).card + k := by
      rw [card_insert_of_not_mem hi]; omega
    have hd := ih (after_open hx i) t hc
    rw [value,value,value,opens_eq b hf.sym hx hi,opens_eq b hg.sym hx hi,
        opens_eq b (sym_both hf.sym hg.sym) hx hi]
    by_cases hw : 0 < s.card ∧ Fintype.card A ≤ s.card+k
    · have join {r : Prize A} (hr : Better r) :
          repeats b k (value b r k) s x t ≤ value b r k (insert i s) x t := by
        have h₀ := early b hr k _ _ t hx hk
        exact (h₀.1 hw).trans (h₀.2 i hi)
      have hh := fraction Fintype.card_pos (card_le_univ s) hk
      exact (mix_product hh.1 hh.2 (join hf) (join hg)).trans
        (mix_mono hh.1 hh.2 (hb hw.2) hd)
    simpa only [mixture,no_repeat hw,zero_mul,sub_zero,one_mul,zero_add] using hd

end Draws.Conditioned
