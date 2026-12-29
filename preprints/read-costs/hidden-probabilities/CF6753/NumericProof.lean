import CF6753.Numeric
import CF6753.Seven

namespace CF6753.Numeric
open Finset

theorem mem_axes (a : A) : a ∈ axes := by fin_cases a <;> decide

theorem tab_eq (f : V) : tab f = f := by
  funext i
  fin_cases i <;> rfl

theorem total_eq (n : V) : total n = ∑ i, n i := (Fin.sum_univ_five n).symm
theorem prod_eq (n : V) : prod n = ∏ i, n i := (Fin.prod_univ_five n).symm

theorem low_le (v : V) (a : A) : low v ≤ v a := by
  unfold low
  fin_cases a
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

theorem low_mem (v : V) : ∃ a : A, low v = v a := by
  have step (u : ℕ) (b : A) (h : ∃ a, u = v a) : ∃ a, min u (v b) = v a := by
    rcases min_choice u (v b) with h'|h'
    · rwa [h']
    · exact ⟨b,h'⟩
  exact step _ 4 (step _ 3 (step _ 2 (step _ 1 ⟨0,rfl⟩)))

theorem fall_eq (n k : ℕ) : fall n k = n.descFactorial k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fall, ih, Nat.descFactorial_succ]

theorem pick_eq (n k : ℕ) : pick n k = n.choose k := by
  rw [pick, fall_eq, fall_eq, Nat.descFactorial_self, Nat.choose_eq_descFactorial_div_factorial]

def hist (z : V) (v : Word5) : V := fun i => z i + v.count i
def val (y : Box 5 5) : V := fun i => (y i).val

theorem total_hist (z : V) (v : Word5) : total (hist z v) = (∑ i, z i) + v.length := by
  rw [total_eq]
  simp only [hist, sum_add_distrib, sum_count]

/-- The arithmetic used by the executable, including its integer division,
agrees with the uniform positional sampling law. -/
theorem weight_eq (z : V) (v : Word5) (u : ℕ) (y : Box 5 5) (a : A)
    (ht : 5 ≤ total (hist z v)) (hd : u % denom (hist z v) = 0)
    (hy : total (val y) = 5) :
    (weight (hist z v) u (val y) a : ℚ) = u * boxSuffixLaw 5 5 z (v ++ [a]) y := by
  have hpos : 0 < denom (hist z v) := by
    rw [denom, pick_eq]
    exact Nat.choose_pos (by omega)
  have he : (↑(u / denom (hist z v)) : ℚ) = (u : ℚ) / denom (hist z v) := by
    apply (eq_div_iff (by exact_mod_cast hpos.ne')).mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
  rw [total_hist] at ht
  rw [total_eq] at hy
  rw [weight, Nat.cast_mul, he, prod_eq, denom, total_hist, pick_eq, boxSuffixLaw, suffixLaw]
  simp only [List.length_append, List.length_singleton, ← add_assoc,
    min_eq_left (show 5 ≤ (∑ i, z i) + v.length + 1 by omega), val] at hy ⊢
  rw [if_pos hy]
  simp only [pick_eq, hist, List.count_append, List.count_singleton, beq_iff_eq, ← add_assoc]
  ring

theorem Source.sound {u : ℕ} {r : Source} (ok : r.good u = true) :
    r.b ≤ u ∧ r.sk = r.gs ∧ ∀ a, r.rd a = r.gr a ∧ r.sk + r.rd a = r.b := by
  simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,fun a => ok.2 a (mem_axes a)⟩

theorem flows_sound {u b k d : ℕ} {f : Flows} (ok : flowsGood u b k d f = true) :
    f.length = k ∧ (∀ x ∈ f, x.2 + (x.1 - x.2) = x.1) ∧
    (k ≠ 0 → (f.map Prod.fst).sum = u ∧
       (f.map fun x => x.1 - x.2).sum = b ∧ (d ≠ 1 → f.getLast?.map Prod.snd = some 0)) := by
  simp only [flowsGood, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at ok
  refine ⟨ok.1.1,fun x hx => Nat.add_sub_of_le (ok.1.2 x hx),fun hk => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := ok.2.resolve_left hk
  exact ⟨h₁,h₂,h₃.resolve_left⟩

theorem Cell.sound {n : V} {u : ℕ} {x : Cell} (ok : x.good n u = true) :
    x.ps + x.fs = low (weight n u x.y) ∧
    ∀ a, x.ps + x.fs + (x.pr a + x.fr a) = weight n u x.y a := by
  simp only [good, tab_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨ok.1,fun a => ok.2 a (mem_axes a)⟩

theorem Page.facts {p : Page} {z : Profile} (ok : p.good z = true) :
    5 ≤ total p.n ∧ total p.n ≤ 13 ∧ p.u = z.unit ∧ 0 < p.u ∧ p.u % denom p.n = 0 ∧
    p.sk ≤ p.full ∧ p.full ≤ p.u ∧
    (∀ x ∈ p.cells, x.good p.n p.u = true) ∧ (p.cells.map Cell.fs).sum = p.sk ∧
    ∀ a, (p.cells.map fun x => x.fr a).sum = p.full - p.sk ∧
      flowsGood p.u (p.full - p.sk) (p.width z a) p.kind (p.flows a) = true := by
  simp only [good, header, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,_⟩,_⟩,hu⟩,hp⟩,hd⟩,hs,hb⟩,hc⟩,hf⟩,ha⟩ := ok
  exact ⟨h₁,h₂,hu,hp,hd,hs,hb,hc,hf,fun a => ha a (mem_axes a)⟩

end CF6753.Numeric
