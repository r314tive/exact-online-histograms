import CF6753.Parser
import CF6753.NumericProof
import CF6753.Minimax

/-!
Interface between the compressed arithmetic and a full finite certificate.
Binding conditions say what the projected integers *denote*. They have to be
established separately by a decoder of the source records. Neither a sum
over all destinations nor an unordered collection of pages can supply them.
-/
namespace CF6753.Numeric
open Finset
abbrev Y := Box 5 5

def rename (σ : Equiv.Perm A) (v : V) : V := v ∘ σ.symm

theorem total_rename (σ : Equiv.Perm A) (v : V) : total (rename σ v) = total v := by
  rw [total_eq, total_eq]
  exact Equiv.sum_comp σ.symm v

theorem weight_rename (σ : Equiv.Perm A) (n : V) (u : ℕ) (y : V) (a : A) :
    weight (rename σ n) u (rename σ y) (σ a) = weight n u y a := by
  rw [weight, weight, denom, denom, total_rename, prod_eq, prod_eq]
  congr 1
  rw [← Equiv.prod_comp σ]
  simp only [rename, Function.comp_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]

theorem common_scaled (law : Word5 → Y → ℚ) (v : Word5) (y : Y) (u : ℕ)
    (hu : 0 < (u : ℚ)) (f : V) (σ : Equiv.Perm A)
    (hf : ∀ a, (f (σ a) : ℚ) = u * law (v ++ [a]) y) :
    (low f : ℚ) = u * common law v y := by
  have hm := min'_mem ((univ : Finset A).image fun a => law (v ++ [a]) y) (univ_nonempty.image _)
  obtain ⟨a, _, ha⟩ := mem_image.mp hm
  obtain ⟨b,hb⟩ := low_mem f
  apply le_antisymm
  · have hh : law (v ++ [a]) y = common law v y := ha
    rw [← hh, ← hf]
    exact_mod_cast low_le f (σ a)
  · rw [hb, ← σ.apply_symm_apply b, hf]
    exact mul_le_mul_of_nonneg_left (min'_le _ _
      (mem_image.mpr ⟨σ.symm b, mem_univ _, rfl⟩)) hu.le

theorem invalid (z : V) (v : Word5) (y : Y) (ht : 5 ≤ total (hist z v))
    (hy : total (val y) ≠ 5) :
    (∀ a, boxSuffixLaw 5 5 z (v ++ [a]) y = 0) ∧ common (boxSuffixLaw 5 5 z) v y = 0 := by
  rw [total_hist] at ht
  rw [total_eq] at hy
  have h (a : A) : boxSuffixLaw 5 5 z (v ++ [a]) y = 0 := by
    unfold boxSuffixLaw suffixLaw
    simp only [List.length_append, List.length_singleton, ← add_assoc,
      min_eq_left (show 5 ≤ (∑ i, z i) + v.length + 1 by omega)]
    exact if_neg hy
  refine ⟨h,?_⟩
  obtain ⟨a, _, ha⟩ := mem_image.mp (min'_mem
    ((univ : Finset A).image fun a => boxSuffixLaw 5 5 z (v ++ [a]) y) (univ_nonempty.image _))
  exact ha.symm.trans (h a)

variable {S : Type} [Fintype S]
abbrev Cert (T : Type) := Certificate A Y T

/-- Per-output sums after expanding copies and undoing the representative's
permutation. Invalid box coordinates have no stored entries. -/
def Outputs (c : Cert S) (v : Word5) (p : Page) (σ : Equiv.Perm A) : Prop :=
  ∀ y : Y, (total (val y) = 5 →
    ∀ x ∈ p.cells, x.y = rename σ (val y) →
      (p.u : ℚ) * c.outSkip v y = ↑(x.ps + x.fs) ∧
      ∀ a, (p.u : ℚ) * c.outRead v a y = ↑(x.pr (σ a) + x.fr (σ a))) ∧
    (total (val y) ≠ 5 → c.outSkip v y = 0 ∧ ∀ a, c.outRead v a y = 0)

theorem answers {c : Cert S} {z : Profile} {v : Word5} {xs : List ℕ}
    {p : Page} {σ : Equiv.Perm A} (hp : parsePage xs = some p)
    (ok : p.good z = true) (hn : p.n = rename σ (hist z.start v)) (ho : Outputs c v p σ) :
    c.answersOK (boxSuffixLaw 5 5 z.start) v := by
  obtain ⟨ht,_,_,hp₀,hd,_,_,hc,_,_⟩ := p.facts ok
  have hu : 0 < (p.u : ℚ) := by exact_mod_cast hp₀
  rw [hn,total_rename] at ht
  rw [hn,denom,total_rename] at hd
  intro y
  by_cases hy : total (val y) = 5
  · have hm : rename σ (val y) ∈ p.cells.map Cell.y := by
      rw [parsePage_draws hp]
      exact mem_draws _ ((total_rename _ _).trans hy)
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    obtain ⟨hs,hr⟩ := (ho y).1 hy x hx he
    obtain ⟨hl,ha⟩ := Cell.sound (hc x hx)
    have hw (a : A) : (weight p.n p.u x.y (σ a) : ℚ) =
        p.u * boxSuffixLaw 5 5 z.start (v ++ [a]) y := by
      rw [he, hn, weight_rename]
      exact weight_eq z.start v p.u y a ht hd hy
    constructor
    · apply mul_left_cancel₀ hu.ne'
      rw [hs, hl]
      exact common_scaled _ _ _ _ hu _ σ hw
    · intro a
      apply mul_left_cancel₀ hu.ne'
      rw [mul_add, hs, hr, ← Nat.cast_add, ha, hw]
  · obtain ⟨hz,hm⟩ := invalid z.start v y ht hy
    obtain ⟨hs,hr⟩ := (ho y).2 hy
    exact ⟨hs.trans hm.symm,fun a => by rw [hs,hr,zero_add,hz]⟩

/-- A direct transfer to an ordered partial transcript, or the matching
deficit pair for a destination. The singleton aggregate in an ordered
phase includes the mass of its other (partial) children on both sides. -/
def Transfer (d : ℕ) (f : Flows) (arrive target : ℚ) : Prop :=
  (∃ b : ℕ, (d = 1 ∨ b = 0) ∧ arrive = b ∧ target = b) ∨
  ∃ x ∈ f, ∃ outside : ℕ, (d = 1 ∨ outside = 0) ∧
    arrive + outside = (↑x.2 : ℚ) + ↑(x.1 - x.2) ∧ target + outside = x.1

def Destinations (c : Cert S) (v : Word5) (p : Page) (σ : Equiv.Perm A) : Prop :=
  ∀ a t, Transfer p.kind (p.flows (σ a))
    (↑p.u * ∑ s, c.copies v s * ((c.raw s).goSkip t + (c.raw s).goRead a t))
    (↑p.u * c.mass (v ++ [a]) t)

theorem transfers {c : Cert S} {z : Profile} {v : Word5} {p : Page} {σ : Equiv.Perm A}
    (ok : p.good z = true) (hd : Destinations c v p σ) : c.flowsOK v := by
  obtain ⟨_,_,_,hp,_,_,_,_,_,hf⟩ := p.facts ok
  intro a t
  apply mul_left_cancel₀ (show (p.u : ℚ) ≠ 0 by exact_mod_cast hp.ne')
  rcases hd a t with ⟨_,_,h₁,h₂⟩ | ⟨x,hx,b,_,h₁,h₂⟩
  · exact h₁.trans h₂.symm
  · have he := (flows_sound (hf (σ a)).2).2.1 x hx
    apply add_right_cancel (b := (b : ℚ))
    rw [h₁,h₂,← Nat.cast_add,he]

end CF6753.Numeric
