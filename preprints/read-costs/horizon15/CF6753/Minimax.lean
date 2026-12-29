import CF6753.Glue

/-!
# Attainment of zero worst-case excess in the finite rational model

The objective is a maximum over words of the specified length. The
optimization ranges over arbitrary finite state types, with no common
bound on their cardinality. The result is conditional on the seven checks.
-/

namespace CF6753
namespace Minimax

open Finset

section General

variable {A Y : Type} [Fintype A] [Nonempty A] [Fintype Y]

private theorem words_nonempty (D : ℕ) : (univ : Finset (List.Vector A D)).Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨⟨List.replicate D a, List.length_replicate⟩, mem_univ _⟩

variable (law : List A → Y → ℚ) (D : ℕ)

def worst {S : Type} [Fintype S] (p : Policy A Y S) : ℚ :=
  (univ.image fun v : List.Vector A D => p.excess law v.val).max'
    ((words_nonempty D).image _)

/-- A state universe is chosen separately for each competing policy. -/
def achieved : Set ℚ :=
  {b | ∃ (S : Type) (inst : Fintype S) (p : Policy A Y S),
    letI := inst
    p.legal ∧ p.exactThrough law D ∧ worst law D p = b}

variable {S : Type} [Fintype S] (p : Policy A Y S)

theorem attains : ∃ w : List A, w.length = D ∧ p.excess law w = worst law D p := by
  have hm : worst law D p ∈ (univ.image fun v : List.Vector A D => p.excess law v.val) :=
    max'_mem _ _
  obtain ⟨v, _, h⟩ := mem_image.mp hm
  exact ⟨v.val, v.property, h⟩

theorem le_worst (w : List A) (hw : w.length = D) : p.excess law w ≤ worst law D p := by
  have hm : p.excess law w ∈ (univ.image fun v : List.Vector A D => p.excess law v.val) :=
    mem_image.mpr ⟨⟨w, hw⟩, mem_univ _, rfl⟩
  exact le_max' _ _ hm

theorem achieved_nonneg {b : ℚ} (hb : b ∈ achieved law D) : 0 ≤ b := by
  obtain ⟨T, ft, q, hl, he, rfl⟩ := hb
  letI := ft
  obtain ⟨w, hw, hworst⟩ := attains law D q
  exact (Policy.nonneg hl he w hw.le).trans_eq hworst

theorem least_of_zero (hl : p.legal) (he : p.exactThrough law D)
    (hz : ∀ w, w.length = D → p.excess law w = 0) : IsLeast (achieved law D) 0 := by
  refine ⟨⟨S, inferInstance, p, hl, he, ?_⟩, fun _ h => achieved_nonneg law D h⟩
  obtain ⟨w, hw, hworst⟩ := attains law D p
  exact hworst.symm.trans (hz w hw)

end General

variable {S : Start5 → Type} [∀ z, Fintype (S z)] [∀ z, DecidableEq (S z)]
variable (c : ∀ z, Certificate (Fin 5) (Box 5 5) (S z))

theorem zero_through (ok : sevenCheck c = true) (D : ℕ) (hD : D ≤ 14) :
    IsLeast (achieved (boxLaw 5 5) D) 0 := by
  obtain ⟨hl, he, _, hz⟩ := Stitch.sound c ok
  exact least_of_zero _ _ (Stitch.assembled c) hl
    (fun w hw => he w (lt_of_lt_of_le hw hD)) (fun w hw => hz w (hw.le.trans hD))

theorem zero14 (ok : sevenCheck c = true) : IsLeast (achieved (boxLaw 5 5) 14) 0 :=
  zero_through c ok 14 le_rfl

end Minimax
end CF6753
