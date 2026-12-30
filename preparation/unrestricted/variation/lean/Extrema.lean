import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
A finite family of strict obstructions persists on at most one point
per direction involved. No compactness or attainment assumption on X.
-/
namespace Responses.Extrema
open Set
variable {ι κ F Ω Z : Type*} [LinearOrder F]

def envelope (score : ι → Ω → F) (m : ι → F) : Set Ω := {x | ∀ d, m d ≤ score d x}
def extrema (score : ι → Ω → F) (X : Set Ω) (m : ι → F) : Prop :=
  ∀ d, IsGLB (score d '' X) (m d)

variable {score : ι → Ω → F} {X : Set Ω} {m : ι → F}

theorem contains (h : extrema score X m) : X ⊆ envelope score m := by
  intro x hx d
  exact (h d).1 (mem_image_of_mem _ hx)

theorem same (h : extrema score X m) : extrema score (envelope score m) m := by
  intro d
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact hx d
  · intro l bound
    apply (h d).2
    exact fun _ ht => bound (image_subset _ (contains h) ht)

/-- A fixed admissible coefficient vector stays admissible on the envelope. -/
theorem coefficients (h : extrema score X m) (test : Z → ι → F) (z : Z) :
    (∀ x ∈ X, ∀ d, test z d ≤ score d x) ↔ (∀ d, test z d ≤ m d) := by
  constructor
  · intro h0 d
    apply (h d).2
    rintro _ ⟨x,hx,rfl⟩
    exact h0 x hx d
  · intro hb x hx d
    exact (hb d).trans (contains h hx d)

theorem extension (h : extrema score X m) (ok : Z → Prop) (test : Z → ι → F) :
    (∃ z, ok z ∧ ∀ x ∈ X, ∀ d, test z d ≤ score d x) ↔
    (∃ z, ok z ∧ ∀ x ∈ envelope score m, ∀ d, test z d ≤ score d x) := by
  have he := same h
  simp only [coefficients h test, coefficients he test]

variable [Field F] [IsStrictOrderedRing F]

theorem near (h : extrema score X m) {δ : F} (hδ : 0 < δ) (d : ι) :
    ∃ x ∈ X, score d x < m d + δ := by
  by_contra no
  have he : m d + δ ≤ m d := by
    apply (h d).2
    rintro _ ⟨x,hx,rfl⟩
    exact le_of_not_gt (fun e => no ⟨x,hx,e⟩)
  linarith

theorem finiteMargin (K : Finset κ) (w r : κ → F) (pos : ∀ k ∈ K, 0 < r k) :
    ∃ δ : F, 0 < δ ∧ ∀ k ∈ K, w k * δ < r k := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert k K _ ih =>
    obtain ⟨d,hd,hprev⟩ := ih (fun i hi => pos i (Finset.mem_insert_of_mem hi))
    have hr := pos k (Finset.mem_insert_self _ _)
    have hw : 0 < max (w k) 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
    let x := r k / (max (w k) 0 + 1)
    have hx : 0 < x := div_pos hr hw
    let y := min d x
    have hy : 0 < y := lt_min hd hx
    refine ⟨y,hy,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have h1 := mul_lt_mul_of_pos_right (lt_add_of_le_of_pos (le_max_left (w i) 0) one_pos) hy
      have h2 := mul_le_mul_of_nonneg_left (min_le_right d x) hw.le
      have h3 : (max (w i) 0 + 1) * x = r i := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ (ne_of_gt hw)
      exact h1.trans_le (h2.trans_eq h3)
    · rcases le_total (w i) 0 with he|he
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg he hy.le)
          (pos i (Finset.mem_insert_of_mem hi))
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left d x) he) (hprev i hi)

/-- S can be the union of supports of one excluded row per larger group. -/
theorem compress (h : extrema score X m) (S : Finset ι) (K : Finset κ)
    (a : κ → ι → F) (b : κ → F)
    (weights : ∀ k ∈ K, ∀ d ∈ S, 0 ≤ a k d)
    (fail : ∀ k ∈ K, ∑ d ∈ S, a k d * m d < b k) :
    ∃ T : Finset Ω, (∀ x ∈ T, x ∈ X) ∧ T.card ≤ S.card ∧
      ∀ m' : ι → F, (∀ d ∈ S, ∀ x ∈ T, m' d ≤ score d x) →
        ∀ k ∈ K, ∑ d ∈ S, a k d * m' d < b k := by
  classical
  obtain ⟨δ,hδ,hr⟩ := finiteMargin K (fun k => ∑ d ∈ S, a k d)
    (fun k => b k - ∑ d ∈ S, a k d * m d)
    (fun k hk => sub_pos.mpr (fail k hk))
  choose p hp hnear using near h hδ
  refine ⟨S.image p,?_,Finset.card_image_le,?_⟩
  · intro x hx
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hx
    exact hp d
  · intro m' lower k hk
    have t : ∑ d ∈ S, a k d * m' d ≤ ∑ d ∈ S, a k d * (m d + δ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left
        ((lower d hd _ (Finset.mem_image_of_mem p hd)).trans (hnear d).le)
        (weights k hk d hd)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at t
    have ht := hr k hk
    linarith

#print axioms contains
#print axioms same
#print axioms coefficients
#print axioms extension
#print axioms near
#print axioms finiteMargin
#print axioms compress
end Responses.Extrema
