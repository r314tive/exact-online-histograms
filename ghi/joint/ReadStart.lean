import Recorded

/-! A suffix with an all-read reserve yields an equally large reserve in
one exact policy on all ordered inputs, after relabelling the input. -/
namespace Draws.Recorded
open Finset CF6753 Stitch Cylinder
open CF6753.Sparse.Horizon

def moment (z : Start5) : ℕ := ∑ i, (z i)^2

/-- Only for partitions of five. -/
theorem separates : ∀ x ∈ sevenStarts, ∀ y ∈ sevenStarts, moment x = moment y → x=y := by
  decide +kernel

theorem starts {z : Start5} (hz : z ∈ sevenStarts) : start5 (histWord z) = z := by
  apply separates _ (sorted_start_mem _ (sevenStart_length hz)) _ hz
  simp only [moment,start5,count_relabel,count_histWord]
  exact Equiv.sum_comp _ (fun i => (z i)^2)

variable {S : Start5 → Type} [∀ z, Fintype (S z)] [∀ z, DecidableEq (S z)]
  (c : ∀ z, Certificate A Y (S z))

theorem from_suffix (ok : Sat c 10) (w : Full) (v : Word5) :
    last (assembled c) (w.val ++ v) =
      last (c (start5 w.val)).machine (v.map (sortLetters w.val)) := by
  apply last_push _ _ (sortLetters w.val) (relabelBox 5 (sortLetters w.val))
    (post w) (fun _ => rfl)
  rw [mandatory (combined c ok) w.val w.property.le,reach_enter c w.val w.property.le,
      enter,dif_neg (not_lt_of_ge w.property.ge)]
  rfl

theorem unpack {b : ℚ} (f : ∀ _ : Start5, Family)
    (ok : ∀ z ∈ sevenStarts, Works z 10 (f z)) (w : Full)
    (res : Reserves b (f (start5 w.val))) : Available b := by
  classical
  letI : ∀ z, Fintype ((f z).S) := fun z => (f z).ft
  let g := fun z => (f z).cert
  have good : Sat g 10 := ok
  obtain ⟨v,hv,hb⟩ := res
  let σ := sortLetters w.val
  let u := v.map σ.symm
  have h : u.map σ = v := by
    simp [u,List.map_map,Function.comp_def]
  refine ⟨_,inferInstance,assembled g,combined g good,w.val ++ u,?_,?_⟩
  · simp only [List.length_append,w.property,u,List.length_map,hv]
  · rw [from_suffix g good,h]
    exact hb

theorem available {b : ℚ} {z : Start5} (hz : z ∈ sevenStarts) (all : Covers)
    (hq : Quoted z b) : Available b := by
  classical
  have hex (x : Start5) :
      ∃ f, (x ∈ sevenStarts → Works x 10 f) ∧ (x = z → Reserves b f) := by
    by_cases h : x=z
    · obtain ⟨f,hf,hb⟩ := hq
      subst x
      exact ⟨f,fun _ => hf,fun _ => hb⟩
    · by_cases hm : x ∈ sevenStarts
      · obtain ⟨f,hf⟩ := all x hm
        exact ⟨f,fun _ => hf,fun hs => False.elim (h hs)⟩
      · obtain ⟨f,_⟩ := all z hz
        exact ⟨f,fun hs => False.elim (hm hs),fun hs => False.elim (h hs)⟩
  exact unpack (fun x => Classical.choose (hex x))
    (fun x hx => (Classical.choose_spec (hex x)).1 hx)
    ⟨histWord z,sevenStart_length hz⟩
    ((Classical.choose_spec (hex _)).2 (starts hz))
end Draws.Recorded
