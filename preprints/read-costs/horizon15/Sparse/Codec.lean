import Sparse.Packed
import CF6753.Parser

/-! The 126 base-2^128 lanes enumerate the five-draw histograms
in the fixed order used by the numerical projection. -/
namespace CF6753.Packed
open Numeric Finset

def atY (x : ℕ) (y : Box 5 5) : ℕ :=
  if total (val y) = 5 then lane x (draws.idxOf (val y)) else 0

theorem atY_index (y : Box 5 5) :
    (∀ x, atY x y = 0) ∨ ∃ i < 126, ∀ x, atY x y = lane x i := by
  by_cases h : total (val y) = 5
  · right
    refine ⟨draws.idxOf (val y), ?_, fun x => if_pos h⟩
    rw [← draws_length]
    exact List.idxOf_lt_length_iff.mpr (mem_draws _ h)
  · exact Or.inl fun x => if_neg h

theorem val_surj {v : V} (h : v ∈ draws) : ∃ y : Box 5 5, val y = v := by
  have ht := total_of_mem_draws h
  have bound (a : A) : v a < 6 := by
    rw [total_eq] at ht
    have hle : v a ≤ ∑ i, v i :=
      single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ a)
    omega
  exact ⟨fun a => ⟨v a,bound a⟩,rfl⟩

theorem sum_atY_eq (x : ℕ) : (∑ y : Box 5 5, atY x y) = ∑ i ∈ range 126, lane x i := by
  let s := univ.filter (fun y : Box 5 5 => total (val y) = 5)
  have hits (y : Box 5 5) (hy : y ∈ s) : draws.idxOf (val y) < draws.length :=
    List.idxOf_lt_length_iff.mpr (mem_draws _ (mem_filter.mp hy).2)
  calc
    (∑ y : Box 5 5, atY x y) = ∑ y ∈ s, atY x y := by
      symm
      refine sum_subset (subset_univ s) ?_
      intro y _ h
      exact if_neg (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩))
    _ = ∑ i ∈ range 126, lane x i := by
      refine sum_bij (fun y _ => draws.idxOf (val y)) ?_ ?_ ?_ ?_
      · intro y hy
        rw [mem_range,← draws_length]
        exact hits y hy
      · intro y hy z hz he
        have h : val y = val z := by
          exact (List.idxOf_inj (List.idxOf_lt_length_iff.mp (hits y hy))
          (List.idxOf_lt_length_iff.mp (hits z hz))).mp he
        exact funext fun a => Fin.ext (congrFun h a)
      · intro i hi
        rw [mem_range,← draws_length] at hi
        obtain ⟨y,hy⟩ := val_surj (List.getElem_mem (l := draws) hi)
        have hm : val y ∈ draws := hy.symm ▸ List.getElem_mem hi
        refine ⟨y,mem_filter.mpr ⟨mem_univ _,total_of_mem_draws hm⟩,?_⟩
        change draws.idxOf (val y) = i
        rw [hy,List.idxOf_getElem draws_nodup]
      · intro y hy
        exact if_pos (mem_filter.mp hy).2

theorem sum_atY {x : ℕ} (h : clean x 126) :
    (∑ y : Box 5 5, atY x y) = x % (radix-1) :=
  (sum_atY_eq x).trans (sum_lanes h (by decide))

end CF6753.Packed
