import Sparse.OrbitRows

/-! Verify mask coverage with witnesses for the permutation of the 126
draws and the selected shift. Index search is outside the kernel. -/
namespace CF6753.Sparse.Shuffle
open Numeric

def coversAt (σ : Equiv.Perm (Fin 5)) (ss : Plan) (i j k : ℕ) : Bool :=
  match draws[i]?, draws[j]?, ss[k]? with
  | some v, some w, some s =>
    axes.all (fun a => w a == v (σ.symm a)) && s.covers i j
  | _,_,_ => false

def certifies (σ : Equiv.Perm (Fin 5)) (ss : Plan) (cert : List (ℕ × ℕ)) : Bool :=
  (List.range 126).all fun i => cert[i]?.any fun p => coversAt σ ss i p.1 p.2

theorem certifies_valid {σ : Equiv.Perm (Fin 5)} {ss : Plan} {cert : List (ℕ × ℕ)}
    (h : certifies σ ss cert = true) : valid ss σ = true := by
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hv
  subst v
  have hr : i ∈ List.range 126 := List.mem_range.mpr (draws_length ▸ hi)
  have hc := List.all_eq_true.mp h i hr
  cases hidx : cert[i]? with
  | none => simp [hidx] at hc
  | some p =>
    obtain ⟨j,k⟩ := p
    have hg : coversAt σ ss i j k = true := by simpa only [hidx,Option.any_some] using hc
    unfold coversAt at hg
    rw [List.getElem?_eq_getElem hi] at hg
    by_cases hj : j < draws.length
    · by_cases hk : k < ss.length
      · simp only [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,
          Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hg
        have eq : draws[j] = draws[i] ∘ σ.symm := funext fun a => hg.1 a (mem_axes _)
        apply List.any_eq_true.mpr
        exact ⟨_,List.getElem_mem hk,by rw [← eq, List.idxOf_getElem draws_nodup,
          List.idxOf_getElem draws_nodup]; exact hg.2⟩
      · simp [List.getElem?_eq_none (Nat.le_of_not_gt hk)] at hg
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt hj)] at hg

end CF6753.Sparse.Shuffle
