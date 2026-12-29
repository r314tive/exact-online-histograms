import CF6753.Relabel
import CF6753.Model

/-!
# Finite answer space for the sampling model

The box includes impossible histograms. They have probability zero.
Using the whole box makes the answer type independent of the word and stop.
-/

namespace CF6753
open Finset

abbrev Box (m K : ℕ) := Fin m → Fin (K + 1)

def boxLaw (m K : ℕ) (w : List (Fin m)) (y : Box m K) : ℚ :=
  target m K w (fun a => (y a).val)

def boxSuffixLaw (m K : ℕ) (z : Fin m → ℕ) (v : List (Fin m)) (y : Box m K) : ℚ :=
  suffixLaw K z v (fun a => (y a).val)

theorem boxLaw_dist (m K : ℕ) (w : List (Fin m)) : Dist (boxLaw m K w) := by
  refine ⟨fun _ => target_nonneg _ _ _ _, ?_⟩
  let val : Box m K → Fin m → ℕ := fun y a => (y a).val
  have hi : Function.Injective val := fun _ _ h => funext fun a => Fin.ext (congrFun h a)
  have hs : targetSupport m K w ⊆ univ.image val := by
    intro y hy
    exact mem_image.mpr ⟨fun a => ⟨y a, Nat.lt_succ_of_le (target_mem_box hy a)⟩,
      mem_univ _, rfl⟩
  calc
    ∑ y, boxLaw m K w y = ∑ y ∈ univ.image val, target m K w y :=
      (sum_image hi.injOn).symm
    _ = ∑ y ∈ targetSupport m K w, target m K w y :=
      (sum_subset hs fun _ _ hy => target_eq_zero_of_not_mem hy).symm
    _ = 1 := target_sum m K w

theorem boxSuffixLaw_dist (m K : ℕ) (z : Fin m → ℕ) (v : List (Fin m)) :
    Dist (boxSuffixLaw m K z v) := by
  have h : boxSuffixLaw m K z v = boxLaw m K (histWord z ++ v) :=
    funext fun _ => suffixLaw_eq_target K z v _
  rw [h]
  exact boxLaw_dist _ _ _

section Transport

variable {A Y : Type} [Fintype A] [Nonempty A]
variable {p q : List A → Y → ℚ} {u v : List A}

/-- The minimum over current letters commutes with an alphabet permutation. -/
theorem common_equiv (σ : Equiv.Perm A) (τ : Equiv.Perm Y)
    (h : ∀ a y, q (v ++ [σ a]) (τ y) = p (u ++ [a]) y) (y : Y) :
    common q v (τ y) = common p u y := by
  have he : univ.image (fun a => q (v ++ [a]) (τ y)) =
      univ.image (fun a => p (u ++ [a]) y) := by
    ext r
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨σ.symm a, by rw [← h, Equiv.apply_symm_apply]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨σ a, h a y⟩
  unfold common
  congr 1

variable [Fintype Y]

/-- Summing the common masses is unaffected by a bijection on answers. -/
theorem benchmark_equiv (σ : Equiv.Perm A) (τ : Equiv.Perm Y)
    (h : ∀ a y, q (v ++ [σ a]) (τ y) = p (u ++ [a]) y) :
    benchmark q v = benchmark p u := by
  unfold benchmark
  rw [← Equiv.sum_comp τ (common q v)]
  exact congrArg (fun r : ℚ => 1 - r) (sum_congr rfl fun y _ => common_equiv σ τ h y)

end Transport

variable {m K : ℕ}

def relabelBox (K : ℕ) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Box m K) where
  toFun y := y ∘ σ.symm
  invFun y := y ∘ σ
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

theorem boxLaw_relabel (K : ℕ) (σ : Equiv.Perm (Fin m)) (w : List (Fin m)) (y : Box m K) :
    boxLaw m K (w.map σ) (relabelBox K σ y) = boxLaw m K w y :=
  target_relabel K σ w (fun a => (y a).val)

theorem boxSuffixLaw_relabel (K : ℕ) (σ : Equiv.Perm (Fin m)) (w v : List (Fin m)) (y : Box m K) :
    boxSuffixLaw m K (fun i => (w.map σ).count i) (v.map σ) (relabelBox K σ y) =
      boxLaw m K (w ++ v) y :=
  (target_suffix_relabel K σ w v (fun a => (y a).val)).symm

section Nonempty

variable [NeZero m]

theorem common_boxLaw_relabel (K : ℕ) (σ : Equiv.Perm (Fin m)) (w : List (Fin m)) (y : Box m K) :
    common (boxLaw m K) (w.map σ) (relabelBox K σ y) = common (boxLaw m K) w y := by
  refine common_equiv σ (relabelBox K σ) ?_ y
  intro a t
  simpa only [List.map_append, List.map_singleton] using boxLaw_relabel K σ (w ++ [a]) t

theorem benchmark_boxLaw_relabel (K : ℕ) (σ : Equiv.Perm (Fin m)) (w : List (Fin m)) :
    benchmark (boxLaw m K) (w.map σ) = benchmark (boxLaw m K) w := by
  refine benchmark_equiv σ (relabelBox K σ) ?_
  intro a t
  simpa only [List.map_append, List.map_singleton] using boxLaw_relabel K σ (w ++ [a]) t

theorem common_boxSuffix_relabel (K : ℕ) (σ : Equiv.Perm (Fin m)) (w v : List (Fin m))
    (y : Box m K) :
    common (boxSuffixLaw m K (fun i => (w.map σ).count i)) (v.map σ) (relabelBox K σ y) =
      common (boxLaw m K) (w ++ v) y := by
  refine common_equiv σ (relabelBox K σ) ?_ y
  intro a t
  simpa only [List.map_append, List.map_singleton, List.append_assoc] using
    boxSuffixLaw_relabel K σ w (v ++ [a]) t

theorem benchmark_boxSuffix_relabel (K : ℕ) (σ : Equiv.Perm (Fin m)) (w v : List (Fin m)) :
    benchmark (boxSuffixLaw m K (fun i => (w.map σ).count i)) (v.map σ) =
      benchmark (boxLaw m K) (w ++ v) := by
  refine benchmark_equiv σ (relabelBox K σ) ?_
  intro a t
  simpa only [List.map_append, List.map_singleton, List.append_assoc] using
    boxSuffixLaw_relabel K σ w (v ++ [a]) t

/-- Two distinct letters force two distinct histograms before the reservoir
fills. Thus every potential skip answer is impossible for at least one letter. -/
theorem common_before (hm : 2 ≤ m) (w : List (Fin m)) (hw : w.length < K) (y : Box m K) :
    common (boxLaw m K) w y = 0 := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hba : b ≠ a := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  have hmiss : ∃ c : Fin m, (fun i => (w ++ [c]).count i) ≠ (fun i => (y i).val) := by
    by_cases h : (fun i => (w ++ [a]).count i) = (fun i => (y i).val)
    · refine ⟨b, fun hb => ?_⟩
      have e := congrFun (hb.trans h.symm) a
      simp [List.count_append, List.count_singleton, hba] at e
    · exact ⟨a, h⟩
  obtain ⟨c, hc⟩ := hmiss
  apply le_antisymm
  · have hzero : boxLaw m K (w ++ [c]) y = 0 := by
      rw [boxLaw, target_of_length_le _ _ _ _ (by simpa using hw), if_neg hc]
    rw [← hzero]
    exact min'_le _ _ (mem_image.mpr ⟨c, mem_univ _, rfl⟩)
  · apply le_min'
    intro x hx
    obtain ⟨d, _, rfl⟩ := mem_image.mp hx
    exact target_nonneg _ _ _ _

theorem benchmark_before (hm : 2 ≤ m) (w : List (Fin m)) (hw : w.length < K) :
    benchmark (boxLaw m K) w = 1 := by
  simp [benchmark, common_before hm w hw]

/-- Every exact policy must actually pay the unit cost on these steps. -/
theorem Policy.forced_cost_before {S : Type} [Fintype S] {p : Policy (Fin m) (Box m K) S}
    {w : List (Fin m)} (hp : p.legal) (he : p.exactAt (boxLaw m K) w)
    (hm : 2 ≤ m) (hw : w.length < K) : p.cost w = 1 := by
  apply le_antisymm
  · exact sub_le_self _ (sum_nonneg fun y _ => sum_nonneg fun s _ =>
      mul_nonneg ((Policy.reach_dist hp w).1 s) ((hp.2 s).1 y))
  · rw [← benchmark_before hm w hw]
    exact Policy.benchmark_le hp he

end Nonempty

end CF6753
