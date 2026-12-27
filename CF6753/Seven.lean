import CF6753.Box
import CF6753.Checker

/-!
# Lifting the seven suffix checks to all ordered five-letter prefixes

The start, alphabet permutation and machine do not depend on the suffix.
No assumption of independent checks at the different stopping times is used.
-/

namespace CF6753

open Finset

abbrev Start5 := Fin 5 → ℕ
abbrev Word5 := List (Fin 5)

/-- The literal start used to dispatch the suffix certificate. -/
def start5 (w : Word5) : Start5 := fun i => (w.map (sortLetters w)).count i

variable {S : Start5 → Type} [∀ z, Fintype (S z)]
variable (c : ∀ z, Certificate (Fin 5) (Box 5 5) (S z))

/-- Each start may use its own finite state space. -/
def sevenCheck : Bool :=
  sevenStarts.all fun z => (c z).check (boxSuffixLaw 5 5 z) 9

theorem seven_selected (ok : sevenCheck c = true) (w : Word5) (hw : w.length = 5) :
    (c (start5 w)).machine.legal ∧
    (c (start5 w)).machine.exactThrough (boxSuffixLaw 5 5 (start5 w)) 9 ∧
    (∀ v, v.length < 9 →
      (c (start5 w)).machine.cost v = benchmark (boxSuffixLaw 5 5 (start5 w)) v) ∧
    ∀ v, v.length ≤ 9 → (c (start5 w)).machine.excess (boxSuffixLaw 5 5 (start5 w)) v = 0 := by
  apply Certificate.sound
  exact List.all_eq_true.mp ok (start5 w) (sorted_start_mem w hw)

/-- Transport the legal selected machine back to the original letters. The conclusion
includes the exact answer coordinates and the original benchmark, simultaneously
for every suffix and every next letter through physical position fourteen. -/
theorem seven_sound (ok : sevenCheck c = true) (w : Word5) (hw : w.length = 5) :
    ∃ σ : Equiv.Perm (Fin 5), ∃ z ∈ sevenStarts,
      σ = sortLetters w ∧ z = start5 w ∧ (c z).machine.legal ∧
      (∀ v : Word5, (w ++ v).length < 14 →
        (c z).machine.exactAt (boxSuffixLaw 5 5 z) (v.map σ) ∧
        (∀ a y, (c z).machine.answer (v.map σ) (σ a) (relabelBox 5 σ y) =
          boxLaw 5 5 ((w ++ v) ++ [a]) y) ∧
        (c z).machine.cost (v.map σ) = benchmark (boxLaw 5 5) (w ++ v)) ∧
      ∀ v : Word5, (w ++ v).length ≤ 14 →
        (∑ i ∈ range v.length, ((c z).machine.cost ((v.take i).map σ) -
          benchmark (boxLaw 5 5) (w ++ v.take i))) = 0 := by
  obtain ⟨hl, he, hc, _⟩ := seven_selected c ok w hw
  refine ⟨sortLetters w, start5 w, sorted_start_mem w hw, rfl, rfl, hl, ?_, ?_⟩
  · intro v hv
    have hlen : (v.map (sortLetters w)).length < 9 := by
      rw [List.length_map]
      rw [List.length_append, hw] at hv
      omega
    refine ⟨he _ hlen, ?_, (hc _ hlen).trans (benchmark_boxSuffix_relabel 5 (sortLetters w) w v)⟩
    intro a y
    rw [he _ hlen]
    simpa only [List.map_append, List.map_singleton, List.append_assoc, start5] using
      boxSuffixLaw_relabel 5 (sortLetters w) w (v ++ [a]) y
  · intro v hv
    rw [List.length_append, hw] at hv
    refine sum_eq_zero fun i hi => sub_eq_zero.mpr ?_
    have hlen : ((v.take i).map (sortLetters w)).length < 9 := by
      rw [List.length_map, List.length_take]
      have := mem_range.mp hi
      omega
    exact (hc _ hlen).trans (benchmark_boxSuffix_relabel 5 (sortLetters w) w (v.take i))

end CF6753
