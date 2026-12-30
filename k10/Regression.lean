/-!
Extra regression tests. Append to the unmodified References.lean in the K10
reading copy before elaborating. Lists of bytes are chronological. Words
in the abstract decoder are newest first.
-/
namespace Regression

open Ambiguity Occurrence Occurrence.Alphabet Link

def Selected (b : List ℕ) : Prop := ∃ c, transcode distance b = some c

theorem finite_test {w : List ℕ} (size : w.length ≤ 710000)
    {S : Finset (List ℕ)} (top : wire (nearest w) ∈ S)
    (ok : ∀ b ∈ S, readWord b = some w) :
    (∀ b ∈ S, Selected b) ↔ S.card = 1 := by
  constructor
  · intro all
    apply Finset.card_eq_one.mpr
    refine ⟨wire (nearest w), ?_⟩
    ext b
    rw [Finset.mem_singleton]
    constructor
    · intro hb
      exact (exactly_one size (ok b hb)).mp (all b hb)
    · intro e
      exact e.symm ▸ top
  · intro one b hb
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp one
    have e : b = a := Finset.mem_singleton.mp (ha ▸ hb)
    have f : wire (nearest w) = a := Finset.mem_singleton.mp (ha ▸ top)
    exact (exactly_one size (ok b hb)).mpr (e.trans f.symm)

theorem ordinary_test {w : List ℕ} (canon : Canonical w) (size : w.length ≤ 710000) :
    (∀ b ∈ byteSpellings w, Selected b) ↔ ∀ a, w.count a ≤ 2 := by
  have good (b : List ℕ) (hb : b ∈ byteSpellings w) : readWord b = some w :=
    (readWord_iff size b).mpr ⟨canon,hb⟩
  have top : wire (nearest w) ∈ byteSpellings w :=
    Finset.mem_image.mpr ⟨nearest w,nearest_mem w,rfl⟩
  rw [finite_test size top good, bytes_card size, ← multiplicity, unique_iff]

theorem shortest_test {w : List ℕ} (canon : Canonical w) (size : w.length ≤ 710000) :
    (∀ b ∈ shortest w, Selected b) ↔ ways width w = 1 := by
  have good (b : List ℕ) (hb : b ∈ shortest w) : readWord b = some w :=
    (readWord_iff size b).mpr ⟨canon,((shortest_iff w b).mp hb).1⟩
  have top : wire (nearest w) ∈ shortest w :=
    (shortest_iff _ _).mpr ⟨Finset.mem_image.mpr ⟨nearest w,nearest_mem w,rfl⟩,rfl⟩
  rw [finite_test size top good, shortest_card size]

theorem first_read : readWord [0,1,1] = some [0,0,0] := by decide
theorem second_read : readWord [0,1,2] = some [0,0,0] := by decide

theorem first_short : [0,1,1] ∈ shortest [0,0,0] := by
  have h := (readWord_iff (w:=[0,0,0]) (by decide) _).mp first_read
  exact (shortest_iff _ _).mpr ⟨h.2, by decide⟩

theorem second_short : [0,1,2] ∈ shortest [0,0,0] := by
  have h := (readWord_iff (w:=[0,0,0]) (by decide) _).mp second_read
  exact (shortest_iff _ _).mpr ⟨h.2, by decide⟩

theorem accepts_one_only : Selected [0,1,1] ∧ ¬ Selected [0,1,2] := by
  exact ⟨(exactly_one (by decide) first_read).mpr (by decide),
    fun e => (by decide : [0,1,2] ≠ wire (nearest [0,0,0]))
      ((exactly_one (by decide) second_read).mp e)⟩

theorem loss_even_with_length :
    ¬ ∃ f : List ℕ → ℕ → List ℕ,
      ∀ w b, readWord b = some w → b ∈ shortest w → f w b.length = b := by
  rintro ⟨f, hf⟩
  have one : f [0,0,0] 3 = [0,1,1] := hf _ _ first_read first_short
  have two : f [0,0,0] 3 = [0,1,2] := hf _ _ second_read second_short
  exact (by decide : ([0,1,1] : List ℕ) ≠ [0,1,2]) (one.symm.trans two)

theorem two_directions :
    transcode distance [0,0,2] = some [0,0,4] ∧
    transcode difference [0,0,2] = some [0,0,1] := by decide

end Regression

