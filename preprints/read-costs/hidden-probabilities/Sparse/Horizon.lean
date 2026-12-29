import Sparse.Verify
/-! Package each finite certificate by its existence proof, so that the seven
data sets and their internal state types never enter another computation. -/
namespace CF6753.Sparse.Horizon
open Stitch Finset

structure Family where
  S : Type
  ft : Fintype S
  cert : Certificate A Y S

def Works (z : Start5) (k : ℕ) (f : Family) : Prop :=
  letI := f.ft
  f.cert.check (boxSuffixLaw 5 5 z) k = true

def Has (z : Start5) (k : ℕ) : Prop := ∃ f, Works z k f

theorem of_check {P X : Type} [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq X]
    (t : Table P X) (z : Start5) (k : ℕ) (h : t.check z k = true) : Has z k :=
  ⟨⟨P ⊕ X,inferInstance,t.decode.certificate⟩, t.sound z k h⟩

section Uniform
variable {S : Start5 → Type} [∀ z, Fintype (S z)] [∀ z, DecidableEq (S z)]
variable (c : ∀ z, Certificate (Fin 5) (Box 5 5) (S z)) {d : ℕ}

def Sat (k : ℕ) := ∀ z ∈ sevenStarts, (c z).check (boxSuffixLaw 5 5 z) k = true

theorem enter_legal (ok : Sat c d) (w : Word5) (h : w.length ≤ 5) :
    Dist (enter c w h) := by
  unfold enter
  split
  · exact point_dist _
  · have hw : w.length = 5 := by omega
    have hd := (Certificate.sound _ _ _ (ok _ (sorted_start_mem w hw))).1.1
    exact ⟨push_nonneg _ hd.1, (sum_push _ _).trans hd.2⟩

theorem lawful (ok : Sat c d) : (assembled c).legal := by
  refine ⟨enter_legal c ok [] (by decide), ?_⟩
  rintro (⟨n, w⟩ | ⟨w, s⟩)
  · have hw (a : Fin 5) : (w.val ++ [a]).length ≤ 5 := by
      rw [List.length_append, w.property]
      exact n.isLt
    refine ⟨fun _ => le_rfl, fun a => (boxLaw_dist 5 5 (w.val ++ [a])).1,
      fun _ => le_rfl, fun a => (enter_legal c ok (w.val ++ [a]) (hw a)).1, ?_, ?_, ?_⟩
    · simp [assembled]
    · intro a
      exact (boxLaw_dist 5 5 (w.val ++ [a])).2.trans (enter_legal c ok _ (hw a)).2.symm
    · intro a
      simp only [assembled, sum_const_zero, zero_add]
      exact (boxLaw_dist _ _ _).2
  · exact liftRow_balanced _ _ _ ((Certificate.sound _ _ _ (ok _ (sorted_start_mem w.val w.property))).1.2 s)

theorem suffix_ok (ok : Sat c d) (w : Full) (v : Word5) (hv : v.length < d) :
    (assembled c).exactAt (boxLaw 5 5) (w.val ++ v) ∧
      (assembled c).cost (w.val ++ v) = benchmark (boxLaw 5 5) (w.val ++ v) := by
  let σ := sortLetters w.val
  let τ := relabelBox 5 σ
  let p := (c (start5 w.val)).machine
  have hs (y : Box 5 5) : (assembled c).skip (w.val ++ v) y = p.skip (v.map σ) (τ y) := by
    rw [Policy.skip, reach_full, push_eval]
    rfl
  have hr (a : Fin 5) (y : Box 5 5) :
      (assembled c).read (w.val ++ v) a y = p.read (v.map σ) (σ a) (τ y) := by
    rw [Policy.read, reach_full, push_eval]
    rfl
  obtain ⟨_, he, hc, _⟩ := Certificate.sound _ _ _ (ok _ (sorted_start_mem w.val w.property))
  have hlen : (v.map σ).length < d := by simpa using hv
  constructor
  · intro a y
    rw [Policy.answer, hs, hr, ← Policy.answer]
    exact (he _ hlen (σ a) (τ y)).trans (by
      simpa only [List.map_append, List.map_singleton, List.append_assoc, start5] using
        boxSuffixLaw_relabel 5 σ w.val (v ++ [a]) y)
  · calc
      (assembled c).cost (w.val ++ v) = p.cost (v.map σ) := by
        unfold Policy.cost
        simp only [hs, Equiv.sum_comp]
      _ = benchmark (boxSuffixLaw 5 5 (start5 w.val)) (v.map σ) := hc _ hlen
      _ = benchmark (boxLaw 5 5) (w.val ++ v) := benchmark_boxSuffix_relabel 5 σ w.val v

theorem at_word (ok : Sat c d) (w : Word5) (hw : w.length < 5+d) :
    (assembled c).exactAt (boxLaw 5 5) w ∧
      (assembled c).cost w = benchmark (boxLaw 5 5) w := by
  by_cases h : w.length < 5
  · exact short_sound c w h
  · let u : Full := ⟨w.take 5, by rw [List.length_take, min_eq_left (le_of_not_gt h)]⟩
    have hv : (w.drop 5).length < d := by rw [List.length_drop]; omega
    simpa only [u, List.take_append_drop] using suffix_ok c ok u (w.drop 5) hv


theorem optimal (ok : Sat c d) : IsLeast (Minimax.achieved (boxLaw 5 5) (5+d)) 0 := by
  refine Minimax.least_of_zero _ _ (assembled c) (lawful c ok)
    (fun w hw => (at_word c ok w hw).1) ?_
  intro w hw
  refine sum_eq_zero fun i hi => sub_eq_zero.mpr (at_word c ok _ ?_).2
  rw [List.length_take]
  exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (mem_range.mp hi) hw.le)

end Uniform

theorem combine (k : ℕ) (h : ∀ z ∈ sevenStarts, Has z k) :
    IsLeast (Minimax.achieved (boxLaw 5 5) (5+k)) 0 := by
  classical
  have hex (z : Start5) : ∃ f, z ∈ sevenStarts → Works z k f := by
    by_cases hz : z ∈ sevenStarts
    · obtain ⟨f,hf⟩ := h z hz
      exact ⟨f,fun _ => hf⟩
    · obtain ⟨f,_⟩ := h ![5,0,0,0,0] List.mem_cons_self
      exact ⟨f,fun he => False.elim (hz he)⟩
  let f := fun z => Classical.choose (hex z)
  letI : ∀ z, Fintype ((f z).S) := fun z => (f z).ft
  exact optimal (S := fun z => (f z).S) (fun z => (f z).cert)
    (fun z hz => Classical.choose_spec (hex z) hz)

end CF6753.Sparse.Horizon
