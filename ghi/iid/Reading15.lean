import Table

/-!
Sharp savings relative to reservoir sampling on iid inputs. All quantities
are expectations of numbers of reads, not execution times.
-/
namespace Draws
open Finset CF6753

section Separation
variable {A : Type} [Fintype A] {p : A → ℚ}

theorem avg_sub (n : ℕ) (f g : List A → ℚ) (w : List A) :
    avg p n (fun v => f v-g v) w = avg p n f w-avg p n g w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [avg,ih,mul_sub,sum_sub_distrib]

theorem avg_length (hs : ∑ a, p a = 1) (n : ℕ) (f : ℕ → ℚ) (w : List A) :
    avg p n (fun v => f v.length) w = f (w.length+n) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih,List.length_append,List.length_singleton,← sum_mul,hs,one_mul]
    congr 1
    omega

end Separation

section Prices
variable {S : Type} [Fintype S] {m : ℕ} {p : Fin m → ℚ}
  {q : Policy (Fin m) (Box m m) S}

theorem reference_minus (hs : ∑ a, p a = 1) (d : ℕ) :
    expected p d (economy q) = (∑ n ∈ range d, reservoir m n) - expected p d q.cost := by
  unfold expected economy
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by
    rw [avg_sub _ (fun v : Input m => reservoir m v.length) q.cost,avg_length hs]
    simp

end Prices

namespace Five
variable {S : Type} [Fintype S] {p : A → ℚ} {q : Policy A (Box 5 5) S}

set_option maxHeartbeats 1500000 in
theorem baseline15 : ∑ n ∈ range 15, reservoir 5 n = 733295 / 72072 := by
  decide +kernel

theorem upper15 (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) :
    expected p 15 (economy q) ≤ 3035774897 / 47607421875 := by
  rw [← uniform15]
  exact (upper_policy (by decide) hp hl he).trans (upper hp hs _)

theorem equality15 (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) :
    expected p 15 (economy q) = 3035774897 / 47607421875 ↔
      p = fair A ℚ ∧ Minimax.worst (boxLaw 5 5) 15 q = 0 := by
  rw [← uniform15,best_iff (by decide) hp hs hl he,or_iff_right (by decide : ¬15 ≤ 5)]

theorem reads15 (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) :
    889525386037219 / 87978515625000 ≤ expected p 15 q.cost ∧
    (expected p 15 q.cost = 889525386037219 / 87978515625000 ↔
      p = fair A ℚ ∧ Minimax.worst (boxLaw 5 5) 15 q = 0) := by
  have hh := upper15 hp hs hl he
  have hj := equality15 hp hs hl he
  rw [reference_minus hs,baseline15] at hh hj
  rw [← hj]
  constructor
  · linarith
  · constructor <;> intro hx <;> linarith

def attainable (p : A → ℚ) : Set ℚ :=
  {z | ∃ (T : Type) (ft : Fintype T) (r : Policy A (Box 5 5) T),
    letI := ft
    r.legal ∧ r.exactThrough (boxLaw 5 5) 15 ∧ expected p 15 (economy r) = z}

/-- The hypothesis has exactly the type of CF6753.Sparse.Horizon.delta15.
This small replay does not rerun the seven witness proofs. -/
theorem sharp15 (attain : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0)
    (hp : ∀ a, 0 ≤ p a) :
    IsGreatest (attainable p) (envelope p 15) := by
  constructor
  · obtain ⟨T,ft,r,hl,he,hz⟩ := attain.1
    letI := ft
    exact ⟨T,ft,r,hl,he,expected_tight (by decide) hp hl he hz⟩
  · rintro z ⟨T,ft,r,hl,he,rfl⟩
    letI := ft
    exact upper_policy (by decide) hp hl he

theorem sharp_uniform15 (attain : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0) :
    IsGreatest (attainable (fair A ℚ)) (3035774897 / 47607421875) := by
  rw [← uniform15]
  exact sharp15 attain (fun a => (fair_pos a).le)

/-- The expected optimum for a single full-support input law already
implies simultaneous attainment for every fixed word. -/
theorem equivalence15 :
    IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0 ↔
      IsGreatest (attainable (fair A ℚ)) (3035774897 / 47607421875) := by
  refine ⟨sharp_uniform15,?_⟩
  intro h
  obtain ⟨T,ft,r,hl,he,hv⟩ := h.1
  letI := ft
  have hz := ((equality15 (fun a => (fair_pos a).le) fair_mass hl he).mp hv).2
  exact ⟨⟨T,ft,r,hl,he,hz⟩,fun _ ha => Minimax.achieved_nonneg _ _ ha⟩

end Five
end Draws
