import QuoteHead
import Isolated

/-!
A compulsory private event and a sharp conversion between worst and
uniform-mean excess. The interval displayed is guaranteed. Maximality
of its right endpoint in the policy model is not claimed.
-/
namespace Draws.Cylinder
open Finset Five Stability CF6753
variable {S : Type} [Fintype S] {q : Policy A (Box 5 5) S} {δ : ℚ}

def radius : ℚ := 2994520/2654090439

theorem full_mean (h : Optimal q) :
    9336101934552/68741768798828125 ≤ avg (fair A ℚ) 14 (joint q (Peak.ones 5)) [] := by
  have he : hist ([] : Input 5)=0 := by ext; simp [hist]
  exact front_low h (k:=5) rfl (by rw [he]; exact combined_head)

theorem compulsory (h : Optimal q) :
    ∃ w : Input 5, w.length=14 ∧ radius ≤ joint q (Peak.ones 5) w := by
  let v : Input 5 := [2,3,3,4,4]
  have hx : hist v = ![0,0,1,2,2] := by decide +kernel
  have ht : root (hist v) (3791644/29326171875) radius := by
    rw [hx]; exact S00122.quote
  obtain ⟨u,hu,hu'⟩ := (root_bounds ht h rfl).2
  exact ⟨v++u,by simp [v,hu],hu'⟩

theorem interval (h : Optimal q) :
    ∃ w : Input 5, w.length=14 ∧ ∀ ε : ℚ, 0 ≤ ε → ε ≤ radius →
      ∃ r : Policy A (Box 5 5) (Replica w S),
        PointCost r w ε ∧ (∀ u a y, r.answer u a y = q.answer u a y) ∧
        Minimax.worst (boxLaw 5 5) 15 r = ε ∧
        ∀ p : A → ℚ, (∀ a, 0 ≤ p a) →
          envelope p 15 - expected p 15 (economy r) = prob p w * ε := by
  obtain ⟨w,hw,hv⟩ := compulsory h
  refine ⟨w,hw,?_⟩
  intro ε he hb
  have hh := isolate h hw he ((hb.trans hv).trans (joint_le h.legal _ w))
  exact ⟨_,hh.1,hh.2,hh.1.worst,hh.1.gap⟩

def losses (ε : ℚ) : Set ℚ :=
  {z | ∃ (T : Type) (ft : Fintype T) (r : Policy A (Box 5 5) T), letI := ft
    r.legal ∧ r.exactThrough (boxLaw 5 5) 15 ∧ Minimax.worst (boxLaw 5 5) 15 r = ε ∧
      3035774897/47607421875 - expected (fair A ℚ) 15 (economy r) = z}

theorem floor15 (ε : ℚ) : ∀ z ∈ losses ε, ε/6103515625 ≤ z := by
  rintro z ⟨T,ft,r,hl,he,hz,rfl⟩
  letI := ft
  have hu : ∀ i, (1/5:ℚ) ≤ fair A ℚ i := fun i => by simp [fair,A]
  have hb := lost (by decide) (by norm_num) hu fair_mass hl he
  rw [hz,uniform15] at hb
  exact le_trans (le_of_eq (by ring)) hb

theorem exact_trade15 (attain : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0)
    (hd : 0 ≤ δ) (hu : δ ≤ radius) :
    IsLeast (losses δ) (δ/6103515625) := by
  obtain ⟨T,ft,r,hl,he,hz⟩ := attain.1
  letI := ft
  obtain ⟨w,hw,hh⟩ := interval (q:=r) ⟨hl,he,hz⟩
  obtain ⟨s,hs,_,hv,hg⟩ := hh δ hd hu
  refine ⟨⟨_,inferInstance,s,hs.legal,hs.exact,hv,?_⟩,floor15 δ⟩
  have hb := hg (fair A ℚ) (fun i => (fair_pos i).le)
  rw [uniform15,fair_word] at hb
  exact hb.trans (by rw [hw]; ring)

end Draws.Cylinder
