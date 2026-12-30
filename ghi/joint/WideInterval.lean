import ReadStart
import TableResidual

/-! A direct comparison with the bound that holds for every optimal policy. -/
namespace Draws.Recorded
open CF6753

def wide : ℚ := 1605102442283127218039/56932761600000000000000

theorem larger : 24 * Cylinder.radius < wide ∧ wide < 25 * Cylinder.radius := by
  unfold wide Cylinder.radius
  norm_num

theorem expanded (hc : Covers) (hq : Quoted (Numeric.vec 3 2 0 0 0) wide) :
    Available wide := available (by decide +kernel) hc hq

theorem all_choices (h : Available wide) :
    ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T), letI := ft
      Cylinder.Optimal q ∧ ∃ w : Word5, w.length = 14 ∧
        ∀ δ : ℚ, 0 ≤ δ → δ ≤ wide →
        ∃ r : Policy A Y (Cylinder.Replica w T),
          Cylinder.PointCost r w δ ∧
          (∀ v a y, r.answer v a y = q.answer v a y) ∧
          Minimax.worst (boxLaw 5 5) 15 r = δ ∧
          ∀ p : A → ℚ, (∀ a, 0 ≤ p a) →
            envelope p 15 - expected p 15 (economy r) = Cylinder.prob p w * δ := by
  obtain ⟨T,ft,q,hq,w,hw,hb⟩ := h
  letI := ft
  refine ⟨_,ft,q,hq,w,hw,?_⟩
  intro δ hd hu
  have hh := Cylinder.isolate hq hw hd (hu.trans hb)
  exact ⟨_,hh.1,hh.2,hh.1.worst,hh.1.gap⟩
end Draws.Recorded
