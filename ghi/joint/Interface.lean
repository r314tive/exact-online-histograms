import Cylinder15
import FinalConditional
import WordAudit

/-! Composition in the original finite rational policy model. Each field
is phrased using the definitions from its own source module. -/
namespace Draws.Joint
open CF6753 Five Path Distribution

def oneMachine : Prop :=
  ∃ (T : Type) (ft : Fintype T) (r : Policy A (Box 5 5) T), letI := ft
    r.legal ∧ r.exactThrough (boxLaw 5 5) 15 ∧ Minimax.worst (boxLaw 5 5) 15 r = 0 ∧
    (∀ n < 15, WordMoments.score r n = 0) ∧
    (∀ p : A → ℚ, (∀ a, 0 ≤ p a) →
       expected p 15 (economy r) = envelope p 15 ∧
       ∀ t, tailPr p 15 (economy r) t = tailPr p 15 margin t) ∧
    (∀ t, tailPr (fair A ℚ) 15 (economy r) t = best t) ∧
    9336101934552/68741768798828125 ≤ avg (fair A ℚ) 14 (Cylinder.joint r (Peak.ones 5)) [] ∧
    ∃ w : Input 5, w.length = 14 ∧
      2994520/2654090439 ≤ Cylinder.joint r (Peak.ones 5) w

theorem simultaneously (attain : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0) :
    oneMachine := by
  obtain ⟨T,ft,r,hl,he,hz⟩ := attain.1
  letI := ft
  have h : Cylinder.Optimal r := ⟨hl,he,hz⟩
  refine ⟨T,ft,r,hl,he,hz,(WordMoments.all_scores_iff hl 15).mpr ⟨he,hz⟩,
    ?_,?_,Cylinder.full_mean h,Cylinder.compulsory h⟩
  · intro p hp
    exact ⟨expected_tight (by decide) hp hl he hz,fun t => tight_policy hp hl he hz (hitAt t)⟩
  · intro t
    exact (tight_policy (fun a => (fair_pos a).le) hl he hz (hitAt t)).trans (certificate t)

structure Results : Prop where
  machine : oneMachine
  raw : IsLeast (cappedReads 5 15) (733295/72072)
  uniform : IsGreatest (attainable (fair A ℚ)) (3035774897/47607421875)
  fixed : ∀ p : A → ℚ, (∀ a, 0 ≤ p a) → IsGreatest (attainable p) (envelope p 15)
  quadratic : IsGreatest (Stability.policySlopes 5 15) (5/4)
  transfer : IsLeast (Conditioned.exactFactors 5 9) (78125/8007)
  trade : ∀ δ : ℚ, 0 ≤ δ → δ ≤ 2994520/2654090439 →
    IsLeast (Cylinder.losses δ) (δ/6103515625)

theorem from_minimum (attain : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0) :
    Results :=
  ⟨simultaneously attain,raw15 attain,sharp_uniform15 attain,
    fun _ hp => Five.sharp15 attain hp,Stability.best_slope15 attain,
    Conditioned.sharp_actual15 attain,fun _ => Cylinder.exact_trade15 attain⟩

#print axioms simultaneously
#print axioms from_minimum
end Draws.Joint
