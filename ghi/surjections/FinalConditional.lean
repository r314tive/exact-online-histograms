import AllThresholds

/-!
Sharp transfer to all 8035 values of the distribution checked in Chunked.
Here cover means that every letter has appeared by time 14. In particular
it is not the event that the given policy happened to save a read.
-/
namespace Draws.Conditioned
open Finset Path Stability Five CF6753
variable {S : Type} [Fintype S] {q : Policy A (Box 5 5) S} {p : A → ℚ}

theorem multiplier15 : multiplier A 9 = 78125/8007 := by
  have hc : cover (fair A ℚ) 9 = uniformCover := uniform_cover
  rw [multiplier,hc,price]
  unfold fair
  rw [prod_const,card_univ]
  decide +kernel

theorem sharp15 : IsLeast (tailFactors 5 9) (78125/8007) := by
  rw [← multiplier15]; exact least_tail_factor (by decide) _

theorem sharp_actual15 (attain : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0) :
    IsLeast (exactFactors 5 9) (78125/8007) := by
  rw [← multiplier15]
  exact least_actual (by decide) attain

theorem conditional15 (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i=1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) {t : ℚ} (ht : 0 < t) :
    tailPr p 15 (economy q) t * (192360168/244140625) ≤
      Distribution.best t * coverChance p := by
  have hu : tailPr p 15 margin t * coverChance (fair A ℚ) ≤
      tailPr (fair A ℚ) 15 margin t * coverChance p :=
    conditional_tail (by decide) hp hs 9 ht
  rw [uniform_cover,Distribution.certificate] at hu
  exact (mul_le_mul_of_nonneg_right (any_policy hp (hit_mono t) hl he)
    (by norm_num : (0:ℚ) ≤ 192360168/244140625)).trans hu

theorem product15 (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i=1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) {t : ℚ} (ht : 0 < t) :
    tailPr p 15 (economy q) t ≤ (78125/8007) * (3125 * ∏ i, p i) * Distribution.best t := by
  have hu : tailPr p 15 (economy q) t ≤ multiplier A 9 * factor p *
      tailPr (fair A ℚ) 15 margin t := actual_bounds (by decide) 9 S q hl he p hp hs t ht
  rw [factor_formula,Fintype.card_fin,multiplier15,Distribution.certificate] at hu
  norm_num at hu
  exact hu

end Draws.Conditioned
