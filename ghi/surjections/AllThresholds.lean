import CoverPrice

/-!
Sharp universal correction to the product bound for positive tails.
The family of admissible coefficients is exactly the one for coverage.
No attainability assumption is needed for either direction on envelopes.
-/
namespace Draws.Conditioned
open Finset Path Stability CF6753
variable {m : ℕ} [NeZero m] {r : ℕ} {p : Fin m → ℚ}

omit [NeZero m] in
theorem tail_nn (hp : ∀ i, 0 ≤ p i) (d : ℕ) (f : Input m → ℚ) (t : ℚ) :
    0 ≤ tailPr p d f t := by
  have ha (k : ℕ) (w : Input m) : 0 ≤ avg p k (fun v => hitAt t (earned f v)) w := by
    induction k generalizing w with
    | zero => rw [avg,hitAt]; split <;> simp
    | succ k ih => exact sum_nonneg fun a _ => mul_nonneg (hp a) (ih _)
  exact ha d []

theorem low_threshold (hm : 2 ≤ m) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i=1) (r : ℕ) :
    tailPr p (r+m+1) margin (firstGain m (r+m)) = cover p r := by
  have ht : 0 < firstGain m (r+m) :=
    div_pos one_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  rw [first_tail hm (by omega) hp hs ht le_rfl,cover,Fintype.card_fin]

theorem conditional_tail (hm : 2 ≤ m) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i=1)
    (r : ℕ) {t : ℚ} (ht : 0 < t) :
    tailPr p (r+m+1) margin t * cover (fair (Fin m) ℚ) r ≤
      tailPr (fair (Fin m) ℚ) (r+m+1) margin t * cover p r := by
  simp only [cover,Fintype.card_fin]
  exact tail_cover hm (by omega) hp hs ht

def tailFactors (m r : ℕ) [NeZero m] : Set ℚ :=
  {c | ∀ p : Fin m → ℚ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → ∀ t : ℚ, 0 < t →
    tailPr p (r+m+1) margin t ≤ c * factor p * tailPr (fair (Fin m) ℚ) (r+m+1) margin t}

theorem same_factors (hm : 2 ≤ m) (r : ℕ) : tailFactors m r = factors (Fin m) r := by
  ext c
  constructor
  · intro hc p hp hs
    have hu : 0 < firstGain m (r+m) :=
      div_pos one_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    rw [← low_threshold hm hp hs,← low_threshold hm (fun i => (fair_pos i).le) fair_mass]
    exact hc p hp hs _ hu
  · intro hc p hp hs t ht
    apply le_of_mul_le_mul_right _ (positive_cover (A:=Fin m) r)
    refine (conditional_tail hm hp hs r ht).trans ?_
    have h := mul_le_mul_of_nonneg_left (hc p hp hs)
      (tail_nn (fun i => (fair_pos i).le) (r+m+1) (margin (m:=m)) t)
    exact h.trans_eq (by ring)

theorem least_tail_factor (hm : 2 ≤ m) (r : ℕ) :
    IsLeast (tailFactors m r) (multiplier (Fin m) r) := by
  rw [same_factors hm]; exact least_factor r

def exactFactors (m r : ℕ) [NeZero m] : Set ℚ :=
  {c | ∀ (T : Type) [Fintype T] (q : Policy (Fin m) (Box m m) T),
    q.legal → q.exactThrough (boxLaw m m) (r+m+1) → ∀ p : Fin m → ℚ,
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → ∀ t : ℚ, 0 < t →
    tailPr p (r+m+1) (economy q) t ≤
      c * factor p * tailPr (fair (Fin m) ℚ) (r+m+1) margin t}

theorem actual_bounds (hm : 2 ≤ m) (r : ℕ) : multiplier (Fin m) r ∈ exactFactors m r := by
  intro T ft q hl he p hp hs t ht
  exact (any_policy hp (hit_mono t) hl he).trans ((least_tail_factor hm r).1 p hp hs t ht)

theorem least_actual (hm : 2 ≤ m)
    (attain : IsLeast (Minimax.achieved (boxLaw m m) (r+m+1)) 0) :
    IsLeast (exactFactors m r) (multiplier (Fin m) r) := by
  refine ⟨actual_bounds hm r,?_⟩
  intro c hc
  apply (least_tail_factor hm r).2
  intro p hp hs t ht
  obtain ⟨T,ft,q,hl,he,h⟩ := attain.1
  letI := ft
  exact le_trans (le_of_eq (tight_policy hp hl he h (hitAt t)).symm) (hc T q hl he p hp hs t ht)

end Draws.Conditioned
