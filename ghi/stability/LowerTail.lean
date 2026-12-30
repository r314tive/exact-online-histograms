import Crown
import Threshold15

/-!
Sharp loss in extending a mean inequality to the event of any positive
saving. An explicit law refutes the uncorrected product inequality.
-/
namespace Draws.Stability
open Finset Path Five
variable {p : A → ℚ}

def coverChance (p : A → ℚ) : ℚ := mean p 14 covered 0

def uniformCover : ℚ := 192360168 / 244140625

def constant15 : ℚ := 78125/8007

def corner (t : ℚ) : A → ℚ := ![1-4*t,t,t,t,t]

theorem corner_mass (t : ℚ) : ∑ i, corner t i = 1 := by
  simp only [Fin.sum_univ_five,corner]
  simp
  ring

theorem corner_pos {t : ℚ} (ht : 0 < t) (hu : t < 1/4) (i : A) : 0 < corner t i := by
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide
  rcases hh with rfl|rfl|rfl|rfl|rfl <;> simp [corner] <;> linarith

theorem corner_mul (t : ℚ) : (∏ i, corner t i) = (1-4*t) * t^4 := by
  rw [Fin.prod_univ_five]
  simp [corner]
  ring

theorem first_range (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {t : ℚ} (ht : 0 < t) (hu : t ≤ 1/3003) :
    tailPr p 15 margin t = coverChance p := by
  have hh : firstGain 5 14 = 1/3003 := by decide +kernel
  exact first_tail (by decide +kernel) (by decide +kernel : 5 ≤ 14) hp hs ht (hu.trans_eq hh.symm)

theorem uniform_cover : coverChance (fair A ℚ) = uniformCover := by
  rw [← first_range (fun i => (fair_pos i).le) fair_mass
    (by decide +kernel : (0:ℚ)<1/72072) (by decide +kernel)]
  rw [Distribution.certificate]
  exact Distribution.landmarks.2.1.trans (by decide +kernel)

theorem cover_bounds (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (24024:ℚ)*(∏ i, p i)*(p 0)^9 ≤ coverChance p ∧
      coverChance p ≤ 24024*(∏ i, p i) := by
  have h := cover_limit hp hs 9 0
  have hr : rise 9 5 = 240240 := by decide +kernel
  rw [Fintype.card_fin,hr] at h
  change _ ≤ mean p 14 covered 0 ∧ mean p 14 covered 0 ≤ _
  norm_num at h
  constructor <;> linarith

theorem counterexample :
    let p := corner (1/20)
    (∀ i, 0 < p i) ∧ (∑ i, p i)=1 ∧ factor p=1/64 ∧
      1/64 < tailPr p 15 margin (1/3003) := by
  let p := corner (1/20)
  have hp := corner_pos (by decide +kernel : (0:ℚ)<1/20) (by decide +kernel)
  have hs := corner_mass (1/20)
  refine ⟨hp,hs,?_,?_⟩
  · rw [factor_formula,Fintype.card_fin,corner_mul]
    decide +kernel
  · rw [first_range (fun i => (hp i).le) hs (by decide +kernel) le_rfl]
    refine lt_of_lt_of_le ?_ (cover_bounds (fun i => (hp i).le) hs).1
    rw [corner_mul]
    decide +kernel

theorem factor_cover (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    factor p * uniformCover ≤ coverChance p ∧
    coverChance p ≤ constant15 * factor p * uniformCover := by
  constructor
  · rw [← uniform_cover]
    exact cover_factor hp hs 9
  · refine (cover_bounds hp hs).2.trans_eq ?_
    rw [factor_formula,Fintype.card_fin,constant15,uniformCover]
    push_cast; ring

theorem lower_power (t : ℚ) (ht : 0 ≤ 1-4*t) (n : ℕ) :
    1-4*t*n ≤ (1-4*t)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih ht)
    push_cast
    linarith [mul_nonneg (sq_nonneg t) (Nat.cast_nonneg (α:=ℚ) n)]

def coverSlopes : Set ℚ := {c | ∀ p : A → ℚ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    coverChance p ≤ c * factor p * uniformCover}

theorem least_cover : IsLeast coverSlopes constant15 := by
  refine ⟨fun _ hp hs => (factor_cover hp hs).2,?_⟩
  intro c hc
  by_contra hn
  have hu : c < 78125/8007 := not_le.mp hn
  let t := min (1/8:ℚ) ((1-c*(8007/78125))/72)
  have ht : 0 < t := lt_min (by decide +kernel) (by linarith)
  have hh : t < 1/4 := lt_of_le_of_lt (min_le_left _ _) (by decide +kernel)
  have hp := corner_pos ht hh
  have h := (cover_bounds (fun i => (hp i).le) (corner_mass t)).1.trans
    (hc (corner t) (fun i => (hp i).le) (corner_mass t))
  rw [factor_formula,Fintype.card_fin,corner_mul,uniformCover] at h
  have hk : corner t 0 = 1-4*t := by simp [corner]
  rw [hk] at h
  have hv : 0 < (1-4*t)*t^4 := mul_pos (by linarith) (pow_pos ht _)
  have hg : 24024*(1-4*t)^9 ≤ c*3125*(192360168/244140625) := by
    apply le_of_mul_le_mul_right _ hv
    push_cast at h
    linarith
  have ht' : t ≤ (1-c*(8007/78125))/72 := min_le_right _ _
  have hx := lower_power t (by linarith) 9
  push_cast at hx
  linarith

end Draws.Stability
