import GradeGain

/-!
Extremal price of one guaranteed copy of each label, relative to the
product of the source probabilities. The rational spike approximations
also apply when r=0, without a separate limiting argument.
-/
namespace Draws.Conditioned
open Finset Stability
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {p : A → ℚ}

def price (A : Type) [Fintype A] (r : ℕ) :=
  rise r (Fintype.card A) * (∏ i, fair A ℚ i) / ((r:ℚ)+1)

def cover (p : A → ℚ) (r : ℕ) := mean p (r+Fintype.card A) covered 0

def multiplier (A : Type) [Fintype A] [DecidableEq A] (r : ℕ) :=
  price A r / cover (fair A ℚ) r

theorem rising (r m : ℕ) : 0 < rise r m := by
  induction m with
  | zero => rw [rise]; exact zero_lt_one
  | succ m ih => rw [rise]; exact mul_pos (by positivity) ih

omit [DecidableEq A] in
theorem price_pos (r : ℕ) : 0 < price A r :=
  div_pos (mul_pos (rising _ _) product_fair) (by positivity)

theorem compare_price (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i=1) (r : ℕ) (i : A) :
    price A r * (p i)^r * factor p ≤ cover p r ∧ cover p r ≤ price A r * factor p := by
  have he : factor p * (∏ i, fair A ℚ i) = ∏ i, p i :=
    div_mul_cancel₀ _ product_fair.ne'
  have hu := cover_limit hp hs r i
  rw [← he] at hu
  unfold price
  exact ⟨le_trans (le_of_eq (by ring)) hu.1,hu.2.trans_eq (by ring)⟩

omit [DecidableEq A] in
theorem factor_one : factor (fair A ℚ) = 1 := div_self product_fair.ne'

theorem positive_cover (r : ℕ) : 0 < cover (fair A ℚ) r := by
  let i := Classical.arbitrary A
  have hu := (compare_price (p:=fair A ℚ) (fun j => (fair_pos j).le) fair_mass r i).1
  rw [factor_one,mul_one] at hu
  exact lt_of_lt_of_le (mul_pos (price_pos _) (pow_pos (fair_pos _) _)) hu

theorem bernoulli {t : ℚ} (ht : 0 ≤ 1-t) (r : ℕ) : 1-r*t ≤ (1-t)^r := by
  simpa only [show 4*(t/4)=t by ring] using
    (show 1-r*(4*(t/4)) ≤ (1-4*(t/4))^r by
      rw [mul_comm (r:ℚ)]
      exact lower_power (t/4) (by linarith) r)

theorem nearly_one {x y : ℚ} (hx : 0 < x) (h : y < x) (r : ℕ) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧ y < x*(1-t)^r := by
  let t := min (1/2:ℚ) ((x-y)/(x*(r+1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr h) (by positivity))
  have hs : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have he : t*(x*(r+1)) ≤ x-y := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨t,ht,hs,lt_of_lt_of_le (by linarith [mul_pos ht hx])
    (mul_le_mul_of_nonneg_left (bernoulli (sub_nonneg.mpr hs.le) r) hx.le)⟩

omit [Nonempty A] [DecidableEq A] in
theorem product_pos (hp : ∀ i, 0 < p i) : 0 < ∏ i, p i :=
  lt_of_le_of_ne (nn_product univ (fun i => (hp i).le))
    (Ne.symm (prod_ne_zero_iff.mpr (fun i _ => (hp i).ne')))

theorem approach_price (r : ℕ) {y : ℚ} (hy : y < price A r) :
    ∃ p : A → ℚ, (∀ a, 0 < p a) ∧ (∑ i, p i)=1 ∧ y * factor p < cover p r := by
  let i := Classical.arbitrary A
  obtain ⟨t,ht,hs,he⟩ := nearly_one (price_pos r) hy r
  let p := mix (spike i) (fair A ℚ) t
  have hp (a : A) : 0 < p a :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.le) (spike_nn _ _))
      (mul_pos ht (fair_pos _))
  have hk : ∑ a, p a = 1 := by
    simp only [p,mix,sum_add_distrib,← mul_sum,spike_mass,fair_mass]
    ring
  have hu : 1-t ≤ p i := by
    simp only [p,mix,spike,if_pos rfl,if_true,mul_one]
    exact le_add_of_nonneg_right (mul_pos ht (fair_pos i)).le
  have hv : y < price A r * (p i)^r := he.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hs.le) hu _) (price_pos _).le)
  have hf : 0 < factor p := div_pos (product_pos hp) product_fair
  exact ⟨p,hp,hk,(mul_lt_mul_of_pos_right hv hf).trans_le
    (compare_price (fun a => (hp a).le) hk r i).1⟩

def factors (A : Type) [Fintype A] [DecidableEq A] (r : ℕ) : Set ℚ :=
  {c | ∀ p : A → ℚ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    cover p r ≤ c * factor p * cover (fair A ℚ) r}

theorem least_factor (r : ℕ) : IsLeast (factors A r) (multiplier A r) := by
  constructor
  · intro p hp hs
    have hu := (compare_price hp hs r (Classical.arbitrary A)).2
    rw [multiplier,mul_right_comm,div_mul_cancel₀ _ (positive_cover _).ne']
    exact hu
  · intro c hc
    apply (div_le_iff₀ (positive_cover _)).mpr
    by_contra hn
    obtain ⟨p,hp,hs,h⟩ := approach_price r (not_le.mp hn)
    rw [mul_right_comm] at h
    exact (not_le.mpr h) (hc p (fun i => (hp i).le) hs)

end Draws.Conditioned
