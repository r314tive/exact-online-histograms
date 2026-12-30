import Reading

/-!
Comparison of the two ways in which an unordered pair of counts can move.
Weights are unnormalised. Outer and inner weights add up to the mass of
the two selected letters.
-/
namespace Draws.Path
variable {a b c d : ℚ} {k l : ℕ}

def norm (a b : ℚ) (k : ℕ) := a^k + b^k

def post (a b : ℚ) (k : ℕ) := a^k / norm a b k

def out (a b : ℚ) (k : ℕ) := norm a b (k+1) / norm a b k

theorem norm_pos (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) : 0 < norm a b k :=
  add_pos_of_pos_of_nonneg (pow_pos ha k) (pow_nonneg hb _)

theorem post_mul (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) :
    post a b k * norm a b k = a^k := div_mul_cancel₀ _ (norm_pos ha hb k).ne'

theorem out_mul (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) :
    out a b k * norm a b k = norm a b (k+1) := div_mul_cancel₀ _ (norm_pos ha hb k).ne'

theorem out_pos (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) : 0 < out a b k :=
  div_pos (norm_pos ha hb _) (norm_pos ha hb k)

theorem out_le (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) : out a b k ≤ a+b := by
  rw [out,div_le_iff₀ (norm_pos ha hb k)]
  simp only [norm,pow_succ]
  linarith [mul_nonneg ha.le (pow_nonneg hb k),mul_nonneg hb (pow_nonneg ha.le k)]

theorem out_zero (a b : ℚ) : out a b 0 = (a+b)/2 := by
  simp [out,norm,one_add_one_eq_two]

theorem out_id (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) :
    out a b k = b + (a-b) * post a b k := by
  apply mul_right_cancel₀ (norm_pos ha hb k).ne'
  rw [out_mul ha hb,add_mul,mul_assoc,post_mul ha hb]
  simp only [norm,pow_succ]
  ring

theorem post_half (ha : 0 < a) (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    1 ≤ 2*post a b k := by
  apply le_of_mul_le_mul_right _ (norm_pos ha hb k)
  rw [mul_assoc,post_mul ha hb,norm]
  linarith [pow_le_pow_left₀ hb hab k]

theorem post_strict (ha : 0 < a) (hb : 0 ≤ b) (hab : b < a) (hk : k ≠ 0) :
    1 < 2*post a b k := by
  apply lt_of_mul_lt_mul_right _ (norm_pos ha hb k).le
  rw [mul_assoc,post_mul ha hb,norm]
  linarith [pow_lt_pow_left₀ hab hb hk]

theorem post_pair (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d)
    (hca : c ≤ a) (hbd : b ≤ d) (k : ℕ) : post c d k ≤ post a b k := by
  rw [post,post,div_le_div_iff₀ (norm_pos hc hd k) (norm_pos ha hb k)]
  simp only [norm]
  have h := mul_le_mul (pow_le_pow_left₀ hc.le hca k) (pow_le_pow_left₀ hb hbd k)
    (pow_nonneg hb _) (pow_nonneg ha.le _)
  linarith

theorem post_depth (ha : 0 < a) (hb : 0 ≤ b) (hab : b ≤ a) (h : l ≤ k) :
    post a b l ≤ post a b k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    rw [post,post,div_le_div_iff₀ (norm_pos ha hb _) (norm_pos ha hb _)]
    simp only [norm,pow_succ]
    linarith [mul_le_mul_of_nonneg_left hab (mul_nonneg (pow_nonneg ha.le k) (pow_nonneg hb k))]

theorem out_mono (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hs : a+b = c+d) (hca : c ≤ a) (hdc : d ≤ c) (h : l ≤ k) :
    out c d l ≤ out a b k := by
  have hbd : b ≤ d := by linarith
  have hab := hbd.trans (hdc.trans hca)
  have hd := hb.trans hbd
  have hr := (post_pair ha hb hc hd hca hbd l).trans (post_depth ha hb hab h)
  rw [out_id ha hb,out_id hc hd]
  linarith [mul_nonneg (sub_nonneg.mpr hdc) (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr (post_half ha hb hab k)),
    congrArg (fun z => z * post a b k) hs]

theorem out_strict (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hs : a+b = c+d) (hca : c < a) (hdc : d ≤ c) (h : l ≤ k) (hk : k ≠ 0) :
    out c d l < out a b k := by
  have hbd : b ≤ d := by linarith
  have hab := lt_of_le_of_lt (hbd.trans hdc) hca
  have hd := hb.trans hbd
  have hr := (post_pair ha hb hc hd hca.le hbd l).trans (post_depth ha hb hab.le h)
  rw [out_id ha hb,out_id hc hd]
  linarith [mul_nonneg (sub_nonneg.mpr hdc) (sub_nonneg.mpr hr),
    mul_pos (sub_pos.mpr hca) (sub_pos.mpr (post_strict ha hb hab hk)),
    congrArg (fun z => z * post a b k) hs]

theorem split_identity (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) (u v r s : ℚ) :
    (a^(k+1)*(a*u+b*r) + b^(k+1)*(b*v+a*s)) / norm a b (k+1) =
    out a b (k+1) * ((a^(k+2)*u + b^(k+2)*v) / norm a b (k+2)) +
    (a+b-out a b (k+1)) * ((a^k*r + b^k*s) / norm a b k) := by
  have hh : (a+b-out a b (k+1))*norm a b (k+1) = a*b*norm a b k := by
    rw [sub_mul,out_mul ha hb]
    simp only [norm,pow_succ]
    ring
  apply mul_right_cancel₀ (norm_pos ha hb (k+1)).ne'
  rw [div_mul_cancel₀ _ (norm_pos ha hb _).ne',add_mul,
      mul_right_comm (out a b (k+1)),out_mul ha hb,mul_div_cancel₀ _ (norm_pos ha hb _).ne',
      mul_right_comm (a+b-_),hh,mul_assoc (a*b),mul_div_cancel₀ _ (norm_pos ha hb _).ne']
  simp only [pow_succ]
  ring

end Draws.Path
