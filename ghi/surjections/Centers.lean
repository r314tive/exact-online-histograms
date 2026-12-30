import LowerTail

/-!
Two elementary association inequalities, including zero-weight branches.
The averages are finite and all the arithmetic is over the rationals.
-/
namespace Draws.Conditioned
open Finset
variable {A : Type}

def center (s : Finset A) (f : A → ℚ) : ℚ := (∑ i ∈ s, f i) / s.card

theorem times_size (s : Finset A) (f : A → ℚ) :
    (s.card:ℚ) * center s f = ∑ i ∈ s, f i := by
  by_cases h : s.Nonempty
  · exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (card_pos.mpr h)).ne'
  simp [not_nonempty_iff_eq_empty.mp h]

theorem center_mono {s : Finset A} {f g : A → ℚ} (h : ∀ i ∈ s, f i ≤ g i) :
    center s f ≤ center s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem center_eq {s : Finset A} {f : A → ℚ} {c : ℚ} (hs : s.Nonempty)
    (h : ∀ i ∈ s, f i = c) : center s f = c := by
  rw [center,sum_congr rfl h,sum_const,nsmul_eq_mul]
  have hn : (0:ℚ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [mul_comm, mul_div_cancel_right₀ _ hn.ne']

theorem center_insert [DecidableEq A] {s : Finset A} {f : A → ℚ} {a : A}
    (hs : s.Nonempty) (ha : a ∉ s) (h : ∀ i ∈ s, f i ≤ f a) :
    center s f ≤ center (insert a s) f := by
  have hc : center s f ≤ f a :=
    (center_mono (g:=fun _ => f a) h).trans_eq (center_eq hs (fun _ _ => rfl))
  have ht := times_size s f
  conv_rhs => rw [center,sum_insert ha,card_insert_of_not_mem ha]
  have hn : (0:ℚ) < ↑(s.card+1) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [le_div_iff₀ hn,Nat.cast_succ]
  linarith

def aligned (s : Finset A) (f g : A → ℚ) :=
  ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (f i-f j)*(g i-g j)

theorem center_product {s : Finset A} {f g : A → ℚ} (h : aligned s f g) :
    center s f * center s g ≤ center s (fun i => f i*g i) := by
  by_cases hs : s.Nonempty
  · have hn : (0:ℚ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
    have hm : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i-f j)*(g i-g j) :=
      sum_nonneg fun i hi => sum_nonneg fun j hj => h i hi j hj
    have hu : ∀ i j, (f i-f j)*(g i-g j) =
        f i*g i - f i*g j - g i*f j + f j*g j := by intros;ring
    simp only [hu,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      ← mul_sum,← sum_mul] at hm
    simp only [center,div_mul_div_comm]
    rw [div_le_div_iff₀ (mul_pos hn hn) hn]
    have hh : (∑ i ∈ s, f i)*(∑ i ∈ s, g i) ≤ s.card * ∑ i ∈ s, f i*g i := by
      linarith
    linarith [mul_le_mul_of_nonneg_right hh hn.le]
  simp [center,not_nonempty_iff_eq_empty.mp hs]

def mixture (a x y : ℚ) := a*x + (1-a)*y

theorem mix_left {a x y : ℚ} (ha : a ≤ 1) (h : x ≤ y) : x ≤ mixture a x y := by
  unfold mixture
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]

theorem mix_right {a x y : ℚ} (ha : 0 ≤ a) (h : x ≤ y) : mixture a x y ≤ y := by
  unfold mixture
  linarith [mul_nonneg ha (sub_nonneg.mpr h)]

theorem mix_mono {a x y u v : ℚ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (h : x ≤ u) (k : y ≤ v) : mixture a x y ≤ mixture a u v :=
  add_le_add (mul_le_mul_of_nonneg_left h ha)
    (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hb))

theorem mix_product {a x y u v : ℚ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (h : x ≤ y) (k : u ≤ v) :
    mixture a x y * mixture a u v ≤ mixture a (x*u) (y*v) := by
  unfold mixture
  linarith [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb))
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k))]

end Draws.Conditioned
