import Digits

/-!
The uniform input experiment at a threshold of k/72072 reads. The scale is
a common multiple of every sample denominator on the first fifteen steps.
-/
namespace Draws.Distribution
open Finset Draws.Path Draws.Five

def scale : ℕ := 72072
def rate (n : ℕ) := if n < 5 then 0 else scale / (n+1).choose 5
def weight (n : ℕ) (x : X) := rate n * gain x

def packed : ℕ → ℕ → X → ℕ
  | 0, _, _ => 1
  | r+1, n, x => (∑ i, packed r (n+1) (bump x i)) <<< (35*weight n x)

def tally : ℕ → ℕ → X → ℕ → ℕ
  | 0, _, _, k => if k=0 then 1 else 0
  | r+1, n, x, k => ∑ i, tally r (n+1) (bump x i) (k-weight n x)

theorem encoded (r n : ℕ) (x : X) (k : ℕ) :
    Good k (5^r) (packed r n x) (tally r n x k) := by
  induction r generalizing n x k with
  | zero => rw [packed,tally,pow_zero];exact atom k
  | succ r ih =>
    rw [packed,tally,Fin.sum_univ_five,Fin.sum_univ_five]
    have h (i : A) := ih (n+1) (bump x i) (k-weight n x)
    have hf := ((((h 0).plus (h 1)).plus (h 2)).plus (h 3)).plus (h 4)
    rw [show (5:ℕ)^(r+1) = 5^r+5^r+5^r+5^r+5^r by ring]
    exact Good.shift _ hf

theorem lookup (k : ℕ) : read (packed 15 0 0) k = tally 15 0 0 k :=
  (encoded 15 0 0 k).value (by decide +kernel)

def point (k : ℕ) := (k:ℚ)/(scale:ℚ)

theorem scale_pos : (0:ℚ) < scale := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem coefficient :
    ∀ n : Fin 15, point (rate n) = if n.val < 5 then 0 else 1 / ((n.val+1).choose 5 : ℚ) := by
  decide +kernel

theorem weight_eq (n : ℕ) (hn : n < 15) (x : X) :
    point (weight n x) = increment 5 n (gain x) := by
  have he := coefficient ⟨n,hn⟩
  rw [weight,point,Nat.cast_mul,mul_div_right_comm,← point,he]
  simp only [increment]
  split <;> ring

theorem point_add (a b : ℕ) : point a + point b = point (a+b) := by
  simp only [point,Nat.cast_add,add_div]

theorem point_le (k s : ℕ) : point k ≤ point s ↔ k ≤ s := by
  rw [point,point,div_le_div_iff_of_pos_right scale_pos,Nat.cast_le]

def ceilNat (q : ℚ) : ℕ := ((q.num + q.den - 1) / (q.den : ℤ)).toNat

theorem ceilNat_le (q : ℚ) (s : ℕ) : ceilNat q ≤ s ↔ q ≤ (s:ℚ) := by
  have hd : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  rw [ceilNat,Int.toNat_le,Int.ediv_le_iff_le_mul hd]
  have hh : q ≤ (s:ℚ) ↔ q.num ≤ (s:ℤ)*q.den := by
    conv_lhs => lhs;rw [← Rat.num_div_den q]
    rw [div_le_iff₀ (Nat.cast_pos.mpr q.den_pos)]
    norm_cast
  rw [hh]
  omega

def cut (t : ℚ) := ceilNat (t*scale)

theorem cut_le (t : ℚ) (s : ℕ) : cut t ≤ s ↔ t ≤ point s := by
  rw [cut,ceilNat_le,point,le_div_iff₀ scale_pos]

theorem uniform_tally (r n : ℕ) (hr : n+r ≤ 15) (x : X) (t : ℚ) (s : ℕ) :
    valAt (test 5 (hit_mono t)) (fair A ℚ) r n (point s) x =
    (tally r n x (cut t-s) : ℚ) / 5^r := by
  induction r generalizing n x s with
  | zero =>
    simp only [valAt,test,hitAt,tally,cut_le,Nat.sub_eq_zero_iff_le,pow_zero,div_one]
    split <;> simp
  | succ r ih =>
    have hn : n < 15 := by omega
    have hu : n+1+r ≤ 15 := by omega
    rw [valAt]
    have h : (test 5 (hit_mono t)).update n (point s) (gain x) =
        point (s+weight n x) := by
      change point s+increment 5 n (gain x) = _
      rw [← weight_eq n hn,point_add]
    simp only [step,h,ih (n+1) hu,tally,Nat.cast_sum,sum_div,Nat.sub_sub]
    apply sum_congr rfl
    intro i _
    rw [show fair A ℚ i = 1/5 by simp [fair,A],pow_succ]
    ring

theorem tail_formula (t : ℚ) :
    tailPr (fair A ℚ) 15 margin t = (read (packed 15 0 0) (cut t) : ℚ) / 5^15 := by
  have hh := uniform_tally 15 0 (by decide) 0 t 0
  rw [lookup]
  unfold tailPr utility
  rw [expectation (by decide) (hit_mono _)]
  simpa only [List.length_nil,show hist ([] : Input 5) = 0 by ext;simp [hist],
    show earned margin ([] : Input 5) = point 0 by simp [earned,point]] using hh

end Draws.Distribution
