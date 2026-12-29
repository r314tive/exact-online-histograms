import Sparse.Codec
import CF6753.Binding

/-! Packed hypergeometric answer words. Their correctness and absence
of carry follow from the distribution law and a small scalar check. -/
namespace CF6753.Packed
open Numeric Finset

def pack (f : V → ℕ) : List V → ℕ
  | [] => 0
  | x :: xs => radix * pack f xs + f x

theorem pack_lane {f : V → ℕ} {l : List V} (h : ∀ v ∈ l, f v < limit)
    {i : ℕ} (hi : i < l.length) : lane (pack f l) i = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have ha : f a < radix := lt_trans (h a (by simp)) (by decide)
    cases i with
    | zero => rw [lane_zero,pack,Nat.mul_add_mod,Nat.mod_eq_of_lt ha]; rfl
    | succ i =>
      rw [lane_succ,pack,Nat.mul_add_div rp,Nat.div_eq_of_lt ha,Nat.add_zero]
      exact ih (fun v hv => h v (by simp [hv])) (by simpa using hi)

theorem clean_cons {x n b : ℕ} (h : clean x n) (hb : b < limit) :
    clean (radix * x + b) (n+1) := by
  have hb' : b < radix := lt_trans hb (by decide)
  have hl : limit-1 < radix := by decide
  unfold clean
  rw [repeat_succ]
  let z := (radix * x + b) &&& (radix * repeatLane (limit-1) n + (limit-1))
  have hd : z / radix = x := by
    change z / 2^128 = x
    unfold z
    rw [Nat.and_div_two_pow]
    change (radix * x + b) / radix &&&
      ((radix * repeatLane (limit-1) n + (limit-1)) / radix) = x
    rw [Nat.mul_add_div rp, Nat.mul_add_div rp, Nat.div_eq_of_lt hb',Nat.div_eq_of_lt hl,
      Nat.add_zero,Nat.add_zero]
    exact h
  have hm : z % radix = b := by
    change z % 2^128 = b
    unfold z
    rw [Nat.and_mod_two_pow]
    change (radix * x + b) % radix &&&
      ((radix * repeatLane (limit-1) n + (limit-1)) % radix) = b
    rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hb',Nat.mod_eq_of_lt hl]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow hb
  exact (Nat.div_add_mod z radix).symm.trans (by rw [hd,hm])

theorem pack_clean {f : V → ℕ} {l : List V} (h : ∀ v ∈ l, f v < limit) :
    clean (pack f l) l.length := by
  induction l with
  | nil => simp [clean,pack]
  | cons a t ih =>
    exact clean_cons (ih (fun v hv => h v (by simp [hv]))) (h a (by simp))

theorem atY_pack {f : V → ℕ} (h : ∀ v ∈ draws, f v < limit) (y : Box 5 5)
    (hy : total (val y) = 5) : atY (pack f draws) y = f (val y) := by
  have hi := List.idxOf_lt_length_iff.mpr (mem_draws (val y) hy)
  rw [atY,if_pos hy,pack_lane h hi,List.getElem_idxOf hi]

def valid (n : V) (u : ℕ) : Bool :=
  decide (5 ≤ total n ∧ total n ≤ 14 ∧ 0 < u ∧ u < limit ∧ u % denom n = 0)

def skipWeight (n : V) (u : ℕ) (v : V) := low (tab (weight n u v))
def readWeight (n : V) (u : ℕ) (a : A) (v : V) := weight n u v a - skipWeight n u v

def goals (n : V) (u : ℕ) : ℕ × (Fin 5 → ℕ) :=
  (pack (skipWeight n u) draws, fun a => pack (readWeight n u a) draws)

variable {n : V} {u : ℕ}

theorem valid_facts (h : valid n u = true) :
    5 ≤ total n ∧ total n ≤ 14 ∧ 0 < u ∧ u < limit ∧ u % denom n = 0 :=
  of_decide_eq_true h

theorem eq_weight (h : valid n u = true) (a : A) (y : Box 5 5) (hy : total (val y) = 5) :
    (weight n u (val y) a : ℚ) = u * boxSuffixLaw 5 5 n [a] y := by
  obtain ⟨ht,_,_,_,hd⟩ := valid_facts h
  exact weight_eq n [] u y a ht hd hy

theorem weight_bound (h : valid n u = true) (a : A) (v : V) (hv : v ∈ draws) :
    weight n u v a < limit := by
  obtain ⟨y,rfl⟩ := val_surj hv
  obtain ⟨hn,hs⟩ := boxSuffixLaw_dist 5 5 n [a]
  have hp : boxSuffixLaw 5 5 n [a] y ≤ 1 :=
    (single_le_sum (f := boxSuffixLaw 5 5 n [a]) (fun z _ => hn z) (mem_univ y)).trans_eq hs
  have hh : (weight n u (val y) a : ℚ) ≤ u := by
    rw [eq_weight h a y (total_of_mem_draws hv)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg u) hp
  exact lt_of_le_of_lt (by exact_mod_cast hh : weight n u (val y) a ≤ u) (valid_facts h).2.2.2.1

theorem skip_bound (h : valid n u = true) (v : V) (hv : v ∈ draws) :
    skipWeight n u v < limit := by
  rw [skipWeight,tab_eq]
  exact lt_of_le_of_lt (low_le _ 0) (weight_bound h 0 v hv)

theorem read_bound (h : valid n u = true) (a : A) (v : V) (hv : v ∈ draws) :
    readWeight n u a v < limit :=
  lt_of_le_of_lt (Nat.sub_le _ _) (weight_bound h a v hv)

theorem clean_goals (h : valid n u = true) :
    clean (goals n u).1 126 ∧ ∀ a, clean ((goals n u).2 a) 126 := by
  rw [← draws_length]
  exact ⟨pack_clean (skip_bound h),fun a => pack_clean (read_bound h a)⟩

theorem skip_eq (h : valid n u = true) (y : Box 5 5) (hy : total (val y) = 5) :
    (skipWeight n u (val y) : ℚ) = u * common (boxSuffixLaw 5 5 n) [] y := by
  rw [skipWeight,tab_eq]
  have hu : 0 < (u : ℚ) := by exact_mod_cast (valid_facts h).2.2.1
  exact common_scaled _ _ _ _ hu _ (Equiv.refl A) (fun a => eq_weight h a y hy)

theorem goals_skip (h : valid n u = true) (y : Box 5 5) :
    (atY (goals n u).1 y : ℚ) = u * common (boxSuffixLaw 5 5 n) [] y := by
  by_cases hy : total (val y) = 5
  · change (atY (pack (skipWeight n u) draws) y : ℚ) = _
    rw [atY_pack (skip_bound h) y hy,skip_eq h y hy]
  · have hz := invalid n [] y (valid_facts h).1 hy
    rw [atY,if_neg hy,hz.2,Nat.cast_zero,mul_zero]

theorem goals_read (h : valid n u = true) (a : Fin 5) (y : Box 5 5) :
    (atY ((goals n u).2 a) y : ℚ) =
      u * (boxSuffixLaw 5 5 n [a] y - common (boxSuffixLaw 5 5 n) [] y) := by
  by_cases hy : total (val y) = 5
  · change (atY (pack (readWeight n u a) draws) y : ℚ) = _
    have hl : skipWeight n u (val y) ≤ weight n u (val y) a := by
      rw [skipWeight,tab_eq]
      exact low_le _ a
    rw [atY_pack (read_bound h a) y hy, readWeight, Nat.cast_sub hl,eq_weight h a y hy,
      skip_eq h y hy,mul_sub]
  · have hz := invalid n [] y (valid_facts h).1 hy
    have ha : boxSuffixLaw 5 5 n [a] y = 0 := hz.1 a
    rw [atY,if_neg hy,hz.2,ha,sub_zero,Nat.cast_zero,mul_zero]

end CF6753.Packed
