import Excess
import ObservableLaw

/-!
Sharp worst total of the common parts. The proof works for every alphabet
size m ≥ 2 and reservoir K = m. It does not enumerate words.
Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.Peak
open Finset ObservableLaw
variable {m : ℕ} [NeZero m]

def ones (m : ℕ) [NeZero m] : Box m m :=
  fun _ => ⟨1,Nat.succ_lt_succ (NeZero.pos m)⟩

theorem ones_iff (y : Box m m) :
    values y = (fun _ => 1) ↔ y = ones m :=
  ⟨fun h => funext fun a => Fin.ext (congrFun h a),by rintro rfl; rfl⟩

theorem split_common (w : List (Fin m)) (hw : m ≤ w.length) (y : Box m m) :
    common (boxLaw m m) w y =
      (boxLaw m m w y * (w.length.choose m : ℚ) +
        if y = ones m then (extra w (fun _ => 1) : ℚ) else 0) / denominator m w := by
  by_cases h : ∑ i, values y i = m
  · have hb : boxLaw m m w y * (w.length.choose m : ℚ) = weight w (values y) := by
      change target m m w (values y) * _ = _
      rw [target_eq_choose _ _ _ _ (h.trans (min_eq_left hw).symm),min_eq_left hw,
        div_mul_cancel₀ _ (Nat.cast_pos.mpr (Nat.choose_pos hw)).ne']
      rfl
    rw [hb,common_law w (by omega) h,single_exception w h.le,if_congr (ones_iff y) rfl rfl]
    split <;> simp
  have hn : y ≠ ones m := by
    intro hy
    apply h
    rw [(ones_iff y).mpr hy]
    simp
  have hb : boxLaw m m w y = 0 :=
    target_eq_zero_of_size_ne (by rw [min_eq_left hw]; exact h)
  have hc : ∀ a : Fin m, boxLaw m m (w++[a]) y = 0 := by
    intro a
    apply target_eq_zero_of_size_ne
    rw [min_eq_left (by simp only [List.length_append,List.length_singleton]; omega)]
    exact h
  simp only [hb,if_neg hn,zero_mul,add_zero,zero_div]
  apply le_antisymm
  · rw [← hc (Classical.arbitrary (Fin m))]
    exact min'_le _ _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
  · apply le_min'
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact (hc a).ge

theorem common_mass (w : List (Fin m)) (hw : m ≤ w.length) :
    1 - benchmark (boxLaw m m) w =
      ((w.length.choose m : ℚ) + extra w (fun _ => 1)) / denominator m w := by
  simp only [benchmark,sub_sub_cancel,split_common w hw,← sum_div,sum_add_distrib,
    ← sum_mul,(boxLaw_dist m m w).2,one_mul,sum_ite_eq',mem_univ,if_true]

omit [NeZero m] in
theorem sum_max (w : List (Fin m)) (a : Fin m) (ha : ∀ i, w.count i ≤ w.count a) :
    w.length ≤ m * w.count a := by
  simpa only [sum_count,card_fin,smul_eq_mul] using
    sum_le_card_nsmul univ (fun i => w.count i) (w.count a) (fun i _ => ha i)

def cycleWord (m : ℕ) [NeZero m] (n : ℕ) : List (Fin m) :=
  (List.range n).map (fun i => ⟨i%m,Nat.mod_lt _ (NeZero.pos m)⟩)

theorem cycle_length (m : ℕ) [NeZero m] (n : ℕ) : (cycleWord m n).length = n := by
  simp [cycleWord]

theorem cycle_take (m : ℕ) [NeZero m] {n i : ℕ} (hi : i ≤ n) :
    (cycleWord m n).take i = cycleWord m i := by
  simp only [cycleWord,← List.map_take,List.take_range,min_eq_left hi]

theorem cycle_count (n : ℕ) (i : Fin m) :
    (cycleWord m n).count i = n/m + if i.val < n%m then 1 else 0 := by
  have hm := NeZero.pos m
  induction n with
  | zero => simp [cycleWord]
  | succ n ih =>
    let j : Fin m := ⟨n%m,Nat.mod_lt n hm⟩
    have hc : cycleWord m (n+1) = cycleWord m n ++ [j] := by
      simp [cycleWord,List.range_succ,j]
    rw [hc,List.count_append,ih,List.count_singleton]
    have hn := Nat.div_add_mod n m
    have hv := Nat.div_add_mod (n+1) m
    have hr := Nat.mod_lt n hm
    have hs := Nat.mod_lt (n+1) hm
    have hq : (n+1)/m = n/m + if n%m+1 = m then 1 else 0 := by
      split <;> apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/m)] <;> omega
    rw [hq] at hv ⊢
    rw [Nat.mul_add] at hv
    have he : j = i ↔ n%m = i.val := Fin.ext_iff
    simp only [beq_iff_eq,he]
    split_ifs at * <;> simp only [Nat.mul_one,Nat.mul_zero] at * <;> omega


/-- The cheapest common upper bound by an exponential of fixed ratio
(q+1)/q passes through both adjacent integers q and q+1. -/
def ratio (q : ℕ) : ℚ := ((q : ℚ)+1)/q
def line (q x : ℕ) : ℚ := q * (ratio q)^x / (ratio q)^q

theorem ratio_ge (q : ℕ) (hq : 0 < q) : 1 ≤ ratio q := by
  have hp : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  rw [ratio,le_div_iff₀ hp]
  linarith

theorem ratio_pos (q : ℕ) (hq : 0 < q) : 0 < ratio q :=
  zero_lt_one.trans_le (ratio_ge q hq)

theorem line_succ (q x : ℕ) : line q (x+1) = line q x * ratio q := by
  unfold line
  rw [pow_succ]
  ring

theorem line_self (q : ℕ) (hq : 0 < q) : line q q = q :=
  mul_div_cancel_right₀ _ (pow_pos (ratio_pos q hq) _).ne'

theorem line_next (q : ℕ) (hq : 0 < q) : line q (q+1) = (q : ℚ)+1 := by
  rw [line_succ,line_self _ hq,ratio,mul_div_cancel₀ _ (Nat.cast_pos.mpr hq).ne']

theorem tangent (q x : ℕ) (hq : 0 < q) : (x : ℚ) ≤ line q x := by
  have hp := ratio_pos q hq
  have hu : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  rcases le_total q x with h|h
  · induction x, h using Nat.le_induction with
    | base => exact (line_self _ hq).ge
    | succ k hk ih =>
      rw [line_succ,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hp.le)
      rw [ratio,← mul_div_assoc,le_div_iff₀ hu]
      linarith [show (q : ℚ) ≤ k from Nat.cast_le.mpr hk]
  · induction h using Nat.decreasingInduction with
    | self => exact (line_self _ hq).ge
    | of_succ k hk ih =>
      rw [line_succ,Nat.cast_succ] at ih
      apply le_of_mul_le_mul_right _ hp
      refine le_trans ?_ ih
      rw [ratio,← mul_div_assoc,div_le_iff₀ hu]
      linarith [show (k : ℚ) ≤ q from Nat.cast_le.mpr hk.le]


def envelope (q c s : ℕ) : ℚ := (q : ℚ)^c * ratio q ^ s / (ratio q ^ q) ^ c

theorem product_line {I : Type} (q : ℕ) (s : Finset I) (f : I → ℕ) :
    (∏ i ∈ s, line q (f i)) = envelope q s.card (∑ i ∈ s, f i) := by
  simp only [line,envelope,prod_div_distrib,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum]

theorem product_bound {I : Type} (q : ℕ) (hq : 0 < q) (s : Finset I) (f : I → ℕ) :
    ((∏ i ∈ s, f i : ℕ) : ℚ) ≤ envelope q s.card (∑ i ∈ s, f i) := by
  classical
  rw [← product_line]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,Nat.cast_mul]
    exact mul_le_mul (tangent _ _ hq) ih (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans (tangent _ _ hq))

theorem envelope_mono {q a b : ℕ} (hq : 0 < q) (c : ℕ) (h : a ≤ b) :
    envelope q c a ≤ envelope q c b := by
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ratio_ge q hq) h)
      (pow_nonneg (Nat.cast_nonneg _) _))
    (pow_nonneg (pow_nonneg (ratio_pos q hq).le _) _)

theorem envelope_strict {q a b : ℕ} (hq : 0 < q) (c : ℕ) (h : a < b) :
    envelope q c a < envelope q c b := by
  have hp : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have hu : 1 < ratio q := by rw [ratio,lt_div_iff₀ hp]; linarith
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hu h) (pow_pos hp _))
    (pow_pos (pow_pos (ratio_pos q hq) _) _)

theorem low_strict {q x : ℕ} (h : x < q) : (x : ℚ) < line q x := by
  have hp : 0 < q := Nat.zero_lt_of_lt h
  have hu : (0 : ℚ) < q := Nat.cast_pos.mpr hp
  have hh := tangent q (x+1) hp
  rw [line_succ,Nat.cast_succ] at hh
  apply lt_of_mul_lt_mul_right _ (ratio_pos q hp).le
  refine lt_of_lt_of_le ?_ hh
  rw [ratio,← mul_div_assoc,div_lt_iff₀ hu]
  linarith [show (x : ℚ) < q from Nat.cast_lt.mpr h]

theorem low_product {I : Type} (q : ℕ) (s : Finset I) (f : I → ℕ)
    {i : I} (hi : i ∈ s) (h : f i < q) :
    ((∏ j ∈ s, f j : ℕ) : ℚ) < envelope q s.card (∑ j ∈ s, f j) := by
  classical
  have hq : 0 < q := Nat.zero_lt_of_lt h
  have hp : 0 < envelope q (s.erase i).card (∑ j ∈ s.erase i, f j) :=
    div_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hq) _) (pow_pos (ratio_pos q hq) _))
      (pow_pos (pow_pos (ratio_pos q hq) _) _)
  rw [← product_line,← mul_prod_erase s f hi,Nat.cast_mul,
    ← mul_prod_erase s (fun j => line q (f j)) hi,product_line]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (low_strict h)
    (product_bound q hq (s.erase i) f) (Nat.cast_nonneg _) hp

def ceiling (m n : ℕ) := n/m + if n%m = 0 then 0 else 1

theorem ceiling_le {n b : ℕ} (h : n ≤ m*b) : ceiling m n ≤ b := by
  have ht := Nat.div_add_mod n m
  unfold ceiling
  split
  · rw [Nat.add_zero]
    exact Nat.le_of_mul_le_mul_left (by omega) (NeZero.pos m)
  · exact Nat.lt_of_mul_lt_mul_left (show m * (n/m) < m * b by omega)

omit [NeZero m] in
def balanced (w : List (Fin m)) : Prop :=
  ∀ i : Fin m, w.length/m ≤ w.count i ∧ w.count i ≤ ceiling m w.length

theorem cycle_balanced (m : ℕ) [NeZero m] (n : ℕ) : balanced (cycleWord m n) := by
  intro i
  rw [cycle_length,cycle_count,ceiling]
  split_ifs <;> omega

omit [NeZero m] in
theorem sum_rest (w : List (Fin m)) (a : Fin m) :
    (∑ i ∈ univ.erase a, w.count i) = w.length - w.count a := by
  have hh := sum_erase_add univ (fun i => w.count i) (mem_univ a)
  simp only [sum_count] at hh
  omega

theorem product_balanced (w : List (Fin m)) (hw : m ≤ w.length)
    (hb : balanced w) (a : Fin m) :
    (bonus w (fun _ => 1) a : ℚ) =
      envelope (w.length/m) (m-1) (w.length - w.count a) := by
  have hq : 0 < w.length/m := Nat.div_pos hw (NeZero.pos m)
  have hc : #(univ.erase a) = m-1 := by rw [card_erase_of_mem (mem_univ _),card_fin]
  have h (i : Fin m) : (w.count i : ℚ) = line (w.length/m) (w.count i) := by
    have hu := hb i
    unfold ceiling at hu
    have ho : w.count i = w.length/m ∨ w.count i = w.length/m + 1 := by split at hu <;> omega
    rcases ho with ho|ho
    · rw [ho,line_self _ hq]
    · rw [ho,line_next _ hq,Nat.cast_succ]
  rw [bonus_ones,Nat.cast_prod]
  exact (prod_congr rfl fun i _ => h i).trans
    ((product_line _ _ (fun i => w.count i)).trans (by rw [hc,sum_rest]))

theorem upper (w : List (Fin m)) (hw : m ≤ w.length) :
    (extra w (fun _ => 1) : ℚ) ≤
      envelope (w.length/m) (m-1) (w.length - ceiling m w.length) := by
  obtain ⟨a,ha,hh⟩ := exists_max_image univ (fun i => w.count i) univ_nonempty
  have hq : 0 < w.length/m := Nat.div_pos hw (NeZero.pos m)
  have hm := ceiling_le (sum_max w a fun i => hh i (mem_univ i))
  refine le_trans (Nat.cast_le.mpr (extra_le w _ a)) ?_
  rw [bonus_ones]
  exact (product_bound _ hq _ (fun i => w.count i)).trans (by
    rw [card_erase_of_mem ha,card_fin,sum_rest]
    exact envelope_mono hq _ (Nat.sub_le_sub_left hm _))

theorem equality (w : List (Fin m)) (hw : m ≤ w.length) :
    (extra w (fun _ => 1) : ℚ) =
      envelope (w.length/m) (m-1) (w.length - ceiling m w.length) ↔ balanced w := by
  have hq : 0 < w.length/m := Nat.div_pos hw (NeZero.pos m)
  constructor
  · intro he
    obtain ⟨a,ha,hh⟩ := exists_max_image univ (fun i => w.count i) univ_nonempty
    have hm := ceiling_le (sum_max w a fun i => hh i (mem_univ i))
    have hu := Nat.cast_le (α := ℚ) |>.mpr (extra_le w (fun _ => 1) a)
    rw [he,bonus_ones] at hu
    have hc : w.count a ≤ ceiling m w.length := by
      by_contra! h
      have hlt : w.length - w.count a < w.length - ceiling m w.length := by
        have := List.count_le_length (a := a) (l := w)
        omega
      exact (not_lt.mpr hu) ((product_bound _ hq _ (fun i => w.count i)).trans_lt (by
        rw [card_erase_of_mem ha,card_fin,sum_rest]
        exact envelope_strict hq _ hlt))
    intro i
    refine ⟨?_,(hh i (mem_univ i)).trans hc⟩
    by_contra! hl
    have hn : i ≠ a := by
      intro hi
      rw [hi] at hl
      unfold ceiling at hm
      omega
    have ht := low_product _ (univ.erase a) (fun j => w.count j)
      (mem_erase.mpr ⟨hn,mem_univ _⟩) hl
    rw [card_erase_of_mem ha,card_fin,sum_rest] at ht
    exact (not_lt.mpr hu) (ht.trans_le (envelope_mono hq _ (Nat.sub_le_sub_left hm _)))
  · intro hb
    refine le_antisymm (upper w hw) ?_
    obtain ⟨a,ha⟩ := extra_hit w (fun _ => 1)
    rw [← ha,product_balanced _ hw hb]
    exact envelope_mono hq _ (Nat.sub_le_sub_left (hb a).2 _)

theorem attain (n : ℕ) (hn : m ≤ n) :
    (extra (cycleWord m n) (fun _ => 1) : ℚ) = envelope (n/m) (m-1) (n - ceiling m n) := by
  simpa only [cycle_length] using
    (equality (cycleWord m n) (by rwa [cycle_length])).mpr (cycle_balanced m n)


def cap (m n : ℕ) : ℚ :=
  if n < m then 0 else
    ((n.choose m : ℚ) + envelope (n/m) (m-1) (n - ceiling m n)) / (n+1).choose m

theorem step_bound (hm : 2 ≤ m) (w : List (Fin m)) :
    1 - benchmark (boxLaw m m) w ≤ cap m w.length := by
  unfold cap
  split
  · next h => rw [benchmark_before hm w h,sub_self]
  · next h =>
      have hw := not_lt.mp h
      rw [common_mass w hw]
      exact div_le_div_of_nonneg_right (add_le_add le_rfl (upper w hw))
        (denom_pos w (by omega)).le

theorem step_attained (hm : 2 ≤ m) (n : ℕ) :
    1 - benchmark (boxLaw m m) (cycleWord m n) = cap m n := by
  unfold cap
  split
  · next h => rw [benchmark_before hm _ (by rwa [cycle_length]),sub_self]
  · next h =>
      have hn := not_lt.mp h
      rw [common_mass _ (by rwa [cycle_length]),attain _ hn,denominator,cycle_length]

def total (m d : ℕ) : ℚ := ∑ i ∈ range d, cap m i

def cumulative (w : List (Fin m)) :=
  ∑ i ∈ range w.length, (1 - benchmark (boxLaw m m) (w.take i))

theorem cycle_optimal (hm : 2 ≤ m) (d : ℕ) :
    IsGreatest {x | ∃ w : List (Fin m), w.length = d ∧ x = cumulative w} (total m d) := by
  constructor
  · refine ⟨cycleWord m d,cycle_length _ _,?_⟩
    rw [total,cumulative,cycle_length]
    exact sum_congr rfl fun i hi => by rw [cycle_take _ (mem_range.mp hi).le,step_attained hm]
  · rintro x ⟨w,rfl,rfl⟩
    apply sum_le_sum
    intro i hi
    have h := step_bound hm (w.take i)
    rwa [List.length_take,min_eq_left (mem_range.mp hi).le] at h

theorem step_equality (hm : 2 ≤ m) (w : List (Fin m)) :
    1 - benchmark (boxLaw m m) w = cap m w.length ↔ (m ≤ w.length → balanced w) := by
  unfold cap
  split
  · next h => simp [benchmark_before hm w h,not_le.mpr h]
  · next h =>
      have hw := not_lt.mp h
      rw [common_mass w hw,← equality w hw,imp_iff_right hw]
      have hp := denom_pos (K := m) w (by omega)
      exact (div_left_inj' hp.ne').trans (add_right_inj _)

/-- All ties for the largest sum. Only prefixes strictly shorter than w matter. -/
theorem total_equality (hm : 2 ≤ m) (w : List (Fin m)) :
    cumulative w = total m w.length ↔
      ∀ i : ℕ, m ≤ i → i < w.length → balanced (w.take i) := by
  have he (i : ℕ) (hi : i ∈ range w.length) : (w.take i).length = i := by
    rw [List.length_take,min_eq_left (mem_range.mp hi).le]
  have hu (i : ℕ) (hi : i ∈ range w.length) :
      1 - benchmark (boxLaw m m) (w.take i) ≤ cap m i := by
    simpa only [he i hi] using step_bound hm (w.take i)
  rw [cumulative,total,sum_eq_sum_iff_of_le hu]
  constructor
  · intro h i hi hl
    have hh := step_equality hm (w.take i)
    rw [he i (mem_range.mpr hl)] at hh
    exact hh.mp (h i (mem_range.mpr hl)) hi
  · intro h i hi
    have hh := step_equality hm (w.take i)
    rw [he i hi] at hh
    exact hh.mpr fun hmi => h i hmi (mem_range.mp hi)

end CF6753.Peak

namespace CF6753.PrivateCoin
open Peak Finset

theorem exact_limit (d : ℕ) : limit d = total 5 d := by
  have h := cycle_optimal (m := 5) (by decide) d
  apply le_antisymm
  · obtain ⟨v,_,he⟩ := mem_image.mp (max'_mem _ ((words d).image fun t => slack t.val))
    exact h.2 ⟨v.val,v.property,he.symm⟩
  · obtain ⟨w,hw,he⟩ := h.1
    exact le_max' _ _ (mem_image.mpr ⟨⟨w,hw⟩,mem_univ _,he.symm⟩)

set_option maxHeartbeats 4000000 in
theorem limit15 : limit 15 = 126089/24024 := by
  rw [exact_limit]
  decide +kernel

end CF6753.PrivateCoin
