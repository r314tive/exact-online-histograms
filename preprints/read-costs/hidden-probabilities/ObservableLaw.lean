import CF6753.Glue
import Mathlib.Tactic.Linarith

/-!
The tie visible at an optimal prefix for K no larger than m.
Ilmar Yunusov, 2026. MIT.
The starting point is the law on subsets of positions.
-/
namespace CF6753.ObservableLaw
open Finset
variable {m K : ℕ}

def weight (w : List (Fin m)) (y : Fin m → ℕ) : ℕ :=
  ∏ i, (w.count i).choose (y i)

def dropOne (y : Fin m → ℕ) (a i : Fin m) : ℕ :=
  y i - if i = a then 1 else 0

def putOne (z : Fin m → ℕ) (a i : Fin m) : ℕ :=
  z i + if i = a then 1 else 0

def bonus (w : List (Fin m)) (y : Fin m → ℕ) (a : Fin m) : ℕ :=
  if y a = 0 then 0 else weight w (dropOne y a)

theorem pascal (w : List (Fin m)) (y : Fin m → ℕ) (a : Fin m) :
    weight (w++[a]) y = weight w y + bonus w y a := by
  let t (i : Fin m) := (w.count i).choose (y i)
  let r (i : Fin m) := ((w++[a]).count i).choose (y i)
  let s (i : Fin m) := (w.count i).choose (dropOne y a i)
  have he : (∏ i ∈ univ.erase a, r i) = ∏ i ∈ univ.erase a, t i := by
    refine prod_congr rfl fun i hi => ?_
    have h := (mem_erase.mp hi).1
    simp [r,t,List.count_append,List.count_singleton,Ne.symm h,h]
  have hs : (∏ i ∈ univ.erase a, s i) = ∏ i ∈ univ.erase a, t i := by
    refine prod_congr rfl fun i hi => ?_
    simp [s,t,dropOne,(mem_erase.mp hi).1]
  change (∏ i, r i) = (∏ i, t i) + if y a = 0 then 0 else (∏ i, s i)
  rw [← mul_prod_erase _ r (mem_univ a), ← mul_prod_erase _ t (mem_univ a),
    ← mul_prod_erase _ s (mem_univ a),he,hs]
  cases hy : y a with
  | zero => simp [r,t,hy]
  | succ k =>
    have hk : r a = s a + t a := by
      simpa [r,s,t,hy,dropOne,List.count_append] using Nat.choose_succ_succ (w.count a) k
    rw [hk,add_mul,add_comm,if_neg (Nat.succ_ne_zero _)]

theorem put_drop (z : Fin m → ℕ) (a : Fin m) : dropOne (putOne z a) a = z := by
  funext i
  simp [dropOne,putOne]

theorem put_bonus (w : List (Fin m)) (z : Fin m → ℕ) (a : Fin m) :
    bonus w (putOne z a) a = weight w z := by
  have ha : putOne z a a ≠ 0 := by simp [putOne]
  rw [bonus,if_neg ha,put_drop]

theorem put_sum (z : Fin m → ℕ) (a : Fin m) :
    ∑ i, putOne z a i = (∑ i, z i) + 1 := by
  simp [putOne,sum_add_distrib]

theorem not_ones {y : Fin m → ℕ} (ht : ∑ i, y i ≤ m) (hn : y ≠ fun _ => 1) :
    ∃ i, y i = 0 := by
  by_contra hb
  push_neg at hb
  have h : ∀ i, 1 ≤ y i := fun i => Nat.one_le_iff_ne_zero.mpr (hb i)
  have hx : ∃ i, 1 < y i := by
    by_contra h'
    push_neg at h'
    exact hn (funext fun i => le_antisymm (h' i) (h i))
  obtain ⟨i,hi⟩ := hx
  have hh : ∑ _i : Fin m, 1 < ∑ i, y i := sum_lt_sum (fun j _ => h j) ⟨i,mem_univ i,hi⟩
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hh
  exact (not_lt.mpr ht) hh

variable [NeZero m]

def extra (w : List (Fin m)) (y : Fin m → ℕ) : ℕ :=
  (univ.image (bonus w y)).min' (univ_nonempty.image _)

theorem extra_le (w : List (Fin m)) (y : Fin m → ℕ) (i : Fin m) :
    extra w y ≤ bonus w y i := min'_le _ _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem extra_hit (w : List (Fin m)) (y : Fin m → ℕ) :
    ∃ i, bonus w y i = extra w y := by
  obtain ⟨i,_,h⟩ := mem_image.mp (min'_mem _ (univ_nonempty.image (bonus w y)))
  exact ⟨i,h⟩

theorem single_exception (w : List (Fin m)) {y : Fin m → ℕ} (ht : ∑ i, y i ≤ m) :
    extra w y = if y = (fun _ => 1) then extra w (fun _ => 1) else 0 := by
  split
  · next h => rw [h]
  · next h =>
      obtain ⟨i,hi⟩ := not_ones ht h
      have hh := extra_le w y i
      rw [bonus,if_pos hi] at hh
      exact Nat.eq_zero_of_le_zero hh

def denominator (K : ℕ) (w : List (Fin m)) : ℚ := (w.length+1).choose K

def values (y : Box m K) (i : Fin m) : ℕ := (y i).val

omit [NeZero m] in
theorem denom_pos (w : List (Fin m)) (hw : K ≤ w.length+1) : 0 < denominator K w :=
  Nat.cast_pos.mpr (Nat.choose_pos hw)

omit [NeZero m] in
theorem split_law (w : List (Fin m)) (hw : K ≤ w.length+1) {y : Box m K}
    (hy : ∑ i, values y i = K) (a : Fin m) :
    boxLaw m K (w++[a]) y =
      (weight w (values y) + (bonus w (values y) a : ℚ)) / denominator K w := by
  have he : min K (w++[a]).length = K := by simp only [List.length_append,List.length_singleton,min_eq_left hw]
  change target m K (w++[a]) (values y) = _
  rw [target_eq_choose _ _ _ _ (hy.trans he.symm),he]
  change ((weight (w++[a]) (values y) : ℕ) : ℚ) / _ = _
  rw [pascal,Nat.cast_add,List.length_append,List.length_singleton]
  rfl

theorem common_law (w : List (Fin m)) (hw : K ≤ w.length+1) {y : Box m K}
    (hy : ∑ i, values y i = K) :
    common (boxLaw m K) w y =
      (weight w (values y) + (extra w (values y) : ℚ)) / denominator K w := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := extra_hit w (values y)
    rw [← hi,← split_law w hw hy]
    exact min'_le _ _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  · apply le_min'
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [split_law w hw hy]
    have h : (extra w (values y) : ℚ) ≤ (bonus w (values y) i : ℚ) :=
      Nat.cast_le.mpr (extra_le w (values y) i)
    exact div_le_div_of_nonneg_right (add_le_add le_rfl h) (denom_pos w hw).le

/-- Only y=1 can have a nonzero correction when K≤m. -/
theorem read_formula {S : Type} [Fintype S] {p : Policy (Fin m) (Box m K) S}
    {w : List (Fin m)} (hp : p.legal) (he : p.exactAt (boxLaw m K) w)
    (ht : p.cost w = benchmark (boxLaw m K) w)
    (hw : K ≤ w.length+1) (hm : K ≤ m) {z : Fin m → ℕ} (a : Fin m)
    {y : Box m K} (hy : values y = putOne z a) (hz : (∑ i, z i)+1 = K) :
    p.read w a y =
      ((weight w z : ℚ) - if putOne z a = (fun _ => 1) then
         (extra w (fun _ => 1) : ℚ) else 0) / denominator K w := by
  have hsize : ∑ i, values y i = K := by rw [hy,put_sum,hz]
  have hs := (Policy.tight_iff hp he).mp ht y
  have hh : p.read w a y = boxLaw m K (w++[a]) y - p.skip w y := eq_sub_of_add_eq' (he a y)
  rw [hh,hs,split_law w hw hsize,common_law w hw hsize,
      single_exception w (hsize.le.trans hm),hy,put_bonus,← sub_div]
  split <;> simp

/-- Erasing the action is always legal at the level of observations
if two old coordinates are absent. -/
theorem tied {S : Type} [Fintype S] {p : Policy (Fin m) (Box m K) S}
    {w : List (Fin m)} (hp : p.legal) (he : p.exactAt (boxLaw m K) w)
    (ht : p.cost w = benchmark (boxLaw m K) w)
    (hw : K ≤ w.length+1) (hm : K ≤ m) {z : Fin m → ℕ}
    (hz : (∑ i, z i)+1 = K) (miss : ∃ i j, i ≠ j ∧ z i = 0 ∧ z j = 0)
    (a : Fin m) {y : Box m K} (hy : values y = putOne z a) :
    p.read w a y = (weight w z : ℚ) / denominator K w := by
  have hn : putOne z a ≠ (fun _ => 1) := by
    obtain ⟨i,j,hij,hi,hj⟩ := miss
    intro h
    by_cases hia : i = a
    · have hja : j ≠ a := by rw [← hia]; exact hij.symm
      simpa [putOne,hja,hj] using congrFun h j
    simpa [putOne,hia,hi] using congrFun h i
  rw [read_formula hp he ht hw hm a hy hz,if_neg hn,sub_zero]

/-- Old answers of total K-1. -/
abbrev Old (m K : ℕ) := {z : Fin m → ℕ // (∑ i, z i) + 1 = K}

omit [NeZero m] in
def augmented (z : Old m K) (a : Fin m) : Box m K := fun i =>
  ⟨putOne z.val a i, Nat.lt_succ_of_le (by
    have hh := single_le_sum (f := putOne z.val a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rwa [put_sum,z.property] at hh)⟩

variable {S : Type} [Fintype S]

def reindexed (p : Policy (Fin m) (Box m K) S) (w : List (Fin m)) (a : Fin m) (z : Old m K) : ℚ :=
  p.read w a (augmented z a)

theorem repeated {p : Policy (Fin m) (Box m K) S} {w : List (Fin m)}
    (hp : p.legal) (he : p.exactAt (boxLaw m K) w)
    (ht : p.cost w = benchmark (boxLaw m K) w)
    (hw : K ≤ w.length+1) (hm : K ≤ m) (z : Old m K) (big : ∃ i, 2 ≤ z.val i) (a : Fin m) :
    reindexed p w a z = (weight w z.val : ℚ) / denominator K w := by
  have hn : putOne z.val a ≠ (fun _ => 1) := by
    obtain ⟨i,hi⟩ := big
    intro h
    have hj : z.val i + (if i = a then 1 else 0) = 1 := congrFun h i
    omega
  rw [reindexed,read_formula hp he ht hw hm a (y := augmented z a) rfl z.property,if_neg hn,sub_zero]

theorem smaller {p : Policy (Fin m) (Box m K) S} {w : List (Fin m)}
    (hp : p.legal) (he : p.exactAt (boxLaw m K) w)
    (ht : p.cost w = benchmark (boxLaw m K) w)
    (hw : K ≤ w.length+1) (hm : K < m) (z : Old m K) (a : Fin m) :
    reindexed p w a z = (weight w z.val : ℚ) / denominator K w := by
  have hn : putOne z.val a ≠ (fun _ => 1) := by
    intro h
    have hk := put_sum z.val a
    rw [h,z.property] at hk
    simp at hk
    exact hm.ne hk.symm
  rw [reindexed,read_formula hp he ht hw hm.le a (y := augmented z a) rfl z.property,if_neg hn,sub_zero]

omit [NeZero m] in
theorem bonus_ones (w : List (Fin m)) (a : Fin m) :
    bonus w (fun _ => 1) a = ∏ i ∈ univ.erase a, w.count i := by
  simp only [bonus, Nat.one_ne_zero,if_false,weight]
  rw [← mul_prod_erase _ _ (mem_univ a)]
  simp only [dropOne,if_true,Nat.sub_self,Nat.choose_zero_right,one_mul]
  exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

theorem extra_positive (w : List (Fin m)) (hm : 2 ≤ m) :
    0 < extra w (fun _ => 1) ↔ ∀ i, 0 < w.count i := by
  constructor
  · intro h i
    let j : Fin m := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hn : i ≠ j := by
      intro hx
      have hh := congrArg Fin.val hx
      unfold j at hh
      split at hh <;> simp only at hh <;> omega
    have hb := lt_of_lt_of_le h (extra_le w _ j)
    rw [bonus_ones] at hb
    by_contra ht
    have hz : w.count i = 0 := Nat.eq_zero_of_le_zero (not_lt.mp ht)
    exact hb.ne' (prod_eq_zero (mem_erase.mpr ⟨hn,mem_univ _⟩) hz)
  · intro h
    obtain ⟨i,hi⟩ := extra_hit w (fun _ => 1)
    rw [← hi,bonus_ones]
    have pos (s : Finset (Fin m)) : 0 < ∏ j ∈ s, w.count j := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih => rw [prod_insert hj]; exact Nat.mul_pos (h _) ih
    exact pos _

def missing (j : Fin m) : Old m m :=
  ⟨dropOne (fun _ => 1) j,by
    have he : putOne (dropOne (fun _ => 1) j) j = fun _ => 1 := by
      funext i
      by_cases h : i = j <;> simp [putOne,dropOne,h]
    have h := put_sum (dropOne (fun _ => 1) j) j
    rw [he] at h
    simpa using h.symm⟩

omit [NeZero m] in
theorem single_hole (a j : Fin m) :
    putOne (missing j).val a = (fun _ => 1) ↔ a = j := by
  constructor
  · intro h
    by_contra hn
    have hh := congrFun h a
    simp [putOne,missing,dropOne,hn] at hh
  · rintro rfl
    funext i
    by_cases h : i = a <;> simp [putOne,missing,dropOne,h]

/-- The diagonal correction is common to all columns. -/
theorem square {p : Policy (Fin m) (Box m m) S} {w : List (Fin m)}
    (hp : p.legal) (he : p.exactAt (boxLaw m m) w)
    (ht : p.cost w = benchmark (boxLaw m m) w) (hw : m ≤ w.length+1) (a j : Fin m) :
    reindexed p w a (missing j) =
      ((bonus w (fun _ => 1) j : ℚ) - if a = j then
       (extra w (fun _ => 1) : ℚ) else 0) / denominator m w := by
  have hb : bonus w (fun _ => 1) j = weight w (missing j).val := by
    simp [bonus,missing]
  rw [reindexed,read_formula hp he ht hw le_rfl _ (y := augmented (missing j) a) rfl
    (missing j).property,if_congr (single_hole a j) rfl rfl,hb]

/-- Row independence stated by the vanishing of every rational relation.
Only the m columns for the old histograms missing one letter are needed. -/
theorem full_rank {p : Policy (Fin m) (Box m m) S} {w : List (Fin m)}
    (hp : p.legal) (he : p.exactAt (boxLaw m m) w)
    (ht : p.cost w = benchmark (boxLaw m m) w) (hw : m ≤ w.length+1)
    (hm : 2 ≤ m) (seen : ∀ i, 0 < w.count i)
    (c : Fin m → ℚ) (hc : ∀ j, ∑ a, c a * reindexed p w a (missing j) = 0) :
    ∀ a, c a = 0 := by
  let d (j : Fin m) : ℚ := bonus w (fun _ => 1) j
  let γ : ℚ := extra w (fun _ => 1)
  have hg : 0 < γ := Nat.cast_pos.mpr ((extra_positive w hm).mpr seen)
  have hd (j : Fin m) : γ ≤ d j := Nat.cast_le.mpr (extra_le w _ j)
  have hsum : γ < ∑ j, d j := by
    have hu : ∑ _j : Fin m, γ ≤ ∑ j, d j := sum_le_sum fun j _ => hd j
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
    have hm' : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_right hm' hg.le]) hu
  let s := ∑ a, c a
  have hj (j : Fin m) : s * d j = c j * γ := by
    have h := hc j
    simp only [square hp he ht hw, ← mul_div_assoc, ← sum_div] at h
    have hv := (div_eq_zero_iff.mp h).resolve_right (denom_pos w hw).ne'
    simp only [mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,
      ← sum_mul] at hv
    exact sub_eq_zero.mp hv
  have hz : s = 0 := by
    have hx : s * (∑ j, d j) = s * γ := by
      rw [mul_sum]
      exact (sum_congr rfl fun j _ => hj j).trans (sum_mul _ _ _).symm
    exact (mul_eq_zero.mp (show s * ((∑ j, d j) - γ) = 0 by rw [mul_sub,hx,sub_self])).resolve_right
      (sub_pos.mpr hsum).ne'
  intro a
  have h := hj a
  rw [hz,zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hg.ne'

theorem absent {p : Policy (Fin m) (Box m m) S} {w : List (Fin m)}
    (hp : p.legal) (he : p.exactAt (boxLaw m m) w)
    (ht : p.cost w = benchmark (boxLaw m m) w) (hw : m ≤ w.length+1)
    (hm : 2 ≤ m) (miss : ¬ ∀ i, 0 < w.count i) (z : Old m m) (a : Fin m) :
    reindexed p w a z = (weight w z.val : ℚ) / denominator m w := by
  have hg := Nat.eq_zero_of_not_pos (mt (extra_positive w hm).mp miss)
  rw [reindexed,read_formula hp he ht hw le_rfl _ (y := augmented z a) rfl z.property,hg]
  simp


omit [NeZero m] in
theorem old_positive (w : List (Fin m)) (hk : 0 < K) (hw : K ≤ w.length+1) :
    ∃ z : Old m K, 0 < (weight w z.val : ℚ) / denominator K w := by
  obtain ⟨s,hs⟩ := card_pos.mp (samples_card_pos m (K-1) w)
  have he : ∑ i, sampleHist w s i = min (K-1) w.length :=
    (sampleHist_sum w s).trans (mem_powersetCard.mp hs).2
  have ht : (∑ i, sampleHist w s i) + 1 = K := by omega
  have hv : 0 < weight w (sampleHist w s) := by
    unfold weight
    rw [← sampleFiber_card w (sampleHist w s) (K-1) he]
    exact card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,rfl⟩⟩
  exact ⟨⟨sampleHist w s,ht⟩,div_pos (Nat.cast_pos.mpr hv) (denom_pos w hw)⟩

/-- Either all m rows coincide and some entry is nonzero, or they are
linearly independent. This concerns the *reindexed joint read law*. -/
theorem rank_dichotomy {p : Policy (Fin m) (Box m K) S} {w : List (Fin m)}
    (hp : p.legal) (he : p.exactAt (boxLaw m K) w)
    (ht : p.cost w = benchmark (boxLaw m K) w) (hw : K ≤ w.length+1)
    (hm : 2 ≤ m) (hk : 0 < K) (hl : K ≤ m) :
    ((K = m ∧ ∀ i, 0 < w.count i) ∧
      ∀ c : Fin m → ℚ, (∀ z, ∑ a, c a * reindexed p w a z = 0) → ∀ a, c a = 0) ∨
    (¬ (K = m ∧ ∀ i, 0 < w.count i) ∧
      (∀ a b z, reindexed p w a z = reindexed p w b z) ∧
      ∃ z, ∀ a, 0 < reindexed p w a z) := by
  by_cases h : K = m ∧ ∀ i, 0 < w.count i
  · left
    refine ⟨h,?_⟩
    obtain ⟨rfl,seen⟩ := h
    intro c hc
    exact full_rank hp he ht hw hm seen c fun j => hc (missing j)
  right
  have hh (a : Fin m) (z : Old m K) :
      reindexed p w a z = (weight w z.val : ℚ) / denominator K w := by
    rcases hl.eq_or_lt with rfl|hs
    · exact absent hp he ht hw hm (fun h' => h ⟨rfl,h'⟩) z a
    exact smaller hp he ht hw hs z a
  obtain ⟨z,hz⟩ := old_positive w hk hw
  exact ⟨h,fun a b t => (hh a t).trans (hh b t).symm,z,fun a => (hh a z).symm ▸ hz⟩

end CF6753.ObservableLaw
