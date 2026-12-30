import Positive

/-!
The maximum score requires balance at every prefix starting with the
first complete block. Such words split into complete permutations and
a final block without a repeated symbol.
-/
namespace Draws.Stability
open Finset Path CF6753
variable {m : ℕ} [NeZero m] {w v : Input m}

def distinct (w : Input m) := ∀ i, w.count i ≤ 1

def smooth (w : Input m) :=
  ∀ n : ℕ, n ≤ w.length → Peak.balanced (w.take n)

def regular (w : Input m) :=
  ∀ n : ℕ, m ≤ n → n ≤ w.length → Peak.balanced (w.take n)

omit [NeZero m] in
theorem prefix_count (w : Input m) (n : ℕ) (i : Fin m) : (w.take n).count i ≤ w.count i := by
  calc
    _ ≤ (w.take n).count i + (w.drop n).count i := Nat.le_add_right _ _
    _ = _ := by rw [← List.count_append,List.take_append_drop]

omit [NeZero m] in
theorem all_once (hw : w.length=m) (hd : distinct w) (i : Fin m) : w.count i=1 := by
  have he : (∑ a, w.count a) = ∑ _a : Fin m, 1 := by
    simp [sum_count,hw]
  exact (sum_eq_sum_iff_of_le (fun a _ => hd a)).mp he i (mem_univ i)

theorem full_balanced (hw : w.length=m) :
    Peak.balanced w ↔ distinct w := by
  have hn := NeZero.pos m
  have hh : Peak.ceiling m m = 1 := by simp [Peak.ceiling,Nat.div_self hn]
  constructor
  · intro h i
    exact (h i).2.trans_eq (by rw [hw,hh])
  · intro h i
    simp only [hw,all_once hw h,hh,Nat.div_self hn,le_refl,and_self]

omit [NeZero m] in
theorem short (hw : w.length < m) : Peak.balanced w ↔ distinct w := by
  have h : Peak.ceiling m w.length =
      (if w.length=0 then 0 else 1) := by
    simp [Peak.ceiling,Nat.div_eq_of_lt hw,Nat.mod_eq_of_lt hw]
  by_cases hz : w.length=0
  · have he : w = [] := List.eq_nil_of_length_eq_zero hz
    subst w
    simp [Peak.balanced,Peak.ceiling,distinct]
  simp only [Peak.balanced,h,if_neg hz,Nat.div_eq_of_lt hw,Nat.zero_le,true_and,distinct]

theorem within (hw : w.length ≤ m) : smooth w ↔ distinct w := by
  constructor
  · intro h
    have hh := h w.length le_rfl
    rw [List.take_length] at hh
    rcases hw.eq_or_lt with he|hl
    · exact (full_balanced he).mp hh
    · exact (short hl).mp hh
  · intro hd n hn
    have hl : (w.take n).length ≤ m := (by rw [List.length_take]; omega)
    have h : distinct (w.take n) := fun i => (prefix_count _ _ _).trans (hd i)
    rcases hl.eq_or_lt with he|ht
    · exact (full_balanced he).mpr h
    · exact (short ht).mpr h

theorem regular_iff (hw : m ≤ w.length) : regular w ↔ smooth w := by
  refine ⟨fun h n hn => ?_,fun h n _ hn => h n hn⟩
  by_cases he : m ≤ n
  · exact h n he hn
  have hm : (w.take m).length = m := by rw [List.length_take,min_eq_left hw]
  have hs := (within hm.le).mpr ((full_balanced hm).mp (h m le_rfl hw))
  have hh := hs n (by omega)
  rwa [List.take_take,min_eq_left (by omega)] at hh

theorem balance_shift (hw : w.length=m) (hd : distinct w) (v : Input m) :
    Peak.balanced (w++v) ↔ Peak.balanced v := by
  have hn := NeZero.pos m
  have hc : Peak.ceiling m (m+v.length) = Peak.ceiling m v.length+1 := by
    simp only [Peak.ceiling,add_comm m v.length,Nat.add_div_right _ hn,Nat.add_mod_right]
    omega
  have hv : (m+v.length)/m = v.length/m+1 := by rw [add_comm,Nat.add_div_right _ hn]
  simp only [Peak.balanced,List.length_append,hw,List.count_append,all_once hw hd,hc,hv]
  apply forall_congr'
  intro i
  omega

theorem split_blocks (hw : w.length=m) (v : Input m) :
    smooth (w++v) ↔ distinct w ∧ smooth v := by
  constructor
  · intro h
    have hh := h w.length (by simp)
    rw [List.take_left] at hh
    have hd := (full_balanced hw).mp hh
    refine ⟨hd,fun n hn => ?_⟩
    have ht := h (w.length+n) (by rw [List.length_append];omega)
    rw [List.take_append] at ht
    exact (balance_shift hw hd _).mp ht
  · rintro ⟨hd,h⟩ n hn
    by_cases he : n ≤ w.length
    · rw [List.take_append_of_le_length he]
      exact (within hw.le).mpr hd n he
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge he)
      rw [List.take_append,balance_shift hw hd]
      rw [List.length_append] at hn
      exact h k (by omega)

theorem last_value (w : Input m) (a : Fin m) :
    gainThrough w = earned margin (w++[a]) := (earned_append _ _ _).symm

theorem top_iff (hm : 2 ≤ m) (hw : m ≤ w.length) :
    ceilingAt m (w.length+1) ≤ gainThrough w ↔ smooth w := by
  let v := w++[(0:Fin m)]
  have hv : v.length=w.length+1 := by simp [v]
  have he : gainThrough w = earned margin v := last_value _ _
  have hu := (word_max hm (w.length+1)).2 ⟨v,hv,rfl⟩
  have hh : ceilingAt m (w.length+1) ≤ earned margin v ↔
      earned margin v = ceilingAt m (w.length+1) :=
    ⟨le_antisymm hu,fun ht => ht.ge⟩
  rw [he,hh,← hv,credit_total,ceilingAt,add_right_inj,Peak.total_equality hm,← regular_iff hw]
  constructor
  · intro h n hl hn
    have hh := h n hl (by omega)
    rw [show v=w++[0] from rfl,List.take_append_of_le_length hn] at hh
    exact hh
  · intro h n hl hn
    have hc : n ≤ w.length := by omega
    rw [show v=w++[0] from rfl,List.take_append_of_le_length hc]
    exact h n hl hc

end Draws.Stability
