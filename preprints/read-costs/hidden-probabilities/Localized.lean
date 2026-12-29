import Bounds.Shift

/-!
The support version of the signed rank test. Representatives need
only have the prescribed counts. This distinction matters when two
orders of the same histogram take different private paths.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Space.Joint
open Numeric Finset
variable {S : Type} [Fintype S] {D : ℕ}

theorem agrees_on {p : Policy A Ans S} (h : Optimal p D) (hl : D ≤ 15)
    {z : V} {w : List A} (hz : ∀ i, w.count i = z i)
    (q : Query) (fit : total z + q.before < D) :
    (q.atRow z : ℚ) = 72072 * ∑ s, p.reach w s * q.test p s := by
  rw [q.agrees h hl _ fit]
  have hw : w.length = total z := by rw [← sum_count,total_eq]; simp only [hz]
  have hc (v) : boxLaw 5 5 (histWord z++v) = boxLaw 5 5 (w++v) := by
    funext y
    apply target_congr_counts
    simp only [List.count_append,count_histWord,hz,forall_const]
  cases q with
  | answer a k y =>
    change total z + k < D at fit
    rw [Query.test,observe,observe,
      h.precise _ (by simpa only [List.length_append,length_histWord,← total_eq,
        List.length_replicate] using fit),
      h.precise _ (by simpa only [List.length_append,hw,List.length_replicate] using fit),
      List.append_assoc,List.append_assoc w,hc]
  | shared b =>
    change total z + total b < D at fit
    rw [Query.test,skip_test,skip_test,
      skip_eq h _ (by simpa only [List.length_append,length_histWord,← total_eq] using fit),
      skip_eq h _ (by simpa only [List.length_append,hw,length_histWord,← total_eq] using fit)]
    have he : (fun a => boxLaw 5 5 (histWord z++histWord b++[a]) ones) =
        (fun a => boxLaw 5 5 (w++histWord b++[a]) ones) := by
      funext a
      rw [List.append_assoc,List.append_assoc w,hc]
    unfold common
    simp only [he]

theorem test_support {p : Policy A Ans S} (hp : Optimal p D) (hl : D ≤ 15)
    {z : V} {w : List A} (hz : ∀ i, w.count i = z i) {l k : ℕ} (h : l ≤ k) (side : Bool) {a : Line}
    (hv : Line.valid D z l a = true) :
    (↑(a.q.atRow z * (a.coeff side >>> k)) : ℚ) =
      72072 * (((a.coeff side >>> k : ℕ) : ℚ) *
        ∑ s, p.reach w s * a.q.test p s) := by
  simp only [Line.valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  rcases hv.2 with he | he
  · rw [Nat.cast_mul, agrees_on hp hl hz _ he]
    ring
  · have hh : a.coeff side >>> l = 0 >>> l := by
      cases side
      · simpa [Line.coeff] using he.2
      · simpa [Line.coeff] using he.1
    rw [higher h hh]
    simp

theorem support_values {p : Policy A Ans S} (hp : Optimal p D) (hl : D ≤ 15)
    {z : V} {w : List A} (hz : ∀ i, w.count i = z i) {l k : ℕ} (h : l ≤ k) {r : List Line} (hv : r.all (Line.valid D z l) = true)
    (side : Bool) :
    (atShift z side k r : ℚ) =
      72072 * ∑ s, p.reach w s * view p side k r s := by
  induction r with
  | nil => simp [atShift,view]
  | cons a r ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    rw [atShift,Nat.cast_add,test_support hp hl hz h side hv.1,ih hv.2,← mul_add]
    simp only [view,mul_add,sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm]

namespace System
variable {n : ℕ} (f : System n)

theorem localized (hp : D ≤ 15) (hf : f.lines.all (Line.fits f.mask) = true)
    (hg : Sparse.Batch.Block (f.good D) 0 n) (p : Policy A Ans S) (h : Optimal p D)
    (U : Finset S) (words : Fin n → List A)
    (order : ∀ j i, (words j).count i = f.row j i)
    (support : ∀ j s, p.reach (words j) s ≠ 0 → s ∈ U) :
    n ≤ U.card := by
  let q (i : Fin n) (s : S) :=
    view p true (f.cut i) f.lines s - view p false (f.cut i) f.lines s
  apply triangular U (fun j => p.reach (words j)) q
  intro i j hji
  have hz (s) (hs : s ∉ U) : p.reach (words j) s = 0 := by
    by_contra hb
    exact hs (support j s hb)
  rw [sum_subset (subset_univ U) (fun s _ hs => by simp only [hz s hs,zero_mul])]
  have inv := Sparse.Batch.done _ hg i
  have hrow := Sparse.Batch.done _ hg j
  simp only [good,ready,Nat.shiftLeft_eq,one_mul,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at inv hrow
  have equ (b : Bool) :
      (↑(dot (f.row j) b f.lines >>> f.cut i) : ℚ) =
      72072 * ∑ s, p.reach (words j) s * view p b (f.cut i) f.lines s := by
    have hsmall := (below_le hf hrow.2.2.1 b (f.cut i)).trans_lt inv.1
    rw [Nat.shiftRight_eq_div_pow,split_dot _ _ (f.cut i),
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hsmall,zero_add]
    exact support_values h hp (order j) (f.cut_le hg _ _ hji i.isLt.le) hrow.2.2.1 b
  simp only [q,mul_sub,sum_sub_distrib,sub_eq_zero]
  have key (s t : ℚ) : s = t ↔ 72072 * s = 72072 * t :=
    (mul_right_inj' (by norm_num : (72072 : ℚ) ≠ 0)).symm
  rw [key,← equ,← equ,Nat.cast_inj]
  by_cases eq : j = i
  · subst i
    exact iff_of_false hrow.2.2.2.1 (by simp)
  · have st : j.val+1 ≤ i.val := lt_of_le_of_ne hji eq
    exact iff_of_true (higher (f.cut_le hg _ _ st i.isLt.le) hrow.2.2.2.2) eq

end System
end CF6753.Space.Joint
