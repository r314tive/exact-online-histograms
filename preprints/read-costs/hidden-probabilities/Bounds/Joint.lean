import Bounds.Testing
import CF6753.Minimax

/-! Stopped observations for a legal, exact, zero-excess policy.
    We use the last decision jointly with the answer, without conditioning
    on any earlier decision. -/
namespace CF6753.Space.Joint
open Numeric Finset
variable {S : Type} [Fintype S] {D : ℕ}

structure Optimal (p : Policy A Ans S) (D : ℕ) : Prop where
  legal : p.legal
  precise : p.exactThrough (boxLaw 5 5) D
  zero : Minimax.worst (boxLaw 5 5) D p = 0

theorem skip_eq {p : Policy A Ans S} (h : Optimal p D) (w : List A) (hw : w.length < D) :
    ∀ y, p.skip w y = common (boxLaw 5 5) w y := by
  let v := w ++ List.replicate (D-w.length) (0 : A)
  have hv : v.length = D := by simp only [v,List.length_append,List.length_replicate]; omega
  have he := Minimax.le_worst (boxLaw 5 5) D p v hv
  rw [h.zero, Policy.excess] at he
  have hn (i : ℕ) (hi : i ∈ range v.length) :
      0 ≤ p.cost (v.take i) - benchmark (boxLaw 5 5) (v.take i) := by
    apply sub_nonneg.mpr (Policy.benchmark_le h.legal (h.precise _ _))
    rw [List.length_take]
    exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hi).trans_eq hv)
  have hm : w.length ∈ range v.length := mem_range.mpr (hw.trans_eq hv.symm)
  have hh := (single_le_sum hn hm).trans he
  have e : v.take w.length = w := by simp [v]
  rw [e] at hh
  exact (Policy.tight_iff h.legal (h.precise _ hw)).mp
    (le_antisymm (sub_nonpos.mp hh) (Policy.benchmark_le h.legal (h.precise _ hw)))

def skipFuture (p : Policy A Ans S) (y : Ans) : List A → S → ℚ
  | [], s => (p.step s).stopSkip y
  | a::v, s => ∑ t, ((p.step s).goSkip t + (p.step s).goRead a t) * skipFuture p y v t

theorem skip_test (p : Policy A Ans S) (y : Ans) (w v : List A) :
    ∑ s, p.reach w s * skipFuture p y v s = p.skip (w ++ v) y := by
  induction v generalizing w with
  | nil => simp only [List.append_nil,skipFuture,Policy.skip]
  | cons a v ih =>
    rw [show w ++ a :: v = w ++ [a] ++ v by simp, ← ih, Policy.reach_snoc]
    simp only [skipFuture, Policy.advance, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

def scaled (n : ℕ) (z : V) (y : Ans) : ℕ :=
  if total (fun i => (y i).val) = min 5 n then
    (72072 / pick n (min 5 n)) * prod (fun i => pick (z i) (y i).val)
  else 0

theorem unit_ok : ∀ i : Fin 16, 72072 % pick i.val (min 5 i.val) = 0 := by decide +kernel

theorem scaled_eq (z : V) (v : List A) (y : Ans) (hn : total z + v.length ≤ 15) :
    (scaled (total z + v.length) (fun i => z i + v.count i) y : ℚ) =
      72072 * boxLaw 5 5 (histWord z ++ v) y := by
  let n := total z + v.length
  have hd : 72072 % pick n (min 5 n) = 0 := unit_ok ⟨n,by unfold n;omega⟩
  have hp : 0 < pick n (min 5 n) := by rw [pick_eq]; exact Nat.choose_pos (min_le_right _ _)
  have hq : (↑(72072 / pick n (min 5 n) : ℕ) : ℚ) = 72072 / pick n (min 5 n) := by
    apply (eq_div_iff (by exact_mod_cast hp.ne')).mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
  rw [boxLaw,← suffixLaw_eq_target,scaled]
  simp only [suffixLaw, ← total_eq]
  split
  · rw [Nat.cast_mul,hq,prod_eq]
    simp only [n,pick_eq]
    ring
  · simp

inductive Query where
  | answer (a : A) (extra : ℕ) (y : Ans)
  | shared (b : V)

def ones : Ans := fun _ => 1

def Query.before : Query → ℕ
  | .answer _ k _ => k
  | .shared b => total b

def Query.atRow (z : V) : Query → ℕ
  | .answer a k y =>
      scaled (total z + (k+1)) (fun i => z i + if a = i then k+1 else 0) y
  | .shared b =>
      low (fun a => scaled (total z + (total b + 1))
        (fun i => z i + (b i + if a = i then 1 else 0)) ones)

def Query.test (p : Policy A Ans S) : Query → S → ℚ
  | .answer a k y => future p a y (List.replicate k a)
  | .shared b => skipFuture p ones (histWord b)

theorem Query.agrees {p : Policy A Ans S} (h : Optimal p D) (hl : D ≤ 15)
    (z : V) (q : Query) (fit : total z + q.before < D) :
    (q.atRow z : ℚ) = 72072 * ∑ s, p.reach (histWord z) s * q.test p s := by
  cases q with
  | answer a k y =>
    change total z + k < D at fit
    rw [Query.test,observe,h.precise _ (by
      simpa only [List.length_append,length_histWord,← total_eq,List.length_replicate] using fit),
      List.append_assoc,← scaled_eq _ _ _ (by simp; omega)]
    simp only [Query.atRow,List.count_append,List.count_replicate,List.count_singleton,
      List.length_append,List.length_singleton,List.length_replicate,beq_iff_eq]
    have e (i : A) : (if a = i then k else 0) + (if a = i then 1 else 0) =
        (if a = i then k+1 else 0) := by split <;> simp_all
    simp only [e]
  | shared b =>
    change total z + total b < D at fit
    rw [Query.test,skip_test,skip_eq h _ (by
      simpa only [List.length_append,length_histWord,← total_eq] using fit),Query.atRow]
    let r : V := fun a => scaled (total z + (total b + 1))
        (fun i => z i + (b i + if a = i then 1 else 0)) ones
    let f := fun a : A => boxLaw 5 5 ((histWord z ++ histWord b) ++ [a]) ones
    have e (a : A) : (r a : ℚ) = 72072 * f a := by
      unfold f
      rw [List.append_assoc,← scaled_eq _ _ _ (by
        simp only [List.length_append,length_histWord,← total_eq,List.length_singleton]; omega)]
      simp only [r,List.count_append,count_histWord,List.count_singleton,List.length_append,
        length_histWord,← total_eq,List.length_singleton,beq_iff_eq]
    let s := univ.image f
    have hs : s.Nonempty := univ_nonempty.image f
    change (low r : ℚ) = 72072 * s.min' hs
    apply le_antisymm
    · obtain ⟨a,_,ha⟩ := mem_image.mp (min'_mem s hs)
      rw [← ha,← e]
      exact_mod_cast low_le r a
    · obtain ⟨a,ha⟩ := low_mem r
      rw [ha,e]
      exact mul_le_mul_of_nonneg_left (min'_le _ _ (mem_image_of_mem f (mem_univ a))) (by decide)

#print axioms Query.agrees
end CF6753.Space.Joint
