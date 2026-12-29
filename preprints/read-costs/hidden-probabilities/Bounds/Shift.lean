import Bounds.Joint

/-! A single pair of nonnegative integer dot products per history certifies
all the later zero entries of a triangular matrix. The response on a test
uses *all* higher bits. No one-to-one encoding of columns is required. -/
namespace CF6753.Space.Joint
open Numeric Finset
variable {S : Type} [Fintype S] {D M : ℕ}

structure Line where
  q : Query
  pos : ℕ
  neg : ℕ

def Line.coeff (a : Line) (side : Bool) : ℕ := if side then a.pos else a.neg

def Line.fits (mask : ℕ) (a : Line) : Bool :=
  (a.pos &&& mask == a.pos) && (a.neg &&& mask == a.neg)

def Line.valid (D : ℕ) (z : V) (l : ℕ) (a : Line) : Bool :=
  decide (a.q.atRow z ≤ 72072) &&
    (decide (total z + a.q.before < D) || ((a.pos >>> l == 0) && (a.neg >>> l == 0)))

def dot (z : V) (side : Bool) : List Line → ℕ
  | [] => 0
  | a::r => a.q.atRow z * a.coeff side + dot z side r

def atShift (z : V) (side : Bool) (k : ℕ) : List Line → ℕ
  | [] => 0
  | a::r => a.q.atRow z * (a.coeff side >>> k) + atShift z side k r

def below (z : V) (side : Bool) (k : ℕ) : List Line → ℕ
  | [] => 0
  | a::r => a.q.atRow z * (a.coeff side % 2^k) + below z side k r

def view (p : Policy A Ans S) (side : Bool) (k : ℕ) : List Line → S → ℚ
  | [], _ => 0
  | a::r, s => ((a.coeff side >>> k : ℕ) : ℚ) * a.q.test p s + view p side k r s

theorem split_dot (z : V) (side : Bool) (k : ℕ) (r : List Line) :
    dot z side r = below z side k r + 2^k * atShift z side k r := by
  induction r with
  | nil => simp [dot,below,atShift]
  | cons a r ih =>
    rw [dot,ih,below,atShift,Nat.shiftRight_eq_div_pow]
    conv_lhs => lhs; rhs; rw [← Nat.mod_add_div (a.coeff side) (2^k)]
    ring

theorem below_le {z : V} {l : ℕ} {r : List Line}
    (hf : r.all (Line.fits M) = true) (hv : r.all (Line.valid D z l) = true)
    (side : Bool) (k : ℕ) :
    below z side k r ≤ r.length * (72072 * (M % 2^k)) := by
  induction r with
  | nil => simp [below]
  | cons a r ih =>
    rw [List.all_cons,Bool.and_eq_true] at hf hv
    have hu := hv.1
    simp only [Line.valid,Bool.and_eq_true,decide_eq_true_eq] at hu
    have hc : a.coeff side &&& M = a.coeff side := by
      have hh := hf.1
      simp only [Line.fits,Bool.and_eq_true,beq_iff_eq] at hh
      cases side
      · exact hh.2
      · exact hh.1
    have he := congrArg (fun x => x % 2^k) hc
    change (a.coeff side &&& M) % 2^k = _ at he
    rw [Nat.and_mod_two_pow] at he
    have hm : a.coeff side % 2^k ≤ M % 2^k := he.symm.le.trans Nat.and_le_right
    rw [below,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih hf.2 hv.2) (Nat.mul_le_mul hu.1 hm)

theorem higher {l k a b : ℕ} (h : l ≤ k) (e : a >>> l = b >>> l) : a >>> k = b >>> k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.shiftRight_add,Nat.shiftRight_add,e]

theorem test_entry {p : Policy A Ans S} (hp : Optimal p D) (hl : D ≤ 15)
    {z : V} {l k : ℕ} (h : l ≤ k) (side : Bool) {a : Line}
    (hv : Line.valid D z l a = true) :
    (↑(a.q.atRow z * (a.coeff side >>> k)) : ℚ) =
      72072 * (((a.coeff side >>> k : ℕ) : ℚ) *
        ∑ s, p.reach (histWord z) s * a.q.test p s) := by
  simp only [Line.valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  rcases hv.2 with he | he
  · rw [Nat.cast_mul, Query.agrees hp hl _ _ he]
    ring
  · have hh : a.coeff side >>> l = 0 >>> l := by
      cases side
      · simpa [Line.coeff] using he.2
      · simpa [Line.coeff] using he.1
    rw [higher h hh]
    simp

theorem exposes {p : Policy A Ans S} (hp : Optimal p D) (hl : D ≤ 15)
    {z : V} {l k : ℕ} (h : l ≤ k) {r : List Line} (hv : r.all (Line.valid D z l) = true)
    (side : Bool) :
    (atShift z side k r : ℚ) =
      72072 * ∑ s, p.reach (histWord z) s * view p side k r s := by
  induction r with
  | nil => simp [atShift,view]
  | cons a r ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    rw [atShift,Nat.cast_add,test_entry hp hl h side hv.1,ih hv.2,← mul_add]
    simp only [view,mul_add,sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm]

structure System (n : ℕ) where
  row : Fin n → V
  cut : ℕ → ℕ
  mask : ℕ
  lines : List Line

namespace System
variable {n : ℕ} (f : System n)

def ready (k : ℕ) : Bool :=
  let b := 1 <<< k
  decide (f.lines.length * (72072 * (f.mask % b)) < b)

def good (D : ℕ) (i : Fin n) : Bool :=
  let z := f.row i
  let l := f.cut i
  let k := f.cut (i.val+1)
  let a := dot z true f.lines
  let b := dot z false f.lines
  f.ready l && (decide (l ≤ k) && (f.lines.all (Line.valid D z l) &&
    (decide (a >>> l ≠ b >>> l) && (a >>> k == b >>> k))))

theorem cut_le (hg : Sparse.Batch.Block (f.good D) 0 n) (i j : ℕ)
    (hi : i ≤ j) (hj : j ≤ n) : f.cut i ≤ f.cut j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h := Sparse.Batch.done _ hg ⟨j,hj⟩
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (ih (by omega)).trans h.2.1

theorem lower (hp : D ≤ 15) (hf : f.lines.all (Line.fits f.mask) = true)
    (hg : Sparse.Batch.Block (f.good D) 0 n) (p : Policy A Ans S) (h : Optimal p D) :
    n ≤ Fintype.card S := by
  let q (i : Fin n) (s : S) :=
    view p true (f.cut i) f.lines s - view p false (f.cut i) f.lines s
  apply triangular univ (fun j => p.reach (histWord (f.row j))) q
  intro i j hji
  have inv := Sparse.Batch.done _ hg i
  have hrow := Sparse.Batch.done _ hg j
  simp only [good,ready,Nat.shiftLeft_eq,one_mul,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at inv hrow
  have equ (b : Bool) :
      (↑(dot (f.row j) b f.lines >>> f.cut i) : ℚ) =
      72072 * ∑ s, p.reach (histWord (f.row j)) s * view p b (f.cut i) f.lines s := by
    have hsmall := (below_le hf hrow.2.2.1 b (f.cut i)).trans_lt inv.1
    rw [Nat.shiftRight_eq_div_pow,split_dot _ _ (f.cut i),
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hsmall,zero_add]
    exact exposes h hp (f.cut_le hg _ _ hji i.isLt.le) hrow.2.2.1 b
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
#print axioms System.lower
end CF6753.Space.Joint
