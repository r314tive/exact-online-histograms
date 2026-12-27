import Sparse.Bags
import Sparse.Codec

namespace CF6753.Sparse
open Finset Packed

variable {P X : Type}

structure Branch (P : Type) where
  word : ℕ
  links : Bag P

def Branch.ok (b : Branch P) : Bool :=
  decide (clean b.word 126) && (b.word % (radix-1) == Bag.total b.links)

structure Partial (P : Type) where
  b : ℕ
  sk : Branch P
  rd : A → Branch P

def Partial.ok (r : Partial P) : Bool :=
  decide (0 < r.b) && r.sk.ok && Numeric.axes.all fun a =>
    (r.rd a).ok && (Bag.total r.sk.links + Bag.total (r.rd a).links == r.b)

structure Context (P X : Type) where
  n : Start5
  level : ℕ
  child : A → X
  active : Bag P
  grant : Bag P

structure Table (P X : Type) where
  u : ℕ
  D : ℕ
  root : X
  source : P → Partial P
  node : X → Context P X

/-- Verify a nonnegative difference in each lane. A borrow would set a guard bit. -/
def fitsWord (x y : ℕ) : Bool :=
  decide (clean x 126) && decide (clean (y-x) 126) && (x + (y-x) == y)

theorem fitsWord_le {x y : ℕ} (h : fitsWord x y = true) (t : Y) :
    atY x t ≤ atY y t := by
  simp only [fitsWord,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases atY_index t with z | ⟨i,hi,e⟩
  · simp only [z,le_refl]
  · rw [e,e]
    exact lane_le h.1.1 h.1.2 h.2 hi

variable [DecidableEq P]
def Partial.raw (r : Partial P) : Row A Y P where
  stopSkip y := atY r.sk.word y
  stopRead a y := atY (r.rd a).word y
  goSkip p := Bag.coeff r.sk.links p
  goRead a p := Bag.coeff (r.rd a).links p

def Table.decode (t : Table P X) : Input P X where
  root := t.root
  level x := (t.node x).level
  counts x := (t.node x).n
  next x := (t.node x).child
  scale p := (t.source p).b
  part p := (t.source p).raw
  copies x p := (Bag.coeff (t.node x).active p : ℚ) / t.u
  grant x p := (Bag.coeff (t.node x).grant p : ℚ) / t.u
  depth := t.D

variable [Fintype P]
theorem Branch.sums {b : Branch P} (h : b.ok = true) :
    clean b.word 126 ∧
    (∑ y : Y, (atY b.word y : ℚ)) = (Bag.total b.links : ℚ) ∧
    (∑ p, (Bag.coeff b.links p : ℚ)) = (Bag.total b.links : ℚ) := by
  rw [ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1,?_,?_⟩
  · exact_mod_cast (sum_atY h.1).trans h.2
  · exact_mod_cast (Bag.total_eq b.links).symm

theorem Partial.source {r : Partial P} (h : r.ok = true) : 0 < (r.b : ℚ) ∧
    r.raw.balanced r.b := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨_,hs,gs⟩ := Branch.sums h.1.2
  refine ⟨by exact_mod_cast h.1.1, fun _ => Nat.cast_nonneg _,fun _ _ => Nat.cast_nonneg _,
    fun _ => Nat.cast_nonneg _,fun _ _ => Nat.cast_nonneg _,hs.trans gs.symm,?_,?_⟩
  · intro a
    obtain ⟨_,hd,gd⟩ := Branch.sums (h.2 a (Numeric.mem_axes _)).1
    exact hd.trans gd.symm
  · intro a
    obtain ⟨ha,hb⟩ := h.2 a (Numeric.mem_axes _)
    obtain ⟨_,hd,_⟩ := Branch.sums ha
    simp only [raw,hs,hd,← Nat.cast_add,hb]

omit [Fintype P] [DecidableEq P] in
theorem Partial.clean_sk {r : Partial P} (h : r.ok = true) : clean r.sk.word 126 := by
  simp only [ok,Branch.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2.1

omit [Fintype P] [DecidableEq P] in
theorem Partial.clean_rd {r : Partial P} (h : r.ok = true) (a : A) : clean (r.rd a).word 126 := by
  simp only [ok,Branch.ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact (h.2 a (Numeric.mem_axes a)).1.1

namespace Table
variable (t : Table P X)
theorem reduce_eq (x : X) (v : P → ℕ) :
    t.decode.reduce x (fun p => (v p : ℚ)) =
      (Bag.dot (t.node x).active v : ℚ) / t.u := by
  rw [Input.reduce,Bag.dot_eq,Nat.cast_sum,Finset.sum_div]
  exact sum_congr rfl fun p _ => by simp only [decode,Nat.cast_mul,div_mul_eq_mul_div]

theorem reduce_at (x : X) (v : P → ℕ) (hc : ∀ p, clean (v p) 126)
    (hw : Bag.total (t.node x).active < 2 ^ 30) (y : Y) :
    t.decode.reduce x (fun p => (atY (v p) y : ℚ)) =
      (atY (Bag.dot (t.node x).active v) y : ℚ) / t.u := by
  rw [t.reduce_eq x (fun p => atY (v p) y)]
  have he : Bag.dot (t.node x).active (fun p => atY (v p) y) =
      atY (Bag.dot (t.node x).active v) y := by
    rcases atY_index y with hz | ⟨i,hi,hy⟩
    · simp [hz,Bag.dot]
    · simp only [hy]
      exact (lane_weighted_list (t.node x).active Prod.snd
        (fun b => v b.1) (fun b _ => hc _) hw hi).symm
  rw [he]

def traffic (x : X) (a : A) : Bag P :=
  (t.node x).grant ++ Bag.send (t.node x).active
    (fun p => (t.source p).sk.links ++ ((t.source p).rd a).links)

def edgeOK (x : X) (a : A) : Bool :=
  let n := t.node x
  let c := t.node (n.child a)
  c.level == n.level + 1 &&
  (Numeric.axes.all fun i => c.n i == n.n i + if a = i then 1 else 0) &&
  Bag.fits (t.traffic x a) c.active (fun p => (t.source p).b)

theorem flow (x : X) (a : A) (he : t.edgeOK x a = true) (p : P) :
    0 ≤ t.decode.fill x a p := by
  simp only [edgeOK,Bool.and_eq_true] at he
  have hh := Bag.fits_le he.2 p
  simp only [traffic,Bag.coeff_append,Bag.coeff_send] at hh
  unfold Input.fill Input.used
  have hh' := t.reduce_eq x (fun q => Bag.coeff (t.source q).sk.links p +
      Bag.coeff ((t.source q).rd a).links p)
  simp only [decode,Partial.raw,← Nat.cast_add] at hh' ⊢
  rw [hh']
  rw [sub_nonneg,div_mul_eq_mul_div,← Nat.cast_mul,add_comm,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg _)

end Table
end CF6753.Sparse
