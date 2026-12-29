import Sparse.Bags

/-!
A merge-based check for sparse aggregate capacities. Every entry carries
a nonnegative demand and supply. Sorting is used to combine equal keys.
Soundness does not depend on order or unique supports: each merge
preserves the signed balance of every key, and a final nonnegative
balance at every remaining entry is sufficient. There is no truncating
subtraction in the executable test.
-/
namespace CF6753.Sparse.Bag
namespace Merge
variable {P : Type} [LinearOrder P]

structure Entry (P : Type) where
  key : P
  need : ℕ
  cap : ℕ

abbrev Batch (P : Type) := List (Entry P)

def credit (x : Entry P) (i : P) : ℤ :=
  if x.key = i then (x.cap : ℤ) - x.need else 0

def bal (xs : Batch P) (i : P) : ℤ := (xs.map (credit · i)).sum

def add (x y : Entry P) : Entry P := ⟨x.key,x.need + y.need,x.cap + y.cap⟩

/-- Structural recursion on the second sorted input while the first
head x is pending. The continuation owns the first tail. -/
def scan (x : Entry P) (xs : Batch P) (tail : Batch P → Batch P) : Batch P → Batch P
  | [] => x :: xs
  | y :: ys =>
    if x.key = y.key then add x y :: tail ys
    else if x.key < y.key then x :: tail (y :: ys)
    else y :: scan x xs tail ys

def merge : Batch P → Batch P → Batch P
  | [] => id
  | x :: xs => scan x xs (merge xs)

@[simp] theorem cons (x : Entry P) (xs : Batch P) (i : P) :
    bal (x :: xs) i = credit x i + bal xs i := by simp [bal]

@[simp] theorem nil (i : P) : bal [] i = 0 := rfl

theorem credit_add (x y : Entry P) (h : x.key = y.key) (i : P) :
    credit (add x y) i = credit x i + credit y i := by
  simp only [credit,add,h]
  split <;> omega

theorem merge_bal (xs ys : Batch P) (i : P) :
    bal (merge xs ys) i = bal xs i + bal ys i := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ih =>
    rw [merge]
    induction ys with
    | nil => simp [scan]
    | cons y ys hy =>
      rw [scan]
      split
      · rename_i h
        simp only [cons,ih,credit_add x y h]
        omega
      · split
        · simp only [cons,ih]
          omega
        · simp only [cons,hy]
          omega

/-- Binary counter of sorted batches, lowest occupied level first. -/
def push (xs : Batch P) : List (Batch P) → List (Batch P)
  | [] => [xs]
  | [] :: bs => xs :: bs
  | (x::t) :: bs => [] :: push (merge xs (x::t)) bs

def runs : Batch P → List (Batch P)
  | [] => []
  | x::xs => push [x] (runs xs)

def drain (bs : List (Batch P)) : Batch P := bs.foldl merge []
def balance (bs : List (Batch P)) (i : P) := (bs.map (bal · i)).sum

@[simp] theorem bcons (b : Batch P) (bs : List (Batch P)) (i : P) :
    balance (b::bs) i = bal b i + balance bs i := by simp [balance]

theorem push_bal (b : Batch P) (bs : List (Batch P)) (i : P) :
    balance (push b bs) i = bal b i + balance bs i := by
  induction bs generalizing b with
  | nil => simp [push]
  | cons ys bs ih =>
    cases ys with
    | nil => simp [push]
    | cons x t => simp only [push,bcons,nil,ih,merge_bal,zero_add,add_assoc]

theorem runs_bal (xs : Batch P) (i : P) : balance (runs xs) i = bal xs i := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [runs,push_bal,ih]

theorem drain_bal (bs : List (Batch P)) (i : P) :
    bal (drain bs) i = balance bs i := by
  have aux (b : Batch P) : bal (bs.foldl merge b) i = bal b i + balance bs i := by
    induction bs generalizing b with
    | nil => simp [balance]
    | cons y ys ih => simp only [List.foldl_cons,ih,merge_bal,bcons,add_assoc]
  simpa [drain] using aux []

def batch (b c : Bag P) (v : P → ℕ) : Batch P :=
  b.map (fun x => ⟨x.1,x.2,0⟩) ++ c.map (fun x => ⟨x.1,0,x.2 * v x.1⟩)

theorem batch_bal (b c : Bag P) (v : P → ℕ) (i : P) :
    bal (batch b c v) i = (↑(coeff c i * v i) : ℤ) - coeff b i := by
  induction b with
  | nil =>
    induction c with
    | nil => simp [batch,coeff]
    | cons x xs ih =>
      obtain ⟨p,n⟩ := x
      simp only [batch,List.map_nil,List.nil_append,List.map_cons,cons,coeff_cons] at ih ⊢
      by_cases h : p = i
      · subst p
        simp [ih,credit,add_mul]
        ring
      · simp [ih,credit,h]
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    simp only [batch,List.map_cons,List.cons_append,cons,coeff_cons] at ih ⊢
    by_cases h : p = i <;> simp [credit,h,ih]
    omega

theorem check_nonneg {z : Batch P}
    (h : z.all (fun e => decide (e.need ≤ e.cap)) = true) (i : P) :
    0 ≤ bal z i := by
  induction z with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [cons]
    apply add_nonneg _ (ih h.2)
    unfold credit
    split
    · exact sub_nonneg.mpr (by exact_mod_cast h.1)
    · exact le_rfl
end Merge

open Merge
variable {P : Type} [LinearOrder P]

def linearFits (b next : Bag P) (scale : P → ℕ) : Bool :=
  if b.isEmpty then true else
    (drain (runs (batch b next scale))).all (fun e => decide (e.need ≤ e.cap))

theorem linearFits_le {b next : Bag P} {scale : P → ℕ}
    (h : linearFits b next scale = true) (i : P) :
    coeff b i ≤ coeff next i * scale i := by
  unfold linearFits at h
  split at h
  · rename_i he
    rw [List.isEmpty_iff.mp he]
    exact Nat.zero_le _
  · have hh := check_nonneg h i
    rw [drain_bal,runs_bal,batch_bal] at hh
    exact_mod_cast sub_nonneg.mp hh

theorem linearFits_sound {b next : Bag P} {scale : P → ℕ}
    (h : linearFits b next scale = true) : fits b next scale = true := by
  apply List.all_eq_true.mpr
  intro x _
  exact decide_eq_true (linearFits_le h x.1)

end CF6753.Sparse.Bag
namespace CF6753.Sparse.Bag
open Merge
variable {P : Type} [LinearOrder P]

/-- Merge demand with a preordered list of capacities. Order and unique
keys are only performance hints. If the proposed order is unsuitable a
matching pair can remain split, so the test may reject a feasible edge.
The balance proof makes a false acceptance impossible in any order. -/
def preorderedFits (b next : Bag P) (scale : P → ℕ) : Bool :=
  if b.isEmpty then true else
    (merge (drain (runs (batch b [] scale))) (batch [] next scale)).all
      (fun e => decide (e.need ≤ e.cap))

theorem preorderedFits_le {b next : Bag P} {scale : P → ℕ}
    (h : preorderedFits b next scale = true) (i : P) :
    coeff b i ≤ coeff next i * scale i := by
  unfold preorderedFits at h
  split at h
  · rename_i he
    rw [List.isEmpty_iff.mp he]
    exact Nat.zero_le _
  · have hh := check_nonneg h i
    rw [merge_bal,drain_bal,runs_bal,batch_bal,batch_bal] at hh
    simp only [show coeff ([] : Bag P) i = 0 from rfl,zero_mul,Nat.cast_zero] at hh
    omega

theorem preorderedFits_sound {b next : Bag P} {scale : P → ℕ}
    (h : preorderedFits b next scale = true) : fits b next scale = true := by
  apply List.all_eq_true.mpr
  intro x _
  exact decide_eq_true (preorderedFits_le h x.1)

/-- Both bags supplied in compatible order without duplicate keys.
As above, correctness of success is unconditional. -/
def pairedFits (b next : Bag P) (scale : P → ℕ) : Bool :=
  if b.isEmpty then true else
    (merge (batch b [] scale) (batch [] next scale)).all
      (fun e => decide (e.need ≤ e.cap))

theorem pairedFits_le {b next : Bag P} {scale : P → ℕ}
    (h : pairedFits b next scale = true) (i : P) :
    coeff b i ≤ coeff next i * scale i := by
  unfold pairedFits at h
  split at h
  · rename_i he
    rw [List.isEmpty_iff.mp he]
    exact Nat.zero_le _
  · have hh := check_nonneg h i
    rw [merge_bal,batch_bal,batch_bal] at hh
    simp only [show coeff ([] : Bag P) i = 0 from rfl,zero_mul,Nat.cast_zero] at hh
    omega

theorem pairedFits_sound {b next : Bag P} {scale : P → ℕ}
    (h : pairedFits b next scale = true) : fits b next scale = true := by
  apply List.all_eq_true.mpr
  intro x _
  exact decide_eq_true (pairedFits_le h x.1)

/-- Expected sorted capacities can be a poor hint after a frame
permutation. On rejection check both bags via sorted runs. -/
def hintedFits (b next : Bag P) (scale : P → ℕ) : Bool :=
  preorderedFits b next scale || linearFits b next scale

theorem hintedFits_sound {b next : Bag P} {scale : P → ℕ}
    (h : hintedFits b next scale = true) : fits b next scale = true := by
  rcases Bool.or_eq_true_iff.mp h with yes | yes
  · exact preorderedFits_sound yes
  · exact linearFits_sound yes

end CF6753.Sparse.Bag
