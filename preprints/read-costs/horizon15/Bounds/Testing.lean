import Bounds.Separation
import CF6753.NumericProof
import Sparse.Range

/-! A column is an integer linear combination of stopped-output events.
Every event has a nonempty continuation, a run of one letter. -/
namespace CF6753.Space
open Numeric Finset
abbrev Ans := Box 5 5
structure Probe where
  a : A
  extra : ℕ
  y : Ans

def Probe.word (q : Probe) := List.replicate q.extra q.a ++ [q.a]

def Probe.score (q : Probe) (z : V) : ℚ :=
  let n := total z + (q.extra + 1)
  let k := min 5 n
  let y := fun i => (q.y i).val
  if total y = k then
    let m := prod fun i => pick (z i + if q.a = i then q.extra + 1 else 0) (y i)
    if m = 0 then 0 else (m : ℚ) / (pick n k : ℚ)
  else 0

theorem Probe.law (q : Probe) (z : V) :
    q.score z = boxLaw 5 5 (histWord z ++ q.word) q.y := by
  rw [boxLaw, ← suffixLaw_eq_target]
  simp only [Probe.score, suffixLaw, prod_eq, total_eq, Probe.word, List.length_append,
    List.length_replicate, List.length_singleton, List.count_append, List.count_replicate,
    List.count_singleton, beq_iff_eq, pick_eq]
  have h (i : A) : (if q.a = i then q.extra else 0) + (if q.a = i then 1 else 0) =
      (if q.a = i then q.extra + 1 else 0) := by split <;> simp_all
  simp only [h]
  split
  · split
    · simp_all
    · rfl
  · rfl

variable {S : Type} [Fintype S]
def Probe.response (q : Probe) (p : Policy A Ans S) :=
  future p q.a q.y (List.replicate q.extra q.a)

theorem Probe.eq {p : Policy A Ans S} (e : p.exactThrough (boxLaw 5 5) 14)
    (q : Probe) (z : V) (ok : total z + q.extra < 14) :
    ∑ s, p.reach (histWord z) s * q.response p s = q.score z := by
  rw [Probe.response, observe, e, Probe.law, Probe.word, List.append_assoc]
  simpa only [List.length_append, length_histWord, List.length_replicate, ← total_eq] using ok

abbrev Test := List (ℤ × Probe)
def eval (z : V) : Test → ℚ
  | [] => 0
  | (a,q)::t => (a : ℚ) * q.score z + eval z t

def response (p : Policy A Ans S) : Test → S → ℚ
  | [], _ => 0
  | (a,q)::t, s => (a : ℚ) * q.response p s + response p t s

theorem test_eq {p : Policy A Ans S} (e : p.exactThrough (boxLaw 5 5) 14)
    (z : V) (t : Test) (ok : ∀ u ∈ t, total z + u.2.extra < 14) :
    ∑ s, p.reach (histWord z) s * response p t s = eval z t := by
  induction t with
  | nil => simp [eval,response]
  | cons u t ih =>
    obtain ⟨a,q⟩ := u
    have h := q.eq e z (ok (a,q) List.mem_cons_self)
    simp only [response, eval, mul_add, sum_add_distrib]
    rw [ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)), ← h, mul_sum]
    congr 1
    exact sum_congr rfl fun s _ => mul_left_comm _ _ _

structure Family (n : ℕ) where
  row : Fin n → V
  test : Fin n → Test
namespace Family
variable {n : ℕ} (f : Family n)
def success (i j : Fin n) :=
  ((f.test i).all fun u => decide (total (f.row j) + u.2.extra < 14)) &&
  (decide (eval (f.row j) (f.test i) = 0) == decide (j ≠ i))

def good (i : Fin n) :=
  Sparse.Batch.run (f.success i) 0 (i.val+1)

theorem lower (h : Sparse.Batch.Block f.good 0 n) (p : Policy A Ans S)
    (e : p.exactThrough (boxLaw 5 5) 14) : n ≤ Fintype.card S := by
  apply triangular univ (fun j => p.reach (histWord (f.row j))) (fun i => response p (f.test i))
  intro i j hji
  have g : Sparse.Batch.Block (f.success i) 0 (i.val+1) :=
    Sparse.Batch.leaf _ (by simpa only [Nat.sub_zero] using Sparse.Batch.done _ h i)
  have he := g j (Nat.zero_le _) (Nat.lt_succ_of_le hji)
  simp only [success, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    decide_eq_decide] at he
  rw [test_eq e (f.row j) (f.test i) he.1]
  exact he.2
end Family

#print axioms Family.lower
end CF6753.Space
