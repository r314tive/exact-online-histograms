import Sparse.Horizon
import Sparse.FastDAG

namespace CF6753.Sparse
open Packed

namespace Batch
variable {n : ℕ} (f : Fin n → Bool)
def run (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => run start k && if h : start+k < n then f ⟨start+k,h⟩ else false

def Block (left right : ℕ) : Prop :=
  ∀ i : Fin n, left ≤ i.val → i.val < right → f i = true

theorem leaf {l r : ℕ} (h : run f l (r-l) = true) : Block f l r := by
  suffices ∀ len, run f l len = true → Block f l (l+len) by
    intro i hi hj
    exact this (r-l) h i hi (by omega)
  intro len
  induction len with
  | zero => intro _ i; omega
  | succ k ih =>
    rw [run,Bool.and_eq_true]
    rintro ⟨ha,hb⟩ i hi hj
    by_cases h : i.val < l+k
    · exact ih ha i hi h
    · have he : l+k = i.val := by omega
      simp only [he, i.isLt, ↓reduceDIte] at hb
      exact hb

theorem join {l m r : ℕ} (s : Block f l m) (t : Block f m r) : Block f l r := by
  intro i hi hj
  exact if h : i.val < m then s i hi h else t i (le_of_not_gt h) hj

theorem done (b : Block f 0 n) (i : Fin n) : f i = true := b i (Nat.zero_le _) i.isLt

end Batch
namespace Table
variable {N K : ℕ} (t : Table (Fin N) (Fin K))

def rootOK (z : Start5) (k : ℕ) :=
  (t.D == k) && ((t.node t.root).level == 0) &&
  (Numeric.axes.all fun i => (t.node t.root).n i == z i) &&
  (t.node t.root).active.isEmpty
def goodP (i : Fin N) := (t.source i).ok
def goodX (i : Fin K) := t.checkWith i (DAG.direct (t.node i).n t.u)
theorem done (z : Start5) (k : ℕ) (h : t.rootOK z k = true)
    (hp : Batch.Block t.goodP 0 N) (hx : Batch.Block t.goodX 0 K) :
    Horizon.Has z k := by
  apply Horizon.of_check t z k
  simp only [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  simp only [rootOK,Bool.and_eq_true] at h
  refine ⟨⟨h, Batch.done _ hp⟩, ?_⟩
  simpa only [goodX,DAG.direct_eq,nodeOK] using Batch.done _ hx

end Table

/-- Bounded height lookup. References are explicitly shared by definition names. -/
def branch {α : Type} (pivot : Nat) (l r : Nat → α) (i : Nat) :=
  if i < pivot then l i else r i

end CF6753.Sparse
