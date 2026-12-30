import FrameWitness
import extras.Edges

/-! Inspect a single marked path from the same table as the horizon
certificate. The data are untrusted. A new endpoint cannot be inferred
from the bare existential theorem about the original table. -/
namespace Draws.Recorded
open CF6753 Sparse Packed
variable {P X : Type}

def test (s : Table P X) (v : Word5) (d u : ℕ) : Bool :=
  let r := walk s s.root v
  (v.length == 9) && r.1 && (s.u == u) &&
    ((DAG.direct (s.node r.2).n s.u).1 % (radix-1) == s.sk r.2 % (radix-1) + d)

theorem decoded {s : Table P X} {v : Word5} {d u : ℕ} (h : test s v d u = true) :
    v.length=9 ∧ (walk s s.root v).1=true ∧
      (d : ℚ)/u = amount s (walk s s.root v).2 := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,DAG.direct_eq] at h
  obtain ⟨⟨⟨hv,hw⟩,hu⟩,ht⟩ := h
  refine ⟨hv,hw,?_⟩
  rw [amount,ht,Nat.cast_add,add_sub_cancel_left,hu]

open CF6753.Sparse.Auto
variable {N K : ℕ} (t : Plan N K) (w : Fin K → A → group t.tab)

theorem extract (codes : Fin K → A → Nat × Nat)
    {z : Start5} (h : t.tab.rootOK z 10 = true)
    (hp : Batch.Block t.tab.goodP 0 N)
    (hx : Batch.Block (Coded.rep t w codes) 0 K)
    {v : Word5} {d u : ℕ} (hv : test t.tab v d u = true) :
    Quoted z ((d:ℚ)/u) := by
  classical
  have hh : (frame t.tab).check t.tab w z 10 = true := by
    simp only [Table.rootOK,Bool.and_eq_true] at h
    simp only [Frame.check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨h,Batch.done _ hp⟩,fun i =>
       ByEdge.rep_eq t w (Coded.ordered codes) codes hp i (Batch.done _ hx i)⟩
  obtain ⟨hl,ho,hr⟩ := decoded hv
  exact reserved (frame t.tab) t.tab w (symmetry t.tab) hh v hl ho hr.le

end Draws.Recorded
