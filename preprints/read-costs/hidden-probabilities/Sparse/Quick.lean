import Sparse.Range
import Sparse.WideFit
import Sparse.Merge

namespace CF6753.Sparse
open Packed

structure Atom (P : Type) where
  scale : Nat
  payload : Nat
  sk : Bag P
  rd : A → Bag P

def Atom.toRow {P} (a : Atom P) := Wide.unpack a.scale a.payload a.sk a.rd

structure Plan (N K : Nat) where
  u : Nat
  D : Nat
  root : Fin K
  atom : Fin N → Atom (Fin N)
  node : Fin K → Context (Fin N) (Fin K)

variable {N K : Nat}
namespace Plan
variable (t : Plan N K)
def tab : Table (Fin N) (Fin K) :=
  ⟨t.u,t.D,t.root,fun p => (t.atom p).toRow,t.node⟩
def edge (x : Fin K) (a : A) : Bool :=
  let n := t.node x
  let c := t.node (n.child a)
  c.level == n.level + 1 &&
  (Numeric.axes.all fun i => c.n i == n.n i + if a = i then 1 else 0) &&
  Bag.linearFits (t.tab.traffic x a) c.active (fun p => (t.atom p).scale)

theorem edge_eq {x : Fin K} {a : A} (h : t.edge x a = true) :
    t.tab.edgeOK x a = true := by
  rw [edge,Bool.and_eq_true] at h
  rw [Table.edgeOK,Bool.and_eq_true]
  have hh := Bag.linearFits_sound h.2
  rw [Subsingleton.elim (fun a b : Fin N => LinearOrder.toDecidableEq a b)
    (instDecidableEqFin N)] at hh
  exact ⟨h.1,hh⟩

def good (x : Fin K) : Bool :=
  let n := t.node x
  let g := DAG.direct n.n t.u
  let m := Bag.dot n.active (fun p => (t.atom p).payload)
  valid n.n t.u &&
  decide (Bag.total n.active < 2 ^ 18) &&
  decide (Bag.dot n.active (fun p => (t.atom p).scale) < t.u) &&
  Wide.fits m (Wide.join g.1 g.2) &&
  (if n.level + 1 < t.D then
    (Bag.total n.grant + (Wide.part m 0 % (radix-1)) == g.1 % (radix-1)) &&
    Numeric.axes.all (t.edge x)
   else true)

theorem good_eq (hp : Batch.Block t.tab.goodP 0 N)
    (x : Fin K) (h : t.good x = true) : t.tab.goodX x = true := by
  have hc : ∀ p i, i < 6 → clean (Wide.part (t.atom p).payload i) 126 :=
    fun p => Wide.ok_clean (sk := (t.atom p).sk) (rd := (t.atom p).rd)
      (b := (t.atom p).scale) (Batch.done _ hp p)
  simp only [good,DAG.direct_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv,hw⟩,hb⟩,hfit⟩,he⟩ := h
  obtain ⟨hs,hr⟩ := clean_goals hv
  obtain ⟨sa,ra⟩ := Wide.fits_all (t.node x).active (fun p => (t.atom p).payload)
    hc hw hs hr hfit
  simp only [Table.goodX,Table.checkWith,DAG.direct_eq,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hv,hw⟩,hb⟩,sa⟩,fun a _ => ra a⟩,?_⟩
  by_cases hm : (t.node x).level + 1 < t.D
  · rw [if_pos hm,Bool.and_eq_true,List.all_eq_true,
      Wide.part_dot _ _ hc hw (by decide : 0 < 6)] at he
    rw [if_pos (show (t.tab.node x).level + 1 < t.tab.D from hm), Bool.and_eq_true,List.all_eq_true]
    exact ⟨he.1,fun a ha => t.edge_eq (he.2 a ha)⟩
  · rw [if_neg (show ¬ (t.tab.node x).level + 1 < t.tab.D from hm)]

theorem done (z : Start5) (k : ℕ) (h : t.tab.rootOK z k = true)
    (hp : Batch.Block t.tab.goodP 0 N) (hx : Batch.Block t.good 0 K) :
    Horizon.Has z k :=
  Table.done t.tab z k h hp fun i a b => t.good_eq hp i (hx i a b)

end Plan
end CF6753.Sparse
