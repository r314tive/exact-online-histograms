import Sparse.Auto

namespace CF6753.Sparse.Auto
open Packed

variable {N K : Nat} (t : Plan N K) (w : Fin K → A → group t.tab)
def extT := (frame t.tab).expand t.tab w
def edge (x : Fin K × group t.tab) (a : A) : Bool :=
  let n := (extT t w).node x
  let c := (extT t w).node (n.child a)
  c.level == n.level + 1 &&
  (Numeric.axes.all fun i => c.n i == n.n i + if a = i then 1 else 0) &&
  Bag.linearFits ((extT t w).traffic x a) c.active (fun p => (t.atom p).scale)

theorem edge_eq {x : Fin K × group t.tab} {a : A} (h : edge t w x a = true) :
    (extT t w).edgeOK x a = true := by
  rw [edge,Bool.and_eq_true] at h
  rw [Table.edgeOK,Bool.and_eq_true]
  have hh := Bag.linearFits_sound h.2
  rw [Subsingleton.elim (fun a b : Fin N => LinearOrder.toDecidableEq a b)
    (instDecidableEqFin N)] at hh
  exact ⟨h.1,hh⟩

def good (x : Fin K × group t.tab) : Bool :=
  let n := (extT t w).node x
  let g := DAG.direct n.n t.u
  let m := Bag.dot n.active (fun p => (t.atom p).payload)
  valid n.n t.u &&
  decide (Bag.total n.active < 2 ^ 30) &&
  decide (Bag.dot n.active (fun p => (t.atom p).scale) < t.u) &&
  Wide.fits m (Wide.join g.1 g.2) &&
  (if n.level + 1 < t.D then
    (Bag.total n.grant + (Wide.part m 0 % (radix-1)) == g.1 % (radix-1)) &&
    Numeric.axes.all (edge t w x)
   else true)

theorem good_eq (hp : Batch.Block t.tab.goodP 0 N)
    (x : Fin K × group t.tab) (h : good t w x = true) : (extT t w).nodeOK x = true := by
  have hc : ∀ p i, i < 6 → clean (Wide.part (t.atom p).payload i) 126 :=
    fun p => Wide.ok_clean (sk := (t.atom p).sk) (rd := (t.atom p).rd)
      (b := (t.atom p).scale) (Batch.done _ hp p)
  simp only [good,DAG.direct_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv,hw⟩,hb⟩,hfit⟩,he⟩ := h
  obtain ⟨hs,hr⟩ := clean_goals hv
  obtain ⟨sa,ra⟩ := Wide.fits_all ((extT t w).node x).active (fun p => (t.atom p).payload)
    hc hw hs hr hfit
  simp only [Table.nodeOK,Table.checkWith,DAG.direct_eq,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hv,hw⟩,hb⟩,sa⟩,fun a _ => ra a⟩,?_⟩
  by_cases hm : ((extT t w).node x).level + 1 < t.D
  · rw [if_pos hm,Bool.and_eq_true,List.all_eq_true,
      Wide.part_dot _ _ hc hw (by decide : 0 < 6)] at he
    rw [if_pos (show ((extT t w).node x).level + 1 < (extT t w).D from hm), Bool.and_eq_true,List.all_eq_true]
    exact ⟨he.1,fun a ha => edge_eq t w (he.2 a ha)⟩
  · rw [if_neg (show ¬ ((extT t w).node x).level + 1 < (extT t w).D from hm)]

def rep (x : Fin K) := good t w (x,1)

theorem done (z : Start5) (k : ℕ) (h : t.tab.rootOK z k = true)
    (hp : Batch.Block t.tab.goodP 0 N) (hx : Batch.Block (rep t w) 0 K) :
    Horizon.Has z k := by
  classical
  have hh : (frame t.tab).check t.tab w z k = true := by
    simp only [Table.rootOK,Bool.and_eq_true] at h
    simp only [Frame.check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨h,Batch.done _ hp⟩,fun i => good_eq t w hp (i,1) (Batch.done _ hx i)⟩
  exact ⟨⟨Fin N ⊕ Fin K × group t.tab,inferInstance,(extT t w).decode.certificate⟩,
    (frame t.tab).sound t.tab w z k (symmetry t.tab) hh⟩

def twice (r : Fin N → Fin N) (p : Fin N) := (r (r p)).val == p.val
theorem involutive {r : Fin N → Fin N} (h : Batch.Block (twice r) 0 N) :
    Function.Involutive r := fun p => Fin.ext (eq_of_beq (Batch.done _ h p))

end CF6753.Sparse.Auto
