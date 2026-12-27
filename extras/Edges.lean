import Sparse.Half
import Sparse.InOrder
import Sparse.Hash

/-!
Edge checks on representatives.  The source uses its native coordinates.
Pull the child's active bag back along the frame of this particular edge.
An untrusted hint selects positional matching or a dictionary checked on
both supports. A child can be reached through different frames.
-/
namespace CF6753.Sparse.Auto.ByEdge
open Packed

variable {N K : Nat} (t : Plan N K) (w : Fin K → A → group t.tab)
variable (ordered : Fin K → A → Bool) (codes : Fin K → A → Nat × Nat)

def edge (x : Fin K) (a : A) : Bool :=
  let n := t.node x
  let c := t.node (n.child a)
  let g := (w x a).val
  let b := t.tab.traffic x a
  let d := Frame.pull g.2 c.active
  let scale := fun p => (t.atom p).scale
  c.level == n.level + 1 &&
  (Numeric.axes.all fun i => c.n (g.1 i) == n.n i + if a = i then 1 else 0) &&
  (if ordered x a then Bag.aligned scale b d
   else Bucket.fits (Bucket.dict (codes x a)) b d scale)

theorem edge_eq {x : Fin K} {a : A} (h : edge t w ordered codes x a = true) :
    (extT t w).edgeOK (x,1) a = true := by
  simp only [edge,Bool.and_eq_true] at h
  simp only [Table.edgeOK,Bool.and_eq_true,Table.traffic,extT,Frame.one_node]
  refine ⟨h.1,?_⟩
  have hh := h.2
  split at hh
  · exact Bag.aligned_sound hh
  · exact Bucket.sound hh

def rep (x : Fin K) : Bool :=
  let n := t.node x
  let g := DAG.direct n.n t.u
  let m := Bag.dot n.active (fun p => (t.atom p).payload)
  valid n.n t.u &&
  decide (Bag.total n.active < 2 ^ 30) &&
  decide (Bag.dot n.active (fun p => (t.atom p).scale) < t.u) &&
  Wide.fits m (Wide.join g.1 g.2) &&
  (if n.level + 1 < t.D then
    (Bag.total n.grant + (Wide.part m 0 % (radix-1)) == g.1 % (radix-1)) &&
    Numeric.axes.all (edge t w ordered codes x)
   else true)

theorem rep_eq (hp : Batch.Block t.tab.goodP 0 N)
    (x : Fin K) (h : rep t w ordered codes x = true) :
    (extT t w).nodeOK (x,1) = true := by
  have hc : ∀ p i, i < 6 → clean (Wide.part (t.atom p).payload i) 126 :=
    fun p => Wide.ok_clean (sk := (t.atom p).sk) (rd := (t.atom p).rd)
      (b := (t.atom p).scale) (Batch.done _ hp p)
  simp only [rep,DAG.direct_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv,hw⟩,hb⟩,hfit⟩,he⟩ := h
  obtain ⟨hs,hr⟩ := clean_goals hv
  obtain ⟨sa,ra⟩ := Wide.fits_all (t.node x).active (fun p => (t.atom p).payload)
    hc hw hs hr hfit
  simp only [Table.nodeOK,Table.checkWith,Table.sk,Table.rd,extT,Frame.one_node,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hv,hw⟩,hb⟩,sa⟩,fun a _ => ra a⟩,?_⟩
  by_cases hm : (t.node x).level + 1 < t.D
  · rw [if_pos hm,Bool.and_eq_true,List.all_eq_true,
      Wide.part_dot _ _ hc hw (by decide : 0 < 6)] at he
    rw [if_pos (show (t.tab.node x).level + 1 < ((frame t.tab).expand t.tab w).D from hm),
      Bool.and_eq_true,List.all_eq_true]
    exact ⟨he.1,fun a ha => edge_eq t w ordered codes (he.2 a ha)⟩
  · rw [if_neg (show ¬ (t.tab.node x).level + 1 < ((frame t.tab).expand t.tab w).D from hm)]

theorem done (z : Start5) (k : ℕ) (h : t.tab.rootOK z k = true)
    (hp : Batch.Block t.tab.goodP 0 N)
    (hx : Batch.Block (rep t w ordered codes) 0 K) : Horizon.Has z k := by
  classical
  have hh : (frame t.tab).check t.tab w z k = true := by
    simp only [Table.rootOK,Bool.and_eq_true] at h
    simp only [Frame.check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨h,Batch.done _ hp⟩,fun i => rep_eq t w ordered codes hp i (Batch.done _ hx i)⟩
  exact ⟨⟨Fin N ⊕ Fin K × group t.tab,inferInstance,(extT t w).decode.certificate⟩,
    (frame t.tab).sound t.tab w z k (symmetry t.tab) hh⟩

end CF6753.Sparse.Auto.ByEdge
/-! The simpler interface selects the same test for all edges at a level.
ByEdge also permits individual overrides where orientations disagree. -/
namespace CF6753.Sparse.Auto.Hybrid
variable {N K : Nat} (t : Plan N K) (w : Fin K → A → group t.tab)
variable (ordered : Nat → Bool) (codes : Fin K → A → Nat × Nat)

def edge := ByEdge.edge t w (fun x _ => ordered (t.node x).level) codes
def rep := ByEdge.rep t w (fun x _ => ordered (t.node x).level) codes

theorem edge_eq {x : Fin K} {a : A} (h : edge t w ordered codes x a = true) :
    (extT t w).edgeOK (x,1) a = true :=
  ByEdge.edge_eq t w (fun x _ => ordered (t.node x).level) codes h

theorem rep_eq (hp : Batch.Block t.tab.goodP 0 N)
    (x : Fin K) (h : rep t w ordered codes x = true) :
    (extT t w).nodeOK (x,1) = true :=
  ByEdge.rep_eq t w (fun x _ => ordered (t.node x).level) codes hp x h

theorem done (z : Start5) (k : ℕ) (h : t.tab.rootOK z k = true)
    (hp : Batch.Block t.tab.goodP 0 N)
    (hx : Batch.Block (rep t w ordered codes) 0 K) : Horizon.Has z k :=
  ByEdge.done t w (fun x _ => ordered (t.node x).level) codes z k h hp hx

end CF6753.Sparse.Auto.Hybrid
/-! A zero dictionary size signals aligned mode. It is never interpreted
as a valid empty dictionary on a nonempty support. -/
namespace CF6753.Sparse.Auto.Coded
variable {N K : Nat} (t : Plan N K) (w : Fin K → A → group t.tab)
variable (codes : Fin K → A → Nat × Nat)

def ordered (x : Fin K) (a : A) : Bool := (codes x a).1 == 0
def edge := ByEdge.edge t w (ordered codes) codes
def rep := ByEdge.rep t w (ordered codes) codes

theorem done (z : Start5) (k : ℕ) (h : t.tab.rootOK z k = true)
    (hp : Batch.Block t.tab.goodP 0 N)
    (hx : Batch.Block (rep t w codes) 0 K) : Horizon.Has z k :=
  ByEdge.done t w (ordered codes) codes z k h hp hx

end CF6753.Sparse.Auto.Coded
