import Sparse.Quick
namespace CF6753.Sparse.Bag
variable {N : Nat}
def aligned (v : Fin N → ℕ) : Bag (Fin N) → Bag (Fin N) → Bool
  | [],_ => true
  | _::_,[] => false
  | (x,w)::xs,(y,m)::ys =>
    (x.val == y.val) && decide (w ≤ m * v y) && aligned v xs ys

theorem aligned_le {v : Fin N → ℕ} (b c : Bag (Fin N))
    (h : aligned v b c = true) (i : Fin N) : coeff b i ≤ coeff c i * v i := by
  induction b generalizing c with
  | nil => simp [coeff]
  | cons x xs ih =>
    cases c with
    | nil => simp [aligned] at h
    | cons y ys =>
      obtain ⟨x,w⟩ := x
      obtain ⟨y,m⟩ := y
      simp only [aligned,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      have := Fin.ext h.1.1
      subst y
      rw [coeff_cons,coeff_cons,Nat.add_mul]
      exact Nat.add_le_add (by have hw := h.1.2; by_cases hi : x = i <;> simp [hi] at hw ⊢; exact hw)
        (ih ys h.2)

theorem aligned_sound {v : Fin N → ℕ} {b c : Bag (Fin N)}
    (h : aligned v b c = true) : fits b c v = true :=
  List.all_eq_true.mpr fun x _ => decide_eq_true (aligned_le b c h x.1)

end CF6753.Sparse.Bag

namespace CF6753.Sparse.InOrder
open Packed

variable {N K : Nat} (t : Plan N K)
def edge (x : Fin K) (a : A) : Bool :=
  let n := t.node x
  let c := t.node (n.child a)
  c.level == n.level + 1 &&
  (Numeric.axes.all fun i => c.n i == n.n i + if a = i then 1 else 0) &&
  Bag.aligned (fun p => (t.atom p).scale) (t.tab.traffic x a) c.active

theorem edge_eq {x : Fin K} {a : A} (h : edge t x a = true) :
    t.tab.edgeOK x a = true := by
  rw [edge,Bool.and_eq_true] at h
  rw [Table.edgeOK,Bool.and_eq_true]
  have hh := Bag.aligned_sound h.2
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
    Numeric.axes.all (edge t x)
   else true)

theorem good_eq (hp : Batch.Block t.tab.goodP 0 N)
    (x : Fin K) (h : good t x = true) : t.tab.goodX x = true := by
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
    exact ⟨he.1,fun a ha => edge_eq t (he.2 a ha)⟩
  · rw [if_neg (show ¬ (t.tab.node x).level + 1 < t.tab.D from hm)]

theorem done (z : Start5) (k : ℕ) (h : t.tab.rootOK z k = true)
    (hp : Batch.Block t.tab.goodP 0 N) (hx : Batch.Block (good t) 0 K) :
    Horizon.Has z k :=
  Table.done t.tab z k h hp fun i a b => good_eq t hp i (hx i a b)

end CF6753.Sparse.InOrder
