import Sparse.Table
import Sparse.Lift
import Sparse.Goals

/-! No caller-supplied output sums, deficits, full-state rows, or final
probabilities. The local certificate consists of sparse partial rows,
their multiplicities, child indices, and one grant vector per context. -/
namespace CF6753.Sparse.Table
open Packed Finset
variable {P X : Type} [DecidableEq P] (t : Table P X)

def sk (x : X) := Bag.dot (t.node x).active (fun p => (t.source p).sk.word)
def rd (x : X) (a : A) := Bag.dot (t.node x).active (fun p => ((t.source p).rd a).word)
def checkWith (x : X) (g : ℕ × (A → ℕ)) : Bool :=
  let n := t.node x
  valid n.n t.u &&
  decide (Bag.total n.active < 2 ^ 30) &&
  decide (Bag.dot n.active (fun p => (t.source p).b) < t.u) &&
  fitsWord (t.sk x) g.1 &&
  (Numeric.axes.all fun a => fitsWord (t.rd x a) (g.2 a)) &&
  (if n.level + 1 < t.D then
    (Bag.total n.grant + (t.sk x % (radix-1)) == g.1 % (radix-1)) &&
    Numeric.axes.all (t.edgeOK x)
   else true)

def nodeOK (x : X) : Bool := t.checkWith x (goals (t.node x).n t.u)

theorem data {x : X} (h : t.nodeOK x = true) :
    valid (t.node x).n t.u = true ∧ Bag.total (t.node x).active < 2 ^ 30 ∧
    Bag.dot (t.node x).active (fun p => (t.source p).b) < t.u ∧
    fitsWord (t.sk x) (goals (t.node x).n t.u).1 = true ∧
    (∀ a, fitsWord (t.rd x a) ((goals (t.node x).n t.u).2 a) = true) ∧
    (t.decode.more x → Bag.total (t.node x).grant + (t.sk x % (radix-1)) =
      (goals (t.node x).n t.u).1 % (radix-1) ∧ ∀ a, t.edgeOK x a = true) := by
  simp only [nodeOK,checkWith,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hv,hw⟩,hb⟩,hs⟩,hr⟩,he⟩ := h
  refine ⟨hv,hw,hb,hs,fun a => hr a (Numeric.mem_axes _),fun hm => ?_⟩
  change (t.node x).level + 1 < t.D at hm
  rw [if_pos hm,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at he
  exact ⟨he.1,fun a => he.2 a (Numeric.mem_axes _)⟩

variable [Fintype P]
theorem skip_eq {x : X} (hp : ∀ p, (t.source p).ok = true)
    (h : t.nodeOK x = true) (y : Y) :
    t.decode.takeS x y =
      ((atY (goals (t.node x).n t.u).1 y : ℚ) - atY (t.sk x) y) / t.u := by
  obtain ⟨hv,hw,_⟩ := t.data h
  have hu : (t.u : ℚ) ≠ 0 := by exact_mod_cast (valid_facts hv).2.2.1.ne'
  rw [Input.takeS,sub_div,goals_skip hv,mul_div_cancel_left₀ _ hu]
  exact congrArg (_ - ·) (t.reduce_at x (fun p => (t.source p).sk.word)
    (fun p => Partial.clean_sk (hp p)) hw y)

set_option maxHeartbeats 2500000 in
theorem read_eq {x : X} (hp : ∀ p, (t.source p).ok = true)
    (h : t.nodeOK x = true) (a : A) (y : Y) :
    t.decode.takeR x a y =
      ((atY ((goals (t.node x).n t.u).2 a) y : ℚ) - atY (t.rd x a) y) / t.u := by
  obtain ⟨hv,hw,_⟩ := t.data h
  have hu : (t.u : ℚ) ≠ 0 := by exact_mod_cast (valid_facts hv).2.2.1.ne'
  rw [Input.takeR,sub_div,goals_read hv,mul_div_cancel_left₀ _ hu]
  exact congrArg (_ - ·) (t.reduce_at x (fun p => ((t.source p).rd a).word)
    (fun p => Partial.clean_rd (hp p) a) hw y)

theorem node_sound {x : X} (hp : ∀ p, (t.source p).ok = true)
    (h : t.nodeOK x = true) : t.decode.Local x := by
  obtain ⟨hv,_,hb,hs,hr,he⟩ := t.data h
  have hu : 0 < (t.u : ℚ) := by exact_mod_cast (valid_facts hv).2.2.1
  refine ⟨?_,fun y => ?_,fun a y => ?_,fun hm => ?_⟩
  · rw [Input.full,sub_pos]
    have hh := t.reduce_eq x (fun p => (t.source p).b)
    apply lt_of_eq_of_lt hh
    apply (div_lt_iff₀ hu).mpr
    rw [one_mul]
    exact_mod_cast hb
  · rw [t.skip_eq hp h]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast fitsWord_le hs y)) hu.le
  · rw [t.read_eq hp h]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast fitsWord_le (hr a) y)) hu.le
  · obtain ⟨hg,ha⟩ := he hm
    refine ⟨fun p => div_nonneg (Nat.cast_nonneg _) hu.le,
      fun a p => t.flow x a (ha a) p,?_⟩
    have hc : clean (t.sk x) 126 := by
      simp only [fitsWord,Bool.and_eq_true,decide_eq_true_eq] at hs
      exact hs.1.1
    have hh : (∑ p, t.decode.grant x p) = (Bag.total (t.node x).grant : ℚ) / t.u := by
      rw [Bag.total_eq,Nat.cast_sum,Finset.sum_div]
      rfl
    simp_rw [t.skip_eq hp h]
    rw [hh,← Finset.sum_div,sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,
      sum_atY hc,sum_atY (clean_goals hv).1,← hg,Nat.cast_add,add_sub_cancel_right]

variable [Fintype X] [DecidableEq X]

def check (z : Start5) (k : ℕ) : Bool :=
  (t.D == k) && ((t.node t.root).level == 0) &&
    (Numeric.axes.all fun i => (t.node t.root).n i == z i) &&
    (t.node t.root).active.isEmpty &&
    decide (∀ p, (t.source p).ok = true) && decide (∀ x, t.nodeOK x = true)

theorem sound (z : Start5) (k : ℕ) (h : t.check z k = true) :
    t.decode.certificate.check (boxSuffixLaw 5 5 z) k = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨hk,hl⟩,hz⟩,hr⟩,hp⟩,hx⟩ := h
  let id : Orbit.Move 5 (P ⊕ X) X := ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _⟩
  have sym : Orbit.Sym t.decode.graph t.decode.base t.decode.raw id := by
    refine ⟨fun _ => ⟨rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
      fun _ => ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩⟩
  rw [← hk]
  refine t.decode.lift z [id] (univ.toList) (fun p => Partial.source (hp p))
    (fun x => t.node_sound hp (hx x)) ?_ ?_ ⟨id,by simp,fun _ => rfl⟩
    (funext fun i => hz i (Numeric.mem_axes i)) hl (by simp) ?_
  · simp [decode,hr,Bag.coeff]
  · simpa only [List.mem_singleton, forall_eq] using sym
  · intro x _ hm
    have e := ((t.data (hx x)).2.2.2.2.2 hm).2
    simp only [edgeOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at e
    exact ⟨fun a i => (e a).1.2 i (Numeric.mem_axes i),
      fun a => ⟨(e a).1.1,id,by simp,by simp⟩⟩

end CF6753.Sparse.Table
