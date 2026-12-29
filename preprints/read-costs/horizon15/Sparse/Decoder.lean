import CF6753.Minimax

/-!
The fully informed source is derived, never supplied. Partial states do
not depend on the unknown context. Partial rows can have integer scale,
in which case 'copies' includes the common denominator. At a terminal
node the missing continuation is routed back to the same full source.
-/
namespace CF6753.Sparse
open Finset
abbrev A := Fin 5
abbrev Y := Box 5 5

structure Input (P X : Type) where
  root : X
  level : X → ℕ
  counts : X → Start5
  next : X → A → X
  scale : P → ℚ
  part : P → Row A Y P
  copies : X → P → ℚ
  grant : X → P → ℚ
  depth : ℕ

variable {P X : Type} [Fintype P] [Fintype X] [DecidableEq X]
namespace Input
variable (d : Input P X)

def reduce (x : X) (f : P → ℚ) : ℚ := ∑ p, d.copies x p * f p
def full (x : X) := 1 - d.reduce x d.scale
def skip (x : X) (y : Y) := common (boxSuffixLaw 5 5 (d.counts x)) [] y
def want (x : X) (a : A) (y : Y) := boxSuffixLaw 5 5 (d.counts x) [a] y
def takeS (x : X) (y : Y) := d.skip x y - d.reduce x (fun p => (d.part p).stopSkip y)
def takeR (x : X) (a : A) (y : Y) :=
  d.want x a y - d.skip x y - d.reduce x (fun p => (d.part p).stopRead a y)
def used (x : X) (a : A) (p : P) :=
  d.reduce x (fun q => (d.part q).goSkip p + (d.part q).goRead a p)
def fill (x : X) (a : A) (p : P) :=
  d.copies (d.next x a) p * d.scale p - (d.used x a p + d.grant x p)
def more (x : X) := d.level x + 1 < d.depth
instance (x : X) : Decidable (d.more x) := by unfold more; infer_instance

def light (p : P) : Row A Y (P ⊕ X) where
  stopSkip := (d.part p).stopSkip
  stopRead := (d.part p).stopRead
  goSkip := Sum.elim (d.part p).goSkip (fun _ => 0)
  goRead a := Sum.elim ((d.part p).goRead a) (fun _ => 0)

variable [DecidableEq P]
def heavy (x : X) : Row A Y (P ⊕ X) where
  stopSkip := d.takeS x
  stopRead := d.takeR x
  goSkip := if d.more x then Sum.elim (d.grant x) (fun _ => 0)
            else fun t => if t = Sum.inr x then ∑ y, d.takeS x y else 0
  goRead a := if d.more x then Sum.elim (d.fill x a)
                (fun u => if d.next x a = u then d.full u else 0)
              else fun t => if t = Sum.inr x then ∑ y, d.takeR x a y else 0

def raw := Sum.elim d.light d.heavy
def base : P ⊕ X → ℚ := Sum.elim d.scale d.full
def mass (x : X) : P ⊕ X → ℚ :=
  Sum.elim (d.copies x) (fun u => if x = u then 1 else 0)

def Source (p : P) : Prop := 0 < d.scale p ∧ (d.part p).balanced (d.scale p)
def Local (x : X) : Prop :=
  0 < d.full x ∧ (∀ y, 0 ≤ d.takeS x y) ∧ (∀ a y, 0 ≤ d.takeR x a y) ∧
  (d.more x → (∀ p, 0 ≤ d.grant x p) ∧ (∀ a p, 0 ≤ d.fill x a p) ∧
    (∑ p, d.grant x p) = ∑ y, d.takeS x y)

omit [Fintype X] [DecidableEq X] [DecidableEq P] in
theorem reduce_sum {T : Type} [Fintype T] (x : X) (f : P → T → ℚ) :
    (∑ t, d.reduce x (fun p => f p t)) = d.reduce x (fun p => ∑ t, f p t) := by
  simp only [reduce, mul_sum]
  exact sum_comm

omit [Fintype X] [DecidableEq X] [DecidableEq P] in
theorem costs (h : ∀ p, d.Source p) (x : X) (a : A) :
    (∑ y, d.takeS x y) + (∑ y, d.takeR x a y) = d.full x := by
  unfold takeS takeR full
  have hw : (∑ y, d.want x a y) = 1 := (boxSuffixLaw_dist 5 5 (d.counts x) [a]).2
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib, hw,
    d.reduce_sum x (fun p => (d.part p).stopSkip),
    d.reduce_sum x (fun p => (d.part p).stopRead a)]
  have he : d.reduce x (fun p => ∑ y, (d.part p).stopSkip y) +
      d.reduce x (fun p => ∑ y, (d.part p).stopRead a y) = d.reduce x d.scale := by
    unfold reduce
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [← mul_add,(h p).2.2.2.2.2.2.2 a]
  linarith

omit [Fintype X] [DecidableEq X] [DecidableEq P] in
theorem assigned (h : ∀ p, d.Source p) (x : X) (a : A) :
    (∑ t, d.used x a t) = d.reduce x d.scale := by
  unfold used
  rw [d.reduce_sum x (fun p t => (d.part p).goSkip t + (d.part p).goRead a t)]
  congr 1
  funext p
  obtain ⟨_,_,_,_,hs,hr,hb⟩ := (h p).2
  rw [sum_add_distrib, ← hs, ← hr a, hb]

omit [DecidableEq X] [DecidableEq P] in
theorem light_ok (p : P) (h : d.Source p) : (d.light p).balanced (d.scale p) := by
  obtain ⟨_,hs,hr,gs,gr,se,re,hb⟩ := h
  refine ⟨hs,hr,?_,?_,?_,?_,hb⟩
  · rintro (t|t)
    · exact gs t
    · exact le_rfl
  · rintro a (t|t)
    · exact gr a t
    · exact le_rfl
  · simpa [light, Fintype.sum_sum_type] using se
  · intro a
    simpa [light, Fintype.sum_sum_type] using re a

theorem heavy_ok (h : ∀ p, d.Source p) (hx : ∀ x, d.Local x) (x : X) :
    (d.heavy x).balanced (d.full x) := by
  obtain ⟨_,hs,hr,he⟩ := hx x
  refine ⟨hs,hr,?_,?_,?_,?_,d.costs h x⟩
  · intro t
    by_cases hm : d.more x
    · cases t with
      | inl p => simpa [heavy,hm] using (he hm).1 p
      | inr u => simp [heavy,hm]
    · simp only [heavy, if_neg hm]
      split
      · exact sum_nonneg fun y _ => hs y
      · exact le_rfl
  · intro a t
    by_cases hm : d.more x
    · cases t with
      | inl p => simpa [heavy,hm] using (he hm).2.1 a p
      | inr u =>
        simp only [heavy, if_pos hm, Sum.elim_inr]
        split
        · exact (hx u).1.le
        · exact le_rfl
    · simp only [heavy,if_neg hm]
      split
      · exact sum_nonneg fun y _ => hr a y
      · exact le_rfl
  · by_cases hm : d.more x
    · simpa [heavy,hm,Fintype.sum_sum_type] using (he hm).2.2.symm
    · simp [heavy,hm]
  · intro a
    by_cases hm : d.more x
    · simp only [heavy, if_pos hm, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        sum_ite_eq, mem_univ, if_true]
      unfold fill
      rw [sum_sub_distrib,sum_add_distrib,d.assigned h,(he hm).2.2]
      have hc := d.costs h x a
      unfold full reduce at hc ⊢
      linarith
    · simp [heavy,hm]

end Input
end CF6753.Sparse
