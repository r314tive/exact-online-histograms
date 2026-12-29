import Sparse.Lift

/-!
Only the partial-state data have to be checked for symmetry. The
subtracted masses of the fully informed state, including all its deficit
transfers, transform automatically. The action is diagonal on the two
summands of private state.
-/
namespace CF6753.Sparse.Input
open Finset

variable {P X : Type}

def extend (u : Orbit.Move 5 P X) : Orbit.Move 5 (P ⊕ X) X where
  letter := u.letter
  state := Equiv.sumCongr u.state u.node
  node := u.node

def Equivariant (d : Input P X) (u : Orbit.Move 5 P X) : Prop :=
  (∀ p, Orbit.RowSym d.scale d.part u p) ∧
  ∀ x, d.level (u.node x) = d.level x ∧
    (∀ i, d.counts (u.node x) (u.letter i) = d.counts x i) ∧
    (∀ p, d.copies (u.node x) (u.state p) = d.copies x p) ∧
    (∀ p, d.grant (u.node x) (u.state p) = d.grant x p) ∧
    ∀ a, u.node (d.next x a) = d.next (u.node x) (u.letter a)

variable {d : Input P X} {u : Orbit.Move 5 P X}

namespace Equivariant
variable (h : d.Equivariant u)
include h

theorem want_eq (x : X) (a : A) (y : Y) :
    d.want (u.node x) (u.letter a) (relabelBox 5 u.letter y) = d.want x a y :=
  Orbit.suffix_equiv u.letter (h.2 x).2.1 a y

theorem skip_eq (x : X) (y : Y) :
    d.skip (u.node x) (relabelBox 5 u.letter y) = d.skip x y :=
  Orbit.common_equivariant u.letter (h.2 x).2.1 y

theorem more_iff (x : X) : d.more (u.node x) ↔ d.more x := by
  simp only [more, (h.2 x).1]

variable [Fintype P]

theorem reduce_eq (x : X) (f g : P → ℚ) (hf : ∀ p, g (u.state p) = f p) :
    d.reduce (u.node x) g = d.reduce x f := by
  unfold reduce
  rw [← Equiv.sum_comp u.state]
  exact sum_congr rfl fun p _ => by rw [(h.2 x).2.2.1 p, hf p]

theorem full_eq (x : X) : d.full (u.node x) = d.full x := by
  unfold full
  rw [h.reduce_eq x d.scale d.scale (fun p => (h.1 p).1)]

theorem takeS_eq (x : X) (y : Y) :
    d.takeS (u.node x) (relabelBox 5 u.letter y) = d.takeS x y := by
  rw [takeS,takeS,h.skip_eq]
  congr 1
  apply h.reduce_eq x
  exact fun p => (h.1 p).2.1 y

theorem takeR_eq (x : X) (a : A) (y : Y) :
    d.takeR (u.node x) (u.letter a) (relabelBox 5 u.letter y) = d.takeR x a y := by
  rw [takeR,takeR,h.want_eq,h.skip_eq]
  congr 1
  apply h.reduce_eq x
  exact fun p => (h.1 p).2.2.1 a y

theorem used_eq (x : X) (a : A) (p : P) :
    d.used (u.node x) (u.letter a) (u.state p) = d.used x a p := by
  apply h.reduce_eq x
  intro q
  exact congrArg₂ (· + ·) ((h.1 q).2.2.2.1 p) ((h.1 q).2.2.2.2 a p)

theorem fill_eq (x : X) (a : A) (p : P) :
    d.fill (u.node x) (u.letter a) (u.state p) = d.fill x a p := by
  rw [fill,fill,← (h.2 x).2.2.2.2 a,(h.2 _).2.2.1 p,(h.1 p).1,h.used_eq,
    (h.2 x).2.2.2.1 p]

theorem total_skip_eq (x : X) :
    (∑ y, d.takeS (u.node x) y) = ∑ y, d.takeS x y := by
  rw [← Equiv.sum_comp (relabelBox 5 u.letter)]
  exact sum_congr rfl fun y _ => h.takeS_eq x y

theorem total_read_eq (x : X) (a : A) :
    (∑ y, d.takeR (u.node x) (u.letter a) y) = ∑ y, d.takeR x a y := by
  rw [← Equiv.sum_comp (relabelBox 5 u.letter)]
  exact sum_congr rfl fun y _ => h.takeR_eq x a y

theorem pull_local (x : X) (hx : d.Local (u.node x)) : d.Local x := by
  obtain ⟨hb,hs,hr,hf⟩ := hx
  refine ⟨by rwa [← h.full_eq],fun y => by rw [← h.takeS_eq]; exact hs _,
    fun a y => by rw [← h.takeR_eq]; exact hr _ _,fun hmore => ?_⟩
  obtain ⟨hg,he,ht⟩ := hf ((h.more_iff x).mpr hmore)
  refine ⟨fun p => by rw [← (h.2 x).2.2.2.1 p]; exact hg _,
    fun a p => by rw [← h.fill_eq]; exact he _ _,?_⟩
  have ha : (∑ p, d.grant (u.node x) p) = ∑ p, d.grant x p := by
    rw [← Equiv.sum_comp u.state]
    exact sum_congr rfl fun p _ => (h.2 x).2.2.2.1 p
  rw [← ha, ht, h.total_skip_eq]

variable [Fintype X] [DecidableEq X] [DecidableEq P]

omit [Fintype P] [Fintype X] [DecidableEq P] in
theorem node_sym (x : X) : Orbit.NodeSym d.graph (extend u) x := by
  obtain ⟨hl,hn,hc,_,he⟩ := h.2 x
  refine ⟨hl,hn,?_,he⟩
  rintro (p|v)
  · exact hc p
  · simp [graph,mass,extend]

omit [Fintype X] in
theorem light_sym (p : P) : Orbit.RowSym d.base d.raw (extend u) (.inl p) := by
  obtain ⟨hs,hsk,hrd,hgs,hgr⟩ := h.1 p
  refine ⟨hs,hsk,hrd,?_,?_⟩
  · rintro (q|x)
    · exact hgs q
    · rfl
  · rintro a (q|x)
    · exact hgr a q
    · rfl

omit [Fintype X] in
theorem heavy_sym (x : X) : Orbit.RowSym d.base d.raw (extend u) (.inr x) := by
  refine ⟨h.full_eq x,h.takeS_eq x,h.takeR_eq x,?_,?_⟩
  · rintro (p|v)
    · by_cases hm : d.more x <;> simp [raw,heavy,extend,h.more_iff,hm,(h.2 x).2.2.2.1]
    · by_cases hm : d.more x <;> simp [raw,heavy,extend,h.more_iff,hm,h.total_skip_eq]
  · rintro a (p|v)
    · by_cases hm : d.more x <;> simp [raw,heavy,extend,h.more_iff,hm,h.fill_eq]
    · by_cases hm : d.more x <;> simp [raw,heavy,extend,h.more_iff,hm,h.total_read_eq,← (h.2 x).2.2.2.2,h.full_eq]

omit [Fintype X] in
theorem sym : Orbit.Sym d.graph d.base d.raw (extend u) := by
  refine ⟨h.node_sym,?_⟩
  rintro (p|x)
  · exact h.light_sym p
  · exact h.heavy_sym x

end Equivariant

variable [Fintype P] [Fintype X] [DecidableEq X] [DecidableEq P]
variable (d : Input P X)

instance (u : Orbit.Move 5 P X) : Decidable (d.Equivariant u) := by
  unfold Equivariant Orbit.RowSym
  infer_instance

/-- Only one local arithmetic proof per true-state orbit is needed.
All private states, including unreachable ones, must still be legal. -/
theorem orbit_lift (z : Start5) (ms : List (Orbit.Move 5 P X)) (rs : List X)
    (hp : ∀ p, d.Source p) (hx : ∀ x ∈ rs, d.Local x)
    (hr : ∀ p, d.copies d.root p = 0)
    (sym : ∀ u ∈ ms, d.Equivariant u)
    (id : ∃ u ∈ ms, (∀ p, u.state p = p) ∧ (∀ x, u.node x = x))
    (cover : ∀ x, ∃ u ∈ ms, u.node x ∈ rs)
    (hz : d.counts d.root = z) (hl : d.level d.root = 0) (hm : d.root ∈ rs)
    (step : ∀ x ∈ rs, d.more x →
      Orbit.Counts d.graph x ∧ ∀ a, d.level (d.next x a) = d.level x + 1 ∧
        ∃ u ∈ ms, u.node (d.next x a) ∈ rs) :
    d.certificate.check (boxSuffixLaw 5 5 z) d.depth = true := by
  have hall (x : X) : d.Local x := by
    obtain ⟨v,hv,hy⟩ := cover x
    exact (sym v hv).pull_local x (hx _ hy)
  refine d.lift z (ms.map extend) rs hp hall hr ?_ ?_ hz hl hm ?_
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact (sym u hu).sym
  · obtain ⟨v,hv,hp',hx'⟩ := id
    refine ⟨extend v,List.mem_map_of_mem hv,?_⟩
    rintro (p|x) <;> simp [extend,hp',hx']
  · intro x hx' hm'
    refine ⟨(step x hx' hm').1,fun a => ?_⟩
    obtain ⟨hlv,v,hv,hy⟩ := (step x hx' hm').2 a
    exact ⟨hlv,extend v,List.mem_map_of_mem hv,hy⟩

end CF6753.Sparse.Input
