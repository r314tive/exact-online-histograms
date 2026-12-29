import Sparse.Orbit
import Sparse.Decoder

namespace CF6753.Sparse.Input
open Finset

variable {P X : Type} [Fintype P] [Fintype X] [DecidableEq X] [DecidableEq P]
variable (d : Input P X)

def graph : Orbit.Graph 5 (P ⊕ X) X :=
  ⟨d.root,d.next,d.mass,d.counts,d.level⟩

def certificate := d.graph.cert d.base d.raw

omit [DecidableEq P] in
theorem integrate (x : X) (f : P ⊕ X → ℚ) :
    (∑ s, d.graph.mult x s * f s) = d.reduce x (fun p => f (.inl p)) + f (.inr x) := by
  simp [graph,mass,reduce,Fintype.sum_sum_type,ite_mul]

theorem answers (x : X) : Orbit.Answers d.graph d.raw x := by
  intro y
  have hs : Orbit.skip d.graph d.raw x y = d.skip x y := by
    unfold Orbit.skip
    rw [d.integrate x (fun s => (d.raw s).stopSkip y)]
    change d.reduce x (fun p => (d.part p).stopSkip y) + d.takeS x y = _
    rw [takeS,add_sub_cancel]
  refine ⟨hs, fun a => ?_⟩
  rw [hs,Orbit.read,d.integrate x (fun s => (d.raw s).stopRead a y)]
  change d.skip x y + (d.reduce x (fun p => (d.part p).stopRead a y) + d.takeR x a y) =
    d.want x a y
  unfold takeR
  ring

theorem flows (x : X) (h : d.more x) : Orbit.Flows d.graph d.base d.raw x := by
  intro a t
  rw [d.integrate x (fun s => (d.raw s).goSkip t + (d.raw s).goRead a t)]
  cases t with
  | inl p =>
    simp only [raw,Sum.elim_inl,Sum.elim_inr,light,heavy,if_pos h,graph,mass,base]
    change d.used x a p + (d.grant x p + d.fill x a p) =
      d.copies (d.next x a) p * d.scale p
    unfold fill
    ring
  | inr u =>
    simp [raw,light,heavy,h,graph,mass,base,reduce,ite_mul]

omit [DecidableEq P] in
theorem initial (hr : ∀ p, d.copies d.root p = 0) :
    Dist (fun s => d.graph.mult d.graph.root s * d.base s) := by
  have hf : d.full d.root = 1 := by simp [full,reduce,hr]
  constructor
  · rintro (p|x)
    · simp [graph,mass,base,hr]
    · simp [graph,mass,base,ite_mul]
      split
      · subst x
        rw [hf]
        decide
      · exact le_rfl
  · rw [show d.graph.root = d.root from rfl, d.integrate _ d.base]
    simp [base,reduce,hr,hf]

theorem rows (hp : ∀ p, d.Source p) (hx : ∀ x, d.Local x) (s : P ⊕ X) :
    Orbit.RowOK d.base d.raw s := by
  cases s with
  | inl p => exact ⟨(hp p).1,d.light_ok p (hp p)⟩
  | inr x => exact ⟨(hx x).1,d.heavy_ok hp hx x⟩

/-- Child closure and transport use only proof contexts. The actual row
for a partial state p contains no reference to x. -/
theorem lift (z : Start5) (ms : List (Orbit.Move 5 (P ⊕ X) X)) (rs : List X)
    (hp : ∀ p, d.Source p) (hx : ∀ x, d.Local x)
    (hr : ∀ p, d.copies d.root p = 0)
    (sym : ∀ u ∈ ms, Orbit.Sym d.graph d.base d.raw u)
    (id : ∃ u ∈ ms, ∀ s, u.state s = s)
    (hz : d.counts d.root = z) (hl : d.level d.root = 0) (hm : d.root ∈ rs)
    (step : ∀ x ∈ rs, d.more x →
      Orbit.Counts d.graph x ∧ ∀ a, d.level (d.next x a) = d.level x + 1 ∧
        ∃ u ∈ ms, u.node (d.next x a) ∈ rs) :
    d.certificate.check (boxSuffixLaw 5 5 z) d.depth = true := by
  let states := (univ : Finset (P ⊕ X)).toList
  apply Orbit.Reduced.accept (moves := ms) (states := states) (reps := rs)
  obtain ⟨u,hu,_⟩ := id
  refine ⟨d.initial hr,sym,fun s _ => d.rows hp hx s,fun s => ⟨u,hu,by simp [states]⟩,
    hz,hl,hm,fun x hi => ?_⟩
  exact ⟨⟨d.answers x,fun h => ⟨d.flows x h,(step x hi h).1⟩⟩,fun h => (step x hi h).2⟩

end CF6753.Sparse.Input
