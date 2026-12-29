import Sparse.OrbitFrame
import Sparse.Verify

/-! Framed sparse certificate verification. Only representatives have to
be tested for the expensive histogram arithmetic and target inequalities.
The symmetry condition concerns partial rows in actual coordinates. -/
namespace CF6753.Sparse.Frame
open Finset
variable {G P R : Type} [Group G] [DecidableEq P]
  (f : Frame G P) (t : Table P R) (γ : R → A → G)

def single (g : G) : Prop :=
  ∀ p, Orbit.RowSym t.decode.scale t.decode.part (f.move (R := R) g) p

theorem single_one : f.single t 1 := by
  have he : f.letter 1 = Equiv.refl A := Equiv.ext f.letter_one
  have hb : relabelBox 5 (f.letter 1) = Equiv.refl Y := by
    rw [he]
    ext y i
    rfl
  intro p
  simp [Orbit.RowSym,move,hb,f.priv_one,f.letter_one]

theorem single_mul {g h : G} (hg : f.single t g) (hh : f.single t h) :
    f.single t (g*h) := by
  have hb (y : Y) : relabelBox 5 (f.letter (g*h)) y =
      relabelBox 5 (f.letter g) (relabelBox 5 (f.letter h) y) := by
    have he : f.letter (g*h) = (f.letter h).trans (f.letter g) :=
      Equiv.ext (fun a => f.letter_mul _ _ a)
    rw [he]
    rfl
  intro p
  have ha := hg (f.priv h p)
  have hc := hh p
  simp only [Orbit.RowSym,move,priv_mul,letter_mul,hb] at ha hc ⊢
  obtain ⟨hb₁,hs₁,hr₁,gs₁,gr₁⟩ := ha
  obtain ⟨hb₂,hs₂,hr₂,gs₂,gr₂⟩ := hc
  exact ⟨hb₁.trans hb₂,fun y => (hs₁ _).trans (hs₂ y),
    fun a y => (hr₁ _ _).trans (hr₂ a y),
    fun q => (gs₁ _).trans (gs₂ q), fun a q => (gr₁ _ _).trans (gr₂ a q)⟩

/-- A word factorization for every group element suffices. For arbitrary
generators one may include inverse elements in the generating list. -/
theorem generated (gens : List G) (factors : ∀ g : G,
    ∃ w : List G, (∀ v ∈ w, v ∈ gens) ∧ w.prod = g)
    (test : ∀ g ∈ gens, f.single t g) : f.RowSym t := by
  intro g
  obtain ⟨w,hw,rfl⟩ := factors g
  change f.single t w.prod
  induction w with
  | nil => exact f.single_one t
  | cons h w ih =>
    rw [List.prod_cons]
    exact f.single_mul t (test h (hw h (by simp))) (ih fun v hv => hw v (List.mem_cons_of_mem _ hv))

variable [Fintype P] [Fintype R]

def check (z : Start5) (k : ℕ) : Bool :=
  (t.D == k) && ((t.node t.root).level == 0) &&
    (Numeric.axes.all fun i => (t.node t.root).n i == z i) &&
    (t.node t.root).active.isEmpty &&
    decide (∀ p, (t.source p).ok = true) &&
    decide (∀ r : R, (f.expand t γ).nodeOK (r,1) = true)

theorem sound [Fintype G] [DecidableEq R] [DecidableEq G] (z : Start5) (k : ℕ)
    (hs : f.RowSym t) (h : f.check t γ z k = true) :
    (f.expand t γ).decode.certificate.check (boxSuffixLaw 5 5 z) k = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨hk,hl⟩,hz⟩,hr⟩,hp⟩,hx⟩ := h
  rw [← hk]
  refine f.lift t γ z hs (fun p => Partial.source (hp p))
    (fun r => (f.expand t γ).node_sound hp (hx r)) hr
      (funext fun i => hz i (Numeric.mem_axes _)) hl ?_
  intro r hm
  have e := (((f.expand t γ).data (hx r)).2.2.2.2.2 hm).2
  simp only [Table.edgeOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at e
  exact ⟨fun a i => (e a).1.2 i (Numeric.mem_axes i),fun a => (e a).1.1⟩

end CF6753.Sparse.Frame
