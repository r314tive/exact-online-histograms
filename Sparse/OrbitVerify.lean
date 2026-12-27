import Sparse.OrbitRows
import Sparse.Horizon
import Sparse.FastDAG

/-! Complete framed Boolean checker. The frame itself carries proofs that
the two permutation actions respect multiplication. All row symmetries
are then established via checked words of generators. -/
namespace CF6753.Sparse.Frame
open Shuffle Packed

variable {G P R : Type} [Group G] [DecidableEq G] [DecidableEq P]
  [Fintype G] [Fintype P]
  (f : Frame G P) (t : Table P R) (γ : R → A → G)
  (gens : List (G × Plan)) (word : G → List G)

/-- Factorization witnesses may be generated externally. Only group elements
with a checked mask and checked partial rows may occur in them. -/
def actionCheck : Bool :=
  (gens.all fun b => valid b.2 (f.letter b.1) &&
    decide (∀ p, f.rowCheck t b.1 b.2 p = true)) &&
  decide (∀ g, (∀ a ∈ word g, a ∈ gens.map Prod.fst) ∧ (word g).prod = g)

theorem action_sound (h : f.actionCheck t gens word = true) : f.RowSym t := by
  simp only [actionCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine f.generated t (gens.map Prod.fst) (fun g => ⟨word g,h.2 g⟩) ?_
  intro g hg
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
  exact f.rowCheck_sound t (h.1 b hb).1 (h.1 b hb).2

variable [Fintype R]

/-- Reuse the factored polynomial evaluation on representatives only.
Per-transfer capacities at a child still refer to that child's actual
orientation. -/
def directCheck (z : Start5) (k : ℕ) : Bool :=
  (t.D == k) && ((t.node t.root).level == 0) &&
    (Numeric.axes.all fun i => (t.node t.root).n i == z i) &&
    (t.node t.root).active.isEmpty &&
    decide (∀ p, (t.source p).ok = true) &&
    decide (∀ r : R, (f.expand t γ).checkWith (r,1)
      (DAG.direct ((f.expand t γ).node (r,1)).n t.u) = true)

omit [Fintype G] [DecidableEq G] in
theorem direct_eq (z : Start5) (k : ℕ) :
    f.directCheck t γ z k = f.check t γ z k := by
  simp only [directCheck,check,Table.nodeOK,DAG.direct_eq]
  rfl

def verify (z : Start5) (k : ℕ) : Bool :=
  f.actionCheck t gens word && f.directCheck t γ z k

variable [DecidableEq R]

theorem verify_sound (z : Start5) (k : ℕ) (h : f.verify t γ gens word z k = true) :
    (f.expand t γ).decode.certificate.check (boxSuffixLaw 5 5 z) k = true := by
  rw [verify,Bool.and_eq_true,direct_eq] at h
  exact f.sound t γ z k (f.action_sound t gens word h.1) h.2

theorem has (z : Start5) (k : ℕ) (h : f.verify t γ gens word z k = true) :
    Horizon.Has z k :=
  ⟨⟨P ⊕ (R × G),inferInstance,(f.expand t γ).decode.certificate⟩,
    f.verify_sound t γ gens word z k h⟩

end CF6753.Sparse.Frame
