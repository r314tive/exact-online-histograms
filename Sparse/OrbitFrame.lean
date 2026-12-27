import Sparse.OrbitInput
import Sparse.Table

/-!
The fully informed private state retains its representative and a frame
mapping actual letters to the representative coordinates. Thus an edge
needs just a child representative and a change of frame. No canonical
choice, proof of minimality or stabilizer freeness is required. Partial
states live in the original coordinates and never observe the frame.
-/
namespace CF6753.Sparse
open Finset

structure Frame (G P : Type) [Group G] where
  letter : G → Equiv.Perm A
  priv : G → Equiv.Perm P
  letter_one : ∀ a, letter 1 a = a
  priv_one : ∀ p, priv 1 p = p
  letter_mul : ∀ g h a, letter (g*h) a = letter g (letter h a)
  priv_mul : ∀ g h p, priv (g*h) p = priv g (priv h p)

namespace Frame
variable {G P R : Type} [Group G]

/-- Pull a bag in representative coordinates back to actual labels. -/
def pull (ρ : Equiv.Perm P) (b : Bag P) : Bag P :=
  b.map fun x => (ρ.symm x.1,x.2)

theorem coeff_pull [DecidableEq P] (ρ : Equiv.Perm P) (b : Bag P) (p : P) :
    Bag.coeff (pull ρ b) p = Bag.coeff b (ρ p) := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    obtain ⟨q,n⟩ := x
    simp only [pull,List.map_cons,Bag.coeff_cons,Equiv.symm_apply_eq] at ih ⊢
    rw [ih]

variable (f : Frame G P) (t : Table P R) (γ : R → A → G)

def move (v : G) : Orbit.Move 5 P (R × G) where
  letter := f.letter v
  state := f.priv v
  node := Equiv.prodCongr (Equiv.refl R) (Equiv.mulRight v⁻¹)

theorem move_node (v : G) (x : R × G) :
    (f.move v).node x = (x.1,x.2 * v⁻¹) := rfl

theorem undo_letter (g v : G) (a : A) :
    f.letter (g * v⁻¹) (f.letter v a) = f.letter g a := by
  rw [← f.letter_mul,inv_mul_cancel_right]

theorem undo_priv (g v : G) (p : P) :
    f.priv (g * v⁻¹) (f.priv v p) = f.priv g p := by
  rw [← f.priv_mul,inv_mul_cancel_right]

def expand : Table P (R × G) where
  u := t.u
  D := t.D
  root := (t.root,1)
  source := t.source
  node x :=
    let n := t.node x.1
    let g := x.2
    { n := fun i => n.n (f.letter g i)
      level := n.level
      child := fun a => (n.child (f.letter g a),γ x.1 (f.letter g a) * g)
      active := pull (f.priv g) n.active
      grant := pull (f.priv g) n.grant }

theorem next_node (x : R × G) (a : A) :
    ((f.expand t γ).node x).child a =
      ((t.node x.1).child (f.letter x.2 a),γ x.1 (f.letter x.2 a) * x.2) := rfl

theorem next_commute (x : R × G) (v : G) (a : A) :
    (f.move v).node (((f.expand t γ).node x).child a) =
      ((f.expand t γ).node ((f.move v).node x)).child (f.letter v a) := by
  simp only [next_node,move_node,undo_letter,mul_assoc]

theorem one_node (r : R) :
    (f.expand t γ).node (r,1) =
      { n := (t.node r).n
        level := (t.node r).level
        child := fun a => ((t.node r).child a,γ r a)
        active := (t.node r).active
        grant := (t.node r).grant } := by
  have he : f.priv 1 = Equiv.refl P := by ext p; exact f.priv_one p
  have hk (b : Bag P) : pull (f.priv 1) b = b := by
    rw [he,pull]
    exact List.map_id b
  simp only [expand,f.letter_one,hk,mul_one]

variable [DecidableEq P]

def RowSym : Prop :=
  ∀ v : G, ∀ p, Orbit.RowSym t.decode.scale t.decode.part (f.move (R := R) v) p

theorem equivariant (h : f.RowSym t) (v : G) :
    (f.expand t γ).decode.Equivariant (f.move v) := by
  refine ⟨h v,fun x => ⟨rfl,?_,?_,?_,f.next_commute t γ x v⟩⟩
  · intro i
    exact congrArg (t.node x.1).n (f.undo_letter x.2 v i)
  · intro p
    rw [move_node]
    simp only [Table.decode,expand,coeff_pull,move,f.undo_priv]
  · intro p
    rw [move_node]
    simp only [Table.decode,expand,coeff_pull,move,f.undo_priv]

section Lifting
variable [Fintype G] [Fintype R] [Fintype P] [DecidableEq G] [DecidableEq R]

/-- Every context has a representative in the identity frame. Both
components must change together for this fact to lift local checks. -/
theorem lift (z : Start5) (hs : f.RowSym t) (hp : ∀ p, t.decode.Source p)
    (hx : ∀ r, (f.expand t γ).decode.Local (r,1))
    (hr : (t.node t.root).active = [])
    (hz : (t.node t.root).n = z) (hl : (t.node t.root).level = 0)
    (step : ∀ r, (f.expand t γ).decode.more (r,1) →
      Orbit.Counts (f.expand t γ).decode.graph (r,1) ∧
        ∀ a, (f.expand t γ).decode.level ((f.expand t γ).decode.next (r,1) a) =
          (f.expand t γ).decode.level (r,1) + 1) :
    (f.expand t γ).decode.certificate.check (boxSuffixLaw 5 5 z) t.D = true := by
  let ms := (univ : Finset G).toList.map (f.move (R := R))
  let rs := (univ : Finset R).toList.map (fun r => (r,(1 : G)))
  have memMove (v : G) : f.move v ∈ ms := List.mem_map.mpr ⟨v,by simp,rfl⟩
  have memRep (r : R) : (r,(1 : G)) ∈ rs := List.mem_map.mpr ⟨r,by simp,rfl⟩
  have cover (x : R × G) : ∃ v ∈ ms, v.node x ∈ rs := by
    refine ⟨f.move x.2,memMove _,?_⟩
    rw [move_node,mul_inv_cancel]
    exact memRep _
  refine (f.expand t γ).decode.orbit_lift z ms rs hp ?_ ?_ ?_ ?_ cover ?_ hl (memRep _) ?_
  · intro x hm
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
    exact hx r
  · intro p
    simp [Table.decode,expand,pull,hr,Bag.coeff]
  · intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact f.equivariant t γ hs w
  · exact ⟨f.move 1,memMove 1,f.priv_one,fun x => by rw [move_node,inv_one,mul_one]⟩
  · exact funext fun i => by simp [Table.decode,expand,f.letter_one,hz]
  · intro x hm hmore
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨(step r hmore).1,fun a => ⟨(step r hmore).2 a,cover _⟩⟩

end Lifting
end Frame
end CF6753.Sparse
