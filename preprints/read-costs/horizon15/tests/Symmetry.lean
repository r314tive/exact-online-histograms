import Split.Sym
import extras.Edges

/-! Small independent checks. None of the large instances is imported. -/
namespace CF6753.Sparse.SplitCritique
open Packed

variable {N K : Nat}

/-- Derive the reverse direction using a finite sum, without decoding lanes. -/
theorem sum_word (k : Fin N → ℕ) (b : Bag (Fin N)) :
    Bucket.word k (fun _ => 1) b = ∑ i, Bag.coeff b i * (2 ^ (128 * k i)) := by
  rw [← Bag.dot_eq b (fun i => 2 ^ (128 * k i))]
  induction b with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨i,m⟩ := a
    rw [Bucket.word, Nat.mul_one, Nat.shiftLeft_eq, ih]
    rfl

theorem exact_iff (l : ℕ) (b c : Bag (Fin N))
    (hb : b.all (fun e => decide (l ≤ e.1.val)) = true)
    (hc : c.all (fun e => decide (l ≤ e.1.val)) = true)
    (ht : Bucket.total (fun _ => 1) b < radix)
    (hu : Bucket.total (fun _ => 1) c < radix) :
    Split.exactAt l b c = true ↔ ∀ i, Bag.coeff b i = Bag.coeff c i := by
  refine ⟨fun h => Split.exactAt_sound h, fun h => ?_⟩
  simp only [Split.exactAt,hb,hc,decide_eq_true ht,decide_eq_true hu,Bool.true_and,
    beq_iff_eq,sum_word,h]

theorem links_everywhere (l : ℕ) (ρ : Equiv.Perm (Fin N)) (b c : Bag (Fin N))
    (h : Split.links l ρ b c = true) (p : Fin N) :
    Bag.coeff c (ρ p) = Bag.coeff b p :=
  Shuffle.sameBag_sound (Split.links_sound h) p

/-- State the decoded consequence explicitly, including the omitted half and fixed rows. -/
theorem all_rows (t : Plan N K) (off : Fin N → ℕ) (i j : A)
    (f : Fin N → Fin N) (hi : Function.Involutive f) (ss : Shuffle.Plan)
    (hv : Shuffle.valid ss (Equiv.swap i j) = true) (hr : Whole.regular ss = true)
    (hb : Batch.Block (Split.quick t off i j f hi (Whole.compile ss)) 0 N)
    (p : Fin N) :
    Orbit.RowSym t.tab.decode.scale t.tab.decode.part
      ((Auto.ambient (Fin N)).move (R := Fin K) (Equiv.swap i j,Auto.invol f hi)) p :=
  (Split.quickGen t off hi hv hr rfl hb).property.1 p

/-- Read the capacity in child coordinates with the original scale. -/
theorem edge_capacity (t : Plan N K) (w : Fin K → A → Auto.group t.tab)
    (codes : Fin K → A → ℕ × ℕ) (x : Fin K) (a : A)
    (h : Auto.Coded.edge t w codes x a = true) (p : Fin N) :
    Bag.coeff (t.tab.traffic x a) p ≤
      Bag.coeff (t.node ((t.node x).child a)).active ((w x a).val.2 p) * (t.atom p).scale := by
  have he := Auto.ByEdge.edge_eq t w (Auto.Coded.ordered codes) codes h
  simp only [Table.edgeOK,Bool.and_eq_true,Table.traffic,Auto.extT,Frame.one_node] at he
  have hp := Bag.fits_le he.2 p
  rw [Frame.expand,Frame.coeff_pull] at hp
  exact hp

/-- Derive the semantic statement for arbitrary frames without using a root
or assuming anything about how the edge words were chosen. -/
theorem all_local (t : Plan N K) (w : Fin K → A → Auto.group t.tab)
    (codes : Fin K → A → ℕ × ℕ)
    (hp : Batch.Block t.tab.goodP 0 N)
    (hx : Batch.Block (Auto.Coded.rep t w codes) 0 K)
    (x : Fin K) (g : Auto.group t.tab) :
    (Auto.extT t w).decode.Local (x,g) := by
  have he := (Auto.frame t.tab).equivariant t.tab w (Auto.symmetry t.tab) g
  apply he.pull_local
  rw [Frame.move_node,mul_inv_cancel]
  exact (Auto.extT t w).node_sound (Batch.done _ hp)
    (Auto.ByEdge.rep_eq t w (Auto.Coded.ordered codes) codes hp x (Batch.done _ hx x))

abbrev B := Bag (Fin 3)
def one : Fin 3 → ℕ := fun _ => 1
def offKey (l : ℕ) (i : Fin 3) := i.val - l

/-- Saturating Nat subtraction and cross-digit carry are both genuine collisions. -/
theorem collisions :
    Bucket.word (offKey 1) one [(0,2)] = Bucket.word (offKey 1) one [(1,2)] ∧
    Split.exactAt 1 ([(0,2)] : B) [(1,2)] = false ∧
    Split.exactAt 1 ([(1,2)] : B) [(0,2)] = false ∧
    Bucket.word (offKey 0) one [(0,radix-1),(0,1)] = Bucket.word (offKey 0) one [(1,1)] ∧
    Split.links 0 (Equiv.refl (Fin 3)) [(0,radix-1),(0,1)] [(1,1)] = false ∧
    Split.links 0 (Equiv.refl (Fin 3)) [(1,1)] [(0,radix-1),(0,1)] = false ∧
    Split.exactAt 1 ([(2,3),(1,radix-4)] : B) [(1,radix-4),(2,2),(2,1)] = true := by
  decide +kernel

/-- The non-involutive test distinguishes pull from push. -/
def cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
theorem oriented :
    cycle 0 = 1 ∧ cycle 1 = 2 ∧ cycle 2 = 0 ∧
    Split.links 0 cycle [(0,1),(1,5),(0,2)] [(2,5),(1,3)] = true ∧
    Split.links 0 cycle.symm [(0,1),(1,5),(0,2)] [(2,5),(1,3)] = false ∧
    Split.links 0 cycle [(0,1),(1,5),(0,2)] [(2,5),(1,3),(0,1)] = false ∧
    Split.links 999 cycle [(0,radix)] [(1,radix)] = true ∧
    Split.links 999 cycle [(0,radix)] [(2,radix)] = false ∧
    Shuffle.sameBag cycle [(0,0)] [(2,0)] = true ∧
    Split.links 0 cycle [(0,0)] [(2,0)] = false ∧
    Split.exactAt 2 ([(0,0)] : B) [] = false := by
  decide +kernel

/-- A shift touching the next block can pass the bulk equality while failing the
first block. The coverage and regularity tests have different jobs. -/
def trespass : Shuffle.Plan := [⟨126,0,1⟩]
theorem boundaries :
    Whole.matching trespass Wide.block 1 = true ∧
    Shuffle.matchesWord trespass (Wide.part Wide.block 0) (Wide.part 1 0) = false ∧
    Whole.regular trespass = false ∧
    Whole.regular [⟨126,126,0⟩] = true ∧
    Whole.regular [⟨125,125,radix-1⟩] = true ∧
    Whole.regular [⟨125,125,radix⟩] = false ∧
    Whole.regular [] = true ∧ Shuffle.valid [] (Equiv.swap 0 1) = false ∧
    Whole.run [] 0 1 = true ∧ Whole.run (Whole.compile Shuffle.plan0) 0 1 = false := by
  decide +kernel

def mutant : Plan 3 1 where
  u := 1
  D := 1
  root := 0
  atom p := ⟨p.val + 1, 0, [], fun a => if a = 0 then [(0,1)] else []⟩
  node _ := ⟨fun _ => 0, 0, fun _ => 0, [], []⟩

def mutantCheck := Split.quick mutant (fun _ => 0) 0 1 (Equiv.swap 0 1)
  (Equiv.swap_apply_self _ _) (Whole.compile Shuffle.plan0)

theorem half_mutation :
    mutantCheck 1 = true ∧ mutantCheck 0 = false ∧ mutantCheck 2 = false ∧
    Auto.twice cycle 0 = false := by
  decide +kernel

/-- Old 16-bit layout puts the second identifier inside the first slot.
The 20-bit dictionary must refuse it, even with ample total capacity. -/
theorem legacySlots :
    Bucket.fits (Bucket.dict (2,65536)) [(0,1),(0,1)] [(0,2)] one = false ∧
    Bucket.fits (Bucket.dict (2,1048576)) [(1,1)] [(1,1)] one = true := by
  decide +kernel

#print axioms legacySlots

theorem capacities :
    Bucket.fits (Bucket.dict (1,0)) [(0,1)] [(1,1)] one = false ∧
    Bucket.fits (Bucket.dict (1,1)) [(0,1)] [(1,1)] one = false ∧
    Bucket.fits (Bucket.dict (2,1048576)) [(0,1)] [(1,1)] one = false ∧
    Bucket.fits (Bucket.dict (2,1048576)) [(0,1),(0,1)] [(0,1)] one = false ∧
    Bucket.fits (Bucket.dict (2,1048576)) [(0,1),(0,1)] [(0,2)] one = true ∧
    Bag.aligned one [(0,1),(0,1)] [(0,2)] = false ∧
    Bag.aligned one [(0,1)] [(0,1),(1,4)] = true ∧
    Bag.aligned one [(0,1)] [(1,1)] = false := by
  decide +kernel

#print axioms exact_iff
#print axioms links_everywhere
#print axioms all_rows
#print axioms all_local
#print axioms edge_capacity
#print axioms collisions
#print axioms oriented
#print axioms boundaries
#print axioms half_mutation
#print axioms capacities
#print axioms Auto.Coded.done
#print axioms Horizon.combine

end CF6753.Sparse.SplitCritique
