import Sparse.OrbitVerify
import Sparse.Quick
import Mathlib.Data.Fintype.Perm

/-! No group presentation or global action table is needed. Use the actual
finite subgroup of pairs preserving the partial rows in both directions.
Any list of checked generators then gives a legal edge frame. -/
namespace CF6753.Sparse.Auto
open Packed

abbrev Pair (P : Type) := Equiv.Perm A × Equiv.Perm P
variable {P X : Type} [DecidableEq P]
def ambient (P : Type) : Frame (Pair P) P where
  letter := Prod.fst
  priv := Prod.snd
  letter_one _ := rfl
  priv_one _ := rfl
  letter_mul _ _ _ := rfl
  priv_mul _ _ _ := rfl

variable (t : Table P X)
def group := {g : Pair P // (ambient P).single t g ∧ (ambient P).single t g⁻¹}

instance : Group (group t) where
  mul a b := ⟨a.val * b.val,
    (ambient P).single_mul t a.property.1 b.property.1,
    by rw [mul_inv_rev]; exact (ambient P).single_mul t b.property.2 a.property.2⟩
  one := ⟨1,(ambient P).single_one t, by rw [inv_one]; exact (ambient P).single_one t⟩
  inv a := ⟨a.val⁻¹,a.property.2, by rw [inv_inv]; exact a.property.1⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.val)

noncomputable instance [Fintype P] : Fintype (group t) := by
  classical
  unfold group
  infer_instance

def frame : Frame (group t) P where
  letter g := g.val.1
  priv g := g.val.2
  letter_one _ := rfl
  priv_one _ := rfl
  letter_mul _ _ _ := rfl
  priv_mul _ _ _ := rfl

theorem symmetry : (frame t).RowSym t := fun g => g.property.1

def invol (f : P → P) (h : Function.Involutive f) : Equiv.Perm P :=
  ⟨f,f,h,h⟩

def generator {i j : A} {f : P → P} {ss : Shuffle.Plan}
    (hi : Function.Involutive f) (hv : Shuffle.valid ss (Equiv.swap i j) = true)
    (hc : ∀ p, (ambient P).rowCheck t (Equiv.swap i j,invol f hi) ss p = true) :
    group t :=
  ⟨(Equiv.swap i j,invol f hi), (ambient P).rowCheck_sound t hv hc,
    (ambient P).rowCheck_sound t (v := (Equiv.swap i j,invol f hi)) hv hc⟩

end CF6753.Sparse.Auto
