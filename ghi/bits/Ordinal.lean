import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two nonnegative mantissas in a box given one weighted sum.
A certificate describes the first point and the point count. Its
hypotheses are all endpoint, positivity and integer identity tests.
-/
namespace HistogramOrdinal

structure Band where
  a : ℤ
  b : ℤ
  X : ℤ
  Y : ℤ
  x : ℤ
  y : ℤ
  r : ℤ
  s : ℤ
  n : ℕ
  unit : r*a + s*b = 1
  posA : 0 < a
  posB : 0 < b
  nonempty : 0 < n
  firstX : 0 ≤ x
  firstY : y < Y
  lastX : x + b*((n:ℤ)-1) < X
  lastY : 0 ≤ y - a*((n:ℤ)-1)
  below : x < b ∨ Y ≤ y+a
  above : X ≤ x + b*n ∨ y < a*n

namespace Band
variable (p : Band)

def inside (z : ℤ × ℤ) :=
  0 ≤ z.1 ∧ z.1 < p.X ∧ 0 ≤ z.2 ∧ z.2 < p.Y ∧
  p.a*z.1 + p.b*z.2 = p.a*p.x + p.b*p.y

abbrev solution := {z : ℤ × ℤ // p.inside z}

def atRank (k : ℤ) : ℤ × ℤ := (p.x+p.b*k,p.y-p.a*k)

def ordinal (z : ℤ × ℤ) : ℤ := p.s*(z.1-p.x)+p.r*(p.y-z.2)

theorem read_rank (k : ℤ) : p.ordinal (p.atRank k) = k := by
  simp only [ordinal,atRank]
  linarith [congrArg (fun u => u*k) p.unit]

theorem line {z : ℤ × ℤ} (h : p.inside z) : p.atRank (p.ordinal z) = z := by
  obtain ⟨_,_,_,_,he⟩ := h
  apply Prod.ext
  · simp only [atRank,ordinal]
    linarith [congrArg (fun u => p.r*u) he,
      congrArg (fun u => u*(z.1-p.x)) p.unit]
  · simp only [atRank,ordinal]
    linarith [congrArg (fun u => p.s*u) he,
      congrArg (fun u => u*(p.y-z.2)) p.unit]

theorem exactly (k : ℤ) : p.inside (p.atRank k) ↔ 0 ≤ k ∧ k < p.n := by
  have ha := p.posA
  have hb := p.posB
  simp only [inside,atRank]
  constructor
  · rintro ⟨hx,hX,hy,hY,_⟩
    constructor
    · by_contra hn
      have hk : k ≤ -1 := by omega
      rcases p.below with h|h
      · nlinarith
      · nlinarith
    · by_contra hn
      have hk : (p.n:ℤ) ≤ k := by omega
      rcases p.above with h|h
      · nlinarith
      · nlinarith
  · rintro ⟨hl,hh⟩
    have hu : k ≤ (p.n:ℤ)-1 := by omega
    refine ⟨?_,?_,?_,?_,?_⟩
    · nlinarith [p.firstX]
    · nlinarith [p.lastX]
    · nlinarith [p.lastY]
    · nlinarith [p.firstY]
    · ring

def read (i : Fin p.n) : p.solution :=
  ⟨p.atRank i.val, (p.exactly _).mpr (by have := i.isLt; omega)⟩

theorem bounds (z : p.solution) :
    0 ≤ p.ordinal z.val ∧ p.ordinal z.val < p.n :=
  (p.exactly _).mp (by rw [p.line z.property]; exact z.property)

def write (z : p.solution) : Fin p.n :=
  ⟨(p.ordinal z.val).toNat,by have := p.bounds z; omega⟩

theorem recover (z : p.solution) : p.read (p.write z) = z := by
  apply Subtype.ext
  change p.atRank (p.ordinal z.val).toNat = z.val
  rw [Int.toNat_of_nonneg (p.bounds z).1,p.line z.property]

theorem reverse (i : Fin p.n) : p.write (p.read i) = i := by
  apply Fin.ext
  change (p.ordinal (p.atRank i.val)).toNat = i.val
  rw [read_rank]
  simp

noncomputable def index : p.solution ≃ Fin p.n where
  toFun := p.write
  invFun := p.read
  left_inv := p.recover
  right_inv := p.reverse

theorem optimal {Z : Type} [Fintype Z] (g : p.solution → Z)
    (h : Function.Injective g) : p.n ≤ Fintype.card Z := by
  simpa using Fintype.card_le_of_injective (g ∘ p.index.symm)
    (h.comp p.index.symm.injective)
end Band

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem product_bound {Z : Type} [Fintype Z] (p : ι → Band)
    (g : (∀ i, (p i).solution) → Z) (h : Function.Injective g) :
    (∏ i, (p i).n) ≤ Fintype.card Z := by
  let e : (∀ i, (p i).solution) ≃ (∀ i, Fin (p i).n) :=
    Equiv.piCongrRight (fun i => (p i).index)
  simpa [Fintype.card_pi] using
    Fintype.card_le_of_injective (g ∘ e.symm) (h.comp e.symm.injective)

/-- Append one digit in the order used by C6. -/
theorem append (c d m n : ℕ) (hc : c < m) (hd : d < n) :
    n*c+d < n*m ∧ (n*c+d) % n = d ∧ (n*c+d) / n = c := by
  refine ⟨?_,?_,?_⟩
  · have := Nat.mul_le_mul_left n hc
    rw [Nat.mul_succ] at this
    omega
  · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hd]
  · rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hd,Nat.add_zero]

#print axioms Band.exactly
#print axioms Band.recover
#print axioms Band.reverse
#print axioms Band.optimal
#print axioms product_bound
#print axioms append
end HistogramOrdinal
