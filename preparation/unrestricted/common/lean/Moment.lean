import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Mass identification at a boundary point. The hypotheses on the kernel
are checked separately by rational elimination on the specific table.
-/
namespace Common.Moment
variable {F I W : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem vanish (s : Finset I) (a x : I → F) (hp : ∀ i ∈ s, 0 < a i)
    (hn : ∀ i ∈ s, x i ≤ 0) (e : ∑ i ∈ s, a i*x i = 0) :
    ∀ i ∈ s, x i = 0 := by
  have neg : ∀ i ∈ s, a i*x i ≤ 0 :=
    fun i hi => mul_nonpos_of_nonneg_of_nonpos (hp i hi).le (hn i hi)
  intro i hi
  have z := (Finset.sum_eq_zero_iff_of_nonpos neg).mp e i hi
  exact (mul_eq_zero.mp z).resolve_left (hp i hi).ne'

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem contrast (s : Finset I) (m g h r r' u u' : I → F)
    (one : ∑ i ∈ s, m i*(u i+r i*g i) = ∑ i ∈ s, m i*(u' i+r' i*g i))
    (two : ∑ i ∈ s, m i*(u i+r i*h i) = ∑ i ∈ s, m i*(u' i+r' i*h i)) :
    ∑ i ∈ s, m i*(g i-h i)*(r i-r' i) = 0 := by
  have q := sub_eq_zero.mpr (congrArg₂ (· - ·) one two)
  dsimp only at q
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at q
  exact Eq.trans (Finset.sum_congr rfl fun _ _ => by ring) q

def zeroRows (s : Finset I) (m : W → I → F) (x : I → F) : Prop :=
  ∀ w, ∑ i ∈ s, m w i*x i = 0

def test (s : Finset I) (m : W → I → F) (g x : I → F) : Prop :=
  zeroRows s m x ∧ zeroRows s (fun w i => m w i*g i) x

theorem identify (s j : Finset I) (m : W → I → F) (r r' a g : I → F)
    (hp : ∀ i ∈ j, 0 < a i)
    (rel : ∀ x, test s m g x → ∑ i ∈ j, a i*x i = 0)
    (inj : ∀ x, test s m g x → (∀ i ∈ j, x i=0) → ∀ i, x i=0)
    (sat : ∀ i ∈ j, r' i=1) (bound : ∀ i ∈ j, r i ≤ 1)
    (obs : test s m g (fun i => r i-r' i)) : r = r' := by
  have neg : ∀ i ∈ j, r i-r' i ≤ 0 := by
    intro i hi
    rw [sat i hi]
    exact sub_nonpos.mpr (bound i hi)
  have f := vanish j a _ hp neg (rel _ obs)
  funext i
  exact sub_eq_zero.mp (inj _ obs f i)

theorem noOneColumn (x y z : ℕ) (fx : x ≤ 105) (fy : y ≤ 34)
    (fz : z ≤ 34) : x+y+z ≤ 173 := by omega

#print axioms vanish
#print axioms contrast
#print axioms identify
#print axioms noOneColumn
end Common.Moment
