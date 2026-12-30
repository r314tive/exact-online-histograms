import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Extending an equality to input zero.  The shared coordinates y are
arbitrary.  Each of the two differences must factor through the *same*
y off the diagonal.  Knowing the four ordinary input rows alone does
not imply this hypothesis.
-/
namespace Common.Balance
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem outside (i j : Fin 4) : ∃ c : Fin 4, c ≠ i ∧ c ≠ j := by
  by_cases f : (0 : Fin 4) ≠ i ∧ (0 : Fin 4) ≠ j
  · exact ⟨0,f⟩
  by_cases g : (1 : Fin 4) ≠ i ∧ (1 : Fin 4) ≠ j
  · exact ⟨1,g⟩
  exact ⟨2, by omega⟩

theorem minors (a b : Fin 4 → F) (y : Fin 4 → Fin 4 → F)
    (r p : Fin 4 → F)
    (h : ∀ c j, c ≠ j → a c*y c j=r j)
    (k : ∀ c j, c ≠ j → b c*y c j= -(2/3)*p j)
    (i j : Fin 4) : r i*p j = r j*p i := by
  obtain ⟨c,hi,hj⟩ := outside i j
  have nh : -(2/3 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ nh
  calc
    _ = r i*(-(2/3)*p j) := by ring
    _ = r j*(-(2/3)*p i) := by
      rw [← h c i hi, ← h c j hj, ← k c j hj, ← k c i hi]
      ring
    _ = _ := by ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Proportionality of the zero row uses no positive-coordinate choice. -/
theorem proportional (r p : Fin 4 → F)
    (cross : ∀ i j, r i*p j = r j*p i)
    (unit : p 0+p 1+p 2+p 3=1) (j : Fin 4) :
    r j = (r 0+r 1+r 2+r 3)*p j := by
  rw [add_mul,add_mul,add_mul,cross 0 j,cross 1 j,cross 2 j,cross 3 j,
      ← mul_add,← mul_add,← mul_add,unit,mul_one]

theorem zeroRow (a b : Fin 4 → F) (y : Fin 4 → Fin 4 → F)
    (r p : Fin 4 → F) (unit : p 0+p 1+p 2+p 3=1)
    (total : r 0+r 1+r 2+r 3=0)
    (h : ∀ c j, c ≠ j → a c*y c j= -r j)
    (k : ∀ c j, c ≠ j → b c*y c j= -(2/3)*p j)
    (j : Fin 4) : r j=0 := by
  have cross := minors a b y (fun i => -r i) p h k
  have pr := proportional (fun i => -r i) p cross unit j
  have t : -r 0 + -r 1 + -r 2 + -r 3 = 0 := by linarith
  rw [t,zero_mul] at pr
  exact neg_eq_zero.mp pr

theorem balance (a b : Fin 4 → F) (y : Fin 4 → Fin 4 → F)
    (H p : Fin 4 → F) (unit : p 0+p 1+p 2+p 3=1)
    (sum : H 0+H 1+H 2+H 3=2)
    (h : ∀ c j, c ≠ j → a c*y c j= 2/3-H j)
    (k : ∀ c j, c ≠ j → b c*y c j= -(2/3)*p j)
    (j : Fin 4) : H j=2/3*(1-p j) := by
  have cross := minors a b y (fun i => 2/3-H i) p h k
  have pr := proportional (fun i => 2/3-H i) p cross unit j
  have t : 2/3-H 0+(2/3-H 1)+(2/3-H 2)+(2/3-H 3) = 2/3 := by linarith
  rw [t] at pr
  linarith

theorem full (v h p : F) (hv : v=5/6+2/3*p)
    (hh : h=2/3*(1-p)) : v+h = 5/112*(56/5)+1/3*3 := by linarith

#print axioms outside
#print axioms minors
#print axioms proportional
#print axioms zeroRow
#print axioms balance
#print axioms full
end Common.Balance
