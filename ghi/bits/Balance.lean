import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
Causal scalar reconstruction. All exogenous data have been fixed.
The function `rhs` may inspect earlier row totals, but not the individual
coefficients of any other row. This is a separate model of the transport
and does not assert that every assignment is an admissible online policy.
-/

namespace HistogramBalance
variable {ι S : Type} {Row Code : ι → Type}

structure Schedule (ι S : Type) (Row Code : ι → Type) where
  level : ι → ℕ
  ok : (i : ι) → Row i → Prop
  mass : (i : ι) → Row i → S
  keep : (i : ι) → Row i → Code i
  rhs : (i : ι) → (ι → S) → S
  earlier : ∀ i p q, (∀ j, level j < level i → p j = q j) → rhs i p = rhs i q

namespace Schedule
variable (p : Schedule ι S Row Code)

def totals (w : ∀ i, Row i) (i : ι) := p.mass i (w i)

def valid (w : ∀ i, Row i) :=
  ∀ i, p.ok i (w i) ∧ p.totals w i = p.rhs i (p.totals w)

def cell (w : ∀ i, Row i) (i : ι) (x : Row i) :=
  p.ok i x ∧ p.mass i x = p.totals w i

def unique :=
  ∀ x y, p.valid x → p.valid y → (∀ i, p.keep i (x i)=p.keep i (y i)) → x=y

def localUnique (w : ∀ i, Row i) (i : ι) :=
  ∀ x y, p.cell w i x → p.cell w i y → p.keep i x=p.keep i y → x=y

theorem forced {x y : ∀ i, Row i} (hx : p.valid x) (hy : p.valid y) :
    p.totals x = p.totals y := by
  have h : ∀ n i, p.level i < n → p.totals x i = p.totals y i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rw [(hx i).2,(hy i).2]
      exact p.earlier i _ _ (fun j hj => ih j (by omega))
  funext i
  exact h (p.level i + 1) i (Nat.lt_succ_self _)

theorem rectangle {w : ∀ i, Row i} (hw : p.valid w) (x : ∀ i, Row i) :
    p.valid x ↔ ∀ i, p.cell w i (x i) := by
  constructor
  · intro hx i
    exact ⟨(hx i).1,congrFun (p.forced hx hw) i⟩
  · intro hx i
    have e : p.totals x = p.totals w := funext (fun j => (hx j).2)
    exact ⟨(hx i).1,by rw [e]; exact (hw i).2⟩

theorem criterion {w : ∀ i, Row i} (hw : p.valid w) :
    p.unique ↔ ∀ i, p.localUnique w i := by
  classical
  constructor
  · intro hu i x y hx hy he
    have fit : ∀ z, p.cell w i z → p.valid (Function.update w i z) := by
      intro z hz
      apply (p.rectangle hw _).2
      intro j
      by_cases ji : j=i
      · subst j
        simpa using hz
      · rw [Function.update_of_ne ji]
        exact ⟨(hw j).1,rfl⟩
    have e : Function.update w i x = Function.update w i y := by
      apply hu _ _ (fit x hx) (fit y hy)
      intro j
      by_cases ji : j=i
      · subst j
        simpa using he
      · simp [ji]
    simpa using congrFun e i
  · intro localOK x y hx hy he
    funext i
    exact localOK i _ _ ((p.rectangle hw x).mp hx i)
      ((p.rectangle hw y).mp hy i) (he i)

end Schedule

#print axioms Schedule.forced
#print axioms Schedule.rectangle
#print axioms Schedule.criterion

end HistogramBalance
