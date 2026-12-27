import Sparse.Horizon
import Sparse.FastGoals

namespace CF6753.Sparse
open Packed

variable {P X : Type} [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq X]

def Table.fast (t : Table P X) (z : Start5) (k : ℕ) : Bool :=
  (t.D == k) && ((t.node t.root).level == 0) &&
    (Numeric.axes.all fun i => (t.node t.root).n i == z i) &&
    (t.node t.root).active.isEmpty &&
    decide (∀ p, (t.source p).ok = true) &&
    decide (∀ x, t.checkWith x (fastGoals (t.node x).n t.u) = true)

theorem Table.from_fast (t : Table P X) (z : Start5) (k : ℕ) (h : t.fast z k = true) :
    Horizon.Has z k := by
  apply Horizon.of_check t z k
  simpa only [Table.fast,Table.check,nodeOK,fastGoals_eq_all] using h

end CF6753.Sparse
