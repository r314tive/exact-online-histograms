import Sparse.FastDAG
import Sparse.Table

namespace CF6753.Packed.Attack
open CF6753.Numeric CF6753.Sparse

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Borrow into the next lane. Without the clean difference test, the
packed scalar inequality would hold but its first component fails. -/
theorem borrow :
    clean 1 126 ∧ 1 + (radix - 1) = radix ∧
    lane 1 0 > lane radix 0 ∧ fitsWord 1 radix = false := by decide +kernel

/-- Without the clean source test even a small remaining difference may
offset a deficit in the first component. -/
theorem dirty :
    clean (radix - (radix-1)) 126 ∧ radix-1 + (radix - (radix-1)) = radix ∧
    lane (radix-1) 0 > lane radix 0 ∧ fitsWord (radix-1) radix = false := by decide +kernel

/-- Natural subtraction saturates. Checking only the two masks misses this. -/
theorem truncation :
    clean 1 126 ∧ clean (0-1) 126 ∧ fitsWord 1 0 = false := by decide +kernel

/-- One legal word with excessive multiplicity spills into its next lane. -/
theorem multiplicity :
    clean (2^107) 126 ∧ (2^21 : ℕ) * 2^107 = radix ∧
    lane ((2^21)*2^107) 0 ≠ (2^21) * lane (2^107) 0 := by decide +kernel

/-- A residue is not a total unless the integrity and size checks hold. -/
theorem residue :
    (radix-1) % (radix-1) = 0 ∧ lane (radix-1) 0 ≠ 0 ∧ ¬clean (radix-1) 126 := by
  decide +kernel

/-- The selected answer is impossible at a full reservoir. -/
theorem outside : ∀ x, atY x (fun _ => 0) = 0 := by
  intro x
  exact if_neg (by decide)

/-- Every incoming letter adds another possibility at the all-distinct
answer. Omitting the correction would pay for reads unnecessarily. -/
theorem distinct :
    valid ones 6 = true ∧
    lane (factor ones 6 * baseWord ones) 49 = 1 ∧
    lane (DAG.direct ones 6).1 49 = 2 ∧
    (DAG.direct ones 6).1 % (radix-1) = 2 := by decide +kernel

/-- Scalar division must be exact. -/
theorem divides : valid ones 5 = false ∧ valid ones 0 = false ∧
    valid (vec 4 0 0 0 0) 6 = false ∧ valid (vec 15 0 0 0 0) 4368 = false := by
  decide +kernel

#print axioms lane_weighted
#print axioms lane_weighted_list
#print axioms sum_lanes
#print axioms sum_atY
#print axioms clean_goals
#print axioms goals_skip
#print axioms goals_read
#print axioms fastGoals_eq_all
#print axioms DAG.direct_eq
#print axioms borrow
#print axioms dirty
#print axioms truncation
#print axioms multiplicity
#print axioms residue
#print axioms outside
#print axioms distinct
#print axioms divides

end CF6753.Packed.Attack
