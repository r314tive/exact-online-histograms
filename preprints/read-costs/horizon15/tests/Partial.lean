import Sparse.Quick

/-! Adversarial local checks for the quick verifier. These are synthetic
contexts for testing, not complete certificates. -/
namespace CF6753.Sparse.Attack
open CF6753.Packed CF6753.Numeric
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- At the all-distinct start, a read of a can output a duplicated
a with the cyclic successor omitted. Change only the last answer. -/
def fixture (bad : Bool) : Plan 1 1 :=
  let word := Wide.join 0 (vec (radix^29) (radix^43) (radix^47) (radix^48)
    (if bad then 1 else radix^98))
  ⟨6,1,0,fun _ => ⟨1,word,[],fun _ => [(0,1)]⟩,
    fun _ => ⟨ones,0,fun _ => 0,[(0,1)],[]⟩⟩

/-- Both source rows balance. Only the valid one fits the last target. -/
theorem mutated :
    (fixture false).tab.goodP 0 = true ∧ (fixture true).tab.goodP 0 = true ∧
    (fixture false).good 0 = true ∧ (fixture true).good 0 = false ∧
    (fixture false).tab.goodX 0 = true ∧ (fixture true).tab.goodX 0 = false := by
  decide +kernel

/-- Local constraints alone do not rule out a nonempty root. -/
theorem nonempty :
    (fixture false).good 0 = true ∧ (fixture false).tab.rootOK ones 1 = false := by
  decide +kernel

/-- Reordered duplicate demands must compete for one capacity. -/
theorem shared :
    Bag.linearFits [(0,2),(1,3),(0,2)] [(1,3),(0,1),(0,2)] (fun _ => 1) = false ∧
    Bag.linearFits [(0,2),(1,3),(0,2)] [(1,3),(0,1),(0,3)] (fun _ => 1) = true ∧
    Bag.linearFits [(0,2),(1,3),(0,2)] [(1,3),(0,2)] (fun k => if k = 0 then 2 else 1) = true ∧
    Bag.linearFits [(0,2),(1,3),(0,2)] [(1,3),(2,4)] (fun _ => 1) = false := by
  decide +kernel

#print axioms Bag.linearFits_sound
#print axioms Plan.done
#print axioms Horizon.combine
#print axioms mutated
#print axioms nonempty
#print axioms shared

end CF6753.Sparse.Attack
