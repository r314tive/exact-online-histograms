import proofs.Through14

/- Verify the externally visible statements in a new Lean process. -/
open CF6753 CF6753.Sparse.Horizon
example : IsLeast (Minimax.achieved (boxLaw 5 5) 14) 0 := delta14
example : ∀ D ≤ 14, IsLeast (Minimax.achieved (boxLaw 5 5) D) 0 := allFourteen
example : Attained 14 := simultaneous14

#print axioms CF6753.Sparse.Horizon.delta14
#print axioms CF6753.Sparse.Horizon.allFourteen
#print axioms CF6753.Sparse.Horizon.simultaneous14
#print CF6753.Minimax.achieved
#print CF6753.Minimax.worst
#print CF6753.Policy.excess
#print CF6753.Policy.exactThrough
#print CF6753.boxLaw
#print CF6753.target
#print CF6753.Sparse.Horizon.Attained
