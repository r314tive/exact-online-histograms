import proofs.Through15

/- Verify the externally visible statements in the checking environment. -/
open CF6753 CF6753.Sparse.Horizon
example : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0 := delta15
example : ∀ D ≤ 15, IsLeast (Minimax.achieved (boxLaw 5 5) D) 0 := allFifteen
example : Attained 15 := simultaneous15

#print axioms CF6753.Sparse.Horizon.delta15
#print axioms CF6753.Sparse.Horizon.allFifteen
#print axioms CF6753.Sparse.Horizon.simultaneous15
#print CF6753.Minimax.achieved
#print CF6753.Minimax.worst
#print CF6753.Policy.excess
#print CF6753.Policy.exactThrough
#print CF6753.boxLaw
#print CF6753.target
#print CF6753.Sparse.Horizon.Attained
