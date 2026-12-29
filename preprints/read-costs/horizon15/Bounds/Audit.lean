import Bounds.StateCount
import Bounds.Tight14
import Bounds.Tight15

/- Check the public conclusions against the original policy and objective. -/
namespace CF6753.Space
variable {S : Type} [Fintype S] (p : Policy Numeric.A Ans S)

example (h : p.exactThrough (boxLaw 5 5) 14) : 756 ≤ Fintype.card S :=
  Five.states14 p h
example (h : p.exactThrough (boxLaw 5 5) 15) : 756 ≤ Fintype.card S :=
  Five.states15 p h
example (hl : p.legal) (he : p.exactThrough (boxLaw 5 5) 14)
    (hz : Minimax.worst (boxLaw 5 5) 14 p = 0) : 1065 ≤ Fintype.card S :=
  Joint.H14.tightStates14 p hl he hz
example (hl : p.legal) (he : p.exactThrough (boxLaw 5 5) 15)
    (hz : Minimax.worst (boxLaw 5 5) 15 p = 0) : 1210 ≤ Fintype.card S :=
  Joint.H15.tightStates15 p hl he hz

#print axioms Five.states14
#print axioms Five.states15
#print axioms Joint.H14.tightStates14
#print axioms Joint.H15.tightStates15
end CF6753.Space
