import proofs.Attainment
import kernel.T50000_10.Result
import kernel.T41000_10.Result
import kernel.T32000_10.Result
import kernel.T31100_10.Result
import kernel.T22100_10.Result
import kernel.T21110_10.Result
import kernel.T11111_10.Result

namespace CF6753.Sparse.Horizon

theorem simultaneous15 : Attained 15 := by
  apply realize (k := 10)
  intro z hz
  simp only [sevenStarts,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact T50000_10.win
  · exact T41000_10.win
  · exact T32000_10.win
  · exact T31100_10.win
  · exact T22100_10.win
  · exact T21110_10.win
  · exact T11111_10.win

theorem allFifteen : ∀ D ≤ 15, IsLeast (Minimax.achieved (boxLaw 5 5) D) 0 :=
  simultaneous15.minima

theorem delta15 : IsLeast (Minimax.achieved (boxLaw 5 5) 15) 0 :=
  allFifteen 15 le_rfl

#print Attained
#check delta15
#print axioms simultaneous15
#print axioms allFifteen
#print axioms delta15
end CF6753.Sparse.Horizon
