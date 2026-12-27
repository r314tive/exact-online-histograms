import proofs.Attainment
import kernel.Z50000_9.Result
import kernel.Y41000_9.Result
import kernel.W32000_9.Result
import kernel.W31100_9.Result
import kernel.T22100_9.Result
import kernel.T21110_9.Result
import kernel.T11111_9.Result

namespace CF6753.Sparse.Horizon

theorem simultaneous14 : Attained 14 := by
  apply realize (k := 9)
  intro z hz
  simp only [sevenStarts,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Z50000_9.win
  · exact Y41000_9.win
  · exact W32000_9.win
  · exact W31100_9.win
  · exact T22100_9.win
  · exact T21110_9.win
  · exact T11111_9.win

theorem allFourteen : ∀ D ≤ 14, IsLeast (Minimax.achieved (boxLaw 5 5) D) 0 :=
  simultaneous14.minima

theorem delta14 : IsLeast (Minimax.achieved (boxLaw 5 5) 14) 0 :=
  allFourteen 14 le_rfl

#print Attained
#check delta14
#print axioms simultaneous14
#print axioms allFourteen
#print axioms delta14
end CF6753.Sparse.Horizon
