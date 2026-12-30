import WideInterval
import tests.Checked32000
import proofs.Through15

/-! No assumption that the policy chosen in Through15 has any particular
transition probabilities. Select a witness again from the checked table. -/
namespace Draws.Recorded
open CF6753 Sparse

theorem seven : Covers := by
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

theorem reserve15 : Available wide :=
  expanded seven (checked T32000_10.w T32000_10.edgeCode T32000_10.coverhP T32000_10.coverhX)

theorem wider15 {δ : ℚ} (hd : 0 ≤ δ)
    (hu : δ ≤ 1605102442283127218039/56932761600000000000000) :
    IsLeast (Cylinder.losses δ) (δ/6103515625) := interval reserve15 hd hu

#print axioms seven
#print axioms reserve15
#print axioms wider15
#print reserve15
#print wider15
end Draws.Recorded
