import WideInterval
import SinglePrice
import kernel.T50000_10.Result

/-! A second numerical example that is small enough for a rehearsal.
Perturbing its proposed numerator by one fails the identical test. -/
namespace Draws.Recorded
open CF6753 Sparse T50000_10
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

theorem quote50000 : test tab.tab [0,0,0,0,0,0,0,0,1]
    2501590405286887111584 224172748800000000000000 = true := by
  decide +kernel

theorem refuse50000 : test tab.tab [0,0,0,0,0,0,0,0,1]
    2501590405286887111585 224172748800000000000000 = false := by
  decide +kernel

theorem checked50000 :
    Quoted (Numeric.vec 5 0 0 0 0) (8686077796135024693/778377600000000000000) := by
  have h := extract tab w edgeCode h0 coverhP coverhX quote50000
  convert h using 1
  norm_num

end
end Draws.Recorded


#print axioms Draws.Recorded.interval
#print axioms Draws.Recorded.combined
#print axioms Draws.Recorded.read_push
#print axioms Draws.Recorded.last_push
#print axioms Draws.Recorded.separates
#print axioms Draws.Recorded.starts
#print axioms Draws.Recorded.from_suffix
#print axioms Draws.Recorded.unpack
#print axioms Draws.Recorded.available
#print axioms Draws.Recorded.initial
#print axioms Draws.Recorded.follow
#print axioms Draws.Recorded.cash
#print axioms Draws.Recorded.travel
#print axioms Draws.Recorded.total
#print axioms Draws.Recorded.quote_frame
#print axioms Draws.Recorded.reserved
#print axioms Draws.Recorded.decoded
#print axioms Draws.Recorded.extract
#print axioms Draws.Recorded.larger
#print axioms Draws.Recorded.expanded
#print axioms Draws.Recorded.all_choices
#print axioms Draws.Recorded.concentrated
#print axioms Draws.Recorded.equality_iff
#print axioms Draws.Recorded.quote50000
#print axioms Draws.Recorded.refuse50000
#print axioms Draws.Recorded.checked50000
