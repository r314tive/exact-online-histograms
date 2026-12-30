import tests.Interface
import proofs.Through15

/-! The seven original proof roots supply the minimum. -/
namespace Draws.Joint
open CF6753 Five Path

theorem proved : Results := from_minimum CF6753.Sparse.Horizon.delta15

theorem simultaneous_policy : oneMachine := proved.machine

theorem maximum_savings :
    IsGreatest (attainable (fair A ℚ)) (3035774897/47607421875) := proved.uniform

theorem raw_reads :
    IsLeast (cappedReads 5 15) (733295/72072) := proved.raw

theorem maximum_quadratic :
    IsGreatest (Stability.policySlopes 5 15) (5/4) := proved.quadratic

theorem best_product_transfer :
    IsLeast (Conditioned.exactFactors 5 9) (78125/8007) := proved.transfer

theorem exact_trade {δ : ℚ} (hd : 0 ≤ δ) (hu : δ ≤ 2994520/2654090439) :
    IsLeast (Cylinder.losses δ) (δ/6103515625) := proved.trade _ hd hu

#print axioms proved
#print axioms simultaneous_policy
#print axioms maximum_savings
#print axioms raw_reads
#print axioms maximum_quadratic
#print axioms best_product_transfer
#print axioms exact_trade
#print oneMachine
#print Results
#print proved
end Draws.Joint
