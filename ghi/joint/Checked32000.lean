import TableResidual
import kernel.T32000_10.Data

/-! A selected path where the mass of one fully informed skip exceeds
two hundredths. The letters are in successive representative frames. -/
namespace Draws.Recorded
open CF6753 Sparse T32000_10
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

theorem quote32000 : test tab.tab [4,4,4,4,4,2,2,2,4]
    1415376765441353927863241337600 50203218086461440000000000000000 = true := by
  decide +kernel

theorem checked (move : X → Sparse.A → Auto.group tab.tab)
    (codes : X → Sparse.A → ℕ × ℕ)
    (hp : Batch.Block tab.tab.goodP 0 293538)
    (hx : Batch.Block (Auto.Coded.rep tab move codes) 0 18601) :
    Quoted (Numeric.vec 3 2 0 0 0) (1605102442283127218039/56932761600000000000000) := by
  have h := extract tab move codes h0 hp hx quote32000
  convert h using 1
  norm_num

#print axioms quote32000
#print axioms checked
end
end Draws.Recorded
