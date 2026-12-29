import Footprint
import Bounds.Tight15

/-! The 1210 signed rows occur before the tenth position.
No later state is reused in this count. Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Numeric CF6753.Space.Joint.H15

set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem short_rows : ∀ i, total (system.row i) ≤ 9 := by decide +kernel

theorem initial {S : Type} [Fintype S] {q : Policy A (Box 5 5) S}
    (hq : Optimal q 15) : 1210 ≤ (early q).card :=
  early_bound system short_rows masked check0to1210 hq

end CF6753.Shadow.Window
