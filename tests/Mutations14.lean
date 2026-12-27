import kernel.W32000_9.Group

/-! Real depth-nine data. Keep the aggregate mass in the destination
attack. A gross balance-only test cannot see that the address changed. -/
namespace CF6753.Sparse.W32000_9.Mutations
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def damaged : Plan 45696 4051 := { tab with
  atom := fun i => { tab.atom i with scale := (tab.atom i).scale + 1 } }

def redirect : Plan 45696 4051 := { tab with
  node := fun x => if x = 0 then
    { tab.node x with grant := [(45695, Bag.total (tab.node x).grant)] } else tab.node x }

theorem scale : tab.tab.goodP 0 = true ∧ damaged.tab.goodP 0 = false := by decide +kernel

theorem wrongHistogram : tab.tab.rootOK (Numeric.vec 3 2 0 0 0) 9 = true ∧
    tab.tab.rootOK (Numeric.vec 3 1 1 0 0) 9 = false := by decide +kernel

theorem target :
    Bag.total (tab.node 0).grant = Bag.total (redirect.node 0).grant ∧
    Auto.Coded.edge tab (fun _ _ => 1) edgeCode 0 0 = true ∧
    Auto.Coded.edge redirect (fun _ _ => 1) edgeCode 0 0 = false := by decide +kernel

theorem composition :
    Auto.Coded.edge tab w edgeCode 0 2 = true ∧
    Auto.Coded.edge tab (fun _ _ => gen2 * gen3) edgeCode 0 2 = false ∧
    Auto.Coded.edge tab (fun _ _ => 1) edgeCode 0 2 = false := by decide +kernel

theorem code :
    Auto.Coded.rep tab w edgeCode 1 = true ∧
    Auto.Coded.rep tab w (fun _ _ => (1,0)) 1 = false := by decide +kernel

#print axioms scale
#print axioms wrongHistogram
#print axioms target
#print axioms composition
#print axioms code
end
end CF6753.Sparse.W32000_9.Mutations
