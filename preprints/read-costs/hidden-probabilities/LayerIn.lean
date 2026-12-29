import kernel.T50000_10.Result
import Capacity

/-! Inspect a total of 75 actual coordinates, then use the full
kernel-checked continuation. Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Sparse.T50000_10
noncomputable section
open Finset
open scoped Classical
open Auto
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384
def xcert := (extT tab w).decode.certificate
def ix (a : A) : P := ⟨2 + a.val, by omega⟩
theorem spot : ∀ a b : A,
   1/21 ≤ xcert.mass [a,b] (.inl 1) ∧
   (if a=b then (17:ℚ)/42 else 5/21) ≤ xcert.mass [a,b] (.inl (ix a)) ∧
   1/6 ≤ xcert.mass [a,b] (.inl (ix b)) := by
   decide +kernel

/-- Reuse the proof of all the original representative checks. Here
the witness must remain visible for the two-step occupancy test. -/
theorem first : xcert.check (boxSuffixLaw 5 5 (Numeric.vec 5 0 0 0 0)) 10 = true := by
  have hh : (frame tab.tab).check tab.tab w (Numeric.vec 5 0 0 0 0) 10 = true := by
    have h := h0
    simp only [Table.rootOK,Bool.and_eq_true] at h
    simp only [Frame.check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨h,Batch.done _ coverhP⟩,fun i =>
      ByEdge.rep_eq tab w (Coded.ordered edgeCode) edgeCode coverhP i (Batch.done _ coverhX i)⟩
  exact (frame tab.tab).sound tab.tab w _ _ (symmetry tab.tab) hh

theorem layer : Shadow.Room := by
  refine Shadow.install xcert first (.inl 1) (fun a => .inl (ix a)) ?_ ?_ spot
  · intro a h
    have hi := congrArg Fin.val (Sum.inl.inj h)
    change 2 + a.val = 1 at hi
    omega
  · intro a b h
    have hi := congrArg Fin.val (Sum.inl.inj h)
    change 2 + a.val = 2 + b.val at hi
    exact Fin.ext (Nat.add_left_cancel hi)

#print axioms layer
end
end CF6753.Sparse.T50000_10
