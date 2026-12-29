import Sparse.Represent
import Sparse.OrbitMasks
namespace CF6753.Sparse.Auto
open Shuffle

variable {N K : Nat} (t : Table (Fin N) (Fin K))
variable (i j : A) (f : Fin N → Fin N) (hi : Function.Involutive f)

def half (ss : Shuffle.Plan) (p : Fin N) : Bool :=
  if p.val ≤ (f p).val then
    (ambient (Fin N)).rowCheck t (Equiv.swap i j,invol f hi) ss p
  else true

def halfGen {i j : A} {f : Fin N → Fin N} {ss : Shuffle.Plan}
    (hi : Function.Involutive f) (hv : valid ss (Equiv.swap i j) = true)
    (hc : Batch.Block (half t i j f hi ss) 0 N) : group t := by
  let v : Pair (Fin N) := (Equiv.swap i j,invol f hi)
  have he : v⁻¹ = v := rfl
  suffices hh : (ambient (Fin N)).single t v from ⟨v,hh,by rw [he]; exact hh⟩
  have one (p : Fin N) (le : p.val ≤ (f p).val) :
      Orbit.RowSym t.decode.scale t.decode.part ((ambient (Fin N)).move (R := Fin K) v) p := by
    have hp := Batch.done _ hc p
    rw [half,if_pos le] at hp
    simp only [Frame.rowCheck,sameRow,sameBranch,Bool.and_eq_true,beq_iff_eq,
      List.all_eq_true] at hp
    obtain ⟨⟨hb,hsk,hgs⟩,hr⟩ := hp
    refine ⟨congrArg Nat.cast hb.symm,fun y => ?_,fun a y => ?_,fun q => ?_,fun a q => ?_⟩
    · exact congrArg Nat.cast (same_law hv hsk y)
    · exact congrArg Nat.cast (same_law hv (hr a (Numeric.mem_axes _)).1 y)
    · exact congrArg Nat.cast (sameBag_sound hgs q)
    · exact congrArg Nat.cast (sameBag_sound (hr a (Numeric.mem_axes _)).2 q)
  intro p
  by_cases le : p.val ≤ (f p).val
  · exact one p le
  have h := one (f p) (by rw [hi p]; omega)
  simp only [Orbit.RowSym,Frame.move,ambient,v,invol,Equiv.coe_fn_mk,hi p] at h ⊢
  obtain ⟨he,hsk,hr,gs,gr⟩ := h
  have swap2 (y : Y) : relabelBox 5 (Equiv.swap i j) (relabelBox 5 (Equiv.swap i j) y) = y := by
    funext x
    change y ((Equiv.swap i j) ((Equiv.swap i j) x)) = y x
    rw [Equiv.swap_apply_self]
  refine ⟨he.symm,fun y => ?_,fun a y => ?_,fun q => ?_,fun a q => ?_⟩
  · simpa only [swap2] using (hsk (relabelBox 5 (Equiv.swap i j) y)).symm
  · simpa only [swap2,Equiv.swap_apply_self] using
      (hr (Equiv.swap i j a) (relabelBox 5 (Equiv.swap i j) y)).symm
  · simpa only [hi q] using (gs (f q)).symm
  · simpa only [hi q,Equiv.swap_apply_self] using (gr (Equiv.swap i j a) (f q)).symm

end CF6753.Sparse.Auto
