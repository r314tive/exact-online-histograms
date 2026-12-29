import Sparse.WideFit

namespace CF6753.Sparse.Wide.Attack
open CF6753.Packed
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- A borrow across branches imitates a valid integer inequality. -/
theorem borrowAcross :
    clean 1 756 ∧ clean block 756 ∧ 1 < block ∧
    part 1 0 > part block 0 ∧ fits 1 block = false := by decide +kernel

/-- An oversized weight can forge a unit in the next branch, even
when the unweighted source by itself passes every mask. -/
theorem weightAcross :
    clean (radix ^ 125 * 2^107) 756 ∧
    part (radix ^ 125 * 2^107) 1 = 0 ∧
    part (2^21 * (radix ^ 125 * 2^107)) 1 = 1 ∧
    fits (2^21 * (radix ^ 125 * 2^107)) block = true := by decide +kernel

/-- Fields above branch 5 are ignored by the six-branch projection.
This is harmless for decoded rows and matters for canonical serialization. -/
theorem highAlias :
    1 ≠ 1 + block ^ 6 ∧
    (∀ i : Fin 6, part 1 i.val = part (1+block^6) i.val) ∧
    ok 1 1 [(0,1)] (fun _ => []) = true ∧
    ok 1 (1+block^6) [(0,1)] (fun _ => []) = true ∧
    ¬ clean (1 + block^6) 756 ∧ fits (1+block^6) 1 = false := by decide +kernel

/-- The skip edge must be common to all letters and every read edge
must account for the remainder. Include a negative control at the last letter. -/
theorem edgeMass :
    ok 3 (join 1 (fun _ => 2)) [(0,1)] (fun _ => [(1,2)]) = true ∧
    ok 3 (join 1 (fun _ => 2)) [(0,1)] (fun a => [(1, if a = 4 then 1 else 2)]) = false ∧
    ok 3 (join 1 (fun _ => 2)) [(0,1)] (fun _ => [(1,1),(1,1)]) = true ∧
    ok 4 (join 1 (fun _ => 2)) [(0,1)] (fun _ => [(1,2)]) = false := by decide +kernel

#print axioms part_dot
#print axioms fits_all
#print axioms ok_clean
#print axioms join_read
#print axioms borrowAcross
#print axioms weightAcross
#print axioms highAlias
#print axioms edgeMass

end CF6753.Sparse.Wide.Attack
