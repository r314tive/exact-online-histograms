import Tagged
import BatchGroups

/- Exercise both elaborators used by the larger certificates on a small example. -/
namespace CF6753.Sparse.Tests
noncomputable section

def rows : Nat → Atom (Fin 2) := taggedRows 2 0 0
  "7 1 0 7 0 0 0 0 0 0 0 0 0 0 0|9 1 1 9 0 0 0 0 0 0 0 0 0 0 0"

def checkRow (i : Fin 16) : Bool :=
  let r := rows (i.val % 2)
  if i.val % 2 = 0 then r.payload == 7 && r.scale == 7
  else r.payload == 9 <<< 128 && r.scale == 9

prove_groups through16 0 16 2 6 checkRow
example : Batch.Block checkRow 0 16 := through16
#print axioms through16
end
end CF6753.Sparse.Tests
