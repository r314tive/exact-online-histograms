import extras.Storage
namespace CF6753.Sparse.Data
open Lean Elab Term

/-- Drop the untrusted 20-bit row tag. The original, untagged expansion
is a definitional equality on each proposed literal. -/
def stripIndex (x : Nat) := x >>> 20

theorem strip_attach (w i : Nat) (hi : i < 2 ^ 20) :
    stripIndex ((w <<< 20) + i) = w := by
  rw [stripIndex, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 20), Nat.div_eq_of_lt hi, Nat.zero_add]

elab "taggedRows" n:num k:num off:num lines:str : term => do
  let p := n.getNat
  let q := k.getNat
  let reader := if q = 0 then atom p else node p q
  let mut rows := #[]
  for line in lines.getString.splitOn "|" do
    let some vs := (line.splitOn " ").mapM String.toNat? | throwError "bad numbers"
    let some (e,[]) := reader.run vs | throwError "bad row"
    if q = 0 then
      let args := e.getAppArgs
      let .lit (.natVal w) := args[2]! | throwError "expected Nat"
      let small := compress w

      let i := off.getNat + rows.size
      unless i < 2^20 do throwError "row tag overflow"
      let tagged := (small <<< 20) + i
      let lit := mkApp (mkConst ``stripIndex) (mkRawNatLit tagged)
      let packed := if expand small == w then mkApp (mkConst ``expand) lit else mkRawNatLit w
      rows := rows.push (mkAppN e.getAppFn (args.set! 2 packed))
    else
      rows := rows.push e
  let ty := if q = 0 then mkApp (mkConst ``Atom) (finT p)
            else mkApp2 (mkConst ``Context) (finT p) (finT q)
  return tree ty rows off.getNat 0 rows.size

end CF6753.Sparse.Data

#print axioms CF6753.Sparse.Data.strip_attach
