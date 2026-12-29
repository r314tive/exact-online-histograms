import Lean
import Sparse.Range

open Lean Elab Command Meta
open CF6753.Sparse

namespace BatchProof

private def proofTree (n f : Expr) (step : Nat) : Nat → Nat → Nat → Expr
  | 0, l, r =>
    let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
    mkApp5 (mkConst ``Batch.leaf) n f (mkRawNatLit l) (mkRawNatLit r) refl
  | h+1, l, r =>
    if r - l ≤ step then proofTree n f step 0 l r
    else
      let m := (l+r)/2
      mkApp7 (mkConst ``Batch.join) n f (mkRawNatLit l) (mkRawNatLit m) (mkRawNatLit r)
        (proofTree n f step h l m) (proofTree n f step h m r)


private def checked (name : Name) (n f : Expr) (l r : Nat) (value : Expr) : CoreM Expr := do
  let type := mkApp4 (mkConst ``Batch.Block) n f (mkRawNatLit l) (mkRawNatLit r)
  let d := Declaration.thmDecl { name, levelParams := [], type, value }
  if d.hasSorry then throwError "incomplete declaration"
  addDecl d
  let some (.thmInfo _) := (← getEnv).toKernelEnv.find? name
    | throwError "kernel did not register a theorem"
  return mkConst name

private def proofGroups (base : Name) (n f : Expr) (step cap : Nat) :
    Nat → Nat → Nat → CoreM Expr
  | 0, l, r => checked (base.str s!"g{l}") n f l r (proofTree n f step ((r-l).log2 + 1) l r)
  | h+1, l, r => do
    if r - l ≤ cap then proofGroups base n f step cap 0 l r
    else
      let m := (l+r)/2
      let a ← proofGroups base n f step cap h l m
      let b ← proofGroups base n f step cap h m r
      return mkApp7 (mkConst ``Batch.join) n f (mkRawNatLit l) (mkRawNatLit m) (mkRawNatLit r) a b

elab "prove_groups " id:ident l:num r:num step:num cap:num f:term : command => do
  let name := (← getCurrNamespace) ++ id.getId
  unless (← getEnv).header.trustLevel == 0 do throwError "use lean -t0"
  if debug.skipKernelTC.get (← getOptions) then throwError "kernel checking disabled"
  let cap := cap.getNat
  let l := l.getNat
  let r := r.getNat
  let step := step.getNat
  unless l < r && 0 < step && step ≤ cap do throwError "invalid range or step"
  liftTermElabM do
    let f ← instantiateMVars (← Term.elabTermAndSynthesize f none)
    let .forallE _ dom _ _ ← whnf (← inferType f) | throwError "expected Fin n → Bool"
    let dom ← whnf dom
    unless dom.isAppOfArity ``Fin 1 do throwError "expected Fin n → Bool"
    let n := dom.appArg!

    withOptions (fun opts => Elab.async.set opts false) do
      let h := (r-l).log2 + 1
      let value ← if r-l ≤ cap then pure (proofTree n f step h l r)
                  else proofGroups name n f step cap h l r
      discard <| checked name n f l r value

end BatchProof
