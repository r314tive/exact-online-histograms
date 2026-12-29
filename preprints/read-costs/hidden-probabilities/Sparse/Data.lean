import Sparse.Quick
import Lean

/-! Term elaborator for untrusted candidates. Emits ordinary constructor
expressions only. No theorems, proof arguments or side conditions are
loaded. Every proposed node and atom still has to pass kernel reduction. -/
namespace CF6753.Sparse.Data
open Lean Elab Term

def index (pre i : Nat) : Fin (pre+1) := ⟨i % (pre+1), Nat.mod_lt _ (by omega)⟩

abbrev Read := StateT (List Nat) Option
def numR : Read Nat := fun
  | [] => none
  | a::b => some (a,b)
def ixR (n : Nat) : Read Expr := do
  let i ← numR
  guard (i < n)
  return mkApp2 (mkConst ``index) (mkRawNatLit (n-1)) (mkRawNatLit i)
def finT (n : Nat) := mkApp (mkConst ``Fin) (mkRawNatLit n)

def pairT (n : Nat) := mkApp2 (mkConst ``Prod [0,0]) (finT n) (mkConst ``Nat)
def bagT (n : Nat) := mkApp (mkConst ``List [0]) (pairT n)
def bagR (n : Nat) : Read Expr := do
  let len ← numR
  let mut acc := mkApp (mkConst ``List.nil [0]) (pairT n)
  for _ in [:len] do
    let pair := mkApp4 (mkConst ``Prod.mk [0,0]) (finT n) (mkConst ``Nat) (← ixR n) (mkRawNatLit (← numR))
    acc := mkApp3 (mkConst ``List.cons [0]) (pairT n) pair acc
  return acc

def five (ty : Expr) (getOne : Read Expr) : Read Expr := do
  return mkApp6 (mkConst ``Numeric.vec) ty (← getOne) (← getOne) (← getOne) (← getOne) (← getOne)
def atom (n : Nat) : Read Expr := do
  let b ← numR
  let mut w := 0
  let mut links := #[]
  for a in [:6] do
    let len ← numR
    for _ in [:len] do
      let i ← numR
      let v ← numR
      guard (i < 126 && v < 2^108)
      w := w + (v <<< ((a * 126 + i)*128))
    links := links.push (← bagR n)
  let reads := mkAppN (mkApp (mkConst ``Numeric.vec) (bagT n)) (links.extract 1 6)
  return mkApp5 (mkConst ``Atom.mk) (finT n) (mkRawNatLit b) (mkRawNatLit w) links[0]! reads

def node (n k : Nat) : Read Expr := do
  let l ← numR
  let counts ← five (mkConst ``Nat) (mkRawNatLit <$> numR)
  let kids ← five (finT k) (ixR k)
  return mkApp7 (mkConst ``Context.mk) (finT n) (finT k) counts (mkRawNatLit l)
    kids (← bagR n) (← bagR n)

partial def tree (ty : Expr) (rows : Array Expr) (off l r : Nat) : Expr :=
  if r ≤ l+1 then mkLambda `i .default (mkConst ``Nat) rows[l]!
  else
    let m := (l+r)/2
    mkApp4 (mkConst ``branch) ty (mkRawNatLit (off+m))
      (tree ty rows off l m) (tree ty rows off m r)

elab "propose" n:num k:num off:num lines:str : term => do
  let p := n.getNat
  let q := k.getNat
  let reader := if q = 0 then atom p else node p q
  let mut rows := #[]
  for line in lines.getString.splitOn "|" do
    let some vs := (line.splitOn " ").mapM String.toNat? | throwError "bad numbers"
    let some (e,[]) := reader.run vs | throwError "bad row"
    rows := rows.push e
  let ty := if q = 0 then mkApp (mkConst ``Atom) (finT p)
            else mkApp2 (mkConst ``Context) (finT p) (finT q)
  return tree ty rows off.getNat 0 rows.size

end CF6753.Sparse.Data
