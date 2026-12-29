import Std

/-! Exact nonnegative integer arithmetic for the compact D14 rows.
The same definitions are used for compilation and proofs. -/
namespace CF6753.Numeric

abbrev A := Fin 5
abbrev V := A → Nat

def vec {α : Type} (a b c d e : α) : A → α := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def tab (f : V) : V := vec (f 0) (f 1) (f 2) (f 3) (f 4)
def axes : List A := [0,1,2,3,4]
def total (v : V) := v 0 + v 1 + v 2 + v 3 + v 4
def prod (v : V) := v 0 * v 1 * v 2 * v 3 * v 4
def low (v : V) := min (min (min (min (v 0) (v 1)) (v 2)) (v 3)) (v 4)

def fall (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * fall n k

def pick (n k : Nat) := fall n k / fall k k
def denom (n : V) := pick (total n + 1) 5
def weight (n : V) (u : Nat) (y : V) (a : A) :=
  (u / denom n) * prod (fun i => pick (n i + if a = i then 1 else 0) (y i))

def draws : List V :=
  (List.range 6).reverse.flatMap fun a =>
  (List.range (6-a)).reverse.flatMap fun b =>
  (List.range (6-a-b)).reverse.flatMap fun c =>
  (List.range (6-a-b-c)).reverse.map fun d =>
    vec a b c d (5-a-b-c-d)

structure Cell where
  y : V
  ps : Nat
  fs : Nat
  pr : V
  fr : V

def Cell.good (n : V) (u : Nat) (x : Cell) : Bool :=
  let p := tab (weight n u x.y)
  x.ps + x.fs == low p &&
    axes.all (fun a => x.ps + x.fs + (x.pr a + x.fr a) == p a)

structure Source where
  b : Nat
  sk : Nat
  rd : V
  gs : Nat
  gr : V

def Source.good (u : Nat) (r : Source) : Bool :=
  decide (r.b ≤ u) && r.sk == r.gs &&
    axes.all fun a => r.rd a == r.gr a && r.sk + r.rd a == r.b

abbrev Flows := List (Nat × Nat)
def flowsGood (u readMass k kind : Nat) (f : Flows) : Bool :=
  f.length == k && (f.all fun x => decide (x.2 ≤ x.1)) &&
  (k == 0 || ((f.map Prod.fst).sum == u &&
    (f.map fun x => x.1 - x.2).sum == readMass &&
    (kind == 1 || (f.getLast?.map Prod.snd == some 0))))

structure Profile where
  start : V
  split : Bool
  cut : Nat
  unit : Nat

structure Page where
  kind : Nat
  n : V
  u : Nat
  full : Nat
  sk : Nat
  cells : List Cell
  flows : A → Flows

def Page.width (p : Page) (z : Profile) (a : A) : Nat :=
  let v := fun i => p.n i - z.start i + 1
  if p.kind = 0 then prod (fun i => v i + if a = i then 1 else 0)
  else if p.kind = 2 then 2 * prod v
  else if total p.n < 13 then 1 else 0

def Page.header (p : Page) (z : Profile) : Bool :=
  let t := total p.n - 5
  let k := if z.split then (if t = 5 then 2 else 1) else (if t < z.cut then 0 else 1)
  decide (5 ≤ total p.n ∧ total p.n ≤ 13) && p.kind == k &&
  (axes.all fun i => decide (z.start i ≤ p.n i)) &&
  p.u == z.unit && decide (0 < p.u) && p.u % denom p.n == 0 &&
  decide (p.sk ≤ p.full ∧ p.full ≤ p.u)

def Page.good (p : Page) (z : Profile) : Bool :=
  p.header z &&
  p.cells.all (Cell.good p.n p.u) &&
  (p.cells.map Cell.fs).sum == p.sk &&
  axes.all (fun a =>
    (p.cells.map fun x => x.fr a).sum == p.full - p.sk &&
    flowsGood p.u (p.full - p.sk) (p.width z a) p.kind (p.flows a))

def parseCells (n : V) (u : Nat) : List V → List Nat → Option (List Cell × List Nat)
  | [], rest => some ([], rest)
  | y :: ys, ps :: fs :: r0 :: r1 :: r2 :: r3 :: r4 :: rest => do
    let pr := vec r0 r1 r2 r3 r4
    let fr := tab (fun a => weight n u y a - (ps + fs + pr a))
    let (cells, tail) ← parseCells n u ys rest
    return (⟨y,ps,fs,pr,fr⟩ :: cells, tail)
  | _, _ => none

def pairs : Nat → List Nat → Option (Flows × List Nat)
  | 0, rest => some ([], rest)
  | k+1, x :: y :: rest => do
    let (xs, tail) ← pairs k rest
    return ((x,y)::xs, tail)
  | _, _ => none

def parseFlow : List Nat → Option (Flows × List Nat)
  | k :: rest => pairs k rest
  | [] => none

def parsePage : List Nat → Option Page
  | k :: n0 :: n1 :: n2 :: n3 :: n4 :: u :: b :: s :: rest => do
    let n := vec n0 n1 n2 n3 n4
    let (xs, t) ← parseCells n u draws rest
    let (f0,t) ← parseFlow t
    let (f1,t) ← parseFlow t
    let (f2,t) ← parseFlow t
    let (f3,t) ← parseFlow t
    let (f4,[]) ← parseFlow t | none
    return ⟨k,n,u,b,s,xs,vec f0 f1 f2 f3 f4⟩
  | _ => none

def parseSource : List Nat → Option Source
  | [3,b,s,a0,a1,a2,a3,a4,g,r0,r1,r2,r3,r4] =>
    some ⟨b,s,vec a0 a1 a2 a3 a4,g,vec r0 r1 r2 r3 r4⟩
  | _ => none

def checkLine (z : Profile) (xs : List Nat) : Bool :=
  if xs.head? == some 3 then (parseSource xs).any (Source.good z.unit)
  else (parsePage xs).any (fun p => p.good z)

end CF6753.Numeric
