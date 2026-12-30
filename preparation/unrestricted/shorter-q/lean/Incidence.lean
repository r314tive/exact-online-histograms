import Init

/-!
The four sources are numbered 0,1,2,3. Zero is the distinguished
source. A centre of dimension > 1 is charged only two units.
The lists encode necessary support conditions, never probabilities.
All exhaustive evaluations in the theorems below use the kernel.
-/

namespace SliceCost.Incidence

set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev Vert := Nat
abbrev Edge := Nat × Nat
abbrev Axes := List Edge
abbrev Cover := List (List Vert)
abbrev Absences := List Edge
abbrev Ranks := Nat × Nat × Nat × Nat

def vertices : List Vert := [0,1,2,3]
def other : List Vert := [1,2,3]
def edges : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def rank (c : Ranks) (i : Vert) : Nat :=
  match i with
  | 0 => c.1
  | 1 => c.2.1
  | 2 => c.2.2.1
  | _ => c.2.2.2
def onStar (i : Vert) (e : Edge) : Bool := i == e.1 || i == e.2
def axis (a : Axes) (i j : Vert) : Bool := a.contains (min i j, max i j)
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let tail := subsets xs
    tail ++ tail.map (x :: ·)

-- Each external label considered here occurs at one or two sources.
def supports : Cover := [[0],[1],[2],[3],[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
def refill (prev : Cover → List Cover) : Cover → List Cover
  | [] => []
  | x :: xs => ((prev (x :: xs)).map (x :: ·)) ++ refill prev xs

def patterns : Nat → Cover → List Cover
  | 0 => fun _ => [[]]
  | n+1 => refill (patterns n)

def absentOptions (f : Cover) (i : Vert) : List Vert :=
  vertices.filter fun j => i != j && f.any (fun s => s.contains i && !(s.contains j))

-- An absent arrow has g_ij = 0. Check the possible G rows for one i.
def rowOK (a : Axes) (c : Ranks) (y : Bool) (i : Vert) (m : List Vert) : Bool :=
  let targets := vertices.filter (· != i)
  let live := targets.filter (fun j => !(m.contains j))
  let full := fun j => rank c j > 1 || (rank c j == 1 &&
     (!(m.contains j) || (if j == 0 then !y else axis a i j)))
  let active := targets.filter fun j => full j || a.any (onStar j)
  if active.length < 2 then false
  else match live with
    | [] => false
    | [j] =>
      let opposite := vertices.filter fun t => t != j && t != i
      opposite.any full || a.any (fun e => !(onStar i e) && !(onStar j e))
    | _ => true

def options (a : Axes) (c : Ranks) (y : Bool) (f : Cover) (i : Vert) :
    List Absences :=
  ((subsets (absentOptions f i)).filter fun m =>
     (y || i == 0 || m.contains 0) && rowOK a c y i m).map fun m =>
    m.map (i, ·)

def freeOK (a : Axes) (c : Ranks) (y : Bool) (f : Cover) (m : Absences)
    (t : Vert) : Bool :=
  if f.any (·.contains t) then true
  else
    let triangle := edges.all fun e =>
      let i := e.1
      let j := e.2
      onStar t e || rank c i != 1 || rank c j != 1 ||
        axis a t i || axis a t j || a.contains e ||
        m.contains (i,j) || m.contains (j,i)
    let root := t == 0 || !y || rank c 0 != 1 || other.all fun j =>
      j == t || rank c j != 1 || axis a t j || axis a 0 j || m.contains (j,0)
    triangle && root

def sharedOK (a : Axes) (c : Ranks) (y : Bool) (f : Cover) (m : Absences)
    (i : Vert) : Bool :=
  match f.filter (·.contains i) with
  | [s] =>
    s.all fun j =>
      j == i || j == 0 || rank c j != 1 || axis a i j || axis a 0 j ||
      !((rank c 0 == 0 && m.contains (i,0)) ||
        (rank c 0 == 1 && y && (m.contains (i,0) || !(m.contains (j,0)))))
  | _ => true

def compatible (a : Axes) (c : Ranks) (y : Bool) (f : Cover) : Bool :=
  let o := options a c y f
  -- Inspect the three nonzero sources first to reject missing root coverage.
  (o 1).any fun x => (o 2).any fun u => (o 3).any fun v => (o 0).any fun w =>
    let m := x ++ u ++ v ++ w
    vertices.all (freeOK a c y f m) && other.all (sharedOK a c y f m)

def lo (a : Axes) (j : Vert) : Nat :=
  if edges.all (fun e => !(onStar j e) || a.contains e) then 0 else 1

def dimensions (k l : Nat) : List Nat :=
  [0,1,2].filter (fun n => l ≤ n && n ≤ k)

def existsShape (z : Nat) (a : Axes) : Bool :=
  let k := 6 - z - a.length
  let i := lo a 1
  let j := lo a 2
  let l := lo a 3
  if z+a.length > 6 || i+j+l > k then false
  else (dimensions (k-j-l) i).any fun p =>
       (dimensions (k-p-l) j).any fun q =>
       (dimensions (k-p-q) l).any fun r =>
       (dimensions (k-p-q-r) 0).any fun s =>
       [true,false].any fun y =>
          (if y then s != 0 else decide (2 ≤ z)) &&
          (patterns z supports).any (compatible a (s,p,q,r) y)

def possible (z : Nat) : Bool := (subsets edges).any (existsShape z)

theorem noneZero : possible 0 = false := by decide +kernel

theorem noneOne : possible 1 = false := by decide +kernel

theorem noneTwo : possible 2 = false := by decide +kernel

theorem noneThree : possible 3 = false := by decide +kernel

theorem noneFour : possible 4 = false := by decide +kernel

theorem noneFive : possible 5 = false := by decide +kernel

theorem noneSix : possible 6 = false := by decide +kernel

theorem allCases (z : Nat) (cost : z ≤ 6) : possible z = false := by
  have split : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 := by omega
  rcases split with h|h|h|h|h|h|h
  · rw [h]; exact noneZero
  · rw [h]; exact noneOne
  · rw [h]; exact noneTwo
  · rw [h]; exact noneThree
  · rw [h]; exact noneFour
  · rw [h]; exact noneFive
  · rw [h]; exact noneSix

theorem sublist {α : Type} {a b : List α} (h : a.Sublist b) :
    a ∈ subsets b := by
  induction h with
  | slnil => exact List.mem_cons_self
  | cons x _ ih => exact List.mem_append.mpr (Or.inl ih)
  | cons₂ x _ ih => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))

-- Nondecreasing cover in the fixed order on the ten possible supports.
-- Repetition is permitted. No assumption of disjointness.
inductive Ordered : Cover → Cover → Prop
  | nil (l : Cover) : Ordered [] l
  | take {f l : Cover} {x : List Nat} :
      Ordered f (x :: l) → Ordered (x :: f) (x :: l)
  | skip {f l : Cover} {x : List Nat} :
      Ordered f l → Ordered f (x :: l)

theorem covered {f l : Cover} (h : Ordered f l) : f ∈ patterns f.length l := by
  induction h with
  | nil l => exact List.mem_cons_self
  | take _ ih =>
    rw [List.length_cons, patterns, refill]
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))
  | @skip f l x _ ih =>
    cases f with
    | nil => exact List.mem_cons_self
    | cons h t =>
      rw [List.length_cons, patterns, refill]
      exact List.mem_append.mpr (Or.inr ih)

theorem charged (k n lo' : Nat) (low : lo' ≤ n) (high : n ≤ k) (clip : n ≤ 2) :
    n ∈ dimensions k lo' := by
  apply List.mem_filter.mpr
  constructor
  · simp
    omega
  · simp [low,high]

def isRow (a : Axes) (c : Ranks) (y : Bool) (f : Cover) (i : Nat)
    (m : List Vert) : Prop :=
  m.Sublist (absentOptions f i) ∧ (y || i == 0 || m.contains 0) = true ∧
  rowOK a c y i m = true

def rowPairs (i : Vert) (m : List Vert) : Absences := m.map (i, ·)

theorem rowRecorded {a : Axes} {c : Ranks} {y : Bool} {f : Cover} {i : Nat}
    {m : List Vert} (ok : isRow a c y f i m) :
    rowPairs i m ∈ options a c y f i := by
  exact List.mem_map.mpr ⟨m, List.mem_filter.mpr
    ⟨sublist ok.1, Bool.and_eq_true_iff.mpr ok.2⟩, rfl⟩

def missing (m : Vert → List Vert) : Absences :=
  rowPairs 1 (m 1) ++ rowPairs 2 (m 2) ++ rowPairs 3 (m 3) ++ rowPairs 0 (m 0)

def incidence (a : Axes) (c : Ranks) (y : Bool) (f : Cover)
    (m : Vert → List Vert) : Prop :=
  (∀ i ∈ vertices, isRow a c y f i (m i)) ∧
  (∀ t ∈ vertices, freeOK a c y f (missing m) t = true) ∧
  (∀ i ∈ other, sharedOK a c y f (missing m) i = true)

theorem recorded {a : Axes} {c : Ranks} {y : Bool} {f : Cover}
    {m : Vert → List Vert} (ok : incidence a c y f m) :
    compatible a c y f = true := by
  refine List.any_eq_true.mpr ⟨_, rowRecorded (ok.1 1 (by decide)), ?_⟩
  refine List.any_eq_true.mpr ⟨_, rowRecorded (ok.1 2 (by decide)), ?_⟩
  refine List.any_eq_true.mpr ⟨_, rowRecorded (ok.1 3 (by decide)), ?_⟩
  refine List.any_eq_true.mpr ⟨_, rowRecorded (ok.1 0 (by decide)), ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ok.2.1, List.all_eq_true.mpr ok.2.2⟩

theorem lower (a : Axes) (p q r s : Nat) (y : Bool) (f : Cover)
    (m : Vert → List Vert) (ha : a.Sublist edges) (hf : Ordered f supports)
    (bp : p ≤ 2) (bq : q ≤ 2) (br : r ≤ 2) (bs : s ≤ 2)
    (h1 : lo a 1 ≤ p) (h2 : lo a 2 ≤ q) (h3 : lo a 3 ≤ r)
    (hy : if y then s ≠ 0 else 2 ≤ f.length)
    (ok : incidence a (s,p,q,r) y f m) :
    7 ≤ a.length + p + q + r + s + f.length := by
  by_cases cap : f.length + a.length + p + q + r + s ≤ 6
  · have found : possible f.length = true := by
      refine List.any_eq_true.mpr ⟨a, sublist ha, ?_⟩
      unfold existsShape
      dsimp only
      have fits : ¬(f.length + a.length > 6 || lo a 1 + lo a 2 + lo a 3 > 6 - f.length - a.length) = true := by
        simp
        omega
      rw [if_neg fits]
      refine List.any_eq_true.mpr ⟨p, charged _ _ _ h1 (by omega) bp, ?_⟩
      refine List.any_eq_true.mpr ⟨q, charged _ _ _ h2 (by omega) bq, ?_⟩
      refine List.any_eq_true.mpr ⟨r, charged _ _ _ h3 (by omega) br, ?_⟩
      refine List.any_eq_true.mpr ⟨s, charged _ _ _ (Nat.zero_le _) (by omega) bs, ?_⟩
      refine List.any_eq_true.mpr ⟨y, by cases y <;> decide, ?_⟩
      apply Bool.and_eq_true_iff.mpr
      exact ⟨by cases y <;> simpa using hy, List.any_eq_true.mpr ⟨f, covered hf, recorded ok⟩⟩
    rw [allCases _ (by omega)] at found
    contradiction
  · omega

/-- This witnesses the exact numerical cutoff of the relaxed support
test. It does not assert existence of an underlying sampler. -/
theorem witness :
    incidence edges (1,0,0,0) true [] (fun _ => []) ∧
    lo edges 1 = 0 ∧ lo edges 2 = 0 ∧ lo edges 3 = 0 ∧ edges.length + 1 = 7 := by
  refine ⟨⟨?_,?_,?_⟩,by decide,by decide,by decide,by decide⟩
  · intro i h
    simp [vertices] at h
    rcases h with e|e|e|e <;> subst i <;>
      exact ⟨List.Sublist.slnil,by decide,by decide⟩
  · intro i h
    simp [vertices] at h
    rcases h with e|e|e|e <;> subst i <;> decide
  · intro i h
    simp [other] at h
    rcases h with e|e|e <;> subst i <;> decide

#print axioms witness
#print axioms noneZero
#print axioms noneOne
#print axioms noneTwo
#print axioms noneThree
#print axioms noneFour
#print axioms noneFive
#print axioms noneSix
#print axioms allCases
#print axioms sublist
#print axioms covered
#print axioms charged
#print axioms rowRecorded
#print axioms recorded
#print axioms lower
end SliceCost.Incidence
