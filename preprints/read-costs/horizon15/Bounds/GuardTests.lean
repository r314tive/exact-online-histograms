import Bounds.Shift

/-! Small failures of weaker packed checks, using actual stopped tests.
    All negative cases are examples of rejecting malformed input. -/
namespace CF6753.Space.Joint.Tests
open Numeric

def smallQuery := Query.answer 1 0 (vec 4 1 0 0 0)
def a : Line := ⟨smallQuery,1,0⟩
def first (i : Fin 2) := if i.val = 0 then vec 5 0 0 0 0 else vec 4 0 0 0 0
def bad (m : ℕ) : System 2 :=
  ⟨first,fun i => if i = 0 then 0 else if i = 1 then 16 else 34,m,[a]⟩

-- A carry across the boundary fakes the second nonzero diagonal.
example : dot (first 0) true [a] = 60060 ∧ dot (first 1) true [a] = 72072 ∧
    72072 >>> 16 = 1 ∧ a.pos >>> 16 = 0 ∧
    (bad 1).good 15 0 = true ∧ (bad 1).good 15 1 = false := by decide +kernel

-- Merely bounding a coefficient by the mask misses low bits.
example : a.pos ≤ 65536 ∧ (bad 65536).good 15 1 = true ∧
    Line.fits 65536 a = false := by decide +kernel

def q := Query.answer 1 0 (vec 5 0 0 0 0)
def long := Query.shared (vec 3 1 1 1 1)
def horizon : System 2 :=
  ⟨fun i => vec (8-i.val) 0 0 0 0, fun i => 18*i, 1 + (1 <<< 18),
    [⟨q,1,0⟩, ⟨long,1 <<< 18,0⟩]⟩

-- A zero filled for an unobserved, out-of-range entry would permit the test.
example : total (horizon.row 0) + long.before = 15 ∧
    Line.valid 15 (horizon.row 0) 0 ⟨long,1 <<< 18,0⟩ = false ∧
    horizon.good 15 0 = false ∧ horizon.good 15 1 = true := by decide +kernel

def far : System 3 :=
  ⟨fun i => if i.val = 0 then vec 5 0 0 0 0 else
      if i.val = 1 then vec 0 5 0 0 0 else vec 6 0 0 0 0,
    fun i => 18*i, 1 + (1 <<< 18) + (1 <<< 36),
    [⟨q,1+(1 <<< 36),0⟩, ⟨.answer 0 0 (vec 0 5 0 0 0),1 <<< 18,0⟩]⟩

-- Just the adjacent column would miss the third one.
example : let v := dot (far.row 0) true far.lines
    (v >>> 18) % (2^18) = 0 ∧ v >>> 36 ≠ 0 ∧ far.good 15 0 = false ∧
    far.good 15 1 = true ∧ far.good 15 2 = true := by decide +kernel
end CF6753.Space.Joint.Tests
