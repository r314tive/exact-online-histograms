import CF6753.Numeric
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-! The integer parser generates the output coordinates itself. A successful
parse therefore covers every five-draw histogram once. This file checks the
coordinate enumeration and the dispatch of individual numeric records. -/
namespace CF6753.Numeric

theorem mem_draws (y : V) (hy : total y = 5) : y ∈ draws := by
  unfold total at hy
  simp only [draws, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map]
  refine ⟨y 0, by omega, y 1, by omega, y 2, by omega, y 3, by omega, ?_⟩
  funext i
  fin_cases i <;> first | rfl | change 5 - y 0 - y 1 - y 2 - y 3 = y 4; omega

theorem total_of_mem_draws {y : V} (hy : y ∈ draws) : total y = 5 := by
  simp only [draws, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at hy
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := hy
  change a + b + c + d + (5-a-b-c-d) = 5
  omega

theorem mem_draws_iff (y : V) : y ∈ draws ↔ total y = 5 :=
  ⟨total_of_mem_draws, mem_draws y⟩

set_option maxRecDepth 8192 in
theorem draws_length : draws.length = 126 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- It suffices to compare the first four coordinates of these fixed draws. -/
theorem draws_nodup : draws.Nodup := by
  apply List.Nodup.of_map (fun v : V => (v 0, v 1, v 2, v 3))
  decide +kernel

theorem parseCells_map {n : V} {u : Nat} {ys : List V} {xs : List Nat}
    {cs : List Cell} {tail : List Nat}
    (h : parseCells n u ys xs = some (cs, tail)) : cs.map Cell.y = ys := by
  induction ys generalizing xs cs tail with
  | nil =>
    simp [parseCells] at h
    simp [← h.1]
  | cons y ys ih =>
    rw [parseCells.eq_def] at h
    split at h <;> try contradiction
    rename_i hcons
    injection hcons with hy hys
    subst_vars
    obtain ⟨⟨rs,t⟩,hr,he⟩ := Option.bind_eq_some_iff.mp h
    simp at he
    rw [← he.1]
    simp only [List.map_cons, ih hr]

theorem parsePage_draws {xs : List Nat} {p : Page} (h : parsePage xs = some p) :
    p.cells.map Cell.y = draws := by
  rw [parsePage.eq_def] at h
  split at h <;> try contradiction
  obtain ⟨⟨cs,t⟩,hc,h0⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨f0,t0⟩,_,h1⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨⟨f1,t1⟩,_,h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨⟨f2,t2⟩,_,h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨⟨f3,t3⟩,_,h4⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨⟨f4,t4⟩,_,he⟩ := Option.bind_eq_some_iff.mp h4
  cases t4 with
  | nil =>
    simp at he
    subst p
    exact parseCells_map hc
  | cons => contradiction

theorem checkLine_cases {z : Profile} {xs : List Nat} (h : checkLine z xs = true) :
    (∃ r, parseSource xs = some r ∧ Source.good z.unit r = true) ∨
    (∃ p, parsePage xs = some p ∧ p.good z = true) := by
  unfold checkLine at h
  split at h
  · left
    cases he : parseSource xs with
    | none => simp [he] at h
    | some r => exact ⟨r, rfl, by simpa [he] using h⟩
  · right
    cases he : parsePage xs with
    | none => simp [he] at h
    | some p => exact ⟨p, rfl, by simpa [he] using h⟩

end CF6753.Numeric
