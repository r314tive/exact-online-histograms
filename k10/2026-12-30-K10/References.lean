import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic

/-!
Latest references and differences of first-appearance numbers.

A frame starts with empty history. A zero creates the next label. At a
repeat, one alphabet names the closest previous occurrence, the other
codes the signed difference from one plus the preceding label. Theorems
include the table implementation and strict base-128 byte conversion.
XZ and file identity are checked separately, outside Lean.
-/
namespace Occurrence

structure State where
  recent : List ℕ
  fresh : ℕ

noncomputable def start : State := ⟨[], 0⟩

noncomputable def Allows (s : State) (a : ℕ) : Prop :=
  a = s.fresh ∨ a < s.fresh ∧ a ∈ s.recent

noncomputable instance (s : State) (a : ℕ) : Decidable (Allows s a) := by
  unfold Allows
  infer_instance

noncomputable def push (s : State) (a : ℕ) : State :=
  ⟨a :: s.recent, if a = s.fresh then s.fresh + 1 else s.fresh⟩

noncomputable def Full (s : State) : Prop := ∀ a, a ∈ s.recent ↔ a < s.fresh

theorem full_start : Full start := by simp [Full, start]

theorem full_push {s : State} {a : ℕ} (f : Full s) (h : Allows s a) :
    Full (push s a) := by
  intro b
  simp only [push, List.mem_cons, f b]
  rcases h with ha | ⟨ha, _⟩
  · rw [if_pos ha]
    omega
  · rw [if_neg ha.ne]
    omega

noncomputable def zig (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

noncomputable def unzig (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n : ℤ) / 2 else -(((n : ℤ) + 1) / 2)

theorem unzig_zig (z : ℤ) : unzig (zig z) = z := by
  unfold unzig zig
  split_ifs <;> omega

theorem zig_unzig (n : ℕ) : zig (unzig n) = n := by
  unfold zig unzig
  split_ifs <;> omega

inductive Alphabet where
  | distance
  | difference
open Alphabet

noncomputable def token (code : Alphabet) (s : State) (a : ℕ) : ℕ :=
  if a = s.fresh then 0 else
    match code with
    | distance => s.recent.idxOf a + 1
    | difference => zig ((a : ℤ) - s.recent.headD 0 - 1) + 1

noncomputable def guess (code : Alphabet) (s : State) : ℕ → ℕ
  | 0 => s.fresh
  | n+1 =>
    match code with
    | distance => s.recent[n]?.getD 0
    | difference => ((s.recent.headD 0 : ℤ) + 1 + unzig n).toNat

theorem guess_token (code : Alphabet) (s : State) (a : ℕ) (h : Allows s a) :
    guess code s (token code s a) = a := by
  rcases h with ha | ⟨ha, hm⟩
  · simp [token, ha, guess]
  · cases code
    · simp [token, ha.ne, guess, List.getElem?_idxOf hm]
    · simp only [token, if_neg ha.ne, guess, unzig_zig]
      omega

noncomputable def Accepts (code : Alphabet) (s : State) (x : ℕ) : Prop :=
  Allows s (guess code s x) ∧ token code s (guess code s x) = x

noncomputable instance (code : Alphabet) (s : State) (x : ℕ) : Decidable (Accepts code s x) := by
  unfold Accepts
  infer_instance

theorem accepts_token (code : Alphabet) (s : State) (a : ℕ) (h : Allows s a) :
    Accepts code s (token code s a) := by
  simp [Accepts, guess_token code s a h, h]

theorem repeat_difference {s : State} (f : Full s) (n : ℕ) :
    Accepts difference s (n+1) ↔
      0 ≤ (s.recent.headD 0 : ℤ) + 1 + unzig n ∧
      (s.recent.headD 0 : ℤ) + 1 + unzig n < s.fresh := by
  let z : ℤ := (s.recent.headD 0 : ℤ) + 1 + unzig n
  change (Allows s z.toNat ∧ token difference s z.toNat = n + 1) ↔
    0 ≤ z ∧ z < s.fresh
  constructor
  · rintro ⟨a, h⟩
    rcases a with h' | ⟨h', _⟩
    · simp [token, h'] at h
    · simp only [token, if_neg h'.ne, Nat.succ.injEq] at h
      have e := congrArg unzig h
      rw [unzig_zig] at e
      unfold z at *
      omega
  · rintro ⟨hl, hu⟩
    have a : z.toNat < s.fresh := by omega
    refine ⟨Or.inr ⟨a, (f _).2 a⟩, ?_⟩
    have e : (z.toNat : ℤ) - s.recent.headD 0 - 1 = unzig n := by
      unfold z at *
      omega
    simp only [token, if_neg a.ne, e, zig_unzig]

theorem repeat_distance {s : State} (f : Full s) (n : ℕ) :
    Accepts distance s (n+1) ↔
      ∃ a : ℕ, s.recent[n]? = some a ∧ s.recent.idxOf a = n := by
  constructor
  · rintro ⟨h, e⟩
    rcases h with hf | ⟨hl, hm⟩
    · simp [token, hf] at e
    · simp only [token, if_neg hl.ne, Nat.succ.injEq] at e
      refine ⟨guess distance s (n+1), ?_, e⟩
      have hh := List.getElem?_idxOf hm
      rw [e] at hh
      exact hh
  · rintro ⟨a, p, q⟩
    have h := List.mem_of_getElem? p
    have l := (f a).1 h
    have t : token distance s a = n+1 := by simp [token, l.ne, q]
    rw [← t]
    exact accepts_token _ _ _ (Or.inr ⟨l,h⟩)

noncomputable def convert (src dst : Alphabet) (s : State) : List ℕ → Option (List ℕ)
  | [] => some []
  | x :: xs =>
    let a := guess src s x
    if Accepts src s x then
      (convert src dst (push s a) xs).map (fun ys => token dst s a :: ys)
    else none

theorem inverse {src dst : Alphabet} {s : State} {xs ys : List ℕ}
    (h : convert src dst s xs = some ys) : convert dst src s ys = some xs := by
  induction xs generalizing s ys with
  | nil =>
    simp [convert] at h
    simp [h, convert]
  | cons x xs ih =>
    by_cases ok : Accepts src s x
    · simp only [convert, if_pos ok] at h
      cases he : convert src dst (push s (guess src s x)) xs with
      | none => simp [he] at h
      | some zs =>
        rw [he] at h
        have h : token dst s (guess src s x) :: zs = ys := Option.some.inj h
        rw [← h]
        simp only [convert, if_pos (accepts_token dst s _ ok.1),
          guess_token dst s _ ok.1, ok.2, ih he]
        rfl
    · simp [convert, ok] at h

theorem reversible (src dst : Alphabet) (s : State) (xs ys : List ℕ) :
    convert src dst s xs = some ys ↔ convert dst src s ys = some xs :=
  ⟨inverse, inverse⟩

/-! A last-occurrence table. The forward direction retains the chronological
labels for lookup by distance. The reverse direction needs no such list. -/

structure Cursor where
  time : ℕ
  limit : ℕ
  previous : ℕ
  last : ℕ → ℕ

noncomputable def empty : Cursor := ⟨0, 0, 0, fun _ => 0⟩

noncomputable def update (c : Cursor) (a : ℕ) : Cursor :=
  ⟨c.time + 1, if a = c.limit then c.limit + 1 else c.limit,
   a, fun j => if a = j then c.time else c.last j⟩

structure Matches (s : State) (c : Cursor) : Prop where
  full : Full s
  time : c.time = s.recent.length
  limit : c.limit = s.fresh
  previous : c.previous = s.recent.headD 0
  latest : ∀ a, a < s.fresh → c.last a + s.recent.idxOf a + 1 = c.time

theorem initial_match : Matches start empty := by
  exact ⟨full_start, rfl, rfl, rfl, by simp [start]⟩

theorem updated_match {s : State} {c : Cursor} {a : ℕ}
    (m : Matches s c) (ok : Allows s a) : Matches (push s a) (update c a) := by
  refine ⟨full_push m.full ok, ?_, ?_, ?_, ?_⟩
  · simp [update, push, m.time]
  · simp [update, push, m.limit]
  · simp [update, push]
  · intro j hj
    by_cases eq : a = j
    · simp [update, push, eq]
    · have h : j < s.fresh := by
        simp only [push] at hj
        split at hj <;> omega
      simp only [update, push, if_neg eq, List.idxOf_cons_ne s.recent eq]
      have := m.latest j h
      omega

noncomputable def readDistance (c : Cursor) (history : List ℕ) : ℕ → Option ℕ
  | 0 => some c.limit
  | n+1 =>
    if n < c.time then
      match history[c.time - (n+1)]? with
      | none => none
      | some a => if c.last a = c.time - (n+1) then some a else none
    else none

noncomputable def readDifference (c : Cursor) : ℕ → Option ℕ
  | 0 => some c.limit
  | n+1 =>
    let z := (c.previous : ℤ) + 1 + unzig n
    if 0 ≤ z ∧ z < c.limit then some z.toNat else none

noncomputable def readLabel (code : Alphabet) (c : Cursor) (history : List ℕ) :=
  match code with
  | distance => readDistance c history
  | difference => readDifference c

noncomputable def localRead (code : Alphabet) (s : State) (x : ℕ) : Option ℕ :=
  if Accepts code s x then some (guess code s x) else none

theorem read_distance_eq {s : State} {c : Cursor} (m : Matches s c) (x : ℕ) :
    readDistance c s.recent.reverse x = localRead distance s x := by
  cases x with
  | zero => simp [readDistance, localRead, Accepts, Allows, guess, token, m.limit]
  | succ n =>
    simp only [readDistance, localRead]
    have hacc := repeat_distance m.full n
    by_cases valid : n < c.time
    · rw [if_pos valid, List.getElem?_reverse' (j:=n) (by have := m.time; omega)]
      cases hx : s.recent[n]? with
      | none =>
        have bad : ¬ Accepts distance s (n+1) := by rw [hacc]; simp [hx]
        simp [bad]
      | some a =>
        have lt := (m.full a).1 (List.mem_of_getElem? hx)
        have rel := m.latest a lt
        have eq : c.last a = c.time - (n+1) ↔ s.recent.idxOf a = n := by omega
        have yes : Accepts distance s (n+1) ↔ c.last a = c.time - (n+1) := by
          rw [hacc, eq]
          simp [hx]
        by_cases b : c.last a = c.time - (n+1)
        · simp [b, yes.mpr b, guess, hx]
        · simp [b, mt yes.mp b]
    · rw [if_neg valid]
      have hx := List.getElem?_eq_none (l:=s.recent) (i:=n) (by have := m.time; omega)
      have bad : ¬ Accepts distance s (n+1) := by rw [hacc]; simp [hx]
      simp [bad]

theorem read_difference_eq {s : State} {c : Cursor} (m : Matches s c) (x : ℕ) :
    readDifference c x = localRead difference s x := by
  cases x with
  | zero => simp [readDifference, localRead, Accepts, Allows, guess, token, m.limit]
  | succ n =>
    simp only [readDifference, localRead, guess, m.previous, m.limit]
    by_cases h : Accepts difference s (n+1)
    · rw [if_pos h, if_pos ((repeat_difference m.full n).mp h)]
    · rw [if_neg h, if_neg (mt (repeat_difference m.full n).mpr h)]

noncomputable def other : Alphabet → Alphabet
  | distance => difference
  | difference => distance

noncomputable def writeLabel (code : Alphabet) (c : Cursor) (a : ℕ) :=
  if a = c.limit then 0 else
    match code with
    | distance => c.time - c.last a
    | difference => zig ((a : ℤ) - c.previous - 1) + 1

theorem write_label_eq {s : State} {c : Cursor} (m : Matches s c)
    (code : Alphabet) {a : ℕ} (h : Allows s a) :
    writeLabel code c a = token code s a := by
  rcases h with ha | ⟨hl, _⟩
  · simp [writeLabel, token, m.limit, ha]
  · have := m.latest a hl
    cases code
    · simp only [writeLabel, token, m.limit, if_neg hl.ne]
      omega
    · simp only [writeLabel, token, m.limit, if_neg hl.ne, m.previous]

noncomputable def keepHistory (src : Alphabet) (h : List ℕ) (a : ℕ) :=
  match src with
  | distance => h ++ [a]
  | difference => []

noncomputable def fast (src : Alphabet) (c : Cursor) (h : List ℕ) : List ℕ → Option (List ℕ)
  | [] => some []
  | x :: xs =>
    match readLabel src c h x with
    | none => none
    | some a =>
      (fast src (update c a) (keepHistory src h a) xs).map
        (fun ys => writeLabel (other src) c a :: ys)

theorem fast_refines (src : Alphabet) {s : State} {c : Cursor} {h : List ℕ}
    (m : Matches s c) (history : src = distance → h = s.recent.reverse) (xs : List ℕ) :
    fast src c h xs = convert src (other src) s xs := by
  induction xs generalizing c s h with
  | nil => rfl
  | cons x xs ih =>
    have e : readLabel src c h x = localRead src s x := by
      cases src with
      | distance =>
        rw [history rfl]
        exact read_distance_eq m x
      | difference => exact read_difference_eq m x
    simp only [fast, e, localRead, convert]
    by_cases ok : Accepts src s x
    · let a := guess src s x
      have hh : src = distance → keepHistory src h a = (push s a).recent.reverse := by
        intro he
        simp [history he, he, keepHistory, push]
      have r := ih (updated_match m ok.1) hh
      dsimp only [a] at r
      simp only [if_pos ok, r, write_label_eq m (other src) ok.1]
    · simp only [if_neg ok]

theorem table_inverse (xs ys : List ℕ) :
    fast distance empty [] xs = some ys ↔ fast difference empty [] ys = some xs := by
  rw [fast_refines distance initial_match (by intro; rfl),
      fast_refines difference initial_match (by intro; contradiction)]
  exact reversible distance difference start xs ys

theorem nonlatest_rejected : fast distance empty [] [0,1,2] = none := by decide

theorem first_example : fast distance empty [] [0,1,1] = some [0,2,2] := by decide

/-! The second size condition below is automatic for reachable states.
It is an invariant, not an assertion that every full state is reachable. -/

theorem next_bound {s : State} {a : ℕ} (size : s.fresh ≤ s.recent.length) :
    (push s a).fresh ≤ (push s a).recent.length := by
  simp only [push, List.length_cons]
  split <;> omega

theorem token_bound {s : State} {a : ℕ} (f : Full s) (size : s.fresh ≤ s.recent.length)
    (ok : Allows s a) (code : Alphabet) : token code s a ≤ 2 * s.recent.length := by
  rcases ok with ha | ⟨hl, hm⟩
  · simp [token, ha]
  · have hj : s.recent.idxOf a < s.recent.length := List.idxOf_lt_length_iff.mpr hm
    have hh : s.recent.headD 0 < s.fresh := by
      have h : s.recent.headD 0 ∈ s.recent := by
        cases e : s.recent with
        | nil => simp [e] at hm
        | cons b ys => simp
      exact (f _).mp h
    cases code
    · simp only [token, if_neg hl.ne]
      omega
    · simp only [token, if_neg hl.ne, zig]
      split <;> omega

noncomputable def Fits (pos : ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => x ≤ 2 * pos ∧ Fits (pos+1) xs

theorem fits_both {src dst : Alphabet} {s : State} {xs ys : List ℕ}
    (f : Full s) (size : s.fresh ≤ s.recent.length)
    (h : convert src dst s xs = some ys) :
    xs.length = ys.length ∧ Fits s.recent.length xs ∧ Fits s.recent.length ys := by
  induction xs generalizing s ys with
  | nil =>
    simp [convert] at h
    simp [h, Fits]
  | cons x xs ih =>
    by_cases ok : Accepts src s x
    · simp only [convert, if_pos ok] at h
      cases he : convert src dst (push s (guess src s x)) xs with
      | none => simp [he] at h
      | some zs =>
        rw [he] at h
        have h : token dst s (guess src s x) :: zs = ys := Option.some.inj h
        rw [← h]
        have bound := token_bound f size ok.1 src
        rw [ok.2] at bound
        obtain ⟨n, xs', zs'⟩ := ih (full_push f ok.1) (next_bound size) he
        simp only [Fits, List.length_cons, n]
        exact ⟨True.intro, ⟨bound, xs'⟩, token_bound f size ok.1 dst, zs'⟩
    · simp [convert, ok] at h

theorem short_tokens {i : ℕ} {xs : List ℕ} (h : Fits i xs)
    (small : i + xs.length ≤ 710000) : ∀ x ∈ xs, x < 128 ^ 3 := by
  induction xs generalizing i with
  | nil => simp
  | cons y ys ih =>
    rw [Fits] at h
    simp only [List.length_cons] at small
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · omega
    · exact ih h.2 (by omega) x e

/-! The canonical base-128 code restricted to the proved range.
The list elements here are natural numbers representing bytes. -/

noncomputable def put3 (x : ℕ) : List ℕ :=
  if x < 128 then [x]
  else if x < 16384 then [x % 128 + 128, x / 128]
  else [x % 128 + 128, (x / 128) % 128 + 128, x / 16384]

noncomputable def take3 : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | a :: xs =>
    if a < 128 then some (a,xs)
    else match xs with
      | [] => none
      | b :: ys =>
        if b < 128 then some (a - 128 + 128 * b, ys)
        else match ys with
          | [] => none
          | c :: zs => some (a - 128 + 128 * (b-128) + 16384 * c, zs)

theorem put_size (x : ℕ) (h : x < 128 ^ 3) :
    (put3 x).length ≤ 3 ∧ ∀ b ∈ put3 x, b < 256 := by
  unfold put3
  split_ifs <;> simp only [List.length_cons, List.length_nil, List.mem_cons,
    List.not_mem_nil, or_false] <;> constructor <;> first | decide | (intro b hb; omega)

theorem take_put (x : ℕ) (h : x < 128 ^ 3) (tail : List ℕ) :
    take3 (put3 x ++ tail) = some (x,tail) := by
  unfold put3
  split_ifs <;> simp only [List.cons_append, List.nil_append, take3]
  all_goals split_ifs <;> first | rfl | omega | (congr 2; omega)

noncomputable def emit : List ℕ → List ℕ
  | [] => []
  | x :: xs => put3 x ++ emit xs

noncomputable def parse : ℕ → List ℕ → Option (List ℕ)
  | _, [] => some []
  | 0, _ :: _ => none
  | n+1, a :: bs =>
    match take3 (a :: bs) with
    | none => none
    | some (x,tail) => (parse n tail).map (fun xs => x :: xs)

theorem parse_emit (xs : List ℕ) (n : ℕ) (h : xs.length ≤ n)
    (u : ∀ x ∈ xs, x < 128 ^ 3) : parse n (emit xs) = some xs := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have get := take_put x (u x (by simp)) (emit xs)
      have rest := ih n (by simpa using h) (fun y hy => u y (by simp [hy]))
      rw [emit]
      cases he : put3 x ++ emit xs with
      | nil => rw [he] at get; contradiction
      | cons a bs =>
        rw [he] at get
        rw [parse, get]
        simp only [rest]
        rfl

theorem packed_reversal {xs ys : List ℕ} (size : xs.length ≤ 710000)
    (h : fast distance empty [] xs = some ys) :
    fast difference empty [] ys = some xs ∧
    parse 710000 (emit xs) = some xs ∧ parse 710000 (emit ys) = some ys := by
  have inv := (table_inverse xs ys).mp h
  rw [fast_refines distance initial_match (by intro; rfl)] at h
  obtain ⟨len, xin, yin⟩ := fits_both full_start (by decide) h
  have sy := len ▸ size
  exact ⟨inv, parse_emit xs 710000 size (short_tokens xin (by simpa [start] using size)),
    parse_emit ys 710000 sy (short_tokens yin (by simpa [start] using sy))⟩

/-! The parser above is a left inverse on generated streams. A strict reader
also tests canonicality by re-emission and checks the length and value bounds.
The value bound does not discard any legal stream in either alphabet. -/

noncomputable def strict (bs : List ℕ) : Option (List ℕ) :=
  match parse 710000 bs with
  | none => none
  | some xs =>
    if xs.length ≤ 710000 ∧ (∀ x ∈ xs, x < 128 ^ 3) ∧ emit xs = bs then
      some xs
    else none

theorem strict_iff (bs xs : List ℕ) :
    strict bs = some xs ↔
      xs.length ≤ 710000 ∧ (∀ x ∈ xs, x < 128 ^ 3) ∧ emit xs = bs := by
  constructor
  · intro h
    unfold strict at h
    cases hp : parse 710000 bs with
    | none => rw [hp] at h; contradiction
    | some ys =>
      rw [hp] at h
      dsimp only at h
      split at h
      · next ok => exact Option.some.inj h ▸ ok
      · contradiction
  · rintro ⟨len, short, rfl⟩
    rw [strict, parse_emit xs 710000 len short]
    exact if_pos ⟨len, short, rfl⟩

theorem emit_bound (xs : List ℕ) (u : ∀ x ∈ xs, x < 128 ^ 3) :
    (emit xs).length ≤ 3 * xs.length ∧ ∀ b ∈ emit xs, b < 256 := by
  induction xs with
  | nil => simp [emit]
  | cons x xs ih =>
    obtain ⟨len, ok⟩ := put_size x (u x (by simp))
    obtain ⟨tl, rest⟩ := ih (fun y hy => u y (by simp [hy]))
    simp only [emit, List.length_append, List.length_cons, List.mem_append]
    exact ⟨by omega, fun b hb => hb.elim (ok b) (rest b)⟩

theorem strict_bytes {bs xs : List ℕ} (h : strict bs = some xs) :
    bs.length ≤ 2130000 ∧ ∀ b ∈ bs, b < 256 := by
  obtain ⟨n, u, rfl⟩ := (strict_iff bs xs).mp h
  obtain ⟨size, ok⟩ := emit_bound xs u
  exact ⟨by omega, ok⟩

noncomputable def transcode (src : Alphabet) (bs : List ℕ) : Option (List ℕ) :=
  (strict bs).bind (fun xs => (fast src empty [] xs).map emit)

theorem transcode_iff (src : Alphabet) (bs cs : List ℕ) :
    transcode src bs = some cs ↔
      ∃ xs ys, strict bs = some xs ∧ fast src empty [] xs = some ys ∧ strict cs = some ys := by
  constructor
  · intro h
    unfold transcode at h
    cases hx : strict bs with
    | none => simp [hx] at h
    | some xs =>
      cases hc : fast src empty [] xs with
      | none => simp [hx, hc] at h
      | some ys =>
        refine ⟨xs, ys, rfl, hc, (strict_iff cs ys).mpr ?_⟩
        rw [hx] at h
        change (fast src empty [] xs).map emit = some cs at h
        rw [hc] at h
        have out : emit ys = cs := Option.some.inj h
        rw [fast_refines src initial_match (by intro; rfl)] at hc
        obtain ⟨len, _, fy⟩ := fits_both full_start (by decide) hc
        have ly : ys.length ≤ 710000 := len ▸ ((strict_iff bs xs).mp hx).1
        exact ⟨ly, short_tokens fy (by simpa [start] using ly), out⟩
  · rintro ⟨xs, ys, hx, hc, hy⟩
    simp [transcode, hx, hc, ((strict_iff cs ys).mp hy).2.2]

theorem byte_inverse (bs cs : List ℕ) :
    transcode distance bs = some cs ↔ transcode difference cs = some bs := by
  rw [transcode_iff, transcode_iff]
  constructor
  · rintro ⟨xs, ys, hx, h, hy⟩
    exact ⟨ys, xs, hy, (table_inverse xs ys).mp h, hx⟩
  · rintro ⟨ys, xs, hy, h, hx⟩
    exact ⟨xs, ys, hx, (table_inverse xs ys).mpr h, hy⟩

theorem rejects_overlong : strict [128, 0] = none := by decide
theorem rejects_truncated : strict [128, 128, 128] = none := by decide

end Occurrence

/-!
Cost of allowing arbitrary previous occurrences, conditional on one fixed
label word. Word and distance lists below run newest first. At a first
occurrence the only distance is 0. Otherwise each earlier occurrence with
equal label is an admissible target. This individual-column model has no
other constraints from the file or the policy.
-/
namespace Ambiguity

noncomputable def succEmb : ℕ ↪ ℕ := ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩

noncomputable def hits (a : ℕ) : List ℕ → Finset ℕ
  | [] => ∅
  | b :: w =>
    let tail := (hits a w).map succEmb
    if b = a then insert 0 tail else tail

theorem succ_mem (i : ℕ) (s : Finset ℕ) :
    i+1 ∈ s.map succEmb ↔ i ∈ s := by
  simp [Finset.mem_map, succEmb]

theorem zero_absent (s : Finset ℕ) : 0 ∉ s.map succEmb := by
  simp [Finset.mem_map, succEmb]

theorem hits_iff (a : ℕ) (w : List ℕ) (i : ℕ) :
    i ∈ hits a w ↔ w[i]? = some a := by
  induction w generalizing i with
  | nil => simp [hits]
  | cons b w ih =>
    cases i with
    | zero => by_cases h : b = a <;> simp [hits, h, succEmb]
    | succ i => by_cases h : b = a <;> simp [hits, h, succEmb, ih]

theorem hits_card (a : ℕ) (w : List ℕ) :
    (hits a w).card = w.count a := by
  induction w with
  | nil => simp [hits]
  | cons b w ih =>
    by_cases h : b = a
    · simp [hits, h, Finset.card_insert_of_not_mem (zero_absent _), ih]
    · simp [hits, h, List.count_cons, ih]

noncomputable def choices (a : ℕ) (w : List ℕ) : Finset ℕ :=
  if a ∈ w then (hits a w).map succEmb else {0}

theorem fresh (a : ℕ) (w : List ℕ) : 0 ∈ choices a w ↔ a ∉ w := by
  by_cases h : a ∈ w <;> simp [choices, h, succEmb]

theorem previous (a : ℕ) (w : List ℕ) (i : ℕ) :
    i+1 ∈ choices a w ↔ w[i]? = some a := by
  by_cases h : a ∈ w
  · simp [choices, h, succEmb, hits_iff]
  · have ne : w[i]? ≠ some a := by
      intro hx
      exact h (List.mem_of_getElem? hx)
    simp [choices, h, ne]

theorem choices_card (a : ℕ) (w : List ℕ) :
    (choices a w).card = max 1 (w.count a) := by
  by_cases h : a ∈ w
  · simp [choices, h, hits_card, max_eq_right (show 1 ≤ w.count a from List.count_pos_iff.mpr h)]
  · simp [choices, h, List.count_eq_zero.mpr h]

noncomputable def consEmb : ℕ × List ℕ ↪ List ℕ :=
  ⟨fun p => p.1 :: p.2, by
    rintro ⟨i,l⟩ ⟨j,r⟩ h
    simpa using h⟩

noncomputable def spellings : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | a :: w => ((choices a w) ×ˢ (spellings w)).map consEmb

theorem cons_iff (i a : ℕ) (d w : List ℕ) :
    i :: d ∈ spellings (a :: w) ↔ i ∈ choices a w ∧ d ∈ spellings w := by
  simp [spellings, Finset.mem_map, consEmb]

theorem step (a : ℕ) (w : List ℕ) :
    (spellings (a :: w)).card = max 1 (w.count a) * (spellings w).card := by
  simp [spellings, Finset.card_product, choices_card]

noncomputable def factor (w : List ℕ) (a : ℕ) := (w.count a - 1).factorial

theorem factor_succ (a : ℕ) (w : List ℕ) :
    factor (a :: w) a = max 1 (w.count a) * factor w a := by
  simp only [factor, List.count_cons_self, Nat.add_sub_cancel]
  cases w.count a with
  | zero => decide
  | succ n => rw [Nat.factorial_succ, Nat.add_sub_cancel, max_eq_right (by omega)]

theorem factor_else {a b : ℕ} (h : b ≠ a) (w : List ℕ) :
    factor (a :: w) b = factor w b := by
  simp [factor, List.count_cons, Ne.symm h]

theorem over_labels (w : List ℕ) (s : Finset ℕ) (hw : ∀ a ∈ w, a ∈ s) :
    (spellings w).card = ∏ a ∈ s, factor w a := by
  induction w with
  | nil => simp [spellings, factor]
  | cons a w ih =>
    have h : a ∈ s := hw a (by simp)
    rw [step, ih (fun b hb => hw b (by simp [hb])),
        ← Finset.mul_prod_erase s (factor w) h,
        ← Finset.mul_prod_erase s (factor (a :: w)) h, factor_succ, mul_assoc]
    have same : ∏ b ∈ s.erase a, factor (a :: w) b = ∏ b ∈ s.erase a, factor w b :=
      Finset.prod_congr rfl fun b hb => factor_else (Finset.mem_erase.mp hb).1 w
    rw [same]

theorem multiplicity (w : List ℕ) :
    (spellings w).card = ∏ a ∈ w.toFinset, (w.count a - 1).factorial :=
  over_labels w w.toFinset (fun _ h => List.mem_toFinset.mpr h)

theorem side_code (w : List ℕ) (bits : ℕ) :
    Nonempty (↥(spellings w) ↪ Fin (2 ^ bits)) ↔
      (∏ a ∈ w.toFinset, (w.count a - 1).factorial) ≤ 2 ^ bits := by
  rw [← multiplicity]
  constructor
  · rintro ⟨f⟩
    simpa using Fintype.card_le_of_injective f f.injective
  · intro h
    exact Function.Embedding.nonempty_of_card_le (by simpa using h)

noncomputable def nearest : List ℕ → List ℕ
  | [] => []
  | a :: w => (if a ∈ w then w.idxOf a + 1 else 0) :: nearest w

theorem nearest_mem (w : List ℕ) : nearest w ∈ spellings w := by
  induction w with
  | nil => simp [nearest, spellings]
  | cons a w ih =>
    rw [nearest, cons_iff]
    refine ⟨?_,ih⟩
    by_cases h : a ∈ w
    · rw [if_pos h, previous]
      exact List.getElem?_idxOf h
    · rw [if_neg h, fresh]
      exact h

theorem first_index {i a : ℕ} {w : List ℕ} (h : w[i]? = some a) :
    w.idxOf a ≤ i := by
  induction w generalizing i with
  | nil => simp at h
  | cons b w ih =>
    by_cases e : b = a
    · simp [e]
    cases i with
    | zero => simp [e] at h
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [List.idxOf_cons_ne w e]
      exact Nat.succ_le_succ (ih h)

theorem closest (a : ℕ) (w : List ℕ) (i : ℕ) (h : i ∈ choices a w) :
    (if a ∈ w then w.idxOf a + 1 else 0) ≤ i := by
  cases i with
  | zero => simp [(fresh a w).mp h]
  | succ i =>
    have get := (previous a w i).mp h
    rw [if_pos (List.mem_of_getElem? get)]
    exact Nat.succ_le_succ (first_index get)

theorem unique_iff (w : List ℕ) :
    (spellings w).card = 1 ↔ ∀ a, w.count a ≤ 2 := by
  induction w with
  | nil => simp [spellings]
  | cons a w ih =>
    have pair (x y : ℕ) : x * y = 1 ↔ x = 1 ∧ y = 1 := by
      constructor
      · intro h
        exact ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    rw [step, pair, ih]
    constructor
    · rintro ⟨le, few⟩ b
      by_cases e : a = b
      · subst b
        rw [List.count_cons_self]
        omega
      · simpa [List.count_cons, e] using few b
    · intro few
      constructor
      · have hb := few a
        rw [List.count_cons_self] at hb
        omega
      · intro b
        have hb := few b
        rw [List.count_cons] at hb
        omega

theorem sole_iff (w : List ℕ) :
    spellings w = {nearest w} ↔ ∀ a, w.count a ≤ 2 := by
  rw [← unique_iff]
  constructor
  · intro h
    simp [h]
  · intro h
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
    have e : nearest w = v := Finset.mem_singleton.mp (hv ▸ nearest_mem w)
    exact hv.trans (by rw [e])

/-! The decoder gives names to fresh labels in order of appearance.
The counting lemmas permit arbitrary names, the next equivalence fixes
exactly the canonical representative. -/

noncomputable def Canonical : List ℕ → Prop
  | [] => True
  | a :: w => Canonical w ∧ (a ∉ w → a = w.toFinset.card)

theorem label_lt {w : List ℕ} (h : Canonical w) (a : ℕ) (ha : a ∈ w) :
    a < w.toFinset.card := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    rw [Canonical] at h
    rw [List.toFinset_cons]
    by_cases hb : b ∈ w
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hb)]
      apply ih h.1
      rcases List.mem_cons.mp ha with e | e
      · exact e.symm ▸ hb
      · exact e
    · rw [Finset.card_insert_of_not_mem (by simpa using hb)]
      rcases List.mem_cons.mp ha with e | e
      · rw [e, h.2 hb]
        omega
      · exact Nat.lt_succ_of_lt (ih h.1 e)

noncomputable def decode : List ℕ → Option (List ℕ)
  | [] => some []
  | 0 :: d => (decode d).map (fun w => w.toFinset.card :: w)
  | (i+1) :: d => (decode d).bind (fun w => w[i]?.map (fun a => a :: w))

theorem decode_zero (a : ℕ) (d w : List ℕ) :
    decode (0 :: d) = some (a :: w) ↔ decode d = some w ∧ a = w.toFinset.card := by
  cases h : decode d with
  | none => simp [decode, h]
  | some v =>
    simp only [decode, h, Option.map_some, Option.some.injEq, List.cons.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      rfl

theorem decode_pos (i a : ℕ) (d w : List ℕ) :
    decode ((i+1) :: d) = some (a :: w) ↔ decode d = some w ∧ w[i]? = some a := by
  cases h : decode d with
  | none => simp [decode, h]
  | some v =>
    rw [decode, h]
    change v[i]?.map (fun x => x :: v) = some (a :: w) ↔ _
    by_cases e : v = w
    · subst v
      cases w[i]? <;> simp
    · cases v[i]? <;> simp [e]

theorem decoder_fibre (d w : List ℕ) :
    decode d = some w ↔ Canonical w ∧ d ∈ spellings w := by
  induction d generalizing w with
  | nil =>
    cases w <;> simp [decode, spellings, Canonical, Finset.mem_map, consEmb]
  | cons i d ih =>
    cases w with
    | nil =>
      cases i with
      | zero => cases h : decode d <;> simp [decode, h, spellings]
      | succ i =>
        cases h : decode d with
        | none => simp [decode, h, spellings]
        | some v => cases hx : v[i]? <;> simp [decode, h, hx, spellings]
    | cons a w =>
      rw [Canonical, cons_iff]
      cases i with
      | zero =>
        rw [decode_zero, ih, fresh]
        constructor
        · rintro ⟨⟨hc,hd⟩,e⟩
          refine ⟨⟨hc,fun _ => e⟩, fun ha => ?_, hd⟩
          exact (label_lt hc a ha).ne e
        · rintro ⟨⟨hc,eq⟩,hn,hd⟩
          exact ⟨⟨hc,hd⟩,eq hn⟩
      | succ i =>
        rw [decode_pos, ih, previous]
        constructor
        · rintro ⟨⟨hc,hd⟩,eq⟩
          exact ⟨⟨hc,fun h => False.elim (h (List.mem_of_getElem? eq))⟩, eq, hd⟩
        · rintro ⟨⟨hc,_⟩,eq,hd⟩
          exact ⟨⟨hc,hd⟩,eq⟩

/-! Give the receiver the shortest total length. Every component
already has its smallest possible cost, so no saving elsewhere can pay
for a more expensive pointer. The statement works for any common
nondecreasing cost, including the three-byte varint width below. -/

noncomputable def fee (g : ℕ → ℕ) (d : List ℕ) := (d.map g).sum

noncomputable def best (a : ℕ) (w : List ℕ) := if a ∈ w then w.idxOf a + 1 else 0

noncomputable def band (g : ℕ → ℕ) (a : ℕ) (w : List ℕ) :=
  (choices a w).filter fun i => g i = g (best a w)

noncomputable def cheapest (g : ℕ → ℕ) (w : List ℕ) :=
  (spellings w).filter fun d => fee g d = fee g (nearest w)

noncomputable def ways (g : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: w => (band g a w).card * ways g w

theorem fee_cons (g : ℕ → ℕ) (i : ℕ) (d : List ℕ) : fee g (i :: d) = g i + fee g d := by
  simp [fee]

theorem nil_absent (a : ℕ) (w : List ℕ) : [] ∉ spellings (a :: w) := by
  simp [spellings, Finset.mem_map, consEmb]

theorem cheapest_bound {g : ℕ → ℕ} (mono : Monotone g) (w d : List ℕ)
    (h : d ∈ spellings w) : fee g (nearest w) ≤ fee g d := by
  induction w generalizing d with
  | nil => simp [spellings] at h; simp [h,nearest]
  | cons a w ih =>
    cases d with
    | nil => exact False.elim (nil_absent a w h)
    | cons i d =>
      obtain ⟨hi,hd⟩ := (cons_iff i a d w).mp h
      rw [nearest, fee_cons, fee_cons]
      exact Nat.add_le_add (mono (closest a w i hi)) (ih d hd)

theorem same_cost {g : ℕ → ℕ} (mono : Monotone g) (i a : ℕ) (d w : List ℕ) :
    i :: d ∈ cheapest g (a :: w) ↔ i ∈ band g a w ∧ d ∈ cheapest g w := by
  simp only [cheapest, band, Finset.mem_filter, cons_iff, fee_cons, nearest, best]
  constructor
  · rintro ⟨⟨hi,hd⟩,e⟩
    have := mono (closest a w i hi)
    have := cheapest_bound mono w d hd
    exact ⟨⟨hi,by omega⟩,hd,by omega⟩
  · rintro ⟨⟨hi,e⟩,hd,eq⟩
    exact ⟨⟨hi,hd⟩,congrArg₂ Nat.add e eq⟩

theorem cheapest_set {g : ℕ → ℕ} (mono : Monotone g) (a : ℕ) (w : List ℕ) :
    cheapest g (a :: w) = ((band g a w) ×ˢ (cheapest g w)).map consEmb := by
  ext d
  cases d with
  | nil => simp [cheapest, nil_absent, Finset.mem_map, consEmb]
  | cons i d => rw [same_cost mono]; simp [Finset.mem_map, consEmb]

theorem cheapest_card {g : ℕ → ℕ} (mono : Monotone g) (w : List ℕ) :
    (cheapest g w).card = ways g w := by
  induction w with
  | nil =>
    have e : cheapest g [] = {[]} := by
      ext d
      simp only [cheapest, Finset.mem_filter, spellings, nearest, Finset.mem_singleton]
      exact ⟨And.left,fun h => ⟨h,by rw [h]⟩⟩
    rw [e,Finset.card_singleton,ways]
  | cons a w ih => rw [cheapest_set mono, Finset.card_map, Finset.card_product, ih, ways]

noncomputable def width (d : ℕ) : ℕ := if d < 128 then 1 else if d < 16384 then 2 else 3

theorem width_mono : Monotone width := by
  intro i j h
  unfold width
  split_ifs <;> omega

theorem min_bytes_code (w : List ℕ) (bits : ℕ) :
    Nonempty (↥(cheapest width w) ↪ Fin (2 ^ bits)) ↔ ways width w ≤ 2 ^ bits := by
  rw [← cheapest_card width_mono]
  constructor
  · rintro ⟨f⟩
    simpa using Fintype.card_le_of_injective f f.injective
  · intro h
    exact Function.Embedding.nonempty_of_card_le (by simpa using h)

theorem width_choices (i a : ℕ) (w : List ℕ) (len : w.length < 128 ^ 3) :
    i ∈ band width a w ↔ i ∈ choices a w ∧ i < 128 ^ width (best a w) := by
  rw [band, Finset.mem_filter]
  refine and_congr_right (fun hi => ?_)
  have hb : best a w ≤ i := closest a w i hi
  have small : i < 128 ^ 3 := by
    cases i with
    | zero => decide
    | succ i =>
      obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp ((previous a w i).mp hi)
      omega
  unfold width
  split_ifs <;> omega

theorem spelling_range (w d : List ℕ) (h : d ∈ spellings w) :
    d.length = w.length ∧ ∀ x ∈ d, x < w.length := by
  induction w generalizing d with
  | nil => simp [spellings] at h; simp [h]
  | cons a w ih =>
    cases d with
    | nil => exact False.elim (nil_absent a w h)
    | cons i d =>
      obtain ⟨hi,hd⟩ := (cons_iff i a d w).mp h
      obtain ⟨l,r⟩ := ih d hd
      simp only [List.length_cons, l, List.mem_cons]
      refine ⟨True.intro, ?_⟩
      intro x hx
      rcases hx with e | e
      · subst x
        cases i with
        | zero => omega
        | succ i =>
          obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.mp ((previous a w i).mp hi)
          omega
      · exact Nat.lt_succ_of_lt (r x e)

end Ambiguity

/-! The distance word is stored in newest-first order by Ambiguity.
Occurrence reads the same data in chronological order. We identify the
exact domain of the strict byte conversion and the costs of both families
of ordinary distance streams, before any XZ compression. -/
namespace Link

open Ambiguity Occurrence Occurrence.Alphabet

noncomputable def past (w : List ℕ) : State := ⟨w, w.toFinset.card⟩

theorem label_ok {a : ℕ} {w : List ℕ} (h : Canonical w) :
    Allows (past w) a ↔ Canonical (a :: w) := by
  rw [Canonical]
  constructor
  · intro ok
    refine ⟨h,fun hn => ?_⟩
    exact ok.elim (fun e => e) (fun k => False.elim (hn k.2))
  · intro ok
    by_cases ha : a ∈ w
    · exact Or.inr ⟨label_lt h _ ha,ha⟩
    · exact Or.inl (ok.2 ha)

theorem advance {a : ℕ} {w : List ℕ} (h : Canonical (a :: w)) :
    push (past w) a = past (a :: w) ∧ token distance (past w) a = best a w := by
  rw [Canonical] at h
  by_cases ha : a ∈ w
  · have ne := (label_lt h.1 a ha).ne
    simp [push, past, token, best, ha, ne, Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
  · have eq := h.2 ha
    simp only [push, past, token, best, eq, if_pos rfl, List.toFinset_cons]
    have hn : w.toFinset.card ∉ w := eq ▸ ha
    simp [hn, Finset.card_insert_of_not_mem (show w.toFinset.card ∉ w.toFinset by simpa using hn)]

noncomputable def Works (s : State) (xs : List ℕ) : Prop :=
  ∃ ys, convert distance difference s xs = some ys

theorem works_cons (s : State) (x : ℕ) (xs : List ℕ) :
    Works s (x :: xs) ↔
      ∃ a, Allows s a ∧ token distance s a = x ∧ Works (push s a) xs := by
  constructor
  · rintro ⟨ys,he⟩
    by_cases ok : Accepts distance s x
    · refine ⟨guess distance s x, ok.1, ok.2, ?_⟩
      cases h : convert distance difference (push s (guess distance s x)) xs with
      | none => simp [convert,ok,h] at he
      | some zs => exact ⟨zs,h⟩
    · simp [convert,ok] at he
  · rintro ⟨a,ok,rfl,ys,h⟩
    refine ⟨token difference s a :: ys,?_⟩
    simp [convert, accepts_token distance s a ok, guess_token distance s a ok,h]

theorem reads_nearest (w : List ℕ) (h : Canonical w) (r : List ℕ) :
    Works start ((nearest w).reverse ++ r) ↔ Works (past w) r := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    have ok := (label_ok (show Canonical w from (show Canonical w ∧ _ by
        simpa only [Canonical] using h).1)).mpr h
    obtain ⟨st, tk⟩ := advance h
    rw [Canonical] at h
    rw [nearest, List.reverse_cons, List.append_assoc, ih h.1]
    change Works (past w) (best a w :: r) ↔ _
    rw [works_cons]
    constructor
    · rintro ⟨b,hb,hx,hr⟩
      have e : b = a := by
        rw [← guess_token distance _ b hb, hx, ← tk, guess_token distance _ a ok]
      rwa [e, st] at hr
    · exact fun hr => ⟨a,ok,tk,by rwa [st]⟩

theorem only_nearest (d r : List ℕ) (h : Works start (d.reverse ++ r)) :
    ∃ w, Canonical w ∧ nearest w = d ∧ Works (past w) r := by
  induction d generalizing r with
  | nil => exact ⟨[],True.intro,rfl,h⟩
  | cons i d ih =>
    rw [List.reverse_cons, List.append_assoc] at h
    obtain ⟨w,hw,eq,rest⟩ := ih (i :: r) h
    obtain ⟨a,ok,tk,step⟩ := (works_cons (past w) i r).mp rest
    have hc := (label_ok hw).mp ok
    obtain ⟨st,b⟩ := advance hc
    refine ⟨a :: w,hc,?_,by rwa [← st]⟩
    change best a w :: nearest w = i :: d
    rw [← b,tk,eq]

theorem distance_domain (d : List ℕ) :
    (∃ ys, fast distance empty [] d.reverse = some ys) ↔
      ∃ w, Canonical w ∧ nearest w = d := by
  have he := fast_refines distance (h:=[]) initial_match (by intro; rfl) d.reverse
  simp only [he]
  change Works start d.reverse ↔ _
  constructor
  · intro h
    obtain ⟨w,hc,e,_⟩ := only_nearest d [] (by simpa using h)
    exact ⟨w,hc,e⟩
  · rintro ⟨w,hc,rfl⟩
    simpa using (reads_nearest w hc []).mpr ⟨[],rfl⟩

noncomputable def wire (d : List ℕ) := emit d.reverse

theorem token_length (x : ℕ) : (put3 x).length = width x := by
  unfold put3 width
  split_ifs <;> rfl

theorem emit_length (d : List ℕ) : (emit d).length = fee width d := by
  induction d with
  | nil => rfl
  | cons i d ih => rw [emit, List.length_append, token_length, ih, fee_cons]

theorem wire_length (d : List ℕ) : (wire d).length = fee width d := by
  rw [wire, emit_length]
  simp [fee]

theorem wire_strict {w d : List ℕ} (size : w.length ≤ 710000)
    (h : d ∈ spellings w) : strict (wire d) = some d.reverse := by
  obtain ⟨len,range⟩ := spelling_range w d h
  refine (strict_iff _ _).mpr ⟨by simpa [len] using size,?_,rfl⟩
  intro x hx
  have := range x (by simpa using hx)
  omega

theorem byte_domain (bs : List ℕ) :
    (∃ cs, transcode distance bs = some cs) ↔
      ∃ w, Canonical w ∧ w.length ≤ 710000 ∧ wire (nearest w) = bs := by
  constructor
  · rintro ⟨cs,h⟩
    obtain ⟨xs,ys,rd,ok,_⟩ := (transcode_iff distance bs cs).mp h
    obtain ⟨w,hw,e⟩ := (distance_domain xs.reverse).mp ⟨ys,by simpa using ok⟩
    obtain ⟨len,_,eq⟩ := (strict_iff bs xs).mp rd
    have l := (spelling_range _ _ (nearest_mem w)).1
    rw [e, List.length_reverse] at l
    exact ⟨w,hw,l ▸ len,by simpa [wire,e] using eq⟩
  · rintro ⟨w,hw,len,rfl⟩
    obtain ⟨ys,h⟩ := (distance_domain (nearest w)).mpr ⟨w,hw,rfl⟩
    exact ⟨emit ys,by simp [transcode,wire_strict len (nearest_mem w),h]⟩

noncomputable def shortest (w : List ℕ) : Finset (List ℕ) :=
  ((spellings w).filter fun d => (wire d).length = (wire (nearest w)).length).image wire

theorem shortest_eq (w : List ℕ) : shortest w = (cheapest width w).image wire := by
  simp only [shortest, cheapest, wire_length]

theorem shortest_card {w : List ℕ} (size : w.length ≤ 710000) :
    (shortest w).card = ways width w := by
  rw [shortest_eq, ← cheapest_card width_mono]
  apply Finset.card_image_iff.mpr
  intro x hx y hy eq
  have a := wire_strict size (show x ∈ spellings w from (Finset.mem_filter.mp hx).1)
  have b := wire_strict size (show y ∈ spellings w from (Finset.mem_filter.mp hy).1)
  rw [eq,b] at a
  simpa using congrArg List.reverse (Option.some.inj a).symm

theorem shortest_code {w : List ℕ} (size : w.length ≤ 710000) (bits : ℕ) :
    Nonempty (↥(shortest w) ↪ Fin (2 ^ bits)) ↔ ways width w ≤ 2 ^ bits := by
  rw [← shortest_card size]
  constructor
  · rintro ⟨f⟩
    simpa using Fintype.card_le_of_injective f f.injective
  · intro h
    exact Function.Embedding.nonempty_of_card_le (by simpa using h)

noncomputable def byteSpellings (w : List ℕ) := (spellings w).image wire

noncomputable def readWord (bs : List ℕ) :=
  (strict bs).bind (fun xs => decode xs.reverse)

theorem readWord_iff {w : List ℕ} (size : w.length ≤ 710000) (bs : List ℕ) :
    readWord bs = some w ↔ Canonical w ∧ bs ∈ byteSpellings w := by
  constructor
  · intro h
    cases e : strict bs with
    | none => simp [readWord,e] at h
    | some xs =>
      rw [readWord,e] at h
      obtain ⟨hw,hd⟩ := (decoder_fibre xs.reverse w).mp h
      have out := ((strict_iff bs xs).mp e).2.2
      exact ⟨hw,Finset.mem_image.mpr ⟨xs.reverse,hd,by simpa [wire] using out⟩⟩
  · rintro ⟨hw,hb⟩
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
    have e := (decoder_fibre d w).mpr ⟨hw,hd⟩
    simp [readWord,wire_strict size hd,e]

theorem bytes_card {w : List ℕ} (size : w.length ≤ 710000) :
    (byteSpellings w).card = ∏ a ∈ w.toFinset, (w.count a - 1).factorial := by
  rw [← multiplicity]
  apply Finset.card_image_iff.mpr
  intro x hx y hy eq
  have a := wire_strict size (show x ∈ spellings w from hx)
  have b := wire_strict size (show y ∈ spellings w from hy)
  rw [eq,b] at a
  simpa using congrArg List.reverse (Option.some.inj a).symm

theorem bytes_code {w : List ℕ} (size : w.length ≤ 710000) (bits : ℕ) :
    Nonempty (↥(byteSpellings w) ↪ Fin (2 ^ bits)) ↔
      (∏ a ∈ w.toFinset, (w.count a - 1).factorial) ≤ 2 ^ bits := by
  rw [← bytes_card size]
  constructor
  · rintro ⟨f⟩
    simpa using Fintype.card_le_of_injective f f.injective
  · intro h
    exact Function.Embedding.nonempty_of_card_le (by simpa using h)

theorem minimum_wire {w bs : List ℕ} (h : bs ∈ byteSpellings w) :
    (wire (nearest w)).length ≤ bs.length := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
  rw [wire_length,wire_length]
  exact cheapest_bound width_mono w d hd

theorem shortest_iff (w bs : List ℕ) :
    bs ∈ shortest w ↔ bs ∈ byteSpellings w ∧ bs.length = (wire (nearest w)).length := by
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hd
    exact ⟨Finset.mem_image.mpr ⟨d,hm,rfl⟩,he⟩
  · rintro ⟨h,he⟩
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,he⟩,rfl⟩

theorem exactly_one {w bs : List ℕ} (size : w.length ≤ 710000) (read : readWord bs = some w) :
    (∃ cs, transcode distance bs = some cs) ↔ bs = wire (nearest w) := by
  rw [byte_domain]
  constructor
  · rintro ⟨v,hv,lv,rfl⟩
    have e : readWord (wire (nearest v)) = some v :=
      (readWord_iff lv _).mpr ⟨hv, Finset.mem_image.mpr ⟨nearest v,nearest_mem v,rfl⟩⟩
    have same := Option.some.inj (e.symm.trans read)
    rw [same]
  · intro e
    exact ⟨w,((readWord_iff size bs).mp read).1,size,e.symm⟩

end Link
